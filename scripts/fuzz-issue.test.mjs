import assert from 'node:assert/strict';
import test from 'node:test';
import { decide, notify } from './fuzz-issue.mjs';

for (const [result, hasOpenIssue, expected] of [
  ['failure', false, 'create'],
  ['failure', true, 'comment'],
  ['cancelled', false, 'create'],
  ['cancelled', true, 'comment'],
  ['success', true, 'close'],
  ['success', false, 'none'],
  ['skipped', true, 'none'],
  ['skipped', false, 'none'],
]) {
  test(`ADR 0121 T7: decide('${result}', ${hasOpenIssue}) is ${expected}`, () => {
    assert.equal(decide(result, hasOpenIssue), expected);
  });
}

const marker = '<!-- peg-hs-nightly-fuzz -->';
const baseEnv = {
  FUZZ_RESULT: 'failure',
  GITHUB_SHA: 'a'.repeat(40),
  RUN_URL: 'https://github.com/example/peg-hs/actions/runs/42',
  GITHUB_TOKEN: 'test-token',
  GITHUB_REPOSITORY: 'example/peg-hs',
  GITHUB_API_URL: 'https://api.github.com',
};

function mockApi(issues = []) {
  const calls = [];
  const fetchImpl = async (url, options = {}) => {
    const method = options.method ?? 'GET';
    calls.push({ url: String(url), method, body: options.body && JSON.parse(options.body) });
    const page = Number(new URL(url).searchParams.get('page') ?? '1');
    const value = method === 'GET' ? issues.slice((page - 1) * 100, page * 100) : {};
    return { ok: true, status: 200, json: async () => value };
  };
  return { calls, fetchImpl };
}

const writes = calls => calls.filter(call => call.method !== 'GET');

test('ADR 0121 T7: notify creates an issue with the marker, the commit and the run', async () => {
  const { calls, fetchImpl } = mockApi([{ number: 3, body: 'another issue' }]);
  await notify({ env: baseEnv, fetchImpl });
  const [write, ...rest] = writes(calls);
  assert.equal(rest.length, 0);
  assert.equal(write.method, 'POST');
  assert.equal(write.url, 'https://api.github.com/repos/example/peg-hs/issues');
  assert.equal(write.body.title, 'Nightly fuzzing fails on main');
  for (const part of [marker, baseEnv.GITHUB_SHA, baseEnv.RUN_URL])
    assert.ok(write.body.body.includes(part), part);
});

test('ADR 0121 T7: notify comments on the open issue after a failure', async () => {
  const { calls, fetchImpl } = mockApi([{ number: 7, body: `${marker}\nx` }]);
  await notify({ env: { ...baseEnv, FUZZ_RESULT: 'cancelled' }, fetchImpl });
  assert.deepEqual(writes(calls).map(call => [call.method, call.url]), [
    ['POST', 'https://api.github.com/repos/example/peg-hs/issues/7/comments'],
  ]);
});

test('ADR 0121 T7: notify comments on and closes the open issue after a success', async () => {
  const { calls, fetchImpl } = mockApi([{ number: 7, body: `${marker}\nx` }]);
  await notify({ env: { ...baseEnv, FUZZ_RESULT: 'success' }, fetchImpl });
  const done = writes(calls);
  assert.deepEqual(done.map(call => [call.method, call.url]), [
    ['POST', 'https://api.github.com/repos/example/peg-hs/issues/7/comments'],
    ['PATCH', 'https://api.github.com/repos/example/peg-hs/issues/7'],
  ]);
  assert.equal(done[1].body.state, 'closed');
});

test('ADR 0121 T7: notify ignores pull requests that carry the marker', async () => {
  const { calls, fetchImpl } = mockApi([{ number: 9, body: marker, pull_request: {} }]);
  await notify({ env: { ...baseEnv, FUZZ_RESULT: 'success' }, fetchImpl });
  assert.equal(writes(calls).length, 0);
});

test('ADR 0121 T7: notify makes no API call for a skipped check', async () => {
  const { calls, fetchImpl } = mockApi([]);
  await notify({ env: { ...baseEnv, FUZZ_RESULT: 'skipped' }, fetchImpl });
  assert.equal(calls.length, 0);
});
