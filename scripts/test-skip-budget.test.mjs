import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { chmodSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { countSkips } from './test-skip-count.mjs';

const script = join(import.meta.dirname, 'test-skip-budget.sh');

test('ADR 0151 I1: zero skipped lines in both Tasty and Node TAP returns 0', () => {
  const output = [
    'peg-grammar-test',
    '  parse: OK',
    'TAP version 13',
    'ok 1 - case passes',
    '# tests 1',
    '# skipped 0',
  ].join('\n');
  assert.equal(countSkips(output), 0);
});

test('ADR 0151 I1: one Tasty skipped line and zero Node SKIP lines returns 1', () => {
  const output = [
    'peg-cli-test',
    '  skipped: ../../.git is not in a source archive',
    'TAP version 13',
    'ok 1 - case passes',
  ].join('\n');
  assert.equal(countSkips(output), 1);
});

test('ADR 0151 I1: zero Tasty skipped lines and one Node SKIP line returns 1', () => {
  const output = [
    'peg-cli-test',
    '  help: OK',
    'TAP version 13',
    'ok 1 - case # SKIP LIBPEGHS and PEG_HS are not set',
  ].join('\n');
  assert.equal(countSkips(output), 1);
});

test('ADR 0151 I1: mixed Tasty skipped lines and Node SKIP lines sum both counts', () => {
  const output = [
    '  skipped: ../../conformance/data/json is not in a source archive',
    'skipped: missing fixture',
    'ok 1 - a # SKIP missing PEG_HS',
    '    ok 2 - subtest # SKIP missing tree-sitter',
    'not ok 3 - b # SKIP disabled',
  ].join('\n');
  assert.equal(countSkips(output), 5);
});

test('ADR 0151 I1: lines mentioning skipped without matching skipped: or # SKIP return 0', () => {
  const output = [
    '  test skipped case: OK',
    '  # skipped 11',
    'ok 1 - skipped test name without directive',
    'ok 2 - test name mentioning \\# SKIP escaped by TAP reporter',
    'description: this was skipped in older version',
  ].join('\n');
  assert.equal(countSkips(output), 0);
});

function makeStubDir(t, { failOn = '' } = {}) {
  const dir = mkdtempSync(join(tmpdir(), 'peg-hs-skip-budget-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));

  const realNode = process.execPath;

  const cabalStub = join(dir, 'cabal');
  writeFileSync(
    cabalStub,
    `#!/bin/sh
set -eu
if [ "\${1:-}" = "list-bin" ]; then
  echo "/usr/bin/true"
  exit 0
fi
if [ "\${1:-}" = "test" ] && [ "${failOn}" = "cabal" ]; then
  echo "  test_fail: FAIL"
  exit 1
fi
echo "  all_tests: OK"
exit 0
`,
  );
  chmodSync(cabalStub, 0o755);

  const npmStub = join(dir, 'npm');
  writeFileSync(
    npmStub,
    `#!/bin/sh
set -eu
if [ "${failOn}" = "npm" ]; then
  echo "tree-sitter test failed" >&2
  exit 1
fi
echo "tree-sitter test ok"
exit 0
`,
  );
  chmodSync(npmStub, 0o755);

  const nodeStub = join(dir, 'node');
  writeFileSync(
    nodeStub,
    `#!/bin/sh
set -eu
if [ "\${1:-}" = "--test" ]; then
  if [ "${failOn}" = "node" ]; then
    echo "not ok 1 - failed test"
    exit 1
  fi
  echo "TAP version 13"
  echo "ok 1 - stub test"
  exit 0
fi
exec "${realNode}" "$@"
`,
  );
  chmodSync(nodeStub, 0o755);

  return dir;
}

test('ADR 0151 I2: prints 0 on the last line and exits 0 when all suites succeed with 0 skips', t => {
  const stubDir = makeStubDir(t);
  const result = spawnSync('sh', [script], {
    encoding: 'utf8',
    env: {
      ...process.env,
      PATH: `${stubDir}:${process.env.PATH}`,
      PEGHS_FETCH_CONFORMANCE: 'true',
      PEGHS_BUILD_PEGHS: 'true',
    },
  });
  assert.equal(result.status, 0, result.stderr);
  const lines = result.stdout.trimEnd().split('\n');
  assert.equal(lines[lines.length - 1], '0');
});

test('ADR 0151 I2: exits non-zero and prints no count when a test suite fails', t => {
  for (const failOn of ['cabal', 'npm', 'node']) {
    const stubDir = makeStubDir(t, { failOn });
    const result = spawnSync('sh', [script], {
      encoding: 'utf8',
      env: {
        ...process.env,
        PATH: `${stubDir}:${process.env.PATH}`,
        PEGHS_FETCH_CONFORMANCE: 'true',
        PEGHS_BUILD_PEGHS: 'true',
      },
    });
    assert.notEqual(result.status, 0, `expected non-zero for ${failOn}`);
    const lastLine = result.stdout.trimEnd().split('\n').pop() ?? '';
    assert.equal(/^\d+$/.test(lastLine), false, `unexpected count output for ${failOn}: ${result.stdout}`);
  }
});
