// The issue of the nightly fuzzing (ADR 0121), in the form of that of the
// nightly check of the Lean proofs (scripts/proofs-issue.mjs). The job
// notify of nightly-fuzz.yml runs this script after a scheduled fuzzing of
// main; it creates, comments on, or closes the one open issue whose body has
// the marker.
const issueMarker = '<!-- peg-hs-nightly-fuzz -->';
const title = 'Nightly fuzzing fails on main';
const results = ['success', 'failure', 'cancelled', 'skipped'];

// What to do with the result of the fuzzing and whether an open issue has the
// marker: 'create', 'comment', 'close' or 'none'.
export function decide(result, hasOpenIssue) {
  if (!results.includes(result)) throw new Error(`Unknown result: ${result}`);
  if (result === 'failure' || result === 'cancelled') return hasOpenIssue ? 'comment' : 'create';
  if (result === 'success') return hasOpenIssue ? 'close' : 'none';
  return 'none';
}

function required(env, key) {
  const value = env[key];
  if (!value) throw new Error(`${key} is required`);
  return value;
}

function inputFor(env) {
  const result = required(env, 'FUZZ_RESULT');
  if (!results.includes(result)) throw new Error(`Unknown result: ${result}`);
  const sha = required(env, 'GITHUB_SHA');
  if (!/^[0-9a-f]{40}$/.test(sha)) throw new Error('GITHUB_SHA is invalid');
  const runUrl = required(env, 'RUN_URL');
  if (!/^https:\/\/\S+$/.test(runUrl)) throw new Error('RUN_URL is invalid');
  const repository = required(env, 'GITHUB_REPOSITORY');
  if (!/^[^/]+\/[^/]+$/.test(repository)) throw new Error('GITHUB_REPOSITORY is invalid');
  const apiUrl = (env.GITHUB_API_URL || 'https://api.github.com').replace(/\/$/, '');
  return { result, sha, runUrl, api: `${apiUrl}/repos/${repository}` };
}

export async function notify({ env = process.env, fetchImpl = fetch } = {}) {
  const { result, sha, runUrl, api } = inputFor(env);
  if (result === 'skipped') return;

  const token = required(env, 'GITHUB_TOKEN');
  const headers = {
    Accept: 'application/vnd.github+json',
    Authorization: `Bearer ${token}`,
    'Content-Type': 'application/json',
    'X-GitHub-Api-Version': '2022-11-28',
  };

  async function request(path, options = {}) {
    const response = await fetchImpl(`${api}${path}`, { ...options, headers });
    if (!response.ok) throw new Error(`GitHub API returned ${response.status} for ${path}`);
    return response.json();
  }

  async function pages(path) {
    const all = [];
    for (let page = 1; ; page++) {
      const batch = await request(`${path}${path.includes('?') ? '&' : '?'}per_page=100&page=${page}`);
      if (!Array.isArray(batch)) throw new Error('GitHub API returned a non-array page');
      all.push(...batch);
      if (batch.length < 100) return all;
    }
  }

  const open = (await pages('/issues?state=open')).find(issue =>
    !issue.pull_request && typeof issue.body === 'string' && issue.body.includes(issueMarker));
  const record = verb => `The nightly fuzzing ${verb} for commit \`${sha}\`: ${runUrl}`;

  switch (decide(result, open !== undefined)) {
    case 'create':
      await request('/issues', {
        method: 'POST',
        body: JSON.stringify({ title, body: `${issueMarker}\n${record(result === 'failure' ? 'failed' : 'was cancelled')}` }),
      });
      return;
    case 'comment':
      await request(`/issues/${open.number}/comments`, {
        method: 'POST',
        body: JSON.stringify({ body: record(result === 'failure' ? 'failed' : 'was cancelled') }),
      });
      return;
    case 'close':
      await request(`/issues/${open.number}/comments`, {
        method: 'POST', body: JSON.stringify({ body: record('passed') }),
      });
      await request(`/issues/${open.number}`, {
        method: 'PATCH', body: JSON.stringify({ state: 'closed' }),
      });
      return;
    default:
      return;
  }
}

if (import.meta.main) {
  await notify();
}
