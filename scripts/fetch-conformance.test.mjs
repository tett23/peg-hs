import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

// The tests of scripts/fetch-conformance.sh (ADR 0114 T3). The archive, or
// the bare repository of git, is put in the cache beforehand, so the script
// reads no network.
const root = dirname(dirname(fileURLToPath(import.meta.url)));
const script = join(root, 'scripts', 'fetch-conformance.sh');
const commit = 'a'.repeat(40);

// A directory with conformance/t/SOURCE, conformance/t/manifest.tsv and a
// cache with the archive of owner/repo at the commit, whose top directory
// is repo-COMMIT.
const setup = t => {
  const dir = mkdtempSync(join(tmpdir(), 'fetch-conformance-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const top = join(dir, 'src', `repo-${commit}`);
  mkdirSync(join(top, 'tests', 'sub'), { recursive: true });
  writeFileSync(join(top, 'LICENSE'), 'the license\n');
  writeFileSync(join(top, 'tests', 'a.txt'), 'a\n');
  writeFileSync(join(top, 'tests', 'sub', 'b.txt'), 'b\n');
  writeFileSync(join(top, 'tests', 'c.txt'), 'c\n');
  const cache = join(dir, 'cache');
  mkdirSync(cache);
  const archive = join(cache, `owner-repo-${commit}.tar.gz`);
  const tar = spawnSync('tar', ['-czf', archive, '-C', join(dir, 'src'), `repo-${commit}`], { encoding: 'utf8' });
  assert.equal(tar.status, 0, tar.stderr);
  const sha256 = createHash('sha256').update(readFileSync(archive)).digest('hex');
  const conformance = join(dir, 'conformance');
  mkdirSync(join(conformance, 't'), { recursive: true });
  writeFileSync(join(conformance, 't', 'manifest.tsv'),
    'tests/a.txt\taccept\t-\tg\ntests/sub/b.txt\treject\t-\tg\n');
  const source = digest => writeFileSync(join(conformance, 't', 'SOURCE'), [
    '# A test.',
    'repository=https://github.com/owner/repo',
    'tag=v1',
    `commit=${commit}`,
    `sha256=${digest}`,
    'license=MIT',
    'license-files=LICENSE',
    '',
  ].join('\n'));
  source(sha256);
  const run = (...args) => spawnSync('sh', [script, ...args], {
    encoding: 'utf8',
    env: { ...process.env, PEGHS_CONFORMANCE_ROOT: conformance, PEGHS_CONFORMANCE_CACHE: cache },
  });
  return { conformance, archive, sha256, source, run, data: join(conformance, 'data', 't') };
};

// The files under a directory, relative to it, sorted.
const files = dir => readdirSync(dir, { recursive: true, withFileTypes: true })
  .filter(e => e.isFile())
  .map(e => join(e.parentPath, e.name).slice(dir.length + 1))
  .sort();

test('ADR 0114 I3: an archive of the SHA-256 of SOURCE extracts the paths of the manifest and the license', t => {
  const { run, data } = setup(t);
  const result = run('t');
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(files(data), ['LICENSE', 'tests/a.txt', 'tests/sub/b.txt']);
  assert.equal(readFileSync(join(data, 'tests', 'a.txt'), 'utf8'), 'a\n');
});

test('ADR 0114 I3: with --all, the whole archive is extracted', t => {
  const { run, data } = setup(t);
  const result = run('--all', 't');
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(files(data), ['LICENSE', 'tests/a.txt', 'tests/c.txt', 'tests/sub/b.txt']);
});

test('ADR 0114 I3: a SHA-256 changed in one character exits with 1 and writes nothing', t => {
  const { run, source, sha256, conformance, archive } = setup(t);
  source((sha256[0] === '0' ? '1' : '0') + sha256.slice(1));
  const result = run('t');
  assert.equal(result.status, 1);
  assert.match(result.stderr, /SHA-256/);
  assert.equal(existsSync(join(conformance, 'data')), false);
  // The archive that does not match is removed, to be fetched again.
  assert.equal(existsSync(archive), false);
});

test('ADR 0114 I3: a mismatch keeps the files extracted before', t => {
  const { run, source, sha256, data } = setup(t);
  assert.equal(run('t').status, 0);
  source(sha256.replace(/.$/, c => (c === '0' ? '1' : '0')));
  assert.equal(run('t').status, 1);
  assert.deepEqual(files(data), ['LICENSE', 'tests/a.txt', 'tests/sub/b.txt']);
});

test('ADR 0114 I3: a path of the manifest that is not in the archive fails and keeps the files before', t => {
  const { run, conformance, data } = setup(t);
  assert.equal(run('t').status, 0);
  writeFileSync(join(conformance, 't', 'manifest.tsv'), 'tests/none.txt\taccept\t-\tg\n');
  assert.notEqual(run('t').status, 0);
  assert.deepEqual(files(data), ['LICENSE', 'tests/a.txt', 'tests/sub/b.txt']);
  assert.deepEqual(readdirSync(join(conformance, 'data')), ['t']);
});

test('ADR 0114 I3: wrong arguments and a language without SOURCE fail', t => {
  const { run } = setup(t);
  for (const args of [[], ['t', 'u'], ['../t'], ['--all']]) {
    assert.equal(run(...args).status, 2, JSON.stringify(args));
  }
  assert.equal(run('none').status, 1);
});

// A directory with conformance/t/SOURCE of the method of git (tree-path and
// tree), conformance/t/manifest.tsv, and a cache with the bare repository
// of owner/repo at a commit whose .gitattributes leaves tests/ out of its
// archives.
const setupGit = t => {
  const dir = mkdtempSync(join(tmpdir(), 'fetch-conformance-git-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const git = (cwd, ...args) => {
    const r = spawnSync('git', args, {
      cwd,
      encoding: 'utf8',
      env: { ...process.env, GIT_AUTHOR_NAME: 't', GIT_AUTHOR_EMAIL: 't@example.com', GIT_COMMITTER_NAME: 't', GIT_COMMITTER_EMAIL: 't@example.com' },
    });
    assert.equal(r.status, 0, r.stderr);
    return r.stdout.trim();
  };
  const src = join(dir, 'src');
  mkdirSync(join(src, 'tests', 'sub'), { recursive: true });
  writeFileSync(join(src, '.gitattributes'), 'tests export-ignore\n');
  writeFileSync(join(src, 'LICENSE'), 'the license\n');
  writeFileSync(join(src, 'tests', 'a.txt'), 'a\n');
  writeFileSync(join(src, 'tests', 'sub', 'b*.txt'), 'b\n');
  writeFileSync(join(src, 'tests', 'c.txt'), 'c\n');
  git(dir, 'init', '-q', src);
  git(src, 'add', '-A');
  git(src, 'commit', '-q', '-m', 'the tests');
  const head = git(src, 'rev-parse', 'HEAD');
  const tree = git(src, 'rev-parse', 'HEAD:tests');
  const cache = join(dir, 'cache');
  mkdirSync(cache);
  const repo = join(cache, `owner-repo-${head}.git`);
  git(dir, 'clone', '-q', '--bare', src, repo);
  const conformance = join(dir, 'conformance');
  mkdirSync(join(conformance, 't'), { recursive: true });
  writeFileSync(join(conformance, 't', 'manifest.tsv'),
    'tests/a.txt\taccept\t-\tg\ntests/sub/b*.txt\treject\t-\tg\n');
  const source = (hash, path = 'tests') => writeFileSync(join(conformance, 't', 'SOURCE'), [
    '# A test.',
    'repository=https://github.com/owner/repo',
    'tag=v1',
    `commit=${head}`,
    `tree-path=${path}`,
    `tree=${hash}`,
    'license=MIT',
    'license-files=LICENSE',
    '',
  ].join('\n'));
  source(tree);
  const run = (...args) => spawnSync('sh', [script, ...args], {
    encoding: 'utf8',
    env: { ...process.env, PEGHS_CONFORMANCE_ROOT: conformance, PEGHS_CONFORMANCE_CACHE: cache },
  });
  return { conformance, repo, tree, source, run, data: join(conformance, 'data', 't') };
};

test('ADR 0114 I3: with tree, git checks out the paths of the manifest and the license', t => {
  const { run, data } = setupGit(t);
  const result = run('t');
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(files(data), ['LICENSE', 'tests/a.txt', 'tests/sub/b*.txt']);
  assert.equal(readFileSync(join(data, 'tests', 'a.txt'), 'utf8'), 'a\n');
});

test('ADR 0114 I3: with tree and --all, git checks out the whole commit', t => {
  const { run, data } = setupGit(t);
  const result = run('--all', 't');
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(files(data), ['.gitattributes', 'LICENSE', 'tests/a.txt', 'tests/c.txt', 'tests/sub/b*.txt']);
});

test('ADR 0114 I3: a tree changed in one character exits with 1 and writes nothing', t => {
  const { run, source, tree, conformance, repo } = setupGit(t);
  source((tree[0] === '0' ? '1' : '0') + tree.slice(1));
  const result = run('t');
  assert.equal(result.status, 1);
  assert.match(result.stderr, /tree/);
  assert.equal(existsSync(join(conformance, 'data')), false);
  // The repository that does not match is removed, to be fetched again.
  assert.equal(existsSync(repo), false);
});

test('ADR 0114 I3: a tree of another path exits with 1 and keeps the files extracted before', t => {
  const { run, source, tree, data } = setupGit(t);
  assert.equal(run('t').status, 0);
  source(tree, 'tests/sub');
  assert.equal(run('t').status, 1);
  assert.deepEqual(files(data), ['LICENSE', 'tests/a.txt', 'tests/sub/b*.txt']);
});

test('ADR 0114 I3: with tree, a path of the manifest outside tree-path or not in the commit fails', t => {
  const { run, conformance, data } = setupGit(t);
  assert.equal(run('t').status, 0);
  for (const path of ['LICENSE', 'tests/none.txt']) {
    writeFileSync(join(conformance, 't', 'manifest.tsv'), `${path}\taccept\t-\tg\n`);
    assert.notEqual(run('t').status, 0, path);
    assert.deepEqual(files(data), ['LICENSE', 'tests/a.txt', 'tests/sub/b*.txt']);
    assert.deepEqual(readdirSync(join(conformance, 'data')), ['t']);
  }
});
