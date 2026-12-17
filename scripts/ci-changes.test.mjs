import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { needsBuild, needsLanguages } from './ci-changes.mjs';

const root = dirname(dirname(fileURLToPath(import.meta.url)));
const script = join(root, 'scripts', 'ci-changes.mjs');
const zeros = '0'.repeat(40);

const run = (args, options = {}) =>
  spawnSync(process.execPath, [script, ...args], { encoding: 'utf8', ...options });

test('ADR 0101 I1: no paths do not need a build', () => {
  assert.equal(needsBuild([]), false);
});

test('ADR 0101 I1: documents that no build or test reads do not need a build', () => {
  for (const paths of [
    ['docs/adr/0101-run-ci-for-documents-that-tests-read.md'],
    ['docs/specifications.md', 'CONTRIBUTING.md'],
    ['docs/benchmarks/2026-11-01-lsp.md', 'docs/benchmarks/2026-11-01-lsp.svg'],
    ['docs/audits/2026-11-07-security.md'],
    ['conformance/README.md'],
    ['conformance/commonmark/tabs/sub/a.md'],
    ['packages/peg-grammar/sub/CHANGELOG.md'],
    ['packages/x/README.md'],
    ['docs/X.MD'],
  ]) assert.equal(needsBuild(paths), false, paths.join(' '));
});

test('ADR 0101 I1: each input in the list needs a build', () => {
  for (const path of [
    'docs/syntax.md',
    'docs/syntax.en.md',
    'README.md',
    'README.ja.md',
    'editors/README.md',
    'conformance/commonmark/tabs/item-quote.md',
    'docs/audits/2026-11-07-inj-module.hpeg.txt',
    'packages/peg-grammar/CHANGELOG.md',
  ]) assert.equal(needsBuild([path]), true, path);
});

test('ADR 0101 I1: a path that is not a document needs a build', () => {
  for (const paths of [
    ['conformance/commonmark/tabs/item-quote.html'],
    ['packages/peg-grammar/docs/x.txt'],
    ['docs/adr/0101-run-ci-for-documents-that-tests-read.md', 'packages/peg-grammar/src/Peg/Grammar.hs'],
    ['.github/workflows/ci.yml'],
  ]) assert.equal(needsBuild(paths), true, paths.join(' '));
});

test('ADR 0110 I1: the first push of a branch prints true without running git', () => {
  const result = run([zeros, 'HEAD'], { cwd: root, env: { PATH: '' } });
  assert.equal(result.status, 0, result.stderr);
  assert.equal(result.stdout, 'true\n');
});

test('ADR 0110 I1: a commit that does not exist fails and prints nothing', () => {
  const result = run(['0'.repeat(39), 'HEAD'], { cwd: root });
  assert.notEqual(result.status, 0);
  assert.equal(result.stdout, '');
});

test('ADR 0110 I1: wrong arguments fail and print nothing', () => {
  for (const args of [[], ['HEAD'], ['', 'HEAD'], ['HEAD', ''], ['HEAD', 'HEAD', 'HEAD']]) {
    const result = run(args, { cwd: root });
    assert.notEqual(result.status, 0, JSON.stringify(args));
    assert.equal(result.stdout, '', JSON.stringify(args));
  }
});

test('ADR 0101 I3: a rename passes both of its paths to needsBuild', t => {
  const dir = mkdtempSync(join(tmpdir(), 'ci-changes-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const git = (...args) =>
    execFileSync('git', ['-c', 'user.name=t', '-c', 'user.email=t@example.com', ...args],
      { cwd: dir, encoding: 'utf8' }).trim();
  git('init', '-q');
  mkdirSync(join(dir, 'src'));
  mkdirSync(join(dir, 'docs'));
  const content = 'a line that stays the same\n'.repeat(20);
  for (const path of ['src/A.hs', 'docs/syntax.md'])
    writeFileSync(join(dir, path), `${path}\n${content}`);
  git('add', '-A');
  git('commit', '-q', '-m', 'first');
  const rename = (from, to) => {
    const before = git('rev-parse', 'HEAD');
    git('mv', from, to);
    git('commit', '-q', '-m', `move ${from}`);
    const result = run([before, git('rev-parse', 'HEAD')], { cwd: dir });
    assert.equal(result.status, 0, result.stderr);
    return result.stdout;
  };
  assert.equal(rename('src/A.hs', 'docs/A.md'), 'true\n');
  assert.equal(rename('docs/syntax.md', 'docs/old.md'), 'true\n');
  assert.equal(rename('docs/old.md', 'docs/new.md'), 'false\n');
});

// The calls of scripts/ci-changes.mjs in the changes job of a workflow,
// without an option and with --languages, and whether the job runs git diff
// itself.
const changesCalls = workflow => {
  const start = workflow.indexOf('\n  changes:\n');
  assert.notEqual(start, -1);
  const rest = workflow.slice(start + 1);
  const next = rest.slice(1).search(/^ {2}[A-Za-z0-9_-]+:\n/m);
  const job = next === -1 ? rest : rest.slice(0, next + 1);
  return {
    plain: job.split(/scripts\/ci-changes\.mjs(?! --languages)/).length - 1,
    languages: job.split('scripts/ci-changes.mjs --languages').length - 1,
    gitDiff: /git diff/.test(job),
  };
};

test('ADR 0148 I1, ADR 0114 I8: ci.yml has no proofs job, no proofs in ci.needs or changes, two calls of ci-changes.mjs, two with --languages, and no paths-ignore', () => {
  const workflow = readFileSync(join(root, '.github', 'workflows', 'ci.yml'), 'utf8');
  assert.equal(workflow.includes('paths-ignore'), false);
  assert.equal(workflow.includes('scripts/ci-changes.mjs --proofs'), false);
  assert.equal(/^ {2}proofs:\n/m.test(workflow), false);
  const ciNeeds = workflow.match(/^ {2}ci:\n(?: {4}.*\n)*? {4}needs:\s*\[([^\]]*)\]/m);
  assert.ok(ciNeeds);
  assert.equal(ciNeeds[1].split(',').map(s => s.trim()).includes('proofs'), false);
  const changesJob = workflow.slice(workflow.indexOf('\n  changes:\n'), workflow.indexOf('\n  haskell:\n'));
  assert.equal(/^\s+proofs:/m.test(changesJob), false);
  assert.deepEqual(changesCalls(workflow), { plain: 2, languages: 2, gitDiff: false });
});

test('ADR 0102 I8: docs/budgets.md needs a build', () => {
  assert.equal(needsBuild(['docs/budgets.md']), true);
});

test('ADR 0148 I2: --proofs is rejected with non-zero exit and empty stdout, while --languages still works', () => {
  for (const args of [['--proofs', 'HEAD', 'HEAD'], ['--proofs']]) {
    const result = run(args, { cwd: root });
    assert.notEqual(result.status, 0, JSON.stringify(args));
    assert.equal(result.stdout, '', JSON.stringify(args));
  }
  const ok = run(['--languages', 'HEAD', 'HEAD'], { cwd: root });
  assert.equal(ok.status, 0, ok.stderr);
  assert.equal(ok.stdout, 'false\n');
});

test('ADR 0114 I8: no paths do not need the conformance tests of the languages', () => {
  assert.equal(needsLanguages([]), false);
});

test('ADR 0114 I8: conformance/, packages/, the two scripts and ci.yml need the conformance tests of the languages', () => {
  for (const path of [
    'conformance/rust/Rust.hpeg',
    'conformance/lua/cases/adr0114_i7_keyword_as_name.reject.lua',
    'conformance/README.md',
    'packages/peg-clib/test/codes.c',
    'packages/peg-grammar/src/Peg/Grammar/Interpret.hs',
    'scripts/conformance-languages.sh',
    'scripts/fetch-conformance.sh',
    '.github/workflows/ci.yml',
  ]) assert.equal(needsLanguages([path]), true, path);
});

test('ADR 0114 I8: other paths do not need the conformance tests of the languages', () => {
  for (const path of [
    'docs/conformance/rust/2026-12-09-1.100.1.md',
    'scripts/conformance-peghs.sh',
    'scripts/ci-changes.mjs',
    '.github/workflows/proofs.yml',
    'editors/test/ranges.txt',
    'conformancex/a.hpeg',
    'README.md',
  ]) assert.equal(needsLanguages([path]), false, path);
});

test('ADR 0114 I8: --languages prints the decision of needsLanguages for a range of commits', t => {
  const dir = mkdtempSync(join(tmpdir(), 'ci-changes-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const git = (...args) =>
    execFileSync('git', ['-c', 'user.name=t', '-c', 'user.email=t@example.com', ...args],
      { cwd: dir, encoding: 'utf8' }).trim();
  git('init', '-q');
  mkdirSync(join(dir, 'src'));
  mkdirSync(join(dir, 'conformance'));
  writeFileSync(join(dir, 'src/A.hs'), 'a\n');
  git('add', '-A');
  git('commit', '-q', '-m', 'first');
  const change = (path, content) => {
    const before = git('rev-parse', 'HEAD');
    writeFileSync(join(dir, path), content);
    git('add', '-A');
    git('commit', '-q', '-m', `change ${path}`);
    const result = run(['--languages', before, git('rev-parse', 'HEAD')], { cwd: dir });
    assert.equal(result.status, 0, result.stderr);
    return result.stdout;
  };
  assert.equal(change('src/A.hs', 'b\n'), 'false\n');
  assert.equal(change('conformance/Rust.hpeg', 'r\n'), 'true\n');
});

test('ADR 0114 I8: --languages with wrong arguments fails and prints nothing', () => {
  for (const args of [['--languages'], ['--languages', 'HEAD'], ['--languages', '', 'HEAD'], ['--languages', 'HEAD', 'HEAD', 'HEAD'], ['--proofs', '--languages', 'HEAD']]) {
    const result = run(args, { cwd: root });
    assert.notEqual(result.status, 0, JSON.stringify(args));
    assert.equal(result.stdout, '', JSON.stringify(args));
  }
});
