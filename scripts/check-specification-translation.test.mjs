import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const root = dirname(dirname(fileURLToPath(import.meta.url)));
const script = join(root, 'scripts', 'check-specification-translation.sh');
const zeros = '0'.repeat(40);
const en = 'docs/specifications.md';
const ja = 'docs/specifications.ja.md';

const run = (args, cwd) => spawnSync('sh', [script, ...args], { cwd, encoding: 'utf8' });

// A temporary repository. commit writes the files and returns the commit.
const repository = t => {
  const dir = mkdtempSync(join(tmpdir(), 'check-specification-translation-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const git = (...args) =>
    execFileSync('git', ['-c', 'user.name=t', '-c', 'user.email=t@example.com', ...args],
      { cwd: dir, encoding: 'utf8' }).trim();
  git('init', '-q');
  mkdirSync(join(dir, 'docs'));
  const commit = files => {
    for (const [path, content] of Object.entries(files)) writeFileSync(join(dir, path), content);
    git('add', '-A');
    git('commit', '-q', '--allow-empty', '-m', 'commit');
    return git('rev-parse', 'HEAD');
  };
  return { dir, commit };
};

const english = [
  '# Specification',
  '',
  'See [ADR 0001](adr/0001-a.md) and [ADR 0002](adr/0002-b.md).',
  '',
  '## Goals',
  '',
  '### Detail',
  '',
  'Also [ADR 0001](adr/0001-a.md).',
  '',
].join('\n');

const japanese = [
  '# 仕様書',
  '',
  '[ADR 0001](adr/0001-a.md) と [ADR 0002](adr/0002-b.md) を見る。',
  '',
  '## 目的',
  '',
  '### 詳細',
  '',
  '[ADR 0001](adr/0001-a.md) も見る。',
  '',
].join('\n');

// Checks one commit against the empty base, which skips condition 3.
const check = (t, files) => {
  const { dir, commit } = repository(t);
  return run(['', commit(files)], dir);
};

test('ADR 0106 I1, I2: the same ADR links and the same headings pass', t => {
  const result = check(t, { [en]: english, [ja]: japanese });
  assert.equal(result.status, 0, result.stderr);
});

test('ADR 0106 I1: two links on one line match the same links on two lines', t => {
  const split = japanese.replace(' と [ADR 0002]', ' と\n[ADR 0002]');
  assert.notEqual(split, japanese);
  const result = check(t, { [en]: english, [ja]: split });
  assert.equal(result.status, 0, result.stderr);
});

test('ADR 0106 I1: one more ADR link only in the English version fails', t => {
  const result = check(t, { [en]: `${english}See [ADR 0003](adr/0003-c.md).\n`, [ja]: japanese });
  assert.equal(result.status, 1);
  assert.match(result.stderr, /ADR links/);
  assert.doesNotMatch(result.stderr, /headings/);
});

test('ADR 0106 I1: a link to an anchor of an ADR or to another file is not an ADR link', t => {
  const extra = 'See [x](adr/0003-c.md#a), [y](adr/x.md) and [z](syntax.md).\n';
  const result = check(t, { [en]: `${english}${extra}`, [ja]: japanese });
  assert.equal(result.status, 0, result.stderr);
});

test('ADR 0106 I2: one more ### heading only in the Japanese version fails', t => {
  const result = check(t, { [en]: english, [ja]: `${japanese}### 追加\n` });
  assert.equal(result.status, 1);
  assert.match(result.stderr, /headings/);
  assert.doesNotMatch(result.stderr, /ADR links/);
});

test('ADR 0106 I2: a heading of another level in the same place fails', t => {
  const result = check(t, { [en]: english, [ja]: japanese.replace('### 詳細', '#### 詳細') });
  assert.equal(result.status, 1);
  assert.match(result.stderr, /headings/);
});

test('ADR 0106 I2: a line that starts with # inside a fence in only one version passes', t => {
  const fenced = `${japanese}\`\`\`\n# コメント\nExpr <- n\n\`\`\`\n`;
  const result = check(t, { [en]: `${english}\`\`\`\nExpr <- n\n\`\`\`\n`, [ja]: fenced });
  assert.equal(result.status, 0, result.stderr);
});

test('ADR 0106 I1, I2: a missing version fails', t => {
  const result = check(t, { [en]: english });
  assert.equal(result.status, 1);
  assert.match(result.stderr, new RegExp(ja.replace(/\./g, '\\.')));
});

const diff = (t, change) => {
  const { dir, commit } = repository(t);
  const base = commit({ [en]: english, [ja]: japanese, 'other.txt': 'a\n' });
  return run([base, commit(change)], dir);
};

test('ADR 0106 I3: a change of only the English version fails', t => {
  const result = diff(t, { [en]: `${english}More.\n` });
  assert.equal(result.status, 1);
  assert.match(result.stderr, /only one/);
  assert.doesNotMatch(result.stderr, /ADR links|headings/);
});

test('ADR 0106 I3: a change of only the Japanese version fails', t => {
  const result = diff(t, { [ja]: `${japanese}追加。\n` });
  assert.equal(result.status, 1);
  assert.match(result.stderr, /only one/);
});

test('ADR 0106 I3: a change of both versions passes', t => {
  const result = diff(t, { [en]: `${english}More.\n`, [ja]: `${japanese}追加。\n` });
  assert.equal(result.status, 0, result.stderr);
});

test('ADR 0106 I3: a change of neither version passes', t => {
  const result = diff(t, { 'other.txt': 'b\n' });
  assert.equal(result.status, 0, result.stderr);
});

test('ADR 0106 I3: a base of forty zeros skips condition 3 and decides by conditions 1 and 2', t => {
  const { dir, commit } = repository(t);
  commit({ [en]: english, [ja]: japanese });
  const good = commit({ [en]: `${english}More.\n` });
  const passed = run([zeros, good], dir);
  assert.equal(passed.status, 0, passed.stderr);
  const bad = commit({ [en]: `${english}See [ADR 0003](adr/0003-c.md).\n` });
  const failed = run([zeros, bad], dir);
  assert.equal(failed.status, 1);
  assert.match(failed.stderr, /ADR links/);
  assert.doesNotMatch(failed.stderr, /only one/);
});

test('ADR 0106: wrong arguments exit with 2', t => {
  const { dir, commit } = repository(t);
  const head = commit({ [en]: english, [ja]: japanese });
  for (const args of [[], [head], [head, head, head], [head, ''], [head, '0'.repeat(39)], ['0'.repeat(39), head]]) {
    const result = run(args, dir);
    assert.equal(result.status, 2, JSON.stringify(args));
  }
});
