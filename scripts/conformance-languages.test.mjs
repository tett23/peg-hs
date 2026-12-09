import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

// The tests of scripts/conformance-languages.sh (ADR 0114 T4, T9). They need
// libpeghs and peg-hs: LIBPEGHS is the directory of scripts/build-peghs.sh,
// and PEG_HS the executable. Without them, the tests are skipped.
const root = dirname(dirname(fileURLToPath(import.meta.url)));
const script = join(root, 'scripts', 'conformance-languages.sh');
const { LIBPEGHS, PEG_HS } = process.env;
const skip = LIBPEGHS && PEG_HS ? false : 'LIBPEGHS and PEG_HS are not set';

const grammar = `%module T
%syntax
%entry B
A <- 'a'* !.
B <- 'b'+ !.
`;

// A directory conformance/ with the language t, its grammar, the manifest
// of the lines given, and the files given under data/t/.
const setup = (t, { manifest = [], inputs = {}, cases = {}, source = grammar } = {}) => {
  const dir = mkdtempSync(join(tmpdir(), 'conformance-languages-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const conformance = join(dir, 'conformance');
  mkdirSync(join(conformance, 't'), { recursive: true });
  mkdirSync(join(conformance, 'data', 't'), { recursive: true });
  if (source !== null) writeFileSync(join(conformance, 't', 'T.hpeg'), source);
  writeFileSync(join(conformance, 't', 'manifest.tsv'), manifest.map(l => `${l.join('\t')}\n`).join(''));
  for (const [path, content] of Object.entries(inputs)) {
    writeFileSync(join(conformance, 'data', 't', path), content);
  }
  if (Object.keys(cases).length > 0) {
    mkdirSync(join(conformance, 't', 'cases'));
    for (const [path, content] of Object.entries(cases)) {
      writeFileSync(join(conformance, 't', 'cases', path), content);
    }
  }
  return (...args) => spawnSync('sh', [script, 't', LIBPEGHS, PEG_HS, ...args], {
    encoding: 'utf8',
    env: { ...process.env, PEGHS_CONFORMANCE_ROOT: conformance },
  });
};

// The numbers of a row of the table: accept, accept with 0, reject,
// reject with 1, mismatched, with 2, with others.
const row = (stdout, name) => {
  const line = stdout.split('\n').find(l => l.startsWith(`| ${name} |`));
  assert.ok(line, `no row ${name} in\n${stdout}`);
  return line.split('|').slice(2, -1).map(s => Number(s.trim()));
};
// The sum of I4: accept with 0, reject with 1, mismatched, with 2, others.
const sum = ([, ok0, , ok1, mismatched, two, others]) => ok0 + ok1 + mismatched + two + others;

test('ADR 0114 I4: an empty manifest gives zeros and exits with 0', { skip }, t => {
  const result = setup(t)();
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(row(result.stdout, 'Total'), [0, 0, 0, 0, 0, 0, 0]);
});

test('ADR 0114 I4: a manifest of one input gives the sum 1', { skip }, t => {
  const result = setup(t, { manifest: [['a.txt', 'accept', '-', 'g']], inputs: { 'a.txt': 'aa' } })();
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(row(result.stdout, 'Total'), [1, 1, 0, 0, 0, 0, 0]);
  assert.equal(sum(row(result.stdout, 'Total')), 1);
});

test('ADR 0114 I4: an input that is not UTF-8 gives 2 and is counted with 2', { skip }, t => {
  const result = setup(t, {
    manifest: [['a.txt', 'accept', '-', 'g'], ['bad.txt', 'accept', '-', 'g']],
    inputs: { 'a.txt': 'a', 'bad.txt': Buffer.from([0xff, 0xfe]) },
  })();
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(row(result.stdout, 'Total'), [2, 1, 0, 0, 0, 1, 0]);
  assert.equal(sum(row(result.stdout, 'Total')), 2);
});

test('ADR 0114 I4: the numbers by group and in total, with the entries, add up to the lines', { skip }, t => {
  const manifest = [
    ['a.txt', 'accept', '-', 'one'],
    ['b.txt', 'accept', 'B', 'one'],
    ['b.txt', 'accept', '-', 'two'],
    ['b.txt', 'reject', 'B', 'two'],
    ['a.txt', 'reject', '-', 'two'],
    ['b.txt', 'reject', '-', 'two'],
    ['empty.txt', 'accept', 'B', 'two'],
  ];
  const result = setup(t, { manifest, inputs: { 'a.txt': 'aa', 'b.txt': 'bb', 'empty.txt': '' } })();
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(row(result.stdout, 'one'), [2, 2, 0, 0, 0, 0, 0]);
  assert.deepEqual(row(result.stdout, 'two'), [2, 0, 3, 1, 4, 0, 0]);
  assert.deepEqual(row(result.stdout, 'Total'), [4, 2, 3, 1, 4, 0, 0]);
  assert.equal(sum(row(result.stdout, 'Total')), manifest.length);
  // The two mismatched accept inputs, by the expected symbols of their
  // first syntax error.
  assert.match(result.stdout, /\| 1 \| 'a' \| `b\.txt` \|/);
  assert.match(result.stdout, /\| 1 \| 'b' \| `empty\.txt` \|/);
});

test('ADR 0114 I10: cases with the expected codes and CST shape pass', { skip }, t => {
  const cases = {
    'adr0114_i1_two.accept.txt': 'aa',
    'adr0114_i1_b.B.accept.txt': 'b',
    'adr0114_i1_b.reject.txt': 'b',
    'adr0114_i1_two.accept.cst.json': '{ "kind": "A", "type": "rule", "children": [] }\n',
  };
  const result = setup(t, { cases })('--cases');
  assert.equal(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stdout, /Cases: 3 inputs, 0 failed\./);
});

test('ADR 0114 I10: a case that returns another code than its name expects fails with 1', { skip }, t => {
  const result = setup(t, { cases: { 'adr0114_i1_b.accept.txt': 'b' } })('--cases');
  assert.equal(result.status, 1, result.stdout + result.stderr);
  assert.match(result.stdout, /adr0114_i1_b\.accept`: 1 instead of 0/);
});

test('ADR 0114 I10: a case whose CST shape differs from its cst.json fails with 1', { skip }, t => {
  const result = setup(t, {
    cases: {
      'adr0114_i1_a.accept.txt': 'a',
      'adr0114_i1_a.accept.cst.json': '{"type": "rule", "kind": "B", "children": []}',
    },
  })('--cases');
  assert.equal(result.status, 1, result.stdout + result.stderr);
  assert.match(result.stdout, /CST shape differs/);
});

test('ADR 0114 I10: without --cases, a failed case also fails the run with 1', { skip }, t => {
  const result = setup(t, {
    manifest: [['a.txt', 'accept', '-', 'g']],
    inputs: { 'a.txt': 'a' },
    cases: { 'adr0114_i1_b.accept.txt': 'b' },
  })();
  assert.equal(result.status, 1, result.stdout + result.stderr);
});

test('ADR 0114 I2, I4: an empty input file gives the exit status of peg-hs parse --interpret', { skip }, t => {
  // A accepts the empty input, and the entry B rejects it.
  const manifest = [
    ['empty.txt', 'accept', '-', 'g'],
    ['empty.txt', 'accept', 'B', 'g'],
  ];
  const result = setup(t, { manifest, inputs: { 'empty.txt': '' } })();
  // The check of I2 compares both inputs, which do not give 2, and passes.
  assert.equal(result.status, 0, result.stdout + result.stderr);
  assert.doesNotMatch(result.stdout, /codes\.c gives/);
  assert.deepEqual(row(result.stdout, 'Total'), [2, 1, 0, 0, 1, 0, 0]);
  assert.equal(sum(row(result.stdout, 'Total')), manifest.length);
});

test('ADR 0114 I1: a grammar with a predicate that the interpreter ignores fails', { skip }, t => {
  const source = grammar.replace("A <- 'a'* !.", "A <- 'a'* &{ length \"x\" > 0 } !.");
  const result = setup(t, { manifest: [['a.txt', 'accept', '-', 'g']], inputs: { 'a.txt': 'a' }, source })();
  assert.equal(result.status, 1);
  assert.match(result.stderr, /ignored/);
});

test('ADR 0114 I9: a language without a grammar is skipped and exits with 0', { skip }, t => {
  const result = setup(t, { source: null })();
  assert.equal(result.status, 0, result.stderr);
  assert.match(result.stdout, /No grammar of t/);
});
