// The queries of the generated lexical tree-sitter grammar compile and
// capture the generated token nodes (ADR 0124).
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { isAbsolute, join } from 'node:path';
import { after, test } from 'node:test';
import { root } from './ranges.js';

const grammar = join(root, 'editors/tree-sitter-hpeg');
const bin = join(root, 'editors/node_modules/.bin/tree-sitter');

// The parser is built once; the queries run on it without rebuilding.
const build = mkdtempSync(join(tmpdir(), 'hpeg-queries-'));
const lib = join(build, 'hpeg.so');
execFileSync(bin, ['build', '-o', lib, '.'], { cwd: grammar, stdio: 'ignore' });
after(() => rmSync(build, { recursive: true }));

function captures(query, file) {
  const output = execFileSync(
    bin,
    ['query', '-l', lib, '--lang-name', 'hpeg', '-c', join(grammar, 'queries', query), isAbsolute(file) ? file : join(root, file)],
    { cwd: grammar, encoding: 'utf8', maxBuffer: 1 << 28, stdio: ['ignore', 'pipe', 'pipe'] },
  );
  return [...output.matchAll(/capture: (?:\d+ - )?([\w.]+), start: \((\d+), \d+\), end: \((\d+), \d+\)(?:, text: `([^`]*)`)?/g)].map((m) => ({
    name: m[1],
    startRow: Number(m[2]),
    endRow: Number(m[3]),
    text: m[4],
  }));
}

const sample = 'editors/tree-sitter-hpeg/test/highlight/notation.hpeg';

test('every query compiles against the grammar', () => {
  for (const q of ['highlights.scm', 'injections.scm']) {
    assert.doesNotThrow(() => captures(q, sample), q);
  }
});

test('highlights: the tokens of a definition do not take in the spaces before them', () => {
  const operators = captures('highlights.scm', sample).filter((c) => c.name === 'operator');
  assert.ok(operators.length > 0);
  const defs = operators.map((c) => c.text).filter((t) => t === '::' || t === '<-');
  assert.deepEqual([...new Set(defs)].sort(), ['::', '<-']);
});
