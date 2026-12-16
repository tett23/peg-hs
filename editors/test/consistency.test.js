// The committed editor grammars match the generator output (ADR 0124 I9) and
// agree with `peg-hs highlight --format ranges` (ADR 0124 I1, I2; ADR 0143).
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { createRequire } from 'node:module';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { test } from 'node:test';
import oniguruma from 'vscode-oniguruma';
import textmate from 'vscode-textmate';
import { root } from './ranges.js';

const require = createRequire(import.meta.url);
const wasm = readFileSync(join(dirname(require.resolve('vscode-oniguruma')), 'onig.wasm'));
await oniguruma.loadWASM(wasm.buffer.slice(wasm.byteOffset, wasm.byteOffset + wasm.byteLength));

const peg = process.env.PEG_HS;
const skip = peg ? false : 'set PEG_HS to the absolute path of the built CLI';
const pegHpeg = join(root, 'packages/peg-grammar/grammar/Peg.hpeg');

test('root ADR 0124 I9: committed editor files match peg-hs highlight --name hpeg', { skip }, () => {
  const dir = mkdtempSync(join(tmpdir(), 'peg-i9-'));
  try {
    const tmOut = join(dir, 'hpeg.tmLanguage.json');
    execFileSync(peg, ['highlight', pegHpeg, '--name', 'hpeg', '--format', 'textmate', '-o', tmOut], { stdio: 'pipe' });
    const tmGenerated = readFileSync(tmOut, 'utf8');
    assert.equal(readFileSync(join(root, 'editors/textmate/hpeg.tmLanguage.json'), 'utf8'), tmGenerated);
    assert.equal(readFileSync(join(root, 'editors/vscode/syntaxes/hpeg.tmLanguage.json'), 'utf8'), tmGenerated);

    const tsOut = join(dir, 'tree-sitter-hpeg');
    execFileSync(peg, ['highlight', pegHpeg, '--name', 'hpeg', '--format', 'tree-sitter', '-o', tsOut], { stdio: 'pipe' });
    for (const rel of ['grammar.js', 'src/scanner.c', 'queries/highlights.scm', 'queries/injections.scm', 'tree-sitter.json']) {
      assert.equal(
        readFileSync(join(root, 'editors/tree-sitter-hpeg', rel), 'utf8'),
        readFileSync(join(tsOut, rel), 'utf8'),
        rel,
      );
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('root ADR 0124 I1: committed TextMate grammar agrees with --format ranges on Peg.hpeg', { skip }, async () => {
  const categories = new Map([
    ['keyword.control.hpeg', 'keyword'],
    ['comment.hpeg', 'comment'],
    ['string.quoted.hpeg', 'string'],
    ['constant.language.hpeg', 'constant'],
    ['keyword.operator.hpeg', 'operator'],
    ['punctuation.hpeg', 'punctuation'],
    ['entity.name.type.hpeg', 'type'],
    ['variable.hpeg', 'variable'],
    ['meta.embedded.haskell', 'embed:haskell'],
  ]);
  const raw = readFileSync(join(root, 'editors/textmate/hpeg.tmLanguage.json'), 'utf8');
  const registry = new textmate.Registry({
    onigLib: Promise.resolve({
      createOnigScanner: (patterns) => new oniguruma.OnigScanner(patterns),
      createOnigString: (value) => new oniguruma.OnigString(value),
    }),
    loadGrammar: async (scopeName) => {
      if (scopeName === 'source.hpeg') return textmate.parseRawGrammar(raw, 'hpeg.tmLanguage.json');
      if (scopeName === 'source.haskell') return { scopeName, patterns: [] };
      return null;
    },
  });
  const grammar = await registry.loadGrammar('source.hpeg');
  const input = readFileSync(pegHpeg, 'utf8');

  let state = textmate.INITIAL;
  let offset = 0;
  const lines = input.split('\n');
  const gathered = [];
  const recent = new Map();
  for (const [index, line] of lines.entries()) {
    const result = grammar.tokenizeLine(line, state);
    state = result.ruleStack;
    const original = index < lines.length - 1 ? line + '\n' : line;
    const tokens = original.length > line.length && result.tokens.at(-1)?.endIndex <= line.length
      ? [...result.tokens, {
        startIndex: line.length,
        endIndex: original.length,
        scopes: state.contentNameScopesList?.getScopeNames() ?? [],
      }]
      : result.tokens;
    for (const token of tokens) {
      const start = offset + Buffer.byteLength(original.slice(0, token.startIndex));
      const end = offset + Buffer.byteLength(original.slice(0, token.endIndex));
      if (end <= start) continue;
      const present = new Set();
      for (const [depth, scope] of token.scopes.entries()) {
        const cat = categories.get(scope);
        if (!cat) continue;
        const key = `${depth}:${cat}`;
        present.add(key);
        const existing = recent.get(key);
        if (existing && existing.end === start) existing.end = end;
        else {
          const r = { start, end, cat };
          gathered.push(r);
          recent.set(key, r);
        }
      }
      for (const key of recent.keys()) if (!present.has(key)) recent.delete(key);
    }
    offset += Buffer.byteLength(original);
  }
  const actual = gathered
    .sort((a, b) => a.start - b.start || b.end - a.end)
    .map(({ start, end, cat }) => `${start} ${end} ${cat}\n`)
    .join('');

  const ref = execFileSync(peg, ['highlight', pegHpeg, '--format', 'ranges', '--input', pegHpeg], { encoding: 'utf8' });
  const mergedRef = [];
  for (const l of ref.split('\n').filter(Boolean)) {
    const [s, e, cat] = l.split(' ');
    const start = Number(s);
    const end = Number(e);
    const prev = mergedRef.at(-1);
    if (prev && prev.end === start && prev.cat === cat) prev.end = end;
    else mergedRef.push({ start, end, cat });
  }
  assert.equal(actual, mergedRef.map(({ start, end, cat }) => `${start} ${end} ${cat}\n`).join(''));
});
