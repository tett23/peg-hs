// The scopes of the generated TextMate grammar (ADR 0124, ADR 0143).
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { tokenize } from './textmate.js';

const here = dirname(fileURLToPath(import.meta.url));

test('the scopes of every token of the table (golden; UPDATE=1 rewrites it)', () => {
  const lines = tokenize(readFileSync(join(here, 'sample.txt'), 'utf8')).map(
    (t) => `${t.line}:${t.start}-${t.end} ${JSON.stringify(t.text)} ${t.scopes.slice(1).join(' ')}`.trimEnd(),
  );
  const actual = lines.join('\n') + '\n';
  const golden = join(here, 'textmate.golden.txt');
  if (process.env.UPDATE) writeFileSync(golden, actual);
  assert.equal(actual, readFileSync(golden, 'utf8'));
});

test('an action ends at its brace, past braces in strings and nested braces', () => {
  const src = 'A <- B { "}" } C { f {x = 1} } D { \'}\' } E\n';
  const spans = [];
  for (const t of tokenize(src)) {
    if (!t.scopes.includes('meta.embedded.haskell')) continue;
    const prev = spans.at(-1);
    if (prev && prev.line === t.line && prev.end === t.start) {
      prev.end = t.end;
      prev.text += t.text;
    } else {
      spans.push({ line: t.line, start: t.start, end: t.end, text: t.text });
    }
  }
  assert.deepEqual(
    spans.map((s) => `${s.line}:${s.start}-${s.end}:${s.text}`),
    ['1:9-14: "}" ', '1:19-30: f {x = 1} ', "1:35-40: '}' "],
  );
});

test('a multi-line action is one embedded region across lines', () => {
  const embedded = tokenize('A <- B {\n  x\n  } C\n')
    .filter((t) => t.scopes.includes('meta.embedded.haskell'))
    .map((t) => `${t.line}:${t.start}-${t.end}`);
  assert.deepEqual(embedded, ['2:1-4', '3:1-3']);
});

test('the VS Code extension has the TextMate grammar', () => {
  assert.equal(
    readFileSync(join(here, '../vscode/syntaxes/hpeg.tmLanguage.json'), 'utf8'),
    readFileSync(join(here, '../textmate/hpeg.tmLanguage.json'), 'utf8'),
  );
});

// The language is hpeg, for files with the extension .hpeg (ADR 0050).
test('the VS Code extension takes .hpeg files as the language hpeg', () => {
  const manifest = JSON.parse(readFileSync(join(here, '../vscode/package.json'), 'utf8'));
  const [language] = manifest.contributes.languages;
  assert.equal(language.id, 'hpeg');
  assert.deepEqual(language.extensions, ['.hpeg']);
  assert.deepEqual(manifest.contributes.grammars.map((g) => [g.language, g.scopeName]), [['hpeg', 'source.hpeg']]);
  assert.ok(manifest.activationEvents.includes('onLanguage:hpeg'));
});

// Grammars are formatted on save by default (ADR 0069).
test('the VS Code extension formats grammars on save by default', () => {
  const manifest = JSON.parse(readFileSync(join(here, '../vscode/package.json'), 'utf8'));
  assert.deepEqual(manifest.contributes.configurationDefaults, { '[hpeg]': { 'editor.formatOnSave': true } });
});

test('directives, comments, operators, constructors and punctuation have generated scopes', () => {
  const scopesOf = (src) => tokenize(src).map((t) => [t.text, t.scopes.at(-1)]).filter(([, s]) => s !== 'source.hpeg');
  assert.deepEqual(scopesOf('%library # l\n%module A.B # c\n'), [
    ['%library', 'keyword.control.hpeg'],
    ['# l', 'comment.hpeg'],
    ['%module', 'keyword.control.hpeg'],
    ['A', 'variable.hpeg'],
    ['.', 'constant.language.hpeg'],
    ['B', 'variable.hpeg'],
    ['# c', 'comment.hpeg'],
  ]);
  assert.deepEqual(scopesOf('A <- x:B ^err @Pair\n'), [
    ['A', 'variable.hpeg'],
    ['<-', 'keyword.operator.hpeg'],
    ['x:', 'variable.hpeg'],
    ['B', 'variable.hpeg'],
    ['^err', 'constant.language.hpeg'],
    ['@Pair', 'entity.name.type.hpeg'],
  ]);
});
