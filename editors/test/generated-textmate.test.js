import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { test } from 'node:test';
import oniguruma from 'vscode-oniguruma';
import textmate from 'vscode-textmate';

const peg = process.env.PEG_HS;
const skip = peg ? false : 'set PEG_HS to the absolute path of the built CLI';
const require = createRequire(import.meta.url);
const wasm = readFileSync(join(dirname(require.resolve('vscode-oniguruma')), 'onig.wasm'));
await oniguruma.loadWASM(wasm.buffer.slice(wasm.byteOffset, wasm.byteOffset + wasm.byteLength));

async function withGrammar(rules, input, check) {
  const directory = mkdtempSync(join(tmpdir(), 'peg-highlight-'));
  try {
    writeFileSync(join(directory, 'Fixture.hpeg'), '%module Fixture\n' + rules.join('\n') + '\n');
    writeFileSync(join(directory, 'input.txt'), input);
    const run = (...args) => {
      const result = spawnSync(peg, ['highlight', 'Fixture.hpeg', ...args], { cwd: directory, encoding: 'utf8' });
      if (result.error) throw result.error;
      return result;
    };
    const tm = run('--format', 'textmate');
    const reference = run('--format', 'ranges', '--input', 'input.txt');
    assert.equal(reference.status, 0, reference.stderr);
    const load = async () => {
      assert.equal(tm.status, 0, tm.stderr);
      const generated = readFileSync(join(directory, 'fixture.tmLanguage.json'), 'utf8');
      const registry = new textmate.Registry({
        onigLib: Promise.resolve({
          createOnigScanner: (patterns) => new oniguruma.OnigScanner(patterns),
          createOnigString: (value) => new oniguruma.OnigString(value),
        }),
        loadGrammar: async (scopeName) => {
          if (scopeName === 'source.fixture') return textmate.parseRawGrammar(generated, 'fixture.tmLanguage.json');
          if (scopeName === 'source.haskell') {
            return {
              scopeName,
              patterns: [{ match: 'a', name: 'variable.haskell' }],
            };
          }
          return null;
        },
      });
      return registry.loadGrammar('source.fixture');
    };
    await check({ tm, reference: reference.stdout, load, run, directory });
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
}

const pegHpeg = new URL('../../packages/peg-grammar/grammar/Peg.hpeg', import.meta.url);

function categoriesFor(language) {
  return new Map([
    ['keyword.control.' + language, 'keyword'],
    ['comment.' + language, 'comment'],
    ['string.quoted.' + language, 'string'],
    ['constant.numeric.' + language, 'number'],
    ['constant.language.' + language, 'constant'],
    ['keyword.operator.' + language, 'operator'],
    ['punctuation.' + language, 'punctuation'],
    ['entity.name.type.' + language, 'type'],
    ['entity.name.function.' + language, 'function'],
    ['variable.' + language, 'variable'],
    ['meta.embedded.haskell', 'embed:haskell'],
  ]);
}

function ranges(grammar, input, language = 'fixture') {
  const categories = categoriesFor(language);
  let state = textmate.INITIAL;
  let offset = 0;
  const lines = input.split('\n');
  const gathered = [];
  const recent = new Map();
  for (const [index, line] of lines.entries()) {
    const result = grammar.tokenizeLine(line, state);
    state = result.ruleStack;
    const original = index < lines.length - 1 ? line + '\n' : line;
    // tokenizeLine omits its synthetic line feed. The scope stack after
    // the line gives the scopes of the actual separator in the document.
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
        const category = categories.get(scope);
        if (!category) continue;
        const key = depth + ':' + category;
        present.add(key);
        const existing = recent.get(key);
        if (existing && existing.end === start) existing.end = end;
        else {
          const range = { start, end, category };
          gathered.push(range);
          recent.set(key, range);
        }
      }
      for (const key of recent.keys()) if (!present.has(key)) recent.delete(key);
    }
    offset += Buffer.byteLength(original);
  }
  return gathered
    .sort((a, b) => a.start - b.start || b.end - a.end)
    .map(({ start, end, category }) => start + ' ' + end + ' ' + category + '\n')
    .join('');
}

test('root ADR 0130 I1: reject direct and referenced newline lookahead, warn for inference', { skip }, async () => {
  for (const rule of ["Word <- 'if' &'\\nx'", "Word <- 'if' &Next\nNext <- '\\nx'"]) {
    await withGrammar(['%highlight Word keyword', rule], 'if\nx', ({ tm, reference }) => {
      assert.equal(reference, '0 2 keyword\n');
      assert.equal(tm.status, 1);
      assert.match(tm.stderr, /error: Word: .*line boundary/);
    });
  }
  await withGrammar(['%token Keyword', '%highlight Keep string', "Keyword <- 'if' &'\\nx'", "Keep <- 'x'"], 'if\nx',
    async ({ tm, reference, load }) => {
      assert.match(tm.stderr, /warning: Keyword: .*line boundary/);
      assert.equal(reference, '0 2 keyword\n3 4 string\n');
      assert.equal(ranges(await load(), 'if\nx'), '3 4 string\n');
    });
});

test('root ADR 0130 I1: a line guard must exclude carriage return as well as line feed', { skip }, async () => {
  const rules = ['%highlight Comment comment', "Comment <- '#' (!'\\n' .)*"];
  await withGrammar(rules, '#a\r\ny', ({ tm, reference }) => {
    assert.equal(reference, '0 3 comment\n');
    assert.equal(tm.status, 1);
    assert.match(tm.stderr, /error: Comment: .*line boundary/);
  });
  await withGrammar(['%highlight Comment comment', "Comment <- '#' (![\\r\\n] .)*"], '#a\ny',
    async ({ reference, load }) => {
      assert.equal(reference, '0 2 comment\n');
      assert.equal(ranges(await load(), '#a\ny'), reference);
    });
});

test('a nullable TextMate match cannot suppress a consuming candidate at the same position', { skip }, async () => {
  const rules = ['%highlight Word keyword', '%highlight Tick punctuation', "Word <- 'x'?", "Tick <- 'b'"];
  await withGrammar(rules, 'b', ({ tm, reference }) => {
    assert.equal(reference, '0 1 punctuation\n');
    assert.equal(tm.status, 1);
    assert.match(tm.stderr, /error: Word: .*empty match/);
  });
});

test('root ADR 0130 I2: same-line lookahead and closed multiline regions agree byte for byte', { skip }, async () => {
  const input = 'あif iffy\n/* 😀\nend */\n{% a\nb %}';
  await withGrammar([
    '%highlight Keyword keyword', '%highlight Comment comment', '%highlight Code embed haskell',
    "Keyword <- 'if' ![a-z]", "Comment <- '/*' (!'*/' .)* '*/'", "Code <- '{%' (!'%}' .)* '%}'",
  ], input, async ({ reference, load, run, directory }) => {
    assert.match(reference, /^3 5 keyword\n/);
    assert.equal(ranges(await load(), input), reference);
    const generated = readFileSync(join(directory, 'fixture.tmLanguage.json'));
    assert.equal(run('--format', 'textmate').status, 0);
    assert.deepEqual(readFileSync(join(directory, 'fixture.tmLanguage.json')), generated);
  });
});

test('root ADR 0130 I3: a missing closing delimiter only keeps the TextMate range', { skip }, async () => {
  const input = 'x/* あ\nmissing';
  await withGrammar(['%highlight Comment comment', "Comment <- '/*' (!'*/' .)* '*/'"], input, async ({ reference, load }) => {
    assert.equal(reference, '');
    assert.equal(ranges(await load(), input), '1 15 comment\n');
  });
});

test('root ADR 0130 I5: distinguish labelled and normal failure', { skip }, async () => {
  for (const labelled of [true, false]) {
    const rule = labelled ? "Word <- ('a' ^bad) / 'b'" : "Word <- 'a' / 'b'";
    await withGrammar(['%highlight Word keyword', '%highlight Fallback string', rule, "Fallback <- 'b'"], 'b',
      async ({ tm, reference, load }) => {
        assert.equal(reference, labelled ? '0 1 string\n' : '0 1 keyword\n');
        if (labelled) {
          assert.equal(tm.status, 1);
          assert.match(tm.stderr, /error: Word: .*labelled failure/);
        } else {
          assert.equal(ranges(await load(), 'b'), reference);
        }
      });
  }
});

test('a multiline embedded body that can consume its own delimiter is rejected', { skip }, async () => {
  const rules = ['%highlight Code embed plain', "Code <- '{' ('}\\nx' / !'}' .)* '}'"];
  const inputs = new Map([
    ['{}\nx}', '0 1 punctuation\n1 4 embed:plain\n4 5 punctuation\n'],
    ['{}\ny}', '0 1 punctuation\n1 2 punctuation\n'],
  ]);
  for (const [input, expected] of inputs) {
    await withGrammar(rules, input, ({ tm, reference }) => {
      assert.equal(reference, expected);
      assert.equal(tm.status, 1);
      assert.match(tm.stderr, /error: Code: .*closing delimiter/);
    });
  }
});

test('root ADR 0143 I3, I4, A2: Peg.hpeg TextMate grammar matches --format ranges on boundaries and itself', { skip }, async () => {
  const directory = mkdtempSync(join(tmpdir(), 'peg-highlight-self-'));
  try {
    const grammarPath = join(directory, 'hpeg.tmLanguage.json');
    const tm = spawnSync(peg, ['highlight', pegHpeg.pathname, '--name', 'hpeg', '--format', 'textmate', '-o', grammarPath], {
      cwd: directory,
      encoding: 'utf8',
    });
    assert.equal(tm.status, 0, tm.stderr);
    const generated = readFileSync(grammarPath, 'utf8');
    const registry = new textmate.Registry({
      onigLib: Promise.resolve({
        createOnigScanner: (patterns) => new oniguruma.OnigScanner(patterns),
        createOnigString: (value) => new oniguruma.OnigString(value),
      }),
      loadGrammar: async (scopeName) => {
        if (scopeName === 'source.hpeg') return textmate.parseRawGrammar(generated, 'hpeg.tmLanguage.json');
        if (scopeName === 'source.haskell') {
          return { scopeName, patterns: [{ match: '\\bcase\\b', name: 'keyword.control.haskell' }] };
        }
        return null;
      },
    });
    const grammar = await registry.loadGrammar('source.hpeg');

    const checkInput = (label, input) => {
      const inputPath = join(directory, 'input.txt');
      writeFileSync(inputPath, input);
      const ref = spawnSync(peg, ['highlight', pegHpeg.pathname, '--format', 'ranges', '--input', inputPath], {
        cwd: directory,
        encoding: 'utf8',
      });
      assert.equal(ref.status, 0, ref.stderr);
      assert.equal(ranges(grammar, input, 'hpeg'), ref.stdout, label);
    };

    const mergeAdjacent = (output) => {
      const merged = [];
      for (const line of output.split('\n').filter(Boolean)) {
        const [s, e, cat] = line.split(' ');
        const start = Number(s);
        const end = Number(e);
        const prev = merged.at(-1);
        if (prev && prev.end === start && prev.cat === cat) prev.end = end;
        else merged.push({ start, end, cat });
      }
      return merged.map(({ start, end, cat }) => `${start} ${end} ${cat}\n`).join('');
    };

    checkInput('unicode escape', "A <- '\\u{41}'");
    checkInput('invalid escape', "A <- '\\q'");
    checkInput('character class', 'A <- [a-z]');
    checkInput('unterminated literal', "A <- 'abc");
    checkInput('unterminated class', 'A <- [a-z');
    checkInput('nested braces and string in Action', 'A <- { case x of { "}" -> 1 } }');

    const selfSrc = readFileSync(pegHpeg, 'utf8');
    const selfRef = spawnSync(peg, ['highlight', pegHpeg.pathname, '--format', 'ranges', '--input', pegHpeg.pathname], {
      cwd: directory,
      encoding: 'utf8',
    });
    assert.equal(selfRef.status, 0, selfRef.stderr);
    assert.equal(ranges(grammar, selfSrc, 'hpeg'), mergeAdjacent(selfRef.stdout), 'Peg.hpeg itself');
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});
