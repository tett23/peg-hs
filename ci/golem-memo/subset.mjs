import {readFileSync,writeFileSync} from 'node:fs';

const [mode, input, output] = process.argv.slice(2);
const source = readFileSync(input, 'utf8');
const hot = new Set(['Text*1', 'Ws*1', 'Blocks*1']);
const selection = {
  head: () => false,
  textws: name => name === 'Text*1' || name === 'Ws*1',
  text: name => name === 'Text*1',
  ws: name => name === 'Ws*1',
  blocks: name => name === 'Blocks*1',
  hot: name => hot.has(name),
  other: name => !hot.has(name),
  all: () => true,
};
const selected = selection[mode];
if (!selected) throw new Error('unknown mode: ' + mode);
const names = [];
const rewritten = source.replace(/\(PegRt\.(many1?MemoS) \([^\n()]+\) "([^"]+)"\)/g, (full, runner, name) => {
  names.push(name);
  return selected(name) ? '(PegRt.' + runner.replace('Memo', '') + ')' : full;
});
if (names.length !== 64 || new Set(names).size !== 64 || [...hot].some(name => !names.includes(name))) {
  throw new Error('unexpected repetition inventory');
}
writeFileSync(output, rewritten);
for (const name of names) console.log(name + '\t' + (selected(name) ? 'loop' : 'memo'));
