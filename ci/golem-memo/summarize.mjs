import {readdirSync, readFileSync} from 'node:fs';
import {join} from 'node:path';

const [dir, mode = 'samples'] = process.argv.slice(2);
const values = [];
for (const filename of readdirSync(dir).filter(name => name.endsWith('.tsv')).sort()) {
  const parts = filename.slice(0, -4).split('-');
  if (parts.length < 4) continue;
  const [version, size, caseName] = parts;
  const repetition = parts.at(-1);
  const log = readFileSync(join(dir, filename), 'utf8').trim().split('\n').slice(1);
  const findStage = name => log.find(row => row.startsWith(name + '\t'))?.split('\t').slice(1).map(Number);
  const root = findStage('root');
  const phase = parts.length === 5 ? 'convert' : 'walk';
  const tail = findStage(phase);
  const errors = findStage('errors')?.[0];
  const rts = readFileSync(join(dir, filename.replace(/\.tsv$/, '.rts')), 'utf8');
  const rss = Number(rts.match(/^\s*(\d+)\s+maximum resident set size/m)?.[1]);
  const maxLive = Number(rts.match(/^\s*([\d,]+) bytes maximum residency/m)?.[1]?.replaceAll(',', ''));
  const time = rts.match(/^\s*([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys/m)?.slice(1).map(Number);
  if (!root || !tail || !Number.isFinite(rss) || !Number.isFinite(maxLive) || !time) throw new Error('incomplete log: ' + filename);
  values.push([version, size, caseName, phase, repetition, errors,
    root[0], root[1], root[2], tail[0], tail[1], tail[2],
    root[0] + tail[0], root[1] + tail[1], root[2] + tail[2],
    maxLive, rss, ...time]);
}
const identity = ['version', 'codepoints', 'case', 'tail_phase'];
const metrics = ['root_ms','root_bytes','root_gc_ms','tail_ms','tail_bytes','tail_gc_ms',
  'total_ms','total_bytes','total_gc_ms','max_live_bytes','peak_rss_bytes','process_real_s','process_user_s','process_sys_s'];
const format = x => Number.isInteger(x) ? String(x) : x.toFixed(3);
if (mode === 'samples') {
  console.log([...identity, 'repetition', 'errors', ...metrics].join('\t'));
  for (const row of values) console.log(row.map(x => typeof x === 'number' ? format(x) : x).join('\t'));
} else if (mode === 'summary') {
  const groups = Map.groupBy(values, row => row.slice(0, 4).join('\t'));
  console.log([...identity, 'n', 'metric', 'median', 'min', 'max'].join('\t'));
  for (const [key, rows] of groups) {
    for (const [index, metric] of metrics.entries()) {
      const sorted = rows.map(row => row[index + 6]).sort((a,b) => a-b);
      const middle = Math.floor(sorted.length / 2);
      const median = sorted.length % 2 ? sorted[middle] : (sorted[middle-1] + sorted[middle]) / 2;
      console.log([key, rows.length, metric, format(median), format(sorted[0]), format(sorted.at(-1))].join('\t'));
    }
  }
} else {
  throw new Error('unknown mode');
}
