import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const TASTY_SKIP_RE = /^[ \t]*skipped:/;
const TAP_SKIP_RE = /^[ \t]*(?:not )?ok\b.*[^\\]# SKIP\b/;

/**
 * Counts skipped test lines across Tasty (`skipped:`) and Node TAP (`# SKIP`) output.
 * @param {string} text
 * @returns {number}
 */
export function countSkips(text) {
  let count = 0;
  for (const line of text.split(/\r?\n/)) {
    if (TASTY_SKIP_RE.test(line) || TAP_SKIP_RE.test(line)) {
      count += 1;
    }
  }
  return count;
}

function main(argv) {
  let failOnSkip = false;
  const files = [];
  for (const arg of argv) {
    if (arg === '--fail-on-skip') {
      failOnSkip = true;
    } else {
      files.push(arg);
    }
  }

  let total = 0;
  if (files.length === 0) {
    total = countSkips(readFileSync(0, 'utf8'));
  } else {
    for (const file of files) {
      total += countSkips(readFileSync(file, 'utf8'));
    }
  }

  process.stdout.write(`${total}\n`);
  if (failOnSkip && total > 0) {
    process.exitCode = 1;
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main(process.argv.slice(2));
}
