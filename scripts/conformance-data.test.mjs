import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { dirname } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

// The data of the conformance tests is fetched, not committed (ADR 0123).
// Only the table of the character references of WHATWG stays committed.
const root = dirname(dirname(fileURLToPath(import.meta.url)));

test('ADR 0123 I1: git ls-files conformance/data returns only the paths under conformance/data/whatwg-entities/', () => {
  const paths = execFileSync('git', ['ls-files', 'conformance/data'], { cwd: root, encoding: 'utf8' })
    .split('\n')
    .filter(p => p !== '');
  assert.ok(paths.length > 0);
  assert.deepEqual(paths.filter(p => !p.startsWith('conformance/data/whatwg-entities/')), []);
});
