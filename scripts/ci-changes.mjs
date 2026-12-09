import { execFileSync } from 'node:child_process';

// Whether a change needs the build and the tests (ADR 0101). A document is a
// path under the root docs/ or a path that ends with .md. The inputs are the
// documents that a build or a test reads; a change that makes a build or a
// test read another document adds it here, and a change that stops reading
// one removes it. A * matches one name without a /.
export const inputs = [
  'docs/syntax.md',
  'docs/syntax.en.md',
  'README.md',
  'README.ja.md',
  'editors/README.md',
  'conformance/commonmark/tabs/*.md',
  'docs/audits/2026-11-07-inj-module.hpeg.txt',
  'packages/*/CHANGELOG.md',
  'docs/budgets.md',
];

const escape = text => text.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
const patterns = inputs.map(input =>
  new RegExp(`^${input.split('*').map(escape).join('[^/]+')}$`));

const isDocument = path => path.startsWith('docs/') || path.endsWith('.md');
const isInput = path => patterns.some(pattern => pattern.test(path));

export function needsBuild(paths) {
  return paths.some(path => !isDocument(path) || isInput(path));
}

// Whether a pull request needs the check of the Lean proofs (ADR 0109): a
// path under verification/ that is not a document, or the workflow of the
// check itself. Other changes are checked by the nightly run on main.
export function needsProofs(paths) {
  return paths.some(path =>
    (path.startsWith('verification/') && !isDocument(path)) ||
    path === '.github/workflows/proofs.yml');
}

// Whether a change needs the conformance tests of the languages with the
// interpreter (ADR 0114): a path under conformance/ or packages/, one of
// their two scripts, or the workflow.
export function needsLanguages(paths) {
  return paths.some(path =>
    path.startsWith('conformance/') ||
    path.startsWith('packages/') ||
    path === 'scripts/conformance-languages.sh' ||
    path === 'scripts/fetch-conformance.sh' ||
    path === '.github/workflows/ci.yml');
}

const fail = message => {
  console.error(message);
  process.exitCode = 1;
};

if (import.meta.main) {
  const modes = { '--proofs': needsProofs, '--languages': needsLanguages };
  const mode = Object.hasOwn(modes, process.argv[2]) ? modes[process.argv[2]] : undefined;
  const decide = mode ?? needsBuild;
  const args = process.argv.slice(mode ? 3 : 2);
  if (args.length !== 2 || args.some(arg => arg === '')) {
    fail('Usage: node scripts/ci-changes.mjs [--proofs | --languages] <before> <after>');
  } else if (/^0{40}$/.test(args[0])) {
    // The first push of a branch has no commit before it.
    console.log('true');
  } else {
    try {
      const output = execFileSync(
        'git', ['diff', '--no-renames', '--name-only', '-z', args[0], args[1], '--'],
        { encoding: 'utf8', stdio: ['ignore', 'pipe', 'inherit'] });
      console.log(decide(output.split('\0').filter(Boolean)) ? 'true' : 'false');
    } catch (error) {
      fail(`git diff failed: ${error.message}`);
    }
  }
}
