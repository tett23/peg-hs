#!/bin/sh
# Measure total skipped tests across all Haskell and Node.js test suites
# (ADR 0151). Outputs the total skip count as a single non-negative integer
# on the last line of standard output.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

fetch_conformance=${PEGHS_FETCH_CONFORMANCE:-"$root/scripts/fetch-conformance.sh"}
build_peghs=${PEGHS_BUILD_PEGHS:-"$root/scripts/build-peghs.sh"}

for lang in json toml lua commonmark; do
  "$fetch_conformance" "$lang" >&2
done

suites="
  peg-grammar:test:peg-grammar-test
  peg-conformance:test:lua-conformance
  peg-conformance:test:toml-conformance
  peg-conformance:test:json-conformance
  peg-conformance:test:commonmark-conformance
  peg-conformance:test:complexity
  peg-cli:test:peg-cli-test
  peg-lsp:test:peg-lsp-test
  peg-codegen:test:peg-codegen-test
  peg-runtime:test:peg-runtime-test
  peg-wasm:test:peg-wasm-test
"

# shellcheck disable=SC2086
cabal build $suites exe:peg-hs peg-clib >&2

PEG_HS=$(cabal list-bin exe:peg-hs)
export PEG_HS

libpeghs="$work/libpeghs"
"$build_peghs" "$libpeghs" >&2
LIBPEGHS="$libpeghs"
export LIBPEGHS

# shellcheck disable=SC2086
cabal test -j1 --test-show-details=direct $suites > "$work/haskell.log" 2>&1 || {
  cat "$work/haskell.log" >&2
  exit 1
}

node --test --test-reporter=tap scripts/*.test.mjs > "$work/scripts.tap" || {
  cat "$work/scripts.tap" >&2
  exit 1
}

(
  cd "$root/editors"
  if [ ! -d node_modules ]; then
    npm ci >&2 || exit 1
  fi
  PATH="$PWD/node_modules/.bin:$PATH"
  export PATH
  npm run test:tree-sitter >&2 || exit 1
  node --test --test-reporter=tap test/*.test.js > "$work/editors.tap" || exit 1
) || {
  if [ -f "$work/editors.tap" ]; then
    cat "$work/editors.tap" >&2
  fi
  exit 1
}

node "$root/scripts/test-skip-count.mjs" "$work/haskell.log" "$work/scripts.tap" "$work/editors.tap"
