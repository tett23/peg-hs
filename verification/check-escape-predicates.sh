#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
# Include character decoding and the exact capture each predicate reads.
support=packages/peg-grammar/src/Peg/Grammar/SelfHostedSupport.hs
grammar=packages/peg-grammar/grammar/PegRules.hpeg
# Top-level Haskell comments document the pinned helper code.
actual=$({
  sed -n '/^tokens ::/,/^nonEmptyRanges item =/{ /^--[[:space:]]/!p; }' "$support"
  sed -n '/^Escape <-/,/^ClassChar <-/p' "$grammar"
} | shasum -a 256 | cut -d ' ' -f 1)
[ "$actual" = a5561d3530ff3b64827183d9e84dd87c2021cb5d63e91a42dd4bea3b103ba746 ] || { echo "review escape predicates for $grammar" >&2; exit 1; }
