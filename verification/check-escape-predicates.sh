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
[ "$actual" = da036dd8ea7d86d32bab8ff426b6b2c75ac5c5c73e6891f0184c51675b70ca1a ] || { echo "review escape predicates for $grammar" >&2; exit 1; }
