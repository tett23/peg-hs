#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
# Include character decoding and the exact capture each predicate reads.
support=packages/peg-grammar/src/Peg/Grammar/SelfHostedSupport.hs
grammar=packages/peg-grammar/grammar/PegRules.hpeg
actual=$({
  sed -n '/^tokens ::/,/^nonEmptyRanges item =/p' "$support"
  sed -n '/^Escape <-/,/^ClassChar <-/p' "$grammar"
} | shasum -a 256 | cut -d ' ' -f 1)
[ "$actual" = 9252c155e981844b8e3dd7c34f504b54ddb314e8bcb5ace733574b1da50b0835 ] || { echo "review escape predicates for $grammar" >&2; exit 1; }
