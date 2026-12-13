#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
support=packages/peg-grammar/src/Peg/Grammar/SelfHostedSupport.hs
grammar=packages/peg-grammar/grammar/PegRules.hpeg
# Top-level Haskell comments document the pinned helper code.
actual=$({
  sed -n '/^paramFormMessage ::/,/^param l c =/{ /^--[[:space:]]/!p; }' "$support"
  sed -n -e '/^ParamChunk <-/p' -e '/^TypeText <-/p' -e '/^ArgChunk <-/p' "$grammar"
  sed -n -e '/^isIdentStart ::/,/^  Nothing -> False$/p' -e '/^toParam ::/,/^  _ -> Left /p' \
    packages/peg-grammar/src/Peg/Grammar/Assemble.hs
} | shasum -a 256 | cut -d ' ' -f 1)
[ "$actual"  = 1cd290539739bbfb454b333ad608887290425eecc2936bd0723b3cac9769b23b ] || { echo "review parameter predicates for $grammar" >&2; exit 1; }
