#!/bin/sh
set -eu

: "${LEAN_PATH:?set LEAN_PATH to the shared Lean object directory}"

rules="packages/peg-grammar/grammar/PegRules.hpeg"
[ "$(grep -c '^InlineSp <-' "$rules")" -eq 1 ]
[ "$(grep -c '^Comment <-' "$rules")" -eq 1 ]
grep -Fqx "InlineSp <- [ \\t]*" "$rules"
grep -Fqx "Comment <- '#' (!'\\n' .)*" "$rules"

for grammar in Peg PegSyntax; do
  source="packages/peg-grammar/grammar/$grammar.hpeg"
  grep -Fqx "%import PegRules.hpeg" "$source"
  [ "$(grep -c '^InlineSp <-' "$source")" -eq 0 ]
  [ "$(grep -c '^Comment <-' "$source")" -eq 0 ]
done

(cd verification && lean -DwarningAsError=true Lexical.lean)
