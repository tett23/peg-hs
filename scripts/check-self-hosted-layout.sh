#!/bin/sh
# The two maintained metagrammars share one library and the same start rule.
set -eu
cd "$(dirname "$0")/.."

grammar=packages/peg-grammar/grammar
if [ -n "$(git ls-files -- "$grammar/SyntaxVariant.txt")" ]; then
  echo 'ADR 0125 I3: SyntaxVariant.txt is still tracked' >&2
  exit 1
fi
git ls-files --error-unmatch -- "$grammar/PegRules.hpeg" "$grammar/PegSyntax.hpeg" >/dev/null
if grep -E '>[[:space:]]*grammar/PegSyntax\.hpeg' scripts/regen-fixtures.sh; then
  echo 'ADR 0125 I3: regeneration writes PegSyntax.hpeg' >&2
  exit 1
fi
file_rule() {
  [ "$(grep -c '^File ::' "$1")" -eq 1 ] || return 1
  [ "$(grep -c '^File <-' "$1")" -eq 1 ] || return 1
  sed -n -e '/^File ::/p' -e '/^File <-/p' "$1"
}
if ! typed_file=$(file_rule "$grammar/Peg.hpeg") ||
   ! syntax_file=$(file_rule "$grammar/PegSyntax.hpeg") ||
   [ "$typed_file" != "$syntax_file" ]; then
  echo 'Peg.hpeg and PegSyntax.hpeg must define the same File rule' >&2
  exit 1
fi
printf '%s\n' 'ADR 0125 I3: regeneration leaves both metagrammar sources intact'
