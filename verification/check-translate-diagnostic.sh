#!/bin/sh
# root ADR 0138: the translator expands the pattern synonym
# Peg.Grammar.Diagnostic where it constructs a diagnostic, maps
# Peg.Grammar.diagLoc to the projection of the first field of DiagnosticWith,
# and stops on the matching side of the pattern synonym (a Diagnostic
# pattern, diagMessage). Pass the directory of the compiled Lean modules
# (check.sh's work directory, with HsPrelude compiled).
set -eu
cd "$(dirname "$0")/.."
lean_objects=${1:?pass the directory of compiled Lean modules}
ghc=${GHC:-ghc-9.10.3}
[ "$("$ghc" --numeric-version)" = 9.10.3 ] || {
  echo 'GHC 9.10.3 is required' >&2
  exit 1
}
libdir=$("$ghc" --print-libdir)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
mkdir -p "$work/build"
"$ghc" -package ghc -O0 -Wall -Werror -Wno-incomplete-record-updates \
  -outputdir "$work/build" verification/TranslateHaskell.hs -o "$work/translate" \
  > "$work/build.log" 2>&1 || { cat "$work/build.log" >&2; exit 1; }
: > "$work/empty.hints"
cp -R packages/peg-grammar/src "$work/src"
translate() {
  "$work/translate" "$libdir" "$work/src" "$work/src/DiagnosticProbe.hs" \
    DiagnosticTranslated "$work/empty.hints" "$@"
}
compile() {
  (cd verification && LEAN_PATH="$lean_objects" lean -DwarningAsError=true \
    -R "$(dirname "$1")" -o "$lean_objects/$(basename "$1" .lean).olean" "$1")
}
# The body of a translated definition: the lines after its header, up to
# the next blank line.
body() {
  sed -n "/^def $1 /,/^\$/p" "$2" | sed '1d;/^$/d'
}

cat > "$work/src/DiagnosticProbe.hs" <<'HS'
{-# LANGUAGE OverloadedStrings #-}
module DiagnosticProbe where

import Data.List (sortOn)
import Data.Text (Text)
import Peg.Grammar

constructed :: Diagnostic
constructed = Diagnostic (Loc 0 1 1) "missing %module directive"

parts :: Diagnostic
parts = DiagnosticWith (Loc 0 1 1) [Words "missing %module directive"]

sorted :: [Diagnostic] -> [Diagnostic]
sorted es = sortOn diagLoc es
HS
translate constructed parts sorted > "$lean_objects/DiagnosticTranslated.lean"
compile "$lean_objects/DiagnosticTranslated.lean"

# adr0138_i1_construct_diagnostic: Diagnostic l m is translated to the term
# of DiagnosticWith l [Words m].
expected='  (Diagnostic.DiagnosticWith (Loc.Loc (0 : Int) (1 : Int) (1 : Int)) [(MessagePart.Words "missing %module directive")])'
for name in constructed parts; do
  actual=$(body "$name" "$lean_objects/DiagnosticTranslated.lean")
  [ "$actual" = "$expected" ] || {
    echo "adr0138_i1_construct_diagnostic: the translation of $name is" >&2
    echo "$actual" >&2
    exit 1
  }
done

# adr0138_i2_diag_loc_projection: diagLoc is the projection of the first
# field of DiagnosticWith.
grep -Fx 'def Diagnostic.diagLoc : DiagnosticTranslated.Diagnostic → DiagnosticTranslated.Loc' \
  "$lean_objects/DiagnosticTranslated.lean" > /dev/null || {
  echo 'adr0138_i2_diag_loc_projection: no projection Diagnostic.diagLoc' >&2
  exit 1
}
grep -Fx '  | DiagnosticTranslated.Diagnostic.DiagnosticWith x _ => x' \
  "$lean_objects/DiagnosticTranslated.lean" > /dev/null || {
  echo 'adr0138_i2_diag_loc_projection: Diagnostic.diagLoc is not the first field' >&2
  exit 1
}
actual=$(body sorted "$lean_objects/DiagnosticTranslated.lean")
case "$actual" in
  *'Diagnostic.diagLoc'*) ;;
  *)
    echo 'adr0138_i2_diag_loc_projection: sortOn diagLoc does not use the projection' >&2
    echo "$actual" >&2
    exit 1
    ;;
esac
cat > "$lean_objects/DiagnosticCheck.lean" <<'LEAN'
import DiagnosticTranslated
open DiagnosticTranslated
example : constructed = parts := rfl
example (l : Loc) (m : List MessagePart) : Diagnostic.diagLoc (.DiagnosticWith l m) = l := rfl
LEAN
compile "$lean_objects/DiagnosticCheck.lean"

# adr0138_i3_match_diagnostic_unsupported: the matching side stops the
# translator, with the name in its diagnostic.
reject() {
  if translate "$1" > "$work/rejected.lean" 2> "$work/rejected.log"; then
    echo "adr0138_i3_match_diagnostic_unsupported: translated $1" >&2
    exit 1
  fi
  grep -F "unsupported: " "$work/rejected.log" | grep -F "$2" > /dev/null || {
    cat "$work/rejected.log" >&2
    exit 1
  }
}
cat >> "$work/src/DiagnosticProbe.hs" <<'HS'

matched :: Diagnostic -> Text
matched d = case d of Diagnostic _ m -> m

message :: Diagnostic -> Text
message d = diagMessage d
HS
reject matched 'Peg.Grammar.Diagnostic'
reject message 'diagMessage'
echo 'root ADR 0138: Diagnostic constructed, diagLoc projected, 2 matching uses rejected.'
