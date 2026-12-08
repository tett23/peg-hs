#!/bin/sh
# ADR 0097: Peg.Grammar.Check (with the functions of Peg.Grammar.Types and
# Peg.Grammar that it calls, classify and codeVariables among them) is
# translated into Lean from GHC's syntax tree by TranslateHaskell.hs, and the
# proofs CheckBridge, CheckBridgeValues, CheckBridgeFix, CheckBridgeGroups and
# CheckTranslatedProof show the translated `check` and `checkLibrary` equal to
# the model CheckGroupsModel on every grammar with distinct rule names. Pass
# the directory of the compiled Lean modules (check.sh's work directory, with
# HsPrelude, HsGraphProof and CheckGroupsTheorems compiled); the script writes
# CheckTranslated and the proofs there.
#
# Mutants: two changes of Check.hs outside the translator's subset (a tuple
# section, a library function outside the table) stop the translation; a
# change that drops a case of exprRefs translates and compiles, and the proof
# rejects it.
set -eu

cd "$(dirname "$0")/.."
lean_objects=${1:?pass the directory of the compiled Lean modules}
ghc=${GHC:-ghc-9.10.3}
[ "$($ghc --numeric-version)" = 9.10.3 ] || {
  echo 'GHC 9.10.3 is required' >&2
  exit 1
}
libdir=$("$ghc" --print-libdir)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM

# 1. The translator, with GHC's own front end.
mkdir -p "$work/build"
# The record updates of GHC's syntax tree miss its extension constructors.
"$ghc" -package ghc -O0 -Wall -Werror -Wno-incomplete-record-updates -outputdir "$work/build" \
  verification/TranslateHaskell.hs -o "$work/translate" > "$work/build.log" 2>&1 || {
  cat "$work/build.log" >&2
  exit 1
}
translate() {
  "$work/translate" "$libdir" "$1/peg-grammar/src" "$1/peg-grammar/src/Peg/Grammar/Check.hs" \
    CheckTranslated verification/translate-check.hints check checkLibrary
}

# 2. Translate the module, compile the translation and the proofs.
bridges="CheckBridge CheckBridgeValues CheckBridgeFix CheckBridgeGroups"
mkdir -p "$work/src"
cp -R packages/peg-grammar "$work/src/peg-grammar"
translate "$work/src" > "$lean_objects/CheckTranslated.lean"
(cd verification &&
  LEAN_PATH="$lean_objects" lean -DwarningAsError=true -R "$lean_objects" \
    -o "$lean_objects/CheckTranslated.olean" "$lean_objects/CheckTranslated.lean" &&
  for module in $bridges CheckTranslatedProof; do
    LEAN_PATH="$lean_objects" lean -DwarningAsError=true -o "$lean_objects/$module.olean" "$module.lean"
  done)

# 3. Mutants.
mutant() {
  rm -rf "$work/mutant"
  mkdir -p "$work/mutant"
  cp -R packages/peg-grammar "$work/mutant/peg-grammar"
  sed "$1" packages/peg-grammar/src/Peg/Grammar/Check.hs > "$work/mutant/peg-grammar/src/Peg/Grammar/Check.hs"
  if cmp -s packages/peg-grammar/src/Peg/Grammar/Check.hs "$work/mutant/peg-grammar/src/Peg/Grammar/Check.hs"; then
    echo "the mutant $2 changes nothing" >&2
    exit 1
  fi
}
rejected=0
mutant 's/^    refs = \[(l, n, length args) | /    refs = [fst ((, ()) (l, n, length args)) | /' tuple-section
if translate "$work/mutant" > "$work/mutant.lean" 2> "$work/mutant.err"; then
  echo 'the translator took a tuple section' >&2
  exit 1
fi
grep -q 'unsupported: a tuple section' "$work/mutant.err"
rejected=$((rejected + 1))
mutant 's/^    refs = \[(l, n, length args) | /    refs = init [(l, n, length args) | /' library
if translate "$work/mutant" > "$work/mutant.lean" 2> "$work/mutant.err"; then
  echo 'the translator took a library function outside its table' >&2
  exit 1
fi
grep -q 'unsupported: the name GHC.List.init' "$work/mutant.err"
rejected=$((rejected + 1))
# The case is replaced by a comment, so that the lines after it keep their
# numbers (the names of the lifted functions carry them).
mutant 's/^  EStar x -> exprRefs x$/  -- EStar x -> exprRefs x/' refs-star
translate "$work/mutant" > "$work/mutant/CheckTranslated.lean"
mkdir -p "$work/mutant/olean"
(cd verification &&
  LEAN_PATH="$work/mutant/olean:$lean_objects" lean -DwarningAsError=true -R "$work/mutant" \
    -o "$work/mutant/olean/CheckTranslated.olean" "$work/mutant/CheckTranslated.lean" &&
  LEAN_PATH="$work/mutant/olean:$lean_objects" lean -DwarningAsError=true \
    -o "$work/mutant/olean/CheckBridge.olean" CheckBridge.lean)
if (cd verification && LEAN_PATH="$work/mutant/olean:$lean_objects" lean -DwarningAsError=true \
  CheckBridgeValues.lean > "$work/mutant-proof.log" 2>&1); then
  echo 'the proof took exprRefs without its case for EStar' >&2
  exit 1
fi
grep -q 'exprRefs' "$work/mutant-proof.log" || {
  cat "$work/mutant-proof.log" >&2
  exit 1
}
rejected=$((rejected + 1))
printf 'Check.hs translated from the GHC syntax tree; %s mutants rejected.\n' "$rejected"
