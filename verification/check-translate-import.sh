#!/bin/sh
# ADR 0097: ruleRefs, relocateRule and directiveRules of Peg.Grammar.Import
# are translated into Lean from GHC's syntax tree by TranslateHaskell.hs, with
# the types of the translation of Assemble.hs (translate-import.hints), and
# PublicImportProof shows that Rule.refs, Rule.relocate and directiveNames of
# PublicGeneration agree with them on every rule and grammar. Pass the
# directory of the compiled Lean modules (check.sh's work directory, with
# AssembleTranslated and PublicGeneration compiled).
#
# Mutants: a change of relocateRule that leaves a location in its file, a
# change of ruleRefs that drops the names of template calls and a change of
# directiveRules that drops the entries translate and compile, and the proof
# rejects each.
set -eu

cd "$(dirname "$0")/.."
lean_objects=${1:?pass the directory of the compiled Lean modules}
ghc=${GHC:-ghc-9.10.3}
[ "$("$ghc" --numeric-version)" = 9.10.3 ] || {
  echo 'GHC 9.10.3 is required' >&2
  exit 1
}
libdir=$("$ghc" --print-libdir)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM

mkdir -p "$work/build"
"$ghc" -package ghc -O0 -Wall -Werror -Wno-incomplete-record-updates -outputdir "$work/build" \
  verification/TranslateHaskell.hs -o "$work/translate" > "$work/build.log" 2>&1 || {
  cat "$work/build.log" >&2
  exit 1
}
# Import.hs imports the parser, whose generated module imports the runtime.
translate() {
  "$work/translate" "$libdir" "$1/peg-grammar/src:$1/peg-runtime/src" \
    "$1/peg-grammar/src/Peg/Grammar/Import.hs" ImportTranslated verification/translate-import.hints \
    ruleRefs relocateRule directiveRules inFile
}

mkdir -p "$work/src"
cp -R packages/peg-grammar packages/peg-runtime "$work/src/"
translate "$work/src" > "$lean_objects/ImportTranslated.lean"
(cd verification &&
  LEAN_PATH="$lean_objects" lean -DwarningAsError=true -R "$lean_objects" \
    -o "$lean_objects/ImportTranslated.olean" "$lean_objects/ImportTranslated.lean" &&
  LEAN_PATH="$lean_objects" lean -DwarningAsError=true \
    -o "$lean_objects/PublicImportProof.olean" PublicImportProof.lean)

rejected=0
mutant() {
  rm -rf "$work/mutant"
  mkdir -p "$work/mutant/olean"
  cp -R packages/peg-grammar packages/peg-runtime "$work/mutant/"
  sed "$1" packages/peg-grammar/src/Peg/Grammar/Import.hs > "$work/mutant/peg-grammar/src/Peg/Grammar/Import.hs"
  if cmp -s packages/peg-grammar/src/Peg/Grammar/Import.hs "$work/mutant/peg-grammar/src/Peg/Grammar/Import.hs"; then
    echo "the mutant $2 changes nothing" >&2
    exit 1
  fi
  translate "$work/mutant" > "$work/mutant/ImportTranslated.lean"
  (cd verification &&
    LEAN_PATH="$work/mutant/olean:$lean_objects" lean -DwarningAsError=true -R "$work/mutant" \
      -o "$work/mutant/olean/ImportTranslated.olean" "$work/mutant/ImportTranslated.lean")
  if (cd verification && LEAN_PATH="$work/mutant/olean:$lean_objects" lean -DwarningAsError=true \
    PublicImportProof.lean > "$work/mutant-proof.log" 2>&1); then
    echo "the proof took the mutant $2" >&2
    exit 1
  fi
  grep -q '^PublicImportProof.lean:[0-9]*:[0-9]*: error' "$work/mutant-proof.log" || {
    cat "$work/mutant-proof.log" >&2
    exit 1
  }
  rejected=$((rejected + 1))
}
mutant 's/^      ELabel l x n -> ELabel (at l) (expr x) n$/      ELabel l x n -> ELabel l (expr x) n/' relocate-label
mutant 's/^      ETemplate _ n args _ -> n : concatMap exprRefs args$/      ETemplate _ _ args _ -> concatMap exprRefs args/' refs-template
mutant 's/(grammarEntries g ++ grammarNoMemo g/(grammarNoMemo g/' directive-entries
printf 'Import.hs translated from the GHC syntax tree; %s mutants rejected.\n' "$rejected"
