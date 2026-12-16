#!/bin/sh
# Run from any directory. The Lean modules are compiled into a fresh directory.
set -eu

cd "$(dirname "$0")"
toolchain=$(cat lean-toolchain)
version=$(lean --version)
case "$version" in
  "Lean (version ${toolchain#leanprover/lean4:v},"*) ;;
  *) echo "Expected $toolchain; found $version" >&2; exit 1 ;;
esac
./check-audit-coverage.sh
# CHECK_WORK names an empty directory to keep the compiled modules in (for
# proof-graph.sh); without it, a fresh directory is removed on exit.
if [ -n "${CHECK_WORK:-}" ]; then
  mkdir -p "$CHECK_WORK"
  work=$(cd "$CHECK_WORK" && pwd)
else
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
fi
export LEAN_PATH="$work"
./check-strict-label-observation.sh "$work"

runghc-9.10.3 -Werror ExtractReservedWords.hs ../packages/peg-grammar/src/Peg/Grammar.hs > "$work/GrammarReservedWords.lean"
lean -DwarningAsError=true -R "$work" -o "$work/GrammarReservedWords.olean" "$work/GrammarReservedWords.lean"

for module in Guard LineIndex Parsing Header Lexical Nullable Reachable Literal Signatures File Consumption CallOrder RecursiveEval Whitespace TemplateQueue TemplateLocation TemplateSubstitution TemplateExpansion TemplateExpansionFresh TemplateExpansionWhole Pipeline DirectiveNames AssembleValidationHelpers DirectiveHex BoundedDecimal AssembleChars GeneralCategory UpperCase AssemblePredicates AssembleBindings AssembleValidation NestedBindings DirectiveStringDiagnostic DirectiveDuplicates Pragmas RenderExpression RuleRejection RuleRejectionRefs RuleRejectionRepeat RuleRejectionNullable ExpressionDepth EscapePredicates ParameterPredicates SemanticPredicates CapturedPredicates ImportResolution InnerGeneration InnerUnicode PublicParsing LabelPropagation HsPrelude LabelCheckCharSet LabelCheckModel LabelCheckTermination LabelCheckTheorems CheckGroupsModel CheckGroupsReach CheckGroupsTheorems HsGraphProof; do
  lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
done
# Peg.Grammar.Labels translated from GHC's syntax tree (TranslateHaskell.hs)
# and proved equal to LabelCheckModel (LabelsTranslatedProof, LabelsBridge,
# LabelsBridgeSim, LabelsBridgeCheck).
./check-translate-labels.sh "$work"
# The pattern synonym Peg.Grammar.Diagnostic and diagLoc (root ADR 0138).
./check-translate-diagnostic.sh "$work"
./check-uppercase.sh "$work"
./check-translate-infinite-head.sh "$work"
./check-translate-template-state.sh "$work"
./check-translate-monad.sh "$work"
./check-translate-templates.sh "$work"
# Peg.Grammar.Assemble translated from GHC's syntax tree and proved equal to
# the AssembleValidation models (AssembleTranslatedProof).
./check-translate-assemble.sh "$work"
# Peg.Grammar.Check translated from GHC's syntax tree and proved equal to
# CheckGroupsModel (CheckTranslatedProof).
./check-translate-check.sh "$work"
runghc-9.10.3 -Werror ExtractSimpleEscapes.hs ../packages/peg-grammar/src/Peg/Grammar/Assemble.hs > "$work/TranslatedEscapes.lean"
lean -DwarningAsError=true -R "$work" -o "$work/TranslatedEscapes.olean" "$work/TranslatedEscapes.lean"
lean -DwarningAsError=true -o "$work/SimpleEscapeProof.olean" SimpleEscapeProof.lean
lean -DwarningAsError=true -o "$work/DirectiveDecode.olean" DirectiveDecode.lean
runghc-9.10.3 -Werror ExtractTabstop.hs ../packages/peg-grammar/src/Peg/Grammar/Assemble.hs > "$work/TranslatedTabstop.lean"
lean -DwarningAsError=true -R "$work" -o "$work/TranslatedTabstop.olean" "$work/TranslatedTabstop.lean"
lean -DwarningAsError=true -o "$work/TabstopProof.olean" TabstopProof.lean
cd ..
verification/check-guard.sh
verification/check-expression-depth.sh
verification/check-escape-predicates.sh
verification/check-parameter-predicates.sh
verification/check-semantic-predicates.sh "$work"
# The line lookup proof follows the inclusive upper-midpoint binary search.
sed -n -e '/^lineIndex t =/,/^$/p' -e '/^lineOf arr off =/,/^$/p' -e '/^posIn input index off =/,$p' packages/peg-runtime/src/Peg/Runtime/Position.hs |
  diff -u - verification/line-of.source
runghc-9.10.3 -Wall -Werror -ipackages/peg-runtime/src verification/CheckLineIndex.hs
verification/check-header.sh
verification/check-lexical.sh
verification/check-whitespace.sh
verification/check-template-substitution.sh
verification/check-template-expansion-fresh.sh
verification/check-template-queue.sh "$work"
verification/check-template-expansion-whole.sh
verification/check-nullable.sh "$work"
verification/check-reachable.sh
verification/check-import-resolution.sh
verification/check-literal.sh "$work"
verification/check-pragmas.sh "$work"
verification/check-render-expression.sh "$work"
verification/check-no-record.sh
verification/check-pipeline.sh
verification/check-public-parsing.sh "$work"
verification/check-assemble-validation.sh
verification/check-assemble-validation-helpers.sh
verification/check-assemble-predicates.sh "$work"
verification/check-label-check.sh "$work"
verification/check-check-groups.sh "$work"
verification/check-directive-comment.sh "$work"
verification/check-rule-rejection.sh
verification/check-rule-rejection-nullable.sh
verification/check-inner-generation.sh
verification/check-inner-unicode.sh
MEMO_PROOF_DIR="$work" verification/check-memo-tables.sh

extract_file() {
  "${CABAL:-cabal}" exec -v0 -- runghc-9.10.3 -iverification -package=peg-grammar verification/ExtractFile.hs "$@"
}
extract_file packages/peg-grammar/grammar/Peg.hpeg packages/peg-grammar/grammar/PegSyntax.hpeg > "$work/FileTrees.lean"
(cd verification && lean -DwarningAsError=true -R "$work" -o "$work/FileTrees.olean" "$work/FileTrees.lean" &&
  lean -DwarningAsError=true CheckEmpty.lean)
verification/check-call-order.sh "$work"
verification/check-memo-meta.sh "$work"
verification/check-concrete-terminals.sh "$work"
verification/check-runtime-core.sh "$work"
# Peg.Grammar.SelfHosted translated from GHC's syntax tree, with the runtime
# table of HsPegRuntime.lean (SelfHostedTranslatedProof).
verification/check-translate-selfhosted.sh "$work"
mkdir "$work/meta-cases"
"${CABAL:-cabal}" exec -v0 -- runghc-9.10.3 -package=peg-grammar verification/MetaExecutionCases.hs "$work/meta-cases" > "$work/meta-results"
(cd verification && lean -DwarningAsError=true -o "$work/MetagrammarPredicates.olean" MetagrammarPredicates.lean &&
  lean -DwarningAsError=true -o "$work/PredicateBindings.olean" PredicateBindings.lean &&
  ./check-env-projection.sh "$work" &&
  lean -DwarningAsError=true -o "$work/MetaExecution.olean" MetaExecution.lean &&
  lean -DwarningAsError=true -o "$work/NomemoSuffix.olean" NomemoSuffix.lean &&
  lean -DwarningAsError=true -o "$work/ScopedEnv.olean" ScopedEnv.lean &&
  lean -DwarningAsError=true -o "$work/LoopBindings.olean" LoopBindings.lean &&
  lean -DwarningAsError=true -o "$work/EnvRunCongruence.olean" EnvRunCongruence.lean &&
  lean -DwarningAsError=true EnvRunCongruenceTests.lean &&
  lean -DwarningAsError=true -o "$work/MetaEnvCompatible.olean" MetaEnvCompatible.lean &&
  lean -DwarningAsError=true MetaEnvCompatibleTests.lean &&
  lean -DwarningAsError=true -o "$work/MemoKeyEnvironment.olean" MemoKeyEnvironment.lean &&
  lean -DwarningAsError=true MemoKeyEnvironmentTests.lean &&
  lean -DwarningAsError=true -o "$work/NoArgInputReads.olean" NoArgInputReads.lean &&
  lean -DwarningAsError=true NoArgInputReadsTests.lean &&
  lean -DwarningAsError=true -o "$work/VerbatimScan.olean" VerbatimScan.lean &&
  lean -DwarningAsError=true -o "$work/VerbatimRule.olean" VerbatimRule.lean &&
  lean -DwarningAsError=true -o "$work/PrefixReplay.olean" PrefixReplay.lean &&
  lean -DwarningAsError=true -o "$work/WindowReplay.olean" WindowReplay.lean &&
  lean -DwarningAsError=true -o "$work/WindowReads.olean" WindowReads.lean &&
  lean -DwarningAsError=true -o "$work/FastWindow.olean" FastWindow.lean &&
  lean -DwarningAsError=true FastWindowTests.lean &&
  lean -DwarningAsError=true -o "$work/ItemWindow.olean" ItemWindow.lean &&
  lean -DwarningAsError=true -o "$work/InitialWhitespace.olean" InitialWhitespace.lean &&
  lean -DwarningAsError=true -o "$work/InitialWhitespaceCall.olean" InitialWhitespaceCall.lean &&
  lean -DwarningAsError=true -o "$work/FileTopItems.olean" FileTopItems.lean &&
  lean -DwarningAsError=true -o "$work/FileEnd.olean" FileEnd.lean &&
  lean -DwarningAsError=true -o "$work/FileItemChain.olean" FileItemChain.lean &&
  lean -DwarningAsError=true -o "$work/FileEntry.olean" FileEntry.lean &&
  lean -DwarningAsError=true -o "$work/TotalFile.olean" TotalFile.lean &&
  lean -DwarningAsError=true -o "$work/FileTops.olean" FileTops.lean &&
  lean -DwarningAsError=true -o "$work/SelfHostedRuntime.olean" SelfHostedRuntime.lean &&
  lean -DwarningAsError=true -o "$work/SelfHostedMemo.olean" SelfHostedMemo.lean &&
  ./check-file-tops.sh "$work" &&
  ./check-strict-file.sh "$work" &&
  lean -DwarningAsError=true -o "$work/FileExamples.olean" FileExamples.lean &&
  ./check-file-items.sh "$work" &&
  lean -DwarningAsError=true --run CheckMetaExecution.lean --compare "$work/meta-results" &&
  lean -DwarningAsError=true --run CheckMetaExecution.lean ../packages/peg-grammar/grammar/Peg.hpeg ../packages/peg-grammar/grammar/PegSyntax.hpeg &&
  ./check-file-certificates.sh "$work")

# Each edited hpeg must still parse and translate. Only the Lean certificate fails.
reject_mutation() {
  grammar=$1
  edit=$2
  expected=$3
  dir=packages/peg-grammar/grammar
  if [ "$grammar" = PegRules ]; then
    cp "$dir/Peg.hpeg" "$work/Mutant.hpeg"
    sed "$edit" "$dir/PegRules.hpeg" > "$work/PegRules.hpeg"
  else
    cp "$dir/PegRules.hpeg" "$work/PegRules.hpeg"
    sed "$edit" "$dir/$grammar.hpeg" > "$work/Mutant.hpeg"
  fi
  extract_file "$work/Mutant.hpeg" > "$work/Mutant.lean"
  if (cd verification && lean "$work/Mutant.lean") > "$work/mutant.log" 2>&1; then
    echo "invariant1: Lean accepted the mutation $edit" >&2
    exit 1
  fi
  grep -Fq "$expected" "$work/mutant.log" || { cat "$work/mutant.log" >&2; exit 1; }
}
reject_mutation Peg 's/^File <- Ws TopItem\* (!\.) \^top$/File <- Ws TopItem*/' 'fileExpr ws item'
reject_mutation PegRules 's/^Verbatim <-.*/Verbatim <- Here/' 'run (ruleTopItem rest) []'
reject_mutation PegSyntax 's/^TopItem <- \&\. /TopItem <- /' 'run (ruleTopItem rest) []'
reject_mutation PegRules 's/^Ws <-.*/Ws <- SpaceChar \/ Comment/' 'run (ruleWs rest) []'
"${CABAL:-cabal}" exec -v0 -- runghc-9.10.3 -iverification -package=peg-grammar \
  verification/ExtractSignatures.hs \
  packages/peg-grammar/grammar/Peg.hpeg \
  packages/peg-grammar/grammar/PegSyntax.hpeg \
  packages/peg-codegen/test/fixtures/Templates.hpeg > "$work/ExtractedSignatures.lean"
(cd verification && lean -DwarningAsError=true -R "$work" -o "$work/ExtractedSignatures.olean" "$work/ExtractedSignatures.lean")
cp "$work/ExtractedSignatures.lean" "$work/InvalidSignatures.lean"
cat >> "$work/InvalidSignatures.lean" <<'SOURCE'
namespace Grammar1
theorem invariant2_missing_reference_must_fail :
    WellFormed definitions (references ++ [(0, 0)]) := by
  exact (invariant2_signatures _ _).mp (by decide)
end Grammar1
SOURCE
if (cd verification && lean -DwarningAsError=true "$work/InvalidSignatures.lean") > "$work/invalid-signatures.log" 2>&1; then
  echo 'invariant2: Lean unexpectedly accepted an undefined rule reference' >&2
  exit 1
fi
[ "$(grep -c 'error:' "$work/invalid-signatures.log")" -eq 1 ] &&
grep -Fq 'Tactic `decide` proved that the proposition' "$work/invalid-signatures.log" &&
grep -Fq 'accepts definitions (references ++ [(0, 0)]) = true' "$work/invalid-signatures.log" &&
grep -Fq 'is false' "$work/invalid-signatures.log" || {
  cat "$work/invalid-signatures.log" >&2
  exit 1
}
# The boundary rows of ADR 0097: Boundary.lean (the extracted metagrammar,
# the models) and Boundary.hs (the public entries) print the same lines.
(cd verification && lean -DwarningAsError=true --run Boundary.lean) > "$work/boundary-expected"
"${CABAL:-cabal}" exec -v0 -- runghc-9.10.3 -package=peg-codegen -package=peg-grammar verification/Boundary.hs > "$work/boundary-actual"
diff -u "$work/boundary-expected" "$work/boundary-actual"
verification/check-core.sh "$work"

# Regenerate both parsers from the actual grammar files, then ask GHC to read
# the exact emitted modules, including their user-supplied Haskell.
cabal=${CABAL:-cabal}
peg=$("$cabal" list-bin exe:peg-hs)
for grammar in Peg PegSyntax; do
  "$peg" gen "packages/peg-grammar/grammar/$grammar.hpeg" -o "$work/$grammar.hs"
  "$cabal" exec -- ghc-9.10.3 -fno-code -fforce-recomp -package peg-runtime \
    -package peg-grammar -outputdir "$work" "$work/$grammar.hs"
done
# ADR 0097 I3, the boundary row "an action closed for hpeg whose Haskell
# expression is incomplete": the premise on embedded code fails, and GHC
# rejects the module.
printf '%s\n' '%module Broken' 'S :: ()' "S <- 'a' { let }" > "$work/Broken.hpeg"
"$peg" gen "$work/Broken.hpeg" -o "$work/Broken.hs"
if "$cabal" exec -- ghc-9.10.3 -fno-code -package peg-runtime -outputdir "$work" \
  "$work/Broken.hs" > "$work/ghc-error" 2>&1; then
  echo 'ADR 0097 I3: an incomplete expression in a closed action: GHC unexpectedly accepted it' >&2
  exit 1
fi
grep -q 'parse error' "$work/ghc-error" || { cat "$work/ghc-error" >&2; exit 1; }
printf 'ADR 0097 I3: an incomplete expression in a closed action: GHC rejects the module\n'

verification/check-render-expression-boundary.sh "$work"
verification/check-ghc-parser-trace.sh "$work"
verification/check-trace-language.sh "$work"
verification/check-render-expression-lexer.sh "$work"
verification/check-ghc-derivations.sh "$work"
verification/check-render-module-names.sh "$work/module-names"
GHC_LEXER_X=${GHC_LEXER_X:-"$work/Lexer.x"} verification/check-render-module-operators.sh "$work/module-operators"

# The public entries with the concrete stages (ADR 0097 invariants 1 to 3).
# They import FileTops and RenderFinalizeModule, compiled above.
(cd verification && lean -DwarningAsError=true -o "$work/DiagnosticText.olean" DiagnosticText.lean &&
  lean -DwarningAsError=true -o "$work/PublicGeneration.olean" PublicGeneration.lean &&
  lean -DwarningAsError=true -o "$work/PublicGenerationGHC.olean" PublicGenerationGHC.lean &&
  lean -DwarningAsError=true -o "$work/PublicPremises.olean" PublicPremises.lean &&
  LEAN_PATH="$work/item-certificates:$work" lean -DwarningAsError=true \
    -o "$work/PublicPremisesMeta.olean" PublicPremisesMeta.lean)
# ruleRefs, relocateRule and directiveRules of Import.hs, translated, against
# the functions that PublicGeneration's resolve uses (PublicImportProof).
verification/check-translate-import.sh "$work"
verification/check-public-generation.sh
verification/check-template-projection.sh "$work"
verification/check-public-grammar-fields.sh "$work"

# Every module is compiled by now. Audit.lean lists the axioms of each theorem.
(cd verification && LEAN_PATH="$work/item-certificates:$work" lean -DwarningAsError=true Audit.lean)
# The hypotheses of the public theorems, read from their types, against
# public-hypotheses.allow.
verification/check-public-hypotheses.sh "$work"
