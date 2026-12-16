#!/bin/sh
# Regenerate the committed generated modules from their grammars.
# The tests check that the committed files match the generator's output,
# so run this after changing the generator or a fixture grammar.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
cabal=${CABAL:-cabal}
"$cabal" build exe:peg-hs >/dev/null
peg=$("$cabal" list-bin exe:peg-hs)

# The self-hosted parser of the notation (the stage 11 of ADR 0013).
(
  cd packages/peg-grammar
  "$peg" gen grammar/Peg.hpeg -o src/Peg/Grammar/SelfHosted.hs >/dev/null
  # The variant with a lossless syntax tree and recovery, for the formatter
  # and the language server (ADR 0032, ADR 0035).
  sed -e 's/^%module Peg.Grammar.SelfHosted$/%module Peg.Grammar.SelfHostedSyntax/' \
    -e 's/^TopItem <- TopOne Ws$/TopItem <- \&. (TopOne ^topitem) Ws/' grammar/Peg.hpeg > grammar/PegSyntax.hpeg
  cat grammar/SyntaxVariant.txt >> grammar/PegSyntax.hpeg
  "$peg" gen grammar/PegSyntax.hpeg -o src/Peg/Grammar/SelfHostedSyntax.hs >/dev/null
)
# Rebuild, since the generator itself contains the parser just generated.
"$cabal" build exe:peg-hs >/dev/null

# Codegen fixtures: generated with the debug entry, paths relative to the package.
(
  cd packages/peg-codegen
  for src in test/fixtures/*.hpeg; do
    name=$(basename "$src" .hpeg)
    "$peg" gen "$src" -o "test/generated/Fixture/$name.hs" --debug-entry >/dev/null
  done
  # The fixtures with the { () } that the linter would omit, outside the
  # walk of peg-hs lint and fmt (ADR 0063, ADR 0064).
  for src in test/explicit/*.txt; do
    name=$(basename "$src" .txt)
    "$peg" gen "$src" -o "test/generated/Fixture/$name.hs" --debug-entry >/dev/null
  done
  # The random grammars on which the interpreter is compared with the
  # generated parser (ADR 0090), made by the tests (test/Differential.hs).
  "$peg" gen test/random/Differential.txt -o test/generated/Fixture/Differential.hs --debug-entry >/dev/null
  # The grammars of the boundaries of ADR 0122, which the linter would warn
  # about, outside the walk of peg-hs lint and fmt.
  for src in test/repetitions/*.txt; do
    name=$(basename "$src" .txt)
    "$peg" gen "$src" -o "test/generated/Fixture/$name.hs" --debug-entry >/dev/null
  done
  # A grammar that imports a library (ADR 0092), outside test/fixtures,
  # whose grammars the tests of peg-grammar check without libraries.
  "$peg" gen test/imports/Imports.hpeg -o test/generated/Fixture/Imports.hs --debug-entry >/dev/null
  # Golden output of the default options.
  "$peg" gen test/fixtures/Sum.hpeg -o test/golden/Sum.hs.golden >/dev/null
  # The recovery fixture without its labels, for the label safety tests (ADR 0028).
  "$peg" gen test/fixtures/Recover.hpeg -o test/generated/Fixture/RecoverNoLabels.hs --strip-labels Fixture.RecoverNoLabels >/dev/null
  # Two labels with one recovery rule, without the labels (ADR 0038).
  "$peg" gen test/fixtures/RecoverShared.hpeg -o test/generated/Fixture/RecoverSharedNoLabels.hs --strip-labels Fixture.RecoverSharedNoLabels >/dev/null
  # The recovery fixture with only the names that Golem uses (ADR 0061).
  sed 's/^%module Fixture.Recover$/%module Fixture.RecoverExports/' test/fixtures/Recover.hpeg > test/derived/RecoverExports.hpeg
  "$peg" gen test/derived/RecoverExports.hpeg -o test/generated/Fixture/RecoverExports.hs \
    --export parseSyntaxRecover --export nameOfSyntaxKind >/dev/null
  # A fixture with %recover and the labels that peg-hs label inserts outside
  # the recovered label (ADR 0054, ADR 0081).
  sed 's/^%module Fixture.RecoverInsert$/%module Fixture.RecoverInsertLabeled/' test/fixtures/RecoverInsert.hpeg > test/derived/RecoverInsertLabeled.hpeg
  "$peg" label --write test/derived/RecoverInsertLabeled.hpeg >/dev/null
  "$peg" gen test/derived/RecoverInsertLabeled.hpeg -o test/generated/Fixture/RecoverInsertLabeled.hs >/dev/null
  # The modules of the grammars as written that peg-hs parse --format json
  # builds, with the recovering entry points without labels and the JSON of
  # the values (ADR 0105), for the agreement tests. peg-hs gen does not
  # generate them: test/JsonFixtures.hs does, with the library.
  "$cabal" build lib:peg-codegen >/dev/null
  mkdir -p test/generated/Fixture/Json
  "$cabal" exec -v0 -- ghc -v0 -itest -e JsonFixtures.writeJsonFixtures test/JsonFixtures.hs
)
# The notation's grammar without its labels, for the label safety tests (ADR 0028).
(
  cd packages/peg-grammar
  "$peg" gen grammar/Peg.hpeg -o test/generated/SelfHostedNoLabels.hs --strip-labels SelfHostedNoLabels >/dev/null
)

# Conformance grammars.
if [ -d conformance/json ]; then
  (
    cd conformance
    "$peg" gen json/Json.hpeg -o json/Conformance/Json/Parser.hs >/dev/null
    # The JSON parser of the language server (ADR 0035), from the same grammar.
    # The lexical rules are not memoised, as in bench/JsonNomemo.hpeg: the
    # server decodes a whole document in every didChange (ADR 0070).
    sed 's/^%module Conformance.Json.Parser$/%module Peg.Lsp.JsonParser\n%nomemo Ws\n%nomemo Unit\n%nomemo Hex\n%nomemo IntPart\n%nomemo Frac\n%nomemo Exp/' json/Json.hpeg > ../packages/peg-lsp/grammar/Json.hpeg
    (cd ../packages/peg-lsp && "$peg" gen grammar/Json.hpeg -o src/Peg/Lsp/JsonParser.hs >/dev/null)
    # Variants of the JSON grammar for ADR 0017, derived from json/Json.hpeg.
    sed 's/^%module Conformance.Json.Parser$/%module Conformance.Bench.JsonCounted/' json/Json.hpeg > bench/JsonCounted.hpeg
    sed 's/^%module Conformance.Json.Parser$/%module Conformance.Bench.JsonNomemo\n%nomemo Ws\n%nomemo Unit\n%nomemo Hex\n%nomemo IntPart\n%nomemo Frac\n%nomemo Exp/' json/Json.hpeg > bench/JsonNomemo.hpeg
    sed 's/^%module Conformance.Json.Parser$/%module Conformance.Bench.JsonSyntax\n%syntax\n%token Ws\n%trivia Ws/' json/Json.hpeg > bench/JsonSyntax.hpeg
    # The JSON grammar with a display name on Value (ADR 0089).
    sed 's/^%module Conformance.Json.Parser$/%module Conformance.Bench.JsonExpect\n%expect Value "a value"/' json/Json.hpeg > bench/JsonExpect.hpeg
    "$peg" gen bench/JsonExpect.hpeg -o bench/Conformance/Bench/JsonExpect.hs --debug-entry >/dev/null
    "$peg" gen bench/JsonSyntax.hpeg -o bench/Conformance/Bench/JsonSyntax.hs --debug-entry >/dev/null
    # Written by hand: the JSON grammar without type annotations, actions
    # and bindings (ADR 0068).
    "$peg" gen bench/JsonUntyped.hpeg -o bench/Conformance/Bench/JsonUntyped.hs --debug-entry >/dev/null
    # Written by hand: the JSON grammar without type annotations, actions
    # and bindings, whose types are inferred and generated (ADR 0075).
    "$peg" gen bench/JsonGenerated.hpeg -o bench/Conformance/Bench/JsonGenerated.hs --debug-entry >/dev/null
    "$peg" gen bench/JsonCounted.hpeg -o bench/Conformance/Bench/JsonCounted.hs --debug-entry >/dev/null
    # Written by hand: the JSON grammar with labels and recovery rules (ADR 0021).
    "$peg" gen bench/JsonRecover.hpeg -o bench/Conformance/Bench/JsonRecover.hs >/dev/null
    # The JSON grammar with the labels that peg-hs label inserts (ADR 0054).
    sed 's/^%module Conformance.Json.Parser$/%module Conformance.Bench.JsonLabeled/' json/Json.hpeg > bench/JsonLabeled.hpeg
    "$peg" label --write bench/JsonLabeled.hpeg >/dev/null
    "$peg" gen bench/JsonLabeled.hpeg -o bench/Conformance/Bench/JsonLabeled.hs >/dev/null
    "$peg" gen bench/JsonNomemo.hpeg -o bench/Conformance/Bench/JsonNomemo.hs --debug-entry >/dev/null
    "$peg" gen bench/Pathological.hpeg -o bench/Conformance/Bench/Pathological.hs --debug-entry >/dev/null
    # The parser of the notation with the evaluation counts, for the test of
    # the limit on the nesting (ADR 0080). The copy of the grammar is a .txt
    # file, so that the tests of every grammar of the repository do not take
    # the grammar of the notation twice.
    sed 's/^%module Peg.Grammar.SelfHosted$/%module Conformance.Bench.PegCounted/' ../packages/peg-grammar/grammar/Peg.hpeg > bench/PegCounted.txt
    "$peg" gen bench/PegCounted.txt -o bench/Conformance/Bench/PegCounted.hs --debug-entry >/dev/null
    for n in 2 4 8; do
      "$peg" gen bench/NestedLR$n.hpeg -o bench/Conformance/Bench/NestedLR$n.hs --debug-entry >/dev/null
    done
    "$peg" gen lua/Lua.hpeg -o lua/Conformance/Lua/Parser.hs --debug-entry >/dev/null
    "$peg" gen toml/Toml.hpeg -o toml/Conformance/Toml/Parser.hs >/dev/null
    "$peg" gen toml/Toml.hpeg -o toml/Conformance/Toml/NoLabels.hs --strip-labels Conformance.Toml.NoLabels >/dev/null
    "$peg" gen commonmark/Block.hpeg -o commonmark/Conformance/CommonMark/Block.hs >/dev/null
    "$peg" gen commonmark/Inline.hpeg -o commonmark/Conformance/CommonMark/Inline.hs >/dev/null
    "$peg" gen commonmark/v1/Block.hpeg -o commonmark/Conformance/CommonMark/V1/Block.hs >/dev/null
    "$peg" gen commonmark/v1/Inline.hpeg -o commonmark/Conformance/CommonMark/V1/Inline.hs >/dev/null
  )
fi

# Editor grammars generated from Peg.hpeg (ADR 0124, ADR 0143).
"$peg" highlight packages/peg-grammar/grammar/Peg.hpeg --name hpeg --format textmate -o editors/textmate/hpeg.tmLanguage.json
cp editors/textmate/hpeg.tmLanguage.json editors/vscode/syntaxes/hpeg.tmLanguage.json
"$peg" highlight packages/peg-grammar/grammar/Peg.hpeg --name hpeg --format tree-sitter -o editors/tree-sitter-hpeg

# The sources that peg-hs parse compiles (ADR 0036).
python3 scripts/embed-runtime.py

echo "regenerated"
