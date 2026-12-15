#!/bin/sh
set -eu

cd "$(dirname "$0")/.."
source_file=${1:-packages/peg-grammar/src/Peg/Grammar/Assemble.hs}
parser_file=${2:-packages/peg-grammar/src/Peg/Grammar/Parser.hs}
codegen_file=${3:-packages/peg-codegen/src/Peg/Codegen.hs}
expected=$(mktemp)
actual=$(mktemp)
trap 'rm -f "$expected" "$actual"' EXIT HUP INT TERM

# Covers every validation list-comprehension, the missing-module branch,
# rule construction, and the finite scans in assemble. Any source change
# requires re-review of the Lean data model and every diagnostic source.
sed -n '/^assemble ::/,/^-- | Whether a text is a path/p' "$source_file" |
  sed '$d' > "$actual"
[ "$(git hash-object --stdin < "$actual")" = 1ec6b819dc2397e71e39c9734f7fd816c6b13d73 ]
# The predicates, splitting helpers and stringArg/decodeString are translated
# in AssemblePredicates and AssembleValidationHelpers and probed by
# check-assemble-predicates.sh and check-assemble-validation-helpers.sh.
# Pin the whole file too so that any semantic change stops this check.
[ "$(git hash-object "$source_file")" = 67cef8b9c3a2043dab30746355501f294bf66ee0 ]

cat > "$expected" <<'SOURCE'
parseGrammar :: Text -> Either [Diagnostic] Grammar
parseGrammar src = parseTops src >>= assemble
SOURCE
sed -n '/^parseGrammar ::/,/^parseGrammar src =/p' "$parser_file" | diff -u "$expected" -

cat > "$expected" <<'SOURCE'
generateWithWarnings :: Options -> Maybe Text -> [(FilePath, Text)] -> Text -> Either [Diagnostic] Generation
generateWithWarnings opts strip libraries src = do
  g0 <- parseGrammar src >>= \g -> resolveImports g libraries
  g <- either (Left . templateNotes g0) Right (expandTemplates g0 >>= \g -> g <$ check g)
  let target = maybe g (`stripLabelsAs` g) strip
      warnings = maybe (templateNotes g0 (labelWarnings g)) (const []) strip
  pure (Generation target warnings (generate opts target))
SOURCE
sed -n '/^generateWithWarnings ::/,/^  pure (Generation target warnings (generate opts target))$/p' \
  "$codegen_file" | diff -u "$expected" -

"${CABAL:-cabal}" exec -v0 -- runghc-9.10.3 \
  -package=peg-codegen -package=peg-grammar \
  verification/AssembleValidationProbe.hs
