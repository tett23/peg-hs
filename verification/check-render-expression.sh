#!/bin/sh
set -eu

cd "$(dirname "$0")/.."
scratch=${1:?pass the shared temporary directory}
: "${LEAN_PATH:?set LEAN_PATH to the shared Lean object directory}"
[ -f "$LEAN_PATH/RenderExpression.olean" ] || {
  echo 'RenderExpression.olean is missing' >&2
  exit 1
}

cat > "$scratch/render-expression-expected" <<'SOURCE'
ruleVar :: Text -> Text
ruleVar n = "peg'rule'" <> n
SOURCE
sed -n '/^ruleVar ::/,/^ruleVar n =/p' packages/peg-codegen/src/Peg/Codegen.hs | diff -u "$scratch/render-expression-expected" -

cat > "$scratch/render-expression-expected" <<'SOURCE'
doBlock :: [Text] -> Text
doBlock stmts = "do { " <> T.concat (intersperse "\n          ; " stmts) <> "\n          }"
SOURCE
sed -n '/^doBlock ::/,/^doBlock stmts =/p' packages/peg-codegen/src/Peg/Codegen.hs | diff -u "$scratch/render-expression-expected" -

cat > "$scratch/render-expression-expected" <<'SOURCE'
  EAny -> pure "PegRt.anyChar"
  ERef _ n [] -> pure (ruleVar n)
  ERef _ n args ->
    pure ("PegRt.withCol (\\_col -> " <> ruleVar n <> T.concat [" (" <> fragmentEnv env x <> ")" | x <- args] <> ")")
  EGroup alts
    | used && hasValue (units env) expr -> do
        bodies <- mapM (\is -> passThrough env False is >>= \(stmts, v) -> pure (doBlock (stmts ++ ["PegPrelude.pure " <> v]))) alts
        pure ("PegRt.choice [" <> T.intercalate ", " bodies <> "]")
    | otherwise -> do
        bodies <- mapM (\is -> mapM (itemStmt env False) is >>= \stmts -> pure (doBlock (stmts ++ ["PegPrelude.pure ()"]))) alts
        pure ("PegRt.choice [" <> T.intercalate ", " bodies <> "]")
  EStar x -> repetition (if valued x then "many" else "skipMany") x
  EPlus x -> repetition (if valued x then "many1" else "skipMany1") x
SOURCE
awk '/^exprCodeU env used expr =/ { in_expr = 1 }
     in_expr && /^  EAny ->/ { copy = 1 }
     copy { print }
     copy && /^  EPlus x ->/ { exit }' packages/peg-codegen/src/Peg/Codegen.hs | diff -u "$scratch/render-expression-expected" -

# The repetitions of root ADR 0140: RenderExpression.renderRepetition,
# renderSlot, renderRepVar and hsString.
cat > "$scratch/render-expression-expected" <<'SOURCE'
    repetition f x = do
      k <- nextRepetition
      e <- exprCodeU env used x
      let (rp, slot) = repetitionAt env k
          name = hsString (repetitionName rp)
      pure $
        if repetitionMemoised rp
          then "PegRt." <> f <> "Memo " <> slot <> " " <> name <> " (" <> e <> ")"
          else "PegRt." <> f <> " (PegRt.iteration " <> name <> " (" <> e <> "))"
SOURCE
awk '/^exprCodeU env used expr =/ { in_expr = 1 }
     in_expr && /^    repetition f x = do$/ { copy = 1 }
     copy { print }
     copy && index($0, "          else \"PegRt.\" <> f <> \" (PegRt.iteration ") == 1 { exit }' \
  packages/peg-codegen/src/Peg/Codegen.hs | diff -u "$scratch/render-expression-expected" -

cat > "$scratch/render-expression-expected" <<'SOURCE'
    slotOf k
      | null (ruleParams r) = "(PegRt.repSlot PegPrelude.. " <> repVar r k <> ")"
      | otherwise = "(PegRt.repArgSlot peg'key PegPrelude.. " <> repVar r k <> ")"
SOURCE
sed -n '/^    slotOf k$/,/^      | otherwise = "(PegRt.repArgSlot/p' packages/peg-codegen/src/Peg/Codegen.hs |
  diff -u "$scratch/render-expression-expected" -

cat > "$scratch/render-expression-expected" <<'SOURCE'
repVar :: Rule -> Int -> Text
repVar r k = "peg'rep'" <> ruleName r <> "'" <> showT k
SOURCE
sed -n '/^repVar ::/,/^repVar r k =/p' packages/peg-codegen/src/Peg/Codegen.hs | diff -u "$scratch/render-expression-expected" -

cat > "$scratch/render-expression-expected" <<'SOURCE'
hsString :: Text -> Text
hsString = T.pack . show . T.unpack
SOURCE
sed -n '/^hsString ::/,/^hsString =/p' packages/peg-codegen/src/Peg/Codegen.hs | diff -u "$scratch/render-expression-expected" -

cat > "$scratch/render-expression-expected" <<'SOURCE'
    wrap f inner x = do
      e <- exprCodeU env inner x
      pure (f <> " (" <> e <> ")")
SOURCE
awk '/^exprCodeU env used expr =/ { in_expr = 1 }
     in_expr && /^    wrap f inner x =/ { copy = 1 }
     copy { print }
     copy && index($0, "      pure (f <>") == 1 { exit }' packages/peg-codegen/src/Peg/Codegen.hs | diff -u "$scratch/render-expression-expected" -

printf 'Matched rule references, group choice, wrappers, repetitions, and do-block printer source.\n'
