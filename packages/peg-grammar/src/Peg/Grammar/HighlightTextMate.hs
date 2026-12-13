{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Lower the supported PEG expressions to a TextMate grammar (ADRs 0124 and 0130).
module Peg.Grammar.HighlightTextMate (textMateDefinition) where

import Data.Either (partitionEithers)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import Data.Text (Text)
import qualified Data.Text as T
import Peg.Grammar (Diagnostic (..), HighlightClass (..))
import Peg.Grammar.HighlightDefinition
import Peg.Runtime.Json (Json (..))

-- | Generate the TextMate grammar and return the number of emitted
-- candidates, errors for explicit rules and warnings for inferred rules.
textMateDefinition :: Text -> Definition -> (Json, Int, [Diagnostic], [Diagnostic])
textMateDefinition name definition =
  ( JObject
      [ ("name", JString name)
      , ("scopeName", JString ("source." <> name))
      , ("patterns", JArray (map (include . key . targetRef) valid))
      , ("repository", JObject (M.toAscList repository))
      ]
  , length valid
  , [d | (True, d) <- issues]
  , [d | (False, d) <- issues]
  )
  where
    kinds = M.fromList [(candidateName c, candidateClass c) | c <- candidates definition]
    targetRef c = (candidateName c, False)
    (issues, lowered) = partitionEithers (map check (candidates definition))
    valid = map fst lowered
    repository = M.fromList (concatMap snd lowered)
    check c = case collect definition kinds name S.empty (targetRef c) of
      Left reason -> Left (candidateExplicit c, Diagnostic (candidateLoc c) (candidateName c <> ": " <> reason))
      Right entries -> Right (c, entries)

include :: Text -> Json
include ref = JObject [("include", JString ref)]

key :: Reference -> Text
key (name, negative) = (if negative then "#!" else "#") <> name

collect :: Definition -> M.Map Text HighlightClass -> Text -> S.Set Reference -> Reference -> Either Text [(Text, Json)]
collect definition kinds language seen ref@(name, _)
  | S.member ref seen = Right []
  | otherwise = do
      expression <- maybe (Left ("undefined rule " <> name)) Right (resolveReference definition ref)
      (rule, refs) <- lower definition kinds language (M.lookup name kinds) expression
      descendants <- concat <$> traverse (collect definition kinds language (S.insert ref seen)) refs
      pure ((T.drop 1 (key ref), rule) : descendants)

lower :: Definition -> M.Map Text HighlightClass -> Text -> Maybe HighlightClass -> Pattern -> Either Text (Json, [Reference])
lower definition kinds language kind pat = case unwrap pat of
  Region open opening body close closing -> do
    labelSafe definition S.empty False open
    labelSafe definition S.empty False close
    (bodyPatterns, dependencies) <- case kind of
      Just (HighlightEmbed embedded) -> do
        labelSafe definition S.empty True body
        if guardedCharacter definition closing body
          then pure ([include ("source." <> embedded)], [])
          else Left "the embedded body may change which closing delimiter matches"
      _ -> bodyRules closing body
    pure (JObject (scopeProperties ++ delimiterProperties ++ [("patterns", JArray bodyPatterns)]), dependencies)
    where
      scopeProperties = case kind of
        Just (HighlightEmbed embedded) ->
          [ ("contentName", JString ("meta.embedded." <> embedded))
          , ("beginCaptures", punctuationCapture)
          , ("endCaptures", punctuationCapture)
          ]
        _ -> named
      punctuationCapture = JObject [("0", JObject [("name", JString (scope language HighlightPunctuation))])]
      delimiterProperties =
        [ ("begin", JString (escapeLiteral opening))
        , ("end", JString (escapeLiteral closing))
        , ("applyEndPatternLast", JBool (case kind of Just (HighlightEmbed _) -> False; _ -> True))
        ]
  Choice alternatives | all isRegion alternatives -> do
    (patterns, refs) <- unzip <$> traverse (lower definition kinds language kind) alternatives
    pure (JObject [("patterns", JArray patterns)], concat refs)
  expression -> do
    labelSafe definition S.empty False expression
    regex <- checkedMatch (readsAcrossLine definition S.empty expression) expression
    pure (JObject (named ++ [("match", JString regex)]), [])
  where
    named = [("name", JString (scope language k)) | Just k <- [kind]]
    unwrap = \case
      Ref ref | Just expression <- resolveReference definition ref -> unwrap expression
      expr -> expr
    isRegion e = case unwrap e of
      Region {} -> True
      _ -> False
    bodyRules closing body = do
      labelSafe definition S.empty True body
      (patterns, dependencies) <- unzip <$> traverse (bodyRule closing) (bodyAlternatives body)
      pure (patterns, concat dependencies)
    bodyAlternatives = \case
      Choice xs -> xs
      expression@(Ref (name, _)) | not (M.member name kinds), Choice xs <- unwrap expression -> xs
      expression -> [expression]
    bodyRule closing = \case
      Ref ref@(name, _) | M.member name kinds || maybe False isRegion (resolveReference definition ref) ->
        pure (include (key ref), [ref])
      expression | isRegion expression -> lower definition kinds language Nothing expression
      expression -> do
        let crossesLine = not (guardedCharacter definition closing expression) && readsAcrossLine definition S.empty expression
        regex <- checkedMatch crossesLine expression
        -- An unnamed match still consumes its bytes before an end rule
        -- or a later body alternative can use them.
        pure (JObject [("match", JString regex)], [])
    checkedMatch crossesLine expression
      | crossesLine = Left "match may read across a line boundary"
      | mayMatchEmpty definition expression = Left "an empty match could suppress a consuming pattern"
      | otherwise = regexOf definition S.empty expression

guardedCharacter :: Definition -> Text -> Pattern -> Bool
guardedCharacter definition closing = guard S.empty
  where
    guard seen = \case
      Ref ref | S.notMember ref seen, Just expr <- resolveReference definition ref ->
        guard (S.insert ref seen) expr
      Sequence [Look False expr, Anything] -> matchClosing seen expr
      _ -> False
    matchClosing seen = \case
      Ref ref | S.notMember ref seen, Just expr <- resolveReference definition ref ->
        matchClosing (S.insert ref seen) expr
      Literal lit -> lit == closing
      _ -> False

scope :: Text -> HighlightClass -> Text
scope language kind = prefix <> "." <> language
  where
    prefix = case kind of
      HighlightKeyword -> "keyword.control"
      HighlightString -> "string.quoted"
      HighlightComment -> "comment"
      HighlightNumber -> "constant.numeric"
      HighlightConstant -> "constant.language"
      HighlightOperator -> "keyword.operator"
      HighlightPunctuation -> "punctuation"
      HighlightType -> "entity.name.type"
      HighlightFunction -> "entity.name.function"
      HighlightVariable -> "variable"
      HighlightEmbed embedded -> "meta.embedded." <> embedded

-- A label may be dropped only when a normal mismatch would propagate just as
-- far. Lookahead absorbs failure after its operand, but can still swallow an
-- altered choice inside the operand.
labelSafe :: Definition -> S.Set Reference -> Bool -> Pattern -> Either Text ()
labelSafe definition seen swallowed = \case
  Label _ | swallowed -> Left "a labelled failure could select a different alternative or end a repetition"
  Label x -> check swallowed x
  Optional x -> check True x
  Star x -> check True x
  Plus x -> check True x
  Look _ x -> check False x
  Sequence xs -> mapM_ (check swallowed) xs
  Choice xs -> case reverse xs of
    [] -> pure ()
    lastBranch : earlier -> mapM_ (check True) earlier >> check swallowed lastBranch
  Ref ref | S.notMember ref seen, Just expression <- resolveReference definition ref ->
    labelSafe definition (S.insert ref seen) swallowed expression
  Region open _ body close _ -> check swallowed open >> check True body >> check swallowed close
  _ -> pure ()
  where
    check = labelSafe definition seen

readsAcrossLine :: Definition -> S.Set Reference -> Pattern -> Bool
readsAcrossLine definition seen = \case
  Literal text -> T.any newline text
  Characters chars -> any (\(lo, hi) -> any (\c -> lo <= c && c <= hi) ['\r', '\n']) chars
  Anything -> True
  Ref ref | S.notMember ref seen, Just p <- resolveReference definition ref -> readsAcrossLine definition (S.insert ref seen) p
  Ref _ -> True
  Sequence xs -> sequenceReads xs
  Choice xs -> any check xs
  Star x -> check x
  Plus x -> check x
  Optional x -> check x
  Look _ x -> check x
  Label x -> check x
  Region {} -> True
  _ -> False
  where
    check = readsAcrossLine definition seen
    newline c = c == '\n' || c == '\r'
    -- A guard and the character it guards are tested together. On the
    -- synthetic newline added by vscode-textmate the pair fails, just as it
    -- fails on a real newline and when no input remains.
    sequenceReads (Look False (Characters chars) : Anything : xs)
      | all (\c -> any (\(lo, hi) -> lo <= c && c <= hi) chars) ['\r', '\n'] = sequenceReads xs
    sequenceReads (Look False (Literal "\n") : Look False (Literal "\r") : Anything : xs) = sequenceReads xs
    sequenceReads (Look False (Literal "\r") : Look False (Literal "\n") : Anything : xs) = sequenceReads xs
    sequenceReads (x : xs) = check x || sequenceReads xs
    sequenceReads [] = False

regexOf :: Definition -> S.Set Reference -> Pattern -> Either Text Text
regexOf definition seen = \case
  Literal text -> pure (escapeLiteral text)
  Characters [] -> pure "(?!)"
  Characters xs -> pure ("[" <> T.concat (map charRange xs) <> "]")
  Anything -> pure "[\\s\\S]"
  Ref ref | S.notMember ref seen, Just p <- resolveReference definition ref -> regexOf definition (S.insert ref seen) p
  Ref _ -> Left "a recursive reference cannot be emitted as a TextMate match"
  Sequence xs -> T.concat <$> traverse (regexOf definition seen) xs
  Choice [] -> pure "(?!)"
  Choice xs -> surround "(?>" ")" . T.intercalate "|" <$> traverse (regexOf definition seen) xs
  Star x -> wrap "(?:" ")*+" x
  Plus x -> wrap "(?:" ")++" x
  Optional x -> wrap "(?:" ")?+" x
  Look positive x -> wrap (if positive then "(?=" else "(?!") ")" x
  Label x -> regexOf definition seen x
  Never -> pure "(?!)"
  Region {} -> Left "a delimiter region appears within a TextMate match"
  Unconvertible reason -> Left reason
  where
    wrap start end expression = surround start end <$> regexOf definition seen expression
    surround start end value = start <> value <> end
    charRange (lo, hi)
      | lo == hi = classChar lo
      | otherwise = classChar lo <> "-" <> classChar hi
    classChar c
      | c `elem` ("\\[]^-&" :: String) = "\\" <> T.singleton c
      | otherwise = escapeControl c

escapeLiteral :: Text -> Text
escapeLiteral = T.concatMap $ \c ->
  if c `elem` ("\\.[]{}()*+?$^|" :: String) then "\\" <> T.singleton c else escapeControl c

escapeControl :: Char -> Text
escapeControl = \case
  '\n' -> "\\n"
  '\r' -> "\\r"
  '\t' -> "\\t"
  '\0' -> "\\x00"
  x -> T.singleton x
