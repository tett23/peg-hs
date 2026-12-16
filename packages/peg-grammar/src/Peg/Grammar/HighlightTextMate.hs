{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Lower the supported PEG expressions to a TextMate grammar (ADRs 0124 and 0130).
module Peg.Grammar.HighlightTextMate (textMateDefinition) where

import Data.Either (partitionEithers)
import Data.List (sortOn)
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
      (rule, refs, extras) <- lower definition kinds language (M.lookup name kinds) expression
      descendants <- concat <$> traverse (collect definition kinds language (S.insert ref seen)) refs
      pure (((T.drop 1 (key ref), rule) : extras) ++ descendants)

lower :: Definition -> M.Map Text HighlightClass -> Text -> Maybe HighlightClass -> Pattern -> Either Text (Json, [Reference], [(Text, Json)])
lower definition kinds language kind pat = case unwrap pat of
  Region open opening body close closing -> do
    labelSafe definition S.empty emptyCharSet open
    labelSafe definition S.empty (intersectCharSet emptyCharSet (mayStartWith definition S.empty open)) close
    (bodyPatterns, dependencies, extras) <- case kind of
      Just (HighlightEmbed embedded) ->
        if guardedCharacter definition closing body
          then do
            labelSafe definition S.empty (singletonCharSet (T.head closing)) body
            pure ([include ("source." <> embedded)], [], [])
          else embedBodyPatterns definition embedded closing body
      _ -> do
        (ps, deps) <- bodyRules closing body
        pure (ps, deps, [])
    pure (JObject (scopeProperties ++ delimiterProperties ++ [("patterns", JArray bodyPatterns)]), dependencies, extras)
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
    results <- traverse (lower definition kinds language kind) alternatives
    let patterns = [p | (p, _, _) <- results]
        refs = concat [r | (_, r, _) <- results]
        extras = concat [e | (_, _, e) <- results]
    pure (JObject [("patterns", JArray patterns)], refs, extras)
  expression -> do
    labelSafe definition S.empty emptyCharSet expression
    regex <- checkedMatch (readsAcrossLine definition S.empty expression) expression
    pure (JObject (named ++ [("match", JString regex)]), [], [])
  where
    named = [("name", JString (scope language k)) | Just k <- [kind]]
    unwrap = \case
      Ref ref | Just expression <- resolveReference definition ref -> unwrap expression
      expr -> expr
    isRegion e = case unwrap e of
      Region {} -> True
      _ -> False
    bodyRules closing body = do
      labelSafe definition S.empty (mayStartWith definition S.empty (Literal closing)) body
      (patterns, dependencies) <- unzip <$> traverse (bodyRule closing) (bodyAlternatives body)
      pure (patterns, concat dependencies)
    bodyAlternatives = \case
      Choice xs -> xs
      expression@(Ref (name, _)) | not (M.member name kinds), Choice xs <- unwrap expression -> xs
      expression -> [expression]
    bodyRule closing = \case
      Ref ref@(name, _) | M.member name kinds || maybe False isRegion (resolveReference definition ref) ->
        pure (include (key ref), [ref])
      expression | isRegion expression -> do
        (patJson, refs, _) <- lower definition kinds language Nothing expression
        pure (patJson, refs)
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

embedBodyPatterns :: Definition -> Text -> Text -> Pattern -> Either Text ([Json], [Reference], [(Text, Json)])
embedBodyPatterns definition embedded closing body = do
  (ps, extras) <- go M.empty closing body
  pure (ps ++ [include ("source." <> embedded)], [], extras)
  where
    closingChar = T.head closing
    go seen endDelim pat = case pat of
      Ref ref@(name, _) -> case M.lookup ref seen of
        Just keyName -> pure ([include ("#" <> keyName)], [])
        Nothing -> case resolveReference definition ref of
          Nothing -> Left ("undefined rule " <> name)
          Just expr -> do
            let keyName = "embed_skip_" <> name
                seen' = M.insert ref keyName seen
            (ps, extras) <- go seen' endDelim expr
            if null ps
              then pure ([], extras)
              else pure ([include ("#" <> keyName)], (keyName, JObject [("patterns", JArray ps)]) : extras)
      Choice xs -> do
        results <- traverse (go seen endDelim) xs
        pure (concatMap fst results, concatMap snd results)
      _ | guardedCharacter definition endDelim pat -> pure ([], [])
      _ | not (mayConsumeChar definition S.empty closingChar pat) -> pure ([], [])
      Region _ opening innerBody _ closing2 -> do
        (innerPs, extras) <- go seen closing2 innerBody
        let regionPatterns =
              if closing2 == closing
                then innerPs ++ [include ("source." <> embedded)]
                else innerPs
            obj =
              JObject
                [ ("begin", JString (escapeLiteral opening))
                , ("end", JString (escapeLiteral closing2))
                , ("applyEndPatternLast", JBool False)
                , ("patterns", JArray regionPatterns)
                ]
        pure ([obj], extras)
      Sequence [Literal "\\", Anything] ->
        pure ([JObject [("match", JString "\\\\.")]], [])
      Sequence [Literal open, Anything, close]
        | Just closeLit <- literalDelimiter close ->
            pure ([JObject [("match", JString (escapeLiteral open <> "." <> escapeLiteral closeLit))]], [])
      Sequence [Literal open, Literal "\\", Anything, Star inner, close]
        | Just closeLit <- literalDelimiter close
        , guardedCharacter definition closeLit inner ->
            pure ([JObject [("begin", JString (escapeLiteral open <> "\\\\.")), ("end", JString (escapeLiteral closeLit))]], [])
      _ -> Left "the embedded body may change which closing delimiter matches"
    literalDelimiter = \case
      Literal t | not (T.null t), not (T.any (\c -> c == '\n' || c == '\r') t) -> Just t
      Label x -> literalDelimiter x
      _ -> Nothing

mayConsumeChar :: Definition -> S.Set Reference -> Char -> Pattern -> Bool
mayConsumeChar definition seen ch pat
  | not (uncurry (||) (patternPotential definition pat)) = False
  | otherwise = case pat of
      Literal text -> T.any (== ch) text
      Characters chars -> any (\(lo, hi) -> lo <= ch && ch <= hi) chars
      Anything -> True
      Ref ref | S.notMember ref seen, Just p <- resolveReference definition ref ->
        mayConsumeChar definition (S.insert ref seen) ch p
      Ref _ -> True
      Sequence xs -> seqConsumes xs
      Choice xs -> any (mayConsumeChar definition seen ch) xs
      Star x -> mayConsumeChar definition seen ch x
      Plus x -> mayConsumeChar definition seen ch x
      Optional x -> mayConsumeChar definition seen ch x
      Look _ _ -> False
      Label x -> mayConsumeChar definition seen ch x
      Region open _ body close _ -> any (mayConsumeChar definition seen ch) [open, body, close]
      _ -> False
  where
    seqConsumes (Look False g : Anything : xs)
      | containsCharSet ch (definiteFirst definition S.empty g) = seqConsumes xs
    seqConsumes (x : xs) = mayConsumeChar definition seen ch x || seqConsumes xs
    seqConsumes [] = False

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

type CharSet = [(Char, Char)]

emptyCharSet :: CharSet
emptyCharSet = []

allChars :: CharSet
allChars = [('\0', '\x10FFFF')]

isEmptyCharSet :: CharSet -> Bool
isEmptyCharSet = null

singletonCharSet :: Char -> CharSet
singletonCharSet c = [(c, c)]

fromRanges :: [(Char, Char)] -> CharSet
fromRanges = normalizeRanges . filter (uncurry (<=))

normalizeRanges :: [(Char, Char)] -> CharSet
normalizeRanges = foldr insertRange [] . sortOn fst
  where
    insertRange r [] = [r]
    insertRange (a, b) ((c, d) : rest)
      | b == maxBound || succ b >= c = (a, max b d) : rest
      | otherwise = (a, b) : (c, d) : rest

unionCharSet :: CharSet -> CharSet -> CharSet
unionCharSet a b = normalizeRanges (a ++ b)

intersectCharSet :: CharSet -> CharSet -> CharSet
intersectCharSet [] _ = []
intersectCharSet _ [] = []
intersectCharSet ((a, b) : xs) ((c, d) : ys)
  | b < c = intersectCharSet xs ((c, d) : ys)
  | d < a = intersectCharSet ((a, b) : xs) ys
  | otherwise =
      let lo = max a c
          hi = min b d
          rest
            | b < d = intersectCharSet xs ((c, d) : ys)
            | d < b = intersectCharSet ((a, b) : xs) ys
            | otherwise = intersectCharSet xs ys
       in (lo, hi) : rest

diffCharSet :: CharSet -> CharSet -> CharSet
diffCharSet xs [] = xs
diffCharSet [] _ = []
diffCharSet ((a, b) : xs) ((c, d) : ys)
  | b < c = (a, b) : diffCharSet xs ((c, d) : ys)
  | d < a = diffCharSet ((a, b) : xs) ys
  | otherwise =
      let leftPart = [(a, pred c) | a < c]
          rightPart = [(succ d, b) | d < b]
       in leftPart ++ diffCharSet (rightPart ++ xs) ys

containsCharSet :: Char -> CharSet -> Bool
containsCharSet ch = any (\(lo, hi) -> lo <= ch && ch <= hi)

definiteFirst :: Definition -> S.Set Reference -> Pattern -> CharSet
definiteFirst definition seen = \case
  Literal text -> case T.uncons text of
    Just (c, rest) | T.null rest -> singletonCharSet c
    _ -> emptyCharSet
  Characters chars -> fromRanges chars
  Choice xs -> foldr unionCharSet emptyCharSet (map (definiteFirst definition seen) xs)
  Ref ref | S.notMember ref seen, Just p <- resolveReference definition ref ->
    definiteFirst definition (S.insert ref seen) p
  Label x -> definiteFirst definition seen x
  _ -> emptyCharSet

mayStartWith :: Definition -> S.Set Reference -> Pattern -> CharSet
mayStartWith definition seen pat
  | not (uncurry (||) (patternPotential definition pat)) = emptyCharSet
  | otherwise = case pat of
      Literal text -> maybe emptyCharSet (singletonCharSet . fst) (T.uncons text)
      Characters chars -> fromRanges chars
      Anything -> allChars
      Ref ref
        | S.member ref seen -> allChars
        | Just p <- resolveReference definition ref -> mayStartWith definition (S.insert ref seen) p
        | otherwise -> emptyCharSet
      Sequence xs -> seqStart xs
      Choice xs -> foldr unionCharSet emptyCharSet (map (mayStartWith definition seen) xs)
      Star x -> mayStartWith definition seen x
      Plus x -> mayStartWith definition seen x
      Optional x -> mayStartWith definition seen x
      Label x -> mayStartWith definition seen x
      Region open _ _ _ _ -> mayStartWith definition seen open
      _ -> emptyCharSet
  where
    seqStart = \case
      [] -> emptyCharSet
      Look False g : rest ->
        diffCharSet (seqStart rest) (definiteFirst definition S.empty g)
      x : rest ->
        let here = mayStartWith definition seen x
         in if fst (patternPotential definition x)
              then unionCharSet here (seqStart rest)
              else here

-- A label may be dropped only when a normal mismatch would propagate just as
-- far. Lookahead absorbs failure after its operand, and a prefix that has
-- already consumed input constrains which outer alternatives could match.
labelSafe :: Definition -> S.Set Reference -> CharSet -> Pattern -> Either Text ()
labelSafe definition seen swallowed = \case
  Label _ | not (isEmptyCharSet swallowed) -> Left "a labelled failure could select a different alternative or end a repetition"
  Label x -> check swallowed x
  Optional x -> check swallowed x
  Star x -> check swallowed x
  Plus x -> check swallowed x
  Look _ x -> check emptyCharSet x
  Sequence xs -> checkSeq False swallowed xs
  Choice xs -> case reverse xs of
    [] -> pure ()
    lastBranch : earlier ->
      let checkBranch _ [] = pure ()
          checkBranch after (b : bs) = do
            check (unionCharSet swallowed after) b
            checkBranch (unionCharSet after (mayStartWith definition S.empty b)) bs
       in check swallowed lastBranch >> checkBranch (mayStartWith definition S.empty lastBranch) (reverse earlier)
  Ref ref | S.notMember ref seen, Just expression <- resolveReference definition ref ->
    labelSafe definition (S.insert ref seen) swallowed expression
  Region open _ body close _ -> do
    check swallowed open
    check (mayStartWith definition S.empty close) body
    check (intersectCharSet swallowed (mayStartWith definition S.empty open)) close
  _ -> pure ()
  where
    check = labelSafe definition seen
    checkSeq _ _ [] = pure ()
    checkSeq consumed sw (x : rest) = do
      let after =
            if null rest
              then emptyCharSet
              else
                let restStart = mayStartWith definition S.empty (Sequence rest)
                 in if fst (patternPotential definition (Sequence rest))
                      then unionCharSet restStart sw
                      else restStart
      case x of
        Star y -> check after y
        Optional y -> check after y
        Plus y -> check (unionCharSet sw after) y
        _ -> check sw x
      let (consumed', sw')
            | not consumed && not (fst (patternPotential definition x)) =
                (True, intersectCharSet sw (mayStartWith definition S.empty x))
            | otherwise = (consumed, sw)
      checkSeq consumed' sw' rest

readsAcrossLine :: Definition -> S.Set Reference -> Pattern -> Bool
readsAcrossLine definition seen pat
  | not (uncurry (||) (patternPotential definition pat)) = False
  | otherwise = case pat of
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
