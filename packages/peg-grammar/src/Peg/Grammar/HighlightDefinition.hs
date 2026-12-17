{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The approximated lexical expressions and range oracle of ADRs 0124 and 0130.
module Peg.Grammar.HighlightDefinition
  ( Definition
  , Candidate (..)
  , Pattern (..)
  , Reference
  , buildDefinition
  , candidates
  , resolveReference
  , mayMatchEmpty
  , patternPotential
  , categoryName
  , highlightRanges
  ) where

import Data.Char (isUpper)
import Data.List (find, sortOn)
import qualified Data.Map.Strict as M
import Data.Maybe (mapMaybe)
import Data.Ord (Down (..))
import qualified Data.Set as S
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Unsafe as TU
import Peg.Grammar

-- | A rule name and whether the reference is in an odd number of negative
-- lookaheads. The polarity determines how semantic predicates are replaced.
type Reference = (Text, Bool)

-- | A PEG expression after removing semantic actions and capture structure.
data Pattern
  = Literal Text
  -- ^ Match the literal text.
  | Characters [(Char, Char)]
  -- ^ Match one character in the inclusive ranges.
  | Anything
  -- ^ Match one Unicode code point.
  | Ref Reference
  -- ^ Match the referenced approximation.
  | Sequence [Pattern]
  -- ^ Match each expression consecutively.
  | Choice [Pattern]
  -- ^ Match the first successful alternative.
  | Star Pattern
  -- ^ Repeat until the body fails or stops consuming input.
  | Plus Pattern
  -- ^ Match one occurrence, followed by zero or more occurrences.
  | Optional Pattern
  -- ^ Match the expression if it succeeds.
  | Look Bool Pattern
  -- ^ Test without consuming input. 'True' selects positive lookahead.
  | Label Pattern
  -- ^ Turn a mismatch into a labelled failure.
  | Never
  -- ^ Always fail.
  | Unconvertible Text
  -- ^ Retain the reason that an expression cannot be lowered.
  | Region Pattern Text Pattern Pattern Text
  -- ^ The opening expression and literal, repeated body, closing expression
  -- and literal. The expressions retain the original failure behaviour.
  deriving (Eq, Show)

-- | A rule selected by a directive or inferred from a token name.
data Candidate = Candidate
  { candidateName :: Text
  -- ^ The rule name.
  , candidateLoc :: Loc
  -- ^ The location used for diagnostics.
  , candidateClass :: HighlightClass
  -- ^ The category selected for the rule.
  , candidateExplicit :: Bool
  -- ^ Whether the category came from a @%highlight@ directive.
  , candidatePattern :: Pattern
  -- ^ The approximation used by the range oracle and the editor generator.
  }

-- | The validated set of candidates and their referenced approximations.
data Definition = Definition
  { candidates :: [Candidate]
  -- ^ Candidates in rule definition order.
  , definitions :: M.Map Reference Pattern
  , classes :: M.Map Text HighlightClass
  }

-- | Find the approximated expression of a rule at the specified polarity.
resolveReference :: Definition -> Reference -> Maybe Pattern
resolveReference definition ref = M.lookup ref (definitions definition)

-- | Give the category name used in the reference range format.
categoryName :: HighlightClass -> Text
categoryName = \case
  HighlightKeyword -> "keyword"
  HighlightString -> "string"
  HighlightComment -> "comment"
  HighlightNumber -> "number"
  HighlightConstant -> "constant"
  HighlightOperator -> "operator"
  HighlightPunctuation -> "punctuation"
  HighlightType -> "type"
  HighlightFunction -> "function"
  HighlightVariable -> "variable"
  HighlightEmbed language -> "embed:" <> language

-- | Compile the grammar into highlight rules, returning errors and warnings
-- in separate lists. Imported rules must already have been resolved.
buildDefinition :: Grammar -> (Definition, [Diagnostic], [Diagnostic])
buildDefinition grammar =
  (Definition valid patterns (M.fromList [(candidateName c, candidateClass c) | c <- valid]), errors, warnings)
  where
    rules = grammarRules grammar
    raw = M.fromList
      [ ((ruleName rule, negative), compileRule negative rule)
      | rule <- rules
      , negative <- [False, True]
      ]
    embedRules = S.fromList [name | (Located _ name, HighlightEmbed _) <- grammarHighlights grammar]
    patterns = M.mapWithKey (\(name, negative) -> recognizeRegions (not negative && S.member name embedRules) raw) raw
    tokens = S.fromList (map unLoc (grammarTokens grammar))
    explicit = M.fromList [(name, (loc, kind)) | (Located loc name, kind) <- grammarHighlights grammar]
    initial = mapMaybe select rules
    select rule = do
      let name = ruleName rule
      (loc, kind, isExplicit) <- case M.lookup name explicit of
        Just (place, kind) -> Just (place, kind, True)
        Nothing | S.member name tokens -> (\kind -> (ruleLoc rule, kind, False)) <$> inferClass name
        Nothing -> Nothing
      Candidate name loc kind isExplicit <$> M.lookup (name, False) patterns
    checked = [(c, validateCandidate patterns c) | c <- initial]
    valid = [c | (c, Nothing) <- checked]
    issues = [(candidateExplicit c, diagnostic c reason) | (c, Just reason) <- checked]
    errors = [d | (True, d) <- issues]
    warnings = [d | (False, d) <- issues]
      ++ [ diagnostic c "semantic predicates were approximated"
         | c <- initial
         , hasPredicate rules (candidateName c)
         ]
    diagnostic c msg = Diagnostic (candidateLoc c) (candidateName c <> ": " <> msg)

inferClass :: Text -> Maybe HighlightClass
inferClass name = snd <$> find (any (\word -> S.member word wordsInName) . fst)
  [ (["comment"], HighlightComment)
  , (["string"], HighlightString)
  , (["keyword", "reserved"], HighlightKeyword)
  , (["number", "numeral", "integer", "float", "decimal"], HighlightNumber)
  , (["operator"], HighlightOperator)
  , (["punctuation"], HighlightPunctuation)
  ]
  where
    wordsInName = S.fromList . T.words . T.concatMap split $ name
    split c
      | c == '_' = " "
      | isUpper c = " " <> T.toLower (T.singleton c)
      | otherwise = T.toLower (T.singleton c)

compileRule :: Bool -> Rule -> Pattern
compileRule negative rule
  | not (null (ruleParams rule)) = Unconvertible "a rule takes arguments"
  | not (null (ruleTemplateParams rule)) = Unconvertible "a rule takes template parameters"
  | otherwise = compileAlternatives negative (map altItems (ruleAlts rule))

compileAlternatives :: Bool -> [[Item]] -> Pattern
compileAlternatives negative = choice . map (sequenceOf . map (compileExpression negative . itemExpr))

compileExpression :: Bool -> Expr -> Pattern
compileExpression negative = \case
  ELit lit _ -> Literal lit
  EClass chars _ -> Characters chars
  EAny -> Anything
  ERef _ name [] -> Ref (name, negative)
  ERef {} -> Unconvertible "a rule reference has arguments"
  EGroup alts -> compileAlternatives negative alts
  EStar e -> Star (compile e)
  EPlus e -> Plus (compile e)
  EOpt e -> Optional (compile e)
  EAnd e -> Look True (compile e)
  ENot e -> Look False (compileExpression (not negative) e)
  ECapture e -> compile e
  ELabel _ e _ -> Label (compile e)
  EPred {} | negative -> Sequence []
  EPred {} -> Never
  ETemplate {} -> Unconvertible "a reference calls a template"
  EDiscard e -> compile e
  where
    compile = compileExpression negative

choice :: [Pattern] -> Pattern
choice [x] = x
choice xs = Choice xs

sequenceOf :: [Pattern] -> Pattern
sequenceOf [x] = x
sequenceOf xs = Sequence xs

-- Peel only transparent zero-width expressions. Predicates and labelled
-- expressions can fail and must survive even when they consume no characters.
recognizeRegions :: Bool -> M.Map Reference Pattern -> Pattern -> Pattern
recognizeRegions allowSingleLine rules pat = case pat of
  Choice xs -> choice (map descend xs)
  Sequence xs
    | [open, Star body, close] <- concatMap (flatten S.empty) xs
    , Just opening <- delimiter open
    , Just closing <- delimiter close
    , allowSingleLine || mayConsumeNewline rules S.empty body ->
        Region open opening (descend body) close closing
    | otherwise -> sequenceOf (map descend xs)
  Star x -> Star (descend x)
  Plus x -> Plus (descend x)
  Optional x -> Optional (descend x)
  Look positive x -> Look positive (descend x)
  Label x -> Label (descend x)
  _ -> pat
  where
    descend = recognizeRegions False rules
    flatten visited = \case
      Sequence xs -> concatMap (flatten visited) xs
      Literal "" -> []
      Ref ref | S.notMember ref visited, Just expr <- M.lookup ref rules ->
        case flatten (S.insert ref visited) expr of
          [] -> []
          [s@Star {}] -> [s]
          [l@Literal {}] -> [l]
          _ -> [Ref ref]
      x -> [x]
    delimiter = \case
      Literal text | not (T.null text), not (T.any (\c -> c == '\n' || c == '\r') text) -> Just text
      Label expr -> delimiter expr
      _ -> Nothing

mayConsumeNewline :: M.Map Reference Pattern -> S.Set Reference -> Pattern -> Bool
mayConsumeNewline rules seen pat
  | not (snd (potential rules S.empty pat)) = False
  | otherwise = case pat of
      Literal text -> T.any newline text
      Characters chars -> any (\(lo, hi) -> any (\c -> lo <= c && c <= hi) ['\r', '\n']) chars
      Anything -> True
      Ref ref | S.notMember ref seen, Just p <- M.lookup ref rules ->
        mayConsumeNewline rules (S.insert ref seen) p
      Ref _ -> False
      Sequence xs -> sequenceNewline xs
      Choice xs -> any (mayConsumeNewline rules seen) xs
      Star x -> mayConsumeNewline rules seen x
      Plus x -> mayConsumeNewline rules seen x
      Optional x -> mayConsumeNewline rules seen x
      Look _ _ -> False
      Label x -> mayConsumeNewline rules seen x
      Region open _ body close _ -> any (mayConsumeNewline rules seen) [open, body, close]
      _ -> False
  where
    newline c = c == '\n' || c == '\r'
    sequenceNewline (Look False (Characters chars) : Anything : xs)
      | all (\c -> any (\(lo, hi) -> lo <= c && c <= hi) chars) ['\r', '\n'] = sequenceNewline xs
    sequenceNewline (Look False (Literal "\n") : Look False (Literal "\r") : Anything : xs) = sequenceNewline xs
    sequenceNewline (Look False (Literal "\r") : Look False (Literal "\n") : Anything : xs) = sequenceNewline xs
    sequenceNewline (x : xs) = mayConsumeNewline rules seen x || sequenceNewline xs
    sequenceNewline [] = False

validateCandidate :: M.Map Reference Pattern -> Candidate -> Maybe Text
validateCandidate rules candidate
  | Just reason <- invalid M.empty 0 (candidatePattern candidate) = Just reason
  | HighlightEmbed _ <- candidateClass candidate
  , not (isRegion S.empty (candidatePattern candidate)) = Just "embed requires a delimited rule"
  | not (snd (potential rules S.empty (candidatePattern candidate))) = Just "no successful match consumes a character"
  | otherwise = Nothing
  where
    invalid :: M.Map Reference Int -> Int -> Pattern -> Maybe Text
    invalid visited depth = \case
      Unconvertible reason -> Just reason
      Ref ref@(name, _) -> case M.lookup ref visited of
        Just previous | depth > previous -> Nothing
        Just _ -> Just ("recursion through " <> name <> " without a delimiter")
        Nothing -> case M.lookup ref rules of
          Nothing -> Just ("undefined rule " <> name)
          Just p -> invalid (M.insert ref depth visited) depth p
      Region open _ body close _ ->
        firstIssue [invalid visited depth open, invalid visited (depth + 1) body, invalid visited depth close]
      p -> firstIssue (map (invalid visited depth) (children p))
    firstIssue = foldr (\issue rest -> maybe rest Just issue) Nothing
    isRegion seen = \case
      Region {} -> True
      Ref ref | S.notMember ref seen -> maybe False (isRegion (S.insert ref seen)) (M.lookup ref rules)
      _ -> False

-- | Conservatively check whether an expression can succeed without
-- consuming any input.
mayMatchEmpty :: Definition -> Pattern -> Bool
mayMatchEmpty definition = fst . patternPotential definition

-- | Conservatively check whether an expression can match the empty string
-- or succeed while consuming at least one character.
patternPotential :: Definition -> Pattern -> (Bool, Bool)
patternPotential definition = potential (definitions definition) S.empty

-- Potential empty and consuming success. Regions already establish progress
-- before revisiting a recursive reference.
potential :: M.Map Reference Pattern -> S.Set Reference -> Pattern -> (Bool, Bool)
potential rules seen = \case
  Literal text -> (T.null text, not (T.null text))
  Characters xs -> (False, not (null xs))
  Anything -> (False, True)
  Ref ref | S.notMember ref seen -> maybe (False, False) (potential rules (S.insert ref seen)) (M.lookup ref rules)
  Ref _ -> (False, False)
  Sequence xs -> foldr together (True, False) (map classify xs)
  Choice xs -> foldr union (False, False) (map classify xs)
  Star x -> (True, snd (classify x))
  Plus x -> classify x
  Optional x -> (True, snd (classify x))
  Look True x -> (uncurry (||) (classify x), False)
  Look False (Sequence []) -> (False, False)
  Look False _ -> (True, False)
  Label x -> classify x
  Region {} -> (False, True)
  _ -> (False, False)
  where
    classify = potential rules seen
    together (emptyA, consumeA) (emptyB, consumeB) =
      (emptyA && emptyB, (emptyA && consumeB) || (consumeA && (emptyB || consumeB)))
    union (emptyA, consumeA) (emptyB, consumeB) = (emptyA || emptyB, consumeA || consumeB)

children :: Pattern -> [Pattern]
children = \case
  Sequence xs -> xs
  Choice xs -> xs
  Star x -> [x]
  Plus x -> [x]
  Optional x -> [x]
  Look _ x -> [x]
  Label x -> [x]
  _ -> []

hasPredicate :: [Rule] -> Text -> Bool
hasPredicate rules = inRule S.empty
  where
    byName = M.fromList [(ruleName r, r) | r <- rules]
    inRule seen name
      | S.member name seen = False
      | otherwise = maybe False (any (inItems (S.insert name seen) . altItems) . ruleAlts) (M.lookup name byName)
    inItems seen = any (inExpr seen . itemExpr)
    inExpr seen = \case
      EPred {} -> True
      ERef _ name _ -> inRule seen name
      ETemplate _ name args _ -> inRule seen name || any (inExpr seen) args
      EGroup alts -> any (inItems seen) alts
      EStar e -> inExpr seen e
      EPlus e -> inExpr seen e
      EOpt e -> inExpr seen e
      EAnd e -> inExpr seen e
      ENot e -> inExpr seen e
      ECapture e -> inExpr seen e
      ELabel _ e _ -> inExpr seen e
      EDiscard e -> inExpr seen e
      _ -> False

data Cursor = Cursor !Int !Text

data Result = Match Cursor [(Int, Int, Text)] | Mismatch | LabelledFailure

position :: Cursor -> Int
position (Cursor offset _) = offset

advance :: Cursor -> Maybe (Char, Cursor)
advance (Cursor offset text) = do
  (c, rest) <- T.uncons text
  pure (c, Cursor (offset + byteLength text - byteLength rest) rest)

byteLength :: Text -> Int
byteLength = TU.lengthWord8

-- | Scan a document from left to right, giving the start and end byte
-- offsets and the category of each nonempty range.
highlightRanges :: Definition -> Text -> [(Int, Int, Text)]
highlightRanges definition =
  sortOn (\(start, end, _) -> (start, Down end)) . scan . Cursor 0
  where
    scan start = case advance start of
      Nothing -> []
      Just (_, step) -> case findMatch start (candidates definition) of
        Nothing -> scan step
        Just (end, ranges) -> ranges ++ scan end
    findMatch _ [] = Nothing
    findMatch start (c : rest) =
      case run definition False (candidatePattern c) start of
        Match end nested | position end > position start ->
          Just (end, color definition (candidateClass c) (candidatePattern c) start end nested)
        _ -> findMatch start rest

color :: Definition -> HighlightClass -> Pattern -> Cursor -> Cursor -> [(Int, Int, Text)] -> [(Int, Int, Text)]
color definition kind pat start end nested = case kind of
  HighlightEmbed _ -> embedded pat
  _ -> (begin, finish, categoryName kind) : nested
  where
    begin = position start
    finish = position end
    embedded = \case
      Region _ opening _ _ closing ->
        let contentStart = begin + byteLength opening
            contentEnd = finish - byteLength closing
         in [(begin, contentStart, "punctuation")]
              ++ [(contentStart, contentEnd, categoryName kind) | contentStart < contentEnd]
              ++ [(contentEnd, finish, "punctuation")]
      Ref ref -> maybe [] embedded (resolveReference definition ref)
      _ -> []

run :: Definition -> Bool -> Pattern -> Cursor -> Result
run definition inner pattern start@(Cursor offset text) = case pattern of
  Literal lit -> case T.stripPrefix lit text of
    Nothing -> Mismatch
    Just rest -> Match (Cursor (offset + byteLength lit) rest) []
  Characters chars -> consume (\c -> any (\(lo, hi) -> lo <= c && c <= hi) chars)
  Anything -> consume (const True)
  Ref ref@(name, _) -> case resolveReference definition ref of
    Nothing -> Mismatch
    Just expression -> case run definition False expression start of
      Match end nested | inner, position end > offset, Just kind <- M.lookup name (classes definition) ->
        Match end (color definition kind expression start end nested)
      result -> result
  Sequence xs -> foldl (\result x -> next result (run definition False x)) (Match start []) xs
  Choice xs -> alternatives xs
  Star x -> repeatPattern x start
  Plus x -> next (run definition inner x start) (repeatPattern x)
  Optional x -> case run definition inner x start of
    Mismatch -> Match start []
    result -> result
  Look positive x ->
    case run definition False x start of
      Match {} | positive -> Match start []
      Match {} -> Mismatch
      _ | positive -> Mismatch
      _ -> Match start []
  Label x -> case run definition inner x start of
    Mismatch -> LabelledFailure
    result -> result
  Region open _ body close _ ->
    next (run definition False open start) $ \inside ->
      next (repeatPatternWith True body inside) (run definition False close)
  _ -> Mismatch
  where
    consume predicate = case advance start of
      Just (c, end) | predicate c -> Match end []
      _ -> Mismatch
    alternatives [] = Mismatch
    alternatives (x : xs) = case run definition inner x start of
      Mismatch -> alternatives xs
      result -> result
    repeatPattern = repeatPatternWith inner
    repeatPatternWith report x = go []
      where
        go chunks here = case run definition report x here of
          Match end hit | position end > position here -> go (hit : chunks) end
          LabelledFailure -> LabelledFailure
          _ -> Match here (concat (reverse chunks))

next :: Result -> (Cursor -> Result) -> Result
next (Match cursor before) step = case step cursor of
  Match end after -> Match end (before ++ after)
  result -> result
next failure _ = failure
