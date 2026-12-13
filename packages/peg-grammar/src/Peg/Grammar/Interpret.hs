{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | An interpreter of grammars that needs no GHC (ADR 0090).
--
-- The interpreter parses an input with a grammar without generating and
-- compiling a parser. It builds the parsers of the rules at run time from
-- the same functions of "Peg.Runtime.Internal" that generated code calls,
-- and runs them with the same entry functions. Left recursion,
-- memoisation, labels, recovery and the expected sets are therefore those
-- of a generated parser: for a grammar that it accepts, the interpreter
-- returns the same 'ParseError' as the generated @parse@, and the same
-- syntax tree as the generated @parseSyntax@ of the grammar with
-- @%syntax@.
--
-- It does not compute the values of the actions, which are Haskell code:
-- it reads neither the actions nor the verbatim blocks. A grammar without
-- @%syntax@ is interpreted as if it had @%syntax@, as
-- @peg-hs parse --format cst@ does; @%token@, @%trivia@ and @%inline@ are
-- taken as written. 'interpretValueRecover' also computes the value of the
-- start rule as JSON (ADR 0105): the values of the rules whose types are
-- inferred or generated (ADR 0075), and @null@ for the values that only
-- Haskell computes.
--
-- Semantic predicates and the arguments of rules are Haskell code too.
-- The interpreter evaluates a small set of expressions:
--
-- * a predicate is @True@, @False@, or @term op term@, where @op@ is one of
--   @==@, @/=@, @<@, @<=@, @>@ and @>=@;
-- * a term is @atom@, @atom + atom@ or @atom - atom@;
-- * an atom is a non-negative decimal integer, the name of a parameter of
--   the rule that no binding on its left hides, or @_col@.
--
-- 'interpreter' rejects a grammar whose predicates are not of this form,
-- or that passes another expression to a parameter that a predicate reads
-- (directly or through other rules). A parameter that no predicate reads
-- is only used by actions: its arguments are not evaluated.
--
-- @
-- case parseGrammar src >>= \\g0 -> either (Left . templateNotes g0) Right (expandTemplates g0 >>= \\g -> check g >>= interpreter g) of
--   Left diags -> mapM_ (TIO.putStrLn . renderDiagnostic file []) diags
--   Right ip -> case interpret ip Nothing input of
--     Left err -> TIO.putStrLn (renderParseError err)
--     Right tree -> TIO.putStr (debugTree (interpreterKindName ip) tree)
-- @
module Peg.Grammar.Interpret
  ( Interpreter
  , interpreter
  , interpreterIgnoringPredicates
  , interpret
  , interpretRecover
  , interpretValueRecover
  , interpreterKindName
  , interpretWith
  , interpretRecoverWith
  , interpretValueRecoverWith
  ) where

import Data.Char (isAlpha, isAlphaNum, isDigit, isSpace)
import qualified Data.Map as ML
import qualified Data.Map.Strict as M
import Data.List (elemIndex, mapAccumL)
import Data.Maybe (fromMaybe, isJust, listToMaybe)
import Data.Set (Set)
import qualified Data.Set as S
import Data.Text (Text)
import qualified Data.Text as T
import Peg.Grammar
import Peg.Grammar.Check (Analysis (..), Memoisation (..), Repetition (..), childLabel, ruleMemoisation, ruleRepetitions)
import Peg.Grammar.JsonShape (Shape (..), Shapes (..), shapes)
import Peg.Grammar.Types (Classification (..), Constructor (..), DataType (..), RuleType (..), countedItems, hasValue, isUnit, unitRules)
import Peg.Runtime.Internal
  ( ArgTable
  , Config (..)
  , P
  , ParseError
  , RepArgTable
  , RepTable
  , ST
  , Stats
  , SyntaxError
  , SyntaxKind (..)
  , SyntaxNode
  , Table
  , andP
  , anyChar
  , captureS
  , choice
  , cls
  , defaultConfig
  , expecting
  , iteration
  , label
  , labeledMessageS
  , labeledS
  , lit
  , many1MemoS
  , many1S
  , manyMemoS
  , manyS
  , memo
  , memoArg
  , memoLR
  , newArgTable
  , newRepArgTable
  , newRepTable
  , newTable
  , node
  , nomemo
  , notP
  , optionalS
  , plain
  , predicate
  , repArgSlot
  , repSlot
  , runParser
  , runParserRecover
  , runSyntaxRecover
  , syntaxRoot
  , token
  , withCol
  )
import Peg.Runtime.Json (Json (..), constructorJson)
import Peg.Runtime.Syntax (Child, textKind)

-- | A grammar prepared for interpretation.
data Interpreter = Interpreter
  { ipPlans :: M.Map Text Plan
  , ipStart :: Text
  , ipKinds :: M.Map Int Text
  , ipTabstop :: Int
  , ipShapes :: Shapes
  }

-- How a rule is run: the function of "Peg.Runtime.Internal" that
-- memoises it, how many of its parameters are read, its display name
-- (@%expect@), how it appears in the tree, and its alternatives.
data Plan = Plan
  { planName :: Text
  , planMemo :: Memoisation
  , planArity :: Int
  , planExpect :: Maybe Text
  , planTree :: Tree
  , planAlts :: [([Step], AltValue)]
  , planRepetitions :: [Repetition]
  }

-- The value of an alternative, from the values of its steps (ADR 0105):
-- none, the value of a step (a rule whose type is inferred), or a
-- constructor of a generated type with the steps of its fields and their
-- shapes.
data AltValue = AltNone | AltPass Int | AltCon Text Text [(Int, Shape)]

data Tree = TreeNode SyntaxKind | TreeToken SyntaxKind | TreeInline

-- An element of a sequence, with the label of its children.
data Step = Step (Maybe Text) Op

-- An expression, with its predicates and arguments interpreted.
data Op
  = OLit String String
  | OCls [(Char, Char)] String
  | OAny
  | -- | A call, with the arguments of the parameters that are read.
    ORef Text [Term]
  | -- | The alternatives, each with the step whose value is the value of
    -- the group, if the group has one.
    OGroup [([Step], Maybe Int)]
  | -- | A repetition, with its number in the rule (ADR 0122).
    OStar Int Op
  | OPlus Int Op
  | OOpt Op
  | OAnd Op
  | ONot Op
  | OCapture Op
  | -- | A label, its message and its recovery rule.
    OLabel Text (Maybe Text) (Maybe Text) Op
  | OPred Bool Cond
  | ODiscard Op

-- An interpretable predicate.
data Cond = CConst Bool | CCmp (Int -> Int -> Bool) Term Term

-- An interpretable term.
data Term = TAtom Atom | TAdd Atom Atom | TSub Atom Atom

-- An atom: an integer, the parameter read at an index, or the column.
data Atom = ALit Int | AParam Int | ACol

-- The parameters visible at a place of a rule: the names of the parameters
-- that no binding on the left hides, with the index of each one among the
-- parameters read.
type Scope = M.Map Text (Maybe Int)

-- Preparing ---------------------------------------------------------------------

-- | Prepare a grammar whose templates are expanded and which passed
-- 'Peg.Grammar.Check.check', with its t'Analysis'. The diagnostics point
-- at the predicates and arguments that the interpreter cannot evaluate,
-- and at the parameters read by predicates whose type is not @Int@; they
-- are sorted by location. Errors inside a template are reported in its
-- body: 'Peg.Grammar.Templates.templateNotes' adds the call to them, as
-- for 'Peg.Grammar.Check.check'.
--
-- An error reads
-- @the interpreter cannot evaluate the predicate &{ isKeyword n }@ or
-- @the interpreter cannot evaluate the argument T.length e@.
interpreter :: Grammar -> Analysis -> Either [Diagnostic] Interpreter
interpreter g an = case M.elems (M.fromList (map keyed errors)) of
  [] -> Right ip
  es -> Left es
  where
    keyed d = ((diagLoc d, diagMessage d), d)
    rules = grammarRules g
    ruleMap = M.fromList [(ruleName r, r) | r <- rules]
    readSets = readParams rules
    readOf n = M.findWithDefault S.empty n readSets
    -- The parameters read, in the order of the rule.
    readOrder r = [paramName p | p <- ruleParams r, S.member (paramName p) (readOf (ruleName r))]
    -- The grammar is run as with %syntax (ADR 0036), whose rules without a
    -- type annotation have type () (ADR 0068).
    units = unitRules g {grammarSyntax = Just (fromMaybe (Loc 0 1 1) (grammarSyntax g))}
    inline = S.fromList (map unLoc (grammarInline g))
    tokens = S.fromList (map unLoc (grammarTokens g))
    kinds = zip [ruleName r | r <- rules, not (S.member (ruleName r) inline)] [2 ..]
    kindOf = M.fromList kinds
    errors =
      concatMap ruleErrors rules
        ++ [ Diagnostic (locOf (paramType p)) ("the interpreter cannot read the parameter " <> paramName p <> ", which is not of type Int")
           | r <- rules
           , p <- ruleParams r
           , S.member (paramName p) (readOf (ruleName r))
           , T.strip (unLoc (paramType p)) /= "Int"
           ]
    ruleErrors r =
      [ d
      | (scope, site) <- sites r
      , d <- case site of
          SitePred b c
            | isJust (parseCond (scopeOf r scope) (unLoc c)) -> []
            | otherwise -> [Diagnostic (locOf c) ("the interpreter cannot evaluate the predicate " <> (if b then "&{ " else "!{ ") <> T.strip (unLoc c) <> " }")]
          SiteArg callee k c
            | not (isReadArg callee k) -> []
            | isJust (parseTerm (scopeOf r scope) (unLoc c)) -> []
            | otherwise -> [Diagnostic (locOf c) ("the interpreter cannot evaluate the argument " <> T.strip (unLoc c))]
          SiteTemplate l -> [Diagnostic l "the interpreter needs a grammar whose templates are expanded"]
      ]
    isReadArg callee k = case M.lookup callee ruleMap of
      Just r' | Just p <- listToMaybe (drop k (ruleParams r')) -> S.member (paramName p) (readOf callee)
      _ -> False
    scopeOf r visible = M.fromList [(n, lookup n (zip (readOrder r) [0 ..])) | n <- S.toList visible]
    ip =
      Interpreter
        { ipPlans = M.fromList [(ruleName r, plan r) | r <- rules]
        , ipStart = analysisStart an
        , ipKinds = M.fromList [(k, n) | (n, k) <- kinds]
        , ipTabstop = maybe 0 unLoc (grammarTabstop g)
        , ipShapes = shapesOf
        }
    -- The values are those of the grammar as written (ADR 0105).
    shapesOf = shapes g (analysisTypes an)
    valueUnits = analysisUnit an
    altValue r a =
      let items = altItems a
          fields = [k | (k, i) <- zip [0 ..] items, hasValue valueUnits (itemExpr i), not (isUnit valueUnits (itemExpr i))]
       in case M.lookup (ruleName r) (classRules (analysisTypes an)) of
            Just (Generated d) ->
              AltCon
                (dataName d)
                (maybe (dataName d) conName (listToMaybe [c | c <- dataConstructors d, conAltLoc c == altLoc a]))
                [(k, exprShape shapesOf (itemExpr (items !! k))) | k <- fields]
            Just (Inferred _) -> maybe AltNone AltPass (listToMaybe fields)
            _ -> AltNone
    groupValue alts is
      | hasValue valueUnits (EGroup alts), [i] <- countedItems valueUnits is = elemIndex i is
      | otherwise = Nothing
    plan r =
      Plan
        { planName = ruleName r
        , planMemo = ruleMemoisation g an r
        , planArity = length (readOrder r)
        , planExpect = listToMaybe [unLoc d | (Located _ n, d) <- grammarExpects g, n == ruleName r]
        , planTree = case M.lookup (ruleName r) kindOf of
            Nothing -> TreeInline
            Just k
              | S.member (ruleName r) tokens -> TreeToken (SyntaxKind k)
              | otherwise -> TreeNode (SyntaxKind k)
        , planAlts = zip (snd (mapAccumL (altSteps r) 0 (ruleAlts r))) [altValue r a | a <- ruleAlts r]
        , planRepetitions = ruleRepetitions g an r
        }
    -- The repetitions are numbered as 'ruleRepetitions' numbers them: the
    -- alternatives and their elements in order, and each expression in
    -- pre-order. The number is that of the last repetition before.
    altSteps r n a =
      mapAccumL
        (\k (visible, i) -> Step (childLabel units i) <$> op (scopeOf r visible) k (itemExpr i))
        n
        (withVisible r (altItems a))
    op scope n = \case
      ELit t o -> (n, OLit (T.unpack t) (T.unpack o))
      EClass rs o -> (n, OCls rs (T.unpack o))
      EAny -> (n, OAny)
      ERef _ name args ->
        let params = maybe [] ruleParams (M.lookup name ruleMap)
         in (n, ORef name [term scope (unLoc a) | (p, a) <- zip params args, S.member (paramName p) (readOf name)])
      EGroup alts ->
        let (n', alts') = mapAccumL (\k is -> (\steps -> (steps, groupValue alts is)) <$> mapAccumL (\k' i -> Step Nothing <$> op scope k' (itemExpr i)) k is) n alts
         in (n', OGroup alts')
      EStar x -> OStar (n + 1) <$> op scope (n + 1) x
      EPlus x -> OPlus (n + 1) <$> op scope (n + 1) x
      EOpt x -> OOpt <$> op scope n x
      EAnd x -> OAnd <$> op scope n x
      ENot x -> ONot <$> op scope n x
      ECapture x -> OCapture <$> op scope n x
      ELabel _ x l ->
        OLabel
          l
          (listToMaybe [unLoc m | (Located _ l', m) <- grammarMessages g, l' == l])
          (listToMaybe [unLoc x' | (Located _ l', x') <- grammarRecovers g, l' == l])
          <$> op scope n x
      EPred b c -> (n, OPred b (fromMaybe (CConst False) (parseCond scope (unLoc c))))
      EDiscard x -> ODiscard <$> op scope n x
      ETemplate {} -> (n, OPred True (CConst False))
    term scope c = fromMaybe (TAtom (ALit 0)) (parseTerm scope c)

-- | 'interpreter', ignoring the predicates that it cannot evaluate (ADR
-- 0113), with a warning for each one. An ignored predicate, @&{ e }@ or
-- @!{ e }@, succeeds without reading the input. The predicates to ignore
-- are decided once for the grammar:
--
-- * a predicate is evaluated when its code has the form of 'interpreter'
--   with every parameter of the rule that no binding on its left hides as
--   an atom, every parameter that it reads (through the arguments of the
--   callers too) is of type @Int@, and every argument passed to those
--   parameters has the form of a term;
-- * the others are ignored, and the parameters read are those of the
--   predicates evaluated.
--
-- This is the fixed point of ADR 0113: whether a predicate is evaluated
-- depends only on the parameters that it reads itself, so removing the
-- others changes nothing. The warning reads
-- @the predicate &{ isKeyword n } is ignored@; the warnings are one per
-- location and text, sorted by location. The errors are those of
-- 'interpreter' that remain: the templates that are not expanded.
--
-- The result of an ignored predicate is not that of the Haskell code: the
-- grammar may accept an input that the generated parser rejects, and
-- reject one that it accepts.
interpreterIgnoringPredicates :: Grammar -> Analysis -> ([Diagnostic], Either [Diagnostic] Interpreter)
interpreterIgnoringPredicates g an = (warnings, interpreter g {grammarRules = map rewrite rules} an)
  where
    rules = grammarRules g
    ruleMap = M.fromList [(ruleName r, r) | r <- rules]
    -- The predicates of each rule, with the parameters visible there.
    preds = [(ruleName r, visible, b, c) | r <- rules, (visible, SitePred b c) <- sites r]
    ignored = S.fromList [(n, locOf c) | (n, visible, _, c) <- preds, not (evaluated n visible c)]
    warnings =
      M.elems . M.fromList $
        [ ((locOf c, m), Diagnostic (locOf c) m)
        | (n, _, b, c) <- preds
        , S.member (n, locOf c) ignored
        , let m = "the predicate " <> (if b then "&{ " else "!{ ") <> T.strip (unLoc c) <> " } is ignored"
        ]
    -- Every visible parameter is an atom.
    allAtoms visible = M.fromSet (const (Just 0)) visible
    evaluated n visible c =
      isJust (parseCond (allAtoms visible) (unLoc c))
        && all goodParam (S.toList (readThrough (S.fromList [(n, v) | v <- names visible c])))
    names visible (Located l c) = [v | Located _ v <- codeVariables l c, S.member v visible]
    -- The calls of the grammar: the caller, the parameters visible at the
    -- call, the rule called, the index of the parameter and the argument.
    calls = [(ruleName r, visible, callee, k, c) | r <- rules, (visible, SiteArg callee k c) <- sites r]
    paramAt callee k = fmap paramName (M.lookup callee ruleMap >>= listToMaybe . drop k . ruleParams)
    argsOf (callee, p) = [(caller, visible, c) | (caller, visible, callee', k, c) <- calls, callee' == callee, paramAt callee k == Just p]
    -- The parameters read, from those given and through the arguments
    -- that the callers pass to them.
    readThrough s =
      let next = S.union s (S.fromList [(caller, v) | rp <- S.toList s, (caller, visible, c) <- argsOf rp, v <- names visible c])
       in if next == s then s else readThrough next
    goodParam rp@(n, p) =
      maybe False (\r -> and [T.strip (unLoc (paramType q)) == "Int" | q <- ruleParams r, paramName q == p]) (M.lookup n ruleMap)
        && and [isJust (parseTerm (allAtoms visible) (unLoc c)) | (_, visible, c) <- argsOf rp]
    rewrite r = r {ruleAlts = [a {altItems = [i {itemExpr = expr (ruleName r) (itemExpr i)} | i <- altItems a]} | a <- ruleAlts r]}
    expr n = \case
      EPred b c | S.member (n, locOf c) ignored -> EPred b (Located (locOf c) (if b then "True" else "False"))
      EGroup alts -> EGroup [[i {itemExpr = expr n (itemExpr i)} | i <- is] | is <- alts]
      EStar x -> EStar (expr n x)
      EPlus x -> EPlus (expr n x)
      EOpt x -> EOpt (expr n x)
      EAnd x -> EAnd (expr n x)
      ENot x -> ENot (expr n x)
      ECapture x -> ECapture (expr n x)
      ELabel l x t -> ELabel l (expr n x) t
      EDiscard x -> EDiscard (expr n x)
      e -> e

-- The places of a rule's code that the interpreter reads, each with the
-- parameters visible there.
data Site
  = SitePred Bool (Located Text)
  | -- | An argument of a call: the rule called and the index of the
    -- parameter.
    SiteArg Text Int (Located Text)
  | SiteTemplate Loc

sites :: Rule -> [(Set Text, Site)]
sites r = concat [[(visible, s) | s <- exprSites (itemExpr i)] | a <- ruleAlts r, (visible, i) <- withVisible r (altItems a)]
  where
    exprSites = \case
      EPred b c -> [SitePred b c]
      ERef _ n args -> [SiteArg n k c | (k, c) <- zip [0 ..] args]
      ETemplate l _ _ _ -> [SiteTemplate l]
      EGroup alts -> concatMap (concatMap (exprSites . itemExpr)) alts
      EStar x -> exprSites x
      EPlus x -> exprSites x
      EOpt x -> exprSites x
      EAnd x -> exprSites x
      ENot x -> exprSites x
      ECapture x -> exprSites x
      ELabel _ x _ -> exprSites x
      EDiscard x -> exprSites x
      _ -> []

-- The items of an alternative, each with the parameters of the rule that
-- no binding on its left hides (ADR 0081). The code of an item sees the
-- bindings at the top of the sequence on its left, from inside a group too
-- (ADR 0082); the bindings inside a group are not visible (ADR 0083).
withVisible :: Rule -> [Item] -> [(Set Text, Item)]
withVisible r items = zip (scanl hide params items) items
  where
    params = S.fromList (map paramName (ruleParams r))
    hide s i = maybe s (`S.delete` s) (itemBind i)

-- The parameters that are read, by rule: those whose names appear in the
-- predicates of the rule, or in the arguments that it passes to the
-- parameters read of the rules it calls. A fixed point.
readParams :: [Rule] -> M.Map Text (Set Text)
readParams rules = go (M.fromList [(ruleName r, S.empty) | r <- rules])
  where
    paramsOf = M.fromList [(ruleName r, map paramName (ruleParams r)) | r <- rules]
    go cur =
      let next = M.fromList [(ruleName r, S.unions (map (siteReads cur) (sites r))) | r <- rules]
       in if next == cur then cur else go next
    siteReads cur (visible, site) = case site of
      SitePred _ c -> names visible c
      SiteArg callee k c
        | Just p <- listToMaybe (drop k (M.findWithDefault [] callee paramsOf))
        , S.member p (M.findWithDefault S.empty callee cur) ->
            names visible c
      _ -> S.empty
    names visible (Located l c) = S.fromList [n | Located _ n <- codeVariables l c, S.member n visible]

-- Expressions -------------------------------------------------------------------

data Tok = TInt Int | TName Text | TOp Text

tokens' :: Text -> Maybe [Tok]
tokens' t0 = go (T.unpack t0)
  where
    go s = case s of
      [] -> Just []
      c : rest
        | isSpace c -> go rest
        | isDigit c -> let (ds, more) = span isDigit s in (TInt (fromInteger (read ds)) :) <$> go more
        | isAlpha c || c == '_' -> let (xs, more) = span (\x -> isAlphaNum x || x == '_' || x == '\'') s in (TName (T.pack xs) :) <$> go more
        | otherwise -> case [o | o <- operators, T.unpack o == take (T.length o) s] of
            o : _ -> (TOp o :) <$> go (drop (T.length o) s)
            [] -> Nothing
    operators = ["==", "/=", "<=", ">=", "<", ">", "+", "-"]

-- The predicate of the code, if the interpreter can evaluate it.
parseCond :: Scope -> Text -> Maybe Cond
parseCond scope code =
  tokens' code >>= \case
    [TName "True"] -> Just (CConst True)
    [TName "False"] -> Just (CConst False)
    ts -> case break isCmp ts of
      (l, TOp o : r) | Just f <- lookup o comparisons -> CCmp f <$> termOf scope l <*> termOf scope r
      _ -> Nothing
  where
    isCmp = \case
      TOp o -> isJust (lookup o comparisons)
      _ -> False
    comparisons = [("==", (==)), ("/=", (/=)), ("<", (<)), ("<=", (<=)), (">", (>)), (">=", (>=))]

-- The term of the code, if the interpreter can evaluate it.
parseTerm :: Scope -> Text -> Maybe Term
parseTerm scope code = tokens' code >>= termOf scope

termOf :: Scope -> [Tok] -> Maybe Term
termOf scope = \case
  [a] -> TAtom <$> atomOf scope a
  [a, TOp "+", b] -> TAdd <$> atomOf scope a <*> atomOf scope b
  [a, TOp "-", b] -> TSub <$> atomOf scope a <*> atomOf scope b
  _ -> Nothing

atomOf :: Scope -> Tok -> Maybe Atom
atomOf scope = \case
  TInt k -> Just (ALit k)
  TName "_col" -> Just ACol
  TName n -> AParam <$> (M.lookup n scope >>= id)
  TOp _ -> Nothing

evalCond :: [Int] -> Int -> Cond -> Bool
evalCond args col = \case
  CConst b -> b
  CCmp f a b -> f (evalTerm args col a) (evalTerm args col b)

evalTerm :: [Int] -> Int -> Term -> Int
evalTerm args col = \case
  TAtom a -> atom a
  TAdd a b -> atom a + atom b
  TSub a b -> atom a - atom b
  where
    atom = \case
      ALit k -> k
      AParam k -> args !! k
      ACol -> col

-- Running -----------------------------------------------------------------------

-- The value of every parser and the children in the tree.
type R = (V, [Child])

-- A value (ADR 0105): none (a value that is not written), the text of a
-- capture, a list, an option, or the value of a constructor of a generated
-- type, already written.
data V = VNone | VText Text | VList [V] | VMaybe (Maybe V) | VJson Json

-- The JSON of a value of a shape.
toJson :: Shape -> V -> Json
toJson s v = case (s, v) of
  (ShapeText, VText t) -> JString t
  (ShapeList e, VList vs) -> JArray (map (toJson e) vs)
  (ShapeMaybe e, VMaybe m) -> maybe JNull (toJson e) m
  (ShapeData _, VJson j) -> j
  _ -> JNull

-- The memo tables of the rules, by name, and of the suffixes of the
-- repetitions memoised (ADR 0122), by name and number.
data Store s = Store
  { stTables :: M.Map Text (Table s R)
  , stArgTables :: M.Map Text (ArgTable s [Int] R)
  , stRepTables :: M.Map (Text, Int) (RepTable s)
  , stRepArgTables :: M.Map (Text, Int) (RepArgTable s [Int])
  }

newStore :: Interpreter -> ST s (Store s)
newStore ip =
  Store
    <$> traverse (const newTable) (M.filter ((`elem` [Memoised, MemoisedLeftRecursive]) . planMemo) (ipPlans ip))
    <*> traverse (const newArgTable) (M.filter ((== MemoisedWithArguments) . planMemo) (ipPlans ip))
    <*> traverse (const newRepTable) (repetitions (/= MemoisedWithArguments))
    <*> traverse (const newRepArgTable) (repetitions (== MemoisedWithArguments))
  where
    repetitions which =
      M.fromList
        [ ((planName pl, k), ())
        | pl <- M.elems (ipPlans ip)
        , which (planMemo pl)
        , (k, rp) <- zip [1 ..] (planRepetitions pl)
        , repetitionMemoised rp
        ]

-- The parsers of the rules, given the values of their parameters read.
-- The table refers to itself: it is lazy. Without values, every value is
-- 'VNone'.
parsers :: Bool -> Interpreter -> ML.Map Text ([Int] -> P (Store s) s R)
parsers values ip = table
  where
    table = ML.map rule (ipPlans ip)
    rule pl =
      let name = T.unpack (planName pl)
          key = planName pl
          body args = wrapExpect pl (wrapTree pl (choice (map (sequenceOf pl args) (planAlts pl))))
          shared = case planMemo pl of
            Memoised -> memo ((M.! key) . stTables) name (body [])
            MemoisedLeftRecursive -> memoLR ((M.! key) . stTables) name (body [])
            _ -> nomemo name (body [])
       in case planMemo pl of
            MemoisedWithArguments -> \args -> memoArg ((M.! key) . stArgTables) name args (body args)
            NotMemoised | planArity pl > 0 -> \args -> nomemo name (body args)
            _ -> const shared
    wrapExpect pl = maybe id (expecting . T.unpack) (planExpect pl)
    wrapTree pl = case planTree pl of
      TreeNode k -> node k
      TreeToken k -> token k
      TreeInline -> id
    sequenceOf pl args (steps, value) = (\rs -> (if values then valueOf value (map fst rs) else VNone, concatMap snd rs)) <$> traverse (step pl args) steps
    valueOf value vs = case value of
      AltNone -> VNone
      AltPass k -> vs !! k
      AltCon ty con fields -> VJson (constructorJson (T.unpack ty) (T.unpack con) [toJson sh (vs !! k) | (k, sh) <- fields])
    none = fmap (\(_, kids) -> (VNone, kids))
    list = fmap (\(vs, kids) -> (VList vs, kids))
    step pl args (Step l o) = maybe id (label . T.unpack) l (parserOf pl args o)
    call n = table ML.! n
    -- A repetition of the rule of the plan (ADR 0122): its suffixes are
    -- memoised in the table of its number, with the arguments of the rule
    -- as part of the key if it has any, or it is a loop whose iterations
    -- are counted.
    repetition pl args k one x =
      let rp = planRepetitions pl !! (k - 1)
          name = T.unpack (repetitionName rp)
          slot
            | planMemo pl == MemoisedWithArguments = repArgSlot args . (M.! (planName pl, k)) . stRepArgTables
            | otherwise = repSlot . (M.! (planName pl, k)) . stRepTables
       in list $ case (repetitionMemoised rp, one) of
            (True, False) -> manyMemoS slot name x
            (True, True) -> many1MemoS slot name x
            (False, False) -> manyS (iteration name x)
            (False, True) -> many1S (iteration name x)
    parserOf pl args = \case
      OLit t o -> none (plain (lit t o))
      OCls rs o -> none (plain (cls rs o))
      OAny -> none (plain anyChar)
      ORef n [] -> call n []
      ORef n terms -> withCol (\col -> call n (map (evalTerm args col) terms))
      OGroup alts -> choice (map (sequenceOf pl args . fmap (maybe AltNone AltPass)) alts)
      OStar k x -> repetition pl args k False (parserOf pl args x)
      OPlus k x -> repetition pl args k True (parserOf pl args x)
      OOpt x -> (\(v, kids) -> (VMaybe v, kids)) <$> optionalS (parserOf pl args x)
      OAnd x -> none (plain (andP (parserOf pl args x)))
      ONot x -> none (plain (notP (parserOf pl args x)))
      OCapture x -> (\(t, kids) -> (VText t, kids)) <$> captureS (parserOf pl args x)
      OLabel l msg rec x ->
        let recovery = fmap (\r -> none (call r [])) rec
         in case msg of
              Just m -> labeledMessageS (T.unpack l) (T.unpack m) recovery (parserOf pl args x)
              Nothing -> labeledS (T.unpack l) recovery (parserOf pl args x)
      OPred b c -> none (plain (predicate (\col -> evalCond args col c == b)))
      ODiscard x -> none (parserOf pl args x)

-- The rule to start from, and the kind of the root of the tree.
startOf :: Interpreter -> Maybe Text -> (Text, SyntaxKind)
startOf ip entry = case M.lookup name (ipPlans ip) of
  Just pl
    | planArity pl == 0 -> (name, kind pl)
    | otherwise -> error ("Peg.Grammar.Interpret: the rule " <> T.unpack name <> " takes parameters")
  Nothing -> error ("Peg.Grammar.Interpret: no rule " <> T.unpack name)
  where
    name = fromMaybe (ipStart ip) entry
    kind pl = case planTree pl of
      TreeNode k -> k
      TreeToken k -> k
      TreeInline -> textKind

-- | Parse the input from a rule, the start rule when 'Nothing'. Any rule of
-- the grammar may be given, except one whose parameters are read by
-- predicates; another name is an error (a call of 'error'). The rule must
-- match the whole input, as with the generated @parse@ and @parseSyntax@.
interpret :: Interpreter -> Maybe Text -> Text -> Either ParseError SyntaxNode
interpret ip entry = fst . interpretWith defaultConfig ip entry

-- | Parse with recovery (ADR 0021), as the generated @parseSyntaxRecover@:
-- the tree, which covers every input, and the syntax errors recovered from.
interpretRecover :: Interpreter -> Maybe Text -> Text -> (SyntaxNode, [SyntaxError])
interpretRecover ip entry input =
  let (tree, errs, _) = interpretRecoverWith defaultConfig ip entry input
   in (tree, errs)

-- | 'interpretRecover' with a configuration, returning the counters (for
-- tests, ADR 0122), as 'interpretWith'. 'cfgRecover' has no effect.
interpretRecoverWith :: Config -> Interpreter -> Maybe Text -> Text -> (SyntaxNode, [SyntaxError], Stats)
interpretRecoverWith cfg ip entry input =
  let (name, k) = startOf ip entry
   in runSyntaxRecover (config ip cfg) (newStore ip) ((parsers False ip ML.! name) []) k input

-- | 'interpretRecover', with the value of the rule as JSON (ADR 0105):
-- 'Nothing' when there are syntax errors. The value is that of the
-- grammar as written: a rule whose type is generated (ADR 0075) is an
-- object of @type@, @constructor@ and @fields@, a capture a string, a list
-- an array, and @Maybe@ @null@ or the value. The values of rules with
-- type annotations or actions, of the rules of a grammar with @%syntax@,
-- and @()@, are @null@ (see "Peg.Grammar.JsonShape").
interpretValueRecover :: Interpreter -> Maybe Text -> Text -> (SyntaxNode, [SyntaxError], Maybe Json)
interpretValueRecover ip entry input =
  let (tree, errs, value, _) = interpretValueRecoverWith defaultConfig ip entry input
   in (tree, errs, value)

-- | 'interpretValueRecover' with a configuration, returning the counters
-- of the parse of the value (for tests, ADR 0122), as 'interpretWith'.
-- 'cfgRecover' has no effect.
interpretValueRecoverWith :: Config -> Interpreter -> Maybe Text -> Text -> (SyntaxNode, [SyntaxError], Maybe Json, Stats)
interpretValueRecoverWith cfg ip entry input =
  let (tree, errs, _) = interpretRecoverWith cfg ip entry input
      (name, _) = startOf ip entry
      (value, _, st) = runParserRecover (config ip cfg) (newStore ip) ((parsers True ip ML.! name) []) input
   in (tree, errs, if null errs then toJson (ruleShape (ipShapes ip) name) . fst <$> value else Nothing, st)

-- | The name of a syntax kind: the rule name, or that of the text and error
-- kinds, as the generated @nameOfSyntaxKind@ of the grammar with
-- @%syntax@ gives it. The kinds are numbered in the same order.
interpreterKindName :: Interpreter -> SyntaxKind -> Text
interpreterKindName ip (SyntaxKind k) = case k of
  0 -> "TEXT"
  1 -> "ERROR"
  _ -> M.findWithDefault "UNKNOWN" k (ipKinds ip)

-- | 'interpret' with a configuration, returning the counters (for tests).
-- The tab stop of the configuration is replaced by that of @%tabstop@, as
-- in the generated @peg'parseWith@. A parameter that no predicate reads is
-- not part of the key of the memo table, so a grammar with such
-- parameters may evaluate fewer times than the generated parser.
interpretWith :: Config -> Interpreter -> Maybe Text -> Text -> (Either ParseError SyntaxNode, Stats)
interpretWith cfg ip entry input =
  let (name, k) = startOf ip entry
      (r, st) = runParser (config ip cfg) (newStore ip) ((parsers False ip ML.! name) []) input
   in (fmap (syntaxRoot input k . snd) r, st)

config :: Interpreter -> Config -> Config
config ip cfg = cfg {cfgTabstop = ipTabstop ip}
