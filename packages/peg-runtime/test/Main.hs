{-# LANGUAGE OverloadedStrings #-}
module Main (main) where

import Control.Exception (ErrorCall, bracket, evaluate, try)
import Control.Monad (filterM)
import Data.List (isInfixOf, isPrefixOf)
import qualified Data.ByteString as BS
import Data.Char (ord)
import Data.Either (isRight)
import Data.Maybe (fromMaybe)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.Unsafe as TU
import Data.Word (Word8)
import Peg.Runtime (Utf8Error (..), decodeInput, renderUtf8Error)
import Peg.Runtime.Cbor (renderCbor, renderInvalidUtf8ErrorCbor, renderParseResultCborPure)
import Peg.Runtime.Cbor.Direct (hPutParseResultCbor, renderParseResultCbor)
import Peg.Runtime.Internal
import Peg.Runtime.Json (Json (..), parseResultJson)
import qualified Peg.Runtime.Syntax as Syntax
import Peg.Runtime.Entry (parseCborCst)
import CborTests (cborTests)
import System.Directory (doesFileExist, getTemporaryDirectory, removeFile)
import System.IO (BufferMode (NoBuffering), Handle, SeekMode (AbsoluteSeek), hClose, hSeek, hSetBuffering, openBinaryTempFile)
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck hiding (label)

main :: IO ()
main =
  defaultMain $
    testGroup
      "peg-runtime"
      [ positionTests
      , errorTests
      , combinatorTests
      , memoTests
      , leftRecursionTests
      , columnTests
      , recoveryTests
      , greenTreeTests
      , expectingTests
      , messageTests
      , inputTests
      , cborTests
      , directCborTests
      , entryTests
      , adr0145Tests
      , adr0149Tests
      , adr0152Tests
      , adr0156Tests
      ]

-- A store with no tables, for parsers that do not use rules.
data NoStore s = NoStore

parseWith :: Config -> (forall s. P (NoStore s) s a) -> Text -> Either ParseError a
parseWith cfg p t = fst (runParser cfg (pure NoStore) p t)

parse0 :: (forall s. P (NoStore s) s a) -> Text -> Either ParseError a
parse0 = parseWith defaultConfig

-- Positions --------------------------------------------------------------------

posAfter :: Text -> Text -> Pos
posAfter prefix rest =
  case parse0 (lit (T.unpack prefix) "p" >> spanFrom 0 >>= \s -> skipMany anyChar >> pure (spanEnd s)) (prefix <> rest) of
    Right p -> p
    Left e -> error (show e)

positionTests :: TestTree
positionTests =
  testGroup
    "positions"
    [ testCase "start of input" $ posAfter "" "x" @?= Pos 0 1 1
    , testCase "LF starts a line" $ posAfter "ab\n" "c" @?= Pos 3 2 1
    , testCase "CRLF: CR is the last character of the line" $ posAfter "ab\r" "\nc" @?= Pos 3 1 4
    , testCase "after CRLF" $ posAfter "ab\r\n" "c" @?= Pos 4 2 1
    , testCase "lone CR is not a newline" $ posAfter "a\rb" "c" @?= Pos 3 1 4
    , testCase "tab is one column" $ posAfter "\t\t" "x" @?= Pos 2 1 3
    , testCase "multibyte characters count once" $ posAfter "あい" "う" @?= Pos 6 1 3
    , testCase "astral plane character" $ posAfter "\x1F600" "x" @?= Pos 4 1 2
    , testCase "span of an alternative" $
        parse0 (lit "a\n" "a" >> getOffset >>= \o -> lit "bc" "bc" >> spanFrom o) "a\nbc"
          @?= Right (Span (Pos 2 2 1) (Pos 4 2 3))
    -- The generated code takes _span from the offset at the start of the
    -- sequence to the offset after it (ADR 0008).
    , testCase "a lookahead does not move the span (ADR 0081)" $ do
        let spanOf :: (forall s. P (NoStore s) s ()) -> Either ParseError Span
            spanOf p = parse0 (getOffset >>= \o -> p >> spanFrom o >>= \s -> skipMany anyChar >> pure s) "abc"
        spanOf (lit "a" "'a'" >> andP (lit "bc" "'bc'")) @?= Right (Span (Pos 0 1 1) (Pos 1 1 2))
        spanOf (lit "a" "'a'" >> notP (lit "x" "'x'")) @?= Right (Span (Pos 0 1 1) (Pos 1 1 2))
        spanOf (andP (lit "ab" "'ab'") >> notP (lit "b" "'b'")) @?= Right (Span (Pos 0 1 1) (Pos 0 1 1))
    , testCase "a span across multibyte characters is in bytes (ADR 0081)" $
        parse0 (lit "あ" "'あ'" >> getOffset >>= \o -> lit "い\x1F600" "'い\x1F600'" >> andP (lit "う" "'う'") >> spanFrom o >>= \s -> skipMany anyChar >> pure s) "あい\x1F600う"
          @?= Right (Span (Pos 3 1 2) (Pos 10 1 4))
    ]

-- Errors -----------------------------------------------------------------------

errorTests :: TestTree
errorTests =
  testGroup
    "errors"
    [ testCase "expected set at the farthest position" $
        fmap renderParseError (flipE (parse0 (lit "1" "'1'" >> choice [lit "+" "'+'", cls [('0', '9')] "[0-9]"]) "1*"))
          @?= Right "1:2: expected '+' or [0-9]"
    , testCase "a farther failure wins" $
        fmap (posOffset . parseErrorPos) (flipE (parse0 (choice [lit "ab" "'ab'" >> lit "c" "'c'", lit "a" "'a'" >> lit "x" "'x'"]) "abd"))
          @?= Right 2
    , testCase "leftover input expects the end" $
        fmap renderParseError (flipE (parse0 (lit "a" "'a'") "ab"))
          @?= Right "1:2: expected end of input"
    , testCase "failures inside a negative lookahead are not reported" $
        fmap (S.toList . parseErrorExpected) (flipE (parse0 (notP (lit "ab" "'ab'") >> lit "x" "'x'") "a"))
          @?= Right [ExpectedLiteral "'x'"]
    , testCase "predicate failures add nothing" $
        fmap (S.toList . parseErrorExpected) (flipE (parse0 (predicate (const False)) "a"))
          @?= Right []
    , testCase "expectations are ordered by kind, then text" $
        fmap (S.toList . parseErrorExpected) (flipE (parse0 (choice [anyChar >> anyChar, cls [('a', 'a')] "[a]", lit "z" "'z'"]) ""))
          @?= Right [ExpectedLiteral "'z'", ExpectedClass "[a]", ExpectedAny]
    , testCase "render with three expectations" $
        renderParseError (ParseError (Pos 0 3 7) (S.fromList [ExpectedLiteral "'a'", ExpectedLiteral "'b'", ExpectedEnd]) Nothing Nothing)
          @?= "3:7: expected 'a', 'b' or end of input"
    , testCase "render with no expectations" $
        renderParseError (ParseError (Pos 0 1 1) S.empty Nothing Nothing) @?= "1:1: parse error"
    ]

flipE :: Either a b -> Either b a
flipE = either Right Left

-- Combinators ------------------------------------------------------------------

combinatorTests :: TestTree
combinatorTests =
  testGroup
    "combinators"
    [ testCase "capture returns consumed text" $
        parse0 (capture (skipMany1 (cls [('0', '9')] "[0-9]"))) "123" @?= Right "123"
    , testCase "many collects" $
        parse0 (many (capture anyChar)) "abc" @?= Right ["a", "b", "c"]
    , testCase "optional" $
        parse0 (optional (lit "x" "x") >>= \m -> lit "y" "y" >> pure m) "y" @?= Right Nothing
    , testCase "andP consumes nothing" $
        parse0 (andP (lit "ab" "ab") >> capture (skipMany anyChar)) "ab" @?= Right "ab"
    , testCase "literal of any length matches by bytes" $
        parse0 (lit "あい" "'あい'") "あい" @?= Right ()
    , testCase "class matches a code point" $
        parse0 (cls [('ぁ', 'ん')] "[ぁ-ん]") "か" @?= Right ()
    ]

-- Memoisation ------------------------------------------------------------------

data Tree = Leaf Int | Add Tree Tree | Sub Tree Tree | Call Tree | Dot Tree
  deriving (Eq, Show)

-- A non-left-recursive grammar with heavy backtracking:
--   S <- A '!' / A '?' / A
--   A <- [0-9] A / [0-9]
data SA s = SA {tS :: Table s Int, tA :: Table s Int}

newSA :: ST s (SA s)
newSA = SA <$> newTable <*> newTable

ruleS :: P (SA s) s Int
ruleS =
  memo tS "S" $
    choice [ruleA >>= \a -> a <$ lit "!" "'!'", ruleA >>= \a -> a <$ lit "?" "'?'", ruleA]

ruleA :: P (SA s) s Int
ruleA =
  memo tA "A" $
    choice [cls [('0', '9')] "[0-9]" >> (+ 1) <$> ruleA, 1 <$ cls [('0', '9')] "[0-9]"]

runSA :: Config -> Text -> (Either ParseError Int, Stats)
runSA cfg = runParser cfg newSA ruleS

counting :: Config
counting = defaultConfig {cfgCount = True}

memoTests :: TestTree
memoTests =
  testGroup
    "memoisation"
    [ testCase "each rule body runs at most once per offset" $ do
        let (r, st) = runSA counting "12345?"
        r @?= Right 5
        assertBool "no rule evaluated twice" (all (<= 1) (M.elems (statsEvaluations st)))
    , testCase "memo entries equal the evaluated rule and offset pairs" $ do
        let (_, st) = runSA counting "12345?"
        statsMemoEntries st @?= M.size (statsEvaluations st)
    , testProperty "memoisation does not change results or errors" $
        forAll (listOf (elements "0123456789!?x")) $ \s ->
          let t = T.pack s
           in fst (runSA defaultConfig t) === fst (runSA defaultConfig {cfgMemo = False} t)
    ]

-- Left recursion ---------------------------------------------------------------

-- E <- E '+' N / E '-' N / N ; N <- [0-9]
data SE s = SE {tE :: Table s Tree, tN :: Table s Tree}

newSE :: ST s (SE s)
newSE = SE <$> newTable <*> newTable

ruleE :: P (SE s) s Tree
ruleE =
  memoLR tE "E" $
    choice
      [ do l <- ruleE; lit "+" "'+'"; Add l <$> ruleN
      , do l <- ruleE; lit "-" "'-'"; Sub l <$> ruleN
      , ruleN
      ]

ruleN :: P (SE s) s Tree
ruleN = memo tN "N" (Leaf . read . T.unpack <$> capture (cls [('0', '9')] "[0-9]"))

-- The indirect left recursion example of Medeiros et al.:
--   L <- P '.x' / 'x' ; P <- P '(n)' / L
data SL s = SL {tL :: Table s Tree, tP :: Table s Tree}

newSL :: ST s (SL s)
newSL = SL <$> newTable <*> newTable

ruleL :: P (SL s) s Tree
ruleL = memoLR tL "L" (choice [Dot <$> (ruleP <* lit ".x" "'.x'"), Leaf 0 <$ lit "x" "'x'"])

ruleP :: P (SL s) s Tree
ruleP = memoLR tP "P" (choice [Call <$> (ruleP <* lit "(n)" "'(n)'"), ruleL])

-- A rule that reads another left-recursive rule through a memoised helper:
--   X <- X 'b' / H ; H <- Y ; Y <- Y 'a' / 'a'
-- is not affected by discarding; the case below is:
--   A <- B 'c' / 'a' ; B <- C ; C <- A 'b'
-- where B and C are evaluated inside A's growth and memoised against a seed.
data SB s = SB {tA' :: Table s Text, tB :: Table s Text, tC :: Table s Text}

newSB :: ST s (SB s)
newSB = SB <$> newTable <*> newTable <*> newTable

ruleA' :: P (SB s) s Text
ruleA' = memoLR tA' "A" (choice [(<> "c") <$> (ruleB <* lit "c" "'c'"), "a" <$ lit "a" "'a'"])

ruleB :: P (SB s) s Text
ruleB = memoLR tB "B" ruleC

ruleC :: P (SB s) s Text
ruleC = memoLR tC "C" ((<> "b") <$> (ruleA' <* lit "b" "'b'"))

leftRecursionTests :: TestTree
leftRecursionTests =
  testGroup
    "left recursion"
    [ testCase "direct left recursion is left associative" $
        fst (runParser defaultConfig newSE ruleE "1-2+3")
          @?= Right (Add (Sub (Leaf 1) (Leaf 2)) (Leaf 3))
    , testCase "a single operand" $
        fst (runParser defaultConfig newSE ruleE "7") @?= Right (Leaf 7)
    , testCase "error after left recursion" $
        fmap renderParseError (flipE (fst (runParser defaultConfig newSE ruleE "1+")))
          @?= Right "1:3: expected [0-9]"
    , testCase "indirect left recursion (Medeiros et al.)" $
        fst (runParser defaultConfig newSL ruleL "x(n)(n).x(n).x")
          @?= Right (Dot (Call (Dot (Call (Call (Leaf 0))))))
    , testCase "a cycle through several rules" $
        fst (runParser defaultConfig newSB ruleA' "abcbc") @?= Right "abcbc"
    , testCase "memoisation off gives the same left-recursive result" $
        fst (runParser defaultConfig {cfgMemo = False} newSL ruleL "x(n).x")
          @?= fst (runParser defaultConfig newSL ruleL "x(n).x")
    , testCase "discarding matters: without it a stale seed is reused" $ do
        let with = fst (runParser defaultConfig newSB ruleA' "abcbc")
            without = fst (runParser defaultConfig {cfgDiscard = False} newSB ruleA' "abcbc")
        with @?= Right "abcbc"
        assertBool ("expected a different result without discarding, got " <> show without) (without /= with)
    , testGroup
        "discarding only seed dependents (ADR 0024)"
        [ sameAsDiscardAll "indirect (Medeiros et al.)" "x(n)." newSL ruleL
        , sameAsDiscardAll "a cycle through several rules" "abc" newSB ruleA'
        , sameAsDiscardAll "direct" "0123456789+-" newSE ruleE
        , sameAsDiscardAll "nested levels" "x+*^()" newSX ruleX1
        , testProperty "recovery gives the same values and errors" $
            forAll (T.pack <$> listOf (elements "0123456789+ ")) $ \t ->
              let run c = (\(v, e, _) -> (show v, ranges e)) (runParserRecover c newSN ruleE' t)
               in run defaultConfig === run defaultConfig {cfgDiscardAll = True}
        , testCase "nested left recursion: evaluations are linear in the nesting depth" $ do
            let evals d = sum (M.elems (statsEvaluations (snd (runParser defaultConfig {cfgCount = True} newSX ruleX1 (nested d)))))
            fst (runParser defaultConfig newSX ruleX1 (nested 3)) @?= Right ()
            -- Small depths, so that an exponential regression fails here
            -- instead of running for hours.
            assertBool ("depth 3: " <> show (evals 3) <> ", depth 6: " <> show (evals 6)) (fromIntegral (evals 6) <= (2.5 :: Double) * fromIntegral (evals 3))
        ]
    ]
  where
    nested d = T.replicate d "(" <> "x" <> T.replicate d ")"

-- The results, failures and statistics other than counts agree with the
-- uniform discarding of ADR 0013.
sameAsDiscardAll :: (Show a) => String -> String -> (forall s. ST s (store s)) -> (forall s. P (store s) s a) -> TestTree
sameAsDiscardAll name alphabet mk rule =
  testProperty name $
    forAll (T.pack <$> listOf (elements alphabet)) $ \t ->
      show (fst (runParser defaultConfig mk rule t)) === show (fst (runParser defaultConfig {cfgDiscardAll = True} mk rule t))

-- Three nested left-recursive levels:
--   X1 <- X1 '+' X2 / X2 ; X2 <- X2 '*' X3 / X3 ; X3 <- X3 '^' A / A
--   A <- 'x' / '(' X1 ')'
data SX s = SX {tX1 :: Table s (), tX2 :: Table s (), tX3 :: Table s (), tXA :: Table s ()}

newSX :: ST s (SX s)
newSX = SX <$> newTable <*> newTable <*> newTable <*> newTable

ruleX1, ruleX2, ruleX3, ruleXA :: P (SX s) s ()
ruleX1 = memoLR tX1 "X1" (choice [ruleX1 >> lit "+" "'+'" >> ruleX2, ruleX2])
ruleX2 = memoLR tX2 "X2" (choice [ruleX2 >> lit "*" "'*'" >> ruleX3, ruleX3])
ruleX3 = memoLR tX3 "X3" (choice [ruleX3 >> lit "^" "'^'" >> ruleXA, ruleXA])
ruleXA = memo tXA "A" (choice [lit "x" "'x'", lit "(" "'('" >> ruleX1 >> lit ")" "')'"])

-- Columns ----------------------------------------------------------------------

colAfter :: Int -> Text -> Text -> Int
colAfter ts prefix rest =
  case parseWith defaultConfig {cfgTabstop = ts} (lit (T.unpack prefix) "p" >> withCol (\c -> c <$ skipMany anyChar)) (prefix <> rest) of
    Right c -> c
    Left e -> error (show e)

columnTests :: TestTree
columnTests =
  testGroup
    "columns"
    [ testCase "start of line is 0" $ colAfter 0 "ab\n" "c" @?= 0
    , testCase "without a tab stop a tab is one column" $ colAfter 0 "\t" "x" @?= 1
    , testCase "tab stop 4 from column 0" $ colAfter 4 "\t" "x" @?= 4
    , testCase "tab stop 4 from column 2" $ colAfter 4 "ab\t" "x" @?= 4
    , testCase "tab stop 4 from column 4" $ colAfter 4 "abcd\t" "x" @?= 8
    , testCase "multibyte character is one column" $ colAfter 4 "あ" "x" @?= 1
    , testCase "predicates see the column" $
        parseWith defaultConfig (lit "  " "s" >> predicate (== 2)) "  " @?= Right ()
    ]

-- Labelled failures and recovery (ADR 0021) ----------------------------------

recover0 :: (forall s. P (NoStore s) s a) -> Text -> (Maybe a, [SyntaxError])
recover0 p t = let (v, e, _) = runParserRecover defaultConfig (pure NoStore) p t in (v, e)

ranges :: [SyntaxError] -> [(Maybe Text, (Int, Int))]
ranges = map (\e -> (syntaxErrorLabel e, syntaxErrorRange e))

-- Skip to the next ';' and consume it.
toSemi :: P r s Text
toSemi = "?" <$ (skipMany (cls [('\0', ':'), ('<', '\x10FFFF')] "[^;]") >> lit ";" "';'")

-- The label is only reached when input remains: at the end of the input,
-- failing is the normal end of the repetition and must not throw.
stmt :: P r s Text
stmt = andP anyChar >> labeled "stmt" (Just toSemi) (capture (lit "ok;" "'ok;'"))

-- S <- Stmt* ; Stmt <- 'ok;' ^stmt, memoised
data SR s = SR {tStmt :: Table s Text, tStmts :: Table s [Text]}

newSR :: ST s (SR s)
newSR = SR <$> newTable <*> newTable

ruleS' :: P (SR s) s [Text]
ruleS' = memo tStmts "S" (many ruleStmt)

ruleStmt :: P (SR s) s Text
ruleStmt = memo tStmt "Stmt" stmt

-- E <- E '+' (N ^num) / N, recovering a number by skipping to the next '+'
data SN s = SN {tE' :: Table s Tree, tN' :: Table s Tree}

newSN :: ST s (SN s)
newSN = SN <$> newTable <*> newTable

ruleE' :: P (SN s) s Tree
ruleE' =
  memoLR tE' "E" $
    choice
      [ do l <- ruleE'; lit "+" "'+'"; Add l <$> labeled "num" (Just (Leaf (-1) <$ skipMany1 (cls [('\0', '*'), (',', '\x10FFFF')] "[^+]"))) ruleN'
      , ruleN'
      ]

ruleN' :: P (SN s) s Tree
ruleN' = memo tN' "N" (Leaf . read . T.unpack <$> capture (cls [('0', '9')] "[0-9]"))

recoveryTests :: TestTree
recoveryTests =
  testGroup
    "labelled failures and recovery (ADR 0021)"
    [ testCase "choice does not catch a thrown label" $
        fmap parseErrorLabel (flipE (parse0 (choice [labeled "x" Nothing (lit "a" "'a'"), lit "b" "'b'"]) "b"))
          @?= Right (Just "x")
    , testCase "a label thrown inside a lookahead is an ordinary failure" $
        parse0 (notP (labeled "x" Nothing (lit "a" "'a'")) >> lit "b" "'b'") "b" @?= Right ()
    , testCase "without recovery the parse fails with the label" $
        fmap parseErrorLabel (flipE (parse0 (many stmt) "ok;bad;ok;")) @?= Right (Just "stmt")
    , testCase "recovery skips to the synchronisation point" $ do
        let (v, errs) = recover0 (many stmt) "ok;bad;ok;"
        v @?= Just ["ok;", "?", "ok;"]
        ranges errs @?= [(Just "stmt", (3, 7))]
        map (S.toList . syntaxErrorExpected) errs @?= [[ExpectedLiteral "'ok;'"]]
    , testCase "a recovery that consumes nothing records an empty range" $ do
        let close = labeled "close" (Just (pure ())) (lit "]" "']'")
            (v, errs) = recover0 (lit "[a" "'[a'" >> close >> capture (skipMany anyChar)) "[a b"
        v @?= Just " b"
        ranges errs @?= [(Just "close", (2, 2))]
    , testCase "errors of an abandoned attempt are not reported" $ do
        let first = labeled "l" (Just ("x" <$ skipMany1 (cls [('x', 'x')] "x"))) (capture (lit "a" "'a'")) <* lit "!" "'!'"
            (v, errs) = recover0 (choice [first, capture (lit "xx?" "'xx?'")]) "xx?"
        v @?= Just "xx?"
        errs @?= []
    , testCase "an unrecoverable start rule makes the whole input an error" $ do
        let (v, errs) = recover0 (labeled "x" Nothing (lit "a" "'a'")) "bc"
        v @?= Nothing
        ranges errs @?= [(Just "x", (0, 2))]
    , testCase "left over input is an error" $ do
        let (v, errs) = recover0 (lit "a" "'a'") "abc"
        v @?= Just ()
        ranges errs @?= [(Nothing, (1, 3))]
    , testCase "memoisation does not change recovered results" $
        mapM_
          ( \t ->
              let run cfg = let (v, e, _) = runParserRecover cfg newSR ruleS' t in (v, e)
               in run defaultConfig {cfgMemo = False} @?= run defaultConfig
          )
          ["ok;bad;ok;", "bad;bad;", "ok;", "", "ok;x", "x;ok;y;"]
    , testCase "recovery inside left recursion keeps the tree left associative" $ do
        let (v, errs, _) = runParserRecover defaultConfig newSN ruleE' "1+x+2"
        v @?= Just (Add (Add (Leaf 1) (Leaf (-1))) (Leaf 2))
        ranges errs @?= [(Just "num", (2, 3))]
    ]

-- Green tree traversal ---------------------------------------------------------

data TreeView
  = ViewNode Syntax.SyntaxKind [(Maybe T.Text, TreeView)]
  | ViewToken Syntax.SyntaxKind T.Text
  deriving (Eq, Show)

greenView :: Syntax.GreenNode -> TreeView
greenView n = ViewNode (Syntax.greenNodeKind n) (map child (Syntax.greenNodeChildren n))
  where
    child (l, Syntax.GreenNodeElement m) = (l, greenView m)
    child (l, Syntax.GreenTokenElement t) = (l, ViewToken (Syntax.greenTokenKind t) (Syntax.greenTokenText t))

positionedView :: Syntax.SyntaxNode -> TreeView
positionedView n = ViewNode (Syntax.syntaxKind n) (map child (Syntax.syntaxChildrenWithTokens n))
  where
    child (Syntax.NodeElement m) = (Syntax.syntaxLabel m, positionedView m)
    child (Syntax.TokenElement t) = (Syntax.tokenLabel t, ViewToken (Syntax.tokenKind t) (Syntax.tokenText t))

greenTreeTests :: TestTree
greenTreeTests =
  testGroup
    "green trees"
    [ testCase "root ADR 0134 I1: an empty parse has a green root with no children" $ do
        let (root, errors, _) = runSyntaxRecover defaultConfig (pure NoStore) (plain (pure ())) rootKind ""
        errors @?= []
        greenView (Syntax.syntaxGreen root) @?= ViewNode rootKind []
        greenView (Syntax.syntaxGreen root) @?= positionedView root
    , testCase "root ADR 0134 I1: preserve labelled siblings, whitespace and token text" $ do
        let (root, errors, _) = parsePair "(あ A)"
        errors @?= []
        map Syntax.elementLabel (Syntax.syntaxChildrenWithTokens root) @?= [Nothing, Just "first", Nothing, Just "second", Nothing]
        greenView (Syntax.syntaxGreen root) @?= positionedView root
    , testCase "root ADR 0134 I1: start from a subtree at a nonzero UTF-8 offset" $ do
        let (root, _, _) = parsePair "(あ A)"
        case Syntax.syntaxChildren root of
          [_, second] -> do
            Syntax.syntaxRange second @?= (5, 6)
            greenView (Syntax.syntaxGreen second) @?= positionedView second
          children -> assertFailure ("expected two child nodes, got " <> show children)
    , testCase "root ADR 0134 I1: include zero-width recovery at an unfinished expression" $ do
        let (root, errors, _) = parsePair "(あ A"
        map syntaxErrorRange errors @?= [(6, 6)]
        [(Syntax.syntaxKind n, Syntax.syntaxRange n) | n <- Syntax.syntaxChildren root, Syntax.syntaxKind n == Syntax.errorKind]
          @?= [(Syntax.errorKind, (6, 6))]
        Syntax.syntaxText root @?= "(あ A"
        greenView (Syntax.syntaxGreen root) @?= positionedView root
    ]
  where
    rootKind = Syntax.SyntaxKind 2
    wordKind = Syntax.SyntaxKind 3
    whitespaceKind = Syntax.SyntaxKind 4
    pair = node rootKind $ do
      lit "(" "'('"
      (_, first) <- label "first" (node wordKind (label "text" (plain (lit "あ" "'あ'"))))
      (_, whitespace) <- token whitespaceKind (plain (lit " " "' '"))
      (_, second) <- label "second" (node wordKind (label "text" (plain (lit "A" "'A'"))))
      (_, close) <- labeledS "close" (Just (plain (pure ()))) (plain (lit ")" "')'"))
      pure ((), first <> whitespace <> second <> close)
    parsePair = runSyntaxRecover defaultConfig (pure NoStore) pair rootKind

-- Display names of rules (ADR 0089) -------------------------------------------

rendered :: Either ParseError a -> Either Text Text
rendered = either (Right . renderParseError) (const (Left "the parse succeeded"))

-- A grammar with a display name on each kind of rule, which the property
-- tests run with and without the display names:
--   E <- E '+' T / T          (memoLR, "expression")
--   T <- '(' E ')' / D(1)     (nomemo, "term")
--   D(k) <- [0-9]+            (memoArg, "digits")
data SD s = SD {tDE :: Table s Int, tDD :: ArgTable s Int Int}

newSD :: ST s (SD s)
newSD = SD <$> newTable <*> newArgTable

named :: Bool -> String -> P r s a -> P r s a
named on n p = if on then expecting n p else p

ruleDE :: Bool -> P (SD s) s Int
ruleDE on =
  memoLR tDE "E" . named on "expression" $
    choice [do l <- ruleDE on; lit "+" "'+'"; (l +) <$> ruleDT on, ruleDT on]

ruleDT :: Bool -> P (SD s) s Int
ruleDT on =
  nomemo "T" . named on "term" $
    choice [lit "(" "'('" *> ruleDE on <* lit ")" "')'", ruleDD on 1]

ruleDD :: Bool -> Int -> P (SD s) s Int
ruleDD on k = memoArg tDD "D" k (named on "digits" ((* k) . length <$> many1 (cls [('0', '9')] "[0-9]")))

runSD :: Config -> Bool -> Text -> Either ParseError Int
runSD cfg on = fst . runParser cfg newSD (ruleDE on)

expectingTests :: TestTree
expectingTests =
  testGroup
    "display names of rules (ADR 0089)"
    [ testCase "a failure at the start of the rule becomes its name" $
        rendered (parse0 (expecting "number" (cls [('0', '9')] "[0-9]")) "x") @?= Right "1:1: expected number"
    , testCase "a failure inside the rule is kept" $
        rendered (parse0 (expecting "sum" (lit "1" "'1'" >> lit "+" "'+'")) "1*") @?= Right "1:2: expected '+'"
    , testCase "a rule that succeeds names its failure at its start" $
        rendered (parse0 (expecting "sign" (skipOptional (lit "-" "'-'")) >> lit "1" "'1'") "x") @?= Right "1:1: expected sign or '1'"
    , testCase "the outer name of nested rules at one position remains" $
        rendered (parse0 (expecting "outer" (expecting "inner" (lit "a" "'a'"))) "x") @?= Right "1:1: expected outer"
    , testCase "names come before the terminals of other alternatives" $
        rendered (parse0 (choice [lit "return" "'return'", expecting "expression" (cls [('0', '9')] "[0-9]")]) "x")
          @?= Right "1:1: expected expression or 'return'"
    , testCase "the names of a grammar with memoLR, nomemo and memoArg" $ do
        rendered (runSD defaultConfig True "1+") @?= Right "1:3: expected term"
        rendered (runSD defaultConfig True "") @?= Right "1:1: expected expression"
        rendered (runSD defaultConfig True "(1") @?= Right "1:3: expected ')', '+' or [0-9]"
    , testProperty "memoisation does not change the errors with names" $
        forAll (T.pack <$> listOf (elements "0123+()x")) $ \t ->
          show (runSD defaultConfig True t) === show (runSD defaultConfig {cfgMemo = False} True t)
    , testProperty "names do not change what is accepted or where a parse fails" $
        forAll (T.pack <$> listOf (elements "0123+()x")) $ \t ->
          let outcome = either (Left . parseErrorPos) Right
           in outcome (runSD defaultConfig True t) === outcome (runSD defaultConfig False t)
    , testCase "a recovered error has the name in its expected set" $ do
        let p = labeled "num" (Just (pure ())) (expecting "number" (cls [('0', '9')] "[0-9]")) >> skipMany anyChar
            (_, errs) = recover0 p "x"
        map (S.toList . syntaxErrorExpected) errs @?= [[ExpectedName "number"]]
    ]

-- Messages of labels (ADR 0089) ------------------------------------------------

-- R <- 'a' (')' ^close), memoised, with the message "missing ')'"
newtype SM s = SM {tM :: Table s ()}

ruleM :: P (SM s) s ()
ruleM = memo tM "R" (lit "a" "'a'" >> labeledMessage "close" "missing ')'" Nothing (lit ")" "')'"))

messageTests :: TestTree
messageTests =
  testGroup
    "messages of labels (ADR 0089)"
    [ testCase "a label with a message reports both" $ do
        let r = parse0 (lit "(1" "'(1'" >> labeledMessage "close" "missing ')'" Nothing (lit ")" "')'")) "(1"
        fmap parseErrorLabel (flipE r) @?= Right (Just "close")
        fmap parseErrorMessage (flipE r) @?= Right (Just "missing ')'")
        rendered r @?= Right "1:3: missing ')'"
    , testCase "a label without a message renders the expected set" $ do
        let r = parse0 (lit "(1" "'(1'" >> labeled "close" Nothing (lit ")" "')'")) "(1"
        fmap parseErrorMessage (flipE r) @?= Right Nothing
        rendered r @?= Right "1:3: expected ')'"
    , testCase "a throw replayed from the memo table keeps the message" $ do
        let (r, st) = runParser counting (SM <$> newTable) (optional (andP ruleM) >> ruleM) "a"
        M.elems (statsEvaluations st) @?= [1]
        fmap parseErrorMessage (flipE r) @?= Right (Just "missing ')'")
    , testCase "a recovered error has the message" $ do
        let p = lit "a" "'a'" >> labeledMessage "close" "missing ')'" (Just (pure ())) (lit ")" "')'")
            (_, errs) = recover0 p "a"
        map syntaxErrorMessage errs @?= [Just "missing ')'"]
        map renderSyntaxError errs @?= ["1:2: missing ')'"]
    , testCase "renderSyntaxError without a message" $ do
        renderSyntaxError (SyntaxError (Just "l") (0, 0) (Pos 0 2 3) (S.fromList [ExpectedName "x", ExpectedLiteral "'a'"]) Nothing)
          @?= "2:3: expected x or 'a'"
        renderSyntaxError (SyntaxError Nothing (0, 0) (Pos 0 1 1) S.empty Nothing) @?= "1:1: parse error"
    ]

-- UTF-8 input (ADR 0093) -------------------------------------------------------

bom :: BS.ByteString
bom = BS.pack [0xEF, 0xBB, 0xBF]

stripBom :: BS.ByteString -> BS.ByteString
stripBom b = fromMaybe b (BS.stripPrefix bom b)

-- The position of the error, or the text that was decoded.
errorPos :: [Word8] -> Either Text Pos
errorPos ws = either (Right . utf8ErrorPos) Left (decodeInput (BS.pack ws))

-- Byte strings that are not uniformly random: most uniformly random byte
-- strings are ill-formed within their first few bytes, so well-formed text
-- with one byte inserted, and a byte order mark, are mixed in.
newtype Bytes = Bytes BS.ByteString
  deriving (Show)

instance Arbitrary Bytes where
  arbitrary = do
    body <-
      oneof
        [ BS.pack <$> arbitrary
        , TE.encodeUtf8 . T.pack <$> listOf (frequency [(3, arbitrary), (2, elements "a\n\tあ\x1F600")])
        , do
            t <- TE.encodeUtf8 . T.pack <$> listOf (frequency [(3, arbitrary), (2, elements "a\n\tあ\x1F600")])
            i <- choose (0, BS.length t)
            w <- arbitrary
            pure (BS.take i t <> BS.singleton w <> BS.drop i t)
        ]
    withBom <- arbitrary
    pure (Bytes (if withBom then bom <> body else body))
  shrink (Bytes b) = map (Bytes . BS.pack) (shrink (BS.unpack b))

inputTests :: TestTree
inputTests =
  testGroup
    "UTF-8 input (ADR 0093)"
    [ testCase "empty input" $ decodeInput BS.empty @?= Right ""
    , testCase "ASCII" $ decodeInput (TE.encodeUtf8 "abc\n") @?= Right "abc\n"
    , testCase "Japanese" $ decodeInput (TE.encodeUtf8 "日本語の\n入力") @?= Right "日本語の\n入力"
    , testCase "a byte order mark at the start is removed" $ decodeInput (BS.pack [0xEF, 0xBB, 0xBF, 0x61]) @?= Right "a"
    , testCase "a byte order mark alone" $ decodeInput bom @?= Right ""
    , testCase "a byte order mark after the start is kept" $ decodeInput (BS.pack [0x61, 0xEF, 0xBB, 0xBF]) @?= Right "a\xFEFF"
    , testCase "an invalid byte" $ errorPos [0x61, 0xFF, 0x62] @?= Right (Pos 1 1 2)
    , testCase "a lead byte without its continuation" $ errorPos [0x61, 0xE0, 0x41] @?= Right (Pos 1 1 2)
    , testCase "a sequence cut at the end" $ errorPos [0x61, 0xE3, 0x81] @?= Right (Pos 1 1 2)
    , testCase "a surrogate" $ errorPos [0x61, 0xED, 0xA0, 0x80] @?= Right (Pos 1 1 2)
    , testCase "an overlong encoding" $ errorPos [0x61, 0xC0, 0xAF] @?= Right (Pos 1 1 2)
    , testCase "a code point over U+10FFFF" $ errorPos [0x61, 0xF4, 0x90, 0x80, 0x80] @?= Right (Pos 1 1 2)
    , testCase "a continuation byte after a character" $ errorPos [0x61, 0xE3, 0x81, 0x82, 0x80] @?= Right (Pos 4 1 3)
    , testCase "an error on the second line" $
        errorPos (BS.unpack (TE.encodeUtf8 "a\nあ") ++ [0xFF]) @?= Right (Pos 5 2 2)
    , testCase "the offset after a byte order mark" $ errorPos [0xEF, 0xBB, 0xBF, 0x61, 0xFF] @?= Right (Pos 1 1 2)
    , testCase "a tab is one column" $ errorPos [0x09, 0x78, 0xFF] @?= Right (Pos 2 1 3)
    , testCase "renderUtf8Error" $ renderUtf8Error (Utf8Error (Pos 5 2 2)) @?= "2:2: invalid UTF-8"
    , testProperty "decodes exactly the well-formed input" $ \(Bytes b) ->
        isRight (decodeInput b) === isRight (TE.decodeUtf8' (stripBom b))
    , testProperty "the decoded text encodes back to the input" $ \(Bytes b) ->
        case decodeInput b of
          Right t -> TE.encodeUtf8 t === stripBom b
          Left _ -> property True
    , testProperty "the offset is the length of the longest well-formed prefix" $ \(Bytes b) ->
        case decodeInput b of
          Right _ -> property True
          Left e ->
            let s = stripBom b
                n = posOffset (utf8ErrorPos e)
             in counterexample (show n) $
                  isRight (TE.decodeUtf8' (BS.take n s))
                    .&&. conjoin [not (isRight (TE.decodeUtf8' (BS.take (n + k) s))) | k <- [1 .. 4]]
    , testProperty "the line and the column count the well-formed prefix" $ \(Bytes b) ->
        case decodeInput b of
          Right _ -> property True
          Left e ->
            let p = utf8ErrorPos e
                prefix = TE.decodeUtf8Lenient (BS.take (posOffset p) (stripBom b))
             in (posLine p, posColumn p)
                  === (T.count "\n" prefix + 1, T.length (T.takeWhileEnd (/= '\n') prefix) + 1)
    ]

-- The entry for mimoid (ADR 0136) ------------------------------------------------

entryTests :: TestTree
entryTests =
  testGroup
    "parseCborCst (ADR 0136, ADR 0144, ADR 0147)"
    [ testCase "ADR 0144 I3: parseCborCst rejects invalid UTF-8 without parsing" $
        parseCborCst (error "parsed") (error "named") (BS.pack [0x61, 0x0A, 0xFF])
          @?= ( 2
              , BS.pack
                  ( [0xA4, 0x65] ++ ascii "error" ++ [0x6D] ++ ascii "invalid UTF-8"
                      ++ [0x66] ++ ascii "offset" ++ [0x02]
                      ++ [0x64] ++ ascii "line" ++ [0x02]
                      ++ [0x66] ++ ascii "column" ++ [0x01]
                  )
              )
    , testCase "ADR 0147 I1: Entry.parseCborCst matches Cbor.Direct.renderParseResultCbor (HUnit)" $ do
        let kindName (Syntax.SyntaxKind 0) = "text"
            kindName (Syntax.SyntaxKind 1) = "error"
            kindName (Syntax.SyntaxKind 2) = "Root"
            kindName (Syntax.SyntaxKind 3) = "Word"
            kindName (Syntax.SyntaxKind k) = "K" <> T.pack (show k)
            rootKind = Syntax.SyntaxKind 2
            wordKind = Syntax.SyntaxKind 3
            -- Empty input
            emptyInput = ""
            (emptyRoot, emptyErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) (plain (pure ())) rootKind emptyInput
        parseCborCst (\t -> let (r, es, _) = runSyntaxRecover defaultConfig (pure NoStore) (plain (pure ())) rootKind t in (r, es)) kindName (TE.encodeUtf8 emptyInput)
          @?= (0, renderParseResultCbor kindName emptyRoot emptyErrs Nothing)

        -- Multibyte UTF-8 input
        let mbInput = "(あ\n\x1F600)"
            mbGrammar = node rootKind $ do
              lit "(" "'('"
              (_, w) <- label "word" (node wordKind (plain (lit "あ\n\x1F600" "'あ\\n😀'")))
              (_, c) <- labeledS "close" (Just (plain (pure ()))) (plain (lit ")" "')'"))
              pure ((), w <> c)
            (mbRoot, mbErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) mbGrammar rootKind mbInput
        parseCborCst (\t -> let (r, es, _) = runSyntaxRecover defaultConfig (pure NoStore) mbGrammar rootKind t in (r, es)) kindName (TE.encodeUtf8 mbInput)
          @?= (0, renderParseResultCbor kindName mbRoot mbErrs Nothing)

        -- Syntax error recovery
        let errInput = "(あ\n\x1F600"
            (errRoot, errErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) mbGrammar rootKind errInput
        assertBool "expected non-empty errors for recovery case" (not (null errErrs))
        parseCborCst (\t -> let (r, es, _) = runSyntaxRecover defaultConfig (pure NoStore) mbGrammar rootKind t in (r, es)) kindName (TE.encodeUtf8 errInput)
          @?= (1, renderParseResultCbor kindName errRoot errErrs Nothing)

        -- Invalid UTF-8
        parseCborCst (error "parsed") (error "named") (BS.pack [0x61, 0xFF])
          @?= ( 2
              , renderCbor
                  ( JObject
                      [ ("error", JString "invalid UTF-8")
                      , ("offset", JNumber 1)
                      , ("line", JNumber 1)
                      , ("column", JNumber 2)
                      ]
                  )
              )
    , testProperty "ADR 0147 I1: Entry.parseCborCst matches Cbor.Direct.renderParseResultCbor (QuickCheck)" $
        \(GenParseCase kindName root errs _) validTxt ->
          let expectedCode = if null errs then 0 else 1
              bytes = TE.encodeUtf8 (T.pack validTxt)
           in parseCborCst (\_ -> (root, errs)) kindName bytes
                === (expectedCode, renderParseResultCbor kindName root errs Nothing)
    , testCase "ADR 0153 I1: Entry.parseCborCst uses Cbor.Direct and matches renderParseResultCborPure" $ do
        let kindName (Syntax.SyntaxKind 0) = "text"
            kindName (Syntax.SyntaxKind 1) = "error"
            kindName (Syntax.SyntaxKind 2) = "Root"
            kindName (Syntax.SyntaxKind 3) = "Word"
            kindName (Syntax.SyntaxKind k) = "K" <> T.pack (show k)
            rootKind = Syntax.SyntaxKind 2
            wordKind = Syntax.SyntaxKind 3
            highKind = Syntax.SyntaxKind 300
            checkCase :: Int -> (forall s. P (NoStore s) s ((), [Syntax.Child])) -> Syntax.SyntaxKind -> T.Text -> IO ()
            checkCase expectedCode g k input = do
              let (root, errs, _) = runSyntaxRecover defaultConfig (pure NoStore) g k input
                  actual = parseCborCst (\t -> let (r, es, _) = runSyntaxRecover defaultConfig (pure NoStore) g k t in (r, es)) kindName (TE.encodeUtf8 input)
                  directBytes = renderParseResultCbor kindName root errs Nothing
                  pureBytes = renderParseResultCborPure kindName root errs Nothing
              actual @?= (expectedCode, directBytes)
              actual @?= (expectedCode, pureBytes)

        -- Empty input
        checkCase 0 (plain (pure ())) rootKind ""

        -- Multibyte UTF-8 and newlines
        let mbGrammar = node rootKind $ do
              lit "(" "'('"
              (_, w) <- label "word" (node wordKind (plain (lit "あ\n\x1F600" "'あ\\n😀'")))
              (_, c) <- labeledS "close" (Just (plain (pure ()))) (plain (lit ")" "')'"))
              pure ((), w <> c)
        checkCase 0 mbGrammar rootKind "(あ\n\x1F600)"

        -- Error recovery with zero-width recovery node
        let recGrammar = node rootKind $ do
              (_, c1) <- plain (lit "a" "'a'")
              (_, c2) <- label "missing" (node wordKind (plain (lit "Z" "'Z'")))
              pure ((), c1 <> c2)
            (_, recErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) recGrammar rootKind "a\n"
        assertBool "expected non-empty errors for recovery case" (not (null recErrs))
        checkCase 1 recGrammar rootKind "a\n"

        -- SyntaxKind >= 256 fallback path in kindCache
        checkCase 0 (node highKind (plain (lit "x" "'x'"))) highKind "x"
    ]
  where
    ascii = map (fromIntegral . ord)

-- Direct CBOR encoding (ADR 0144) ------------------------------------------------

directCborTests :: TestTree
directCborTests =
  testGroup
    "direct CBOR (ADR 0144)"
    [ testCase "ADR 0144 I1: direct CBOR matches renderCbor . parseResultJson (boundary inputs)" $ do
        let kindName (Syntax.SyntaxKind 0) = "text"
            kindName (Syntax.SyntaxKind 1) = "error"
            kindName (Syntax.SyntaxKind 2) = "Root"
            kindName (Syntax.SyntaxKind 3) = "Word"
            kindName (Syntax.SyntaxKind 4) = "Space"
            kindName (Syntax.SyntaxKind k) = "K" <> T.pack (show k)
            rootKind = Syntax.SyntaxKind 2
            wordKind = Syntax.SyntaxKind 3
            spaceKind = Syntax.SyntaxKind 4
            -- Empty input
            (emptyRoot, emptyErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) (plain (pure ())) rootKind ""
        renderParseResultCbor kindName emptyRoot emptyErrs Nothing
          @?= renderCbor (parseResultJson kindName emptyRoot emptyErrs Nothing)
        renderParseResultCbor kindName emptyRoot emptyErrs (Just (JObject [("ok", JBool True)]))
          @?= renderCbor (parseResultJson kindName emptyRoot emptyErrs (Just (JObject [("ok", JBool True)])))

        -- Multibyte, newlines, astral plane, deep nesting, recovery
        let pair = node rootKind $ do
              lit "(" "'('"
              (_, first) <- label "first" (node wordKind (label "text" (plain (lit "あ\n\x1F600" "'あ\\n😀'"))))
              (_, sp) <- token spaceKind (plain (lit " \r\n" "' \\r\\n'"))
              (_, second) <- label "second" (node wordKind (label "text" (plain (lit "A" "'A'"))))
              (_, close) <- labeledS "close" (Just (plain (pure ()))) (plain (lit ")" "')'"))
              pure ((), first <> sp <> second <> close)
            (okRoot, okErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) pair rootKind "(あ\n\x1F600 \r\nA)"
        renderParseResultCbor kindName okRoot okErrs (Just (JArray [JNumber 1, JNumber (-42), JString "x", JNull]))
          @?= renderCbor (parseResultJson kindName okRoot okErrs (Just (JArray [JNumber 1, JNumber (-42), JString "x", JNull])))

        -- Subtree at nonzero offset
        case Syntax.syntaxChildren okRoot of
          [_, secondNode] ->
            renderParseResultCbor kindName secondNode [] Nothing
              @?= renderCbor (parseResultJson kindName secondNode [] Nothing)
          other -> assertFailure ("expected 2 children, got " <> show other)

        -- Recovery with zero-width error node and all Expected variants
        let (recRoot, recErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) pair rootKind "(あ\n\x1F600 \r\nA"
            richErrs =
              recErrs
                ++ [ SyntaxError
                       (Just "lbl")
                       (0, 1)
                       (Pos 0 1 1)
                       (S.fromList [ExpectedName "expr", ExpectedLiteral "'x'", ExpectedClass "[a-z]", ExpectedAny, ExpectedEnd])
                       (Just "custom message")
                   ]
        renderParseResultCbor kindName recRoot richErrs Nothing
          @?= renderCbor (parseResultJson kindName recRoot richErrs Nothing)
        renderParseResultCbor kindName recRoot richErrs (Just (JBool True))
          @?= renderCbor (parseResultJson kindName recRoot richErrs (Just (JBool True)))

    , testProperty "ADR 0144 I1: direct CBOR matches renderCbor . parseResultJson (QuickCheck)" $
        \(GenParseCase kindName root errs ast) ->
          renderParseResultCbor kindName root errs ast
            === renderCbor (parseResultJson kindName root errs ast)

    , testCase "ADR 0144 I2: hPutParseResultCbor streams identical bytes to renderParseResultCbor" $ do
        let kindName (Syntax.SyntaxKind 0) = "text"
            kindName (Syntax.SyntaxKind 1) = "error"
            kindName (Syntax.SyntaxKind 2) = "Root"
            kindName (Syntax.SyntaxKind k) = "K" <> T.pack (show k)
            rootKind = Syntax.SyntaxKind 2
            bigText = T.replicate 2048 "あ\n\x1F600"
            (bigRoot, bigErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) (plain (lit (T.unpack bigText) "big")) rootKind bigText
            expectedFull = renderParseResultCbor kindName bigRoot bigErrs Nothing
        written <- withTempCborHandle $ \h -> do
          hSetBuffering h NoBuffering
          hPutParseResultCbor h kindName bigRoot bigErrs Nothing
          hSeek h AbsoluteSeek 0
          BS.hGet h (BS.length expectedFull + 1)
        written @?= expectedFull

        -- Streaming: prefix reaches unbuffered handle before later AST error throws
        withTempCborHandle $ \h -> do
          hSetBuffering h NoBuffering
          let prefix = BS.take 32 expectedFull
          res <- try @ErrorCall (hPutParseResultCbor h kindName bigRoot [] (Just (error "later ast")))
          assertBool "later ast throws" (either (const True) (const False) res)
          hSeek h AbsoluteSeek 0
          BS.hGet h (BS.length prefix) >>= (@?= prefix)

    , testCase "ADR 0144 I4: green traversal matches syntaxJson positions" $ do
        let kindName (Syntax.SyntaxKind 0) = "text"
            kindName (Syntax.SyntaxKind 1) = "error"
            kindName (Syntax.SyntaxKind 2) = "Root"
            kindName (Syntax.SyntaxKind 3) = "Item"
            kindName (Syntax.SyntaxKind k) = "K" <> T.pack (show k)
            rootKind = Syntax.SyntaxKind 2
            itemKind = Syntax.SyntaxKind 3
            grammar = node rootKind $ do
              (_, a) <- label "a" (node itemKind (plain (lit "あ\x1F600\n" "a")))
              (_, b) <- labeledS "b" (Just (plain (pure ()))) (plain (lit "z" "'z'"))
              pure ((), a <> b)
            (root, errs, _) = runSyntaxRecover defaultConfig (pure NoStore) grammar rootKind "あ\x1F600\n"
        renderParseResultCbor kindName root errs Nothing
          @?= renderCbor (parseResultJson kindName root errs Nothing)
    , testCase "ADR 0150 I1: optimized Direct CBOR matches pure renderCbor byte-for-byte" $ do
        let kindName (Syntax.SyntaxKind 0) = "text"
            kindName (Syntax.SyntaxKind 1) = "error"
            kindName (Syntax.SyntaxKind 2) = "Root"
            kindName (Syntax.SyntaxKind 3) = "Deep"
            kindName (Syntax.SyntaxKind 4) = "Item"
            kindName (Syntax.SyntaxKind k) = "K" <> T.pack (show k)
            rootKind = Syntax.SyntaxKind 2
            deepKind = Syntax.SyntaxKind 3
            itemKind = Syntax.SyntaxKind 4
            -- Deep nesting (depth 40)
            deepTxt = "a\nあ\x1F600z"
            deepLen = TU.lengthWord8 deepTxt
            nest 0 = [Syntax.CToken itemKind 0 deepLen (Just "leaf")]
            nest d = [Syntax.CNode deepKind 0 deepLen (nest (d - 1)) (Just "n")]
            deepRoot = Syntax.syntaxRoot deepTxt rootKind (nest (40 :: Int))
        renderParseResultCbor kindName deepRoot [] Nothing
          @?= renderCbor (parseResultJson kindName deepRoot [] Nothing)

        -- Wide array (> 256 children, crossing 24 and 256 CBOR length boundaries)
        let nKids = 300 :: Int
            wideUnit = "abc\nあ"
            wideUnitLen = TU.lengthWord8 wideUnit
            wideTxt = T.replicate nKids wideUnit
            wideKids =
              [ Syntax.CNode
                  itemKind
                  (i * wideUnitLen)
                  ((i + 1) * wideUnitLen)
                  [Syntax.CToken (Syntax.SyntaxKind 0) (i * wideUnitLen) ((i + 1) * wideUnitLen) Nothing]
                  Nothing
              | i <- [0 .. nKids - 1]
              ]
            wideRoot = Syntax.syntaxRoot wideTxt rootKind wideKids
        renderParseResultCbor kindName wideRoot [] Nothing
          @?= renderCbor (parseResultJson kindName wideRoot [] Nothing)

        -- Boundary of 24 children
        let kids24Txt = T.replicate 24 "x"
            kids24 = [Syntax.CToken itemKind i (i + 1) Nothing | i <- [0 .. 23]]
            root24 = Syntax.syntaxRoot kids24Txt rootKind kids24
        renderParseResultCbor kindName root24 [] Nothing
          @?= renderCbor (parseResultJson kindName root24 [] Nothing)

    , testProperty "ADR 0150 I2: unboxed advance# with ASCII fast path matches reference advance" $
        forAll genAdvanceTokens $ \tokens ->
          let kindName (Syntax.SyntaxKind 0) = "text"
              kindName (Syntax.SyntaxKind 2) = "Root"
              kindName (Syntax.SyntaxKind k) = "K" <> T.pack (show k)
              rootKind = Syntax.SyntaxKind 2
              fullTxt = T.concat tokens
              buildKids _ [] = []
              buildKids off (t : ts) =
                let len = TU.lengthWord8 t
                    off' = off + len
                 in Syntax.CToken (Syntax.SyntaxKind 0) off off' Nothing : buildKids off' ts
              root = Syntax.syntaxRoot fullTxt rootKind (buildKids 0 tokens)
           in renderParseResultCbor kindName root [] Nothing
                === renderCbor (parseResultJson kindName root [] Nothing)
    ]

genAdvanceTokens :: Gen [T.Text]
genAdvanceTokens =
  listOf $ do
    chunks <- listOf $
      oneof
        [ pure ""
        , pure "\n"
        , pure "\r\n"
        , T.pack <$> listOf1 (elements ([' ' .. '~'] ++ "\t"))
        , elements ["\x00e9", "\x03b1", "\x3042", "\x1f600", "\x1f4a9"]
        ]
    pure (T.concat chunks)

withTempCborHandle :: (Handle -> IO a) -> IO a
withTempCborHandle act = do
  tmp <- getTemporaryDirectory
  bracket (openBinaryTempFile tmp "peg-runtime-direct-cbor") (\(p, h) -> hClose h >> removeFile p) (act . snd)

data GenParseCase = GenParseCase (Syntax.SyntaxKind -> Text) Syntax.SyntaxNode [SyntaxError] (Maybe Json)

instance Show GenParseCase where
  show (GenParseCase _ root errs ast) =
    "GenParseCase " <> show (Syntax.syntaxRange root) <> " errs=" <> show (length errs) <> " ast=" <> show ast

instance Arbitrary GenParseCase where
  arbitrary = do
    let kindName (Syntax.SyntaxKind 0) = "text"
        kindName (Syntax.SyntaxKind 1) = "error"
        kindName (Syntax.SyntaxKind k) = "Rule" <> T.pack (show k)
    txt <- T.pack <$> listOf (frequency [(4, elements "abc \n\r\t()"), (2, elements "あいう"), (1, elements "\x1F600\x1F4A9")])
    let totalLen = TU.lengthWord8 txt
        genChildren :: Int -> Int -> Int -> Gen [Syntax.Child]
        genChildren depth s e
          | s >= e = pure []
          | depth <= 0 = do
              k <- Syntax.SyntaxKind <$> choose (0, 5)
              lbl <- oneof [pure Nothing, Just <$> elements ["x", "y", "あ"]]
              pure [Syntax.CToken k s e lbl]
          | otherwise = do
              let mid = s + ((e - s) `div` 2)
              -- Ensure mid is on a UTF-8 char boundary
              let prefixLen = TU.lengthWord8 (T.take (max 1 ((mid - s) `div` 2)) (TU.dropWord8 s txt))
                  splitAt' = s + prefixLen
              mode <- choose (0 :: Int, 3)
              lbl <- oneof [pure Nothing, Just <$> elements ["lhs", "rhs", "lbl"]]
              k <- Syntax.SyntaxKind <$> choose (1, 10)
              case mode of
                0 -> do
                  kids <- genChildren (depth - 1) s e
                  pure [Syntax.CNode k s e kids lbl]
                1 -> do
                  -- Zero-width error node + rest
                  kids <- genChildren (depth - 1) s e
                  pure (Syntax.CNode Syntax.errorKind s s [] (Just "err") : kids)
                _ | splitAt' > s && splitAt' < e -> do
                  leftKids <- genChildren (depth - 1) s splitAt'
                  rightKids <- genChildren (depth - 1) splitAt' e
                  pure (leftKids ++ rightKids)
                _ -> pure [Syntax.CToken k s e lbl]
    kids <- genChildren 3 0 totalLen
    let root = Syntax.syntaxRoot txt (Syntax.SyntaxKind 2) kids
    numErrs <- choose (0, 3)
    errs <- vectorOf numErrs $ do
      s <- choose (0, totalLen)
      e <- choose (s, totalLen)
      lbl <- oneof [pure Nothing, Just <$> elements ["e1", "e2"]]
      msg <- oneof [pure Nothing, Just <$> elements ["missing", "エラー"]]
      exps <-
        S.fromList
          <$> listOf
            ( oneof
                [ ExpectedName <$> elements ["expr", "term"]
                , ExpectedLiteral <$> elements ["';'", "'('"]
                , ExpectedClass <$> elements ["[0-9]"]
                , pure ExpectedAny
                , pure ExpectedEnd
                ]
            )
      pure (SyntaxError lbl (s, e) (Syntax.syntaxPos root s) exps msg)
    ast <-
      oneof
        [ pure Nothing
        , pure (Just JNull)
        , pure (Just (JObject [("a", JArray [JNumber 1, JNumber (-5), JBool False])]))
        ]
    pure (GenParseCase kindName root errs ast)

-- ADR 0145: runtime refactor invariants ---------------------------------------

data SArg s = SArg
  { tArg :: ArgTable s Int Int
  , tRep :: RepTable s
  , tRepArg :: RepArgTable s Int
  }

newSArg :: ST s (SArg s)
newSArg = SArg <$> newArgTable <*> newRepTable <*> newRepArgTable

ruleArg :: Int -> P (SArg s) s Int
ruleArg k =
  memoArg tArg "Arg" k $
    choice
      [ lit "a" "'a'" >> (+ k) <$> ruleArg k
      , 0 <$ lit "b" "'b'"
      ]

ruleRep :: P (SArg s) s [()]
ruleRep = manyMemo (repSlot . tRep) "Rep" (lit "x" "'x'")

ruleRepArg :: Int -> P (SArg s) s [()]
ruleRepArg k = manyMemo (repArgSlot k . tRepArg) "RepArg" (lit "y" "'y'")

adr0145Tests :: TestTree
adr0145Tests =
  testGroup
    "ADR 0145"
    [ testCase "ADR 0145 I1: runtime refactor preserves parse, recovery, and stats" $ do
        -- Empty input
        fst (runSA defaultConfig "") @?= Left (ParseError (Pos 0 1 1) (S.singleton (ExpectedClass "[0-9]")) Nothing Nothing)
        -- Chunk boundaries (63, 64, 65, 128, 129, 256 bytes)
        let n63 = T.replicate 63 "1"
            n64 = T.replicate 64 "1"
            n65 = T.replicate 65 "1"
            n129 = T.replicate 129 "1"
        fst (runSA defaultConfig n63) @?= Right 63
        fst (runSA defaultConfig n64) @?= Right 64
        fst (runSA defaultConfig n65) @?= Right 65
        fst (runSA defaultConfig n129) @?= Right 129
        -- Direct & indirect left recursion across > 64 bytes
        let expr65 = T.intercalate "+" (replicate 33 "1") -- 65 bytes
        assertBool "direct LR 65B succeeds" (isRight (fst (runParser defaultConfig newSE ruleE expr65)))
        let ind65 = "x" <> T.replicate 21 "(n)" <> ".x" -- 66 bytes
        assertBool "indirect LR 66B succeeds" (isRight (fst (runParser defaultConfig newSL ruleL ind65)))
        -- ArgTable & RepTable & RepArgTable across chunk boundary (> 64 bytes)
        let argIn = T.replicate 70 "a" <> "b"
        fst (runParser defaultConfig newSArg (ruleArg 2) argIn) @?= Right 140
        let repIn = T.replicate 70 "x"
        length <$> fst (runParser defaultConfig newSArg ruleRep repIn) @?= Right 70
        let repArgIn = T.replicate 70 "y"
        length <$> fst (runParser defaultConfig newSArg (ruleRepArg 1) repArgIn) @?= Right 70
        -- Labelled failure & recovery
        let recRule = choice [lit "a" "'a'" >> labeled "semi" (Just (pure ())) (lit ";" "';'"), lit "b" "'b'"]
        fst (runParser defaultConfig (pure NoStore) recRule "a")
          @?= Left (ParseError (Pos 1 1 2) (S.singleton (ExpectedLiteral "';'")) (Just "semi") Nothing)
        let (rv, rerrs, _) = runParserRecover defaultConfig (pure NoStore) recRule "a"
        rv @?= Just ()
        length rerrs @?= 1
    , testCase "ADR 0145 I2: Stats counts match baseline under cfgCount" $ do
        let (res, st) = runParser counting newSB ruleA' "abcbc"
        res @?= Right "abcbc"
        (statsMemoEntries st, statsEntriesByRule st, sum (M.elems (statsEvaluations st))) @?= (1, M.fromList [("A", 1), ("B", 0), ("C", 0)], 16)
        let (res2, st2) = runSA counting (T.replicate 65 "1" <> "?")
        res2 @?= Right 65
        statsMemoEntries st2 @?= 67
        M.lookup ("S", 0) (statsEvaluations st2) @?= Just 1
        M.lookup ("A", 0) (statsEvaluations st2) @?= Just 1
        M.lookup ("A", 64) (statsEvaluations st2) @?= Just 1
    , testCase "ADR 0145 I3: memoised non-LR rule evaluates at most once per offset" $ do
        let inp = T.replicate 130 "9" <> "!"
            (res, st) = runSA counting inp
        res @?= Right 130
        assertBool "each (rule, offset) evaluated at most once" (all (<= 1) (M.elems (statsEvaluations st)))
        let inpFail = T.replicate 130 "9" <> "#"
            (resFail, stFail) = runSA counting inpFail
        assertBool "fails as expected" (either (const True) (const False) resFail)
        assertBool "each (rule, offset) evaluated at most once on backtrack" (all (<= 1) (M.elems (statsEvaluations stFail)))
    ]

-- ADR 0149: live residency and sliding chunk table invariants ----------------

adr0149Tests :: TestTree
adr0149Tests =
  testGroup
    "ADR 0149"
    [ testCase "ADR 0149 I1: auto-nomemo and sliding chunk table preserve parse, recovery, and green tree" $ do
        -- Empty input and chunk boundaries (32, 33, 64, 65 bytes)
        fst (runSA defaultConfig "") @?= Left (ParseError (Pos 0 1 1) (S.singleton (ExpectedClass "[0-9]")) Nothing Nothing)
        mapM_
          (\n -> fst (runSA defaultConfig (T.replicate n "1")) @?= Right n)
          [31, 32, 33, 63, 64, 65, 128]
        -- pruneChunksBefore frees entries before the boundary and keeps entries at/after it
        let inpPrune = T.replicate 70 "a"
            (resPrune, stPrune) =
              runParser
                counting
                newSA
                ( do
                    _ <- memo tA "A" (anyChar >> pure 1)
                    _ <- skipMany (lit "a" "'a'")
                    pure ()
                )
                inpPrune
        resPrune @?= Right ()
        M.lookup ("A", 0) (statsEvaluations stPrune) @?= Just 1
        -- Syntax tree preservation across many elements (> 32 bytes)
        let inp = T.replicate 70 "a"
            kids = [Syntax.CToken (Syntax.SyntaxKind 2) i (i + 1) Nothing | i <- [0 .. 69]]
            tree = Syntax.syntaxRoot inp (Syntax.SyntaxKind 3) kids
        Syntax.syntaxText tree @?= inp
        length (Syntax.syntaxTokens tree) @?= 70
    , testCase "ADR 0149 I3: sliding window retains active backtrack entries and keeps linear evaluations" $ do
        let mkParser :: P (SA s) s ()
            mkParser =
              let ruleW = memo tA "W" (length <$> many1 (lit "a" "'a'"))
               in skipMany
                    ( choice
                        [ ruleW >> lit "!" "'!'" >> pure ()
                        , ruleW >> lit "b" "'b'" >> pure ()
                        ]
                    )
            seg = T.replicate 40 "a" <> "b"
            inp = T.replicate 4 seg
            (res, st) = runParser counting newSA mkParser inp
        res @?= Right ()
        assertBool "each (rule, offset) evaluated at most once" (all (<= 1) (M.elems (statsEvaluations st)))
        M.lookup ("W", 0) (statsEvaluations st) @?= Just 1
        M.lookup ("W", 41) (statsEvaluations st) @?= Just 1
    ]

adr0152Tests :: TestTree
adr0152Tests =
  testGroup
    "ADR 0152"
    [ testCase "ADR 0152 I1: renderParseResultCborPure matches Cbor.Direct.renderParseResultCbor (HUnit)" $ do
        let kindName (Syntax.SyntaxKind 0) = "text"
            kindName (Syntax.SyntaxKind 1) = "error"
            kindName (Syntax.SyntaxKind 2) = "Root"
            kindName (Syntax.SyntaxKind 3) = "Word"
            kindName (Syntax.SyntaxKind 4) = "Deep"
            kindName (Syntax.SyntaxKind k) = "K" <> T.pack (show k)
            rootKind = Syntax.SyntaxKind 2
            wordKind = Syntax.SyntaxKind 3
            deepKind = Syntax.SyntaxKind 4
            highKind = Syntax.SyntaxKind 300

            -- Empty input
            (emptyRoot, emptyErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) (plain (pure ())) rootKind ""
        renderParseResultCborPure kindName emptyRoot emptyErrs Nothing
          @?= renderParseResultCbor kindName emptyRoot emptyErrs Nothing
        renderParseResultCborPure kindName emptyRoot emptyErrs (Just (JObject [("ok", JBool True)]))
          @?= renderParseResultCbor kindName emptyRoot emptyErrs (Just (JObject [("ok", JBool True)]))

        -- Multibyte UTF-8, newlines, deep nesting, ast = Just / Nothing
        let mbInput = "a\nあ\x1F600\&b"
            deepNode d p =
              if d <= 0
                then p
                else node deepKind p
            mbGrammar = node rootKind $ deepNode (5 :: Int) $ do
              (_, w1) <- label "head" (node wordKind (plain (lit "a\n" "'a\\n'")))
              (_, w2) <- labeledS "tail" (Just (plain (pure ()))) (plain (lit "あ\x1F600\&b" "'あ😀b'"))
              pure ((), w1 <> w2)
            (mbRoot, mbErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) mbGrammar rootKind mbInput
            sampleAst = JArray [JNumber 1, JNumber (-42), JString "あ\n", JNull, JBool False, JBool True]
        renderParseResultCborPure kindName mbRoot mbErrs Nothing
          @?= renderParseResultCbor kindName mbRoot mbErrs Nothing
        renderParseResultCborPure kindName mbRoot mbErrs (Just sampleAst)
          @?= renderParseResultCbor kindName mbRoot mbErrs (Just sampleAst)

        -- Syntax error recovery including zero-width recovery node
        let recInput = "a\n"
            recGrammar = node rootKind $ do
              (_, c1) <- plain (lit "a" "'a'")
              (_, c2) <- label "missing" (node wordKind (plain (lit "Z" "'Z'")))
              pure ((), c1 <> c2)
            (recRoot, recErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) recGrammar rootKind recInput
        assertBool "expected recovery errors" (not (null recErrs))
        renderParseResultCborPure kindName recRoot recErrs Nothing
          @?= renderParseResultCbor kindName recRoot recErrs Nothing
        renderParseResultCborPure kindName recRoot recErrs (Just sampleAst)
          @?= renderParseResultCbor kindName recRoot recErrs (Just sampleAst)

        -- SyntaxKind >= 256 fallback
        let highGrammar = node highKind (plain (lit "x" "'x'"))
            (highRoot, highErrs, _) = runSyntaxRecover defaultConfig (pure NoStore) highGrammar highKind "x"
        renderParseResultCborPure kindName highRoot highErrs Nothing
          @?= renderParseResultCbor kindName highRoot highErrs Nothing

        -- renderInvalidUtf8ErrorCbor
        let errPos = Pos 12 3 5
        renderInvalidUtf8ErrorCbor errPos
          @?= renderCbor
            ( JObject
                [ ("error", JString "invalid UTF-8")
                , ("offset", JNumber (posOffset errPos))
                , ("line", JNumber (posLine errPos))
                , ("column", JNumber (posColumn errPos))
                ]
            )
    , testProperty "ADR 0152 I1: renderParseResultCborPure matches Cbor.Direct.renderParseResultCbor (QuickCheck)" $
        \(GenParseCase kindName root errs ast) ->
          renderParseResultCborPure kindName root errs ast
            === renderParseResultCbor kindName root errs ast
    , testCase "ADR 0152 I2: Peg.Runtime.Cbor has no forbidden imports" $ do
        let candidates =
              [ "packages/peg-runtime/src/Peg/Runtime/Cbor.hs"
              , "src/Peg/Runtime/Cbor.hs"
              ]
        existing <- filterM doesFileExist candidates
        srcPath <- case existing of
          (p : _) -> pure p
          [] -> assertFailure ("Cbor.hs not found in " <> show candidates) >> error "unreachable"
        src <- readFile srcPath
        let importLines = filter (\l -> "import " `isPrefixOf` dropWhile (== ' ') l) (lines src)
            forbidden =
              [ "Foreign."
              , "Data.ByteString.Unsafe"
              , "Data.ByteString.Builder.Internal"
              , "Data.Text.Foreign"
              , "Data.Array"
              , "Control.Exception"
              , "System.IO"
              , "System.IO.Unsafe"
              ]
            violations = [l | l <- importLines, any (`isInfixOf` l) forbidden]
        violations @?= []
    ]

-- ADR 0156: break SyntaxError -> Ctx cycle and optimize hot runtime -----------

expectedPos :: Text -> Int -> Pos
expectedPos input off =
  let prefix = TU.takeWord8 off input
      (ln, col) = T.foldl' step (1, 1) prefix
   in Pos off ln col
  where
    step (l, _) '\n' = (l + 1, 1)
    step (l, c) _ = (l, c + 1)

adr0156Tests :: TestTree
adr0156Tests =
  testGroup
    "ADR 0156"
    [ testCase "ADR 0156 I1: SyntaxError position matches posAt after breaking ctx cycle" $ do
        -- Empty input (wholeError at 0)
        let (_, emptyErrs, _) = runParserRecover defaultConfig (pure NoStore) (lit "a" "'a'") ""
        map syntaxErrorPos emptyErrs @?= [expectedPos "" 0]
        map syntaxErrorRange emptyErrs @?= [(0, 0)]
        -- Multibyte UTF-8 and newlines, trailing remainder (wholeError)
        let trailIn = "a\nあ\x1F600\&b余り"
            (_, trailErrs, _) = runParserRecover defaultConfig (pure NoStore) (lit "a\nあ\x1F600\&b" "prefix") trailIn
            trailOff = TU.lengthWord8 "a\nあ\x1F600\&b"
        map syntaxErrorPos trailErrs @?= [expectedPos trailIn trailOff]
        map syntaxErrorRange trailErrs @?= [(trailOff, TU.lengthWord8 trailIn)]
        -- Near start with non-LF CR and multibyte (wholeError)
        let crIn = "a\rい!"
            (_, crErrs, _) = runParserRecover defaultConfig (pure NoStore) (lit "a\r" "'a\\r'") crIn
        map syntaxErrorPos crErrs @?= [expectedPos crIn 2]
        -- Recovered label (labeledWith) across newlines and multibyte characters
        let recIn = "ab\nあいZ\nうX"
            recP = do
              _ <- lit "ab\n" "'ab\\n'"
              _ <- labeled "lbl1" (Just (lit "あ" "'あ'")) (lit "Q" "'Q'")
              _ <- lit "い" "'い'"
              _ <- labeled "lbl2" (Just (pure ())) (lit "W" "'W'")
              _ <- lit "Z\nう" "'Z\\nう'"
              _ <- labeled "lbl3" (Just (lit "X" "'X'")) (lit "K" "'K'")
              pure ()
            (recVal, recErrs, _) = runParserRecover defaultConfig (pure NoStore) recP recIn
            off1 = TU.lengthWord8 "ab\n"
            off2 = TU.lengthWord8 "ab\nあい"
            off3 = TU.lengthWord8 "ab\nあいZ\nう"
        recVal @?= Just ()
        map syntaxErrorPos recErrs @?= map (expectedPos recIn) [off1, off2, off3]
        -- Verify lazy pos evaluation still works when forced separately
        case recErrs of
          (e0 : _) -> do
            p <- evaluate (syntaxErrorPos e0)
            p @?= expectedPos recIn off1
          [] -> assertFailure "expected at least one recovered error"
        -- Unconsumed input inside labeledWith throws and becomes wholeError
        let throwIn = "あい!"
            (throwVal, throwErrs, _) =
              runParserRecover
                defaultConfig
                (pure NoStore)
                (lit "あ" "'あ'" >> labeled "boom" Nothing (lit "Z" "'Z'"))
                throwIn
        throwVal @?= Nothing
        map syntaxErrorPos throwErrs @?= [expectedPos throwIn 0]
    , testCase "ADR 0156 I3: counting-disabled rules skip T.pack and match Stats when enabled" $ do
        let boom :: String
            boom = error "packed"
            -- Run all six combinators with cfgCount = False and rawName = error "packed".
            runAll :: Bool -> (Either ParseError Int, Stats)
            runAll countOn =
              let cfg = defaultConfig {cfgCount = countOn}
                  nm s = if countOn then s else boom
                  mkStore :: ST s (SAll s)
                  mkStore = SAll <$> newTable <*> newArgTable <*> newTable <*> newRepTable
                  rMemo = memo sMemo (nm "M") (1 <$ lit "a" "'a'")
                  rArg = memoArg sArg (nm "MA") (7 :: Int) (2 <$ lit "b" "'b'")
                  rNo = nomemo (nm "NM") (3 <$ lit "c" "'c'")
                  rLR = memoLR sLR (nm "LR") (choice [rLR <* lit "+" "'+'", 4 <$ lit "d" "'d'"])
                  rIter = length <$> many (iteration (nm "IT") (lit "e" "'e'"))
                  rSuf = length <$> manyMemo (repSlot . sRep) (nm "SF") (lit "f" "'f'")
                  p = do
                    v1 <- rMemo
                    v2 <- rArg
                    v3 <- rNo
                    v4 <- rLR
                    v5 <- rIter
                    v6 <- rSuf
                    pure (v1 + v2 + v3 + v4 + v5 + v6)
               in runParser cfg mkStore p "abcd+eefff"
            (resOff, stOff) = runAll False
        resOff @?= Right (1 + 2 + 3 + 4 + 2 + 3)
        statsEvaluations stOff @?= M.empty
        statsMemoEntries stOff @?= 0
        statsEntriesByRule stOff @?= M.empty
        -- Verify cfgCount = True records exact Stats for all six combinators.
        let (resOn, stOn) = runAll True
        resOn @?= Right (1 + 2 + 3 + 4 + 2 + 3)
        M.lookup ("M", 0) (statsEvaluations stOn) @?= Just 1
        M.lookup ("MA", 1) (statsEvaluations stOn) @?= Just 1
        M.lookup ("NM", 2) (statsEvaluations stOn) @?= Just 1
        M.lookup ("LR", 3) (statsEvaluations stOn) @?= Just 3
        M.lookup ("IT", 5) (statsEvaluations stOn) @?= Just 1
        M.lookup ("IT", 6) (statsEvaluations stOn) @?= Just 1
        M.lookup ("IT", 7) (statsEvaluations stOn) @?= Just 1
        M.lookup ("SF", 7) (statsEvaluations stOn) @?= Just 1
        M.lookup ("SF", 10) (statsEvaluations stOn) @?= Just 1
        M.lookup "M" (statsEntriesByRule stOn) @?= Just 1
        M.lookup "MA" (statsEntriesByRule stOn) @?= Just 1
        M.lookup "LR" (statsEntriesByRule stOn) @?= Just 1
        M.lookup "SF" (statsEntriesByRule stOn) @?= Just 4
        statsMemoEntries stOn @?= 7
    , testCase "ADR 0156 I4: chunkLookupRes# and evalBody# preserve memo and LR semantics" $ do
        -- Test offsets 0, 31, 32, and 1024+ (forcing chunk array growth and pruning).
        let bigIn = T.replicate 1030 "a"
            pBounds :: P (SA s) s Int
            pBounds = do
              let rA = memo tA "A" (1 <$ lit "a" "'a'")
              xs <- many rA
              pure (length xs)
            (resBig, stBig) = runParser counting newSA pBounds bigIn
        resBig @?= Right 1030
        M.lookup ("A", 0) (statsEvaluations stBig) @?= Just 1
        M.lookup ("A", 31) (statsEvaluations stBig) @?= Just 1
        M.lookup ("A", 32) (statsEvaluations stBig) @?= Just 1
        M.lookup ("A", 1024) (statsEvaluations stBig) @?= Just 1
        statsMemoEntries stBig @?= 1031
        -- Backtracking + memo hit across chunk boundaries (31, 32, 64, 1024).
        let pHit = do
              let rA = memo tA "A" (length <$> many1 (lit "a" "'a'"))
              choice [rA <* lit "!" "'!'", rA <* lit "?" "'?'"]
        mapM_
          ( \n -> do
              let (r, st) = runParser counting newSA pHit (T.replicate n "a" <> "?")
              r @?= Right n
              M.lookup ("A", 0) (statsEvaluations st) @?= Just 1
              M.lookup ("A", n) (statsEvaluations st) @?= Nothing
          )
          [31, 32, 64, 1024]
        -- Left recursion with error recovery (ctxDepth > 0 path in evalBody#).
        let lrRecIn = "1+?+3"
            rNum = memo tN "N" (Leaf . read . T.unpack <$> capture (cls [('0', '9')] "[0-9]"))
            rExpr =
              memoLR tE "E" $
                choice
                  [ do
                      l <- rExpr
                      lit "+" "'+' "
                      r <- labeled "rhs" (Just (Leaf (-1) <$ lit "?" "'?'")) rNum
                      pure (Add l r)
                  , rNum
                  ]
            (lrVal, lrErrs, lrSt) = runParserRecover counting newSE rExpr lrRecIn
        lrVal @?= Just (Add (Add (Leaf 1) (Leaf (-1))) (Leaf 3))
        map syntaxErrorPos lrErrs @?= [expectedPos lrRecIn 2]
        assertBool "LR evaluated at offset 0" (fromMaybe 0 (M.lookup ("E", 0) (statsEvaluations lrSt)) >= 2)
    ]

data SAll s = SAll
  { sMemo :: Table s Int
  , sArg :: ArgTable s Int Int
  , sLR :: Table s Int
  , sRep :: RepTable s
  }
