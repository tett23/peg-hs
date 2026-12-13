{-# LANGUAGE OverloadedStrings #-}

-- | The memoisation of repetitions (ADR 0122): the grammars of the table of
-- the boundaries, the results of the evaluators with and without
-- memoisation, and the tests of I2 and I3. The fuzzing (test suite
-- @fuzz@) checks I1 with them.
--
-- The interpreter runs each grammar of the table on its own. The generated
-- parsers run the fixture @test/repetitions/Repetitions.txt@, which joins
-- the grammars into one whose first character chooses the grammar, and
-- @test/repetitions/RepetitionsBinding.txt@, whose predicate refers to a
-- binding, which the interpreter cannot evaluate.
module Repetitions
  ( Boundary (..)
  , boundaries
  , interpreterOf
  , interpreterResults
  , generatedResults
  , bindingResults
  , differentialResults
  , repetitionTests
  ) where

import AgreementCheck (prepare)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.IO as TIO
import qualified Fixture.RepeatOptOut as RepeatOptOut
import qualified Fixture.Differential as Differential
import qualified Fixture.Repetitions as Repetitions
import qualified Fixture.RepetitionsBinding as RepetitionsBinding
import Peg.Grammar.Interpret
import Peg.Runtime.Internal (Config (..), Stats (..), defaultConfig)
import qualified Peg.Runtime.Json as RJ
import Peg.Runtime.Syntax (debugTree)
import Test.Tasty
import Test.Tasty.HUnit

-- | A grammar of the table of the boundaries: its name, its text, the
-- character that chooses it in the fixture, its inputs, and whether it is
-- a grammar of I2 (no left recursion, @%nomemo@, rule with arguments or
-- repetition that refers to a binding).
data Boundary = Boundary
  { boundaryName :: String
  , boundaryGrammar :: Text
  , boundaryChoice :: Char
  , boundaryInputs :: [Text]
  , boundaryTarget :: Bool
  }

-- | The rows of the table of the boundaries of ADR 0122, but the one whose
-- predicate refers to a binding.
boundaries :: [Boundary]
boundaries =
  [ Boundary "the repetition grammar" "S <- (. !S)* 'c'" '1' ["", "c", cs 1600, "ccx", "\12354c"] True
  , Boundary "a repetition in a lookahead in a repetition" "S <- (. &(.*) !S)* 'c'" '2' ["", "c", cs 400, "cc"] True
  , Boundary "one or more" "S <- 'a'+ 'c'" '3' ["", "c", "aac", "aa", "ac"] True
  , Boundary "nested repetitions" "S <- ('a' 'b'*)* 'c'" '4' ["", "c", "abbabc", "abbab", "ababbbc"] True
  , Boundary "no repetitions" "S <- 'a' 'b' / 'c'" '5' ["", "ab", "c", "a"] True
  , Boundary "a label that is not recovered from inside a repetition" "S <- ('a' 'b' ^t)* 'c'" '6' ["abc", "abac", "c", "aab"] True
  , Boundary "a label that is recovered from inside a repetition" "%recover g Skip\nS <- ('a' 'b' ^g)* 'c'\nSkip <- (!'a' !'c' .)*" '7' ["abc", "axabc", "axxaxc", "ac", "a"] True
  , Boundary "a repetition in a rule with arguments" "S <- P(1) / P(0) 'x'\nP(n :: Int) :: ()\nP <- (&{ n > 0 } 'a')* 'c'" '8' ["aac", "cx", "c", "x", "ax"] False
  , Boundary "a repetition in a left recursive rule" "S <- S 'a'* 'b' / 'c'" '9' ["c", "cb", "cabaab", "caab", "ca"] False
  , Boundary "a repetition in a %nomemo rule" "%nomemo N\nS <- 'a' N\nN <- 'b'* 'c'" '0' ["ac", "abbc", "abb", ""] False
  ]
  where
    cs n = T.replicate n "c"

-- | The interpreter of a grammar of the table.
interpreterOf :: Boundary -> Interpreter
interpreterOf b = either (error . (("the grammar of " <> boundaryName b <> " is rejected: ") <>) . show) id (prepare ("%module M\n" <> boundaryGrammar b <> "\n"))

-- | What the three evaluators of the interpreter give with a
-- configuration: the result of 'interpretWith', the tree and errors of
-- 'interpretRecoverWith', and those and the value of
-- 'interpretValueRecoverWith'.
interpreterResults :: Interpreter -> Config -> Text -> String
interpreterResults ip cfg x =
  let name = interpreterKindName ip
      (r, _) = interpretWith cfg ip Nothing x
      (t, es, _) = interpretRecoverWith cfg ip Nothing x
      (t', es', v, _) = interpretValueRecoverWith cfg ip Nothing x
   in show (fmap (debugTree name) r, debugTree name t, es, debugTree name t', es', fmap RJ.renderJson v)

-- | What the entries of the generated fixture of the table give with a
-- configuration.
generatedResults :: Config -> Text -> String
generatedResults cfg x =
  let name = Repetitions.nameOfSyntaxKind
      (r, _) = Repetitions.peg'parseWith cfg x
      (s, _) = Repetitions.peg'parseSyntaxWith cfg x
      (v, es, _) = Repetitions.peg'parseRecoverWith cfg x
      (t, es', _) = Repetitions.peg'parseSyntaxRecoverWith cfg x
   in show (fmap (const ()) r, fmap (debugTree name) s, fmap (const ()) v, es, debugTree name t, es')

-- | What the generated fixture whose predicate refers to a binding gives.
bindingResults :: Config -> Text -> String
bindingResults cfg x = show (fst (RepetitionsBinding.peg'parseWith cfg x))

-- | What the start rule of the generated fixture of random grammars gives.
differentialResults :: Config -> Text -> String
differentialResults cfg x =
  let name = Differential.nameOfSyntaxKind
      (r, _) = Differential.peg'parseWith cfg x
      (s, _) = Differential.peg'parseSyntaxWith cfg x
      (v, es, _) = Differential.peg'parseRecoverWith cfg x
      (t, es', _) = Differential.peg'parseSyntaxRecoverWith cfg x
   in show (fmap (const ()) r, fmap (debugTree name) s, fmap (const ()) v, es, debugTree name t, es')

counted :: Config
counted = defaultConfig {cfgCount = True}

-- | The counters of the interpreter, without and with recovery, and of the
-- generated fixture, without and with recovery, on the input chosen.
interpreterStats :: Boundary -> Text -> [Stats]
interpreterStats b x =
  let ip = interpreterOf b
      (_, s1) = interpretWith counted ip Nothing x
      (_, _, s2) = interpretRecoverWith counted ip Nothing x
   in [s1, s2]

generatedStats :: Boundary -> Text -> [Stats]
generatedStats b x =
  let input = T.cons (boundaryChoice b) x
      (_, s1) = Repetitions.peg'parseWith counted input
      (_, _, s2) = Repetitions.peg'parseRecoverWith counted input
   in [s1, s2]

-- | The rule of a grammar of the table in the fixture.
fixtureRule :: Boundary -> Text
fixtureRule b = case boundaryChoice b of
  '1' -> "Lookahead"
  '2' -> "Nested"
  '3' -> "Plus"
  '4' -> "Inner"
  '5' -> "NoRep"
  '6' -> "Thrown"
  '7' -> "Recovered"
  '8' -> "ArgRep"
  '9' -> "LeftRec"
  _ -> "NoMemoRep"

-- | The repetitions of the rule S of a grammar of the table that the
-- inputs reach.
repetitionsOf :: Boundary -> [Int]
repetitionsOf b = case boundaryChoice b of
  '2' -> [1, 2]
  '4' -> [1, 2]
  '5' -> []
  _ -> [1]

repetitionTests :: TestTree
repetitionTests =
  testGroup
    "memoisation of repetitions (ADR 0122)"
    [ testGroup
        "ADR 0122 I2: each rule and repetition suffix is evaluated at most once per position"
        ( [ testCase (boundaryName b) $ do
              let inputs = filter (/= "") (boundaryInputs b)
                  runs =
                    concat
                      [ [("the interpreter on " <> show x, "S", st) | st <- interpreterStats b x]
                          ++ [("the generated parser on " <> show x, fixtureRule b, st) | st <- generatedStats b x]
                      | x <- inputs
                      ]
              mapM_
                ( \(where', _, st) -> do
                    let over = M.filter (> 1) (statsEvaluations st)
                    assertBool (where' <> ": evaluated more than once: " <> show (M.toList over)) (M.null over)
                )
                runs
              let namesOf rule = S.fromList [n | (_, r, st) <- runs, r == rule, (n, _) <- M.keys (statsEvaluations st)]
              mapM_
                ( \rule -> do
                    let names = namesOf rule
                        expected = [rule <> "*" <> T.pack (show k) | k <- repetitionsOf b]
                    assertBool ("the repetitions counted: " <> show names) (all (`S.member` names) expected)
                    assertBool ("a repetition that is not in the grammar: " <> show names) (null (repetitionsOf b) <= not (any (T.isInfixOf "*") names))
                )
                ["S", fixtureRule b]
          | b <- boundaries
          , boundaryTarget b
          ]
            ++ [ testCase "the repetition grammar on 1600 c: (1 + 1) * 1601 evaluations or less" $
                   mapM_ (\st -> assertBool (show (total st)) (total st <= 2 * 1601)) (interpreterStats repetitionGrammar (T.replicate 1600 "c"))
               , testCase "S <- (. &(.*) !S)* 'c' on 400 c: (1 + 2) * 401 evaluations or less" $
                   mapM_ (\st -> assertBool (show (total st)) (total st <= 3 * 401)) (interpreterStats nestedGrammar (T.replicate 400 "c"))
               ]
        )
    , testCase "ADR 0122 I3: repetitions in %nomemo rules are not memoised" $ do
        let ip = interpreterOf nomemoGrammar
            (_, st) = interpretWith counted ip Nothing "abbc"
            (_, gst) = Repetitions.peg'parseWith counted "0abbc"
        assertBool ("the interpreter: " <> show (statsEntriesByRule st)) (not (M.member "N*1" (statsEntriesByRule st)))
        assertBool ("the interpreter counts the iterations: " <> show (statsEvaluations st)) (M.member ("N*1", 2) (statsEvaluations st))
        assertBool ("the generated parser: " <> show (statsEntriesByRule gst)) (not (M.member "NoMemoRep*1" (statsEntriesByRule gst)))
        assertBool ("the generated parser counts the iterations: " <> show (statsEvaluations gst)) (M.member ("NoMemoRep*1", 3) (statsEvaluations gst))
        -- The repetitions of memoised rules have entries.
        let (_, mst) = interpretWith counted (interpreterOf repetitionGrammar) Nothing "cc"
        assertBool (show (statsEntriesByRule mst)) (M.member "S*1" (statsEntriesByRule mst))
    , testCase "ADR 0129: the selector preserves results, trees and recovery" $ do
        selectedSource <- TIO.readFile "test/repetitions/RepeatOptOut.txt"
        let plainSource = T.unlines (filter (not . T.isPrefixOf "%nomemo-repeat ") (T.lines selectedSource))
        plain <- either (assertFailure . show) pure (prepare plainSource)
        selected <- either (assertFailure . show) pure (prepare selectedSource)
        mapM_
          ( \x -> do
              interpreterResults selected counted x @?= interpreterResults plain counted x
              let (expectedResult, _) = interpretWith counted plain Nothing x
                  (actualResult, _) = RepeatOptOut.peg'parseWith counted x
                  (expected, es, expectedValue, _) = interpretValueRecoverWith counted plain Nothing x
                  (actual, generatedErrors, _) = RepeatOptOut.peg'parseSyntaxRecoverWith counted x
                  (actualValue, valueErrors, _) = RepeatOptOut.peg'parseRecoverWith counted x
              fmap (const ()) actualResult @?= fmap (const ()) expectedResult
              -- Only the generated parser evaluates the Haskell action.
              actualValue @?= fmap (const 1) expectedValue
              generatedErrors @?= es
              valueErrors @?= es
              debugTree RepeatOptOut.nameOfSyntaxKind actual @?= debugTree (interpreterKindName plain) expected
          )
          ["", "aabcd", "あabcd", "あabxd", "あab"]
    , testCase "ADR 0129: only the selected repetition has no memo table or entries" $ do
        src <- TIO.readFile "test/repetitions/RepeatOptOut.txt"
        ip <- either (assertFailure . show) pure (prepare src)
        let input = "あabcd"
            (_, ist) = interpretWith counted ip Nothing input
            (_, gst) = RepeatOptOut.peg'parseWith counted input
        mapM_
          ( \st -> do
              let entries = statsEntriesByRule st
              M.member "S" entries @?= True
              M.member "S*1" entries @?= True
              M.member "S*2" entries @?= False
              assertBool (show (statsEvaluations st)) (any ((== "S*2") . fst) (M.keys (statsEvaluations st)))
          )
          [ist, gst]
    ]
  where
    total = sum . M.elems . statsEvaluations
    byChoice c = case [b | b <- boundaries, boundaryChoice b == c] of
      b : _ -> b
      [] -> error ("no grammar chosen by " <> show c)
    repetitionGrammar = byChoice '1'
    nestedGrammar = byChoice '2'
    nomemoGrammar = byChoice '0'
