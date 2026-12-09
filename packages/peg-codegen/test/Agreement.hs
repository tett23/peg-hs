{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NumericUnderscores #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The interpreter agrees with the generated parsers (ADR 0090): on the
-- fixtures that it accepts, the errors, the syntax trees and the recovered
-- trees and errors are those of the committed generated modules.
module Agreement (agreementTests) where

import AgreementCheck
import Control.Exception (finally)
import Data.List (nub, sort)
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.IO as TIO
import Differential (differentialEntries, differentialGrammar, differentialInputs)
import qualified Fixture.Arith as Arith
import qualified Fixture.Calc as Calc
import qualified Fixture.Discard as Discard
import qualified Fixture.DiscardSyntax as DiscardSyntax
import qualified Fixture.Expect as Expect
import qualified Fixture.ExpectSyntax as ExpectSyntax
import qualified Fixture.Extensions as Extensions
import qualified Fixture.Generated as Generated
import qualified Fixture.GeneratedNames as GeneratedNames
import qualified Fixture.GeneratedPlain as GeneratedPlain
import qualified Fixture.Indent as Indent
import qualified Fixture.Json.Generated as JsonGenerated
import qualified Fixture.Json.GeneratedNames as JsonGeneratedNames
import qualified Fixture.Json.GeneratedPlain as JsonGeneratedPlain
import qualified Fixture.Json.RecoverVoid as JsonRecoverVoid
import JsonFixtures (generateJsonFixture, jsonFixturePath, jsonFixtures)
import qualified Data.ByteString as BS
import qualified Data.Text.Encoding as TE
import Peg.Runtime.Json (Json)
import qualified Fixture.Located as Located
import qualified Fixture.Misc as Misc
import qualified Fixture.NoMemo as NoMemo
import qualified Fixture.Recover as Recover
import qualified Fixture.RecoverInsert as RecoverInsert
import qualified Fixture.RecoverLeft as RecoverLeft
import qualified Fixture.RecoverShared as RecoverShared
import qualified Fixture.RecoverVoid as RecoverVoid
import qualified Fixture.RecoverVoidSyntax as RecoverVoidSyntax
import qualified Fixture.Runs as Runs
import qualified Fixture.RunsSyntax as RunsSyntax
import qualified Fixture.Sum as Sum
import qualified Fixture.Syntax as Syntax
import qualified Fixture.Templates as Templates
import qualified Fixture.TemplatesSyntax as TemplatesSyntax
import qualified Fixture.Unicode as Unicode
import qualified Fixture.UnicodeSyntax as UnicodeSyntax
import qualified Fixture.UnitAnnotations as UnitAnnotations
import qualified Fixture.Units as Units
import qualified Fixture.UnitsSyntax as UnitsSyntax
import Peg.Grammar.Interpret (interpretValueRecover)
import Peg.Runtime (ParseError, SyntaxError)
import System.Directory (listDirectory)
import GHC.Conc (disableAllocationLimit, enableAllocationLimit, setAllocationCounter)
import System.FilePath (dropExtension, takeExtension)
import System.Timeout (timeout)
import Test.Tasty
import Test.Tasty.HUnit

-- The fixtures that the interpreter accepts, with their entry points and
-- the inputs that their tests use. The list is checked against the
-- fixtures, so that a change of what the interpreter accepts is noticed.
targets :: [(String, [Entry], [Text])]
targets =
  [ ("Arith", [plainEntry Nothing Arith.parse, plainEntry (Just "Term") Arith.parseTerm], ["2*3+4", "10-3-2", "2^3^2", "2*(3+4)", "2*3", "2+3", "1+*2", "(1+2", "2^^3", "1+2*(3+4)-5^2", "((((1))))"])
  , ("Calc", [plainEntry Nothing Calc.parse, plainEntry (Just "H") Calc.parseH], ["x(n)(n).x(n).x", "1+2+3", "7", "x(n).x."])
  , ("Discard", [withRecoverErrors Discard.parseRecover (plainEntry Nothing Discard.parse)], [unusedInput])
  , ( "DiscardSyntax"
    , [withRecover DiscardSyntax.parseSyntaxRecover (syntaxEntry Nothing DiscardSyntax.parse DiscardSyntax.parseSyntax DiscardSyntax.nameOfSyntaxKind)]
    , [unusedInput]
    )
  , ("Expect", [withRecoverErrors Expect.parseRecover (plainEntry Nothing Expect.parse), withRecoverErrors Expect.parseRecoverOdd (plainEntry (Just "Odd") Expect.parseOdd)], expectInputs)
  , ( "ExpectSyntax"
    , [ withRecover ExpectSyntax.parseSyntaxRecover (syntaxEntry Nothing ExpectSyntax.parse ExpectSyntax.parseSyntax ExpectSyntax.nameOfSyntaxKind)
      , withRecover ExpectSyntax.parseSyntaxRecoverOdd (syntaxEntry (Just "Odd") ExpectSyntax.parseOdd ExpectSyntax.parseSyntaxOdd ExpectSyntax.nameOfSyntaxKind)
      ]
    , expectInputs
    )
  , ("Extensions", [plainEntry Nothing Extensions.parse, plainEntry (Just "Term") Extensions.parseTerm], ["2*3+4", "2+3", "1+*2"])
  , ("Generated", [plainEntry Nothing Generated.parse, plainEntry (Just "Atom") Generated.parseAtom, plainEntry (Just "Paren") Generated.parseParen], ["1+2", "(1)", "( 1 + 2 )"])
  , ("GeneratedNames", [plainEntry Nothing GeneratedNames.parse, plainEntry (Just "Count") GeneratedNames.parseCount, plainEntry (Just "Flags") GeneratedNames.parseFlags], ["a, b [y n 3] 1 #c,d", "a,b,c", "y 1"])
  , ("GeneratedPlain", [plainEntry Nothing GeneratedPlain.parse], ["a,b"])
  , ("Indent", [plainEntry Nothing Indent.parse], ["a\n  b\n\tc\n    d\ne\n", "a\n\tb\n", "a\n\tb\n\t!\n", "a\n  b\n  !\n", "a\n b\n", "a\n  b\nc\n"])
  , ("Located", [plainEntry Nothing Located.parse], ["1+22"])
  , ("Misc", [plainEntry Nothing Misc.parse], ["  foo_1 42 \"a\\\"b\" <ab12,_> あう \x1F600\n", "foo !", "foo 1 <a1,_> bar"])
  , ("NoMemo", [plainEntry Nothing NoMemo.parse], ["foo 1 <a1,_> bar", "foo !"])
  , ( "Recover"
    , [withRecoverErrors Recover.parseRecover (withRecover Recover.parseSyntaxRecover (syntaxEntry Nothing Recover.parse Recover.parseSyntax Recover.nameOfSyntaxKind))]
    , ["ok\n\n] broken", "x [ y]", "a [b c] d\n\ne [f]", "good one\n\n] broken [x\n\ngood two", "see [b unclosed\n\nnext", "x", "x\n\ny", "[a]", "[a [b c] d]\n", "ab[] \n"]
    )
  , ( "RecoverInsert"
    , [withRecoverErrors RecoverInsert.parseRecover (withRecover RecoverInsert.parseSyntaxRecover (syntaxEntry Nothing RecoverInsert.parse RecoverInsert.parseSyntax RecoverInsert.nameOfSyntaxKind))]
    , []
    )
  , ( "RecoverLeft"
    , [ withRecover RecoverLeft.parseSyntaxRecover (syntaxEntry Nothing RecoverLeft.parse RecoverLeft.parseSyntax RecoverLeft.nameOfSyntaxKind)
      , withRecover RecoverLeft.parseSyntaxRecoverD (syntaxEntry (Just "D") RecoverLeft.parseD RecoverLeft.parseSyntaxD RecoverLeft.nameOfSyntaxKind)
      ]
    , ["(aa)", "(ab)", "(a)", "()", "(a)(", "(aab)"]
    )
  , ("RecoverShared", [withRecoverErrors RecoverShared.parseRecover (plainEntry Nothing RecoverShared.parse)], [])
    -- The labels with a recovery rule where the values are not used (ADR 0094).
  , ("RecoverVoid", [withRecoverErrors RecoverVoid.parseRecover (plainEntry Nothing RecoverVoid.parse)], ["rx;", "ry;", "r;", "&xx;", "&yx;", "&zx;", "ry;&xx;rx;", "&z;rx;"])
  , ( "RecoverVoidSyntax"
    , [withRecover RecoverVoidSyntax.parseSyntaxRecover (syntaxEntry Nothing RecoverVoidSyntax.parse RecoverVoidSyntax.parseSyntax RecoverVoidSyntax.nameOfSyntaxKind)]
    , ["?x;", "?;", "?y;", "*xx;", "*;", "*y;", "+x;", "+xx;", "+y;", "+;", "!x;", "!y;", "!;", "+y;!y;?x;", "!yy;*x;"]
    )
  , ("Runs", [plainEntry Nothing Runs.parse, plainEntry (Just "PlainDoc") Runs.parsePlainDoc, plainEntry (Just "DeepDoc") Runs.parseDeepDoc], [runsInput])
  , ( "RunsSyntax"
    , [ syntaxEntry Nothing RunsSyntax.parse RunsSyntax.parseSyntax RunsSyntax.nameOfSyntaxKind
      , syntaxEntry (Just "PlainDoc") RunsSyntax.parsePlainDoc RunsSyntax.parseSyntaxPlainDoc RunsSyntax.nameOfSyntaxKind
      , syntaxEntry (Just "DeepDoc") RunsSyntax.parseDeepDoc RunsSyntax.parseSyntaxDeepDoc RunsSyntax.nameOfSyntaxKind
      ]
    , [runsInput]
    )
  , ("Sum", [plainEntry Nothing Sum.parse], ["1+2+3", "1+"])
  , ( "Syntax"
    , [syntaxEntry Nothing Syntax.parse Syntax.parseSyntax Syntax.nameOfSyntaxKind, syntaxEntry (Just "Term") Syntax.parseTerm Syntax.parseSyntaxTerm Syntax.nameOfSyntaxKind]
    , ["2 * 3", "1", "1 + 2", "1+2*3", "1 + 2 * (3 # three\n - 4)", "  1", "(1", "1 + # trailing", "2 * 3 - 4 * 5 + 6"]
    )
  , ("Templates", [plainEntry Nothing Templates.parse], [templateInput])
  , ("TemplatesSyntax", [syntaxEntry Nothing TemplatesSyntax.parse TemplatesSyntax.parseSyntax TemplatesSyntax.nameOfSyntaxKind], [templateInput])
  , ("Unicode", [plainEntry Nothing Unicode.parse], ["1＋20＋300"])
  , ("UnicodeSyntax", [syntaxEntry Nothing UnicodeSyntax.parse UnicodeSyntax.parseSyntax UnicodeSyntax.nameOfSyntaxKind], ["1＋20＋300", "1＋20"])
  , ("UnitAnnotations", [plainEntry Nothing UnitAnnotations.parse], [])
  , ("Units", [plainEntry Nothing Units.parse], ["1, 2,3;4; 5;  "])
  , ("UnitsSyntax", [syntaxEntry Nothing UnitsSyntax.parse UnitsSyntax.parseSyntax UnitsSyntax.nameOfSyntaxKind], ["1, 2,3;4; 5;  ", "1;2;; "])
  ]
  where
    unusedInput = "$12;$ab;&x1;!.;*1a2;?z;?;^42;"
    expectInputs = ["(1+2", "(1+2)", "x", "o", "1+", "", "1+(2"]
    runsInput = "- a\n  - b\n    deep\n\n  - c\n- d\n\n= t\n  x\n\n  - e\ny\n"
    templateInput = "lists 1, 2; 3 expr 1 + 2 + 3 vars a, b"


agreementTests :: TestTree
agreementTests =
  testGroup
    "the interpreter agrees with the generated parsers (ADR 0090)"
    [ testCase "the fixtures that the interpreter accepts" $ do
        files <- sort . filter ((== ".hpeg") . takeExtension) <$> listDirectory "test/fixtures"
        accepted <- filter (either (const False) (const True) . snd) <$> mapM (\f -> (,) (dropExtension f) . prepare <$> TIO.readFile ("test/fixtures/" <> f)) files
        map fst accepted @?= sort [n | (n, _, _) <- targets]
    , testCase "the random grammars are those of the generator" $ do
        src <- TIO.readFile "test/random/Differential.txt"
        src @?= differentialGrammar
    , testGroup "fixtures" [fixtureTest name entries inputs | (name, entries, inputs) <- targets]
    , testGroup
        "random grammars (test/random/Differential.txt)"
        [ testCase (T.unpack name) $ do
            ip <- TIO.readFile "test/random/Differential.txt" >>= either (\ds -> assertFailure (show ds) >> error "unreachable") pure . prepare
            agree ip differentialInputs e
        | (name, e) <- zip differentialEntries differential
        ]
    , jsonAgreementTests
    ]

-- The values of the interpreter as JSON (ADR 0105) are those of the
-- modules that peg-hs parse --format json generates for the grammars as
-- written: for each entry point, the JSON of the value of @parseRecover@
-- when it has no errors.
jsonTargets :: [(String, [(Maybe Text, Text -> Maybe Json)])]
jsonTargets =
  [ ( "Generated"
    , [ (Nothing, recovered JsonGenerated.parseRecover JsonGenerated.peg'jsonValue)
      , (Just "Atom", recovered JsonGenerated.parseRecoverAtom JsonGenerated.peg'jsonValueAtom)
      , (Just "Paren", recovered JsonGenerated.parseRecoverParen JsonGenerated.peg'jsonValueParen)
      ]
    )
  , ( "GeneratedNames"
    , [ (Nothing, recovered JsonGeneratedNames.parseRecover JsonGeneratedNames.peg'jsonValue)
      , (Just "Count", recovered JsonGeneratedNames.parseRecoverCount JsonGeneratedNames.peg'jsonValueCount)
      , (Just "Flags", recovered JsonGeneratedNames.parseRecoverFlags JsonGeneratedNames.peg'jsonValueFlags)
      ]
    )
  , ("GeneratedPlain", [(Nothing, recovered JsonGeneratedPlain.parseRecover JsonGeneratedPlain.peg'jsonValue)])
  , ("RecoverVoid", [(Nothing, recovered JsonRecoverVoid.parseRecover JsonRecoverVoid.peg'jsonValue)])
  ]
  where
    recovered :: (Text -> (Maybe a, [SyntaxError])) -> (a -> Json) -> Text -> Maybe Json
    recovered r f t = case r t of
      (v, []) -> f <$> v
      _ -> Nothing

jsonAgreementTests :: TestTree
jsonAgreementTests =
  testGroup
    "the JSON of the values (ADR 0105)"
    ( [ testCase ("ADR 0105 I1, I4: " <> name) $ do
          src <- TE.decodeUtf8 <$> BS.readFile ("test/fixtures/" <> name <> ".hpeg")
          ip <- either (\ds -> assertFailure (show ds) >> error "unreachable") pure (prepare src)
          let inputs = nub (concat [is | (n, _, is) <- targets, n == name] ++ short (alphabet src))
              values = [(k, t, v, f t) | (k, f) <- entries, t <- inputs, let (_, _, v) = interpretValueRecover ip k t]
              bad = [(k, t, v, v') | (k, t, v, v') <- values, v /= v']
          assertBool ("no input without errors: " <> name) (any (\(_, _, v, _) -> v /= Nothing) values)
          take 3 bad @?= []
      | (name, entries) <- jsonTargets
      ]
        ++ [ testCase "ADR 0105 I7: the JSON of parse and of parseRecover are the same without errors" $ do
               let same :: (Text -> Either ParseError a) -> (Text -> (Maybe a, [SyntaxError])) -> (a -> Json) -> Text -> [(Maybe Json, Maybe Json)]
                   same p r f t = case r t of
                     (v, []) -> [(either (const Nothing) (Just . f) (p t), f <$> v)]
                     _ -> []
                   inputs = concat [is | (n, _, is) <- targets, n == "Generated"] ++ ["1", "(1)", "1+2+3", "( 1 + 2 ) + 3"]
                   pairs =
                     [ (t, ab)
                     | t <- inputs
                     , ab <-
                         same JsonGenerated.parse JsonGenerated.parseRecover JsonGenerated.peg'jsonValue t
                           ++ same JsonGenerated.parseAtom JsonGenerated.parseRecoverAtom JsonGenerated.peg'jsonValueAtom t
                           ++ same JsonGenerated.parseParen JsonGenerated.parseRecoverParen JsonGenerated.peg'jsonValueParen t
                     ]
               assertBool "no input without errors" (not (null pairs))
               [(t, (a, b)) | (t, (a, b)) <- pairs, a /= b] @?= []
           ]
        ++ [ testCase ("the committed module Fixture.Json." <> n <> " is up to date (ADR 0105)") $ do
               committed <- TE.decodeUtf8 <$> BS.readFile (jsonFixturePath n)
               generateJsonFixture n >>= \case
                 Left ds -> assertFailure (show ds)
                 Right code -> code @?= committed
           | n <- jsonFixtures
           ]
    )

fixtureTest :: String -> [Entry] -> [Text] -> TestTree
fixtureTest name entries inputs = testCase name . (if name `elem` boundedFixtures then bounded else id) $ do
  src <- TIO.readFile ("test/fixtures/" <> name <> ".hpeg")
  ip <- either (\ds -> assertFailure (show ds) >> error "unreachable") pure (prepare src)
  let all' = nub (inputs ++ short (alphabet src))
  mapM_ (agree ip all') entries

-- The fixtures whose recovering parses did not end before ADR 0095. Their
-- tests fail after 10 seconds or 4 GB of allocation instead of hanging.
boundedFixtures :: [String]
boundedFixtures = ["RecoverLeft"]

bounded :: Assertion -> Assertion
bounded a = do
  r <- timeout 10_000_000 $ do
    setAllocationCounter 4_000_000_000
    enableAllocationLimit
    a `finally` disableAllocationLimit
  maybe (assertFailure "the parses did not end in 10 seconds") pure r

-- Every string of length 3 or less of the characters at the ends of the
-- literals and the classes of the grammar.
short :: [Char] -> [Text]
short cs = map T.pack (concatMap (\n -> sequence (replicate n cs)) [0 .. 3 :: Int])
