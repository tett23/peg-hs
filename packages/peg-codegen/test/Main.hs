{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Agreement (agreementTests)
import Repetitions (repetitionTests)
import Rust (rustTests)
import qualified Data.ByteString.Lazy as BL
import Data.List (isInfixOf, isPrefixOf, sortOn)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.IO as TIO
import Data.Version (showVersion)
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
import qualified Fixture.Imports as Imports
import qualified Fixture.Indent as Indent
import qualified Fixture.Link as Link
import qualified Fixture.Located as Located
import qualified Fixture.Misc as Misc
import qualified Fixture.NoMemo as NoMemo
import qualified Fixture.Recover as Recover
import qualified Fixture.RecoverExports as RecoverExports
import qualified Fixture.RecoverInsert as RecoverInsert
import qualified Fixture.RecoverInsertLabeled as RecoverInsertLabeled
import qualified Fixture.RecoverNoLabels as RecoverNoLabels
import qualified Fixture.RecoverSharedNoLabels as RecoverSharedNoLabels
import qualified Fixture.Runs as Runs
import qualified Fixture.RunsSyntax as RunsSyntax
import qualified Fixture.Sum as Sum
import qualified Fixture.Syntax as Syntax
import qualified Fixture.Templates as Templates
import qualified Fixture.TemplatesSyntax as TemplatesSyntax
import qualified Fixture.Unicode as Unicode
import qualified Fixture.UnicodeSyntax as UnicodeSyntax
import qualified Fixture.IdentityActions as IdentityActions
import qualified Fixture.IdentityActionsExplicit as IdentityActionsExplicit
import qualified Fixture.UnitActions as UnitActions
import qualified Fixture.UnitAnnotations as UnitAnnotations
import qualified Fixture.UnitAnnotationsExplicit as UnitAnnotationsExplicit
import qualified Fixture.UnitActionsExplicit as UnitActionsExplicit
import qualified Fixture.UnitActionsExplicitSyntax as UnitActionsExplicitSyntax
import qualified Fixture.UnitActionsSyntax as UnitActionsSyntax
import qualified Fixture.UnitRepeats as UnitRepeats
import qualified Fixture.UnitRepeatsExplicit as UnitRepeatsExplicit
import qualified Fixture.UnitRepeatsExplicitSyntax as UnitRepeatsExplicitSyntax
import qualified Fixture.UnitRepeatsSyntax as UnitRepeatsSyntax
import qualified Fixture.Units as Units
import qualified Fixture.UnitsSyntax as UnitsSyntax
import qualified Fixture.UntypedSyntax as UntypedSyntax
import Peg.Codegen
import Peg.Grammar (Diagnostic (..), Loc (..), Grammar (..), Rule (..))
import qualified Peg.Grammar.Check as Check
import Peg.Grammar.Import.Files (readImports)
import Peg.Grammar.Assemble (Top (..))
import Peg.Grammar.Constructors (constructorNameEdits)
import Peg.Grammar.Interpret (interpretWith)
import Peg.Grammar.Labels (stripLabelsAs)
import Peg.Grammar.LabelInsertion (Edit (..), insertLabels)
import Peg.Grammar.Parser (parseGrammar, parseTops)
import Peg.Grammar.Templates (expandTemplates)
import AgreementCheck (prepare)
import Peg.Runtime
import Peg.Runtime.Internal (Config (..), Stats (..), defaultConfig)
import Peg.Runtime.Syntax
import Control.Monad (when)
import System.Directory (createDirectoryIfMissing, doesFileExist, doesPathExist, getTemporaryDirectory)
import System.Exit (ExitCode (..))
import System.FilePath (takeDirectory, (</>))
import System.Info (fullCompilerVersion)
import System.Process (readProcessWithExitCode)
import Test.Tasty
import Test.Tasty.Golden (goldenVsString)
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck (Gen, Property, checkCoverage, choose, counterexample, cover, elements, forAll, frequency, listOf, listOf1, oneof, sized, testProperty, vectorOf, (.&&.), (===), withNumTests)

main :: IO ()
main =
  defaultMain $
    testGroup
      "peg-codegen"
      [ regenerationTests
      , agreementTests
      , repetitionTests
      , rustTests
      , variantTests
      , goldenVsString "default options (Sum)" "test/golden/Sum.hs.golden" $
          generateFixture Options {optSourceName = "test/fixtures/Sum.hpeg", optOutputName = "test/golden/Sum.hs.golden", optDebugEntry = False, optExports = Nothing, optRecoverEntries = False, optJsonValues = False} "Sum"
      , testCase "the header names the versions of peg-runtime (ADR 0046)" $ do
          code <- generateFixture Options {optSourceName = "test/fixtures/Sum.hpeg", optOutputName = "Sum.hs", optDebugEntry = False, optExports = Nothing, optRecoverEntries = False, optJsonValues = False} "Sum"
          take 2 (lines (map (toEnum . fromIntegral) (BL.unpack code)))
            @?= [ "-- This module was generated by peg-hs from test/fixtures/Sum.hpeg. Do not edit it by hand."
                , "-- It needs " <> T.unpack runtimeVersions <> "."
                ]
          cabal <- doesFileExist "peg-codegen.cabal"
          when cabal $ do
            text <- T.pack <$> readFile "peg-codegen.cabal"
            let squeeze = T.unwords . T.words
            assertBool "the range of peg-runtime in peg-codegen.cabal" (squeeze runtimeVersions `T.isInfixOf` squeeze text)
      , testCase "ADR 0124 I7: metadata leaves generated code byte-identical at unchanged positions" $ do
          let src = "%module M\nA :: Int\nA <- 'a' { 42 }\n"
          case generateFromSource defaultOptions src of
            Left ds -> assertFailure (show ds)
            Right generated -> generateFromSource defaultOptions (src <> "%highlight A keyword\n") @?= Right generated
      , importTests
      , sumTests
      , arithTests
      , calcTests
      , miscTests
      , indentTests
      , linkTests
      , locatedTests
      , extensionTests
      , nomemoTests
      , syntaxTests
      , recoveryTests
      , expectTests
      , adr0149Tests
      , testCase "Unicode rule and binding names (ADR 0020)" $ Unicode.parse "1＋20＋300" @?= Right 321
      , testCase "rule names without case have syntax tree types (ADR 0053)" $ do
          UnicodeSyntax.parse "1＋20＋300" @?= Right 321
          fmap (fmap (const ()) . UnicodeSyntax.castRule'式Syntax) (UnicodeSyntax.parseSyntax "1＋20") @?= Right (Just ())
      , discardTests
      , testGroup
          "rule templates (ADR 0031)"
          [ testCase "values" $ Templates.parse templateInput @?= Right templateExpected
          , testCase "%syntax, typed entry" $ fmap show (TemplatesSyntax.parse templateInput) @?= Right (show templateExpected)
          , testCase "each instance has its own memo table" $ do
              let st = snd (Templates.peg'parseWith defaultConfig {cfgCount = True} templateInput)
                  instances = [r | r <- M.keys (statsEntriesByRule st), "'" `T.isInfixOf` r]
              assertBool (show instances) (length instances >= 5)
          , testCase "a template call makes no node, and the tree is lossless" $ do
              case TemplatesSyntax.parseSyntax templateInput of
                Left e -> assertFailure (show e)
                Right tree -> do
                  syntaxText tree @?= templateInput
                  let kinds = map TemplatesSyntax.nameOfSyntaxKind (descendantKinds tree)
                  assertBool (show kinds) (not (any ("'" `T.isInfixOf`) kinds))
          ]
      , runsTests
      , testGroup
          "unit values are not counted (ADR 0030)"
          [ testCase "typed" $ Units.parse "1, 2,3;4; 5;  " @?= Right (Units.Result [1, 2, 3] 4 (Just 5) ())
          , testCase "%syntax, typed entry" $ fmap show (UnitsSyntax.parse "1, 2,3;4; 5;  ") @?= Right (show (UnitsSyntax.Result [1, 2, 3] 4 (Just 5) ()))
          , testCase "%syntax, lossless tree" $ fmap syntaxText (UnitsSyntax.parseSyntax "1;2;; ") @?= Right "1;2;; "
          ]
      , unitActionTests
      , unitRepeatTests
      , identityActionTests
      , unitAnnotationTests
      , untypedSyntaxTests
      , generatedTypeTests
      , testGroup
          "values that are not used (ADR 0026)"
          [ testCase "typed" $ Discard.parse unusedInput @?= Right unusedExpected
          , testCase "%syntax, typed entry" $ DiscardSyntax.parse unusedInput @?= Right unusedExpected
          , testCase "%syntax, lossless tree" $ fmap syntaxText (DiscardSyntax.parseSyntax unusedInput) @?= Right unusedInput
          ]
      , generatorErrorTests
      , exportTests
      , compileTests
      , readmeTests
      , fileNameTests
      , stripModuleNameTests
      , wildcardArgumentTests
      ]

-- The names of the files with a control character (ADR 0080, SEC-05).
fileNameTests :: TestTree
fileNameTests =
  testGroup
    "a file name with a control character is an error (ADR 0080)"
    ( [ testCase (field <> " " <> show c) $
          generateFromSource (set (T.unpack ("x.hpeg" <> T.singleton c <> "import Evil"))) src
            @?= Left [Diagnostic (Loc 0 1 1) "the file name contains a control character"]
      | (field, set) <- [("optSourceName", \n -> defaultOptions {optSourceName = n}), ("optOutputName", \n -> defaultOptions {optOutputName = n})]
      , c <- ['\n', '\r', '\0', '\t', '\x1F', '\x7F']
      ]
        ++ [ testCase "names without control characters are written as before" $
              fmap (T.takeWhile (/= '\n')) (generateFromSource defaultOptions {optSourceName = "dir/名前 x.hpeg"} src)
                @?= Right "-- This module was generated by peg-hs from dir/名前 x.hpeg. Do not edit it by hand."
           ]
    )
  where
    src = "%module M\nS :: ()\nS <- 'a' { () }\n"

stripModuleNameTests :: TestTree
stripModuleNameTests =
  testGroup "invariant 3: the generated module name is valid (ADR 0097)"
    [ testCase "invalid strip-labels module is rejected before rendering" $
        fmap generationModule (generateWithWarnings defaultOptions (Just "invalid") [] src)
          @?= Right (Left [Diagnostic (Loc 0 1 1) "the generated module name is invalid: invalid"])
    , testCase "qualified strip-labels module renders as a module header" $
        fmap (T.isInfixOf "module Valid.Name\n" . either (const "") id . generationModule)
          (generateWithWarnings defaultOptions (Just "Valid.Name") [] src)
          @?= Right True
    ]
  where
    src = "%module M\nS :: ()\nS <- 'a' { () }\n"

wildcardArgumentTests :: TestTree
wildcardArgumentTests =
  testGroup "0097 wildcard rule parameter in generated declarations"
    [ testCase "memoised wildcard uses a constant key" $
        case generateFromSource defaultOptions memoised of
          Left ds -> assertFailure (show ds)
          Right output -> do
            assertBool "declaration retains a wildcard binder"
              ("peg'rule'P _ =" `T.isInfixOf` output)
            assertBool "memoArg uses a constant key"
              ("PegRt.memoArg peg'memo'P \"P\" ()" `T.isInfixOf` output)
            assertBool "store uses the same key type"
              ("PegRt.ArgTable peg's (())" `T.isInfixOf` output)
    , testCase "nomemo wildcard remains a wildcard" $
        case generateFromSource defaultOptions nomemo of
          Left ds -> assertFailure (show ds)
          Right output -> assertBool "declaration retains wildcard"
            ("peg'rule'P _ =" `T.isInfixOf` output)
    , testCase "tuple memo key omits only wildcard arguments" $
        case generateFromSource defaultOptions tupleMemo of
          Left ds -> assertFailure (show ds)
          Right output -> do
            assertBool "declaration retains both binders"
              ("peg'rule'P _ x =" `T.isInfixOf` output)
            assertBool "memo key keeps the named argument"
              ("PegRt.memoArg peg'memo'P \"P\" ((), x)" `T.isInfixOf` output)
    ]
  where
    body = "%module M\nS :: ()\nS <- P(1)\nP(_ :: Int) :: ()\nP <- 'a' { () }\n"
    memoised = body
    nomemo = T.replace "%module M\n" "%module M\n%nomemo P\n" body
    tupleMemo = T.replace "P(_ :: Int)" "P(_ :: Int, x :: Int)"
      (T.replace "P(1)" "P(undefined, 1)" body)

fixtures :: [String]
fixtures = ["Arith", "Calc", "Expect", "ExpectSyntax", "Discard", "DiscardSyntax", "Extensions", "Indent", "Link", "Located", "Misc", "NoMemo", "Recover", "RecoverInsert", "RecoverVoid", "RecoverVoidSyntax", "Runs", "RunsSyntax", "Sum", "Syntax", "Templates", "TemplatesSyntax", "Unicode", "UnicodeSyntax", "Units", "UnitsSyntax", "UnitActions", "UnitActionsExplicit", "UnitActionsSyntax", "UnitActionsExplicitSyntax", "UnitRepeats", "UnitRepeatsExplicit", "UnitRepeatsSyntax", "UnitRepeatsExplicitSyntax", "IdentityActions", "IdentityActionsExplicit", "UnitAnnotations", "UnitAnnotationsExplicit", "UntypedSyntax", "Generated", "GeneratedNames", "GeneratedPlain", "Differential", "Imports", "Repetitions", "RepetitionsBinding", "RepeatOptOut"]

-- The grammar of a fixture. The versions with { () } that the linter
-- would have omitted are .txt files outside test/fixtures, which
-- peg-hs lint and fmt do not walk (ADR 0063, ADR 0064).
fixtureSource :: String -> FilePath
fixtureSource n
  | "Explicit" `isInfixOf` n = "test/explicit/" <> n <> ".txt"
  -- The random grammars of ADR 0090, which the linter would warn about,
  -- outside the walk of peg-hs lint and fmt.
  | n == "Differential" = "test/random/" <> n <> ".txt"
  -- The grammars of the boundaries of ADR 0122, outside the walk too.
  | n == "RepeatOptOut" || "Repetitions" `isPrefixOf` n = "test/repetitions/" <> n <> ".txt"
  -- A grammar and its library (ADR 0092), outside test/fixtures, whose
  -- grammars the tests of peg-grammar check without their libraries.
  | n == "Imports" = "test/imports/" <> n <> ".hpeg"
  | otherwise = "test/fixtures/" <> n <> ".hpeg"

fixtureOptions :: String -> Options
fixtureOptions n =
  Options
    { optSourceName = fixtureSource n
    , optOutputName = "test/generated/Fixture/" <> n <> ".hs"
    , optDebugEntry = True
    , optExports = Nothing
    , optRecoverEntries = False
    , optJsonValues = False
    }

-- The libraries of a fixture are read as peg-hs gen reads them (ADR 0092).
generateFixture :: Options -> String -> IO BL.ByteString
generateFixture opts n = do
  src <- TIO.readFile (fixtureSource n)
  libraries <- either (const (pure (Right []))) (readImports (fixtureSource n)) (parseGrammar src)
  case libraries >>= \ls -> generateWithWarnings opts Nothing ls src >>= generationModule of
    Left ds -> assertFailure (show ds) >> pure ""
    Right code -> pure (BL.fromStrict (TE.encodeUtf8 code))

-- A grammar that imports a library (ADR 0092): test/imports/Imports.hpeg
-- and its library test/imports/lex/Lex.hpeg.
importTests :: TestTree
importTests =
  testGroup
    "libraries (ADR 0092)"
    [ testCase "the rules of the library parse the input" $
        Imports.parse "x1 = 42" @?= Right ("x1", 42)
    , testCase "the LINE pragmas of the actions of the library point at the library" $ do
        code <- TIO.readFile "test/generated/Fixture/Imports.hs"
        assertBool "a LINE pragma at test/imports/lex/Lex.hpeg:11" ("{-# LINE 11 \"test/imports/lex/Lex.hpeg\" #-}" `T.isInfixOf` code)
        assertBool "the rule that the grammar does not reach is not generated" (not ("Unused" `T.isInfixOf` code))
    , testCase "the same grammar and library generate the same module" $ do
        a <- generateFixture (fixtureOptions "Imports") "Imports"
        b <- generateFixture (fixtureOptions "Imports") "Imports"
        a @?= b
    , skippedWithout "../peg-runtime/src" "a type error in an action of a library is at the library" $ do
        (ex, err) <-
          typecheckWithLibraries
            "Uses"
            (T.unlines ["%module Uses", "%import lex/Bad.hpeg", "", "S :: Int", "S <- N"])
            [("lex/Bad.hpeg", T.unlines ["%library", "", "N :: Int", "N <- 'n' { not True }"])]
        ex @?= ExitFailure 1
        assertBool ("error not reported at lex/Bad.hpeg:4:12\n" <> err) ("lex/Bad.hpeg:4:12" `T.isInfixOf` T.pack err)
    ]

-- The committed generated modules must be exactly what the generator
-- produces now (ADR 0002, ADR 0010).
regenerationTests :: TestTree
regenerationTests =
  testGroup
    "committed fixtures are up to date"
    [ testCase n $ do
        expected <- BL.readFile (optOutputName (fixtureOptions n))
        actual <- generateFixture (fixtureOptions n) n
        assertBool ("regenerate with scripts/regen-fixtures.sh: " <> n) (actual == expected)
    | n <- fixtures
    ]

-- ADR 0024: discarding only the entries that depend on a growing seed gives
-- the same results, failures and syntax errors as discarding every entry
-- written during an iteration (ADR 0013).
discardTests :: TestTree
discardTests =
  testGroup
    "discarding only seed dependents (ADR 0024)"
    [ -- The value of Arith can overflow Int and fail to evaluate ("Negative
      -- exponent"), so only acceptance and the error are compared.
      same "Arith" "0123456789+-*^() " (\c -> either show (const "ok") . fst . Arith.peg'parseWith c)
    , same "Calc" "x(n).+-0123456789" (\c -> show . fst . Calc.peg'parseWith c)
    , same "Located" "0123456789+ " (\c -> show . fst . Located.peg'parseWith c)
    , same "Sum" "0123456789+" (\c -> show . fst . Sum.peg'parseWith c)
    , same "Syntax (typed)" "0123456789+-*() #\n" (\c -> show . fst . Syntax.peg'parseWith c)
    , same "Syntax (tree)" "0123456789+-*() #\n" (\c -> show . fst . Syntax.peg'parseSyntaxWith c)
    , same "Recover" "ab[] \n" (\c t -> let (v, e, _) = Recover.peg'parseRecoverWith c t in show (v, e))
    , same "Unicode" "0123456789＋" (\c -> show . fst . Unicode.peg'parseWith c)
    ]
  where
    same name alphabet run =
      testProperty name $
        forAll (T.pack <$> listOf (elements alphabet)) $ \t ->
          run defaultConfig t === run defaultConfig {cfgDiscardAll = True} t

-- ADR 0063: the alternatives without values of rules of type () that omit
-- their actions, and the same grammar with { () } written.
unitActionTests :: TestTree
unitActionTests =
  testGroup
    "actions omitted in rules of type () (ADR 0063)"
    [ testCase "values" $ do
        UnitActions.parse unitActionInput @?= Right ["ab", "cd", "ef", "gh"]
        UnitActionsExplicit.parse unitActionInput @?= Right ["ab", "cd", "ef", "gh"]
    , testCase "%syntax, typed entry" $ UnitActionsSyntax.parse unitActionInput @?= Right ["ab", "cd", "ef", "gh"]
    , testCase "%syntax, the same tree as with { () }" $ do
        tree UnitActionsSyntax.parseSyntax UnitActionsSyntax.nameOfSyntaxKind unitActionInput
          @?= tree UnitActionsExplicitSyntax.parseSyntax UnitActionsExplicitSyntax.nameOfSyntaxKind unitActionInput
        fmap syntaxText (UnitActionsSyntax.parseSyntax unitActionInput) @?= Right unitActionInput
    , testProperty "the same results and farthest failures as with { () }" $
        withNumTests 3000 . checkCoverage $ forAll gen $ \t ->
          cover 5 (either (const False) (const True) (UnitActions.parse t)) "accepted" $
            farthest (UnitActions.parse t) === farthest (UnitActionsExplicit.parse t)
    , testProperty "%syntax: the same trees as with { () }, and lossless" $
        withNumTests 1000 $ forAll gen $ \t ->
          tree UnitActionsSyntax.parseSyntax UnitActionsSyntax.nameOfSyntaxKind t === tree UnitActionsExplicitSyntax.parseSyntax UnitActionsExplicitSyntax.nameOfSyntaxKind t
            .&&. fmap syntaxText (UnitActionsSyntax.parseSyntax t) === fmap (const t) (UnitActionsSyntax.parse t)
            .&&. farthest (UnitActionsSyntax.parse t) === farthest (UnitActions.parse t)
    ]
  where
    farthest = either (Left . parseErrorPos) Right
    tree p name t = either (Left . parseErrorPos) (Right . debugTree name) (p t)
    -- Words, keywords, separators and the punctuation of the grammar.
    gen = T.concat <$> listOf (elements ["if ", "do ", "ab", "c", " ", ";", ",", "(|)", "(&)", "-", "(", "|"])

-- ADR 0065: the grammar without the bindings and actions that the linter
-- notes as identity actions, and the same grammar with them written.
identityActionTests :: TestTree
identityActionTests =
  testGroup
    "identity actions removed (ADR 0065)"
    [ testCase "values" $ do
        IdentityActions.parse input @?= Right ["ab", "12", "345", "c", "6"]
        IdentityActionsExplicit.parse input @?= Right ["ab", "12", "345", "c", "6"]
    , testProperty "the same results and farthest failures as with the bindings and actions" $
        withNumTests 3000 . checkCoverage $ forAll gen $ \t ->
          cover 5 (either (const False) (const True) (IdentityActions.parse t)) "accepted" $
            farthest (IdentityActions.parse t) === farthest (IdentityActionsExplicit.parse t)
    ]
  where
    input = " ab (12!) [ 345 ] ([c]) 6"
    farthest = either (Left . parseErrorPos) Right
    gen = T.concat <$> listOf (elements ["(", ")", "[", "]", " ", "1", "23", "ab", "!", "c"])

-- ADR 0066: the rules without type annotations have type (), as the same
-- rules with :: () written.
unitAnnotationTests :: TestTree
unitAnnotationTests =
  testGroup
    "rules without type annotations have type () (ADR 0066)"
    [ testCase "values" $ do
        UnitAnnotations.parse input @?= Right ["ab", "12", "cd"]
        UnitAnnotationsExplicit.parse input @?= Right ["ab", "12", "cd"]
    , testProperty "the same results and farthest failures as with :: ()" $
        withNumTests 3000 . checkCoverage $ forAll gen $ \t ->
          cover 5 (either (const False) (const True) (UnitAnnotations.parse t)) "accepted" $
            farthest (UnitAnnotations.parse t) === farthest (UnitAnnotationsExplicit.parse t)
    ]
  where
    input = " ab, #12 cd"
    farthest = either (Left . parseErrorPos) Right
    gen = T.concat <$> listOf (elements ["#", "a", "bc", "1", "23", " ", ","])

-- ADR 0068: in a grammar with %syntax, the alternatives without actions of
-- the rules without type annotations have value (), whatever their elements.
untypedSyntaxTests :: TestTree
untypedSyntaxTests =
  testGroup
    "rules without type annotations discard values in %syntax grammars (ADR 0068)"
    [ testCase "the value of the entry is ()" $ UntypedSyntax.parse input @?= Right ()
    , testCase "a predicate reads a bound element" $
        (either (const False) (const True) (UntypedSyntax.parse "#1"), either (const False) (const True) (UntypedSyntax.parse "#0")) @?= (True, False)
    , testCase "the tree is lossless, and the bound element has its accessor" $ do
        tree <- either (assertFailure . show) pure (UntypedSyntax.parseSyntax input)
        syntaxText tree @?= input
        let items = [i | n <- descendants tree, Just i <- [UntypedSyntax.castItemSyntax n]]
        length items @?= 5
        [syntaxText n | i <- items, Just (UntypedSyntax.NumSyntax n) <- [UntypedSyntax.itemN i]] @?= ["5"]
    , skippedWithout "../peg-runtime/src" "the generated module compiles without warnings" $ do
        src <- TIO.readFile "test/fixtures/UntypedSyntax.hpeg"
        (ex, err) <- typecheckWith ["-Wall", "-Werror"] "UntypedSyntax" (T.replace "Fixture.UntypedSyntax" "UntypedSyntax" src)
        assertEqual err ExitSuccess ex
    , skippedWithout "../peg-runtime/src" "without %syntax, a capture alone has the type Text (ADR 0075)" $ do
        (ex, err) <- typecheck "UntypedTyped" (T.unlines ["%module UntypedTyped", "", "A <- $'a'"])
        assertEqual err ExitSuccess ex
    , skippedWithout "../peg-runtime/src" "with %syntax, a rule annotated :: () returning a capture is a type error, as before" $ do
        (ex, err) <- typecheck "UntypedAnnotated" (T.unlines ["%module UntypedAnnotated", "%syntax", "", "A :: ()", "A <- $'a'"])
        ex @?= ExitFailure 1
        assertBool ("expected a type error of PegRt.Text\n" <> err) ("PegRt.Text" `T.isInfixOf` T.pack err)
    ]
  where
    input = "ab 12 (3,cd) #5 ef"
    descendants n = n : concatMap descendants (syntaxChildren n)

-- ADR 0075: the rules without type annotations and actions of a grammar
-- without %syntax return values of inferred and generated types.
generatedTypeTests :: TestTree
generatedTypeTests =
  testGroup
    "types of rules without type annotations and actions (ADR 0075)"
    [ testCase "the grammar of ADR 0075" $
        Generated.parse "1+2" @?= Right (Generated.Expr1 (Generated.Expr2 (Generated.Atom1 "1")) (Generated.Atom1 "2"))
    , testCase "the entries return values of generated and inferred types" $ do
        Generated.parseAtom "(1)" @?= Right (Generated.Atom2 (Generated.Expr2 (Generated.Atom1 "1")))
        Generated.parseParen "( 1 + 2 )" @?= Right (Generated.Expr1 (Generated.Expr2 (Generated.Atom1 "1")) (Generated.Atom1 "2"))
    , testCase "constructor names, newtype, constructors without arguments, templates" $
        GeneratedNames.parse "a, b [y n 3] 1 #c,d"
          @?= Right
            ( GeneratedNames.Doc
                ["a", "b"]
                (GeneratedNames.Wrapped [GeneratedNames.Yes, GeneratedNames.No, GeneratedNames.Level "3"])
                [GeneratedNames.Rule'値1 "1", GeneratedNames.Rule'値2 2]
                ()
            )
    , testCase "an action receives the value of an inferred type" $ GeneratedNames.parseCount "a,b,c" @?= Right 3
    , testCase "an entry of an inferred type" $ GeneratedNames.parseFlags "y 1" @?= Right [GeneratedNames.Yes, GeneratedNames.Level "1"]
    , testCase "%deriving Eq, Ord, Show" $ compare GeneratedNames.Yes GeneratedNames.No @?= LT
    , testCase "%deriving without arguments derives nothing" $ case GeneratedPlain.parse "a,b" of
        Right (GeneratedPlain.Pair x y) -> (x, y) @?= ("a", "b")
        Left e -> assertFailure (show e)
    , testGroup
        "the generated declarations"
        [ goldenVsString n ("test/golden/generated/" <> n <> ".golden") (BL.fromStrict . TE.encodeUtf8 . dataDeclarations . TE.decodeUtf8 . BL.toStrict <$> generateFixture (fixtureOptions n) n)
        | n <- ["Generated", "GeneratedNames", "GeneratedPlain"]
        ]
    , testGroup
        "writing out the default constructor names does not change the generated code"
        [ testCase n $ do
            src <- TIO.readFile (fixtureSource n)
            let edits = concatMap snd (constructorNameEdits src)
                named = applyEdits edits src
            assertBool "no names to write" (not (null edits))
            assertBool "the names are written" (all (\(Edit _ t) -> t `T.isInfixOf` named) edits)
            generateFromSource (fixtureOptions n) named @?= generateFromSource (fixtureOptions n) src
        | n <- ["Generated", "GeneratedNames"]
        ]
    , testGroup
        "the generated modules compile without warnings"
        [ skippedWithout "../peg-runtime/src" n $ do
            src <- TIO.readFile (fixtureSource n)
            typecheckWarnings n (generateFromSource (fixtureOptions n) {optOutputName = n <> ".hs"} src)
        | n <- ["Generated", "GeneratedNames", "GeneratedPlain"]
        ]
    ]
  where
    -- Edits at locations of the text, applied from the last.
    applyEdits edits t = foldr insertAt t (sortOn (\(Edit l _) -> l) edits)
    insertAt (Edit (Loc _ l c) x) t =
      case splitAt (l - 1) (T.splitOn "\n" t) of
        (above, line : below) -> T.intercalate "\n" (above ++ [T.take (c - 1) line <> x <> T.drop (c - 1) line] ++ below)
        _ -> t
    -- The declarations of the generated types, with their comments.
    dataDeclarations code = T.unlines (concat [takeWhile (/= "") (drop 0 rest) ++ [""] | rest <- tailsFrom (T.lines code)])
    tailsFrom ls = case break ("-- | The value of the rule " `T.isPrefixOf`) ls of
      (_, []) -> []
      (_, x : rest) -> (x : rest) : tailsFrom rest

-- ADR 0064: in rules of type (), alternatives without actions return ()
-- even when their only counted element is a repetition or an option of a
-- unit rule.
unitRepeatTests :: TestTree
unitRepeatTests =
  testGroup
    "alternatives without actions in rules of type () return () (ADR 0064)"
    [ testCase "values" $ do
        UnitRepeats.parse unitRepeatInput @?= Right ((), (), (), (), (), (), 3)
        UnitRepeatsExplicit.parse unitRepeatInput @?= Right ((), (), (), (), (), (), 3)
        UnitRepeatsSyntax.parse unitRepeatInput @?= Right ((), (), (), (), (), (), 3)
    , testCase "%syntax, the same tree as with { () }" $ do
        tree UnitRepeatsSyntax.parseSyntax UnitRepeatsSyntax.nameOfSyntaxKind unitRepeatInput
          @?= tree UnitRepeatsExplicitSyntax.parseSyntax UnitRepeatsExplicitSyntax.nameOfSyntaxKind unitRepeatInput
        fmap syntaxText (UnitRepeatsSyntax.parseSyntax unitRepeatInput) @?= Right unitRepeatInput
    , testProperty "the same results, farthest failures and trees as with { () }" $
        withNumTests 1000 . checkCoverage $ forAll repeatGen $ \t ->
          cover 3 (either (const False) (const True) (UnitRepeats.parse t)) "accepted" $
            farthest (UnitRepeats.parse t) === farthest (UnitRepeatsExplicit.parse t)
              .&&. farthest (UnitRepeatsSyntax.parse t) === farthest (UnitRepeats.parse t)
              .&&. tree UnitRepeatsSyntax.parseSyntax UnitRepeatsSyntax.nameOfSyntaxKind t === tree UnitRepeatsExplicitSyntax.parseSyntax UnitRepeatsExplicitSyntax.nameOfSyntaxKind t
    ]
  where
    farthest = either (Left . parseErrorPos) Right
    tree p name t = either (Left . parseErrorPos) (Right . debugTree name) (p t)

-- Runs of spaces, rarely with another character, separated by semicolons:
-- mostly the seven runs that the grammar reads.
repeatGen :: Gen Text
repeatGen = do
  n <- frequency [(3, pure 7), (1, pure 6), (1, pure 8)]
  T.intercalate ";" <$> vectorOf n (frequency [(5, pure ""), (5, pure " "), (5, pure "  "), (1, pure "x")])

unitRepeatInput :: Text
unitRepeatInput = "  ; ;; ; ; ;   "

unitActionInput :: Text
unitActionInput = " if ab ; (|)cd,- ef do gh"

unusedInput :: Text
unusedInput = "$12;$ab;&x1;!.;*1a2;?z;?;^42;"

unusedExpected :: [Text]
unusedExpected = ["12", "ab", "x1", "none", "many", "optional", "optional", "42"]

-- The self-hosted parser of the notation (ADR 0027), and the grammars
-- without labels used to test that the labels are safe (ADR 0028), are up
-- to date. The files of peg-grammar are missing in a source tarball.
variantTests :: TestTree
variantTests =
  testGroup
    "committed self-hosted parser and label-free variants are up to date"
    [ check "self-hosted parser" "../peg-grammar" "grammar/Peg.hpeg" "src/Peg/Grammar/SelfHosted.hs" Nothing
    , check "self-hosted parser with a syntax tree" "../peg-grammar" "grammar/PegSyntax.hpeg" "src/Peg/Grammar/SelfHostedSyntax.hs" Nothing
    , skippedWithout "../peg-grammar/grammar/Peg.hpeg" "ADR 0125 I4: the syntax variant contains the typed parser directives" $ do
        src <- TIO.readFile "../peg-grammar/grammar/Peg.hpeg"
        variant <- TIO.readFile "../peg-grammar/grammar/PegSyntax.hpeg"
        srcTops <- either (assertFailure . show) pure (parseTops src)
        variantTops <- either (assertFailure . show) pure (parseTops variant)
        let directives tops = S.fromList [(name, arg) | TDirective _ name _ arg <- tops, name /= "module"]
        assertBool "PegSyntax.hpeg is missing typed parser directives"
          (directives srcTops `S.isSubsetOf` directives variantTops)
    , check "JSON parser of the language server" "../peg-lsp" "grammar/Json.hpeg" "src/Peg/Lsp/JsonParser.hs" Nothing
    , skippedWithout "../../conformance/json/Json.hpeg" "the JSON grammar of the language server is the conformance one without memoising its lexical rules (ADR 0070)" $ do
          src <- TIO.readFile "../../conformance/json/Json.hpeg"
          derived <- TIO.readFile "../peg-lsp/grammar/Json.hpeg"
          assertBool "regenerate with scripts/regen-fixtures.sh: packages/peg-lsp/grammar/Json.hpeg" (T.replace "%module Conformance.Json.Parser\n" "%module Peg.Lsp.JsonParser\n%nomemo Ws\n%nomemo Unit\n%nomemo Hex\n%nomemo IntPart\n%nomemo Frac\n%nomemo Exp\n" src == derived)
    , check "self-hosted parser without labels" "../peg-grammar" "grammar/Peg.hpeg" "test/generated/SelfHostedNoLabels.hs" (Just "SelfHostedNoLabels")
    , check "Recover without labels" "." "test/fixtures/Recover.hpeg" "test/generated/Fixture/RecoverNoLabels.hs" (Just "Fixture.RecoverNoLabels")
      -- Every rule of the fixture is a recovery rule, is called inside the
      -- label block, which has a recovery rule, or has no candidate, so
      -- the labelled fixture is the fixture, and parseRecover and
      -- parseSyntaxRecover give the same results (ADR 0054).
    , testCase "peg-hs label inserts no label in the Recover fixture (ADR 0054)" $ do
        src <- TIO.readFile "test/fixtures/Recover.hpeg"
        insertLabels [] src @?= Right ([], src)
    , check "RecoverShared without labels, with one entry for the recovery rule (ADR 0038)" "." "test/fixtures/RecoverShared.hpeg" "test/generated/Fixture/RecoverSharedNoLabels.hs" (Just "Fixture.RecoverSharedNoLabels")
    , testCase "RecoverShared without labels parses like with them (ADR 0038)" $
        map (either (const False) (const True) . RecoverSharedNoLabels.parse) ["(x)", "()", "(x"] @?= [True, False, False]
    , skippedWithout "test/derived/RecoverExports.hpeg" "the grammar of RecoverExports is Recover with another module name (ADR 0061)" $ do
        src <- TIO.readFile "test/fixtures/Recover.hpeg"
        derived <- TIO.readFile "test/derived/RecoverExports.hpeg"
        assertBool "regenerate with scripts/regen-fixtures.sh: test/derived/RecoverExports.hpeg" (T.replace "%module Fixture.Recover\n" "%module Fixture.RecoverExports\n" src == derived)
    , check' "Recover with the exports of Golem (ADR 0061)" "." "test/derived/RecoverExports.hpeg" "test/generated/Fixture/RecoverExports.hs" (Just golemExports)
    , skippedWithout "test/derived/RecoverInsertLabeled.hpeg" "the grammar of RecoverInsertLabeled is RecoverInsert with the labels of peg-hs label (ADR 0054, ADR 0081)" $ do
        src <- TIO.readFile "test/fixtures/RecoverInsert.hpeg"
        derived <- TIO.readFile "test/derived/RecoverInsertLabeled.hpeg"
        let renamed = T.replace "%module Fixture.RecoverInsert\n" "%module Fixture.RecoverInsertLabeled\n" src
        fmap snd (insertLabels [] renamed) @?= Right derived
        assertBool "labels are inserted" (derived /= renamed)
    , check' "RecoverInsert with the labels of peg-hs label" "." "test/derived/RecoverInsertLabeled.hpeg" "test/generated/Fixture/RecoverInsertLabeled.hs" Nothing
      -- The labels are inserted in the title, outside the label block,
      -- which has a recovery rule. The values, the trees and the syntax
      -- errors of recovery do not change, but for the name of an inserted
      -- label in an error of the title, which is what the insertion is for
      -- (ADR 0054, ADR 0081).
    , testProperty "the labels inserted outside a recovered label do not change parseRecover and parseSyntaxRecover" $
        withNumTests 2000 $ forAll genRecoverInsert $ \t ->
          let (v, e) = RecoverInsert.parseRecover t
              (v', e') = RecoverInsertLabeled.parseRecover t
              (tree, se) = RecoverInsert.parseSyntaxRecover t
              (tree', se') = RecoverInsertLabeled.parseSyntaxRecover t
              inserted = filter (`notElem` [Nothing, Just "block"]) (map syntaxErrorLabel (e' ++ se'))
              withoutInserted = map (\x -> if syntaxErrorLabel x == Just "block" then x else x {syntaxErrorLabel = Nothing})
           in (show v, e, debugTree RecoverInsert.nameOfSyntaxKind tree, se)
                === (show v', withoutInserted e', debugTree RecoverInsertLabeled.nameOfSyntaxKind tree', withoutInserted se')
                .&&. counterexample "an inserted label after a valid title" (not (validTitle t) || null inserted)
    , testProperty "the Recover fixture accepts the same inputs without its labels" $
        withNumTests 3000 $ forAll (T.pack <$> listOf (elements "ab[] \n")) $ \t ->
          either (const False) (const True) (Recover.parse t) === either (const False) (const True) (RecoverNoLabels.parse t)
      -- As the conformance tests of JSON and TOML do (ADR 0028, ADR 0081).
    , testCase "the Recover fixture accepts the same inputs without its labels, on every deletion and duplication of a character of valid inputs" $ do
        let valid = ["a [b c] d\n\ne [f]", "x", "x\n\ny", "[a]", "[a [b c] d]\n", "good one\n\ngood two", "see [b x [c]] y\n\n\nnext [d e]\n"]
            mutants t = concat [[T.take i t <> T.drop (i + 1) t, T.take (i + 1) t <> T.drop i t] | i <- [0 .. T.length t - 1]]
            accepts p t = either (const False) (const True) (p t)
        [t | t <- valid, not (accepts Recover.parse t)] @?= []
        [m | t <- valid, m <- mutants t, accepts Recover.parse m /= accepts RecoverNoLabels.parse m] @?= []
    ]
  where
    check name dir src out strip = checkWith name dir src out strip Nothing
    check' name dir src out = checkWith name dir src out Nothing
    checkWith name dir src out strip exports = skippedWithout (dir </> src) name $ do
        grammarText <- TIO.readFile (dir </> src)
        committed <- BL.readFile (dir </> out)
        grammar <- either (assertFailure . show) pure (parseGrammar grammarText)
        libraries <- readImports (dir </> src) grammar >>= either (assertFailure . show) pure
        let opts = Options {optSourceName = src, optOutputName = out, optDebugEntry = False, optExports = exports, optRecoverEntries = False, optJsonValues = False}
            code = generateWithWarnings opts strip libraries grammarText >>= generationModule
        case code of
          Left ds -> assertFailure (show ds)
          Right c -> assertBool ("regenerate with scripts/regen-fixtures.sh: " <> out) (BL.fromStrict (TE.encodeUtf8 c) == committed)

templateInput :: Text
templateInput = "lists 1, 2; 3 expr 1 + 2 + 3 vars a, b"

templateExpected :: ([[Int]], Templates.Expr, Templates.Expr)
templateExpected = ([[1, 2], [3]], Templates.Add (Templates.Add (Templates.Num 1) (Templates.Num 2)) (Templates.Num 3), Templates.Vars ["a", "b"])

-- ADR 0055: templates whose arguments use the parameters of the caller.
runsTests :: TestTree
runsTests =
  testGroup
    "templates with parameterised rules (ADR 0055)"
    [ testCase "values at each depth" $ do
        Runs.parse runsInput @?= Right runsExpected
        Runs.parsePlainDoc runsInput @?= Right runsExpected
    , testCase "values at each depth, with a template that takes the depth as a value argument" $
        Runs.parseDeepDoc runsInput @?= Right runsExpected
    , testCase "%syntax, typed entry" $ fmap show (RunsSyntax.parse runsInput) @?= Right (show runsExpected)
    , testCase "%syntax, lossless tree" $ fmap syntaxText (RunsSyntax.parseSyntax runsInput) @?= Right runsInput
    , testProperty "the templates and the rules written out agree (values, farthest failures)" $
        withNumTests 2000 (checkCoverage (forAll runsGen runsAgree))
    , testProperty "the same with %syntax" $
        withNumTests 500 (forAll runsGen (\t -> farthest (RunsSyntax.parse t) === farthest (RunsSyntax.parsePlainDoc t) .&&. farthest (RunsSyntax.parseDeepDoc t) === farthest (RunsSyntax.parsePlainDoc t) .&&. fmap syntaxText (RunsSyntax.parseSyntax t) === fmap (const t) (RunsSyntax.parse t)))
    ]
  where
    runsAgree t =
      cover 20 (either (const False) (const True) (Runs.parse t)) "accepted" $
        farthest (Runs.parse t) === farthest (Runs.parsePlainDoc t) .&&. farthest (Runs.parseDeepDoc t) === farthest (Runs.parsePlainDoc t)
    farthest = either (Left . parseErrorPos) Right

-- Nested lists, definitions and paragraphs separated by blank lines, and
-- the same with one character changed, inserted or removed.
runsGen :: Gen Text
runsGen = sized $ \n -> do
  t <- blocksAt 0 (min 3 (1 + n `div` 25))
  oneof [pure t, pure t, mutate t]
  where
    blocksAt :: Int -> Int -> Gen Text
    blocksAt d k = do
      m <- choose (1, 3 :: Int)
      bs <- mapM (const (blockAt d k)) [1 .. m]
      gaps <- mapM (const (elements ["", "", "\n", "  \n"])) bs
      pure (T.concat (zipWith (<>) ("" : drop 1 gaps) bs))
    blockAt d k =
      oneof $
        [line d "" <$> word, items d k "- " False]
          ++ [items d k "= " True | k > 0]
    items d k m needsBody = do
      c <- choose (1, 3 :: Int)
      is <- mapM (const (item d k m needsBody)) [1 .. c]
      gaps <- mapM (const (elements ["", "", "\n"])) is
      pure (T.concat (zipWith (<>) ("" : drop 1 gaps) is))
    item d k m needsBody = do
      w <- word
      body <-
        if needsBody
          then blocksAt (d + 2) (k - 1)
          else if k > 0 then oneof [pure "", blocksAt (d + 2) (k - 1)] else pure ""
      pure (line d m w <> body)
    line d m w = T.replicate d " " <> m <> w <> "\n"
    word = elements ["a", "b c", "x-y"]
    mutate t = do
      i <- choose (0, T.length t)
      c <- elements [" ", "-", "=", "a", "\n", ""]
      drop1 <- elements [0, 1]
      pure (T.take i t <> c <> T.drop (i + drop1) t)

runsInput :: Text
runsInput = "- a\n  - b\n    deep\n\n  - c\n- d\n\n= t\n  x\n\n  - e\ny\n"

runsExpected :: [Runs.Block]
runsExpected =
  [ Runs.Bullets [("a", [Runs.Bullets [("b", [Runs.Para "deep"]), ("c", [])]]), ("d", [])]
  , Runs.Defs [("t", [Runs.Para "x", Runs.Bullets [("e", [])]])]
  , Runs.Para "y"
  ]

descendantKinds :: SyntaxNode -> [SyntaxKind]
descendantKinds n = syntaxKind n : concatMap descendantKinds (syntaxChildren n)

flipE :: Either a b -> Either b a
flipE = either Right Left

rendered :: Either ParseError a -> Either Text a
rendered = either (Left . renderParseError) Right

sumTests :: TestTree
sumTests =
  testGroup
    "Sum"
    [ testCase "left associative sum" $ Sum.parse "1+2+3" @?= Right 6
    , testCase "error" $ fmap renderParseError (flipE (Sum.parse "1+")) @?= Right "1:3: expected [0-9]"
    ]

arithTests :: TestTree
arithTests =
  testGroup
    "Arith"
    [ testCase "precedence" $ Arith.parse "2*3+4" @?= Right 10
    , testCase "left associative subtraction" $ Arith.parse "10-3-2" @?= Right 5
    , testCase "right associative power" $ Arith.parse "2^3^2" @?= Right 512
    , testCase "parentheses" $ Arith.parse "2*(3+4)" @?= Right 14
    , testCase "%entry Term" $ Arith.parseTerm "2*3" @?= Right 6
    , testCase "%entry requires the whole input" $
        rendered (Arith.parseTerm "2+3") @?= Left "1:2: expected '*', '^', [0-9] or end of input"
    , testCase "the error example of syntax.md" $
        rendered (Arith.parse "1+*2") @?= Left "1:3: expected '(' or [0-9]"
    , testCase "memoisation does not change results or errors" $
        mapM_
          (\s -> fst (Arith.peg'parseWith defaultConfig {cfgMemo = False} s) @?= fst (Arith.peg'parseWith defaultConfig s))
          ["1+2*3", "(1+2", "2^^3", "", "1+2*(3+4)-5^2", "((((1))))"]
    ]

calcTests :: TestTree
calcTests =
  testGroup
    "Calc"
    [ testCase "indirect left recursion" $ Calc.parse "x(n)(n).x(n).x" @?= Right "x(n)(n).x(n).x"
    , testCase "hidden left recursion is left associative" $ Calc.parseH "1+2+3" @?= Right "((1+2)+3)"
    , testCase "hidden left recursion with a single digit" $ Calc.parseH "7" @?= Right "7"
    ]

miscTests :: TestTree
miscTests =
  testGroup
    "Misc"
    [ testCase "items" $
        Misc.parse "  foo_1 42 \"a\\\"b\" <ab12,_> あう \x1F600\n"
          @?= Right [Misc.Word "foo_1", Misc.Number 42, Misc.Quoted "a\\\"b", Misc.Pair "12" "_", Misc.Word "あう", Misc.Word "smile"]
    , testCase "trailing garbage" $
        fmap (S.toList . parseErrorExpected) (flipE (Misc.parse "foo !"))
          @?= Right
            [ ExpectedLiteral "\"\\u{1F600}\""
            , ExpectedLiteral "'\"'"
            , ExpectedLiteral "'<'"
            , ExpectedLiteral "'あ'"
            , ExpectedClass "[ \\t\\n]"
            , ExpectedClass "[0-9]"
            , ExpectedClass "[a-z]"
            ]
    , testCase "each rule body runs at most once per offset without left recursion" $ do
        let (r, st) = Misc.peg'parseWith defaultConfig {cfgCount = True} "foo 1 <a1,_> bar"
        assertBool "parse failed" (either (const False) (const True) r)
        assertBool "evaluated more than once" (all (<= 1) (M.elems (statsEvaluations st)))
        let memoisedEvals = M.filterWithKey (\(k, _) _ -> M.member k (statsEntriesByRule st)) (statsEvaluations st)
        statsMemoEntries st @?= M.size memoisedEvals
    ]

indentTests :: TestTree
indentTests =
  testGroup
    "Indent"
    [ testCase "nested by indentation, with a tab stop of 2" $
        Indent.parse "a\n  b\n\tc\n    d\ne\n"
          @?= Right [Indent.Node "a" [Indent.Node "b" [], Indent.Node "c" [Indent.Node "d" []]], Indent.Node "e" []]
    , testCase "%tabstop changes _col, not the column of the error position (ADR 0081)" $ do
        -- The tab moves _col to 2, so b is a child of a; in the error at
        -- the !, the tab is one column.
        fmap (map (\(Indent.Node n cs) -> (n, length cs))) (Indent.parse "a\n\tb\n") @?= Right [("a", 1)]
        fmap parseErrorPos (flipE (Indent.parse "a\n\tb\n\t!\n")) @?= Right (Pos 6 3 2)
        fmap parseErrorPos (flipE (Indent.parse "a\n  b\n  !\n")) @?= Right (Pos 8 3 3)
    , testCase "odd indentation is rejected" $
        assertBool "should fail" (either (const True) (const False) (Indent.parse "a\n b\n"))
    , testCase "the same rule at the same offset with different arguments" $ do
        let (r, st) = Indent.peg'parseWith defaultConfig {cfgCount = True} "a\n  b\nc\n"
        r @?= Right [Indent.Node "a" [Indent.Node "b" []], Indent.Node "c" []]
        -- Node(0), Node(2) and Node(4) all start at the offset of "c".
        M.lookup ("Node", 6) (statsEvaluations st) @?= Just 3
    , testProperty "memoisation does not change results (arguments, predicates, columns)" indentInvariant
    ]

indentInvariant :: Property
indentInvariant =
  forAll (listOf (elements "ab \t\n\n")) $ \s ->
    let t = T.pack s
     in fst (Indent.peg'parseWith defaultConfig {cfgMemo = False} t) === fst (Indent.peg'parseWith defaultConfig t)

linkTests :: TestTree
linkTests =
  testGroup
    "Link"
    [ testCase "a defined link" $ Link.parse (S.fromList ["foo"]) "see [foo]" @?= Right ["see ", "foo"]
    , testCase "an undefined link" $ assertBool "should fail" (either (const True) (const False) (Link.parse (S.fromList ["foo"]) "[bar]"))
    ]

locatedTests :: TestTree
locatedTests =
  testCase "spans of alternatives" $
    Located.parse "1+22"
      @?= Right
        ( Located.Add
            (Span (Pos 0 1 1) (Pos 4 1 5))
            (Located.Lit (Span (Pos 0 1 1) (Pos 1 1 2)) 1)
            (Located.Lit (Span (Pos 2 1 3) (Pos 4 1 5)) 22)
        )

-- Errors reported by the generator --------------------------------------------

generatorErrors :: Text -> [(Int, Int, Text)]
generatorErrors src = case generateFromSource defaultOptions src of
  Left ds -> [(locLine l, locColumn l, m) | Diagnostic l m <- ds]
  Right _ -> []

generatorErrorTests :: TestTree
generatorErrorTests =
  testGroup
    "generator errors"
    [ testCase "%recover names an undefined rule" $
        map (\(l, c, _) -> (l, c)) (generatorErrors "%module M\n%recover oops Missing\nA :: ()\nA <- 'a' ^oops { () }\n") @?= [(2, 10)]
    , testCase "%nomemo on a left-recursive rule" $
        map (\(l, c, _) -> (l, c)) (generatorErrors "%module M\n%nomemo A\nA :: ()\nA <- A 'a' { () } / 'a' { () }\n") @?= [(2, 1)]
    , testCase "%language RebindableSyntax is rejected" $
        map (\(l, c, _) -> (l, c)) (generatorErrors "%module M\n%language LambdaCase, RebindableSyntax\nA :: ()\nA <- 'a' { () }\n") @?= [(2, 23)]
    ]

-- ADR 0061 ---------------------------------------------------------------------

-- The names that Golem uses of its generated module.
golemExports :: [Text]
golemExports = ["parseSyntaxRecover", "nameOfSyntaxKind"]

-- Generate a fixture with only the given names exported, optionally from
-- the grammar without its labels.
generateExports :: String -> Maybe Text -> Bool -> [Text] -> IO (Either [Diagnostic] Text)
generateExports n strip debug names = do
  src <- TIO.readFile (fixtureSource n)
  let opts = (fixtureOptions n) {optDebugEntry = debug, optExports = Just names, optRecoverEntries = False, optJsonValues = False}
  pure $ case strip of
    Nothing -> generateFromSource opts src
    Just m -> parseGrammar src >>= generate opts . stripLabelsAs m

generatedExports :: String -> Maybe Text -> Bool -> [Text] -> IO Text
generatedExports n strip debug names =
  generateExports n strip debug names >>= \case
    Left ds -> assertFailure (show ds) >> pure ""
    Right code -> pure code

-- The export list of a module: from the module line to @) where@.
exportList :: Text -> Text
exportList code = T.unlines (upTo (dropWhile (not . T.isPrefixOf "module ") (T.lines code)))
  where
    upTo ls = case break (== "  ) where") ls of
      (before, end : _) -> before ++ [end]
      (before, []) -> before

-- The cases of the export tests: a name, the fixture, the module name of
-- the grammar without its labels, the debugging entry points, the names,
-- and whether an entry point is exported.
exportCases :: [(String, String, Maybe Text, Bool, [Text], Bool)]
exportCases =
  [ ("Recover", "Recover", Nothing, False, golemExports, True)
  , ("RecoverSharedStripped", "RecoverShared", Just "Fixture.RecoverSharedStripped", False, ["parse"], True)
  , ("RunsSyntax", "RunsSyntax", Nothing, False, ["parsePlainDoc"], True)
  , ("Syntax", "Syntax", Nothing, False, ["nameOfSyntaxKind"], False)
  , ("SyntaxWrapper", "Syntax", Nothing, False, ["ExprSyntax"], False)
  , ("RecoverDebug", "Recover", Nothing, True, ["parse"], True)
  , ("GeneratedFlags", "GeneratedNames", Nothing, False, ["parseFlags"], True)
  ]

exportTests :: TestTree
exportTests =
  testGroup
    "selecting the exports (ADR 0061)"
    [ testGroup
        "export lists"
        [ goldenVsString name ("test/golden/exports/" <> name <> ".golden") $
            BL.fromStrict . TE.encodeUtf8 . exportList <$> generatedExports n strip debug names
        | (name, n, strip, debug, names, _) <- exportCases
        ]
    , testCase "the order of the names does not matter" $ do
        a <- generatedExports "Recover" Nothing False golemExports
        b <- generatedExports "Recover" Nothing False (reverse golemExports)
        assertBool "the modules differ" (a == b)
    , testCase "a name given twice is given once" $ do
        a <- generatedExports "Recover" Nothing False golemExports
        b <- generatedExports "Recover" Nothing False (golemExports ++ golemExports)
        assertBool "the modules differ" (a == b)
    , testCase "without labels, the recovery rule and its entry point are not generated" $ do
        code <- generatedExports "RecoverShared" (Just "Fixture.RecoverSharedStripped") False ["parse"]
        assertBool "peg'rule'Skip is generated" (not ("peg'rule'Skip" `T.isInfixOf` code))
        assertBool "parseSkip is generated" (not ("parseSkip" `T.isInfixOf` code))
    , testCase "rules called only from the start rule are not generated for an %entry" $ do
        code <- generatedExports "RunsSyntax" Nothing False ["parsePlainDoc"]
        assertBool "peg'rule'Doc is generated" (not ("peg'rule'Doc" `T.isInfixOf` code))
        assertBool "parse is generated" (not ("\nparse " `T.isInfixOf` code))
    , testCase "without entry points, no rule, configuration or store is generated" $ do
        code <- generatedExports "Syntax" Nothing False ["nameOfSyntaxKind"]
        mapM_ (\x -> assertBool (T.unpack x <> " is generated") (not (x `T.isInfixOf` code))) ["peg'rule'", "peg'config", "Peg'Store", "peg'newStore"]
    , testGroup
        "the generated modules compile without warnings"
        ( [ skippedWithout "../peg-runtime/src" name $
              generateExports n strip debug names >>= typecheckWarnings ("Exports" <> name)
          | (name, n, strip, debug, names, _) <- exportCases
          ]
            ++ [ skippedWithout "../peg-runtime/src" name $
                   generateExports n Nothing False names >>= typecheckWarnings ("Exports" <> name)
               | (name, n, names) <- [("Link", "Link", ["parse"]), ("NoMemo", "NoMemo", ["parse"]), ("Arith", "Arith", ["parseTerm"])]
               ]
            ++ [ skippedWithout "../peg-runtime/src" "code used only by a rule left out (ADR 0062)" $
                   typecheckWarnings "ExportsHelpers" (generateFromSource (helpersOptions ["parseOther"]) helpersGrammar)
               ]
        )
    , testGroup
        "the warnings of left-out declarations (ADR 0062)"
        [ testCase "a module with left-out declarations silences them" $ do
            code <- generatedExports "Recover" Nothing False golemExports
            assertBool "no pragma" (prunedPragma `elem` T.lines code)
        , testCase "a module with every name selected has no pragma" $ do
            code <- generatedExports "Sum" Nothing False ["parse"]
            assertBool "a pragma" (not (prunedPragma `T.isInfixOf` code))
            either (assertFailure . show) (\c -> assertBool "a pragma" (not (prunedPragma `T.isInfixOf` c))) (generateFromSource (helpersOptions ["parse", "parseOther"]) helpersGrammar)
        , testCase "nameOfSyntaxKind alone has no syntax kind constants" $ do
            code <- generatedExports "Syntax" Nothing False ["nameOfSyntaxKind"]
            assertBool "a syntax kind constant" (not ("\nsyntaxKind" `T.isInfixOf` code))
        ]
    , testProperty "the recovered trees and errors do not change" $
        withNumTests 1000 $ forAll (T.pack <$> listOf (elements "ab []\n\nx\x3042")) $ \t ->
          let (tree, errs) = Recover.parseSyntaxRecover t
              (tree', errs') = RecoverExports.parseSyntaxRecover t
           in (debugTree Recover.nameOfSyntaxKind tree, errs) === (debugTree RecoverExports.nameOfSyntaxKind tree', errs')
    , testGroup
        "names that the generator does not define"
        [ testCase "parseRecover without labels" $
            exportErrors "Sum" ["parseRecover"] >>= (@?= [Diagnostic (Loc 0 1 1) "the generator does not define parseRecover"])
        , testCase "a name of %export" $
            exportErrors "Recover" ["Block(..)"] >>= (@?= [Diagnostic (Loc 0 1 1) "the generator does not define Block(..)"])
        , testCase "a name of %export without (..)" $
            exportErrors "Recover" ["Inline"] >>= (@?= [Diagnostic (Loc 0 1 1) "the generator does not define Inline"])
        , testCase "a type with (..)" $
            exportErrors "Syntax" ["ExprSyntax(..)"] >>= (@?= [Diagnostic (Loc 0 1 1) "the generator does not define ExprSyntax(..)"])
        , testCase "parseSyntax without %syntax" $
            exportErrors "Sum" ["parseSyntax"] >>= (@?= [Diagnostic (Loc 0 1 1) "the generator does not define parseSyntax"])
        , testCase "two names, in the order given" $
            exportErrors "Sum" ["parseZ", "parse", "parseA"]
              >>= (@?= [Diagnostic (Loc 0 1 1) "the generator does not define parseZ", Diagnostic (Loc 0 1 1) "the generator does not define parseA"])
        ]
    ]
  where
    exportErrors n names = either id (const []) <$> generateExports n Nothing False names

-- Type-check a generated module with -Wall -Werror (ADR 0014, ADR 0061,
-- ADR 0062): no warning at all, also when declarations are left out.
typecheckWarnings :: String -> Either [Diagnostic] Text -> Assertion
typecheckWarnings name generated = case generated of
  Left ds -> assertFailure (show ds)
  Right code -> do
    tmp <- getTemporaryDirectory
    let dir = tmp </> "peg-codegen-test-exports" </> name
        file = dir </> name <> ".hs"
    createDirectoryIfMissing True dir
    TIO.writeFile file code
    (ex, out, err) <- readProcessWithExitCode ghc ["-fno-code", "-Wall", "-Werror", "-i../peg-runtime/src", "-outputdir", dir </> "out", file] ""
    assertEqual (out <> err) ExitSuccess ex
    assertBool err (not ("warning:" `T.isInfixOf` T.pack err))

-- A grammar whose code has an import and a function that only the action
-- of S uses (ADR 0062).
helpersGrammar :: Text
helpersGrammar =
  T.unlines
    [ "%module Exports.Helpers"
    , "%entry Other"
    , "%{"
    , "import Data.Char (isDigit)"
    , "import Data.Text (unpack)"
    , ""
    , "digits :: String -> Int"
    , "digits = length . filter isDigit"
    , "}%"
    , ""
    , "S :: Int"
    , "S <- d:$[0-9]+ { digits (unpack d) }"
    , ""
    , "Other :: ()"
    , "Other <- 'x' { () }"
    ]

helpersOptions :: [Text] -> Options
helpersOptions names = Options {optSourceName = "Helpers.hpeg", optOutputName = "Helpers.hs", optDebugEntry = False, optExports = Just names, optRecoverEntries = False, optJsonValues = False}

-- The pragma that silences the warnings of left-out declarations (ADR 0062).
prunedPragma :: Text
prunedPragma = "{-# OPTIONS_GHC -Wno-unused-imports -Wno-unused-top-binds #-}"

-- Compiling generated code with GHC ------------------------------------------

ghc :: FilePath
ghc = "ghc-" <> showVersion fullCompilerVersion

-- Generate a module from a grammar and type-check it with GHC, using the
-- runtime sources directly so that no package database is needed. A source
-- archive has no runtime sources, and the tests are skipped.
typecheck :: String -> Text -> IO (ExitCode, String)
typecheck = typecheckWith []

-- 'typecheck' for a grammar with the texts of its libraries (ADR 0092).
typecheckWithLibraries :: String -> Text -> [(FilePath, Text)] -> IO (ExitCode, String)
typecheckWithLibraries name src libraries = do
  tmp <- getTemporaryDirectory
  let dir = tmp </> "peg-codegen-test"
      opts = Options {optSourceName = name <> ".hpeg", optOutputName = name <> ".hs", optDebugEntry = False, optExports = Nothing, optRecoverEntries = False, optJsonValues = False}
  createDirectoryIfMissing True dir
  case generateWithWarnings opts Nothing libraries src >>= generationModule of
    Left ds -> assertFailure (show ds) >> pure (ExitFailure 1, "")
    Right code -> do
      TIO.writeFile (dir </> name <> ".hs") code
      (ex, _, err) <- readProcessWithExitCode ghc ["-fno-code", "-i../peg-runtime/src", "-outputdir", dir </> "out", dir </> name <> ".hs"] ""
      pure (ex, err)

-- 'typecheck' with more options of GHC, such as warnings.
typecheckWith :: [String] -> String -> Text -> IO (ExitCode, String)
typecheckWith flags name src = do
  tmp <- getTemporaryDirectory
  let dir = tmp </> "peg-codegen-test"
      opts = Options {optSourceName = name <> ".hpeg", optOutputName = name <> ".hs", optDebugEntry = False, optExports = Nothing, optRecoverEntries = False, optJsonValues = False}
  createDirectoryIfMissing True dir
  case generateFromSource opts src of
    Left ds -> assertFailure (show ds) >> pure (ExitFailure 1, "")
    Right code -> do
      TIO.writeFile (dir </> name <> ".hs") code
      (ex, _, err) <-
        readProcessWithExitCode
          ghc
          (flags ++ ["-fno-code", "-i../peg-runtime/src", "-outputdir", dir </> "out", dir </> name <> ".hs"])
          ""
      pure (ex, err)

compileTests :: TestTree
compileTests =
  testGroup
    "compiling generated code"
    [ skippedWithout "../peg-runtime/src" "invariant 3: a user restore marker in a quasiquote is preserved" $ do
        tmp <- getTemporaryDirectory
        let dir = tmp </> "peg-codegen-test-marker"
            output = dir </> "Marker|].hs"
            opts = Options {optSourceName = "Marker.hpeg", optOutputName = output, optDebugEntry = False, optExports = Nothing, optRecoverEntries = False, optJsonValues = False}
            src = T.unlines
              [ "%module Marker"
              , "%{"
              , "import QQ (qq)"
              , "value :: String"
              , "value = [qq|"
              , "{-# PEG'RESTORE #-}"
              , "{-# PEG'RESTORE_ #-}"
              , "{-# PEG'RESTORE_x #-}"
              , "|]"
              , "}%"
              , "S :: ()"
              , "S <- 'a' { () }"
              ]
        createDirectoryIfMissing True dir
        writeFile (dir </> "QQ.hs") $ unlines
          [ "module QQ (qq) where"
          , "import Language.Haskell.TH.Quote (QuasiQuoter(..))"
          , "import Language.Haskell.TH (stringE)"
          , "qq :: QuasiQuoter"
          , "qq = QuasiQuoter { quoteExp = stringE, quotePat = undefined, quoteType = undefined, quoteDec = undefined }"
          ]
        case generateFromSource opts src of
          Left ds -> assertFailure (show ds)
          Right code -> do
            assertBool "the user's marker line is unchanged" ("\n{-# PEG'RESTORE #-}\n" `T.isInfixOf` code)
            assertBool "the first generated marker candidate in user text is unchanged" ("\n{-# PEG'RESTORE_ #-}\n" `T.isInfixOf` code)
            assertBool "the second generated marker candidate in user text is unchanged" ("\n{-# PEG'RESTORE_x #-}\n" `T.isInfixOf` code)
            TIO.writeFile output code
            (ex, _, err) <- readProcessWithExitCode ghc
              ["-fno-code", "-fforce-recomp", "-XQuasiQuotes", "-XTemplateHaskell", "-i" <> dir, "-i../peg-runtime/src", "-outputdir", dir, output] ""
            assertEqual err ExitSuccess ex
    , skippedWithout "../peg-runtime/src" "type errors in actions point at the grammar" $ do
        (ex, err) <-
          typecheck "Bad" $
            T.unlines
              [ "%module Bad"
              , ""
              , "A :: Int"
              , "A <- 'a' { 1 }"
              , "   / 'b'    { not True }"
              ]
        ex @?= ExitFailure 1
        assertBool ("error not reported at Bad.hpeg:5:15\n" <> err) ("Bad.hpeg:5:15" `T.isInfixOf` T.pack err)
    , skippedWithout "../peg-runtime/src" "an action of a rule without a type annotation that returns Int is a type error at the action (ADR 0066)" $ do
        (ex, err) <-
          typecheck "Forgot" $
            T.unlines ["%module Forgot", "", "A <- 'a' { 1 }"]
        ex @?= ExitFailure 1
        assertBool ("error not reported at Forgot.hpeg:3:12\n" <> err) ("Forgot.hpeg:3:12" `T.isInfixOf` T.pack err)
    , skippedWithout "../peg-runtime/src" "type errors in rule types point at the grammar" $ do
        (_, err) <-
          typecheck "BadType" $
            T.unlines ["%module BadType", "", "A :: Intt", "A <- 'a' { 1 }"]
        assertBool ("error not reported at BadType.hpeg:3:6\n" <> err) ("BadType.hpeg:3:6" `T.isInfixOf` T.pack err)
    , skippedWithout "../peg-runtime/src" "argument types must be instances of Ord" $ do
        (ex, err) <-
          typecheck "NoOrd" $
            T.unlines
              [ "%module NoOrd"
              , "A :: Int"
              , "A <- B(id) { 1 }"
              , "B(f :: Int -> Int) :: ()"
              , "B <- 'b' { () }"
              ]
        ex @?= ExitFailure 1
        assertBool ("expected a missing Ord instance\n" <> err) ("Ord" `T.isInfixOf` T.pack err)
    , skippedWithout "../peg-runtime/src" "multi-line actions keep their layout" $ do
        (ex, err) <-
          typecheck "MultiLine" $
            T.unlines
              [ "%module MultiLine"
              , "A :: Int"
              , "A <- s:$'a'+ { case s of"
              , "                 _ -> 1"
              , "             }"
              ]
        assertEqual err ExitSuccess ex
    , testGroup
        "the check of the references to bindings agrees with GHC (ADR 0082)"
        ( [ skippedWithout "../peg-runtime/src" (T.unpack name <> " is out of scope at " <> at) $ do
              (ex, err) <- typecheckUnchecked file name src
              ex @?= ExitFailure 1
              assertBool ("expected 'Variable not in scope: " <> T.unpack name <> "' at " <> at <> "\n" <> err) (("Variable not in scope: " <> T.unpack name) `isInfixOf` err && at `isInfixOf` err)
          | (file, name, col, src) <- outOfScope
          , let at = file <> ".hpeg:3:" <> show (col :: Int)
          ]
            ++ [ skippedWithout "../peg-runtime/src" (T.unpack (T.strip (T.lines src !! 2)) <> " compiles") $ do
                   (ex, err) <- typecheck file src
                   assertEqual err ExitSuccess ex
               | (file, src) <- inScope
               ]
        )
    ]
  where
    -- The grammars of the errors of ADR 0082 fail the check, so they are
    -- generated with the name written as pegUnchecked, which no rule binds,
    -- and the name is put back in the module. The generator copies the code
    -- as written, so the module is the one of the grammar with the name.
    typecheckUnchecked file name src = do
      tmp <- getTemporaryDirectory
      let dir = tmp </> "peg-codegen-test"
          opts = Options {optSourceName = file <> ".hpeg", optOutputName = file <> ".hs", optDebugEntry = False, optExports = Nothing, optRecoverEntries = False, optJsonValues = False}
      createDirectoryIfMissing True dir
      case generateFromSource opts src of
        Left ds -> assertFailure (show ds) >> pure (ExitFailure 1, "")
        Right code -> do
          TIO.writeFile (dir </> file <> ".hs") (T.replace "pegUnchecked" name code)
          (ex, _, err) <- readProcessWithExitCode ghc ["-fno-code", "-i../peg-runtime/src", "-outputdir", dir </> "out", dir </> file <> ".hs"] ""
          pure (ex, err)
    outOfScope =
      [ ("Unchecked1", "y", 9, g "Unchecked1" "S :: Int\nS <- &{ pegUnchecked > 0 } y:N { y }")
      , ("Unchecked2", "y", 10, g "Unchecked2" "S :: Int\nS <- x:A(pegUnchecked) y:N { x }\nA(k :: Int) :: Int\nA <- 'a' { k }")
      , ("Unchecked3", "x", 10, g "Unchecked3" "S :: Int\nS <- x:A(pegUnchecked) N { x }\nA(k :: Int) :: Int\nA <- 'a' { k }")
      , ("Unchecked4", "y", 14, g "Unchecked4" "S :: Int\nS <- (y:N) { pegUnchecked }")
      , ("Unchecked5", "x", 26, g "Unchecked5" "S :: Int\nS <- x:N { x } / 'm' N { pegUnchecked }")
      , ("Unchecked6", "x", 14, g "Unchecked6" "S :: Int\nS <- (y:N &{ pegUnchecked > 0 })* x:N { x }")
      , ("Unchecked7", "y", 18, g "Unchecked7" "S :: Int\nS <- x:N (y:N &{ pegUnchecked > 0 })* { x }")
      , ("Unchecked8", "y", 21, g "Unchecked8" "S :: Int\nS <- x:N ys:(y:N &{ pegUnchecked > 0 })* { x + length ys }")
      ]
    inScope =
      [ ("Scoped1", g "Scoped1" "S :: Int\nS <- x:N (y:N &{ x > 0 })* { x }")
      , ("Scoped2", g "Scoped2" "%env Int\nS :: Int\nS <- A(1)\nA(k :: Int) :: Int\nA <- &{ _env > k && _col >= 0 } x:N y:N &{ x > k } { x + y + k }")
      , ("Scoped3", g "Scoped3" "S :: Int\nS <- x:N { x + length \"y\" + fromEnum 'y' -- y\n  + y' + length ys {- y {- y -} -} } / y:N { y }\n%{\ny' :: Int\ny' = 1\nys :: [Int]\nys = []\n}%")
      ]
    g name body = "%module " <> T.pack name <> "\n" <> body <> "\nN :: Int\nN <- [0-9] { 1 }\n"

-- ADR 0016 ---------------------------------------------------------------------

extensionTests :: TestTree
extensionTests =
  testGroup
    "%language (ADR 0016)"
    [ testCase "pragmas come before the module line, in order" $ do
        src <- TIO.readFile "test/fixtures/Extensions.hpeg"
        case generateFromSource (fixtureOptions "Extensions") src of
          Left ds -> assertFailure (show ds)
          Right gen -> do
            let ls = T.lines gen
                (before, _) = break (T.isPrefixOf "module ") ls
                pragmas = filter (T.isPrefixOf "{-# LANGUAGE") before
            pragmas
              @?= [ "{-# LANGUAGE " <> x <> " #-}"
                  | x <- ["OverloadedStrings", "OverloadedLists", "LambdaCase", "Strict", "StrictData", "NoImplicitPrelude"]
                  ]
            assertBool "no implicit Prelude import was added" (not (any (== "import Prelude") ls))
    , testCase "the same results as without extensions" $
        mapM_
          (\i -> (rendered (Extensions.parse i), rendered (Extensions.parseTerm i)) @?= (rendered (Arith.parse i), rendered (Arith.parseTerm i)))
          ["2*3+4", "10-3-2", "2^3^2", "2*(3+4)", "1+*2", "", "(1"]
    ]

-- ADR 0017 ---------------------------------------------------------------------

nomemoTests :: TestTree
nomemoTests =
  testGroup
    "%nomemo (ADR 0017)"
    [ testProperty "results and errors do not change" $
        forAll (listOf (elements "ab1 <,_>\"\\あう\n!")) $ \s ->
          let t = T.pack s in show (Misc.parse t) === show (NoMemo.parse t)
    , testCase "rules without memoisation leave no memo entries" $ do
        let (r, st) = NoMemo.peg'parseWith defaultConfig {cfgCount = True} "foo 1 <a1,_> bar"
        assertBool "parse failed" (either (const False) (const True) r)
        let byRule = M.filter (> 0) (statsEntriesByRule st)
        assertBool ("unexpected entries: " <> show byRule) (not (M.member "Spaces" byRule) && not (M.member "Key" byRule))
        assertBool "memoised rules still have entries" (M.member "Item" byRule)
    ]

-- ADR 0019 ---------------------------------------------------------------------

treeOf :: Text -> SyntaxNode
treeOf t = either (error . show) id (Syntax.parseSyntax t)

syntaxInputs :: [Text]
syntaxInputs =
  [ "1"
  , "1 + 2"
  , "1+2*3"
  , "1 + 2 * (3 # three\n - 4)"
  , "  1"
  , "(1"
  , "1 + # trailing"
  , "2 * 3 - 4 * 5 + 6"
  ]

syntaxTests :: TestTree
syntaxTests =
  testGroup
    "syntax trees (ADR 0019)"
    [ goldenVsString "debug display" "test/golden/Syntax.tree.golden" $
        pure . BL.fromStrict . TE.encodeUtf8 . T.concat $
          [ "# " <> t <> "\n" <> either (\e -> "error: " <> renderParseError e <> "\n") (debugTree Syntax.nameOfSyntaxKind) (Syntax.parseSyntax t)
          | t <- syntaxInputs
          ]
    , testCase "lossless: the text of the tree is the input" $
        mapM_ (\t -> fmap syntaxText (Syntax.parseSyntax t) @?= either Left (const (Right t)) (Syntax.parseSyntax t)) syntaxInputs
    , testProperty "lossless on generated expressions" $
        forAll genExpr $ \t -> fmap syntaxText (Syntax.parseSyntax t) === Right t
    , testCase "the typed and the tree entry points agree" $
        mapM_
          (\t -> (either (Left . renderParseError) (const (Right ())) (Syntax.parse t)) @?= either (Left . renderParseError) (const (Right ())) (Syntax.parseSyntax t))
          (syntaxInputs ++ ["", "+", "1 +", "1 2"])
    , testCase "%entry has a tree entry point" $
        fmap syntaxText (Syntax.parseSyntaxTerm "2 * 3") @?= Right "2 * 3"
    , testCase "memoisation does not change the tree" $
        mapM_
          ( \t ->
              fmap (debugTree Syntax.nameOfSyntaxKind) (fst (Syntax.peg'parseSyntaxWith defaultConfig {cfgMemo = False} t))
                @?= fmap (debugTree Syntax.nameOfSyntaxKind) (fst (Syntax.peg'parseSyntaxWith defaultConfig t))
          )
          syntaxInputs
    , testCase "typed accessors" $ do
        let root = treeOf "1 + 2 * 3"
        Just e <- pure (Syntax.castExprSyntax root)
        fmap (\(Syntax.ExprSyntax n) -> syntaxText n) (Syntax.exprL e) @?= Just "1"
        fmap (\(Syntax.TermSyntax n) -> syntaxText n) (Syntax.exprR e) @?= Just "2 * 3"
        map elementText (Syntax.exprOp e) @?= ["+"]
        Just (Syntax.TermSyntax t) <- pure (Syntax.exprR e)
        Just term <- pure (Syntax.castTermSyntax t)
        fmap (\(Syntax.FactorSyntax n) -> syntaxText n) (Syntax.termR term) @?= Just "3"
        Just (Syntax.FactorSyntax f) <- pure (Syntax.termR term)
        Just factor <- pure (Syntax.castFactorSyntax f)
        fmap tokenText (Syntax.factorN factor) @?= Just "3"
    , testCase "trivia are tokens of their own kind" $ do
        let root = treeOf "1 # c\n+ 2"
            kinds = [Syntax.nameOfSyntaxKind (tokenKind t) | t <- syntaxTokens root, Syntax.isTriviaSyntaxKind (tokenKind t)]
        kinds @?= ["Ws", "Comment", "Ws", "Ws"]
    , testCase "positions of nodes" $ do
        let root = treeOf "1 +\n2"
        syntaxPos root 4 @?= Pos 4 2 1
    ]
  where
    elementText (TokenElement t) = tokenText t
    elementText (NodeElement n) = syntaxText n

genExpr :: Gen Text
genExpr = T.pack <$> sized go
  where
    go n
      | n <= 1 = atom
      | otherwise =
          oneof
            [ atom
            , do a <- go (n `div` 2); o <- elements ["+", "-", "*"]; s1 <- sp; s2 <- sp; b <- go (n `div` 2); pure (a <> s1 <> o <> s2 <> b)
            , do s1 <- sp; s2 <- sp; a <- go (n `div` 2); pure ("(" <> s1 <> a <> s2 <> ")")
            ]
    atom = show <$> (choose (0, 999) :: Gen Int)
    sp = elements ["", " ", "  ", "\n", " # c\n", "\t"]

-- ADR 0021 ---------------------------------------------------------------------

errorRanges :: [SyntaxError] -> [(Maybe Text, (Int, Int))]
errorRanges = map (\e -> (syntaxErrorLabel e, syntaxErrorRange e))

errorNodes :: SyntaxNode -> [(Int, Int)]
errorNodes n = [syntaxRange n | syntaxKind n == errorKind] ++ concatMap errorNodes (syntaxChildren n)

-- Whether an input of the RecoverInsert fixture starts with a valid title.
validTitle :: Text -> Bool
validTitle t = case T.stripPrefix "%title " t of
  Just rest -> let (w, eol) = T.breakOn "\n" rest in not (T.null w) && T.all (`elem` ['a' .. 'z']) w && not (T.null eol)
  Nothing -> False

-- Inputs of the RecoverInsert fixture: mostly a title and items, with
-- characters deleted, duplicated or added here and there.
genRecoverInsert :: Gen Text
genRecoverInsert = do
  title <- T.pack <$> listOf1 (elements "abc")
  items <- listOf (T.pack <$> listOf (elements "- ab\n"))
  let doc = "%title " <> title <> "\n" <> T.intercalate "\n" items
  edits <- listOf ((,,) <$> choose (0, T.length doc) <*> elements [0, 1, 2 :: Int] <*> elements "%tile -ab\n")
  pure (foldr edit doc edits)
  where
    edit (i, k, c) t = case k of
      0 -> T.take i t <> T.drop (i + 1) t
      1 -> T.take (i + 1) t <> T.drop i t
      _ -> T.take i t <> T.singleton c <> T.drop i t

recoveryTests :: TestTree
recoveryTests =
  testGroup
    "recovery (ADR 0021)"
    [ testCase "a valid document parses the same way in both modes" $ do
        let doc = "a [b c] d\n\ne [f]"
            expected = [Recover.Para [Recover.Plain "a ", Recover.Command "b" [Recover.Plain " c"], Recover.Plain " d"], Recover.Para [Recover.Plain "e ", Recover.Command "f" []]]
        Recover.parse doc @?= Right expected
        Recover.parseRecover doc @?= (Just expected, [])
        let (tree, errs) = Recover.parseSyntaxRecover doc
        (syntaxText tree, errs, errorNodes tree) @?= (doc, [], [])
    , testCase "without recovery the parse fails with the label" $
        fmap parseErrorLabel (flipE (Recover.parse "ok\n\n] broken")) @?= Right (Just "block")
    , testCase "a broken block becomes an error node; its neighbours are intact" $ do
        let doc = "good one\n\n] broken [x\n\ngood two"
            (v, errs) = Recover.parseRecover doc
        v @?= Just [Recover.Para [Recover.Plain "good one"], Recover.ErrorBlock, Recover.Para [Recover.Plain "good two"]]
        errorRanges errs @?= [(Just "block", (10, 21))]
        let (tree, _) = Recover.parseSyntaxRecover doc
        syntaxText tree @?= doc
        errorNodes tree @?= [(10, 21)]
    , testCase "an unclosed command is closed at the end of its paragraph" $ do
        let doc = "see [b unclosed\n\nnext"
            (v, errs) = Recover.parseRecover doc
        v @?= Just [Recover.Para [Recover.Plain "see ", Recover.Command "b" [Recover.Plain " unclosed"]], Recover.Para [Recover.Plain "next"]]
        errorRanges errs @?= [(Just "close", (15, 15))]
        let (tree, _) = Recover.parseSyntaxRecover doc
        errorNodes tree @?= [(15, 15)]
    , testCase "a missing command name is inserted" $ do
        let (v, errs) = Recover.parseRecover "x [ y]"
        v @?= Just [Recover.Para [Recover.Plain "x ", Recover.Command "?" [Recover.Plain " y"]]]
        errorRanges errs @?= [(Just "name", (3, 3))]
    , testProperty "every input gives a lossless tree" $
        forAll (T.pack <$> listOf (elements "ab []\n\nx\x3042")) $ \t ->
          let (tree, errs) = Recover.parseSyntaxRecover t
           in syntaxText tree === t .&&. all (\e -> fst (syntaxErrorRange e) <= snd (syntaxErrorRange e)) errs
    , testProperty "memoisation does not change recovered trees and errors" $
        forAll (T.pack <$> listOf (elements "ab []\n\n")) $ \t ->
          let run cfg = let (tree, errs, _) = Recover.peg'parseSyntaxRecoverWith cfg t in (debugTree Recover.nameOfSyntaxKind tree, errs)
           in run defaultConfig {cfgMemo = False} === run defaultConfig
    , testCase "a valid input never reports errors in recovery mode" $
        mapM_ (\t -> snd (Recover.parseRecover t) @?= []) ["x", "x\n\ny", "[a]", "[a [b c] d]\n"]
    ]

-- ADR 0089: the display names of rules and the messages of labels, in a
-- grammar and its version with %syntax.
expectTests :: TestTree
expectTests =
  testGroup
    "display names and messages (ADR 0089)"
    ( [ testGroup
          variant
          [ testCase "the errors of the tables of ADR 0089" $
              [(t, either renderParseError (const "ok") (parse t)) | t <- map fst table] @?= table
          , testCase "a label with a message has its label and its message" $
              fmap (\e -> (parseErrorLabel e, parseErrorMessage e)) (flipE (parse "(1+2")) @?= Right (Just "close", Just "missing ')'")
          , testCase "a recovered error has the message" $
              map renderSyntaxError (recovered "(1+2") @?= ["1:5: missing ')'"]
          , testCase "a display name and a message with quotes, backslashes and \\u{...}" $ do
              either renderParseError (const "ok") (parseOdd "x") @?= "1:1: expected a \"quoted\" \\ name \x3042"
              either renderParseError (const "ok") (parseOdd "o") @?= "1:2: x\" ++ undefined ++ \"y # z"
          ]
      | (variant, parse, parseOdd, recovered) <-
          [ ("typed", Expect.parse, Expect.parseOdd, snd . Expect.parseRecover)
          , ("%syntax", ExpectSyntax.parse, ExpectSyntax.parseOdd, snd . ExpectSyntax.parseSyntaxRecover)
          ]
      ]
        ++ [ testCase "memoisation does not change the errors" $
              mapM_ (\t -> fst (Expect.peg'parseWith defaultConfig {cfgMemo = False} t) @?= fst (Expect.peg'parseWith defaultConfig t)) (map fst table)
           ]
    )
  where
    table :: [(Text, Text)]
    table =
      [ ("1+", "1:3: expected expression")
      , ("x", "1:1: expected expression")
      , ("(x", "1:2: expected expression")
      , ("1+2x", "1:4: expected [0-9] or end of input")
      , ("(1+2", "1:5: missing ')'")
      , ("1+(2", "1:5: missing ')'")
      ]

-- | A test of files outside this package, which a source archive does not
-- have: without them it passes and reports that it was skipped, so that
-- the run says how many were (ADR 0046).
skippedWithout :: FilePath -> TestName -> Assertion -> TestTree
skippedWithout file name act = testCaseInfo name $ do
  exists <- doesPathExist file
  if exists then "" <$ act else pure ("skipped: " <> file <> " is not in a source archive")

-- The example of the README, in English and in Japanese (ADR 0045): the
-- grammar and the program, put at the paths their markers name, generate,
-- compile and run as the README says.
adr0149Tests :: TestTree
adr0149Tests =
  testGroup
    "ADR 0149"
    [ testCase "ADR 0149 I1: auto-nomemo and sliding chunk table preserve parse, recovery, and green tree" $ do
        let src =
              T.unlines
                [ "%module Adr0149Test"
                , "S <- Ws Pair (Ws ',' Ws Pair)* Ws !."
                , "Pair <- Hex ':' Hex"
                , "Hex <- [0-9a-fA-F]"
                , "Ws <- [ \\t]*"
                ]
        ip <- either (assertFailure . show) pure (prepare src)
        let inp = T.intercalate "," (replicate 25 "a:1") -- crosses 32B/64B chunk boundaries
            (rMemo, _) = interpretWith defaultConfig ip Nothing inp
            (rNoMemo, _) = interpretWith defaultConfig {cfgMemo = False} ip Nothing inp
        fmap (const ()) rMemo @?= Right ()
        fmap (const ()) rNoMemo @?= Right ()
        let (rEmpty, _) = interpretWith defaultConfig ip Nothing ""
        either (const True) (const False) rEmpty @?= True
    , testCase "ADR 0149 I2: interpreter and codegen agree on ruleMemoisation and stats" $ do
        let src =
              T.unlines
                [ "%module Adr0149Memo"
                , "S <- Ws Pair* Ws !."
                , "Pair <- '(' Pair ')' / Hex ':' Hex"
                , "Hex <- [0-9a-fA-F]"
                , "Ws <- [ \\t]*"
                ]
        g0 <- either (assertFailure . show) pure (parseGrammar src)
        g <- either (assertFailure . show) pure (expandTemplates g0)
        an <- either (assertFailure . show) pure (Check.check g)
        let byName = M.fromList [(ruleName r, (Check.isLeafRule g an r, Check.ruleMemoisation g an r)) | r <- grammarRules g]
        M.lookup "Hex" byName @?= Just (True, Check.NotMemoised)
        M.lookup "Ws" byName @?= Just (True, Check.NotMemoised)
        M.lookup "Pair" byName @?= Just (False, Check.Memoised)
        M.lookup "S" byName @?= Just (False, Check.Memoised)
        code <- either (assertFailure . show) pure (generateFromSource defaultOptions src)
        assertBool "Hex uses nomemo in generated code" ("PegRt.nomemo \"Hex\"" `T.isInfixOf` code)
        assertBool "Ws uses nomemo in generated code" ("PegRt.nomemo \"Ws\"" `T.isInfixOf` code)
        assertBool "Pair uses memo in generated code" ("PegRt.memo " `T.isInfixOf` code)
    ]

readmeTests :: TestTree
readmeTests =
  testGroup
    "the example of the README (ADR 0045)"
    [ skippedWithout ("../.." </> readme) ("the example of " <> readme <> " compiles and runs") (runExample readme)
    | readme <- ["README.md", "README.ja.md"]
    ]
  where
    runExample readme = do
      text <- TIO.readFile ("../.." </> readme)
      let blocks = readmeExamples text
      map fst blocks @?= ["grammar/Calc.hpeg", "src/Main.hs"]
      tmp <- getTemporaryDirectory
      let dir = tmp </> "peg-codegen-readme" </> readme
      mapM_ (\(path, body) -> createDirectoryIfMissing True (takeDirectory (dir </> path)) >> TIO.writeFile (dir </> path) body) blocks
      grammar <- TIO.readFile (dir </> "grammar/Calc.hpeg")
      let opts = Options {optSourceName = "grammar/Calc.hpeg", optOutputName = "src/Calc/Parser.hs", optDebugEntry = False, optExports = Nothing, optRecoverEntries = False, optJsonValues = False}
      case generateFromSource opts grammar of
        Left ds -> assertFailure (show ds)
        Right code -> createDirectoryIfMissing True (dir </> "src/Calc") >> TIO.writeFile (dir </> "src/Calc/Parser.hs") code
      (built, _, err) <-
        readProcessWithExitCode ghc ["-v0", "-i../peg-runtime/src", "-i" <> (dir </> "src"), "-outputdir", dir </> "out", "-o", dir </> "calc", dir </> "src/Main.hs"] ""
      assertEqual err ExitSuccess built
      (_, out, _) <- readProcessWithExitCode (dir </> "calc") [] "1 + 2 * (3 + 4)\n"
      out @?= "Add (Num 1) (Mul (Num 2) (Add (Num 3) (Num 4)))\n"
      assertBool "the README shows the output" (T.pack (init out) `T.isInfixOf` text)
      (_, out', _) <- readProcessWithExitCode (dir </> "calc") [] "1 +\n"
      out' @?= "1:4: expected ' ', '(' or [0-9]\n"
      assertBool "the README shows the error" (T.pack (init out') `T.isInfixOf` text)

-- The code blocks of a README after a marker @<!-- readme-example: PATH -->@,
-- with their paths.
readmeExamples :: Text -> [(FilePath, Text)]
readmeExamples = go . T.lines
  where
    go ls = case break (T.isPrefixOf "<!-- readme-example: ") ls of
      (_, []) -> []
      (_, marker : rest) ->
        let path = T.unpack (T.strip (T.dropEnd 3 (T.drop (T.length "<!-- readme-example: ") marker)))
            body = takeWhile (/= "```") (drop 1 rest)
         in (path, T.unlines body) : go (drop (length body + 2) rest)
