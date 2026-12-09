{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NumericUnderscores #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The fuzzing of grammar loading and of the interpreter (ADR 0121).
--
-- Three properties are checked on generated cases, after the cases of
-- @test/fuzz/regressions@:
--
-- * I1: loading any grammar text of 4096 bytes or less ends within the
--   limits without an exception, and its errors are not empty.
-- * I2: parsing any input of 4096 bytes or less with a grammar that loads
--   ends within the limits without an exception.
-- * I3: the interpreter agrees with the generated parsers of the
--   differential grammars on random inputs.
--
-- It also checks that memoising repetitions does not change the results of
-- the interpreter and of the generated parsers (ADR 0122 I1), and the case
-- of ADR 0122 among the regressions.
--
-- The limits are 5 seconds and 4,000,000,000 bytes of allocation for each
-- case. A pull request runs 2,000 cases of each property with a fixed seed
-- (@ci.yml@); the nightly run runs 100,000 with a new seed
-- (@nightly-fuzz.yml@).
module Main (main) where

import AgreementCheck (Entry, agree, differential, literalChars, prepare)
import Control.Exception (IOException, SomeException, evaluate, finally, try)
import Control.Monad (filterM, foldM, forM, forM_)
import qualified Data.ByteString as BS
import Data.Functor ((<&>))
import Data.Int (Int64)
import Data.List (sort)
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import Differential (differentialEntries, differentialGrammar)
import GHC.Conc (disableAllocationLimit, enableAllocationLimit, setAllocationCounter)
import Peg.Grammar.Interpret (Interpreter, interpretValueRecover, interpreterKindName)
import Peg.Lsp.Interpret (Predicates (..), interpreted)
import Peg.Lsp.Json (Value (Array), renderJson)
import Peg.Runtime.Internal (Config (..), defaultConfig)
import qualified Peg.Runtime.Json as RJ
import Repetitions (Boundary (..), bindingResults, boundaries, differentialResults, generatedResults, interpreterOf, interpreterResults)
import System.Directory (doesDirectoryExist, doesFileExist, listDirectory)
import System.FilePath (replaceExtension, takeExtension, (</>))
import System.Timeout (timeout)
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck

main :: IO ()
main = do
  seeds <- loadSeeds
  regressions <- regressionCases
  defaultMain $
    testGroup
      "fuzzing of grammar loading and the interpreter (ADR 0121)"
      [ testCase "ADR 0121 A1: the regressions pass" (mapM_ checkRegression regressions)
      , testCase "ADR 0122 A1: the regression of a repetition in a negative lookahead passes" $
          case [r | r@(n, _, _) <- regressions, n == "adr0122_repetition_in_negative_lookahead.grammar"] of
            [r] -> checkRegression r
            rs -> assertFailure ("the regression is not among the cases: " <> show (length rs))
      , testCase "the seeds of the mutations are read" $ do
          assertBool "no grammars" (length (seedGrammars seeds) > 40)
          [g | (g, xs) <- seedInputs seeds, null xs] @?= []
      , testCase "ADR 0123 I5: a directory of the inputs of the seeds that is not there fails with the command that fetches it" $ do
          let gone s
                | sourceLanguage s == "lua" = s {sourceDirectory = "conformance/data/no-such-directory"}
                | otherwise = s
          r <- try (seedInputsUnder repositoryRoot (map gone inputSeedSources)) :: IO (Either IOException [(FilePath, [Text])])
          case r of
            Right _ -> assertFailure "the seeds were read without the directory of Lua"
            Left e -> do
              let message = show e
              assertBool message ("scripts/fetch-conformance.sh lua" `T.isInfixOf` T.pack message)
              assertBool message (not ("scripts/fetch-conformance.sh json" `T.isInfixOf` T.pack message))
      , testGroup
          "ADR 0121 I1: grammar loading ends within the limits without an exception on any text"
          (loadingCases ++ [testProperty "random grammars" (propLoading seeds)])
      , testGroup
          "ADR 0121 I2: the interpreter ends within the limits without an exception on any input"
          (parsingCases ++ [testProperty "random grammars and inputs" (propParsing seeds)])
      , testProperty "ADR 0121 I3: the interpreter agrees with the generated parsers of the differential grammars on random inputs" propAgreement
      , adjustOption (\(QuickCheckTests n) -> QuickCheckTests (min n 2000)) $
          testGroup
            "ADR 0122 I1: memoising repetitions does not change the result"
            [ testCase "the grammars of the table of the boundaries" boundaryCases
            , testProperty "the interpreter on random grammars and inputs of 64 characters or less" (propMemoInterpreter seeds)
            , testProperty "the generated parsers of the fixtures on random inputs of 64 characters or less" propMemoGenerated
            ]
      ]

-- The limits of one case ------------------------------------------------------------

-- | The time limit of one case, in microseconds.
timeLimit :: Int
timeLimit = 5_000_000

-- | The allocation limit of one case, in bytes.
allocationLimit :: Int64
allocationLimit = 4_000_000_000

-- | Run the check of one case within the limits, as @bounded@ of
-- @Agreement@: a case that goes beyond them, or throws an exception, is
-- a failure with its reason. The allocation limit is that of the thread
-- that runs the case, so that the case that went beyond it is the one
-- reported, though the cases run in parallel.
withinLimits :: IO (Either String a) -> IO (Either String a)
withinLimits act = do
  r <- try $ timeout timeLimit $ do
    setAllocationCounter allocationLimit
    enableAllocationLimit
    act `finally` disableAllocationLimit
  pure $ case r of
    Left e -> Left ("an exception: " <> show (e :: SomeException))
    Right Nothing -> Left ("did not end in " <> show (timeLimit `div` 1_000_000) <> " seconds")
    Right (Just x) -> x

-- | I1 for one grammar text and one value of the predicates: the
-- diagnostics of the grammar, or its interpreter, evaluated as the wasm
-- reactor and libpeghs do, as JSON.
load :: Predicates -> Text -> IO (Either String (Either [Value] Interpreter))
load p t = withinLimits $ evaluate (interpreted p [] t Nothing) >>= \case
  Left [] -> pure (Left "the grammar was rejected without diagnostics")
  Left ds -> Right (Left ds) <$ evaluate (T.length (renderJson (Array ds)))
  Right (ws, ip) -> do
    _ <- evaluate (T.length (renderJson (Array ws)))
    Right (Right ip) <$ evaluate ip

-- | I2 for one interpreter and one input: the result of the parse as the
-- JSON that libpeghs writes, evaluated to the leaves of the tree.
parse :: Interpreter -> Text -> IO (Either String ())
parse ip x = withinLimits $ do
  let (tree, errs, ast) = interpretValueRecover ip Nothing x
  Right () <$ evaluate (T.length (RJ.renderJson (RJ.parseResultJson (interpreterKindName ip) tree errs ast)))

predicates :: [Predicates]
predicates = [RejectPredicates, IgnorePredicates]

-- | A failure with its reason, or a success.
verdict :: Either String a -> Property
verdict = either (`counterexample` False) (const (property True))

-- The regressions ---------------------------------------------------------------------

-- | The directory of the cases that the fuzzing found (ADR 0121): a
-- grammar @<name>.grammar@ and, for I2, an input @<name>.input@.
regressionDir :: FilePath
regressionDir = "test/fuzz/regressions"

-- | The regressions: the name, the grammar and the input, if any.
regressionCases :: IO [(FilePath, Text, Maybe Text)]
regressionCases = do
  exists <- doesDirectoryExist regressionDir
  names <- if exists then sort . filter ((== ".grammar") . takeExtension) <$> listDirectory regressionDir else pure []
  forM names $ \n -> do
    g <- readText (regressionDir </> n)
    let i = regressionDir </> replaceExtension n "input"
    hasInput <- doesFileExist i
    x <- if hasInput then Just <$> readText i else pure Nothing
    pure (n, g, x)

checkRegression :: (FilePath, Text, Maybe Text) -> Assertion
checkRegression (n, g, x) = forM_ predicates $ \p -> do
  let at = n <> " (" <> show p <> "): "
  load p g >>= \case
    Left m -> assertFailure (at <> m)
    Right (Right ip) | Just input <- x -> parse ip input >>= either (assertFailure . (at <>)) pure
    Right _ -> pure ()

-- I1 ----------------------------------------------------------------------------------

-- | The rows of I1 of the table of the boundaries of ADR 0121.
loadingCases :: [TestTree]
loadingCases =
  [ rejected "the empty text" ""
  , rejected "a grammar without %module" "S <- 'a'\n"
  , accepted "%module M and S <- 'a'" "%module M\nS <- 'a'\n"
  , accepted "a nesting of 256 levels" (nested 256)
  , testCase "a nesting of 257 levels" $ forM_ predicates $ \p ->
      load p (nested 257) >>= \case
        Right (Left ds) -> assertBool (show ds) ("the expression nests deeper than 256" `T.isInfixOf` renderJson (Array ds))
        r -> assertFailure (show p <> ": " <> either id (const "loaded") r)
  , rejected "a grammar with %import and no library" "%module M\n%import lib/Lib.hpeg\nS <- 'a'\n"
  ]
  where
    nested n = "%module M\nS <- " <> T.replicate n "(" <> "'a'" <> T.replicate n ")" <> "\n"
    rejected name t = testCase name $ forM_ predicates $ \p ->
      load p t >>= \case
        Right (Left _) -> pure ()
        r -> assertFailure (show p <> ": " <> either id (const "loaded") r)
    accepted name t = testCase name $ forM_ predicates $ \p ->
      load p t >>= \case
        Right (Right _) -> pure ()
        Right (Left ds) -> assertFailure (show p <> ": " <> show ds)
        Left m -> assertFailure (show p <> ": " <> m)

propLoading :: Seeds -> Property
propLoading seeds = forAllShrinkShow (genGrammarCase seeds) shrinkGrammarCase showGrammarCase $ \c ->
  ioProperty $ do
    rs <- forM predicates $ \p -> either (Left . ((show p <> ": ") <>)) Right <$> load p (caseGrammar c)
    pure (verdict (sequence rs))

-- I2 ----------------------------------------------------------------------------------

-- | The rows of I2 of the table of the boundaries of ADR 0121.
parsingCases :: [TestTree]
parsingCases =
  [ parsed "the empty input" ""
  , parsed "an input of exactly 4096 bytes of UTF-8" (T.replicate 1024 "a" <> T.replicate 1024 "\12354")
  , parsed "an input of any Unicode characters but surrogates" (T.pack ['\0', '\t', '\r', '\n', '\DEL', '\x80', '\x7FF', '\x800', '\xD7FF', '\xE000', '\xFEFF', '\xFFFD', '\xFFFF', '\x10000', '\x1F600', '\x10FFFF'])
  ]
  where
    grammars = ["%module M\nS <- 'a'\n", "%module M\nS <- ('a' / [b-z] / .)*\n"]
    parsed name x = testCase name $ forM_ grammars $ \g ->
      load RejectPredicates g >>= \case
        Right (Right ip) -> parse ip x >>= either assertFailure pure
        r -> assertFailure (T.unpack g <> ": " <> either id (const "rejected") r)

propParsing :: Seeds -> Property
propParsing seeds =
  forAllShrinkShow ((,) <$> elements predicates <*> genGrammarCase seeds) (\(p, c) -> (,) p <$> shrinkGrammarCase c) (\(p, c) -> show p <> "\n" <> showGrammarCase c) $ \(p, c) ->
    ioProperty $
      load p (caseGrammar c) <&> \case
        Left m -> counterexample ("loading: " <> m) False
        Right (Left _) -> discard
        Right (Right ip) ->
          forAllShrinkShow (genInput (caseGrammar c) (caseInputs c)) shrinkText (("input: " <>) . show) $ \x ->
            ioProperty (verdict <$> parse ip x)

-- I3 ----------------------------------------------------------------------------------

-- | The interpreter of the differential grammars (ADR 0090).
differentialInterpreter :: Interpreter
differentialInterpreter = either (error . ("the differential grammars are rejected: " <>) . show) id (prepare differentialGrammar)

propAgreement :: Property
propAgreement =
  forAllShrinkShow genAgreementCase (\(i, x) -> (,) i <$> shrinkText x) (\(i, x) -> "entry: " <> T.unpack (differentialEntries !! i) <> "\ninput: " <> show x) $ \(i, x) ->
    ioProperty (verdict <$> withinLimits (Right () <$ agree differentialInterpreter [x] (differential !! i :: Entry)))

-- | An entry of the differential grammars and an input of a, b and c, with
-- any other character for one in ten, of length 64 or less.
genAgreementCase :: Gen (Int, Text)
genAgreementCase = do
  i <- choose (0, length differential - 1)
  n <- choose (0, 64)
  x <- vectorOf n (frequency [(9, elements "abc"), (1, genAnyChar)])
  pure (i, T.pack x)

-- ADR 0122 I1 -------------------------------------------------------------------------

memoOn :: Config
memoOn = defaultConfig

memoOff :: Config
memoOff = defaultConfig {cfgMemo = False}

-- | The results of the evaluators with memoisation and without, each
-- within the limits: 'discard' when the evaluation without memoisation
-- goes beyond them, which turns off the memoisation of rules too and may
-- take exponential time.
sameResults :: (Config -> String) -> IO Property
sameResults results = do
  on <- withinLimits (Right <$> evaluate (forceString (results memoOn)))
  off <- withinLimits (Right <$> evaluate (forceString (results memoOff)))
  pure $ case (on, off) of
    (_, Left _) -> discard
    (Left m, _) -> counterexample ("with memoisation: " <> m) False
    (Right a, Right b) -> counterexample ("with memoisation:\n" <> a <> "\nwithout:\n" <> b) (a == b)
  where
    forceString x = length x `seq` x

boundaryCases :: Assertion
boundaryCases = do
  -- The long inputs of the table are for I2: without memoisation, the
  -- repetition grammar takes exponential time on them.
  forM_ boundaries $ \b -> forM_ (filter ((<= 16) . T.length) (boundaryInputs b)) $ \x -> do
    let ip = interpreterOf b
    interpreterResults ip memoOff x @?= interpreterResults ip memoOn x
    let input = T.cons (boundaryChoice b) x
    generatedResults memoOff input @?= generatedResults memoOn input
  -- The repetition whose predicate refers to the binding x (ADR 0122).
  forM_ ["12ab", "61ab", "1a", "99zz", "123"] $ \x ->
    bindingResults memoOff x @?= bindingResults memoOn x
  bindingResults memoOn "12ab" @?= show (Right "" :: Either () Text)

propMemoInterpreter :: Seeds -> Property
propMemoInterpreter seeds =
  forAllShrinkShow ((,) <$> elements predicates <*> genGrammarCase seeds) (\(p, c) -> (,) p <$> shrinkGrammarCase c) (\(p, c) -> show p <> "\n" <> showGrammarCase c) $ \(p, c) ->
    ioProperty $
      load p (caseGrammar c) <&> \case
        Left m -> counterexample ("loading: " <> m) False
        Right (Left _) -> discard
        Right (Right ip) ->
          forAllShrinkShow (T.take 64 <$> genInput (caseGrammar c) (caseInputs c)) shrinkText (("input: " <>) . show) $ \x ->
            ioProperty (sameResults (\cfg -> interpreterResults ip cfg x))

-- | An input of one of the generated fixtures of ADR 0122 and of the
-- start rule of the fixture of random grammars.
propMemoGenerated :: Property
propMemoGenerated =
  forAllShrinkShow genCase (\(k, x) -> (,) k <$> shrinkText x) (\(k, x) -> "fixture: " <> show k <> "\ninput: " <> show x) $ \(k, x) ->
    ioProperty (sameResults (\cfg -> (fixtures !! k) cfg x))
  where
    fixtures = [generatedResults, bindingResults, differentialResults]
    genCase = do
      k <- choose (0, length fixtures - 1)
      n <- choose (0, 64)
      let chars = ["0123456789abcx", "0123456789abcxyz", "abc"] !! k
      x <- vectorOf n (frequency [(9, elements chars), (1, genAnyChar)])
      pure (k, T.pack x)

-- The seeds ---------------------------------------------------------------------------

-- | The grammars of the repository by path, and the inputs of those of the
-- conformance tests.
data Seeds = Seeds
  { seedGrammars :: [(FilePath, Text)]
  , seedInputs :: [(FilePath, [Text])]
  }

-- | The root of the repository, from the directory of the package, where
-- the tests run.
repositoryRoot :: FilePath
repositoryRoot = "../.."

-- | A grammar whose inputs are seeds: the language of
-- @scripts/fetch-conformance.sh@ that fetches the inputs, the grammar, the
-- directory of the inputs, and the inputs under that directory.
data SeedSource = SeedSource
  { sourceLanguage :: String
  , sourceGrammar :: FilePath
  , sourceDirectory :: FilePath
  , sourceFiles :: FilePath -> IO [FilePath]
  }

-- | The grammars whose inputs are seeds. The inputs are fetched, not
-- committed (ADR 0123).
inputSeedSources :: [SeedSource]
inputSeedSources =
  [ SeedSource "json" "conformance/json/Json.hpeg" "conformance/data/json" (\d -> filesUnder d True ".json")
  , SeedSource "lua" "conformance/lua/Lua.hpeg" "conformance/data/lua" (\d -> filesUnder d True ".lua")
  , SeedSource "toml" "conformance/toml/Toml.hpeg" "conformance/data/toml" tomlSeedFiles
  ]

-- | The @.toml@ files that @tests/files-toml-1.1.0@ lists, in the order of
-- their paths. The archive also has the files of TOML 1.0.0 alone, which
-- are not seeds (ADR 0123).
tomlSeedFiles :: FilePath -> IO [FilePath]
tomlSeedFiles dir = do
  let tests = dir </> "tests"
  listed <- map T.unpack . T.lines <$> readText (tests </> "files-toml-1.1.0")
  let seeds = [tests </> f | f <- listed, takeExtension f == ".toml"]
  filter (`elem` seeds) <$> filesUnder tests True ".toml"

-- | The inputs of the seed sources under a root, by the path of their
-- grammar. A directory of inputs that is not there fails with the
-- commands that fetch it (ADR 0123 I5).
seedInputsUnder :: FilePath -> [SeedSource] -> IO [(FilePath, [Text])]
seedInputsUnder root sources = do
  missing <- filterM (fmap not . doesDirectoryExist . (root </>) . sourceDirectory) sources
  case missing of
    [] -> forM sources $ \s -> do
      files <- sourceFiles s (root </> sourceDirectory s)
      (,) (root </> sourceGrammar s) <$> mapM readText files
    _ ->
      ioError . userError . unlines $
        "the inputs of the seeds are not there; fetch them first:"
          : ["  scripts/fetch-conformance.sh " <> sourceLanguage s <> "  (" <> sourceDirectory s <> ")" | s <- missing]

-- | The seeds: @packages/*/test/fixtures/*.hpeg@ and
-- @conformance/**/*.hpeg@, and the inputs of the table. Grammars that are
-- not there, as in a source tarball, are left out; the inputs must be
-- there.
loadSeeds :: IO Seeds
loadSeeds = do
  let packagesDir = repositoryRoot </> "packages"
  hasPackages <- doesDirectoryExist packagesDir
  packages <- if hasPackages then sort <$> listDirectory packagesDir else pure []
  fixtures <- concat <$> forM packages (\p -> filesUnder (packagesDir </> p </> "test" </> "fixtures") False ".hpeg")
  conformance <- filesUnder (repositoryRoot </> "conformance") True ".hpeg"
  grammars <- forM (fixtures ++ conformance) (\f -> (,) f <$> readText f)
  inputs <- seedInputsUnder repositoryRoot inputSeedSources
  pure (Seeds grammars inputs)

-- | The files with the extension in a directory, and in its
-- subdirectories when the flag is set, in order of their paths.
filesUnder :: FilePath -> Bool -> String -> IO [FilePath]
filesUnder dir deep ext = do
  exists <- doesDirectoryExist dir
  if not exists
    then pure []
    else do
      names <- sort <$> listDirectory dir
      concat <$> forM names (\n -> do
        let path = dir </> n
        isDir <- doesDirectoryExist path
        pure' isDir path)
  where
    pure' isDir path
      | isDir = if deep then filesUnder path deep ext else pure []
      | otherwise = pure [path | takeExtension path == ext]

readText :: FilePath -> IO Text
readText f = TE.decodeUtf8Lenient <$> BS.readFile f

-- The grammars ------------------------------------------------------------------------

-- | A grammar text and the seeds of its inputs: those of the grammar of the
-- seed that it was made from, if it has any.
data GrammarCase = GrammarCase
  { caseGrammar :: Text
  , caseInputs :: [Text]
  }

showGrammarCase :: GrammarCase -> String
showGrammarCase c = "grammar: " <> show (caseGrammar c)

shrinkGrammarCase :: GrammarCase -> [GrammarCase]
shrinkGrammarCase c = [c {caseGrammar = t} | t <- shrinkText (caseGrammar c)]

-- | Shrink a text by removing parts of it, the larger first.
shrinkText :: Text -> [Text]
shrinkText = map T.pack . shrinkList (const []) . T.unpack

-- | A grammar text from one of the three generators, in equal parts.
genGrammarCase :: Seeds -> Gen GrammarCase
genGrammarCase seeds = oneof [plain <$> genRandomGrammar, genMutatedGrammar seeds, plain <$> genNestedGrammar]
  where
    plain t = GrammarCase t []

-- | The characters of the notation of grammars.
grammarChars :: [Char]
grammarChars = ['a' .. 'z'] ++ ['A' .. 'Z'] ++ ['0' .. '9'] ++ " \t\n<-/*+?&!()'\"[]{}%#:@^~.=$,"

-- | A random text of the characters of the notation, with the line
-- @%module M@ first in half of the cases.
genRandomGrammar :: Gen Text
genRandomGrammar = do
  n <- genLength
  body <- vectorOf n (elements grammarChars)
  header <- elements ["", "%module M\n"]
  pure (truncateUtf8 (header <> T.pack body))

-- | A grammar of the repository with one to three mutations.
genMutatedGrammar :: Seeds -> Gen GrammarCase
genMutatedGrammar seeds = case seedGrammars seeds of
  [] -> (`GrammarCase` []) <$> genRandomGrammar
  grammars -> do
    (path, t) <- elements grammars
    t' <- mutate (elements grammarChars) (map snd grammars) t
    pure (GrammarCase (truncateUtf8 t') (concat [xs | (g, xs) <- seedInputs seeds, g == path]))

-- | A grammar with one nesting of 0 to 300 levels of groups and of prefix
-- and postfix operators, in the form of the random grammars of the tests
-- of labels (@genGrammar@ of peg-grammar). Repetitions are not put around
-- expressions that can match the empty string, which @check@ rejects at
-- any depth.
genNestedGrammar :: Gen Text
genNestedGrammar = do
  d <- choose (0, 300 :: Int)
  start <- elements ["'a'", "'b'", "'c'", "[ab]", "."]
  (nest, _, _) <- foldM (\e _ -> nestStep e) (start, Primary, False) [1 .. d]
  n <- choose (1, 3)
  bodies <- vectorOf n (genAlts n 3)
  let reach = if n > 1 then " / 'c' " <> T.unwords (take (n - 1) ["A", "B"]) <> " { () }" else ""
      rules =
        concat
          [ [name <> " :: ()", name <> " <- " <> (if name == "S" then nest <> " { () } / " else "") <> b <> (if name == "S" then reach else "")]
          | (name, b) <- zip ["S", "A", "B"] bodies
          ]
  pure (truncateUtf8 ("%module M\n" <> T.unlines rules))

-- | The outermost construct of an expression of a nesting.
data Shape = Primary | Prefixed | Postfixed
  deriving (Eq)

-- | One level more around an expression, with whether it can match the
-- empty string. A postfix operator is not put after a prefix one, which it
-- would bind tighter than.
nestStep :: (Text, Shape, Bool) -> Gen (Text, Shape, Bool)
nestStep (e, shape, nullable) =
  oneof $
    [ pure ("(" <> e <> ")", Primary, nullable)
    , pure ("&" <> e, Prefixed, True)
    , pure ("!" <> e, Prefixed, True)
    , pure ("$" <> e, Prefixed, nullable)
    ]
      ++ (if shape == Prefixed then [] else pure (e <> "?", Postfixed, True) : repetitions)
  where
    repetitions = if nullable then [] else [pure (e <> "*", Postfixed, True), pure (e <> "+", Postfixed, False)]

-- The alternatives, sequences and expressions of @genGrammar@ of the tests
-- of labels of peg-grammar, for the rules S, A and B.
genAlts :: Int -> Int -> Gen Text
genAlts n d = do
  k <- choose (1, 3)
  alts <- vectorOf k (genSeq n d)
  pure (T.intercalate " / " [a <> " { () }" | a <- alts])

genSeq :: Int -> Int -> Gen Text
genSeq n d = do
  k <- choose (1, 3)
  T.unwords <$> vectorOf k (genExpr n d)

genExpr :: Int -> Int -> Gen Text
genExpr n d
  | d <= 0 = atom
  | otherwise =
      frequency
        [ (4, atom)
        , (1, (\x -> "(" <> x <> ")*") <$> genSeq n (d - 1))
        , (1, (\x -> "(" <> x <> ")?") <$> genSeq n (d - 1))
        , (1, (\x -> "(" <> x <> ")+") <$> genSeq n (d - 1))
        , (1, (\x -> "!(" <> x <> ")") <$> genSeq n (d - 1))
        , (1, (\x -> "&(" <> x <> ")") <$> genSeq n (d - 1))
        , (2, (\x y -> "(" <> x <> " / " <> y <> ")") <$> genSeq n (d - 1) <*> genSeq n (d - 1))
        , (3, (\x -> "(" <> x <> " ^l)") <$> genSeq n (d - 1))
        ]
  where
    atom =
      frequency
        [ (4, elements ["'a'", "'b'", "'c'"])
        , (1, elements ["[ab]", ".", "!."])
        , (2, elements (take n ["S", "A", "B"]))
        ]

-- The inputs --------------------------------------------------------------------------

-- | An input for a grammar: of the characters of its literals and classes,
-- with any other character for one in ten, or, for a grammar made from one
-- with inputs, one of them with one to three mutations.
genInput :: Text -> [Text] -> Gen Text
genInput grammar inputs = truncateUtf8 <$> case inputs of
  [] -> ofGrammar
  _ -> oneof [ofGrammar, elements inputs >>= mutate genAnyChar inputs]
  where
    cs = literalChars grammar
    ofGrammar = do
      n <- genLength
      T.pack <$> vectorOf n (if null cs then genAnyChar else frequency [(9, elements cs), (1, genAnyChar)])

-- | Any Unicode character but the surrogates.
genAnyChar :: Gen Char
genAnyChar = oneof [choose ('\0', '\xD7FF'), choose ('\xE000', '\x10FFFF')]

-- The mutations and the size ----------------------------------------------------------

-- | One to three mutations of a text: the removal of a range, the
-- duplication of a range, the insertion of a range of another text, and
-- the replacement of a character with one of the generator.
mutate :: Gen Char -> [Text] -> Text -> Gen Text
mutate genChar others t0 = do
  k <- choose (1, 3 :: Int)
  foldM (\t _ -> oneof [removal t, duplication t, insertion t, replacement t]) t0 [1 .. k]
  where
    range t = do
      i <- choose (0, T.length t)
      l <- choose (0, min 256 (T.length t - i))
      pure (i, l)
    removal t = do
      (i, l) <- range t
      pure (T.take i t <> T.drop (i + l) t)
    duplication t = do
      (i, l) <- range t
      pure (T.take (i + l) t <> T.take l (T.drop i t) <> T.drop (i + l) t)
    insertion t = do
      o <- if null others then pure t else elements others
      (i, l) <- range o
      j <- choose (0, T.length t)
      pure (T.take j t <> T.take l (T.drop i o) <> T.drop j t)
    replacement t
      | T.null t = T.singleton <$> genChar
      | otherwise = do
          i <- choose (0, T.length t - 1)
          c <- genChar
          pure (T.take i t <> T.singleton c <> T.drop (i + 1) t)

-- | A length of a text, mostly short, up to 4096.
genLength :: Gen Int
genLength = frequency [(4, choose (0, 64)), (3, choose (0, 512)), (1, choose (0, 4096))]

-- | The longest start of a text of 4096 bytes or less of UTF-8.
truncateUtf8 :: Text -> Text
truncateUtf8 t
  | BS.length (TE.encodeUtf8 t) <= 4096 = t
  | otherwise = T.pack (go 0 (T.unpack t))
  where
    go :: Int -> String -> String
    go n (c : rest) | n + width c <= 4096 = c : go (n + width c) rest
    go _ _ = []
    width c
      | c < '\x80' = 1
      | c < '\x800' = 2
      | c < '\x10000' = 3
      | otherwise = 4
