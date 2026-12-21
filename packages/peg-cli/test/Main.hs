{-# LANGUAGE CPP #-}
{-# LANGUAGE LambdaCase #-}
-- | Tests of the peg-hs executable: the commands (ADR 0037), and the
-- warnings, --Werror and --strip-labels of gen (ADR 0028).
module Main (main) where

import Control.Monad (forM, when)
import qualified Data.ByteString.Char8 as BC
import qualified Peg.Lsp.Json as L
import Data.Char (isDigit)
import Data.List (nub, sort, stripPrefix)
import qualified Data.Text as T
import qualified Data.Text.IO as TIO
import Peg.Grammar (Diagnostic (..), Loc (..), grammarLibrary)
import Peg.Grammar.Import.Files (readImports, readLibrary)
import Peg.Grammar.LabelInsertion (RecoverProposal (..), applyEdits, recoverProposals)
import Peg.Lsp.Server (FileRequest (..), Severity (..), Step (..), diagnose, handleMessage, initialState, publishPending, receiveFiles)
import System.Directory (doesDirectoryExist, listDirectory)
import System.FilePath (takeExtension)
import qualified Data.ByteString.Lazy.Char8 as BL
import Data.List (isInfixOf, isPrefixOf)
import System.Directory (createDirectoryIfMissing, doesFileExist, getTemporaryDirectory, removeDirectoryRecursive, removeFile)
import System.Exit (ExitCode (..))
import System.FilePath (takeDirectory, takeFileName, (</>))
import System.Process (proc, readCreateProcessWithExitCode, readProcessWithExitCode)
import System.Environment (getEnvironment)
import System.Directory (findExecutable, getPermissions, removePathForcibly, setOwnerExecutable, setPermissions)
import Data.Char (isSpace)
import Embedded (prettySource, runtimeSources)
import Pretty (pretty, readable)
import Test.Tasty.QuickCheck
import Test.Tasty
import Test.Tasty.Golden (goldenVsString)
import Test.Tasty.HUnit
import qualified Data.ByteString as BS
import qualified Data.Text.Encoding as TE
import Data.Either (isRight)
import Data.Maybe (isNothing)
import Control.Monad (forM_, unless)
import Control.Exception (bracket_)
import qualified Control.Exception
import System.IO (hClose, hSetBinaryMode)
import System.Process (CreateProcess (..), StdStream (..), createProcess, waitForProcess)
#if !defined(mingw32_HOST_OS)
import System.Process (withCreateProcess)
#endif
import System.Directory (doesPathExist, emptyPermissions, setOwnerWritable)
import FileIO (utf8ErrorOffset, decodeUtf8File)
import GhcVersion (supportedGhc)
import EditDistance (editDistance)
import Control.Exception (IOException, throwIO, try)
import Data.IORef (modifyIORef', newIORef, readIORef)
import System.Directory (createDirectory, createDirectoryLink, createFileLink, pathIsSymbolicLink)
import System.IO (hFlush)
import System.Process (terminateProcess)
import System.Timeout (timeout)
import WorkDir (createWorkDir, maxAttempts, withWorkDirIn)
#if !defined(mingw32_HOST_OS)
import WorkDir (withWorkDir)
#endif
import Command.Parse (Ghc (..), fnv1a)
import Data.List (intercalate)
import Data.Version (showVersion)
import Paths_peg_cli (version)
import CborDecode (decodeCbor)
import Peg.Lsp.Interpret (Predicates (IgnorePredicates), interpreted)
import qualified Peg.Grammar.Interpret as GI
import Peg.Runtime.Cbor (renderCbor)
import qualified Peg.Runtime as Runtime
import qualified Peg.Runtime.Json as RJ
import Peg.Runtime.Json (Json (..), renderJson)
import Command.Test (compiledWay, expectationText, interpretedWay, outcomeOf)
import Control.Concurrent (threadDelay)
import Peg.Grammar.Check (check)
import Peg.Grammar.Interpret (interpreter)
import Peg.Grammar.Parser (parseGrammar)
import Peg.Grammar.Templates (expandTemplates)
import System.Directory (getModificationTime)
#if !defined(mingw32_HOST_OS)
import qualified Data.Bits as Bits
import System.Posix.Files (fileMode, getFileStatus, setFileCreationMask)
#endif

unsafe :: String
unsafe = "%module M\nS :: ()\nS <- 'a' ('b' ^l) { () } / 'a' 'c' { () }\n"

-- Run peg-hs with arguments.
pegHs :: [String] -> IO (ExitCode, String, String)
pegHs args = readProcessWithExitCode "peg-hs" args ""

-- Run peg-hs gen on a grammar written to a fresh file.
genOn :: String -> String -> [String] -> IO (ExitCode, String, String, Bool)
genOn name grammar flags = do
  dir <- testDir
  let input = dir </> (name <> ".hpeg")
      output = dir </> (name <> ".hs")
  doesFileExist output >>= \e -> when e (removeFile output)
  writeFile input grammar
  (code, out, err) <- pegHs (["gen", input, "-o", output] ++ flags)
  written <- doesFileExist output
  pure (code, out, err, written)

testDir :: IO FilePath
testDir = do
  tmp <- getTemporaryDirectory
  let dir = tmp </> "peg-cli-test"
  createDirectoryIfMissing True dir
  pure dir

unformatted, formatted :: String
unformatted = "%module M\nS::Int\nS<-'a'   {1}\n   /'b' { 2 }\n"
formatted = "%module M\n\nS :: Int\nS <- 'a' { 1 }\n  / 'b' { 2 }\n"

exprGrammar :: String
exprGrammar =
  unlines
    [ "%module Example.Expr"
    , "%entry Term"
    , "%{"
    , "import qualified Data.Text as T"
    , ""
    , "data Expr = Num Int | Add Expr Expr"
    , "  deriving (Show)"
    , "}%"
    , ""
    , "Expr :: Expr"
    , "Expr <- l:Expr Sp '+' Sp r:Term { Add l r }"
    , "     / Term"
    , ""
    , "Term :: Expr"
    , "Term <- d:$[0-9]+ { Num (T.length d) }"
    , ""
    , "Sp :: ()"
    , "Sp <- ' '* { () }"
    ]

replace :: String -> String -> String -> String
replace old new = T.unpack . T.replace (T.pack old) (T.pack new) . T.pack

-- A directory with a ghc that logs its calls: GHC 9.10 (ghc-9.10.3 when
-- ghc is another version), and a cache of its own.
parseEnv :: String -> IO (FilePath, [(String, String)])
parseEnv tag = do
  base <- testDir
  let cache = base </> ("parse-cache-" <> tag)
  e <- getEnvironment
  let path = (base </> "parse-bin") <> ":" <> maybe "" id (lookup "PATH" e)
  pure
    ( base
    , ("PATH", path)
        : ("XDG_CACHE_HOME", cache)
        : ("PEG_TEST_GHC_LOG", base </> ("ghc-" <> tag <> ".log"))
        : [(k, v) | (k, v) <- e, k `notElem` ["PATH", "XDG_CACHE_HOME", "PEG_TEST_GHC_LOG"]]
    )

-- The ghc of parseEnv, written once before the tests run: the tests run in
-- parallel, and on Linux a script that another thread has open for writing
-- cannot be executed (ADR 0039). It logs its calls to $PEG_TEST_GHC_LOG.
writeGhcWrapper :: IO ()
writeGhcWrapper = do
  base <- testDir
  let bin = base </> "parse-bin"
      wrapper = bin </> "ghc"
  createDirectoryIfMissing True bin
  real <- findExecutable "ghc-9.10.3" >>= maybe (maybe "ghc" id <$> findExecutable "ghc") pure
  writeFile wrapper ("#!/bin/sh\necho \"$*\" >> \"$PEG_TEST_GHC_LOG\"\nexec " <> real <> " \"$@\"\n")
  getPermissions wrapper >>= setPermissions wrapper . setOwnerExecutable True

-- The number of compilations so far by the tests of a name.
compiles :: String -> IO Int
compiles tag = do
  base <- testDir
  let file = base </> ("ghc-" <> tag <> ".log")
  exists <- doesFileExist file
  if exists then length . filter (T.isPrefixOf (T.pack "--make ")) . T.lines <$> TIO.readFile file else pure 0

parseIn :: FilePath -> [String] -> IO (ExitCode, String, String)
parseIn dir args = do
  (_, e) <- parseEnv (takeFileName dir)
  readCreateProcessWithExitCode (proc "peg-hs" args) {cwd = Just dir, env = Just e} ""

-- Run peg-hs parse on a grammar and an input in a fresh directory.
parseRun :: String -> String -> String -> [String] -> IO (ExitCode, String, String)
parseRun name grammar input flags = do
  dir <- treeWith ("parse-" <> name) [("G.hpeg", grammar), ("in.txt", input)]
  parseIn dir (["parse", "G.hpeg", "in.txt"] ++ flags)

parseOut :: String -> [String] -> IO BL.ByteString
parseOut name flags = (\(_, out, err) -> BL.pack (out <> err)) <$> parseRun name exprGrammar "1 + 22 + 333" flags

-- Long values, which do not fit in a line.
genLong :: Gen String
genLong = show <$> (vectorOf 6 ((,) <$> (arbitrary :: Gen Int) <*> listOf1 (Just <$> (arbitrary :: Gen [Int]))))

-- The column where the contents of a line start, after its indentation and
-- a leading comma.
contentColumn :: String -> Int
contentColumn l = let (sp, rest) = span (== ' ') l in length sp + (case rest of ',' : ' ' : _ -> 2; _ -> 0)

-- The brackets left open at the start of each line, less those the line
-- starts by closing. Values of genLong have no brackets inside strings.
depths :: [String] -> [Int]
depths = go 0
  where
    go _ [] = []
    go d (l : ls) =
      let closing = length (takeWhile (`elem` (")]}" :: String)) (dropWhile (== ' ') l))
          d' = d + length (filter (`elem` ("([{" :: String)) l) - length (filter (`elem` (")]}" :: String)) l)
       in (d - closing) : go d' ls

-- The show of random values with records, lists, strings and characters.
genShown :: Gen String
genShown = oneof [show <$> (arbitrary :: Gen [(Int, Maybe String)]), show <$> (arbitrary :: Gen (Either [Char] (Bool, [[Int]])))]

-- A diagnostic written by peg-hs: line, column, whether it is an error,
-- and the message.
cliDiagnostic :: FilePath -> String -> [(Int, Int, String, String)]
cliDiagnostic file l
  | (file <> ":") `isPrefixOf` l =
      let rest = drop (length file + 1) l
          (line, rest') = span isDigit rest
          (col, rest'') = span isDigit (drop 1 rest')
       in case (line, col, drop 2 rest'') of
            (_ : _, _ : _, r)
              | Just m <- stripPrefix "error: " r -> [(read line, read col, "error", m)]
              | Just m <- stripPrefix "warning: " r -> [(read line, read col, "warning", m)]
              | Just m <- stripPrefix "info: " r -> [(read line, read col, "info", m)]
            _ -> []
  | otherwise = []

-- Open a grammar in the server and provide its requested libraries from the
-- same directory that gen and lint use.
importedDiagnostics :: FilePath -> T.Text -> IO [(Int, Int, String, String)]
importedDiagnostics file text = do
  let opened = handleMessage (stepState initialized) (message "textDocument/didOpen" document)
      initialized = handleMessage initialState (obj
        [("jsonrpc", str "2.0"), ("id", L.int 1), ("method", str "initialize"), ("params", obj [])])
      message method params = obj
        [("jsonrpc", str "2.0"), ("method", str method), ("params", params)]
      document = obj [("textDocument", obj
        [("uri", str "file:///grammar.hpeg"), ("languageId", str "peg"), ("version", L.int 1), ("text", L.String text)])]
      load r = (,) (requestUri r) <$> readLibrary (takeDirectory file) (requestPath r)
  files <- mapM load (stepReads opened)
  let loaded = receiveFiles (stepState opened) files
      published = stepOutput opened ++ stepOutput (publishPending (stepState loaded))
  pure
    [ (line + 1, column + 1, level severity, T.unpack msg)
    | notice <- published
    , Just params <- [member' "params" notice]
    , Just diagnostics <- [member' "diagnostics" params >>= L.asArray]
    , diagnostic <- diagnostics
    , Just start <- [path' ["range", "start"] diagnostic]
    , Just line <- [member' "line" start >>= L.asInt]
    , Just column <- [member' "character" start >>= L.asInt]
    , Just severity <- [member' "severity" diagnostic >>= L.asInt]
    , Just msg <- [member' "message" diagnostic >>= L.asText]
    ]
  where
    level 1 = "error"
    level 2 = "warning"
    level _ = "info"

-- The grammars of the repository; none in a source tarball.
repositoryGrammars :: IO [FilePath]
repositoryGrammars = concat <$> mapM pegsIn ["../peg-grammar/grammar", "../peg-codegen/test/fixtures", "../../conformance/json", "../../conformance/lua", "../../conformance/toml", "../../conformance/commonmark"]
  where
    pegsIn d = do
      exists <- doesDirectoryExist d
      if exists then map (d </>) . filter ((== ".hpeg") . takeExtension) <$> listDirectory d else pure []

-- One character deleted or duplicated, at a few positions of a file.
mutants :: T.Text -> [T.Text]
mutants src =
  concat
    [ [T.take i src <> T.drop (i + 1) src, T.take (i + 1) src <> T.drop i src]
    | i <- [step, 2 * step .. T.length src - 1]
    ]
  where
    step = max 1 (T.length src `div` 3)

-- The example of ADR 0054, and the grammar with its labels inserted.
labelGrammar, labelledGrammar :: String
labelGrammar = "%module M\n\nList :: [Int]\nList <- '[' v:Num vs:(',' Num)* ']' !. { v : vs }\n\nNum :: Int\nNum <- [0-9]+ { 1 }\n"
labelledGrammar = replace "'[' v:Num vs:(',' Num)* ']' !." "'[' v:Num ^List_Num vs:(',' Num ^List_Num_2)* ']' ^List_rbracket !." labelGrammar

-- A grammar with one warning of the linter.
linted :: String
linted = "%module M\nS :: Int\nS <- 'a'? { 1 } / 'b' { 2 }\n"

-- A grammar with two infos of the linter (ADR 0063, ADR 0067).
informed :: String
informed = "%module M\nS :: ()\nS <- 'a' { () }\n  / 'b' { () }\n"

-- A grammar with a warning between two infos of the linter (ADR 0067).
warnedAndInformed :: String
warnedAndInformed = "%module M\nS :: ()\nS <- 'a'? { () } / 'b' { () }\n"

-- The grammar of the reproductions of ADR 0157.
adr0157Grammar :: String
adr0157Grammar = "%module Sum\n\nSum <- Num ('+' Num)*\n\nNum <- $[0-9]+\n"

-- Parse 1+2 with adr0157Grammar in a fresh directory with the given files,
-- and an empty cache (ADR 0157).
adr0157Parse :: String -> [(FilePath, String)] -> [String] -> IO (ExitCode, String, String)
adr0157Parse name files flags = do
  base <- testDir
  removePathForcibly (base </> ("parse-cache-" <> name))
  dir <- treeWith name (("Sum.hpeg", adr0157Grammar) : ("in.txt", "1+2") : files)
  parseIn dir (["parse", "Sum.hpeg", "in.txt"] ++ flags)

-- Parse with a grammar that imports User.Value, the module written at the
-- given path, in a fresh directory with an empty cache (ADR 0157).
adr0157User :: String -> FilePath -> [String] -> IO (ExitCode, String, String)
adr0157User name path flags = do
  base <- testDir
  removePathForcibly (base </> ("parse-cache-" <> name))
  dir <- treeWith name [(path, "module User.Value (V (..)) where\ndata V = V Int deriving (Show)\n"), ("G.hpeg", "%module G\n%{\nimport User.Value\n}%\n\nS :: V\nS <- 'a' { V 1 }\n"), ("in.txt", "a")]
  parseIn dir (["parse", "G.hpeg", "in.txt"] ++ flags)

-- A fresh directory with the given files.
treeWith :: String -> [(FilePath, String)] -> IO FilePath
treeWith name files = do
  base <- testDir
  let dir = base </> name
  createDirectoryIfMissing True dir
  removeDirectoryRecursive dir
  createDirectoryIfMissing True dir
  mapM_ (\(f, c) -> createDirectoryIfMissing True (takeDirectory (dir </> f)) >> writeFile (dir </> f) c) files
  pure dir

-- Run peg-hs in a directory.
pegHsIn :: FilePath -> [String] -> IO (ExitCode, String, String)
pegHsIn dir args = readCreateProcessWithExitCode (proc "peg-hs" args) {cwd = Just dir} ""

-- The files of the discovery test: two to format, and three to skip.
discoveryTree :: [(FilePath, String)]
discoveryTree =
  [ ("A.hpeg", unformatted)
  , ("sub/deeper/B.hpeg", unformatted)
  , (".hidden/C.hpeg", unformatted)
  , ("dist-newstyle/D.hpeg", unformatted)
  , ("sub/E.txt", unformatted)
  ]

stdoutOf :: [String] -> IO BL.ByteString
stdoutOf args = (\(_, out, _) -> BL.pack out) <$> pegHs args


-- Run peg-hs in a directory with more variables of the environment, and
-- take its output as bytes, whatever the locale of the test.
pegHsBytes :: FilePath -> [(String, String)] -> [String] -> IO (ExitCode, BS.ByteString, BS.ByteString)
pegHsBytes dir extra args = do
  e <- getEnvironment
  let env' = extra ++ [(k, v) | (k, v) <- e, k `notElem` map fst extra]
  (_, Just o, Just er, ph) <- createProcess (proc "peg-hs" args) {cwd = Just dir, env = Just env', std_out = CreatePipe, std_err = CreatePipe}
  hSetBinaryMode o True
  hSetBinaryMode er True
  out <- BS.hGetContents o
  err <- BS.hGetContents er
  code <- waitForProcess ph
  hClose o >> hClose er
  pure (code, out, err)

-- The C locale, where GHC's default encoding is ASCII.
cLocale :: [(String, String)]
cLocale = [("LANG", "C"), ("LC_ALL", "C"), ("LC_CTYPE", "C")]

-- A grammar in Japanese: a comment, a character class and a literal.
japaneseGrammar :: String
japaneseGrammar = "%module M\n\n# ひらがなの並び\nS :: ()\nS <- [あ-ん]+ '。'\n"

-- The standard error of peg-hs in a directory, with the directory in place
-- of the current directory, for the golden test of the errors.
errorsIn :: FilePath -> [String] -> IO String
errorsIn dir args = do
  (code, _, err) <- pegHsIn dir args
  pure ("$ peg-hs " <> unwords args <> "\n" <> withoutDir dir err <> "exit: " <> show code <> "\n\n")

-- Bytes that are often UTF-8 and often not.
genBytes :: Gen BS.ByteString
genBytes =
  BS.concat
    <$> listOf
      ( oneof
          [ TE.encodeUtf8 . T.pack <$> (arbitrary :: Gen String)
          , BS.pack <$> listOf (elements ([0x00, 0x41, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xC1, 0xC2, 0xDF, 0xE0, 0xE1, 0xEC, 0xED, 0xEE, 0xEF, 0xF0, 0xF1, 0xF3, 0xF4, 0xF5, 0xFF]))
          ]
      )

highlightTests :: TestTree
highlightTests =
  testGroup "highlight (root ADR 0124 and root ADR 0130)"
    [ goldenVsString "root ADR 0124 T9: peg-hs help highlight" "test/golden/help-highlight.txt" (stdoutOf ["help", "highlight"])
    , testCase "root ADR 0130 I5: labelled failure skips to the next candidate" $
        withGrammar ["%highlight A keyword", "%highlight B string", "A <- ('a' ^bad) / 'b'", "B <- 'b'"] "あb" $ \dir -> do
          pegHsIn dir ranges @?=> (ExitSuccess, "3 4 string\n", "")
          (code, _, err) <- pegHsIn dir textmate
          code @?= ExitFailure 1
          assertBool err ("labelled failure" `isInfixOf` err)
    , testCase "root ADR 0130 I1: a direct or referenced multiline lookahead is rejected" $
        forM_ ["A <- 'if' &'\\nx'", "A <- 'if' &B\nB <- '\\nx'"] $ \rule ->
          withGrammar ["%highlight A keyword", rule] "if\nx" $ \dir -> do
            pegHsIn dir ranges @?=> (ExitSuccess, "0 2 keyword\n", "")
            (code, _, err) <- pegHsIn dir textmate
            code @?= ExitFailure 1
            assertBool err ("line" `isInfixOf` err && "A" `isInfixOf` err)
    , testCase "root ADR 0130 I3: a comment without its closing delimiter has no reference range" $
        withGrammar ["%highlight Comment comment", "Comment <- '/*' (!'*/' .)* '*/'"] "/* あ\nb */\n/* missing" $ \dir -> do
          pegHsIn dir ranges @?=> (ExitSuccess, "0 11 comment\n", "")
          (code, _, err) <- pegHsIn dir textmate
          (code, err) @?= (ExitSuccess, "")
    , testCase "root ADR 0124 I3: recursive regions and embedded regions use nested UTF-8 ranges" $
        withGrammar ["%highlight Block comment", "%highlight Code embed haskell", "Block <- '{' (Block / !'}' .)* '}'", "Code <- '%{' (!'}%' .)* '}%'"] "{あ{b}}%{c\nd}%" $ \dir ->
          pegHsIn dir ranges @?=> (ExitSuccess, "0 8 comment\n4 7 comment\n8 10 punctuation\n10 13 embed:haskell\n13 15 punctuation\n", "")
    , testCase "root ADR 0130 I4: highlighting preserves generated source apart from moved LINE pragmas" $
        withGrammar ["S <- 'a' { () }"] "a" $ \dir -> do
          let gen flag = do
                writeFile (dir </> "G.hpeg") ("%module M\n" <> flag <> "S <- 'a' { () }\n")
                (code, _, err) <- pegHsIn dir ["gen", "G.hpeg", "-o", "M.hs"]
                (code, err) @?= (ExitSuccess, "")
                parsed <- pegHsIn dir ["parse", "--interpret", "G.hpeg", "in.txt"]
                output <- TIO.readFile (dir </> "M.hs")
                pure (output, parsed)
          (plain, parsed) <- gen "\n"
          (same, parsedSame) <- gen "%highlight S keyword\n"
          (inserted, parsedInserted) <- gen "\n%highlight S keyword\n"
          same @?= plain
          parsedSame @?= parsed
          parsedInserted @?= parsed
          let at n = T.pack ("{-# LINE " <> n <> " \"G.hpeg\" #-}")
          assertBool "a source line pragma should move" (inserted /= plain)
          inserted @?= T.replace (at "3") (at "4") plain
    ]
  where
    ranges = ["highlight", "G.hpeg", "--format", "ranges", "--input", "in.txt"]
    textmate = ["highlight", "G.hpeg", "--format", "textmate"]
    withGrammar rules input action = do
      tmp <- getTemporaryDirectory
      withWorkDirIn (pure . ("peg-highlight-" <>) . show) tmp $ \dir -> do
        writeFile (dir </> "G.hpeg") (unlines ("%module M" : rules))
        TIO.writeFile (dir </> "in.txt") (T.pack input)
        action dir
    actual @?=> expected = actual >>= (@?= expected)

main :: IO ()
main = do
  writeGhcWrapper
  defaultMain $
    testGroup
      "peg-hs"
      [ testGroup
          "commands (ADR 0037)"
          [ goldenVsString "peg-hs help" "test/golden/help.txt" (stdoutOf ["help"])
          , goldenVsString "peg-hs, on stderr" "test/golden/no-command.txt" ((\(_, _, err) -> BL.pack err) <$> pegHs [])
          , goldenVsString "peg-hs help gen" "test/golden/help-gen.txt" (stdoutOf ["help", "gen"])
          , testCase "peg-hs gen --help is peg-hs help gen" $ do
              a <- stdoutOf ["gen", "--help"]
              b <- stdoutOf ["help", "gen"]
              a @?= b
          , testCase "no command is a usage error" $ do
              (code, out, err) <- pegHs []
              code @?= ExitFailure 2
              out @?= ""
              assertBool err ("commands:" `isInfixOf` err)
          , testCase "an unknown command is a usage error" $ do
              (code, _, err) <- pegHs ["frobnicate"]
              code @?= ExitFailure 2
              assertBool err ("unknown command frobnicate" `isInfixOf` err)
          , testCase "a grammar without a command points to gen" $ do
              (code, _, err) <- pegHs ["Grammar.hpeg"]
              code @?= ExitFailure 2
              assertBool err ("peg-hs gen Grammar.hpeg" `isInfixOf` err)
          , testCase "an unknown option is a usage error" $ do
              (code, _, err) <- pegHs ["gen", "--frobnicate", "x.hpeg"]
              code @?= ExitFailure 2
              assertBool err ("unknown option --frobnicate" `isInfixOf` err)
          , testCase "usage errors of lsp, parse and fmt" $ do
              codes <- mapM (fmap (\(c, _, _) -> c) . pegHs) [["lsp", "x"], ["parse", "G.hpeg"], ["parse", "--format", "xml", "G.hpeg", "in.txt"], ["fmt", "--frobnicate"], ["lint", "--frobnicate"]]
              codes @?= replicate 5 (ExitFailure 2)
          , testCase "help with two commands is a usage error (ADR 0081)" $ do
              (code, out, err) <- pegHs ["help", "gen", "fmt"]
              (code, out) @?= (ExitFailure 2, "")
              assertBool err (not (null err))
          , testCase "a missing argument is a usage error" $ do
              (code, _, _) <- pegHs ["gen"]
              code @?= ExitFailure 2
          , testCase "--version" $ do
              (code, out, _) <- pegHs ["--version"]
              code @?= ExitSuccess
              assertBool out ("peg-hs 0.1" `isInfixOf` out)
          , testCase "ADR 0154: gen --ignore-predicates without --target rust exits 2" $ do
              (code, _, err) <- pegHs ["gen", "--ignore-predicates", "x.hpeg"]
              code @?= ExitFailure 2
              assertBool err ("--ignore-predicates needs --target rust" `isInfixOf` err)
          , testCase "ADR 0154: gen --target unknown exits 2" $ do
              (code, _, err) <- pegHs ["gen", "--target", "cobol", "x.hpeg"]
              code @?= ExitFailure 2
              assertBool err ("unknown --target" `isInfixOf` err)
          , testCase "ADR 0154: gen --target rust writes .rs matching peg-hs parse CBOR" $ do
              dir <- testDir
              let gfile = dir </> "adr0154_cli.hpeg"
                  rsfile = dir </> "adr0154_cli.rs"
                  infile = dir </> "adr0154_cli.txt"
              writeFile gfile "%module M\n%syntax\n%recover item Skip\nDoc <- Item*\nItem <- ('a' [0-9]+) ^item ';'\nSkip <- (!';' .)* ';'\n"
              writeFile infile "a1;bad;a2;"
              doesFileExist rsfile >>= \e -> when e (removeFile rsfile)
              (gcode, _, gerr) <- pegHs ["gen", "--target", "rust", gfile]
              assertEqual gerr ExitSuccess gcode
              doesFileExist rsfile >>= assertBool "default .rs output written"
              findExecutable "rustc" >>= \case
                Nothing -> pure ()
                Just rustc -> do
                  let driver = dir </> "adr0154_cli_driver.rs"
                      bin = dir </> "adr0154_cli_driver"
                  writeFile driver $
                    unlines
                      [ "mod parser;"
                      , "use std::io::{Read, Write};"
                      , "fn main() {"
                      , "    let mut input = Vec::new();"
                      , "    std::io::stdin().read_to_end(&mut input).unwrap();"
                      , "    let mut arena = parser::ParserArena::new();"
                      , "    let out = arena.parse_cbor_cst(&input);"
                      , "    std::io::stdout().write_all(out.cbor).unwrap();"
                      , "    std::process::exit(out.code as i32);"
                      , "}"
                      ]
                  rsCode <- readFile rsfile
                  writeFile (dir </> "parser.rs") rsCode
                  (cc, cout, cerr) <- readProcessWithExitCode rustc ["--edition", "2021", "--deny", "warnings", driver, "-o", bin] ""
                  assertEqual ("rustc failed:\n" <> cout <> cerr) ExitSuccess cc
                  inputBytes <- BS.readFile infile
                  (pCode, pOut, pErr) <-
                    withCreateProcess (proc "peg-hs" ["parse", "--interpret", "--ignore-predicates", "--no-ast", "--format", "cbor", gfile, infile]) {std_out = CreatePipe, std_err = CreatePipe} $ \_ mOut mErr ph -> do
                      out <- maybe (pure BS.empty) BS.hGetContents mOut
                      err <- maybe (pure BS.empty) BS.hGetContents mErr
                      ec <- waitForProcess ph
                      pure (ec, out, err)
                  (rCode, rOut, rErr) <-
                    withCreateProcess (proc bin []) {std_in = CreatePipe, std_out = CreatePipe, std_err = CreatePipe} $ \mIn mOut mErr ph -> do
                      maybe (pure ()) (\h -> BS.hPut h inputBytes >> hClose h) mIn
                      out <- maybe (pure BS.empty) BS.hGetContents mOut
                      err <- maybe (pure BS.empty) BS.hGetContents mErr
                      ec <- waitForProcess ph
                      pure (ec, out, err)
                  assertEqual ("peg-hs stderr: " <> BC.unpack pErr) pCode rCode
                  assertEqual ("rust stderr: " <> BC.unpack rErr) pOut rOut
          , testCase "ADR 0154: gen --target rust rejects predicates without --ignore-predicates" $ do
              dir <- testDir
              let gfile = dir </> "adr0154_pred.hpeg"
                  rsfile = dir </> "adr0154_pred.rs"
              writeFile gfile "%module M\n%syntax\nS <- a:$[a-z]+ !{ a == \"if\" }\n"
              doesFileExist rsfile >>= \e -> when e (removeFile rsfile)
              (c1, _, e1) <- pegHs ["gen", "--target", "rust", gfile, "-o", rsfile]
              assertEqual e1 (ExitFailure 1) c1
              (c2, _, e2) <- pegHs ["gen", "--target", "rust", "--ignore-predicates", gfile, "-o", rsfile]
              assertEqual e2 ExitSuccess c2
          , testCase "an error in the grammar fails with 1, on stderr" $ do
              (code, out, err, written) <- genOn "broken" "%module M\nS :: ()\nS <- Missing { () }\n" []
              code @?= ExitFailure 1
              out @?= ""
              assertBool err ("error: undefined rule Missing" `isInfixOf` err)
              assertBool "no module is written" (not written)
          , testCase "the report of the written module is on stdout" $ do
              (code, out, err, _) <- genOn "ok" "%module M\nS :: ()\nS <- 'a' { () }\n" []
              code @?= ExitSuccess
              assertBool out ("wrote " `isInfixOf` out)
              err @?= ""
          ]
      , testGroup
          "RTS options and nonmoving GC (ADR 0146)"
          [ testCase "ADR 0146 I1, A1: peg-cli builds with threaded RTS and -A64m default" $ do
              e <- getEnvironment
              let env' = [(k, v) | (k, v) <- e, k /= "GHCRTS"]
              (code, out, err) <- readCreateProcessWithExitCode (proc "peg-hs" ["+RTS", "--info"]) {env = Just env'} ""
              code @?= ExitSuccess
              err @?= ""
              assertBool ("expected rts_thr in RTS --info: " <> out) ("\"RTS way\", \"rts_thr\"" `isInfixOf` out)
              let rtsoptsLines = filter ("\"Flag -with-rtsopts\"" `isInfixOf`) (lines out)
              assertBool ("expected -A64m in Flag -with-rtsopts: " <> out) (any ("-A64m" `isInfixOf`) rtsoptsLines)
              assertBool ("did not expect --nonmoving-gc in default -with-rtsopts: " <> out) (not (any ("--nonmoving-gc" `isInfixOf`) rtsoptsLines))
          , testCase "ADR 0146 I2, A2: peg-hs accepts --nonmoving-gc via GHCRTS" $ do
              e <- getEnvironment
              let envDefault = [(k, v) | (k, v) <- e, k /= "GHCRTS"]
                  envNonmoving = ("GHCRTS", "--nonmoving-gc") : envDefault
              (codeDef, outDef, _) <- readCreateProcessWithExitCode (proc "peg-hs" ["--version"]) {env = Just envDefault} ""
              (codeNm, outNm, errNm) <- readCreateProcessWithExitCode (proc "peg-hs" ["--version"]) {env = Just envNonmoving} ""
              codeDef @?= ExitSuccess
              codeNm @?= ExitSuccess
              errNm @?= ""
              outNm @?= outDef
              dir <- treeWith "adr-0146-parse" [("G.hpeg", "%module M\nS <- 'a'+\n"), ("in.txt", "aaa")]
              (pCodeDef, pOutDef, _) <- readCreateProcessWithExitCode (proc "peg-hs" ["parse", "--interpret", "G.hpeg", "in.txt"]) {cwd = Just dir, env = Just envDefault} ""
              (pCodeNm, pOutNm, pErrNm) <- readCreateProcessWithExitCode (proc "peg-hs" ["parse", "--interpret", "G.hpeg", "in.txt"]) {cwd = Just dir, env = Just envNonmoving} ""
              pCodeDef @?= ExitSuccess
              pCodeNm @?= ExitSuccess
              pErrNm @?= ""
              pOutNm @?= pOutDef
          , testCase "ADR 0146 I2: peg-hs rejects incompatible --nonmoving-gc combinations (-G1, -c)" $ do
              e <- getEnvironment
              let baseEnv = [(k, v) | (k, v) <- e, k /= "GHCRTS"]
              forM_ ["--nonmoving-gc -G1", "--nonmoving-gc -c"] $ \flags -> do
                (code, _, _) <- readCreateProcessWithExitCode (proc "peg-hs" ["--version"]) {env = Just (("GHCRTS", flags) : baseEnv)} ""
                assertBool ("expected non-zero exit for GHCRTS=" <> flags) (code /= ExitSuccess)
          ]
      , highlightTests
      , testGroup
          "the details of the command line (ADR 0046)"
          [ goldenVsString "ADR 0105 A1, ADR 0107 A1: peg-hs help parse" "test/golden/help-parse.txt" (stdoutOf ["help", "parse"])
          , goldenVsString "ADR 0111: peg-hs help ffi" "test/golden/help-ffi.txt" (stdoutOf ["help", "ffi"])
          , goldenVsString "peg-hs help lsp" "test/golden/help-lsp.txt" (stdoutOf ["help", "lsp"])
          , testCase "the help lists --version and --help" $ do
              out <- BL.unpack <$> stdoutOf ["help"]
              assertBool out ("--version" `isInfixOf` out && "--help" `isInfixOf` out)
          , testCase "the help of every command has its options and examples" $
              forM_ ["gen", "fmt", "lint", "label", "lsp", "parse", "test"] $ \c -> do
                out <- BL.unpack <$> stdoutOf ["help", c]
                assertBool out (all (`elem` lines out) ["options:", "examples:"])
                assertBool out ("-h, --help" `isInfixOf` out)
          , testCase "--name=value is --name value" $ do
              dir <- treeWith "cli-equals" [("G.hpeg", exprGrammar), ("in.txt", "1 + 2")]
              (code, _, err) <- pegHsIn dir ["gen", "--output=Out.hs", "G.hpeg"]
              (code, err) @?= (ExitSuccess, "")
              doesFileExist (dir </> "Out.hs") >>= assertBool "Out.hs"
              (code', out', _) <- parseIn dir ["parse", "G.hpeg", "in.txt", "--format=cst", "--entry=Term", "--ghc-arg=-O0"]
              (code'', out'', _) <- parseIn dir ["parse", "G.hpeg", "in.txt", "--format", "cst", "--entry", "Term", "--ghc-arg", "-O0"]
              (code', out') @?= (code'', out'')
          , testCase "a value given to an option without one is a usage error" $ do
              (code, _, err) <- pegHs ["gen", "--debug-entry=x", "G.hpeg"]
              code @?= ExitFailure 2
              assertBool err ("the option --debug-entry takes no value" `isInfixOf` err)
          , testCase "a usage error points to the help of the command" $ do
              (code, out, err) <- pegHs ["gen"]
              (code, out) @?= (ExitFailure 2, "")
              lines err @?= ["peg-hs: gen needs a grammar file", "Run peg-hs help gen for its usage."]
              (_, _, err') <- pegHs ["parse", "--frobnicate"]
              lines err' @?= ["peg-hs: unknown option --frobnicate", "Run peg-hs help parse for its usage."]
          , testCase "an unknown command near a command suggests it" $ do
              (code, out, err) <- pegHs ["fnt"]
              (code, out) @?= (ExitFailure 2, "")
              lines err @?= ["peg-hs: unknown command fnt", "Did you mean fmt?", "Run peg-hs help for the commands."]
              (_, _, err') <- pegHs ["help", "prase"]
              lines err' @?= ["peg-hs: unknown command prase", "Did you mean parse?", "Run peg-hs help for the commands."]
          , testCase "an unknown command far from every command suggests nothing" $ do
              (_, _, err) <- pegHs ["xyzzy"]
              lines err @?= ["peg-hs: unknown command xyzzy", "Run peg-hs help for the commands."]
          , testCase "with relative paths, the module is the same in any directory" $ do
              a <- treeWith "cli-reproducible-a" [("grammar/G.hpeg", exprGrammar), ("src/.keep", "")]
              b <- treeWith "cli-reproducible-b/deeper" [("grammar/G.hpeg", exprGrammar), ("src/.keep", "")]
              forM_ [a, b] $ \d -> pegHsIn d ["gen", "grammar/G.hpeg", "-o", "src/G.hs"]
              ga <- BS.readFile (a </> "src/G.hs")
              gb <- BS.readFile (b </> "src/G.hs")
              ga @?= gb
          , testCase "the edit distance" $
              map (uncurry editDistance) [("fmt", "fnt"), ("parse", "prase"), ("", "abc"), ("lint", "lint"), ("gen", "xyzzy")] @?= [1, 2, 3, 0, 5]
          ]
      , testGroup
          "the extension .hpeg (ADR 0050)"
          [ testCase "fmt and lint walk .hpeg files, not .peg files" $ do
              dir <- treeWith "hpeg-walk" [("A.hpeg", unformatted), ("other/B.peg", unformatted), ("sub/C.hpeg", unformatted), ("sub/D.peg", unformatted)]
              (code, out, _) <- pegHsIn dir ["fmt", "--check"]
              (code, out) @?= (ExitFailure 1, "A.hpeg\nsub/C.hpeg\n")
              (code', out', _) <- pegHsIn dir ["fmt", "--check", "sub"]
              (code', out') @?= (ExitFailure 1, "sub/C.hpeg\n")
              (_, _, err) <- pegHsIn dir ["lint"]
              assertBool err (not (".peg:" `isInfixOf` err))
          , testCase "a .peg file given directly is handled" $ do
              dir <- treeWith "hpeg-direct" [("G.peg", unformatted)]
              (code, _, _) <- pegHsIn dir ["fmt", "G.peg"]
              code @?= ExitSuccess
              readFile (dir </> "G.peg") >>= (@?= formatted)
              (codeGen, _, errGen) <- pegHsIn dir ["gen", "G.peg"]
              (codeGen, errGen) @?= (ExitSuccess, "")
              doesFileExist (dir </> "G.hs") >>= assertBool "G.hs"
              (codeLint, _, _) <- pegHsIn dir ["lint", "G.peg"]
              codeLint @?= ExitSuccess
          , testCase "parse takes a .peg grammar as the other commands do (ADR 0081)" $ do
              dir <- treeWith "hpeg-parse" [("G.peg", exprGrammar), ("in.txt", "1 + 22")]
              (code, out, err) <- parseIn dir ["parse", "G.peg", "in.txt"]
              (code, out, err) @?= (ExitSuccess, "Add (Num 1) (Num 2)\n", "")
          , testCase "a grammar without a command points to gen, with either extension" $
              forM_ ["Grammar.hpeg", "Grammar.peg"] $ \g -> do
                (code, _, err) <- pegHs [g]
                code @?= ExitFailure 2
                assertBool err (("peg-hs gen " <> g) `isInfixOf` err)
          , skippedWithout "../../.git" "the repository has no .peg files" $ do
              (_, out, _) <- readProcessWithExitCode "git" ["-C", "../..", "ls-files", "*.peg"] ""
              lines out @?= []
          ]
      , testGroup
          "fmt (ADR 0032)"
          [ goldenVsString "peg-hs help fmt" "test/golden/help-fmt.txt" (stdoutOf ["help", "fmt"])
          , testCase "fmt formats a file in place" $ do
              dir <- treeWith "fmt-one" [("G.hpeg", unformatted)]
              (code, out, err) <- pegHsIn dir ["fmt", "G.hpeg"]
              (code, out, err) @?= (ExitSuccess, "", "")
              readFile (dir </> "G.hpeg") >>= (@?= formatted)
          , testCase "--check succeeds on a formatted file" $ do
              dir <- treeWith "fmt-ok" [("G.hpeg", formatted)]
              (code, out, _) <- pegHsIn dir ["fmt", "--check", "G.hpeg"]
              (code, out) @?= (ExitSuccess, "")
          , testCase "--check fails on an unformatted file, names it and writes nothing" $ do
              dir <- treeWith "fmt-ng" [("G.hpeg", unformatted)]
              (code, out, _) <- pegHsIn dir ["fmt", "--check", "G.hpeg"]
              (code, out) @?= (ExitFailure 1, "G.hpeg\n")
              readFile (dir </> "G.hpeg") >>= (@?= unformatted)
          , testCase "a file with a syntax error is reported, and the others are formatted" $ do
              dir <- treeWith "fmt-broken" [("A.hpeg", "%module M\nS <- 'a\n"), ("B.hpeg", unformatted)]
              (code, _, err) <- pegHsIn dir ["fmt", "A.hpeg", "B.hpeg"]
              code @?= ExitFailure 1
              assertBool err ("A.hpeg:2:8: error: unterminated literal" `isInfixOf` err)
              readFile (dir </> "B.hpeg") >>= (@?= formatted)
          , testCase "--check without files walks the directory" $ do
              dir <- treeWith "fmt-walk-check" discoveryTree
              (code, out, _) <- pegHsIn dir ["fmt", "--check"]
              (code, out) @?= (ExitFailure 1, "A.hpeg\nsub/deeper/B.hpeg\n")
          , testCase "fmt without files formats the files of the directory" $ do
              dir <- treeWith "fmt-walk" discoveryTree
              (code, _, _) <- pegHsIn dir ["fmt"]
              code @?= ExitSuccess
              contents <- mapM (readFile . (dir </>) . fst) discoveryTree
              contents @?= [formatted, formatted, unformatted, unformatted, unformatted]
          ]
      , testGroup
          "lint (ADR 0033)"
          [ goldenVsString "peg-hs help lint" "test/golden/help-lint.txt" (stdoutOf ["help", "lint"])
          , testCase "a grammar without warnings succeeds" $ do
              dir <- treeWith "lint-ok" [("G.hpeg", "%module M\n\nS :: ()\nS <- 'a'\n  / 'b'\n")]
              (code, out, err) <- pegHsIn dir ["lint", "G.hpeg"]
              (code, out, err) @?= (ExitSuccess, "", "")
          , testCase "without --verbose, a grammar with only infos succeeds and writes nothing (ADR 0067)" $ do
              dir <- treeWith "lint-info" [("G.hpeg", informed)]
              (code, out, err) <- pegHsIn dir ["lint", "G.hpeg"]
              (code, out, err) @?= (ExitSuccess, "", "")
          , testCase "with --verbose, the infos are on stderr in source order, and it succeeds (ADR 0067)" $ do
              dir <- treeWith "lint-info-verbose" [("G.hpeg", informed)]
              (code, out, err) <- pegHsIn dir ["lint", "--verbose", "G.hpeg"]
              (code, out, err)
                @?= ( ExitSuccess
                    , ""
                    , "G.hpeg:2:1: info: the type annotation can be omitted: a rule without one has type () [omittable-unit-annotation]; remove the line S :: ()\n"
                        <> "G.hpeg:3:10: info: the action can be omitted: the rule has type () and the alternative has no value [omittable-unit-action]; remove { () }\n"
                        <> "G.hpeg:4:9: info: the action can be omitted: the rule has type () and the alternative has no value [omittable-unit-action]; remove { () }\n"
                    )
          , testCase "an identity action is an info: shown with --verbose, and neither fails (ADR 0065)" $ do
              let src = "%module M\nS :: [Int]\nS <- is:N* { is }\nN :: Int\nN <- '1' { 1 }\n"
              dir <- treeWith "lint-identity" [("G.hpeg", src)]
              quiet <- pegHsIn dir ["lint", "G.hpeg"]
              quiet @?= (ExitSuccess, "", "")
              verbose <- pegHsIn dir ["lint", "--verbose", "G.hpeg"]
              verbose @?= (ExitSuccess, "", "G.hpeg:3:12: info: the action can be omitted: it returns the value of the binding is, which the alternative returns without the action [omittable-identity-action]; remove is: and { is }\n")
          , testCase "without --verbose, a grammar with a warning and infos writes only the warning, and fails with 1 (ADR 0067)" $ do
              dir <- treeWith "lint-warning-info" [("G.hpeg", warnedAndInformed)]
              (code, out, err) <- pegHsIn dir ["lint", "G.hpeg"]
              (code, out) @?= (ExitFailure 1, "")
              map (takeWhile (/= ':') . drop 1 . dropWhile (/= ' ')) (lines err) @?= ["warning"]
          , testCase "with --verbose, a grammar with a warning and infos writes both, and fails with 1 (ADR 0067)" $ do
              dir <- treeWith "lint-warning-info-verbose" [("G.hpeg", warnedAndInformed)]
              (code, out, err) <- pegHsIn dir ["lint", "--verbose", "G.hpeg"]
              (code, out) @?= (ExitFailure 1, "")
              map (takeWhile (/= ':') . drop 1 . dropWhile (/= ' ')) (lines err) @?= ["info", "info", "warning", "info"]
          , testCase "a warning fails with 1, on stderr" $ do
              dir <- treeWith "lint-ng" [("G.hpeg", linted)]
              (code, out, err) <- pegHsIn dir ["lint", "G.hpeg"]
              (code, out) @?= (ExitFailure 1, "")
              err @?= "G.hpeg:3:19: warning: the alternative is never tried: the alternative at 3:6 always succeeds [unreachable-alternative]; remove it, or move it before the one that always succeeds\n"
          , testCase "an error in the grammar fails with 1" $ do
              dir <- treeWith "lint-broken" [("G.hpeg", "%module M\nS :: ()\nS <- Missing { () }\n")]
              (code, _, err) <- pegHsIn dir ["lint", "G.hpeg"]
              code @?= ExitFailure 1
              assertBool err ("G.hpeg:3:6: error: undefined rule Missing" `isInfixOf` err)
          , testCase "without files, lint the files fmt formats" $ do
              dir <- treeWith "lint-walk" [(f, linted) | (f, _) <- discoveryTree]
              (code, _, err) <- pegHsIn dir ["lint"]
              code @?= ExitFailure 1
              map (takeWhile (/= ':')) (lines err) @?= ["A.hpeg", "sub/deeper/B.hpeg"]
          ]
      , testGroup
          "label (ADR 0054)"
          [ goldenVsString "peg-hs help label" "test/golden/help-label.txt" (stdoutOf ["help", "label"])
          , testCase "without --write, the labels are listed and the file is kept" $ do
              dir <- treeWith "label-list" [("G.hpeg", labelGrammar)]
              (code, out, err) <- pegHsIn dir ["label", "G.hpeg"]
              (code, out, err) @?= (ExitSuccess, "G.hpeg:4:15: ^List_Num\nG.hpeg:4:27: ^List_Num_2\nG.hpeg:4:33: ^List_rbracket\n", "")
              readFile (dir </> "G.hpeg") >>= (@?= labelGrammar)
          , testCase "--write writes the labels in the file, and lists them" $ do
              dir <- treeWith "label-write" [("G.hpeg", labelGrammar)]
              (code, out, _) <- pegHsIn dir ["label", "--write", "G.hpeg"]
              (code, length (lines out)) @?= (ExitSuccess, 3)
              readFile (dir </> "G.hpeg") >>= (@?= labelledGrammar)
              (code', out', _) <- pegHsIn dir ["label", "G.hpeg"]
              (code', out') @?= (ExitSuccess, "")
          , testCase "the warning duplicate-alternative of lint stays after --write (ADR 0094)" $ do
              dir <- treeWith "label-duplicate" [("G.hpeg", "%module G\nS <- 'c' 'd' / 'c' 'd'\n")]
              (_, _, before) <- pegHsIn dir ["lint", "G.hpeg"]
              assertBool before ("[duplicate-alternative]" `isInfixOf` before)
              _ <- pegHsIn dir ["label", "--write", "G.hpeg"]
              (_, _, after) <- pegHsIn dir ["lint", "G.hpeg"]
              after @?= before
          , testCase "--rule selects the rules" $ do
              dir <- treeWith "label-rule" [("G.hpeg", labelGrammar)]
              (code, out, _) <- pegHsIn dir ["label", "--rule", "Num", "G.hpeg"]
              (code, out) @?= (ExitSuccess, "")
              (code', out', _) <- pegHsIn dir ["label", "--rule", "Num", "--rule=List", "G.hpeg"]
              (code', length (lines out')) @?= (ExitSuccess, 3)
          , testCase "a rule that is not in the grammar is an error" $ do
              dir <- treeWith "label-undefined" [("G.hpeg", labelGrammar)]
              (code, out, err) <- pegHsIn dir ["label", "--write", "--rule", "Nope", "G.hpeg"]
              (code, out) @?= (ExitFailure 1, "")
              assertBool err ("undefined rule Nope" `isInfixOf` err)
              readFile (dir </> "G.hpeg") >>= (@?= labelGrammar)
          , testCase "a grammar with an error is reported and not written" $ do
              let broken = replace "Num <-" "Num <- Missing" labelGrammar
              dir <- treeWith "label-broken" [("G.hpeg", broken)]
              (code, out, err) <- pegHsIn dir ["label", "--write", "G.hpeg"]
              (code, out) @?= (ExitFailure 1, "")
              assertBool err ("G.hpeg:7:8: error: undefined rule Missing" `isInfixOf` err)
              readFile (dir </> "G.hpeg") >>= (@?= broken)
          , testCase "usage errors" $ do
              codes <- mapM (fmap (\(c, _, _) -> c) . pegHs) [["label"], ["label", "--frobnicate", "G.hpeg"], ["label", "A.hpeg", "B.hpeg"], ["label", "--rule"]]
              codes @?= replicate 4 (ExitFailure 2)
          , testCase "a directory is an error" $ do
              dir <- treeWith "label-dir" [("sub/G.hpeg", labelGrammar)]
              (code, _, err) <- pegHsIn dir ["label", "sub"]
              code @?= ExitFailure 1
              assertBool err ("sub" `isInfixOf` err)
          , testCase "the recovery rule of the language server compiles but for its typed hole" $ do
              let src = T.pack "%module G\n\nS :: Int\nS <- '(' n:Num ^num ')' { n }\n\nNum :: Int\nNum <- [0-9]+ { 1 }\n"
              case recoverProposals src of
                Right [p] -> do
                  let out = applyEdits (proposalEdits p) src
                  T.lines out !! 7 @?= T.pack "Recover_num <- (!')' .)* { _ }"
                  dir <- treeWith "label-hole" [("G.hpeg", T.unpack out), ("in.txt", "(1)")]
                  (code, _, err) <- parseIn dir ["parse", "G.hpeg", "in.txt"]
                  code @?= ExitFailure 1
                  let headers = [l | l <- lines err, " error:" `isInfixOf` l]
                  assertBool err (not (null headers))
                  [takeWhile (/= ':') (drop (length "G.hpeg:") l) | l <- headers] @?= map (const "8") headers
                  length (filter ("Found hole: _ :: Int" `isInfixOf`) (lines err)) @?= length headers
                r -> assertFailure (show r)
          ]
      , testGroup
          "lsp (ADR 0035)"
          [ testCase "a session with the process on standard input and output" $ do
              let frame body = "Content-Length: " <> show (length (BC.unpack (BC.pack body))) <> "\r\n\r\n" <> body
                  msgs =
                    [ "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{}}}"
                    , "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}"
                    , "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":\"file:///g.hpeg\",\"languageId\":\"peg\",\"version\":1,\"text\":\"%module M\\nS :: ()\\nS <- Missing { () }\\n\"}}}"
                    , "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\"}"
                    , "{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}"
                    ]
              (code, out, _) <- readProcessWithExitCode "peg-hs" ["lsp"] (concatMap frame msgs)
              code @?= ExitSuccess
              assertBool out ("\"id\":1,\"result\":{\"capabilities\"" `isInfixOf` out)
              assertBool out ("undefined rule Missing" `isInfixOf` out)
              assertBool out ("\"id\":2,\"result\":null" `isInfixOf` out)
          , testCase "exit without shutdown fails" $ do
              (code, _, _) <- readProcessWithExitCode "peg-hs" ["lsp"] "Content-Length: 33\r\n\r\n{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}"
              code @?= ExitFailure 1
          , skippedWithout "../peg-grammar/grammar" "the diagnostics are those of peg-hs gen and peg-hs lint" $ do
              files <- repositoryGrammars
              dir <- treeWith "lsp-agree" []
              bad <- fmap concat . forM (zip [0 :: Int ..] files) $ \(index, f) -> do
                src <- TIO.readFile f
                g <- either (assertFailure . show) pure (parseGrammar src)
                -- The gen command accepts roots. Standalone libraries are
                -- covered by the lint and library diagnostics tests.
                if isNothing (grammarLibrary g) then do
                  imports <- readImports f g >>= either (assertFailure . show) pure
                  let fixtureDir = dir </> show index
                  createDirectoryIfMissing True fixtureDir
                  forM_ imports $ \(relative, library) -> do
                    let destination = fixtureDir </> relative
                    createDirectoryIfMissing True (takeDirectory destination)
                    TIO.writeFile destination library
                  fmap concat . forM (zip [0 :: Int ..] (src : take 3 (mutants src))) $ \(k, m) -> do
                    let file = fixtureDir </> (show k <> "-" <> takeFileName f)
                    TIO.writeFile file m
                    (_, _, genErr) <- pegHs ["gen", file, "-o", fixtureDir </> "out.hs"]
                    (_, _, lintErr) <- pegHs ["lint", "--verbose", file]
                    let cli = nub (sort (concatMap (cliDiagnostic file) (lines genErr ++ lines lintErr)))
                        level = \case
                          Error -> "error"
                          Warning -> "warning"
                          Hint -> "info"
                        syntaxError = case cli of
                          [(_, _, "error", _)] -> True
                          _ -> False
                    lsp <- if null imports then
                      pure [(locLine l, locColumn l, level sev, T.unpack msg) | (sev, Diagnostic l msg, _) <- diagnose m]
                      else importedDiagnostics file m
                    let agree = if syntaxError && not (null lsp) then take 1 lsp == cli else sort lsp == cli
                    pure [(file, cli, lsp) | not agree]
                else pure []
              take 1 bad @?= []
          ]
      , testGroup
          "parse --interpret (ADR 0090)"
          [ goldenVsString "the CST of an input" "test/golden/parse-interpret.txt" (parseOut "interpret" ["--interpret"])
          , goldenVsString "the error of an input the grammar rejects" "test/golden/parse-interpret-reject.txt" $
              (\(_, out, err) -> BL.pack (out <> err)) <$> parseRun "interpret-reject" exprGrammar "1 +" ["--interpret"]
          , testCase "the same output and exit status as --format cst" $
              forM_ (zip [1 :: Int ..] [("1 + 22 + 333", []), ("1 +", []), ("", []), ("22", ["--entry", "Term"]), ("2 2", ["--entry", "Term"])]) $ \(k, (input, flags)) -> do
                compiled <- parseRun ("interpret-same-" <> show k) exprGrammar input (["--format", "cst"] ++ flags)
                interpreted <- parseRun ("interpret-same-" <> show k) exprGrammar input ("--interpret" : flags)
                (input, interpreted) @?= (input, compiled)
          , testCase "without ghc on PATH, and without the cache" $ do
              dir <- treeWith "parse-interpret-noghc" [("G.hpeg", exprGrammar), ("in.txt", "1 + 2")]
              Just exe <- findExecutable "peg-hs"
              e <- getEnvironment
              let cache = dir </> "cache"
              (code, out, err) <- readCreateProcessWithExitCode (proc exe ["parse", "--interpret", "G.hpeg", "in.txt"]) {cwd = Just dir, env = Just (("PATH", dir) : ("XDG_CACHE_HOME", cache) : [(k, v) | (k, v) <- e, k `notElem` ["PATH", "XDG_CACHE_HOME"]])} ""
              (code, take 5 out, err) @?= (ExitSuccess, "Expr@", "")
              created <- doesPathExist cache
              created @?= False
          , testCase "ADR 0108 I3: with --format ast or all, or --ghc-arg, a usage error" $ do
              codes <- mapM (\flags -> (\(c, _, _) -> c) <$> parseRun "interpret-usage" exprGrammar "1" ("--interpret" : flags)) [["--format", "ast"], ["--format", "all"], ["--ghc-arg", "-O0"], ["--format", "xml"]]
              codes @?= replicate 4 (ExitFailure 2)
              forM_ ["ast", "all"] $ \f -> do
                (_, _, err) <- parseRun "interpret-usage" exprGrammar "1" ["--interpret", "--format", f]
                assertBool err ("--interpret does not show the AST of --format ast or all: it is the value of the actions, which the interpreter does not run; leave out --interpret, or use --format json or cbor" `isInfixOf` err)
              (code, out, _) <- parseRun "interpret-usage" exprGrammar "1" ["--interpret", "--format", "cst"]
              (code, take 5 out) @?= (ExitSuccess, "Expr@")
          , testCase "a grammar that the interpreter cannot evaluate is an error with the location" $ do
              (code, out, err) <- parseRun "interpret-keyword" "%module M\nS <- n:$[a-z]+ !{ isKeyword n }\n" "abc" ["--interpret"]
              (code, out, lines err)
                @?= ( ExitFailure 1
                    , ""
                    , [ "G.hpeg:2:18: error: the interpreter cannot evaluate the predicate !{ isKeyword n }"
                      , "peg-hs: the interpreter cannot parse with this grammar; leave out --interpret to compile the parser with ghc"
                      ]
                    )
          , testCase "a grammar with %env that reads it only in actions" $ do
              let grammar = "%module M\n%env Int\nS :: Int\nS <- 'a' { _env }\n"
              (code, out, err) <- parseRun "interpret-env" grammar "a" ["--interpret"]
              (code, out, err) @?= (ExitSuccess, "S@0..1\n  TEXT@0..1 \"a\"\n", "")
              (code', _, err') <- parseRun "interpret-env" grammar "a" ["--format", "cst"]
              code' @?= ExitFailure 1
              assertBool err' ("does not support grammars with %env" `isInfixOf` err')
          ]
      , testGroup
          "parse --interpret --ignore-predicates (ADR 0113)"
          [ testCase "ADR 0113 I5: a grammar that the interpreter accepts writes the same with and without it" $
              forM_ (zip [1 :: Int ..] [("1 + 22 + 333", []), ("1 +", []), ("22", ["--entry", "Term"]), ("1 + 2", ["--format", "json"]), ("1 +", ["--format", "json"]), ("1 + 2", ["--format", "cbor"])]) $ \(k, (input, flags)) -> do
                without <- parseJsonRun ("ignore-same-" <> show k) exprGrammar (BC.pack input) ("--interpret" : flags)
                with <- parseJsonRun ("ignore-same-" <> show k) exprGrammar (BC.pack input) (["--interpret", "--ignore-predicates"] ++ flags)
                (input, with) @?= (input, without)
          , testCase "ADR 0113 I6: a predicate that the interpreter cannot evaluate is ignored with a warning" $ do
              (code, out, err) <- parseRun "ignore-keyword" "%module M\nS <- n:$[a-z]+ !{ isKeyword n }\n" "if" ["--interpret", "--ignore-predicates"]
              (code, out, lines err) @?= (ExitSuccess, "S@0..2\n  n: TEXT@0..2 \"if\"\n", ["G.hpeg:2:18: warning: the predicate !{ isKeyword n } is ignored"])
          , testCase "ADR 0113 I6: the warning does not change the exit status nor the JSON" $ do
              (code, out, err) <- parseRun "ignore-json" "%module M\nS <- n:$[a-z]+ !{ isKeyword n } ';'\n" "if" ["--interpret", "--ignore-predicates", "--format", "json"]
              code @?= ExitFailure 1
              lines err @?= ["G.hpeg:2:18: warning: the predicate !{ isKeyword n } is ignored"]
              assertBool out ("\"errors\":[{" `isInfixOf` out)
          , testCase "ADR 0113 I13: --ignore-predicates without --interpret is a usage error" $ do
              codes <- mapM (\flags -> (\(c, _, _) -> c) <$> parseRun "ignore-usage" exprGrammar "1" ("--ignore-predicates" : flags)) [[], ["--format", "json"], ["--format", "cst"]]
              codes @?= replicate 3 (ExitFailure 2)
              (_, _, err) <- parseRun "ignore-usage" exprGrammar "1" ["--ignore-predicates"]
              assertBool err ("--ignore-predicates needs --interpret" `isInfixOf` err)
          ]
      , jsonTests
      , cborTests
      , noAstTests
      , ffiTests
      , testGroup
          "parse (ADR 0036)"
          [ goldenVsString "the AST by default" "test/golden/parse-ast.txt" (parseOut "ast" [])
          , goldenVsString "--format cst, of a grammar without %syntax" "test/golden/parse-cst.txt" (parseOut "cst" ["--format", "cst"])
          , goldenVsString "--format all" "test/golden/parse-all.txt" (parseOut "all" ["--format", "all"])
          , testCase "--entry parses with a rule of %entry" $ do
              (code, out, _) <- parseRun "entry" exprGrammar "22" ["--entry", "Term"]
              (code, out) @?= (ExitSuccess, "Num 2\n")
          , testCase "--entry of a rule not in %entry is an error" $ do
              (code, _, err) <- parseRun "entry-bad" exprGrammar "22" ["--entry", "Expr"]
              code @?= ExitFailure 1
              assertBool err ("Expr is not a rule of %entry" `isInfixOf` err)
          , testCase "an input the grammar rejects fails with the parse error" $ do
              (code, out, err) <- parseRun "reject" exprGrammar "1 +" []
              (code, out, err) @?= (ExitFailure 1, "", "1:4: expected ' ' or [0-9]\n")
          , testCase "without a Show instance, the error points to --format cst" $ do
              (code, _, err) <- parseRun "noshow" (filter (/= '\r') (replace "  deriving (Show)\n" "" exprGrammar)) "1" []
              code @?= ExitFailure 1
              assertBool err ("--format cst shows the syntax tree" `isInfixOf` err)
              (code', out', _) <- parseRun "noshow" (replace "  deriving (Show)\n" "" exprGrammar) "1" ["--format", "cst"]
              (code', take 5 out') @?= (ExitSuccess, "Expr@")
          , testCase "without ghc on PATH, an error" $ do
              dir <- treeWith "parse-noghc" [("G.hpeg", exprGrammar), ("in.txt", "1")]
              Just exe <- findExecutable "peg-hs"
              e <- getEnvironment
              (code, _, err) <- readCreateProcessWithExitCode (proc exe ["parse", "G.hpeg", "in.txt"]) {cwd = Just dir, env = Just (("PATH", dir) : [(k, v) | (k, v) <- e, k /= "PATH"])} ""
              (code, err) @?= (ExitFailure 1, "peg-hs: peg-hs parse needs ghc on PATH\n")
          , testCase "a ghc of a version that peg-runtime does not support is an error (ADR 0036)" $
              forM_ ["9.8.4", "9.16.1"] $ \v -> do
                dir <- treeWith ("parse-ghc-" <> v) [("G.hpeg", exprGrammar), ("in.txt", "1"), ("bin/ghc", "#!/bin/sh\necho " <> v <> "\n")]
                getPermissions (dir </> "bin/ghc") >>= setPermissions (dir </> "bin/ghc") . setOwnerExecutable True
                Just exe <- findExecutable "peg-hs"
                e <- getEnvironment
                (code, out, err) <- readCreateProcessWithExitCode (proc exe ["parse", "G.hpeg", "in.txt"]) {cwd = Just dir, env = Just (("PATH", dir </> "bin") : [(k, x) | (k, x) <- e, k /= "PATH"])} ""
                (code, out, err) @?= (ExitFailure 1, "", "peg-hs: peg-hs parse needs GHC 9.10, 9.12 or 9.14, the versions peg-runtime supports; ghc is " <> v <> "\n")
          , testCase "a grammar with %env is an error" $ do
              (code, _, err) <- parseRun "env" "%module M\n%env Int\nS :: ()\nS <- 'a' { () }\n" "a" []
              code @?= ExitFailure 1
              assertBool err ("does not support grammars with %env" `isInfixOf` err)
          , testCase "a verbatim block that imports a module of the user, with --ghc-arg" $ do
              dir <- treeWith "parse-user" [("lib/User/Value.hs", "module User.Value (V (..)) where\ndata V = V Int deriving (Show)\n"), ("G.hpeg", "%module G\n%{\nimport User.Value\n}%\n\nS :: V\nS <- 'a' { V 1 }\n"), ("in.txt", "a")]
              (code, out, err) <- parseIn dir ["parse", "G.hpeg", "in.txt", "--ghc-arg", "-i" <> (dir </> "lib")]
              (code, out, err) @?= (ExitSuccess, "V 1\n", "")
          , testCase "ADR 0157 I1, I2: a Sum.hs in the current directory does not replace the generated module" $ do
              expected <- adr0157Parse "adr0157-sum-empty" [] []
              expected @?= (ExitSuccess, "()\n", "")
              stray <- adr0157Parse "adr0157-sum-stray" [("Sum.hs", "module Sum where\nx = 1\n")] []
              stray @?= expected
          , testCase "ADR 0157 I1, I2: a Pretty.hs in the current directory does not replace the printer" $ do
              expected <- adr0157Parse "adr0157-pretty-empty" [] []
              expected @?= (ExitSuccess, "()\n", "")
              stray <- adr0157Parse "adr0157-pretty-stray" [("Pretty.hs", "module Pretty where\n")] []
              stray @?= expected
          , testCase "ADR 0157 I1, I2: a compilable module in the current directory is not compiled or cached" $ do
              base <- testDir
              let tag = "adr0157-poisoned"
              removePathForcibly (base </> ("parse-cache-" <> tag))
              genDir <- treeWith "adr0157-poison-gen" [("Sum.hpeg", "%module Sum\n%syntax\n\n" <> drop (length "%module Sum\n\n") adr0157Grammar)]
              (genCode, _, genErr) <- pegHsIn genDir ["gen", "Sum.hpeg"]
              assertEqual genErr ExitSuccess genCode
              generated <- TIO.readFile (genDir </> "Sum.hs")
              let original = "parse :: PegRt.Text -> PegPrelude.Either PegRt.ParseError (())\nparse peg'input ="
                  poisoned =
                    T.unpack (T.replace (T.pack original) (T.pack (replace "parse" "parseOriginal" original)) generated)
                      <> "\nparse :: PegRt.Text -> PegPrelude.Either PegRt.ParseError PegPrelude.String\nparse _ = PegPrelude.Right \"poisoned\"\n"
              assertBool "the generated parse has changed; update the test" (T.pack original `T.isInfixOf` generated)
              poisonDir <- treeWith ("adr0157-poison" </> tag) [("Sum.hpeg", adr0157Grammar), ("in.txt", "1+2"), ("Sum.hs", poisoned)]
              emptyDir <- treeWith ("adr0157-poison-empty" </> tag) [("Sum.hpeg", adr0157Grammar), ("in.txt", "1+2")]
              first <- parseIn poisonDir ["parse", "Sum.hpeg", "in.txt"]
              second <- parseIn emptyDir ["parse", "Sum.hpeg", "in.txt"]
              (first, second) @?= ((ExitSuccess, "()\n", ""), (ExitSuccess, "()\n", ""))
          , testCase "ADR 0157 I1, I2: a PegHsParse/Ast.hs in the current directory does not change the JSON" $ do
              expected@(code, out, _) <- adr0157Parse "adr0157-json-empty" [] ["--format", "json"]
              code @?= ExitSuccess
              length (lines out) @?= 1
              stray <- adr0157Parse "adr0157-json-stray" [("PegHsParse/Ast.hs", "module PegHsParse.Ast where\n")] ["--format", "json"]
              stray @?= expected
          , testCase "ADR 0157 I2: a user module in the current directory needs --ghc-arg -i." $ do
              (code, _, err) <- adr0157User "adr0157-user-implicit" "User/Value.hs" []
              code @?= ExitFailure 1
              assertBool err ("Could not find module" `isInfixOf` err)
              explicit <- adr0157User "adr0157-user-dot" "User/Value.hs" ["--ghc-arg", "-i."]
              explicit @?= (ExitSuccess, "V 1\n", "")
          , testCase "ADR 0157 I3: a relative --ghc-arg -i path is resolved from the current directory" $ do
              relative <- adr0157User "adr0157-user-relative" "lib/User/Value.hs" ["--ghc-arg", "-ilib"]
              relative @?= (ExitSuccess, "V 1\n", "")
          , testCase "ADR 0157 I4: a parser cached with mainVersion 8 is built again" $ do
              base <- testDir
              let tag = "adr0157-stale"
              removePathForcibly (base </> ("parse-cache-" <> tag))
              dir <- treeWith tag [("Sum.hpeg", adr0157Grammar), ("in.txt", "1+2")]
              (_, e) <- parseEnv tag
              real <- findExecutable "ghc-9.10.3" >>= maybe (maybe "ghc" id <$> findExecutable "ghc") pure
              (_, v, _) <- readProcessWithExitCode real ["--numeric-version"] ""
              -- The key of cacheDir in Command.Parse, with the mainVersion
              -- before ADR 0157.
              let key = intercalate "\0" [adr0157Grammar, "", "", "", showVersion version, takeWhile (not . isSpace) v, "8"]
                  stale = maybe "" id (lookup "XDG_CACHE_HOME" e) </> "peg-hs" </> "parse" </> fnv1a key
              createDirectoryIfMissing True stale
              writeFile (stale </> "parse-ast") "#!/bin/sh\necho stale\n"
              getPermissions (stale </> "parse-ast") >>= setPermissions (stale </> "parse-ast") . setOwnerExecutable True
              n0 <- compiles tag
              result <- parseIn dir ["parse", "Sum.hpeg", "in.txt"]
              n1 <- compiles tag
              (result, n1 - n0) @?= ((ExitSuccess, "()\n", ""), 1)
          , testCase "a second parse with the same grammar does not compile" $ do
              base <- testDir
              removePathForcibly (base </> "parse-cache-parse-cache")
              _ <- parseRun "cache" exprGrammar "1" []
              n1 <- compiles "parse-cache"
              _ <- parseRun "cache" exprGrammar "1 + 2" []
              n2 <- compiles "parse-cache"
              _ <- parseRun "cache" (exprGrammar <> "\n# changed\n") "1" []
              n3 <- compiles "parse-cache"
              (n2 - n1, n3 - n2) @?= (0, 1)
          , skippedWithout "../peg-runtime/src" "the embedded sources are those of peg-runtime and the pretty-printer" $ do
                files <- mapM (\(f, _) -> readFile ("../peg-runtime/src" </> f)) runtimeSources
                assertBool "run scripts/regen-fixtures.sh" (files == map snd runtimeSources)
                pretty' <- readFile "app/Pretty.hs"
                assertBool "run scripts/regen-fixtures.sh" (pretty' == prettySource)
          , testProperty "the pretty-printer keeps the tokens of show" $
              forAll genShown $ \s -> filter (not . isSpace) (pretty s) === filter (not . isSpace) s
          , testProperty "the pretty-printer indents a line at least as deep as its brackets" $
              forAll genLong $ \s -> let out = pretty s in counterexample out (all (\(d, l) -> contentColumn l >= d) (zip (depths (lines out)) (lines out)))
          , testCase "the pretty-printer indents along the brackets" $
              pretty (show [(i, replicate 3 (Just (show i))) | i <- [1 :: Int .. 3]])
                @?= unlines
                  [ "[ (1,[Just \"1\",Just \"1\",Just \"1\"])"
                  , ", (2,[Just \"2\",Just \"2\",Just \"2\"])"
                  , ", (3,[Just \"3\",Just \"3\",Just \"3\"])"
                  , "]"
                  ]
          ]
      , testGroup
          "files and UTF-8 (ADR 0045)"
          [ testCase "a missing file is one line and hints, without a backtrace, in every command" $ do
              dir <- treeWith "file-missing" [("G.hpeg", formatted), ("in.txt", "a")]
              forM_ [["gen", "nope.hpeg"], ["fmt", "nope.hpeg"], ["lint", "nope.hpeg"], ["parse", "nope.hpeg", "in.txt"]] $ \args -> do
                (code, out, err) <- pegHsIn dir args
                (code, out) @?= (ExitFailure 1, "")
                take 1 (lines err) @?= ["peg-hs: cannot read nope.hpeg: no such file"]
                assertBool err (all ("hint: " `isPrefixOf`) (drop 1 (lines err)))
                assertBool err (not ("CallStack" `isInfixOf` err || "backtrace" `isInfixOf` err || "openFile" `isInfixOf` err))
          , testCase "a missing input of parse is reported before compiling" $ do
              dir <- treeWith "file-missing-input" [("G.hpeg", formatted)]
              (code, _, err) <- pegHsIn dir ["parse", "G.hpeg", "nope.txt"]
              code @?= ExitFailure 1
              take 1 (lines err) @?= ["peg-hs: cannot read nope.txt: no such file"]
          , testCase "the hints of a missing file name a missing directory and the current directory" $ do
              dir <- treeWith "file-missing-dir" []
              (_, _, err) <- pegHsIn dir ["gen", "sub/nope.hpeg"]
              lines (withoutDir dir err)
                @?= [ "peg-hs: cannot read sub/nope.hpeg: no such file"
                    , "hint: the directory sub does not exist either"
                    , "hint: the path is relative to the current directory <dir>"
                    ]
          , testCase "a directory given to gen and parse" $ do
              dir <- treeWith "file-directory" [("sub/G.hpeg", formatted), ("in.txt", "a")]
              (code, _, err) <- pegHsIn dir ["gen", "sub"]
              code @?= ExitFailure 1
              lines err @?= ["peg-hs: cannot read sub: is a directory", "hint: peg-hs gen takes a grammar file, not a directory"]
              (code', _, err') <- pegHsIn dir ["parse", "sub", "in.txt"]
              code' @?= ExitFailure 1
              take 1 (lines err') @?= ["peg-hs: cannot read sub: is a directory"]
          , testCase "a file without permission to read" $ do
              dir <- treeWith "file-permission" [("G.hpeg", formatted)]
              let file = dir </> "G.hpeg"
              old <- getPermissions file
              bracket_ (setPermissions file emptyPermissions) (setPermissions file old) $ do
                canRead <- (True <$ readFile file) `catchIOAny` pure False
                unless canRead $ do
                  (code, _, err) <- pegHsIn dir ["gen", "G.hpeg"]
                  (code, lines err) @?= (ExitFailure 1, ["peg-hs: cannot read G.hpeg: permission denied"])
          , testCase "gen -o into a missing directory" $ do
              dir <- treeWith "file-write" [("G.hpeg", formatted)]
              (code, out, err) <- pegHsIn dir ["gen", "G.hpeg", "-o", "out/M.hs"]
              (code, out) @?= (ExitFailure 1, "")
              lines err @?= ["peg-hs: cannot write out/M.hs: directory out does not exist", "hint: peg-hs does not create directories; create out first"]
          , testCase "gen -o to a directory (ADR 0081)" $ do
              dir <- treeWith "file-write-dir" [("G.hpeg", formatted), ("out/.keep", "")]
              (code, out, err) <- pegHsIn dir ["gen", "G.hpeg", "-o", "out"]
              (code, out) @?= (ExitFailure 1, "")
              lines err @?= ["peg-hs: cannot write out: is a directory", "hint: give the path of a file to write"]
          , testCase "gen -o to a place without permission to write (ADR 0081)" $ do
              dir <- treeWith "file-write-permission" [("G.hpeg", formatted), ("ro/.keep", "")]
              withoutWrite (dir </> "ro") $ \denied -> when denied $ do
                (code, out, err) <- pegHsIn dir ["gen", "G.hpeg", "-o", "ro/M.hs"]
                (code, out) @?= (ExitFailure 1, "")
                lines err @?= ["peg-hs: cannot write ro/M.hs: permission denied"]
          , testCase "fmt reports a read-only file, and formats the others (ADR 0081)" $ do
              dir <- treeWith "file-fmt-read-only" [("A.hpeg", unformatted), ("B.hpeg", unformatted)]
              withoutWrite (dir </> "A.hpeg") $ \denied -> when denied $ do
                (code, out, err) <- pegHsIn dir ["fmt", "A.hpeg", "B.hpeg"]
                (code, out) @?= (ExitFailure 1, "")
                lines err @?= ["peg-hs: cannot write A.hpeg: permission denied"]
                readFile (dir </> "A.hpeg") >>= (@?= unformatted)
                readFile (dir </> "B.hpeg") >>= (@?= formatted)
          , testCase "label --write reports a read-only file (ADR 0081)" $ do
              dir <- treeWith "file-label-read-only" [("G.hpeg", labelGrammar)]
              withoutWrite (dir </> "G.hpeg") $ \denied -> when denied $ do
                (code, out, err) <- pegHsIn dir ["label", "--write", "G.hpeg"]
                (code, out) @?= (ExitFailure 1, "")
                lines err @?= ["peg-hs: cannot write G.hpeg: permission denied"]
                readFile (dir </> "G.hpeg") >>= (@?= labelGrammar)
          , testCase "fmt, lint and parse report a grammar that is not UTF-8 (ADR 0081)" $ do
              dir <- treeWith "file-utf8-commands" [("in.txt", "a")]
              BS.writeFile (dir </> "bad.hpeg") (BS.pack (map (fromIntegral . fromEnum) "%module M\n" ++ [0xC3, 0x28]))
              forM_ [["fmt", "bad.hpeg"], ["lint", "bad.hpeg"], ["parse", "bad.hpeg", "in.txt"]] $ \args -> do
                (code, out, err) <- pegHsIn dir args
                (code, out) @?= (ExitFailure 1, "")
                lines err @?= ["peg-hs: cannot read bad.hpeg: not UTF-8 (at byte 11)", "hint: peg-hs reads grammars and inputs as UTF-8; convert the file to UTF-8"]
          , testCase "parse reports an input that is not UTF-8 (ADR 0081)" $ do
              dir <- treeWith "file-utf8-input" [("G.hpeg", formatted)]
              BS.writeFile (dir </> "in.txt") (BS.pack [0x61, 0xFF])
              (code, out, err) <- pegHsIn dir ["parse", "G.hpeg", "in.txt"]
              (code, out) @?= (ExitFailure 1, "")
              lines err @?= ["peg-hs: cannot read in.txt: not UTF-8 (at byte 2)", "hint: peg-hs reads grammars and inputs as UTF-8; convert the file to UTF-8"]
          , testCase "fmt and lint report a missing file and go on with the others" $ do
              dir <- treeWith "file-go-on" [("B.hpeg", unformatted)]
              (code, _, err) <- pegHsIn dir ["fmt", "nope.hpeg", "B.hpeg"]
              code @?= ExitFailure 1
              take 1 (lines err) @?= ["peg-hs: cannot read nope.hpeg: no such file"]
              readFile (dir </> "B.hpeg") >>= (@?= formatted)
              (code', _, err') <- pegHsIn dir ["lint", "nope.hpeg", "B.hpeg"]
              code' @?= ExitFailure 1
              filter (not . ("hint: " `isPrefixOf`)) (lines err') @?= ["peg-hs: cannot read nope.hpeg: no such file"]
          , testCase "fmt and lint take a directory, and walk it" $ do
              dir <- treeWith "file-walk-dir" [("sub/deeper/B.hpeg", unformatted), ("A.hpeg", unformatted)]
              (code, _, _) <- pegHsIn dir ["fmt", "sub"]
              code @?= ExitSuccess
              readFile (dir </> "sub/deeper/B.hpeg") >>= (@?= formatted)
              readFile (dir </> "A.hpeg") >>= (@?= unformatted)
              (code', _, err') <- pegHsIn dir ["lint", "sub"]
              (code', err') @?= (ExitSuccess, "")
          , goldenVsString "the errors of files" "test/golden/file-errors.txt" $ do
              dir <- treeWith "file-golden" [("G.hpeg", formatted), ("sub/H.hpeg", formatted), ("bad.hpeg", "%module M\n")]
              BS.writeFile (dir </> "bad.hpeg") (BS.pack ([0x25, 0x6D, 0x0A, 0xE3, 0x81]))
              outs <-
                mapM
                  (errorsIn dir)
                  [ ["gen", "nope.hpeg"]
                  , ["gen", "sub/nope/G.hpeg"]
                  , ["gen", "sub"]
                  , ["gen", "G.hpeg", "-o", "out/M.hs"]
                  , ["gen", "bad.hpeg"]
                  , ["fmt", "nope.hpeg"]
                  , ["lint", "nope.hpeg"]
                  , ["parse", "sub", "G.hpeg"]
                  , ["parse", "G.hpeg", "nope.txt"]
                  ]
              pure (BL.pack (concat outs))
          , testCase "a file that is not UTF-8 names the byte" $ do
              dir <- treeWith "file-utf8" []
              BS.writeFile (dir </> "bad.hpeg") (BS.pack (map (fromIntegral . fromEnum) "%module M\n" ++ [0xFF]))
              (code, _, err) <- pegHsIn dir ["gen", "bad.hpeg"]
              code @?= ExitFailure 1
              take 1 (lines err) @?= ["peg-hs: cannot read bad.hpeg: not UTF-8 (at byte 11)"]
          , testCase "gen, fmt and lint read and write Japanese in the C locale" $ do
              dir <- treeWith "file-c-locale" []
              let bytes = TE.encodeUtf8 (T.pack japaneseGrammar)
              BS.writeFile (dir </> "G.hpeg") bytes
              (genCode, _, genErr) <- pegHsBytes dir cLocale ["gen", "G.hpeg", "-o", "G.hs"]
              (genCode, genErr) @?= (ExitSuccess, BS.empty)
              generated <- BS.readFile (dir </> "G.hs")
              _ <- pegHsBytes dir [] ["gen", "G.hpeg", "-o", "G-utf8.hs"]
              inUtf8 <- BS.readFile (dir </> "G-utf8.hs")
              -- The same module as in a UTF-8 locale, but for its own name.
              generated @?= replaceBytes "G-utf8.hs" "G.hs" inUtf8
              (fmtCode, _, fmtErr) <- pegHsBytes dir cLocale ["fmt", "G.hpeg"]
              (fmtCode, fmtErr) @?= (ExitSuccess, BS.empty)
              BS.readFile (dir </> "G.hpeg") >>= (@?= bytes)
              (lintCode, _, lintErr) <- pegHsBytes dir cLocale ["lint", "G.hpeg"]
              (lintCode, lintErr) @?= (ExitSuccess, BS.empty)
          , testCase "the errors of a Japanese grammar are UTF-8 in the C locale" $ do
              dir <- treeWith "file-c-locale-error" []
              BS.writeFile (dir </> "G.hpeg") (TE.encodeUtf8 (T.pack "%module M\nS :: ()\nS <- 未定義 { () }\n"))
              (code, _, err) <- pegHsBytes dir cLocale ["gen", "G.hpeg"]
              code @?= ExitFailure 1
              assertBool (show err) (TE.encodeUtf8 (T.pack "undefined rule 未定義") `BS.isInfixOf` err)
          , testCase "a byte order mark is skipped" $ do
              a <- treeWith "file-bom-a" []
              b <- treeWith "file-bom-b" []
              BS.writeFile (a </> "G.hpeg") (TE.encodeUtf8 (T.pack formatted))
              BS.writeFile (b </> "G.hpeg") (BS.pack [0xEF, 0xBB, 0xBF] <> TE.encodeUtf8 (T.pack formatted))
              _ <- pegHsIn a ["gen", "G.hpeg"]
              (code, _, err) <- pegHsIn b ["gen", "G.hpeg"]
              (code, err) @?= (ExitSuccess, "")
              ga <- BS.readFile (a </> "G.hs")
              gb <- BS.readFile (b </> "G.hs")
              ga @?= gb
          , testCase "parse reads and shows Japanese in the C locale" $ do
              dir <- treeWith "parse-c-locale" []
              BS.writeFile (dir </> "G.hpeg") (TE.encodeUtf8 (T.pack japaneseGrammar))
              BS.writeFile (dir </> "in.txt") (TE.encodeUtf8 (T.pack "あいう。"))
              (base, e) <- parseEnv "parse-c-locale"
              removePathForcibly (base </> "parse-cache-parse-c-locale")
              (code, out, err) <- pegHsBytes dir (cLocale ++ [(k, v) | (k, v) <- e, k `elem` ["PATH", "XDG_CACHE_HOME", "PEG_TEST_GHC_LOG"]]) ["parse", "G.hpeg", "in.txt", "--format", "cst"]
              (code, err) @?= (ExitSuccess, BS.empty)
              assertBool (show out) (TE.encodeUtf8 (T.pack "あいう") `BS.isInfixOf` out)
          , testCase "the output of show with text in any language is readable" $ do
              readable (show "あ1\SOH") @?= "\"あ1\\SOH\""
              readable (show ("a\\12354" :: String)) @?= show ("a\\12354" :: String)
              readable "S@0..3 TEXT \"\\12354\"" @?= "S@0..3 TEXT \"あ\""
          , testProperty "readable keeps the value of show" $
              \s -> (read (readable (show (s :: String))) :: String) === s
          , testCase "parse takes rule names that start with kanji (ADR 0053)" $ do
              dir <- treeWith "parse-kanji" []
              BS.writeFile (dir </> "G.hpeg") (TE.encodeUtf8 (T.pack "%module Example.Japanese\n%start 数式\n\n%{\nimport Data.Text (unpack)\n}%\n\n数式 :: Int\n数式 <- 左:数式 '＋' 右:数 { 左 + 右 }\n     / 数\n\n数 :: Int\n数 <- ds:$[0-9]+ { read (unpack ds) }\n"))
              BS.writeFile (dir </> "in.txt") (TE.encodeUtf8 (T.pack "1＋2"))
              (base, e) <- parseEnv "parse-kanji"
              removePathForcibly (base </> "parse-cache-parse-kanji")
              let env' = [(k, v) | (k, v) <- e, k `elem` ["PATH", "XDG_CACHE_HOME", "PEG_TEST_GHC_LOG"]]
              (code, out, err) <- pegHsBytes dir env' ["parse", "G.hpeg", "in.txt"]
              (code, out, err) @?= (ExitSuccess, TE.encodeUtf8 (T.pack "3\n"), BS.empty)
              (code', out', _) <- pegHsBytes dir env' ["parse", "--format", "cst", "G.hpeg", "in.txt"]
              code' @?= ExitSuccess
              assertBool (show out') (TE.encodeUtf8 (T.pack "数式@") `BS.isInfixOf` out')
          , testCase "the versions of GHC that parse takes" $ do
              map supportedGhc ["9.10.3", "9.12.2", "9.14.1"] @?= [True, True, True]
              map supportedGhc ["9.8.4", "9.16.1", "9.1", "10.0.1", ""] @?= replicate 5 False
          , testProperty "the first byte that is not UTF-8 is where the decoder of text fails" $
              forAll genBytes $ \bs -> case utf8ErrorOffset bs of
                Nothing -> isRight (TE.decodeUtf8' bs)
                Just i -> not (isRight (TE.decodeUtf8' bs)) && isRight (TE.decodeUtf8' (BS.take i bs))
          , testCase "the position of the byte counts the byte order mark" $
              decodeUtf8File (BS.pack [0xEF, 0xBB, 0xBF, 0x41, 0xFF]) @?= Left 5
          ]
      , testGroup
          "template calls without templates (ADR 0052)"
          [ testCase "gen and lint report the call with its position" $ do
              dir <- treeWith "template-call" [("G.hpeg", "%module M\nA :: ()\nA <- B<'x'> B { () }\n\nB :: ()\nB <- 'b' { () }\n")]
              forM_ [["gen", "G.hpeg"], ["lint", "G.hpeg"]] $ \args -> do
                (code, out, err) <- pegHsIn dir args
                (code, out) @?= (ExitFailure 1, "")
                lines err @?= ["G.hpeg:3:6: error: rule B is not a template"]
          ]
      , testGroup
          "gen (ADR 0028)"
          [ testCase "an unsafe label is a warning" $ do
              (code, _, err, written) <- genOn "warn" unsafe []
              code @?= ExitSuccess
              assertBool err ("3:11: warning: the label l may reject valid input" `isInfixOf` err)
              assertBool "the module is written" written
          , testCase "--Werror fails on a warning" $ do
              (code, _, err, written) <- genOn "werror" unsafe ["--Werror"]
              code @?= ExitFailure 1
              assertBool err ("warning:" `isInfixOf` err)
              assertBool "no module is written" (not written)
          , testCase "%safe silences the warning" $ do
              (code, _, err, _) <- genOn "safe" (unsafe <> "%safe l\n") ["--Werror"]
              code @?= ExitSuccess
              err @?= ""
          , testCase "--strip-labels writes the grammar without labels as another module" $ do
              dir <- testDir
              (code, _, _, _) <- genOn "strip" unsafe ["--strip-labels", "N", "--Werror"]
              code @?= ExitSuccess
              out <- readFile (dir </> "strip.hs")
              assertBool "module N" ("module N" `isInfixOf` out)
              assertBool "no label" (not ("labeled" `isInfixOf` out))
          , testCase "invariant 3: --strip-labels rejects an invalid module name" $ do
              (code, out, err, written) <- genOn "strip-invalid" unsafe ["--strip-labels", "invalid"]
              (code, out, written) @?= (ExitFailure 1, "", False)
              assertBool err ("the generated module name is invalid: invalid" `isInfixOf` err)
          , testCase "invariant 3: reserved export names are rejected" $ do
              forM_ ["where", "T(where)"] $ \name -> do
                (code, out, err, written) <- genOn ("export-" <> name) ("%module M\n%export " <> name <> "\nS <- 'a'\n") []
                (code, out, written) @?= (ExitFailure 1, "", False)
                assertBool err (("%export expects export items, but got " <> name) `isInfixOf` err)
          ]
      , testGroup
          "gen --export (ADR 0061)"
          [ testCase "only the names given are exported" $ do
              dir <- treeWith "export-two" [("G.hpeg", "%module M\n%syntax\nS :: ()\nS <- 'a' { () }\n")]
              (code, _, err) <- pegHsIn dir ["gen", "G.hpeg", "--export", "parseSyntax", "--export", "parse"]
              (code, err) @?= (ExitSuccess, "")
              out <- readFile (dir </> "G.hs")
              exportLines out @?= ["module M", "  ( parse", "  , parseSyntax", "  ) where"]
          , testCase "a name that the generator does not define is an error of the grammar" $ do
              dir <- treeWith "export-missing" [("G.hpeg", "%module M\nS :: ()\nS <- 'a' { () }\n")]
              (code, out, err) <- pegHsIn dir ["gen", "G.hpeg", "--export", "parseSyntax", "--export", "parse", "--export", "parseRecover"]
              (code, out) @?= (ExitFailure 1, "")
              lines err @?= ["G.hpeg:1:1: error: the generator does not define parseSyntax", "G.hpeg:1:1: error: the generator does not define parseRecover"]
              written <- doesFileExist (dir </> "G.hs")
              assertBool "no module is written" (not written)
          , testCase "with --strip-labels, the names are those of the grammar without labels" $ do
              dir <- treeWith "export-strip" [("G.hpeg", unsafe <> "%safe l\n")]
              (code, _, _) <- pegHsIn dir ["gen", "G.hpeg", "--export", "parseRecover"]
              code @?= ExitSuccess
              (code', _, err') <- pegHsIn dir ["gen", "G.hpeg", "-o", "N.hs", "--strip-labels", "N", "--export", "parseRecover"]
              code' @?= ExitFailure 1
              lines err' @?= ["G.hpeg:1:1: error: the generator does not define parseRecover"]
          , testCase "peg-hs help gen lists --export" $ do
              out <- BL.unpack <$> stdoutOf ["help", "gen"]
              assertBool out ("--export NAME" `isInfixOf` out)
          ]
      , securityTests
      , auditFixTests
      , grammarTestTests
      , importTests
      ]

-- The fixes of the security audit of 2026-11-07 (ADR 0080).
auditFixTests :: TestTree
auditFixTests =
  testGroup
    "security fixes (ADR 0080)"
    [ skippedWithout "../../docs/audits/2026-11-07-inj-module.hpeg.txt" "the grammar of the audit is an error, and gen writes nothing (SEC-05)" $ do
        grammar <- readFile "../../docs/audits/2026-11-07-inj-module.hpeg.txt"
        dir <- treeWith "sec-inj-module" [("inj-module.hpeg", grammar)]
        (code, _, err) <- pegHsIn dir ["gen", "inj-module.hpeg", "-o", "M.hs"]
        (code, lines err)
          @?= ( ExitFailure 1
              , [ "inj-module.hpeg:1:9: error: %module expects a module name, but got M (parse) where evil = 1 {-"
                , "inj-module.hpeg:2:9: error: %export expects export items, but got evil2) where evil2 = 2 {-"
                ]
              )
        doesFileExist (dir </> "M.hs") >>= assertBool "M.hs is not written" . not
    , testCase "a file name with a newline is an error, and gen writes nothing (SEC-05)" $ do
#if defined(mingw32_HOST_OS)
        pure ()
#else
        let name = "x.hpeg\nimport Evil\n--"
        dir <- treeWith "sec-file-name" [(name, "%module M\nS :: ()\nS <- 'a' { () }\n")]
        (code, _, err) <- pegHsIn dir ["gen", name, "-o", "M.hs"]
        (code, err) @?= (ExitFailure 1, name <> ":1:1: error: the file name contains a control character\n")
        doesFileExist (dir </> "M.hs") >>= assertBool "M.hs is not written" . not
#endif
    , testCase "a nesting of 100,000 groups is an error of gen, fmt and lint in 10 seconds (SEC-06)" $ do
        let deep = "%module M\nS <- " <> replicate 100000 '(' <> "'a'" <> replicate 100000 ')' <> "\n"
        dir <- treeWith "sec-deep" [("Deep.hpeg", deep)]
        r <- timeout (10 * 1000000) $ mapM (pegHsIn dir) [["gen", "Deep.hpeg", "-o", "Deep.hs"], ["fmt", "--check", "Deep.hpeg"], ["lint", "Deep.hpeg"]]
        case r of
          Nothing -> assertFailure "they did not end in 10 seconds"
          Just rs -> [(code, lines err) | (code, _, err) <- rs] @?= replicate 3 (ExitFailure 1, ["Deep.hpeg:2:262: error: the expression nests deeper than 256"])
    ]

-- The export list of a generated module: from the module line to ") where".
exportLines :: String -> [String]
exportLines code = case break (== "  ) where") (dropWhile (not . isPrefixOf "module ") (lines code)) of
  (before, end : _) -> before ++ [end]
  (before, []) -> before

-- Run an action with a file or directory without permission to write, and
-- give it whether writing is denied: a user such as root may write anyway,
-- and then the test has nothing to check. The permissions are restored.
withoutWrite :: FilePath -> (Bool -> IO ()) -> IO ()
withoutWrite path act = do
  old <- getPermissions path
  isDir <- doesDirectoryExist path
  let probe = if isDir then path </> ".probe" else path
      tryWrite = (True <$ (if isDir then writeFile probe "" >> removeFile probe else appendFile probe "")) `catchIOAny` pure False
  bracket_ (setPermissions path (setOwnerWritable False old)) (setPermissions path old) $ do
    canWrite <- tryWrite
    act (not canWrite)

catchIOAny :: IO a -> IO a -> IO a
catchIOAny act fallback = act `catchIOError'` const fallback
  where
    catchIOError' = Control.Exception.catch :: IO a -> (Control.Exception.IOException -> IO a) -> IO a

replaceBytes :: String -> String -> BS.ByteString -> BS.ByteString
replaceBytes old new = TE.encodeUtf8 . T.replace (T.pack old) (T.pack new) . TE.decodeUtf8

-- The output with <dir> for the directory, also where macOS reaches the
-- temporary directory through /private.
withoutDir :: FilePath -> String -> String
withoutDir dir = replace dir "<dir>" . replace ("/private" <> dir) "<dir>"

-- | A test of files outside this package, which a source archive does not
-- have: without them it passes and reports that it was skipped, so that
-- the run says how many were (ADR 0046).
skippedWithout :: FilePath -> TestName -> Assertion -> TestTree
skippedWithout file name act = testCaseInfo name $ do
  exists <- doesPathExist file
  if exists then "" <$ act else pure ("skipped: " <> file <> " is not in a source archive")

-- The fixes of the security audit of 2026-11-06 (ADR 0077).
securityTests :: TestTree
securityTests =
  testGroup
    "security fixes (ADR 0077)"
    [ testGroup
        "the walk of fmt and lint skips symbolic links (SEC-01)"
        [ testCase "a link to a directory outside is not followed" $ do
            root <- linkTree "sec-dir-link"
            createDirectoryLink "../outside" (root </> "repo/linked")
            assertOutsideKept root
        , testCase "a link to a file outside is not followed" $ do
            root <- linkTree "sec-file-link"
            createFileLink "../outside/Victim.hpeg" (root </> "repo/Link.hpeg")
            assertOutsideKept root
        , testCase "with a cyclic link, fmt and lint end in 10 seconds, and take each file once" $ do
            root <- linkTree "sec-loop"
            let repo = root </> "repo"
            createDirectoryLink "." (repo </> "loop")
            r <- timeout (10 * 1000000) $ (,,) <$> pegHsIn repo ["fmt", "--check"] <*> pegHsIn repo ["lint"] <*> pegHsIn repo ["fmt"]
            case r of
              Nothing -> assertFailure "fmt and lint did not end in 10 seconds"
              Just ((checkCode, checkOut, _), (lintCode, _, lintErr), (fmtCode, _, _)) -> do
                (checkCode, checkOut) @?= (ExitFailure 1, "Own.hpeg\n")
                (lintCode, lintErr) @?= (ExitSuccess, "")
                fmtCode @?= ExitSuccess
                readFile (repo </> "Own.hpeg") >>= (@?= formatted)
        , testCase "a link given by name is followed" $ do
            root <- linkTree "sec-named-file"
            createFileLink "../outside/Victim.hpeg" (root </> "repo/Link.hpeg")
            (code, _, _) <- pegHsIn (root </> "repo") ["fmt", "Link.hpeg"]
            code @?= ExitSuccess
            readFile (root </> "outside/Victim.hpeg") >>= (@?= lintedFormatted)
            pathIsSymbolicLink (root </> "repo/Link.hpeg") >>= assertBool "the link stays a link"
        , testCase "a directory given by name is walked through its link, but the links in it are not" $ do
            root <- linkTree "sec-named-dir"
            createDirectoryLink "../outside" (root </> "repo/linked")
            createDirectoryIfMissing True (root </> "far")
            writeFile (root </> "far/Far.hpeg") unformatted
            createDirectoryLink "../far" (root </> "outside/far")
            (code, out, _) <- pegHsIn (root </> "repo") ["fmt", "--check", "linked"]
            (code, out) @?= (ExitFailure 1, "linked/Victim.hpeg\n")
        ]
    , testGroup
        "the working directory of parse (SEC-03)"
        [ testCase "it is made only for its owner (0700) under umask 022" $ do
#if defined(mingw32_HOST_OS)
            pure ()
#else
            parent <- treeWith "sec-workdir-mode" []
            old <- setFileCreationMask 0o022
            work <- createWorkDir (\_ -> pure "work") parent
            _ <- setFileCreationMask old
            mode <- fileMode <$> getFileStatus work
            (mode Bits..&. 0o777) @?= 0o700
#endif
        , testCase "a name taken by a directory, a file or a link is not used, and another is made" $ do
            parent <- treeWith "sec-workdir-taken" [("taken-file", "x")]
            createDirectory (parent </> "taken-dir")
            createDirectoryLink (parent </> "taken-dir") (parent </> "taken-link")
            createFileLink (parent </> "nowhere") (parent </> "taken-dangling")
            let names = ["taken-dir", "taken-file", "taken-link", "taken-dangling", "free"]
            work <- createWorkDir (pure . (names !!)) parent
            work @?= parent </> "free"
            listDirectory (parent </> "taken-dir") >>= (@?= [])
            readFile (parent </> "taken-file") >>= (@?= "x")
            pathIsSymbolicLink (parent </> "taken-link") >>= assertBool "the link stays a link"
            doesPathExist (parent </> "nowhere") >>= assertBool "the target of the dangling link is not made" . not
        , testCase "when 100 names are taken, it fails" $ do
            parent <- treeWith "sec-workdir-full" []
            createDirectory (parent </> "taken")
            calls <- newIORef (0 :: Int)
            r <- try (createWorkDir (\_ -> modifyIORef' calls (+ 1) >> pure "taken") parent)
            case r of
              Left (_ :: IOException) -> pure ()
              Right w -> assertFailure ("made " <> w)
            readIORef calls >>= (@?= 100)
            maxAttempts @?= 100
        , testCase "it is removed after a success, a failure and an exception" $ do
            parent <- treeWith "sec-workdir-removed" []
            let names i = pure ("work-" <> show i)
            ok <- withWorkDirIn names parent (\w -> writeFile (w </> "f") "x" >> pure True)
            failed <- withWorkDirIn names parent (\w -> createDirectoryIfMissing True (w </> "src/A") >> pure False)
            thrown <- try (withWorkDirIn names parent (\w -> writeFile (w </> "f") "x" >> throwIO (userError "boom")))
            (ok, failed) @?= (True, False)
            either (\(e :: IOException) -> show e) (const "no exception") thrown @?= "user error (boom)"
            listDirectory parent >>= (@?= [])
        , testCase "parse leaves nothing in the temporary directory when GHC fails" $ do
            (_, e) <- parseEnv "sec-tmpdir"
            tmp <- treeWith "sec-tmpdir-tmp" []
            dir <- treeWith "sec-tmpdir" [("G.hpeg", filter (/= '\r') (replace "  deriving (Show)\n" "" exprGrammar)), ("in.txt", "1")]
            let env' = ("TMPDIR", tmp) : [(k, v) | (k, v) <- e, k /= "TMPDIR"]
            (code, _, _) <- readCreateProcessWithExitCode (proc "peg-hs" ["parse", "G.hpeg", "in.txt"]) {cwd = Just dir, env = Just env'} ""
            code @?= ExitFailure 1
            listDirectory tmp >>= (@?= [])
        ]
    , testGroup
        "the limits of the language server (SEC-04)"
        [ testCase "a header without its end over 64 KiB ends the server with 1, and the reason on stderr" $ do
            r <- lspUntilExit (BC.pack ("Content-Length: 2\r\nX-Padding: " <> replicate 70000 'x'))
            r @?= Just (ExitFailure 1, "peg-hs lsp: a message header longer than 65536 bytes\n")
        , testCase "a Content-Length over 64 MiB ends the server with 1, and the reason on stderr" $ do
            r <- lspUntilExit (BC.pack "Content-Length: 67108865\r\n\r\n")
            r @?= Just (ExitFailure 1, "peg-hs lsp: a message body of 67108865 bytes, longer than 67108864 bytes\n")
        ]
    ]

-- A directory with repo/Own.hpeg, unformatted, and outside/Victim.hpeg,
-- unformatted and with a warning of the linter.
linkTree :: String -> IO FilePath
linkTree name = treeWith name [("repo/Own.hpeg", unformatted), ("outside/Victim.hpeg", linted)]

-- In repo of a linkTree with a link to outside, fmt and lint without
-- arguments see Own.hpeg only, and outside/Victim.hpeg is not changed.
assertOutsideKept :: FilePath -> Assertion
assertOutsideKept root = do
  let repo = root </> "repo"
  (checkCode, checkOut, _) <- pegHsIn repo ["fmt", "--check"]
  (checkCode, checkOut) @?= (ExitFailure 1, "Own.hpeg\n")
  (lintCode, _, lintErr) <- pegHsIn repo ["lint"]
  (lintCode, lintErr) @?= (ExitSuccess, "")
  (fmtCode, _, _) <- pegHsIn repo ["fmt"]
  fmtCode @?= ExitSuccess
  readFile (repo </> "Own.hpeg") >>= (@?= formatted)
  readFile (root </> "outside/Victim.hpeg") >>= (@?= linted)

-- The grammar linted, formatted.
lintedFormatted :: String
lintedFormatted = "%module M\n\nS :: Int\nS <- 'a'? { 1 }\n  / 'b' { 2 }\n"

-- Run peg-hs lsp with bytes on its standard input, which is kept open, and
-- wait 10 seconds for it to end: its exit code and standard error, or
-- nothing if it did not end.
lspUntilExit :: BS.ByteString -> IO (Maybe (ExitCode, String))
lspUntilExit bytes = do
  (Just i, Just o, Just er, ph) <- createProcess (proc "peg-hs" ["lsp"]) {std_in = CreatePipe, std_out = CreatePipe, std_err = CreatePipe}
  mapM_ (`hSetBinaryMode` True) [i, o, er]
  -- The server may end before it has read all the bytes.
  _ <- try (BS.hPut i bytes >> hFlush i) :: IO (Either IOException ())
  r <- timeout (10 * 1000000) (waitForProcess ph)
  case r of
    Nothing -> do
      terminateProcess ph
      _ <- waitForProcess ph
      pure Nothing
    Just code -> do
      err <- BS.hGetContents er
      _ <- try (hClose i) :: IO (Either IOException ())
      pure (Just (code, BC.unpack err))

-- A grammar for the examples of peg-hs test: S ends at the end of the
-- input, so that a newline at the end of an input is rejected.
abGrammar :: String
abGrammar = "%module M\n%entry B\n\nS <- 'a' B* !.\n\nB <- 'b'\n"

-- The CST of abb with abGrammar.
abbCst :: String
abbCst = "S@0..3\n  TEXT@0..1 \"a\"\n  B@1..2\n    TEXT@1..2 \"b\"\n  B@2..3\n    TEXT@2..3 \"b\"\n"

-- Run peg-hs test in a fresh directory with abGrammar as G.hpeg and the
-- files given.
testCases :: String -> [(FilePath, String)] -> [String] -> IO (ExitCode, String, String)
testCases name files args = do
  dir <- treeWith ("test-" <> name) (("G.hpeg", abGrammar) : files)
  pegHsIn dir ("test" : args)

-- Run peg-hs test in a directory, with the PATH given and a cache of its
-- own.
testWithPath :: FilePath -> String -> [String] -> IO (ExitCode, String, String)
testWithPath dir path args = do
  Just exe <- findExecutable "peg-hs"
  e <- getEnvironment
  readCreateProcessWithExitCode (proc exe ("test" : args)) {cwd = Just dir, env = Just (("PATH", path) : ("XDG_CACHE_HOME", dir </> "cache") : [(k, v) | (k, v) <- e, k `notElem` ["PATH", "XDG_CACHE_HOME"]])} ""

-- A grammar with a predicate that the interpreter cannot evaluate.
compiledGrammar :: String
compiledGrammar = "%module M\n%{\nimport qualified Data.Text as T\n}%\n\nS <- n:$[a-z]+ &{ T.length n > 1 } !.\n"

-- A grammar that imports a library (ADR 0092), and the library.
importingGrammar, wordLibrary :: String
importingGrammar = "%module G\n%import lex/Word.hpeg\n\nS <- Word !.\n"
wordLibrary = "%library\n\nWord <- 'a'\n"

-- The tests of the libraries (ADR 0092).
importTests :: TestTree
importTests =
  testGroup
    "libraries (ADR 0092)"
    [ testCase "gen writes an error of a library at the library, by the path of the grammar" $ do
        dir <- treeWith "import-gen" [("grammar/G.hpeg", importingGrammar), ("grammar/lex/Word.hpeg", "%library\n\nWord <- 'a' Missing\n")]
        (code, _, err) <- pegHsIn dir ["gen", "grammar/G.hpeg"]
        code @?= ExitFailure 1
        err @?= "grammar/lex/Word.hpeg:3:13: error: undefined rule Missing\n"
    , testCase "ADR 0096: gen names the files of a template call and a continuation" $ do
        let tmpl = "%module M\n%import lex/Lib.hpeg\n\nS :: Int\nS <- O<'a'>\n"
            arg = "%module M\n%import lex/Q.hpeg\n\nS :: ()\nS <- P<('a' ('b' ^l))> { () }\n"
            lib = "%library\n\nO<p> :: Int\n\nO<p> <- p\n"
            q = "%library\n\nP<x> :: ()\nP<x> <- x? 'a' { () }\n"
        dir <- treeWith "import-embedded-positions" [("g/Tmpl.hpeg", tmpl), ("g/Arg.hpeg", arg), ("g/lex/Lib.hpeg", lib), ("g/lex/Q.hpeg", q)]
        (code, _, err) <- pegHsIn dir ["gen", "g/Tmpl.hpeg"]
        code @?= ExitFailure 1
        err @?= "g/lex/Lib.hpeg:5:9: error: an alternative without an action must have exactly one element with a value, but it has none (in the template O, expanded at g/Tmpl.hpeg:5:6)\n"
        (warnCode, _, warn) <- pegHsIn dir ["gen", "g/Arg.hpeg"]
        warnCode @?= ExitSuccess
        warn @?= "g/Arg.hpeg:5:14: warning: the label l may reject valid input: where it fails, the parse can continue at g/lex/Q.hpeg:4:12\n"
    , testCase "gen generates a grammar with a library, and a library is not a grammar to generate" $ do
        dir <- treeWith "import-gen-ok" [("G.hpeg", importingGrammar), ("lex/Word.hpeg", wordLibrary)]
        (code, _, err) <- pegHsIn dir ["gen", "G.hpeg"]
        (code, err) @?= (ExitSuccess, "")
        hs <- readFile (dir </> "G.hs")
        assertBool "the module has the rule of the library" ("rule'Word" `isInfixOf` hs)
        r <- pegHsIn dir ["gen", "lex/Word.hpeg"]
        r @?= (ExitFailure 1, "", "lex/Word.hpeg:1:1: error: missing %module directive\n")
    , testCase "gen does not read a library through a symbolic link" $ do
        dir <- treeWith "import-link" [("G.hpeg", importingGrammar), ("outside/Word.hpeg", wordLibrary)]
        createDirectoryLink (dir </> "outside") (dir </> "lex")
        r <- pegHsIn dir ["gen", "G.hpeg"]
        r @?= (ExitFailure 1, "", "G.hpeg:2:1: error: cannot import lex/Word.hpeg: it is a symbolic link\n")
    , testCase "parse --interpret reads the library" $ do
        dir <- treeWith "import-interpret" [("G.hpeg", importingGrammar), ("lex/Word.hpeg", wordLibrary), ("in.txt", "a")]
        r <- pegHsIn dir ["parse", "--interpret", "G.hpeg", "in.txt"]
        r @?= (ExitSuccess, "S@0..1\n  Word@0..1\n    TEXT@0..1 \"a\"\n", "")
    , testCase "parse compiles the parser again after a change of the library only" $ do
        dir <- treeWith "import-parse" [("G.hpeg", importingGrammar), ("lex/Word.hpeg", wordLibrary), ("in.txt", "a")]
        -- A cache of an earlier run would have both parsers.
        (base, _) <- parseEnv "import-parse"
        removePathForcibly (base </> "parse-cache-import-parse")
        before <- compiles "import-parse"
        r1 <- parseIn dir ["parse", "--format", "cst", "G.hpeg", "in.txt"]
        r1 @?= (ExitSuccess, "S@0..1\n  Word@0..1\n    TEXT@0..1 \"a\"\n", "")
        writeFile (dir </> "lex" </> "Word.hpeg") "%library\n\nWord <- 'b'\n"
        (code, _, err) <- parseIn dir ["parse", "--format", "cst", "G.hpeg", "in.txt"]
        (code, err) @?= (ExitFailure 1, "1:1: expected 'b'\n")
        after <- compiles "import-parse"
        after - before @?= 2
    , testCase "lint warns about a library once, at the library" $ do
        dir <- treeWith "import-lint" [("G.hpeg", importingGrammar), ("lex/Word.hpeg", "%library\n\nWord <- x:$'a' { () }\n")]
        (code, _, err) <- pegHsIn dir ["lint"]
        code @?= ExitFailure 1
        lines err @?= ["lex/Word.hpeg:3:9: warning: the binding x is not used [unused-binding]; remove x:"]
    , testCase "label --write does not change the library" $ do
        let lib = "%library\n\nWord <- 'a' 'b'\n"
        dir <- treeWith "import-label" [("G.hpeg", "%module G\n%import lex/Word.hpeg\n\nS <- 'x' Word !.\n"), ("lex/Word.hpeg", lib)]
        (code, out, err) <- pegHsIn dir ["label", "--write", "G.hpeg"]
        (code, err) @?= (ExitSuccess, "")
        out @?= "G.hpeg:4:10: ^S_Word\n"
        readFile (dir </> "lex" </> "Word.hpeg") >>= (@?= lib)
    , testCase "fmt formats a library" $ do
        dir <- treeWith "import-fmt" [("lex/Word.hpeg", "%library\nWord<-'a'\n")]
        r <- pegHsIn dir ["fmt", "lex/Word.hpeg"]
        r @?= (ExitSuccess, "", "")
        readFile (dir </> "lex" </> "Word.hpeg") >>= (@?= wordLibrary)
        r' <- pegHsIn dir ["fmt", "--check"]
        r' @?= (ExitSuccess, "", "")
    , testCase "test parses the examples with the library" $ do
        dir <- treeWith "import-test" [("G.hpeg", importingGrammar), ("lex/Word.hpeg", wordLibrary), ("G.cases/a.in", "a"), ("G.cases/a.cst", "S@0..1\n  Word@0..1\n    TEXT@0..1 \"a\"\n")]
        r <- pegHsIn dir ["test"]
        r @?= (ExitSuccess, "1 passed, 0 failed\n", "")
    ]

-- The tests of peg-hs test (ADR 0091).
grammarTestTests :: TestTree
grammarTestTests =
  testGroup
    "test (ADR 0091)"
    [ goldenVsString "peg-hs help test" "test/golden/help-test.txt" (stdoutOf ["help", "test"])
    , testCase "the list of the commands has test" $ do
        out <- BL.unpack <$> stdoutOf ["help"]
        assertBool out (any ("  test " `isPrefixOf`) (lines out))
    , testCase "an accepted example whose CST matches passes, and passed examples are not shown" $ do
        r <- testCases "accept-ok" [("G.cases/ok.in", "abb"), ("G.cases/ok.cst", abbCst)] []
        r @?= (ExitSuccess, "1 passed, 0 failed\n", "")
    , testCase "a different line of the CST fails with the file, the line, and both lines" $ do
        r <- testCases "accept-diff" [("G.cases/ok.in", "abb"), ("G.cases/ok.cst", replace "  B@1..2" "  B@1..3" abbCst)] []
        r @?= (ExitFailure 1, unlines ["G.cases/ok.cst:3: the syntax tree differs", "  expected:     B@1..3", "  actual:       B@1..2", "0 passed, 1 failed"], "")
    , testCase "an expectation that ends first, and a result that ends first, show (end of file)" $ do
        r1 <- testCases "accept-short" [("G.cases/ok.in", "abb"), ("G.cases/ok.cst", unlines (take 2 (lines abbCst)))] []
        r1 @?= (ExitFailure 1, unlines ["G.cases/ok.cst:3: the syntax tree differs", "  expected:   (end of file)", "  actual:       B@1..2", "0 passed, 1 failed"], "")
        r2 <- testCases "accept-long" [("G.cases/ok.in", "abb"), ("G.cases/ok.cst", abbCst <> "  TEXT@3..4 \"c\"\n")] []
        r2 @?= (ExitFailure 1, unlines ["G.cases/ok.cst:7: the syntax tree differs", "  expected:     TEXT@3..4 \"c\"", "  actual:     (end of file)", "0 passed, 1 failed"], "")
    , testCase "a rejected example whose error matches passes, and one whose position or expected differs fails" $ do
        r1 <- testCases "reject-ok" [("G.cases/nl.in", "abb\n"), ("G.cases/nl.err", "1:4: expected 'b'\n")] []
        r1 @?= (ExitSuccess, "1 passed, 0 failed\n", "")
        r2 <- testCases "reject-diff" [("G.cases/nl.in", "abb\n"), ("G.cases/nl.err", "1:3: expected 'b'\n")] []
        r2 @?= (ExitFailure 1, unlines ["G.cases/nl.err: the error differs", "  expected:   1:3: expected 'b'", "  actual:     1:4: expected 'b'", "0 passed, 1 failed"], "")
        r3 <- testCases "reject-expected" [("G.cases/nl.in", "abb\n"), ("G.cases/nl.err", "1:4: expected 'c'\n")] []
        r3 @?= (ExitFailure 1, unlines ["G.cases/nl.err: the error differs", "  expected:   1:4: expected 'c'", "  actual:     1:4: expected 'b'", "0 passed, 1 failed"], "")
    , testCase "an empty .err passes with a rejection at any position" $ do
        r <- testCases "reject-empty" [("G.cases/nl.in", "abb\n"), ("G.cases/nl.err", ""), ("G.cases/x.in", "x"), ("G.cases/x.err", "")] []
        r @?= (ExitSuccess, "2 passed, 0 failed\n", "")
    , testCase ".err for an accepted input, and .cst for a rejected input, fail" $ do
        r <- testCases "swapped" [("G.cases/nl.in", "abb\n"), ("G.cases/nl.cst", abbCst), ("G.cases/ok.in", "abb"), ("G.cases/ok.err", "")] []
        r @?= (ExitFailure 1, unlines ["G.cases/nl.cst: expected acceptance, but 1:4: expected 'b'", "G.cases/ok.err: expected a rejection, but the input was accepted", "0 passed, 2 failed"], "")
    , testCase "a newline at the end of an expectation does not count" $ do
        r <- testCases "newline" [("G.cases/ok.in", "abb"), ("G.cases/ok.cst", init abbCst), ("G.cases/nl.in", "abb\n"), ("G.cases/nl.err", "1:4: expected 'b'")] []
        r @?= (ExitSuccess, "2 passed, 0 failed\n", "")
    , testCase "the newline at the end of an input is part of it, and a byte order mark is skipped" $ do
        dir <- treeWith "test-bom" [("G.hpeg", abGrammar), ("G.cases/ok.cst", abbCst), ("G.cases/nl.cst", abbCst)]
        BS.writeFile (dir </> "G.cases/ok.in") (BS.pack [0xEF, 0xBB, 0xBF] <> BC.pack "abb")
        BS.writeFile (dir </> "G.cases/nl.in") (BC.pack "abb\n")
        r <- pegHsIn dir ["test"]
        r @?= (ExitFailure 1, unlines ["G.cases/nl.cst: expected acceptance, but 1:4: expected 'b'", "1 passed, 1 failed"], "")
    , testCase "an input without an expectation fails, and points to --accept" $ do
        r <- testCases "no-expectation" [("G.cases/new.in", "abb")] []
        r @?= (ExitFailure 1, unlines ["G.cases/new.in: no expectation; run peg-hs test --accept to record the result", "0 passed, 1 failed"], "")
    , testCase "errors of the layout: both expectations, an expectation without an input, a directory not in %entry, a directory in a directory" $ do
        r <-
          testCases
            "layout"
            [ ("G.cases/both.in", "abb")
            , ("G.cases/both.cst", abbCst)
            , ("G.cases/both.err", "")
            , ("G.cases/lost.cst", abbCst)
            , ("G.cases/lost.err", "")
            , ("G.cases/C/c.in", "c")
            , ("G.cases/B/deeper/b.in", "b")
            , ("G.cases/ok.in", "abb")
            , ("G.cases/ok.cst", abbCst)
            ]
            []
        r
          @?= ( ExitFailure 1
              , "1 passed, 0 failed\n"
              , unlines
                  [ "peg-hs: G.cases/both.in: both both.cst and both.err are given; keep the one that is expected"
                  , "peg-hs: G.cases/lost.cst: there is no input lost.in for this expectation"
                  , "peg-hs: G.cases/lost.err: there is no input lost.in for this expectation"
                  , "peg-hs: G.cases/B/deeper: a directory in the examples of the rule B; put its examples in G.cases/B"
                  , "peg-hs: G.cases/C: C is not a rule of %entry; the examples of a rule of %entry go in the directory of its name"
                  ]
              )
    , testCase "files of other extensions are ignored" $ do
        r <- testCases "other-files" [("G.cases/README.md", "# examples\n"), ("G.cases/ok.in", "abb"), ("G.cases/ok.cst", abbCst), ("G.cases/notes.txt", "")] []
        r @?= (ExitSuccess, "1 passed, 0 failed\n", "")
    , testCase "the examples in NAME.cases/RULE are parsed with the rule of %entry" $ do
        r <- testCases "entry" [("G.cases/B/b.in", "b"), ("G.cases/B/b.cst", "B@0..1\n  TEXT@0..1 \"b\"\n"), ("G.cases/B/bb.in", "bb"), ("G.cases/B/bb.err", "")] []
        r @?= (ExitSuccess, "2 passed, 0 failed\n", "")
    , testCase "--accept writes the expectations, swaps them, keeps an empty .err and a matching file" $ do
        dir <-
          treeWith
            "test-accept"
            [ ("G.hpeg", abGrammar)
            , ("G.cases/new.in", "abb")
            , ("G.cases/newerr.in", "abb\n")
            , ("G.cases/swap.in", "abb")
            , ("G.cases/swap.err", "1:1: expected 'x'\n")
            , ("G.cases/empty.in", "x")
            , ("G.cases/empty.err", "")
            , ("G.cases/same.in", "abb")
            , ("G.cases/same.cst", init abbCst)
            ]
        before <- getModificationTime (dir </> "G.cases/same.cst")
        threadDelay 20000
        r <- pegHsIn dir ["test", "--accept"]
        r @?= (ExitSuccess, unlines ["wrote G.cases/new.cst", "wrote G.cases/newerr.err", "wrote G.cases/swap.cst", "removed G.cases/swap.err"], "")
        contents <- mapM (readFile . (dir </>)) ["G.cases/new.cst", "G.cases/newerr.err", "G.cases/swap.cst", "G.cases/empty.err", "G.cases/same.cst"]
        contents @?= [abbCst, "1:4: expected 'b'\n", abbCst, "", init abbCst]
        doesFileExist (dir </> "G.cases/swap.err") >>= (@?= False)
        after <- getModificationTime (dir </> "G.cases/same.cst")
        after @?= before
        r' <- pegHsIn dir ["test"]
        r' @?= (ExitSuccess, "5 passed, 0 failed\n", "")
    , testCase "without arguments, the grammars without NAME.cases are skipped; a grammar named without it is an error" $ do
        dir <- treeWith "test-discovery" [("G.hpeg", abGrammar), ("G.cases/ok.in", "abb"), ("G.cases/ok.cst", abbCst), ("sub/H.hpeg", abGrammar), ("sub/I.hpeg", abGrammar), ("sub/I.cases/x.in", "x"), ("sub/I.cases/x.err", "")]
        r <- pegHsIn dir ["test"]
        r @?= (ExitSuccess, "2 passed, 0 failed\n", "")
        r' <- pegHsIn dir ["test", "sub"]
        r' @?= (ExitSuccess, "1 passed, 0 failed\n", "")
        r'' <- pegHsIn dir ["test", "sub/H.hpeg"]
        r'' @?= (ExitFailure 1, "0 passed, 0 failed\n", "peg-hs: sub/H.hpeg has no examples: the directory sub/H.cases does not exist\n")
    , testCase "a grammar that the interpreter can parse with needs no ghc" $ do
        dir <- treeWith "test-noghc" [("G.hpeg", abGrammar), ("G.cases/ok.in", "abb"), ("G.cases/ok.cst", abbCst)]
        r <- testWithPath dir dir []
        r @?= (ExitSuccess, "1 passed, 0 failed\n", "")
        doesPathExist (dir </> "cache") >>= (@?= False)
    , testCase "a grammar that the interpreter cannot parse with is compiled" $ do
        dir <- treeWith "test-compiled" [("G.hpeg", compiledGrammar), ("G.cases/ok.in", "ab"), ("G.cases/ok.cst", "S@0..2\n  n: TEXT@0..2 \"ab\"\n"), ("G.cases/short.in", "a"), ("G.cases/short.err", "")]
        r <- parseIn dir ["test"]
        r @?= (ExitSuccess, "2 passed, 0 failed\n", "")
    , testCase "without ghc, a grammar that the interpreter cannot parse with is an error, in the words of parse" $ do
        dir <- treeWith "test-compiled-noghc" [("G.hpeg", compiledGrammar), ("G.cases/ok.in", "ab"), ("G.cases/ok.cst", "S@0..2\n  n: TEXT@0..2 \"ab\"\n")]
        r <- testWithPath dir dir []
        r @?= (ExitFailure 1, "0 passed, 0 failed\n", "peg-hs: peg-hs test needs ghc on PATH\n")
    , testCase "a grammar with %env is an error unless the interpreter can parse with it" $ do
        dir <- treeWith "test-env" [("G.hpeg", "%module M\n%env Int\n%{\nimport qualified Data.Text as T\n}%\n\nS <- n:$[a-z]+ &{ T.length n > _env }\n"), ("G.cases/ok.in", "ab"), ("G.cases/ok.err", "")]
        (code, out, err) <- parseIn dir ["test"]
        (code, out) @?= (ExitFailure 1, "0 passed, 0 failed\n")
        assertBool err ("peg-hs: G.hpeg: the interpreter cannot parse with this grammar, and peg-hs test does not compile grammars with %env" `elem` lines err)
        dir' <- treeWith "test-env-actions" [("G.hpeg", "%module M\n%env Int\nS :: Int\nS <- 'a' { _env }\n"), ("G.cases/ok.in", "a"), ("G.cases/ok.cst", "S@0..1\n  TEXT@0..1 \"a\"\n")]
        r <- pegHsIn dir' ["test"]
        r @?= (ExitSuccess, "1 passed, 0 failed\n", "")
    , skippedWithout "../../conformance/data/json/test_parsing" "the interpreter and the compiled parser write the same expectations for JSONTestSuite" $ do
        src <- TIO.readFile "../../conformance/json/Json.hpeg"
        (g, an) <- case parseGrammar src >>= expandTemplates >>= \g -> (,) g <$> check g of
          Left ds -> assertFailure (show ds)
          Right x -> pure x
        ip <- either (assertFailure . show) pure (interpreter g an)
        program <- findExecutable "ghc-9.10.3" >>= maybe (maybe "ghc" id <$> findExecutable "ghc") pure
        (_, v, _) <- readProcessWithExitCode program ["--numeric-version"] ""
        base <- testDir
        Just compiled <- compiledWay (Ghc program (takeWhile (not . isSpace) v)) (base </> "parse-cache-json") "Json.hpeg" g src [] [] [Nothing]
        let dir = "../../conformance/data/json/test_parsing"
        names <- sort <$> listDirectory dir
        inputs <- forM names $ \n -> (,) n . decodeUtf8File <$> BS.readFile (dir </> n)
        let texts = [(n, t) | (n, Right t) <- inputs]
        assertBool "most inputs are UTF-8" (length texts > 250)
        diffs <- forM texts $ \(n, t) -> do
          a <- outcomeOf (interpretedWay ip) Nothing (dir </> n) t
          b <- outcomeOf compiled Nothing (dir </> n) t
          pure [(n, expectationText <$> a, expectationText <$> b) | a /= b]
        take 1 (concat diffs) @?= []
    , testCase "examples still pass after peg-hs label --write" $ do
        dir <- treeWith "test-label" [("G.hpeg", labelGrammar), ("G.cases/list.in", "[1,22,3]"), ("G.cases/open.in", "[1,"), ("G.cases/open.err", ""), ("G.cases/tail.in", "[1]x"), ("G.cases/tail.err", "")]
        (code, _, _) <- pegHsIn dir ["test", "--accept"]
        code @?= ExitSuccess
        (code', _, _) <- pegHsIn dir ["label", "--write", "G.hpeg"]
        code' @?= ExitSuccess
        labelled <- readFile (dir </> "G.hpeg")
        assertBool labelled ("^List_" `isInfixOf` labelled)
        r <- pegHsIn dir ["test"]
        r @?= (ExitSuccess, "3 passed, 0 failed\n", "")
    , testCase "an unknown option is a usage error that points to peg-hs help test" $ do
        (code, _, err) <- testCases "usage" [] ["--frobnicate"]
        code @?= ExitFailure 2
        assertBool err ("Run peg-hs help test for its usage." `isInfixOf` err)
    , testCase "an error in the grammar fails with 1, as FILE:LINE:COLUMN: error:" $ do
        dir <- treeWith "test-broken" [("G.hpeg", "%module M\nS <- Missing\n"), ("G.cases/x.in", "x")]
        (code, _, err) <- pegHsIn dir ["test"]
        code @?= ExitFailure 1
        assertBool err ("G.hpeg:2:6: error: undefined rule Missing" `elem` lines err)
    ]

-- The JSON of peg-hs parse (ADR 0105) -------------------------------------------

-- Run peg-hs parse on a grammar and the bytes of an input in a fresh
-- directory, with the ghc and the cache of parseEnv, and take the output as
-- bytes.
parseJsonRun :: String -> String -> BS.ByteString -> [String] -> IO (ExitCode, BS.ByteString, BS.ByteString)
parseJsonRun name grammar input flags = do
  dir <- treeWith ("json-" <> name) [("G.hpeg", grammar)]
  BS.writeFile (dir </> "in.txt") input
  (_, e) <- parseEnv (takeFileName dir)
  pegHsBytes dir e (["parse", "G.hpeg", "in.txt"] ++ flags)

-- The grammar of packages/peg-codegen/test/fixtures/Generated.hpeg (ADR
-- 0075): Expr and Atom have generated types, and Num and Paren inferred
-- ones.
generatedGrammar :: String
generatedGrammar =
  unlines
    [ "%module Fixture.Generated"
    , "%entry Atom"
    , "%entry Paren"
    , ""
    , "Expr <- Expr '+' Sp Atom"
    , "     / Atom"
    , ""
    , "Sp <- ' '*"
    , ""
    , "Num <- $[0-9]+ Sp"
    , ""
    , "Paren <- '(' Sp Expr ')' Sp"
    , ""
    , "Atom <- Num"
    , "     / Paren"
    ]

-- An inferred rule whose alternatives have values of different shapes: a
-- capture, and the value of a rule with a type annotation (ADR 0108 I1).
inferredWithAnnotated :: String
inferredWithAnnotated = unlines ["%module M", "%{", "import Data.Text (Text)", "}%", "S <- $'a' / B", "B :: Text", "B <- s:$'b' { s }"]

-- The inputs of the table of ADR 0105: a name, the invariants of later ADRs
-- that the input checks besides (ADR 0108), the grammar, the input, the
-- options, and what the JSON must be besides the invariants.
jsonCases :: [(String, [String], String, BS.ByteString, [String], L.Value -> Assertion)]
jsonCases =
  [ ( "the empty input"
    , []
    , "%module M\nS <- 'a'*\n"
    , BC.pack ""
    , []
    , \v -> do
        path' ["cst", "children"] v @?= Just (L.Array [])
        (path' ["cst", "range", "start", "offset"] v, path' ["cst", "range", "end", "offset"] v) @?= (Just (L.int 0), Just (L.int 0))
        member' "errors" v @?= Just (L.Array [])
    )
  , ("an inferred rule whose values may come from a rule with a type annotation, a capture", ["ADR 0108 I1"], inferredWithAnnotated, BC.pack "a", [], \v -> member' "ast" v @?= Just L.Null)
  , ("an inferred rule whose values may come from a rule with a type annotation, the rule", ["ADR 0108 I1"], inferredWithAnnotated, BC.pack "b", [], \v -> member' "ast" v @?= Just L.Null)
  , ("a grammar with type annotations", [], exprGrammar, BC.pack "1 + 22 + 333", [], \v -> member' "ast" v @?= Just L.Null)
  , ("Generated.hpeg", [], generatedGrammar, BC.pack "1+(2 + 3)", [], \v -> path' ["ast", "constructor"] v @?= Just (str "Expr1"))
  , ("Generated.hpeg, an entry with an inferred type", [], generatedGrammar, BC.pack "( 4 )", ["--entry", "Paren"], \v -> path' ["ast", "constructor"] v @?= Just (str "Expr2"))
  , ( "a character that the grammar does not read, in the middle"
    , ["ADR 0108 I2"]
    , exprGrammar
    , BC.pack "1 + 2x2"
    , []
    , \v -> do
        path' ["cst", "kind"] v @?= Just (str "Expr")
        fmap (map (member' "type")) (path' ["cst", "children"] v >>= L.asArray) @?= Just [Just (str "rule"), Just (str "error")]
        -- The ERROR node is the last child, and holds the rest from 5 on.
        fmap (map (\c -> (member' "kind" c, path' ["range", "start", "offset"] c, path' ["range", "end", "offset"] c)) . take 1 . reverse) (path' ["cst", "children"] v >>= L.asArray)
          @?= Just [(Just (str "ERROR"), Just (L.int 5), Just (L.int 7))]
        fmap length (member' "errors" v >>= L.asArray) @?= Just 1
        member' "ast" v @?= Just L.Null
    )
  , ( "a start rule that fails"
    , ["ADR 0108 I2"]
    , exprGrammar
    , BC.pack "x1 + 2"
    , []
    , \v -> do
        (path' ["cst", "type"] v, path' ["cst", "kind"] v, path' ["cst", "range", "start", "offset"] v, path' ["cst", "range", "end", "offset"] v) @?= (Just (str "error"), Just (str "ERROR"), Just (L.int 0), Just (L.int 6))
        fmap length (member' "errors" v >>= L.asArray) @?= Just 1
    )
  , ( "a label with a recovery rule"
    , []
    , unlines ["%module M", "%recover semi SkipSemi", "S <- Item*", "Item <- '(' Word (';' ^semi) ')' / Word ';'", "Word <- $[ab]+ ' '?", "SkipSemi <- (!';' .)* ';'?"]
    , BC.pack "(a b;)"
    , []
    , \v -> do
        path' ["cst", "kind"] v @?= Just (str "S")
        (member' "errors" v >>= L.asArray >>= mapM (member' "label")) @?= Just [str "semi"]
        member' "ast" v @?= Just L.Null
    )
  , ("a start rule with an action", [], "%module M\nS :: Int\nS <- 'a' { 1 }\n", BC.pack "a", [], \v -> (member' "ast" v, path' ["cst", "kind"] v) @?= (Just L.Null, Just (str "S")))
  , ( "a generated type with values of a rule with a type annotation"
    , []
    , "%module M\nS <- N ',' N* ',' $'x'\nN :: Int\nN <- 'n' { 1 }\n"
    , BC.pack "n,nn,x"
    , []
    , \v -> path' ["ast", "fields"] v @?= Just (L.Array [L.Null, L.Array [L.Null, L.Null], str "x"])
    )
  , ( "the values of ? and *"
    , []
    , "%module M\nS <- A? ',' B*\nA <- $'a'\nB <- $'b'\n"
    , BC.pack "a,bb"
    , []
    , \v -> path' ["ast", "fields"] v @?= Just (L.Array [str "a", L.Array [str "b", str "b"]])
    )
  , ("Nothing and the empty list", [], "%module M\nS <- A? ',' B*\nA <- $'a'\nB <- $'b'\n", BC.pack ",", [], \v -> path' ["ast", "fields"] v @?= Just (L.Array [L.Null, L.Array []]))
  , ("a grammar with %syntax", [], "%module M\n%syntax\nS <- A ',' $'x'\nA <- $'a'\n", BC.pack "a,x", [], \v -> (member' "ast" v, path' ["cst", "kind"] v) @?= (Just L.Null, Just (str "S")))
  , ( "a character of three bytes, a tab and a newline, with %tabstop 4"
    , []
    , "%module M\n%tabstop 4\nS <- C*\nC <- .\n"
    , TE.encodeUtf8 (T.pack "\12354\tb\nc")
    , []
    , \v -> do
        let start k = path' ["cst", "children"] v >>= L.asArray >>= \cs -> lookup k (zip [0 :: Int ..] cs) >>= path' ["range", "start"]
        start 2 @?= Just (obj [("offset", L.int 4), ("line", L.int 1), ("column", L.int 3)])
        start 4 @?= Just (obj [("offset", L.int 6), ("line", L.int 2), ("column", L.int 1)])
    )
  , ( "a rule of %token"
    , []
    , "%module M\n%syntax\n%token W\nS <- W (' ' W)*\nW <- [a-z]+\n"
    , BC.pack "ab cd"
    , []
    , \v -> (path' ["cst", "children"] v >>= L.asArray >>= mapM (\c -> (,) <$> member' "type" c <*> member' "kind" c))
        @?= Just [(str "token", str "W"), (str "token", str "TEXT"), (str "token", str "W")]
    )
  , ( "an input with a byte order mark"
    , []
    , "%module M\nS <- 'a' 'b'\n"
    , BS.pack [0xEF, 0xBB, 0xBF, 0x61, 0x62]
    , []
    , \v -> (path' ["cst", "range", "end", "offset"] v, fmap (map (member' "text")) (path' ["cst", "children"] v >>= L.asArray)) @?= (Just (L.int 2), Just [Just (str "ab")])
    )
  ]

-- What is wrong with the output of --format json, by the invariants: I6,
-- one line of JSON; I5, the exit status is 0 exactly without errors, and
-- the AST is null with errors; I3, the ranges of the tree.
jsonProblem :: ExitCode -> BS.ByteString -> BS.ByteString -> Either String L.Value
jsonProblem code out err
  | not (BS.null err) = Left ("I5: standard error: " <> show err)
  | BC.count '\n' out /= 1 || not (BC.pack "\n" `BS.isSuffixOf` out) = Left "I6: not one line"
  | otherwise = case L.parseJson (TE.decodeUtf8 (BS.init out)) of
      Nothing -> Left "I6: not JSON"
      Just v -> case (member' "errors" v >>= L.asArray, member' "ast" v, member' "cst" v) of
        (Just errs, Just ast, Just cst)
          | null errs /= (code == ExitSuccess) -> Left "I5: the exit status and the errors"
          | not (null errs) && ast /= L.Null -> Left "I5: an AST with errors"
          | code `notElem` [ExitSuccess, ExitFailure 1] -> Left "I5: the exit status"
          | not (rangesOk cst) -> Left "I3: the ranges of the tree"
          | otherwise -> Right v
        _ -> Left "the members of the object"
  where
    rangesOk e = case (member' "type" e >>= L.asText, offsets e) of
      (Just tok, Just (s, end)) | tok == T.pack "token" -> s <= end && fmap (BS.length . TE.encodeUtf8) (member' "text" e >>= L.asText) == Just (end - s)
      (Just _, Just (s, end)) -> case member' "children" e >>= L.asArray of
        Just kids -> s <= end && chain s end kids && all rangesOk kids
        Nothing -> False
      _ -> False
    chain s end [] = s == end
    chain s end (k : ks) = case offsets k of
      Just (ks', ke) -> ks' == s && chain ke end ks
      Nothing -> False
    offsets e = (,) <$> (path' ["range", "start", "offset"] e >>= L.asInt) <*> (path' ["range", "end", "offset"] e >>= L.asInt)

-- The CST of the JSON in the form of debugTree, as --format cst writes it.
cstText :: L.Value -> String
cstText = unlines . go 0
  where
    go :: Int -> L.Value -> [String]
    go depth e =
      readable
        ( replicate (2 * depth) ' '
            <> maybe "" (\l -> T.unpack l <> ": ") (member' "label" e >>= L.asText)
            <> maybe "" T.unpack (member' "kind" e >>= L.asText)
            <> "@"
            <> maybe "" show (path' ["range", "start", "offset"] e >>= L.asInt)
            <> ".."
            <> maybe "" show (path' ["range", "end", "offset"] e >>= L.asInt)
            <> maybe "" (\t -> " " <> show (T.unpack t)) (member' "text" e >>= L.asText)
        )
        : concatMap (go (depth + 1)) (maybe [] id (member' "children" e >>= L.asArray))

-- Members of the JSON by their names, without OverloadedStrings.
path' :: [String] -> L.Value -> Maybe L.Value
path' = L.path . map T.pack

member' :: String -> L.Value -> Maybe L.Value
member' = L.member . T.pack

str :: String -> L.Value
str = L.String . T.pack

obj :: [(String, L.Value)] -> L.Value
obj ms = L.object [(T.pack k, v) | (k, v) <- ms]

jsonTests :: TestTree
jsonTests =
  testGroup
    "parse --format json (ADR 0105)"
    [ goldenVsString "ADR 0105 I2, I4: a grammar with type annotations" "test/golden/parse-json.txt" (parseOut "json" ["--format", "json"])
    , goldenVsString "ADR 0105 I2, I4: Generated.hpeg" "test/golden/parse-json-generated.txt" $
        (\(_, out, err) -> BL.fromStrict (out <> err)) <$> parseJsonRun "generated" generatedGrammar (BC.pack "1+(2 + 3)") ["--format", "json"]
    , testCase "ADR 0105 I2: the CST of the JSON is the tree of --format cst" $ do
        (_, out, _) <- parseJsonRun "cst" exprGrammar (BC.pack "1 + 22 + 333") ["--format", "json"]
        expected <- readFile "test/golden/parse-cst.txt"
        fmap cstText (path' ["cst"] =<< L.parseJson (TE.decodeUtf8 out)) @?= Just expected
    , testGroup
        "the inputs of the table, with and without --interpret"
        [ testCase ("ADR 0105 I1, I3, I5, I6" <> concatMap (", " <>) later <> ": " <> name) $ do
            compiled@(code, out, err) <- parseJsonRun ("table-" <> show k) grammar input (["--format", "json"] ++ flags)
            interpreted <- parseJsonRun ("table-" <> show k) grammar input (["--format", "json", "--interpret"] ++ flags)
            interpreted @?= compiled
            either assertFailure expect (jsonProblem code out err)
        | (k, (name, later, grammar, input, flags, expect)) <- zip [1 :: Int ..] jsonCases
        ]
    , testCase "ADR 0105 I6: an input that is not UTF-8 writes no JSON" $
        forM_ [[], ["--interpret"]] $ \flags -> do
          (code, out, err) <- parseJsonRun "utf8" "%module M\nS <- .*\n" (BS.pack [0x61, 0xFF, 0x62]) (["--format", "json"] ++ flags)
          (flags, code, out) @?= (flags, ExitFailure 1, BS.empty)
          assertBool (show err) (BC.pack "not UTF-8 (at byte 2)" `BS.isInfixOf` err)
    ]

-- The CBOR of peg-hs parse (ADR 0107) -------------------------------------------

-- The JSON of the CBOR written by --format cbor, as --format json writes
-- it: read back by the decoder of the tests, written by renderJson, with a
-- newline.
cborAsJson :: BS.ByteString -> Either String BS.ByteString
cborAsJson out = (\v -> TE.encodeUtf8 (renderJson v) <> BC.pack "\n") <$> decodeCbor out

-- | The value of PEGHS_JSON_CST (False) or PEGHS_CBOR_CST (True) of
-- libpeghs for a grammar, an entry and an input in UTF-8: the code and the
-- bytes that Peg.CLib.parse of peg-clib makes, with the same functions
-- (ADR 0135). peg-cli is published and peg-clib is not, so the test does
-- not depend on it; scripts/test-peghs.sh compares the bytes of the C
-- library with those of the executable.
libpeghsCst :: String -> Maybe String -> BS.ByteString -> Bool -> (Int, BS.ByteString)
libpeghsCst grammar entry input cbor =
  case interpreted IgnorePredicates [] (T.pack grammar) (T.pack <$> entry) of
    Left ds -> error ("the grammar is not loaded: " <> show ds)
    Right (_, ip) ->
      let (tree, errs) = GI.interpretRecover ip (T.pack <$> entry) (either (error "the input is not UTF-8") id (Runtime.decodeInput input))
          v = RJ.parseResultJson (GI.interpreterKindName ip) tree errs Nothing
       in (if null errs then 0 else 1, if cbor then renderCbor v else TE.encodeUtf8 (RJ.renderJson v))

-- The rule of --entry in the flags of a case.
entryFlag :: [String] -> Maybe String
entryFlag = \case
  "--entry" : e : _ -> Just e
  _ : rest -> entryFlag rest
  [] -> Nothing

noAstTests :: TestTree
noAstTests =
  testGroup
    "parse --interpret --no-ast (ADR 0135)"
    [ testGroup
        "the inputs of the table of ADR 0105"
        [ testCase ("ADR 0135 I6: " <> name) $ do
            (code, cbor, _) <- parseJsonRun ("no-ast-" <> show k) grammar input (["--interpret", "--no-ast", "--format", "cbor"] ++ flags)
            (jsonCode, json, _) <- parseJsonRun ("no-ast-" <> show k) grammar input (["--interpret", "--no-ast", "--format", "json"] ++ flags)
            let (cborCst, cborValue) = libpeghsCst grammar (entryFlag flags) input True
                (jsonCst, jsonValue) = libpeghsCst grammar (entryFlag flags) input False
            (code, cbor) @?= (exitOf cborCst, cborValue)
            (jsonCode, json) @?= (exitOf jsonCst, jsonValue <> BC.pack "\n")
        | (k, (name, _, grammar, input, flags, _)) <- zip [1 :: Int ..] jsonCases
        ]
    , testCase "ADR 0135: --no-ast without --interpret is a usage error" $ do
        codes <- mapM (\flags -> (\(c, _, _) -> c) <$> parseRun "no-ast-usage" exprGrammar "1" ("--no-ast" : flags)) [[], ["--format", "json"], ["--format", "cbor"]]
        codes @?= replicate 3 (ExitFailure 2)
        (_, _, err) <- parseRun "no-ast-usage" exprGrammar "1" ["--no-ast", "--format", "cbor"]
        assertBool err ("--no-ast needs --interpret" `isInfixOf` err)
    , testCase "ADR 0135: --no-ast with --format cst is a usage error" $ do
        codes <- mapM (\flags -> (\(c, _, _) -> c) <$> parseRun "no-ast-cst" exprGrammar "1" (["--interpret", "--no-ast"] ++ flags)) [[], ["--format", "cst"]]
        codes @?= replicate 2 (ExitFailure 2)
        (_, _, err) <- parseRun "no-ast-cst" exprGrammar "1" ["--interpret", "--no-ast", "--format", "cst"]
        assertBool err ("--no-ast takes --format json or cbor" `isInfixOf` err)
    ]
  where
    exitOf c = if c == 0 then ExitSuccess else ExitFailure c

cborTests :: TestTree
cborTests =
  testGroup
    "parse --format cbor (ADR 0107)"
    [ testGroup
        "the inputs of the table of ADR 0105, with --interpret"
        [ testCase ("ADR 0107 I1" <> concatMap (", " <>) later <> ": " <> name) $ do
            (jsonCode, json, _) <- parseJsonRun ("cbor-" <> show k) grammar input (["--format", "json", "--interpret"] ++ flags)
            (cborCode, cbor, _) <- parseJsonRun ("cbor-" <> show k) grammar input (["--format", "cbor", "--interpret"] ++ flags)
            (cborCode, cborAsJson cbor) @?= (jsonCode, Right json)
        | (k, (name, later, grammar, input, flags, _)) <- zip [1 :: Int ..] jsonCases
        ]
    , testGroup
        "the inputs of the table of ADR 0105, compiled"
        [ testCase ("ADR 0107 I1, I3" <> concatMap (", " <>) later <> ": " <> name) $ do
            (jsonCode, json, _) <- parseJsonRun ("cbor-" <> show k) grammar input (["--format", "json"] ++ flags)
            (cborCode, cbor, cborErr) <- parseJsonRun ("cbor-" <> show k) grammar input (["--format", "cbor"] ++ flags)
            interpreted <- parseJsonRun ("cbor-" <> show k) grammar input (["--format", "cbor", "--interpret"] ++ flags)
            (cborCode, cborAsJson cbor) @?= (jsonCode, Right json)
            interpreted @?= (cborCode, cbor, cborErr)
        | (k, (name, later, grammar, input, flags, _)) <- zip [1 :: Int ..] jsonCases
        ]
    , testCase "ADR 0107 I4: an input that is not UTF-8 writes no CBOR" $ do
        json@(_, _, err) <- parseJsonRun "cbor-utf8" "%module M\nS <- .*\n" (BS.pack [0x61, 0xFF, 0x62]) ["--format", "json", "--interpret"]
        cbor <- parseJsonRun "cbor-utf8" "%module M\nS <- .*\n" (BS.pack [0x61, 0xFF, 0x62]) ["--format", "cbor", "--interpret"]
        assertBool (show err) (BC.pack "not UTF-8 (at byte 2)" `BS.isInfixOf` err)
        cbor @?= json
    , testCase "ADR 0107 I4: a grammar with an error writes no CBOR" $ do
        json@(code, out, err) <- parseJsonRun "cbor-grammar" "%module M\nS <- Missing\n" (BC.pack "a") ["--format", "json", "--interpret"]
        cbor <- parseJsonRun "cbor-grammar" "%module M\nS <- Missing\n" (BC.pack "a") ["--format", "cbor", "--interpret"]
        (code, out) @?= (ExitFailure 1, BS.empty)
        assertBool (show err) (BC.pack "undefined rule Missing" `BS.isInfixOf` err)
        cbor @?= json
    , testCase "ADR 0128 I2: both paths write one complete large data item" $ do
        let grammar = "%module M\nS <- $'a'+\n"
            input = BS.replicate (64 * 1024) 97
            run = parseJsonRun "cbor-stream-large" grammar input
        expected <- run ["--format", "json", "--interpret"]
        compiled@(code, out, err) <- run ["--format", "cbor"]
        (code, err) @?= (ExitSuccess, BS.empty)
        interpreted <- run ["--format", "cbor", "--interpret"]
        interpreted @?= compiled
        fmap (\decoded -> (code, decoded, err)) (cborAsJson out) @?= Right expected
    , testCase "ADR 0128 I2: both paths write one data item and exit 1 after recovery" $ do
        let grammar = unlines ["%module M", "%recover semi SkipSemi", "S <- Item*", "Item <- '(' Word (';' ^semi) ')' / Word ';'", "Word <- $[ab]+ ' '?", "SkipSemi <- (!';' .)* ';'?"]
            run = parseJsonRun "cbor-stream-recovery" grammar (BC.pack "(a b;)")
        forM_ [[], ["--interpret"]] $ \flags -> do
          (code, out, err) <- run (["--format", "cbor"] ++ flags)
          (code, err) @?= (ExitFailure 1, BS.empty)
          case decodeCbor out of
            Right (JObject fields) ->
              assertBool "the CBOR contains the recovered syntax error" $
                case lookup (T.pack "errors") fields of
                  Just (JArray [_]) -> True
                  _ -> False
            decoded -> assertFailure (show decoded)
    , testCase "ADR 0128 I3: preflight failures write no CBOR" $ do
        let grammar = "%module M\nS <- 'a'\n"
        dir <- treeWith "cbor-stream-missing" [("G.hpeg", grammar)]
        (_, e) <- parseEnv (takeFileName dir)
        forM_ [[], ["--interpret"]] $ \flags -> do
          let assertEmpty (code, out, err) = do
                (code, out) @?= (ExitFailure 1, BS.empty)
                assertBool "failure is reported on standard error" (not (BS.null err))
              formatArgs = ["--format", "cbor"] ++ flags
          pegHsBytes dir e (["parse", "G.hpeg", "missing.txt"] ++ formatArgs) >>= assertEmpty
          parseJsonRun "cbor-stream-utf8" grammar (BS.pack [0xff]) formatArgs >>= assertEmpty
          parseJsonRun "cbor-stream-grammar" "%module M\nS <- Missing\n" (BC.pack "a") formatArgs >>= assertEmpty
        (code, out, err) <- parseJsonRun "cbor-stream-ghc" grammar (BC.pack "a") ["--format", "cbor", "--ghc-arg", "-fpeg-hs-test-invalid-flag"]
        (code, out) @?= (ExitFailure 1, BS.empty)
        assertBool "GHC reports the invalid flag" (BC.pack "-fpeg-hs-test-invalid-flag" `BS.isInfixOf` err)
#if !defined(mingw32_HOST_OS)
    , testCase "ADR 0128 I4: the parent forwards bytes before the generated parser exits" cborPipeTest
#endif
    ]

#if !defined(mingw32_HOST_OS)
cborPipeTest :: Assertion
cborPipeTest = withWorkDir $ \dir -> do
  let ghcPath = dir </> "ghc"
      parser = dir </> "test-parser"
      done = dir </> "done"
      prefix = BS.pack [0x63, 0xe3, 0x81, 0x82]
      end = writeFile done ""
  writeFile (dir </> "G.hpeg") "%module M\nS <- 'a'\n"
  writeFile (dir </> "in.txt") "a"
  writeFile ghcPath $ unlines
    [ "#!/bin/sh"
    , "if [ \"$1\" = --numeric-version ]; then printf '9.10.3\\n'; exit; fi"
    , "while [ \"$1\" != -o ] && [ \"$#\" -gt 0 ]; do shift; done"
    , "cp \"$PEG_TEST_PARSER\" \"$2\" && chmod +x \"$2\""
    ]
  writeFile parser $ unlines
    [ "#!/bin/sh"
    , "if IFS= read -r line; then exit 8; fi"
    , "printf '\\143\\343\\201\\202'"
    , "while [ ! -f \"$PEG_TEST_DONE\" ]; do sleep 0.1; done"
    , "printf 'test diagnostic\\n' >&2"
    , "exit 7"
    ]
  getPermissions ghcPath >>= setPermissions ghcPath . setOwnerExecutable True
  e <- getEnvironment
  let overrides =
        [ ("PATH", dir <> ":" <> maybe "" id (lookup "PATH" e))
        , ("XDG_CACHE_HOME", dir </> "cache")
        , ("PEG_TEST_PARSER", parser)
        , ("PEG_TEST_DONE", done)
        ]
      child = (proc "peg-hs" ["parse", "--format", "cbor", "G.hpeg", "in.txt"])
        {cwd = Just dir, env = Just (overrides ++ filter ((`notElem` map fst overrides) . fst) e), std_out = CreatePipe, std_err = CreatePipe}
  withCreateProcess child $ \_ stdoutPipe stderrPipe ph -> do
    Just out <- pure stdoutPipe
    Just err <- pure stderrPipe
    hSetBinaryMode out True
    hSetBinaryMode err True
    first <- timeout (10 * 1000000) (BS.hGet out (BS.length prefix))
      `Control.Exception.finally` end
    status <- timeout (10 * 1000000) (waitForProcess ph)
    status @?= Just (ExitFailure 7)
    diagnostic <- BS.hGetContents err
    assertEqual (BC.unpack diagnostic) (Just prefix) first
    rest <- BS.hGetContents out
    (rest, diagnostic) @?= (BS.empty, BC.pack "test diagnostic\n")
#endif

-- The C library of a grammar (ADR 0111) ---------------------------------------

-- The grammar of the table of ADR 0111 without an action on its start rule,
-- with the default prefix calc_parser.
ffiGrammar :: String
ffiGrammar = unlines ["%module Calc.Parser", "", "Sum <- Num (\"+\" Num)*", "", "Num <- $[0-9]+"]

-- The same language with actions, with the prefix calc given: peg-hs ffi
-- writes no PegHsFfi/Ast.hs for it.
ffiActionGrammar :: String
ffiActionGrammar =
  unlines
    [ "%module Calc.Action"
    , "%{"
    , "import qualified Data.Text as T"
    , "}%"
    , ""
    , "Sum :: Int"
    , "Sum <- n:Num ns:Rest* { n + sum ns }"
    , ""
    , "Rest :: Int"
    , "Rest <- \"+\" m:Num { m }"
    , ""
    , "Num :: Int"
    , "Num <- d:$[0-9]+ { read (T.unpack d) }"
    ]

-- The C program of the tests: it calls <prefix>_parse_cbor as its first
-- argument says, writes the return value, *out_len, *error_offset and
-- whether *out is NULL, set or untouched on a line, and then the bytes of
-- *out when the return value is 0.
ffiHarnessSource :: String -> String
ffiHarnessSource prefix =
  unlines
    [ "#include <stdio.h>"
    , "#include <stdlib.h>"
    , "#include <string.h>"
    , "#include \"" <> prefix <> ".h\""
    , ""
    , "int main(int argc, char **argv) {"
    , "  uint8_t sentinel = 0;"
    , "  uint8_t *input = NULL;"
    , "  size_t len = 0;"
    , "  uint8_t *out = &sentinel;"
    , "  size_t out_len = 99, error_offset = 99;"
    , "  const char *mode = argc > 1 ? argv[1] : \"\";"
    , "  int rc;"
    , "  hs_init(NULL, NULL);"
    , "  if (strcmp(mode, \"free-null\") == 0) {"
    , "    " <> prefix <> "_free(NULL);"
    , "    puts(\"freed\");"
    , "    hs_exit();"
    , "    return 0;"
    , "  }"
    , "  if (strcmp(mode, \"file\") == 0 && argc > 2) {"
    , "    FILE *f = fopen(argv[2], \"rb\");"
    , "    if (f == NULL) return 9;"
    , "    fseek(f, 0, SEEK_END);"
    , "    len = (size_t) ftell(f);"
    , "    fseek(f, 0, SEEK_SET);"
    , "    input = malloc(len + 1);"
    , "    if (fread(input, 1, len, f) != len) return 9;"
    , "    fclose(f);"
    , "  }"
    , "  if (strcmp(mode, \"null-input\") == 0)"
    , "    rc = " <> prefix <> "_parse_cbor(NULL, 1, &out, &out_len, &error_offset);"
    , "  else if (strcmp(mode, \"null-out\") == 0)"
    , "    rc = " <> prefix <> "_parse_cbor(input, len, NULL, &out_len, &error_offset);"
    , "  else if (strcmp(mode, \"null-out-len\") == 0)"
    , "    rc = " <> prefix <> "_parse_cbor(input, len, &out, NULL, &error_offset);"
    , "  else if (strcmp(mode, \"null-error-offset\") == 0)"
    , "    rc = " <> prefix <> "_parse_cbor(input, len, &out, &out_len, NULL);"
    , "  else"
    , "    rc = " <> prefix <> "_parse_cbor(input, len, &out, &out_len, &error_offset);"
    , "  printf(\"%d %zu %zu %s\\n\", rc, out_len, error_offset, out == NULL ? \"null\" : out == &sentinel ? \"untouched\" : \"set\");"
    , "  fflush(stdout);"
    , "  if (rc == 0) {"
    , "    fwrite(out, 1, out_len, stdout);"
    , "    fflush(stdout);"
    , "    " <> prefix <> "_free(out);"
    , "  }"
    , "  free(input);"
    , "  hs_exit();"
    , "  return 0;"
    , "}"
    ]

-- The inputs of the rows of I1, by their names: the empty row is given to
-- the library as NULL and 0.
ffiInputs :: [(String, BS.ByteString)]
ffiInputs =
  [ ("empty", BS.empty)
  , ("accepted", BC.pack "1+2")
  , ("error", BC.pack "1+x")
  , ("bom", BS.pack [0xEF, 0xBB, 0xBF] <> BC.pack "1+2")
  ]

-- A built harness: its path, and the output of peg-hs parse --format cbor
-- for each input of ffiInputs.
data FfiHarness = FfiHarness FilePath [(String, BS.ByteString)]

-- Write the library of a grammar with peg-hs ffi, and link it with the C
-- program into one executable with ghc -no-hs-main (once per grammar);
-- run the compiled peg-hs parse --format cbor on the inputs.
buildFfiHarness :: String -> String -> [String] -> String -> IO FfiHarness
buildFfiHarness name grammar flags prefix = do
  dir <- treeWith ("ffi-" <> name) [("G.hpeg", grammar), ("main.c", ffiHarnessSource prefix)]
  (code, _, err) <- pegHsIn dir (["ffi", "G.hpeg", "-o", "lib"] ++ flags)
  unless (code == ExitSuccess) (assertFailure ("peg-hs ffi: " <> err))
  ghc <- findExecutable "ghc-9.10.3" >>= maybe (maybe "ghc" id <$> findExecutable "ghc") pure
  let lib = dir </> "lib"
  (code', out', err') <-
    readProcessWithExitCode ghc ["-no-hs-main", "-O0", "-v0", "-i" <> (lib </> "src"), "-I" <> lib, "-outputdir", dir </> "build", lib </> "src" </> "PegHsFfi" </> "Export.hs", dir </> "main.c", "-o", dir </> "harness"] ""
  unless (code' == ExitSuccess) (assertFailure ("ghc: " <> out' <> err'))
  (_, e) <- parseEnv (takeFileName dir)
  outs <- forM ffiInputs $ \(input, bytes) -> do
    BS.writeFile (dir </> (input <> ".txt")) bytes
    (_, out, _) <- pegHsBytes dir e ["parse", "--format", "cbor", "G.hpeg", input <> ".txt"]
    pure (input, out)
  pure (FfiHarness (dir </> "harness") outs)

-- Run the harness with arguments: the line of its results, and the bytes
-- after it.
runFfiHarness :: FilePath -> [String] -> IO (String, BS.ByteString)
runFfiHarness harness args = do
  (_, Just o, _, ph) <- createProcess (proc harness args) {std_out = CreatePipe}
  hSetBinaryMode o True
  out <- BS.hGetContents o
  _ <- waitForProcess ph
  hClose o
  let (line, rest) = BS.break (== 0x0A) out
  pure (BC.unpack line, BS.drop 1 rest)

-- The member ast of the CBOR.
cborAst :: BS.ByteString -> Maybe Json
cborAst bytes = case decodeCbor bytes of
  Right (JObject members) -> lookup (T.pack "ast") members
  _ -> Nothing

ffiTests :: TestTree
ffiTests =
  testGroup
    "peg-hs ffi (ADR 0111)"
    [ ffiLibraryTests "a grammar without an action on its start rule" "plain" ffiGrammar [] "calc_parser" True
    , ffiLibraryTests "a grammar with an action on its start rule" "action" ffiActionGrammar ["--prefix", "calc"] "calc" False
    , testCase "ADR 0111 I4: the same grammar and options write the same files, those of the ADR" $ do
        dir <- treeWith "ffi-files" [("G.hpeg", ffiGrammar)]
        first <- ffiFiles dir []
        removeDirectoryRecursive (dir </> "lib")
        second <- ffiFiles dir []
        second @?= first
        map fst first @?= sort (["calc_parser.h", "src/Calc/Parser.hs", "src/PegHsFfi/Ast.hs", "src/PegHsFfi/Export.hs"] ++ ["src/" <> p | (p, _) <- runtimeSources])
    , testCase "ADR 0111 I4: a grammar with an action on its start rule has no PegHsFfi/Ast.hs" $ do
        dir <- treeWith "ffi-files-action" [("G.hpeg", ffiActionGrammar)]
        first <- ffiFiles dir ["--prefix", "calc"]
        removeDirectoryRecursive (dir </> "lib")
        second <- ffiFiles dir ["--prefix", "calc"]
        second @?= first
        map fst first @?= sort (["calc.h", "src/Calc/Action.hs", "src/PegHsFfi/Export.hs"] ++ ["src/" <> p | (p, _) <- runtimeSources])
    , testCase "ADR 0111 I4: the header is that of the ADR" $ do
        dir <- treeWith "ffi-header" [("G.hpeg", ffiGrammar)]
        files <- ffiFiles dir ["--prefix", "calc"]
        let header = maybe "" (T.unpack . TE.decodeUtf8) (lookup "calc.h" files)
        assertBool header ("#ifndef CALC_H\n#define CALC_H\n" `isPrefixOf` header)
        assertBool header ("int calc_parse_cbor(const uint8_t *input, size_t len,\n                        uint8_t **out, size_t *out_len, size_t *error_offset);\n" `isInfixOf` header)
        assertBool header ("void calc_free(uint8_t *p);\n" `isInfixOf` header)
        assertBool header (not ("HsFFI.h" `isInfixOf` header))
    , testGroup
        "errors write nothing"
        [ testCase ("ADR 0111 I5: " <> name) $ do
            dir <- treeWith ("ffi-i5-" <> show k) [("G.hpeg", grammar)]
            (code, _, err) <- pegHsIn dir (["ffi", "G.hpeg"] ++ args)
            code @?= expected
            assertBool err (needle `isInfixOf` err)
            exists <- doesPathExist (dir </> "lib")
            assertBool "lib is not created" (not exists)
        | (k, (name, grammar, args, expected, needle)) <- zip [1 :: Int ..] ffiErrorCases
        ]
    ]
  where
    ffiFiles dir flags = do
      (code, _, err) <- pegHsIn dir (["ffi", "G.hpeg", "-o", "lib"] ++ flags)
      code @?= ExitSuccess
      assertBool err (null err)
      paths <- filesUnder (dir </> "lib")
      forM (sort paths) $ \p -> (,) p <$> BS.readFile (dir </> "lib" </> p)

-- The rows of I5 of the table of ADR 0111: the name, the grammar, the
-- arguments after the grammar, the exit status and a part of the error.
ffiErrorCases :: [(String, String, [String], ExitCode, String)]
ffiErrorCases =
  [ ("--prefix 9calc", ffiGrammar, ["-o", "lib", "--prefix", "9calc"], ExitFailure 2, "--prefix")
  , ("no -o", ffiGrammar, [], ExitFailure 2, "-o")
  , ("a default prefix that is not a C name", "%module Calc.\220nit\n\nS <- 'a'\n", ["-o", "lib"], ExitFailure 1, "--prefix")
  , ("a grammar with %env", "%module M\n%env Int\nS <- 'a'\n", ["-o", "lib"], ExitFailure 1, "does not support grammars with %env")
  , ("a grammar that calls an undefined rule", "%module M\nS <- Missing\n", ["-o", "lib"], ExitFailure 1, "error: undefined rule Missing")
  , ("%module PegHsFfi.Ast", "%module PegHsFfi.Ast\nS <- 'a'\n", ["-o", "lib"], ExitFailure 1, "PegHsFfi.Ast")
  , ("%module Peg.Runtime.Json", "%module Peg.Runtime.Json\nS <- 'a'\n", ["-o", "lib"], ExitFailure 1, "Peg.Runtime.Json")
  ]

-- The paths of the files under a directory, relative to it, with /.
filesUnder :: FilePath -> IO [FilePath]
filesUnder dir = go ""
  where
    go rel = do
      names <- listDirectory (dir </> rel)
      concat
        <$> forM
          names
          ( \n -> do
              let r = if null rel then n else rel <> "/" <> n
              isDir <- doesDirectoryExist (dir </> r)
              if isDir then go r else pure [r]
          )

-- The tests of I1 to I3 with the library of a grammar, built once.
ffiLibraryTests :: String -> String -> String -> [String] -> String -> Bool -> TestTree
ffiLibraryTests title name grammar flags prefix withAst =
  withResource (buildFfiHarness name grammar flags prefix) (const (pure ())) $ \getHarness ->
    let inDir file = (\(FfiHarness harness _) -> takeDirectory harness </> file) <$> getHarness
        harnessOf = (\(FfiHarness harness _) -> harness) <$> getHarness
     in testGroup
          title
          ( [ testCase ("ADR 0111 I1: " <> input <> ", the same CBOR as peg-hs parse --format cbor") $ do
                FfiHarness harness outs <- getHarness
                file <- inDir (input <> ".txt")
                (line, body) <- runFfiHarness harness (if input == "empty" then ["null-empty"] else ["file", file])
                let expected = maybe BS.empty id (lookup input outs)
                assertBool "peg-hs parse wrote CBOR" (not (BS.null expected))
                take 2 (words line) @?= ["0", show (BS.length expected)]
                body @?= expected
            | (input, _) <- ffiInputs
            ]
              ++ [ testCase "ADR 0111 I1: the byte order mark is left out" $ do
                     harness <- harnessOf
                     (_, plain) <- inDir "accepted.txt" >>= \f -> runFfiHarness harness ["file", f]
                     (_, bom) <- inDir "bom.txt" >>= \f -> runFfiHarness harness ["file", f]
                     bom @?= plain
                 , testCase "ADR 0111 I1: an accepted input has the AST unless the start rule has an action" $ do
                     harness <- harnessOf
                     (_, body) <- inDir "accepted.txt" >>= \f -> runFfiHarness harness ["file", f]
                     assertBool "a CST" (isRight (decodeCbor body))
                     (cborAst body /= Just JNull) @?= withAst
                 , testCase "ADR 0111 I1: a syntax error has errors and no AST" $ do
                     harness <- harnessOf
                     (_, body) <- inDir "error.txt" >>= \f -> runFfiHarness harness ["file", f]
                     cborAst body @?= Just JNull
                     case decodeCbor body of
                       Right (JObject members) -> assertBool "errors" (lookup (T.pack "errors") members `notElem` [Nothing, Just (JArray [])])
                       other -> assertFailure (show other)
                 , testCase "ADR 0111 I2: 31 FF is not UTF-8 at 1" $ do
                     harness <- harnessOf
                     file <- inDir ("invalid-" <> name <> ".txt")
                     BS.writeFile file (BS.pack [0x31, 0xFF])
                     runFfiHarness harness ["file", file] >>= (@?= ("1 0 1 null", BS.empty))
                 , testCase "ADR 0111 I2: EF BB BF 31 FF is not UTF-8 at 1, after the byte order mark" $ do
                     harness <- harnessOf
                     file <- inDir ("invalid-bom-" <> name <> ".txt")
                     BS.writeFile file (BS.pack [0xEF, 0xBB, 0xBF, 0x31, 0xFF])
                     runFfiHarness harness ["file", file] >>= (@?= ("1 0 1 null", BS.empty))
                 , testCase "ADR 0111 I3: input NULL with len 1 returns 2" $
                     harnessOf >>= \h -> runFfiHarness h ["null-input"] >>= (@?= ("2 0 99 null", BS.empty))
                 , testCase "ADR 0111 I3: out NULL returns 2" $
                     harnessOf >>= \h -> runFfiHarness h ["null-out"] >>= (@?= ("2 0 99 untouched", BS.empty))
                 , testCase "ADR 0111 I3: out_len NULL returns 2" $
                     harnessOf >>= \h -> runFfiHarness h ["null-out-len"] >>= (@?= ("2 99 99 null", BS.empty))
                 , testCase "ADR 0111 I3: error_offset NULL returns 2" $
                     harnessOf >>= \h -> runFfiHarness h ["null-error-offset"] >>= (@?= ("2 0 99 null", BS.empty))
                 , testCase "ADR 0111 I3: <prefix>_free(NULL) does nothing" $
                     harnessOf >>= \h -> runFfiHarness h ["free-null"] >>= (@?= ("freed", BS.empty))
                 ]
          )
