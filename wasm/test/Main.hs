-- | Tests of the JSON functions of the wasm reactor (ADR 0078).
module Main (main) where

import Control.Monad (forM_)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as BL
import Data.List (sort)
import Data.Maybe (fromMaybe, isJust)
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.IO as TIO
import Peg.Grammar
import Peg.Grammar.Format (formatGrammar)
import Peg.Grammar.Parser (parseGrammar)
import Peg.Lsp.Json
import Peg.Runtime.Cbor (renderCbor)
import qualified Peg.Runtime.Json as RJ
import Peg.Wasm (Format (..), analyzeJson, errorJson, errorResponse, formatJson, parseInput, parseInputJson, requestFormat)
import System.Directory (createDirectoryIfMissing, doesDirectoryExist, doesFileExist, listDirectory)
import System.Exit (ExitCode (..))
import System.FilePath (takeBaseName, takeDirectory, takeExtension, (</>))
import System.IO (IOMode (..), withBinaryFile)
import System.IO.Temp (withSystemTempDirectory)
import System.Process (CreateProcess (..), StdStream (..), createProcess, proc, readCreateProcessWithExitCode, waitForProcess)
import Text.Read (readMaybe)
import Test.Tasty
import Test.Tasty.Golden (goldenVsString)
import Test.Tasty.HUnit

main :: IO ()
main = do
  conformance <- grammarsUnder "../conformance" [".hpeg"]
  fixtures <- (++) <$> grammarsUnder "../packages/peg-codegen/test/fixtures" [".hpeg"] <*> grammarsUnder "../packages/peg-codegen/test/explicit" [".txt"]
  defaultMain $
    testGroup
      "peg-wasm"
      [ analyzeTests
      , testGroup "the module is the one of peg-hs gen" [genTest f d | f <- conformance ++ fixtures, d <- [False, True]]
      , testGroup "the names of the files" nameTests
      , importTests
      , astTests conformance
      , formatTests conformance
      , requestTests
      , parseTests
      , outputFormatTests
      , predicatesTests
      , auditFixTests
      ]

-- The grammar files under a directory, without the test data of the
-- conformance tests.
grammarsUnder :: FilePath -> [String] -> IO [FilePath]
grammarsUnder dir exts = do
  entries <- sort <$> listDirectory dir
  concat
    <$> mapM
      ( \e -> do
          let p = dir </> e
          isDir <- doesDirectoryExist p
          if isDir
            then if e == "data" then pure [] else grammarsUnder p exts
            else pure [p | takeExtension p `elem` exts]
      )
      entries

-- Requests and responses ----------------------------------------------------------

analyze :: [(Text, Value)] -> Value
analyze ms = response (analyzeJson (renderJson (object ms)))

format :: Text -> Value
format g = response (formatJson (renderJson (object [("grammar", String g)])))

response :: Text -> Value
response t = fromMaybe (error ("not JSON: " <> T.unpack t)) (parseJson t)

analyzeGrammar :: Text -> Value
analyzeGrammar g = analyze [("grammar", String g)]

field :: Text -> Value -> Value
field k v = fromMaybe (error ("no member " <> T.unpack k <> " in " <> T.unpack (renderJson v))) (member k v)

diagnostics :: Value -> [Value]
diagnostics = fromMaybe [] . asArray . field "diagnostics"

-- A diagnostic as (severity, line, column, message).
diagnostic :: Value -> (Text, Int, Int, Text)
diagnostic d =
  ( fromMaybe "" (member "severity" d >>= asText)
  , fromMaybe 0 (member "line" d >>= asInt)
  , fromMaybe 0 (member "column" d >>= asInt)
  , fromMaybe "" (member "message" d >>= asText)
  )

textOf :: Text -> Value -> Text
textOf k v = fromMaybe (error ("member " <> T.unpack k <> " is not a string: " <> T.unpack (renderJson v))) (asText (field k v))

-- The README grammar whose types are generated (ADR 0075).
calcGenerated :: Text
calcGenerated =
  T.unlines
    [ "%module Calc.Generated"
    , ""
    , "Expr <- Expr '+' Sp Term @Add"
    , "     / Term"
    , ""
    , "Term <- Term '*' Sp Atom @Mul"
    , "     / Atom"
    , ""
    , "Atom <- Num"
    , "     / '(' Sp Expr ')' Sp"
    , ""
    , "Num <- $[0-9]+ Sp"
    , ""
    , "Sp <- ' '*"
    ]

analyzeTests :: TestTree
analyzeTests =
  testGroup
    "analyze"
    [ testCase "JsonGenerated.hpeg has no diagnostics and generates data Value" $ do
        src <- TIO.readFile "../conformance/bench/JsonGenerated.hpeg"
        let r = analyzeGrammar src
        diagnostics r @?= []
        assertBool "types has data Value" ("data Value" `T.isInfixOf` textOf "types" r)
        assertBool "a module" (isJust (asText (field "module" r)))
    , testCase "the README grammar generates data Expr" $ do
        let r = analyzeGrammar calcGenerated
        diagnostics r @?= []
        assertBool "types has data Expr" ("data Expr = Add Expr Term | Expr2 Term" `T.isInfixOf` textOf "types" r)
        -- The types are joined by blank lines.
        assertBool "a blank line between types" ("  deriving (Eq, Show)\n\ndata Term" `T.isInfixOf` textOf "types" r)
    , testCase "an undefined rule is an error at the reference" $ do
        let r = analyzeGrammar "%module A\n\nS <- 'a' T\n"
        map diagnostic (diagnostics r) @?= [("error", 3, 10, "undefined rule T")]
        assertBool "an ast" (field "ast" r /= Null)
        assertBool "types" (field "types" r /= Null)
        field "module" r @?= Null
    , testCase "a syntax error has no ast, types or module" $ do
        let r = analyzeGrammar "%module A\n\nS <- ('a'\n"
        field "ast" r @?= Null
        field "types" r @?= Null
        field "module" r @?= Null
        case map diagnostic (diagnostics r) of
          [("error", l, c, m)] -> assertBool "a location and a message" (l > 0 && c > 0 && not (T.null m))
          ds -> assertFailure ("one error expected: " <> show ds)
    , testCase "a label that may reject valid input is a warning, and the module is generated" $ do
        let r = analyzeGrammar "%module A\nS <- 'a' ('b' ^l) { () } / 'a' 'c' { () }\n"
        map diagnostic (diagnostics r) @?= [("warning", 2, 11, "the label l may reject valid input: where it fails, the alternative at 2:28 can match")]
        assertBool "a module" (isJust (asText (field "module" r)))
    , testCase "an error of a template body notes the call" $ do
        let r = analyzeGrammar "%module A\n\nS <- T<'a'>\n\nT<p> :: ()\nT<p> <- p U\n"
        case map diagnostic (diagnostics r) of
          [("error", _, _, m)] -> assertBool (T.unpack m) ("undefined rule U" `T.isInfixOf` m && "3:6" `T.isInfixOf` m)
          ds -> assertFailure ("one error expected: " <> show ds)
        field "module" r @?= Null
    , testCase "a predicate that refers to a binding on its right is an error at the name (ADR 0082)" $ do
        let r = analyzeGrammar "%module A\nS :: Int\nS <- &{ y > 0 } y:N { y }\nN :: Int\nN <- [0-9] { 1 }\n"
        map diagnostic (diagnostics r) @?= [("error", 3, 9, "the predicate refers to y, which is bound to its right")]
        field "module" r @?= Null
    , testCase "an empty types for a grammar without generated types" $ do
        let r = analyzeGrammar "%module A\nS <- 'a'\n"
        textOf "types" r @?= ""
    , testCase "non-ASCII names and comments come back as written" $ do
        let src = "%module A\n\n# 数式の文法\n数式 <- 項 ('+' 項)*\n\n項 <- [0-9]+\n"
            r = analyzeGrammar src
        diagnostics r @?= []
        map (textOf "text") (filter ((== String "Rule") . field "kind") (children (field "ast" r))) @?= ["数式", "項"]
        let f = format src
        textOf "text" f @?= either (const "") id (formatGrammar src)
        assertBool "the comment" ("# 数式の文法" `T.isInfixOf` textOf "text" f)
        assertBool "the rule in the module" ("数式" `T.isInfixOf` textOf "module" r)
    , testCase "a column counts code points, a tab as one" $ do
        let r = analyzeGrammar "%module A\n\n数式 <-\t'a' T\n"
        map diagnostic (diagnostics r) @?= [("error", 3, 11, "undefined rule T")]
    ]

-- Comparison with peg-hs gen ------------------------------------------------------

-- Run peg-hs gen in a fresh directory on a copy of the grammar, as
-- grammar/NAME and -o src/NAME.hs, or without -o; the file written, if any.
runGen :: FilePath -> Maybe FilePath -> Bool -> BS.ByteString -> IO (Maybe BS.ByteString)
runGen source output debug bytes = withSystemTempDirectory "peg-wasm-test" $ \dir -> do
  createDirectoryIfMissing True (dir </> takeDirectory source)
  mapM_ (createDirectoryIfMissing True . (dir </>) . takeDirectory) output
  BS.writeFile (dir </> source) bytes
  let args = ["gen", source] ++ maybe [] (\o -> ["-o", o]) output ++ ["--debug-entry" | debug]
      written = fromMaybe (defaultOutput source) output
  (code, _, _) <- readCreateProcessWithExitCode (proc "peg-hs" args) {cwd = Just dir} ""
  case code of
    ExitSuccess -> Just <$> BS.readFile (dir </> written)
    ExitFailure _ -> do
      exists <- doesFileExist (dir </> written)
      if exists then assertFailure "peg-hs gen failed but wrote the module" >> pure Nothing else pure Nothing
  where
    defaultOutput s = takeDirectory s </> (takeBaseName s <> ".hs")

moduleBytes :: Value -> Maybe BS.ByteString
moduleBytes r = TE.encodeUtf8 <$> asText (field "module" r)

genTest :: FilePath -> Bool -> TestTree
genTest file debug = testCase (file <> (if debug then " --debug-entry" else "")) $ do
  bytes <- BS.readFile file
  let name = takeBaseName file <> takeExtension file
      source = "grammar" </> name
      output = "src" </> (takeBaseName file <> ".hs")
  expected <- runGen source (Just output) debug bytes
  let r = analyze [("grammar", String (TE.decodeUtf8 bytes)), ("sourceName", String (T.pack source)), ("outputName", String (T.pack output)), ("debugEntry", Bool debug)]
  assertBool "peg-hs gen generates the module" (isJust expected || any (\d -> member "severity" d == Just (String "error")) (diagnostics r))
  moduleBytes r @?= expected

-- The libraries of a grammar, given in "imports" (ADR 0092).
importTests :: TestTree
importTests =
  testGroup
    "libraries (ADR 0092)"
    [ testCase "the module is the one of peg-hs gen for the same grammar and library" $ do
        let root = TE.encodeUtf8 importingGrammar
        expected <- withSystemTempDirectory "peg-wasm-test" $ \dir -> do
          createDirectoryIfMissing True (dir </> "grammar" </> "lex")
          BS.writeFile (dir </> "grammar" </> "Calc.hpeg") root
          TIO.writeFile (dir </> "grammar" </> "lex" </> "Ident.hpeg") identLibrary
          (code, _, err) <- readCreateProcessWithExitCode (proc "peg-hs" ["gen", "grammar/Calc.hpeg", "-o", "Calc.hs"]) {cwd = Just dir} ""
          code @?= ExitSuccess
          err @?= ""
          BS.readFile (dir </> "Calc.hs")
        let r = analyze [("grammar", String importingGrammar), ("sourceName", String "grammar/Calc.hpeg"), ("outputName", String "Calc.hs"), ("imports", object [("lex/Ident.hpeg", String identLibrary)])]
        map diagnostic (diagnostics r) @?= []
        moduleBytes r @?= Just expected
    , testCase "a path that is not in imports cannot be imported" $ do
        let r = analyze [("grammar", String importingGrammar)]
        map diagnostic (diagnostics r) @?= [("error", 2, 1, "cannot import lex/Ident.hpeg: no such file")]
        field "module" r @?= Null
    , testCase "a diagnostic in a library has its path as file" $ do
        let r = analyze [("grammar", String importingGrammar), ("imports", object [("lex/Ident.hpeg", String (identLibrary <> "Bad <- Missing\n"))])]
        map (\d -> (diagnostic d, member "file" d)) (diagnostics r) @?= [(("error", 7, 8, "undefined rule Missing"), Just (String "lex/Ident.hpeg"))]
    , testCase "ADR 0096: analyze names the library of a continuation" $ do
        let src = "%module M\n%import lex/Q.hpeg\n\nS :: ()\nS <- P<('a' ('b' ^l))> { () }\n"
            lib = "%library\n\nP<x> :: ()\nP<x> <- x? 'a' { () }\n"
            r = analyze [("grammar", String src), ("imports", object [("lex/Q.hpeg", String lib)])]
        map (\d -> let (severity, _, _, msg) = diagnostic d in (severity, msg)) (diagnostics r)
          @?= [("warning", "the label l may reject valid input: where it fails, the parse can continue at lex/Q.hpeg:4:12")]
    , testCase "ADR 0096: analyze and parse name the root file of a template call" $ do
        let src = "%module M\n%import lex/Lib.hpeg\n\nS :: Int\nS <- O<'a'>\n"
            lib = "%library\n\nO<p> :: Int\n\nO<p> <- p\n"
            req = [("grammar", String src), ("imports", object [("lex/Lib.hpeg", String lib)])]
            runParse more = response (parseInputJson (renderJson (object (req ++ [("input", String "a")] ++ more))))
            checkResult file r = case diagnostics r of
              [d] -> do
                member "file" d @?= Just (String "lex/Lib.hpeg")
                let (_, _, _, msg) = diagnostic d
                assertBool (T.unpack msg) (("expanded at " <> file <> ":5:6)") `T.isSuffixOf` msg)
              ds -> assertFailure (show ds)
        checkResult "g/Tmpl.hpeg" (analyze (req ++ [("sourceName", String "g/Tmpl.hpeg")]))
        checkResult "Grammar.hpeg" (analyze req)
        checkResult "g/Tmpl.hpeg" (runParse [("sourceName", String "g/Tmpl.hpeg")])
        checkResult "Grammar.hpeg" (runParse [])
        runParse [("sourceName", int 7)] @?= object [("error", String "sourceName is not a string")]
    , testCase "imports that are not an object of strings are an error" $
        analyze [("grammar", String importingGrammar), ("imports", Array [])] @?= object [("error", String "imports is not an object of strings")]
    , testCase "parse takes the libraries in imports" $ do
        let r = response (parseInputJson (renderJson (object [("grammar", String importingGrammar), ("input", String "a=b"), ("imports", object [("lex/Ident.hpeg", String identLibrary)])])))
        field "accepted" r @?= Bool True
    ]

importingGrammar :: Text
importingGrammar = T.unlines ["%module Calc.Parser", "%import lex/Ident.hpeg", "", "%{", "import Data.Text (Text)", "}%", "", "Assign :: (Text, Text)", "Assign <- n:Ident '=' Sp v:Ident { (n, v) }"]

identLibrary :: Text
identLibrary = T.unlines ["%library", "", "Ident :: Text", "Ident <- $[a-z]+ Sp", "", "Sp <- ' '*"]

nameTests :: [TestTree]
nameTests =
  [ testCase "without sourceName and outputName, Grammar.hpeg and Grammar.hs" $ do
      let bytes = TE.encodeUtf8 calcGenerated
      expected <- runGen "Grammar.hpeg" Nothing False bytes
      assertBool "peg-hs gen generates" (isJust expected)
      moduleBytes (analyzeGrammar calcGenerated) @?= expected
  , testCase "with sourceName only, the outputName has the extension .hs" $ do
      let bytes = TE.encodeUtf8 calcGenerated
      expected <- runGen "grammar/Calc.hpeg" Nothing False bytes
      assertBool "peg-hs gen generates" (isJust expected)
      moduleBytes (analyze [("grammar", String calcGenerated), ("sourceName", String "grammar/Calc.hpeg")]) @?= expected
  ]

-- The syntax tree -----------------------------------------------------------------

children :: Value -> [Value]
children = fromMaybe [] . asArray . field "children"

nodeCount :: Value -> Int
nodeCount v = 1 + sum (map nodeCount (children v))

-- A rendering of the tree with a node on each line, which is still JSON.
prettyTree :: Value -> Text
prettyTree = go 0
  where
    go n v = case v of
      Object ms ->
        let own = renderJson (Object (filter ((/= "children") . fst) ms))
            cs = children v
            open = T.dropEnd 1 own <> ",\"children\":["
         in if null cs
              then open <> "]}"
              else open <> "\n" <> T.intercalate ",\n" [T.replicate (n + 1) "  " <> go (n + 1) c | c <- cs] <> "]}"
      _ -> renderJson v

-- One of each kind of node that the notation writes.
astGrammar :: Text
astGrammar =
  T.unlines
    [ "%module Ast.Sample"
    , "%start Doc"
    , "%entry Pair"
    , "%export Doc, Item(..)"
    , "%env Int"
    , "%tabstop 4"
    , "%nomemo Sp"
    , "%language OverloadedStrings, LambdaCase"
    , "%recover l Skip"
    , "%safe l"
    , "%expect Pair \"a \\\"pair\\\"\" # comment"
    , "%message l \"an l # not a comment\""
    , "%deriving Eq, Show"
    , "%{"
    , "import Data.Text (Text)"
    , "}%"
    , ""
    , "Doc :: [Text]"
    , "Doc <- xs:Lines<Item(0)> Pair !. { xs }"
    , ""
    , "Lines<p :: a> :: [a]"
    , "Lines<p> <- x:p xs:('\\n' p)* { x : xs }"
    , ""
    , "Item(n :: Int) :: Text"
    , "Item <- &{ n >= 0 } !{ n > 9 } s:$([a-z] / \"_\")+ &(.) ('.' ^l)? { s }"
    , ""
    , "Pair <- Item(1) Sp Item(2) @Two"
    , "     / Item(1) @One"
    , ""
    , "Skip <- (!'\\n' .)*"
    , ""
    , "Sp <- ' '*"
    ]

-- The nodes of a grammar, counted from the grammar: one for each value of
-- the table of ADR 0078. Each directive is on a line of its own.
grammarNodes :: Grammar -> Int
grammarNodes g = 1 + directives + values + length (grammarVerbatim g) + sum (map rule (grammarRules g))
  where
    lines' =
      map locLine $
        [locOf (grammarModule g)]
          ++ map locOf (maybe [] pure (grammarStart g) ++ grammarEntries g ++ grammarExports g ++ maybe [] pure (grammarEnv g) ++ grammarNoMemo g ++ grammarLanguages g ++ grammarTokens g ++ grammarTrivia g ++ grammarInline g ++ grammarSafe g)
          ++ maybe [] (pure . locOf) (grammarTabstop g)
          ++ maybe [] pure (grammarSyntax g)
          ++ map (locOf . fst) (grammarRecovers g ++ grammarExpects g ++ grammarMessages g)
          ++ maybe [] (pure . locOf) (grammarDeriving g)
    directives = length (dedup (sort lines'))
    dedup (a : b : xs) | a == b = dedup (b : xs)
    dedup (a : xs) = a : dedup xs
    dedup [] = []
    values =
      1
        + length (maybe [] pure (grammarStart g) ++ grammarEntries g ++ grammarExports g ++ maybe [] pure (grammarEnv g) ++ grammarNoMemo g ++ grammarLanguages g ++ grammarTokens g ++ grammarTrivia g ++ grammarInline g ++ grammarSafe g)
        + maybe 0 (const 1) (grammarTabstop g)
        + 2 * length (grammarRecovers g ++ grammarExpects g ++ grammarMessages g)
        + maybe 0 (length . unLoc) (grammarDeriving g)
    rule r = 1 + length (ruleParams r) + length (ruleTemplateParams r) + maybe 0 (const 1) (ruleAnnotation r) + sum (map alt (ruleAlts r))
    alt a = 1 + sum (map item (altItems a)) + maybe 0 (const 1) (altAction a) + maybe 0 (const 1) (altConstructor a)
    item i = 1 + expr (itemExpr i)
    expr = \case
      ELit {} -> 1
      EClass {} -> 1
      EAny -> 1
      ERef _ _ args -> 1 + length args
      EGroup seqs -> 1 + sum [1 + sum (map item s) | s <- seqs]
      EStar e -> 1 + expr e
      EPlus e -> 1 + expr e
      EOpt e -> 1 + expr e
      EAnd e -> 1 + expr e
      ENot e -> 1 + expr e
      ECapture e -> 1 + expr e
      EDiscard e -> 1 + expr e
      ELabel _ e _ -> 1 + expr e
      EPred {} -> 1
      ETemplate _ _ es args -> 1 + sum (map expr es) + length args

astTests :: [FilePath] -> TestTree
astTests conformance =
  testGroup
    "the syntax tree"
    [ goldenVsString "a grammar with every kind of node" "test/golden/ast.json" $ do
        let r = analyzeGrammar astGrammar
        diagnostics r @?= []
        pure (BL.fromStrict (TE.encodeUtf8 (prettyTree (field "ast" r) <> "\n")))
    , testCase "the golden file is the tree as JSON" $ do
        golden <- TIO.readFile "test/golden/ast.json"
        parseJson golden @?= Just (field "ast" (analyzeGrammar astGrammar))
    , testCase "%expect and %message have a name and the string as written (ADR 0089)" $ do
        let r = analyzeGrammar "%module A\n%expect S \"an \\\"s\\\"\"  # c\n%message l \"x # y\"\nS <- 'a' ^l\n"
            directives = [c | c <- children (field "ast" r), textOf "kind" c == "Directive"]
            values c = [(textOf "text" v, member "line" v >>= asInt, member "column" v >>= asInt) | v <- children c]
        diagnostics r @?= []
        map values (drop 1 directives) @?= [[("S", Just 2, Just 9), ("\"an \\\"s\\\"\"", Just 2, Just 11)], [("l", Just 3, Just 10), ("\"x # y\"", Just 3, Just 12)]]
    , testCase "the children of the grammar are in the order of their locations" $ do
        let r = analyzeGrammar "%module A\nS <- 'a' T\n%start S\nT <- 'b'\n%{\nx = 1\n}%\n%nomemo T\n"
            cs = children (field "ast" r)
        map (textOf "kind") cs @?= ["Directive", "Rule", "Directive", "Rule", "Verbatim", "Directive"]
        map (\c -> (member "line" c >>= asInt, member "column" c >>= asInt)) cs @?= [(Just 1, Just 1), (Just 2, Just 1), (Just 3, Just 1), (Just 4, Just 1), (Just 6, Just 1), (Just 8, Just 1)]
    , testGroup
        "the nodes of the conformance grammars are those of the grammar"
        [ testCase f $ do
            src <- TIO.readFile f
            case parseGrammar src of
              Left ds -> assertFailure (show ds)
              Right g -> nodeCount (field "ast" (analyzeGrammar src)) @?= grammarNodes g
        | f <- conformance
        ]
    ]

-- Formatting ----------------------------------------------------------------------

formatTests :: [FilePath] -> TestTree
formatTests conformance =
  testGroup
    "format"
    [ testGroup
        "the text is that of formatGrammar, and formatting it again changes nothing"
        [ testCase f $ do
            src <- TIO.readFile f
            let r = format src
            diagnostics r @?= []
            Right (textOf "text" r) @?= formatGrammar src
            textOf "text" (format (textOf "text" r)) @?= textOf "text" r
        | f <- conformance
        ]
    , testCase "a syntax error has no text and a located error" $ do
        let r = format "%module A\n\nS <- ('a'\n"
        field "text" r @?= Null
        case map diagnostic (diagnostics r) of
          [("error", l, c, m)] -> assertBool "a location and a message" (l > 0 && c > 0 && not (T.null m))
          ds -> assertFailure ("one error expected: " <> show ds)
    ]

-- Requests that are wrong ---------------------------------------------------------

requestTests :: TestTree
requestTests =
  testGroup
    "requests that are wrong get only an error"
    $ [ testCase (name <> " to " <> T.unpack fname) $ case response (f req) of
        Object [("error", String e)] -> assertBool "a message" (not (T.null e))
        v -> assertFailure (T.unpack (renderJson v))
    | (fname, f) <- [("analyze", analyzeJson), ("format", formatJson)]
    , (name, req) <-
        [ ("not JSON", "{\"grammar\": ")
        , ("no grammar", "{\"sourceName\": \"A.hpeg\"}")
        , ("a grammar that is not a string", "{\"grammar\": 1}")
        , ("an array", "[\"%module A\"]")
        ]
    ]
      ++ [ testCase (name <> " to analyze") $ case response (analyzeJson req) of
             Object [("error", String _)] -> pure ()
             v -> assertFailure (T.unpack (renderJson v))
         | (name, req) <-
             [ ("a sourceName that is not a string", "{\"grammar\": \"%module A\\nS <- 'a'\\n\", \"sourceName\": 1}")
             , ("an outputName that is not a string", "{\"grammar\": \"%module A\\nS <- 'a'\\n\", \"outputName\": true}")
             , ("a debugEntry that is not a boolean", "{\"grammar\": \"%module A\\nS <- 'a'\\n\", \"debugEntry\": \"yes\"}")
             ]
         ]

-- The parse of an input with the interpreter (ADR 0090). The cases are
-- written to a golden file, which the Deno tests send to the wasm.
parseTests :: TestTree
parseTests =
  testGroup
    "parse (ADR 0090)"
    ( [ testCase name (response (parseInputJson (renderJson request)) @?= expected)
      | (name, request, expected) <- parseCases
      ]
        ++ [ goldenVsString "the cases for the wasm" "test/golden/parse.jsonl" $
              pure . BL.fromStrict . TE.encodeUtf8 . (<> "\n") . T.intercalate "\n" $
                [renderJson (object [("name", String (T.pack name)), ("request", request), ("response", response (parseInputJson (renderJson request)))]) | (name, request, _) <- parseCases]
           , testCase "requests that are wrong get only an error" $
              mapM_
                ( \req -> case response (parseInputJson req) of
                    Object [("error", String e)] -> assertBool "a message" (not (T.null e))
                    v -> assertFailure (T.unpack (renderJson v))
                )
                [ "{\"grammar\": "
                , "{\"input\": \"a\"}"
                , "{\"grammar\": \"%module A\\nS <- 'a'\\n\"}"
                , "{\"grammar\": \"%module A\\nS <- 'a'\\n\", \"input\": 1}"
                , "{\"grammar\": \"%module A\\nS <- 'a'\\n\", \"input\": \"a\", \"entry\": 1}"
                ]
           ]
    )

-- The cases of parse: a name, the request, and the response expected from
-- what the interpreter gives.
parseCases :: [(String, Value, Value)]
parseCases =
  [ ( "an input the grammar accepts"
    , request grammar "ab" Null
    , answer [] (Bool True) Null (node' "S" 0 2 Null Null [node' "A" 0 1 (String "x") Null [token "TEXT" 0 1 Null "a"], token "TEXT" 1 2 Null "b"])
    )
  , ( "an input the grammar rejects"
    , request grammar "ac" Null
    , answer [] (Bool False) (parseError 1 2 1 ["'b'"] Null "1:2: expected 'b'") Null
    )
  , ( "a label that stops the parse"
    , request "%module M\nS <- 'a' ('b' ^close)\n" "a" Null
    , answer [] (Bool False) (parseError 1 2 1 ["'b'"] (String "close") "1:2: expected 'b'") Null
    )
  , ( "a rule of %entry"
    , request grammar "a" (String "A")
    , answer [] (Bool True) Null (node' "A" 0 1 Null Null [token "TEXT" 0 1 Null "a"])
    )
  , ( "an entry that is not in %entry"
    , request grammar "ab" (String "S")
    , answer [diag 1 1 "S is not a rule of %entry"] Null Null Null
    )
  , ( "a grammar with an error"
    , request "%module M\nS <- T\n" "a" Null
    , answer [diag 2 6 "undefined rule T"] Null Null Null
    )
  , ( "a grammar that the interpreter cannot interpret"
    , request "%module M\nS <- n:$[a-z]+ !{ isKeyword n }\n" "a" Null
    , answer [diag 2 18 "the interpreter cannot evaluate the predicate !{ isKeyword n }"] Null Null Null
    )
  , ( "offsets in bytes and columns in code points"
    , request "%module M\nS <- 'あ' 'い'\n" "あう" Null
    , answer [] (Bool False) (parseError 1 2 3 ["'い'"] Null "1:2: expected 'い'") Null
    )
  , ( "the tree of a text outside ASCII"
    , request "%module M\nS <- 'あ' 'い'\n" "あい" Null
    , answer [] (Bool True) Null (node' "S" 0 6 Null Null [token "TEXT" 0 6 Null "あい"])
    )
  ]
  where
    grammar = "%module M\n%entry A\nS <- x:A 'b'\nA <- 'a'\n"
    request g i e = object [("grammar", String g), ("input", String i), ("entry", e)]
    answer ds accepted err tree = object [("diagnostics", Array ds), ("accepted", accepted), ("parseError", err), ("tree", tree)]
    diag l c m = object [("severity", String "error"), ("line", int l), ("column", int c), ("message", String m)]
    parseError l c o expected lbl m =
      object [("line", int l), ("column", int c), ("offset", int o), ("expected", Array (map String expected)), ("label", lbl), ("message", String m)]
    node' k s e lbl text cs = object [("kind", String k), ("start", int s), ("end", int e), ("label", lbl), ("text", text), ("children", Array cs)]
    token k s e lbl t = node' k s e lbl (String t) []

-- The fixes of the security audit of 2026-11-07 (ADR 0080).
auditFixTests :: TestTree
auditFixTests =
  testGroup
    "security fixes (ADR 0080)"
    [ testCase "the request of the audit with a newline in sourceName gets a diagnostic and no module (SEC-05)" $ do
        exists <- doesFileExist "../docs/audits/2026-11-07-srcname-req.json"
        if not exists
          then pure ()
          else do
            req <- TIO.readFile "../docs/audits/2026-11-07-srcname-req.json"
            let r = response (analyzeJson req)
            map diagnostic (diagnostics r) @?= [("error", 1, 1, "the file name contains a control character")]
            field "module" r @?= Null
    , testCase "an outputName with a control character gets a diagnostic and no module (SEC-05)" $ do
        let r = analyze [("grammar", String "%module A\nS <- 'a'\n"), ("outputName", String "A.hs\r")]
        map diagnostic (diagnostics r) @?= [("error", 1, 1, "the file name contains a control character")]
        field "module" r @?= Null
    , testCase "a grammar of 257 levels gets a diagnostic from analyze and format (SEC-06)" $ do
        let g = "%module A\nS <- " <> T.replicate 257 "(" <> "'a'" <> T.replicate 257 ")" <> "\n"
            expected = [("error", 2, 262, "the expression nests deeper than 256")]
        map diagnostic (diagnostics (analyzeGrammar g)) @?= expected
        map diagnostic (diagnostics (format g)) @?= expected
        field "text" (format g) @?= Null
    , testCase "a request whose grammar is an array of 257 levels gets only an error (SEC-06)" $
        forM_ [analyzeJson, formatJson] $ \f ->
          case response (f ("{\"grammar\": " <> T.replicate 257 "[" <> T.replicate 257 "]" <> "}")) of
            Object [("error", String e)] -> e @?= "the request is not JSON"
            v -> assertFailure (T.unpack (renderJson v))
    ]

-- The output formats of parse (ADR 0112) ------------------------------------------

-- A request of parse without its format: the grammar, the input, the entry
-- and the libraries by path.
data ParseRequest = ParseRequest
  { prGrammar :: Text
  , prInput :: Text
  , prEntry :: Maybe Text
  , prImports :: [(Text, Text)]
  }

simpleRequest :: Text -> Text -> ParseRequest
simpleRequest g i = ParseRequest g i Nothing []

-- The request with a format, or without one for Nothing.
withFormat :: Maybe Value -> ParseRequest -> Text
withFormat fmt r =
  renderJson . object $
    maybe [] (\f -> [("format", f)]) fmt
      ++ [("grammar", String (prGrammar r)), ("input", String (prInput r))]
      ++ maybe [] (\e -> [("entry", String e)]) (prEntry r)
      ++ [("imports", object [(p, String t) | (p, t) <- prImports r]) | not (null (prImports r))]

formatted :: Text -> ParseRequest -> BS.ByteString
formatted f = parseInput . withFormat (Just (String f))

-- Run peg-hs parse --interpret with a format on the request put in files:
-- the exit code, the standard output and the standard error, as bytes.
runInterpret :: Text -> ParseRequest -> IO (ExitCode, BS.ByteString, BS.ByteString)
runInterpret = runInterpretWith []

-- runInterpret with more options of peg-hs parse.
runInterpretWith :: [String] -> Text -> ParseRequest -> IO (ExitCode, BS.ByteString, BS.ByteString)
runInterpretWith options fmt r = withSystemTempDirectory "peg-wasm-test" $ \dir -> do
  BS.writeFile (dir </> "G.hpeg") (utf8 (prGrammar r))
  BS.writeFile (dir </> "input.txt") (utf8 (prInput r))
  forM_ (prImports r) $ \(p, t) -> do
    createDirectoryIfMissing True (takeDirectory (dir </> T.unpack p))
    BS.writeFile (dir </> T.unpack p) (utf8 t)
  let args = ["parse", "--interpret", "--format", T.unpack fmt] ++ options ++ maybe [] (\e -> ["--entry", T.unpack e]) (prEntry r) ++ ["G.hpeg", "input.txt"]
  code <-
    withBinaryFile (dir </> "stdout") WriteMode $ \out ->
      withBinaryFile (dir </> "stderr") WriteMode $ \err -> do
        (_, _, _, ph) <- createProcess (proc "peg-hs" args) {cwd = Just dir, std_out = UseHandle out, std_err = UseHandle err}
        waitForProcess ph
  (,,) code <$> BS.readFile (dir </> "stdout") <*> BS.readFile (dir </> "stderr")

-- The bytes without a last newline.
chomp :: BS.ByteString -> BS.ByteString
chomp b = fromMaybe b (BS.stripSuffix "\n" b)

utf8 :: Text -> BS.ByteString
utf8 = TE.encodeUtf8

cborText :: Text -> BS.ByteString
cborText = renderCbor . RJ.JString

-- A value of Peg.Lsp.Json as one of Peg.Runtime.Json, as ADR 0112 maps the
-- diagnostics.
toRuntimeJson :: Value -> RJ.Json
toRuntimeJson = \case
  Null -> RJ.JNull
  Bool b -> RJ.JBool b
  Number n -> maybe RJ.JNull RJ.JNumber (readMaybe (T.unpack n))
  String s -> RJ.JString s
  Array vs -> RJ.JArray (map toRuntimeJson vs)
  Object kvs -> RJ.JObject [(k, toRuntimeJson v) | (k, v) <- kvs]

-- The grammars and inputs of the tests.
acceptedRequest, rejectedRequest, emptyRequest, twoErrorsRequest, entryRequest, importsRequest, nonAsciiRequest :: ParseRequest
acceptedRequest = simpleRequest entryGrammar "ab"
rejectedRequest = simpleRequest entryGrammar "ac"
emptyRequest = simpleRequest "%module M\nS <- 'a'*\n" ""
twoErrorsRequest =
  simpleRequest
    (T.unlines ["%module M", "%recover semi SkipSemi", "S <- Item*", "Item <- '(' Word (';' ^semi) ')' / Word ';'", "Word <- $[ab]+ ' '?", "SkipSemi <- (!';' .)* ';'?"])
    "(a b;)(b a;)"
entryRequest = (simpleRequest entryGrammar "a") {prEntry = Just "A"}
importsRequest = ParseRequest importingGrammar "a=b" Nothing [("lex/Ident.hpeg", identLibrary)]
nonAsciiRequest = simpleRequest "%module M\nS <- 'あ' 'い'\n" "あい"

-- Requests whose tree response has diagnostics.
undefinedRuleRequest, notEntryRequest :: ParseRequest
undefinedRuleRequest = simpleRequest "%module M\nS <- T\n" "a"
notEntryRequest = (simpleRequest entryGrammar "ab") {prEntry = Just "S"}

entryGrammar :: Text
entryGrammar = "%module M\n%entry A\nS <- x:A 'b'\nA <- 'a'\n"

-- A grammar whose predicate the interpreter cannot evaluate, and requests
-- of it (ADR 0113).
keywordGrammar :: Text
keywordGrammar = "%module M\nS <- n:$[a-z]+ !{ isKeyword n } ';'\n"

-- A request with the member predicates, or without it for Nothing.
withPredicates :: Maybe Value -> Text -> ParseRequest -> Text
withPredicates predicates f r = case parseJson (withFormat (Just (String f)) r) of
  Just (Object kvs) -> renderJson (Object (kvs ++ maybe [] (\p -> [("predicates", p)]) predicates))
  _ -> error "not an object"

ignored :: Text -> ParseRequest -> BS.ByteString
ignored f = parseInput . withPredicates (Just (String "ignore")) f

predicatesTests :: TestTree
predicatesTests =
  testGroup
    "predicates that the interpreter cannot evaluate (ADR 0113)"
    [ testGroup "ADR 0113 I13: predicates other than \"ignore\" and null is an error" $
        [ testCase ("ADR 0113 I13: " <> T.unpack f <> " " <> T.unpack (renderJson p)) $
            parseInput (withPredicates (Just p) f acceptedRequest) @?= errorResponse fmt "predicates is not \"ignore\" or null"
        | (f, fmt) <- [("tree", Tree), ("cst", Cst), ("json", Json), ("cbor", Cbor)]
        , p <- [String "all", Bool True, Number "1"]
        ]
    , testCase "ADR 0113 I13: predicates left out, null and with a grammar that the interpreter accepts, \"ignore\", give the same bytes" $
        forM_ ["tree", "cst", "json", "cbor"] $ \f -> forM_ [acceptedRequest, rejectedRequest, entryRequest, importsRequest] $ \r -> do
          let without = parseInput (withPredicates Nothing f r)
          parseInput (withPredicates (Just Null) f r) @?= without
          ignored f r @?= without
    , testCase "ADR 0113 I6: without \"ignore\", the predicate is an error as before" $
        map diagnostic (diagnostics (response (TE.decodeUtf8 (parseInput (withPredicates Nothing "tree" (simpleRequest keywordGrammar "if;"))))))
          @?= [("error", 2, 18, "the interpreter cannot evaluate the predicate !{ isKeyword n }")]
    , testCase "ADR 0113 I6: the warning is a diagnostic of tree, and the tree is there" $ do
        let tree = response (TE.decodeUtf8 (ignored "tree" (simpleRequest keywordGrammar "if;")))
        map diagnostic (diagnostics tree) @?= [("warning", 2, 18, "the predicate !{ isKeyword n } is ignored")]
        field "accepted" tree @?= Bool True
    , testGroup "ADR 0113 I6: with the warnings alone, json and cbor have the result of peg-hs parse --interpret --ignore-predicates" $
        [ testCase ("ADR 0113 I6: " <> name) $ do
            let w = Array [object [("severity", String "warning"), ("line", int 2), ("column", int 18), ("message", String "the predicate !{ isKeyword n } is ignored")]]
            (_, json, _) <- runInterpretWith ["--ignore-predicates"] "json" r
            ignored "json" r @?= "{\"diagnostics\":" <> utf8 (renderJson w) <> ",\"result\":" <> chomp json <> "}"
            (_, cbor, _) <- runInterpretWith ["--ignore-predicates"] "cbor" r
            ignored "cbor" r @?= BS.concat [BS.singleton 0xA2, cborText "diagnostics", renderCbor (toRuntimeJson w), cborText "result", cbor]
            (code, out, err) <- runInterpretWith ["--ignore-predicates"] "cst" r
            let expected = case code of
                  ExitSuccess -> object [("diagnostics", w), ("output", String (TE.decodeUtf8 out)), ("message", Null)]
                  _ -> object [("diagnostics", w), ("output", Null), ("message", String (last (T.lines (TE.decodeUtf8 err))))]
            ignored "cst" r @?= utf8 (renderJson expected)
        | (name, r) <- [("an accepted input", simpleRequest keywordGrammar "if;"), ("a rejected input", simpleRequest keywordGrammar "if")]
        ]
    , testCase "ADR 0113 I6: errors before the interpreter come without the warnings" $
        map diagnostic (diagnostics (response (TE.decodeUtf8 (ignored "tree" (simpleRequest "%module M\nS <- T !{ f 1 }\n" "a")))))
          @?= [("error", 2, 6, "undefined rule T")]
    ]

outputFormatTests :: TestTree
outputFormatTests =
  testGroup
    "output formats of parse (ADR 0112)"
    [ testGroup "ADR 0112 I1: no format, null and tree give the same bytes" $
        [ testCase ("ADR 0112 I1: " <> name) $ do
            let without = parseInput (renderJson request)
                with f = parseInput (renderJson (withMember request f))
            with Null @?= without
            with (String "tree") @?= without
            without @?= utf8 (parseInputJson (renderJson request))
        | (name, request) <- [(n, q) | (n, q, _) <- parseCases] ++ [("a request without grammar", object [("input", String "a")])]
        ]
    , testGroup "ADR 0112 I2: json embeds the output of peg-hs parse --format json" $
        [ testCase ("ADR 0112 I2: " <> name) $ do
            (_, out, _) <- runInterpret "json" r
            assertBool "the CLI writes a result" (not (BS.null out))
            check out
            formatted "json" r @?= "{\"diagnostics\":[],\"result\":" <> chomp out <> "}"
        | (name, r, check) <-
            [ ("an empty input", emptyRequest, const (pure ()))
            , ("an input with two syntax errors", twoErrorsRequest, \out -> (fmap length . asArray =<< member "errors" =<< parseJson (TE.decodeUtf8 out)) @?= Just 2)
            , ("a request with entry", entryRequest, const (pure ()))
            , ("a request with imports", importsRequest, const (pure ()))
            ]
        ]
    , testGroup "ADR 0112 I3: cbor ends with the output of peg-hs parse --format cbor" $
        [ testCase ("ADR 0112 I3: " <> name) $ do
            (_, out, _) <- runInterpret "cbor" r
            assertBool "the CLI writes a result" (not (BS.null out))
            formatted "cbor" r @?= BS.concat [BS.singleton 0xA2, cborText "diagnostics", BS.singleton 0x80, cborText "result", out]
        | (name, r) <- [("an accepted input", acceptedRequest), ("an input with a syntax error", rejectedRequest), ("a request with imports", importsRequest)]
        ]
    , testGroup "ADR 0112 I4: cst has the output or the message of peg-hs parse --format cst" $
        [ testCase ("ADR 0112 I4: " <> name) $ do
            (code, out, err) <- runInterpret "cst" r
            code @?= expectedCode
            let expected = case code of
                  ExitSuccess -> object [("diagnostics", Array []), ("output", String (TE.decodeUtf8 out)), ("message", Null)]
                  _ -> object [("diagnostics", Array []), ("output", Null), ("message", String (TE.decodeUtf8 (chomp err)))]
            formatted "cst" r @?= utf8 (renderJson expected)
        | (name, r, expectedCode) <-
            [ ("an accepted input", acceptedRequest, ExitSuccess)
            , ("a rejected input", rejectedRequest, ExitFailure 1)
            , ("an input outside ASCII", nonAsciiRequest, ExitSuccess)
            ]
        ]
    , testCase "ADR 0112 I4: the output outside ASCII is not escaped" $
        case parseJson (TE.decodeUtf8 (formatted "cst" nonAsciiRequest)) >>= member "output" >>= asText of
          Just o -> assertBool (T.unpack o) ("あい" `T.isInfixOf` o)
          Nothing -> assertFailure "no output"
    , testGroup "ADR 0112 I5: with diagnostics, the formats have the diagnostics of tree and no result" $
        [ testCase ("ADR 0112 I5: " <> name) $ do
            let tree = response (TE.decodeUtf8 (formatted "tree" r))
                ds = field "diagnostics" tree
            assertBool "diagnostics" (not (null (diagnostics tree)))
            formatted "json" r @?= utf8 ("{\"diagnostics\":" <> renderJson ds <> ",\"result\":null}")
            formatted "cst" r @?= utf8 ("{\"diagnostics\":" <> renderJson ds <> ",\"output\":null,\"message\":null}")
            formatted "cbor" r @?= BS.concat [BS.singleton 0xA2, cborText "diagnostics", renderCbor (toRuntimeJson ds), cborText "result", BS.singleton 0xF6]
        | (name, r) <- [("a grammar that calls an undefined rule", undefinedRuleRequest), ("an entry that is not in %entry", notEntryRequest)]
        ]
    , testGroup "ADR 0112 I6: a format that is not one of the four is a JSON error" $
        [ testCase ("ADR 0112 I6: " <> name) $
            parseInput request @?= "{\"error\":\"format is not one of tree, cst, json or cbor\"}"
        | (name, request) <-
            [ ("yaml", withFormat (Just (String "yaml")) acceptedRequest)
            , ("a number", withFormat (Just (Number "1")) acceptedRequest)
            , ("yaml without grammar", renderJson (object [("format", String "yaml"), ("input", String "a")]))
            ]
        ]
    , testGroup "ADR 0112 I7: an error of a cbor request is a CBOR map" $
        [ testCase ("ADR 0112 I7: " <> name) $ do
            let json = response (TE.decodeUtf8 (parseInput (renderJson (object (("format", String "json") : members)))))
            m <- maybe (assertFailure "no error") pure (member "error" json >>= asText)
            parseInput (renderJson (object (("format", String "cbor") : members))) @?= BS.concat [BS.singleton 0xA1, cborText "error", cborText m]
        | (name, members) <-
            [ ("no input", [("grammar", String "%module A\nS <- 'a'\n")])
            , ("no grammar", [("input", String "a")])
            , ("a grammar that is not a string", [("grammar", Number "1"), ("input", String "a")])
            , ("an input that is not a string", [("grammar", String "%module A\nS <- 'a'\n"), ("input", Bool True)])
            ]
        ]
    , testCase "ADR 0112 I7: a cbor request without input gets the error of no input" $
        parseInput (renderJson (object [("format", String "cbor"), ("grammar", String "%module A\nS <- 'a'\n")]))
          @?= BS.concat [BS.singleton 0xA1, cborText "error", cborText "the request has no input"]
    , testCase "ADR 0112 I8: the first byte tells CBOR from JSON" $ do
        let cbor = [formatted "cbor" r | r <- [acceptedRequest, rejectedRequest, undefinedRuleRequest, notEntryRequest]] ++ [parseInput "{\"format\": \"cbor\"}"]
            json =
              [formatted f r | f <- ["tree", "cst", "json"], r <- [acceptedRequest, rejectedRequest, undefinedRuleRequest]]
                ++ map parseInput ["{\"format\": \"yaml\"}", "{\"format\": 1}", "not json", "{\"format\": \"json\"}", "{}"]
        forM_ cbor $ \b -> assertBool (show b) (BS.take 1 b `elem` [BS.singleton 0xA1, BS.singleton 0xA2])
        forM_ json $ \b -> BS.take 1 b @?= "{"
    , testCase "ADR 0112 I8: requestFormat reads only the format" $
        map requestFormat ["{\"format\": \"cbor\"}", "{\"format\": \"json\"}", "{\"format\": \"cst\"}", "{\"format\": \"tree\"}", "{}", "{\"format\": \"yaml\"}", "not json", "{\"format\": null}"]
          @?= [Cbor, Json, Cst, Tree, Tree, Tree, Tree, Tree]
    , testCase "ADR 0112 I8: an exception is CBOR only when the format is cbor" $ do
        errorResponse Cbor "internal error: boom" @?= BS.concat [BS.singleton 0xA1, cborText "error", cborText "internal error: boom"]
        forM_ [Tree, Cst, Json] $ \f -> errorResponse f "internal error: boom" @?= utf8 (errorJson "internal error: boom")
    ]
  where
    withMember v f = case v of
      Object kvs -> Object (kvs ++ [("format", f)])
      _ -> v
