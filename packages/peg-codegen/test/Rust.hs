{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Tests for the arena-backed safe Rust code generator (ADR 0154).
module Rust (rustTests) where

import Control.Monad (forM_, when)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as BC
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.IO as TIO
import Peg.Codegen.Rust (RustOptions (..), defaultRustOptions, generateRustFromSource)
import Peg.Grammar (messageText)
import Peg.Grammar.Check (check)
import Peg.Grammar.Interpret (Interpreter, interpretRecoverWith, interpreter, interpreterIgnoringPredicates, interpreterKindName)
import Peg.Grammar.Parser (parseGrammar)
import Peg.Grammar.Templates (expandTemplates)
import Peg.Runtime.Cbor (renderInvalidUtf8ErrorCbor, renderParseResultCborPure)
import Peg.Runtime (Utf8Error (..), decodeInput)
import Peg.Runtime.Internal (defaultConfig)
import System.Directory (createDirectoryIfMissing, findExecutable, getTemporaryDirectory, removePathForcibly)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.IO (hClose)
import System.Process (CreateProcess (..), StdStream (..), proc, readProcessWithExitCode, waitForProcess, withCreateProcess)
import Test.Tasty
import Test.Tasty.HUnit

rustTests :: TestTree
rustTests =
  testGroup
    "rust arena codegen (ADR 0154)"
    [ testCase "ADR 0154: rejects predicates by default and accepts with --ignore-predicates" $ do
        let src = "%module M\n%syntax\nS <- a:$[a-z]+ !{ a == \"if\" }\n"
        case generateRustFromSource defaultRustOptions src of
          Left ds ->
            assertBool
              ("expected predicate rejection diagnostic, got: " <> show ds)
              (any (T.isInfixOf "predicate" . T.toLower . messageText (const "")) ds)
          Right _ -> assertFailure "expected predicate grammar to be rejected without ignore-predicates"
        case generateRustFromSource defaultRustOptions {rustIgnorePredicates = True} src of
          Left ds -> assertFailure ("expected ignore-predicates to succeed, got: " <> show ds)
          Right code -> assertBool "contains #![forbid(unsafe_code)]" ("#![forbid(unsafe_code)]" `T.isInfixOf` code)
    , testCase "ADR 0154: rejects parameterized rules in Phase 1" $ do
        let src = "%module M\nS <- R(1)\nR(n :: Int) <- 'a'\n"
        case generateRustFromSource defaultRustOptions src of
          Left ds ->
            assertBool
              ("expected parameterized rule rejection diagnostic, got: " <> show ds)
              (any (T.isInfixOf "parameter" . T.toLower . messageText (const "")) ds)
          Right _ -> assertFailure "expected parameterized rule grammar to be rejected"
    , testCase "ADR 0154 I3: generated Rust module compiles with forbid(unsafe_code) and no crates" $
        withRustc $ \rustc -> do
          src <- TIO.readFile "test/fixtures/Recover.hpeg"
          code <- either (assertFailure . show) pure (generateRustFromSource defaultRustOptions {rustSourceName = "Recover.hpeg"} src)
          assertBool "forbid(unsafe_code) attribute present" ("#![forbid(unsafe_code)]" `T.isInfixOf` code)
          withTempDir "adr0154-lib" $ \dir -> do
            let rs = dir </> "recover_parser.rs"
                rlib = dir </> "librecover_parser.rlib"
            TIO.writeFile rs code
            (ec, out, err) <- readProcessWithExitCode rustc ["--crate-type", "lib", "--edition", "2021", "--deny", "warnings", rs, "-o", rlib] ""
            assertEqual ("rustc failed:\n" <> out <> err) ExitSuccess ec
    , testCase "ADR 0154 I1: Rust arena parser matches peg-hs parse CBOR parity" $
        withRustc $ \rustc -> do
          forM_ parityCases $ \(name, fixturePath, ignorePreds, inputs) -> do
            src <- TIO.readFile fixturePath
            code <-
              either
                (\ds -> assertFailure (name <> ": generateRust failed: " <> show ds))
                pure
                (generateRustFromSource defaultRustOptions {rustSourceName = fixturePath, rustIgnorePredicates = ignorePreds} src)
            ip <- buildInterp ignorePreds src
            withTempDir ("adr0154-" <> name) $ \dir -> do
              let bin = dir </> "driver"
              compileDriver rustc dir code bin
              forM_ inputs $ \(label, bytes) -> do
                let (expCode, expBytes) = referenceCbor ip bytes
                (gotCode, gotBytes) <- runBin bin bytes
                assertEqual (name <> " / " <> label <> " exit code") expCode gotCode
                assertEqual (name <> " / " <> label <> " CBOR bytes") expBytes gotBytes
    , testCase "ADR 0154 I2: Rust arena parser rejects invalid UTF-8 without parsing" $
        withRustc $ \rustc -> do
          -- Inline copy of Boundary.hpeg so the test runs self-contained inside cabal sdist.
          let src = "%module M\n\nSum <- Num ('+' Num)*\n\nNum <- $[0-9]+\n"
          code <- either (assertFailure . show) pure (generateRustFromSource defaultRustOptions {rustSourceName = "Boundary.hpeg"} src)
          ip <- buildInterp False src
          let invalidCases =
                [ ("invalid-ff", BS.pack [0x61, 0x0A, 0xFF])
                , ("bom-invalid", BS.pack [0xEF, 0xBB, 0xBF, 0x61, 0xFF])
                , ("bom-immediate-invalid", BS.pack [0xEF, 0xBB, 0xBF, 0x80])
                , ("overlong-2", BS.pack [0xC0, 0xAF])
                , ("surrogate", BS.pack [0xED, 0xA0, 0x80])
                , ("above-max", BS.pack [0xF4, 0x90, 0x80, 0x80])
                , ("truncated-3", BS.pack [0xE3, 0x81])
                , ("truncated-4", BS.pack [0xF0, 0x9F, 0x98])
                , ("crlf-then-invalid", BS.pack [0x61, 0x0D, 0x0A, 0xE3, 0x81, 0x82, 0xFE])
                , ("empty-ok", BS.empty)
                , ("bom-only-ok", BS.pack [0xEF, 0xBB, 0xBF])
                , ("bom-sum-ok", BS.pack [0xEF, 0xBB, 0xBF, 0x31, 0x2B, 0x32])
                , ("unfinished", BC.pack "1+")
                , ("sum-ok", BC.pack "1+22+333")
                ]
          withTempDir "adr0154-utf8" $ \dir -> do
            let bin = dir </> "driver"
            compileDriver rustc dir code bin
            forM_ invalidCases $ \(label, bytes) -> do
              let (expCode, expBytes) = referenceCbor ip bytes
              (gotCode, gotBytes) <- runBin bin bytes
              assertEqual ("Boundary / " <> label <> " exit code") expCode gotCode
              assertEqual ("Boundary / " <> label <> " CBOR bytes") expBytes gotBytes
    , testCase "ADR 0154 I4: ParserArena reset reuses buffers without growth or state leak" $
        withRustc $ \rustc -> do
          src <- TIO.readFile "test/fixtures/Recover.hpeg"
          code <- either (assertFailure . show) pure (generateRustFromSource defaultRustOptions {rustSourceName = "Recover.hpeg"} src)
          withTempDir "adr0154-reset" $ \dir -> do
            let rs = dir </> "parser.rs"
                mainRs = dir </> "main.rs"
                bin = dir </> "reset_test"
            TIO.writeFile rs code
            writeFile mainRs $
              unlines
                [ "mod parser;"
                , "fn main() {"
                , "    let samples: [&[u8]; 6] = ["
                , "        b\"hello [em world]\\n\\nsecond paragraph\","
                , "        b\"hello [unclosed\\n\\nnext\","
                , "        b\"[123bad] text\","
                , "        b\"\","
                , "        b\"\\xEF\\xBB\\xBFhi \\xe3\\x81\\x82\\r\\n[b x]\","
                , "        b\"ok\\xFFbad\","
                , "    ];"
                , "    // Compute single-shot reference outputs."
                , "    let refs: Vec<(u8, Vec<u8>)> = samples.iter().map(|s| {"
                , "        let mut a = parser::ParserArena::new();"
                , "        let o = a.parse_cbor_cst(s);"
                , "        (o.code, o.cbor.to_vec())"
                , "    }).collect();"
                , "    let mut arena = parser::ParserArena::new();"
                , "    // Warm up on every sample."
                , "    for s in &samples {"
                , "        let _ = arena.parse_cbor_cst(s);"
                , "    }"
                , "    let cap_after_warmup = arena.total_capacity();"
                , "    for round in 0..100usize {"
                , "        let idx = round % samples.len();"
                , "        let out = arena.parse_cbor_cst(samples[idx]);"
                , "        assert_eq!(out.code, refs[idx].0, \"code mismatch at round {}\", round);"
                , "        assert_eq!(out.cbor, refs[idx].1.as_slice(), \"cbor mismatch at round {}\", round);"
                , "        assert_eq!(arena.total_capacity(), cap_after_warmup, \"capacity grew at round {}\", round);"
                , "    }"
                , "}"
                ]
            (ec, out, err) <- readProcessWithExitCode rustc ["--edition", "2021", "--deny", "warnings", mainRs, "-o", bin] ""
            assertEqual ("rustc failed:\n" <> out <> err) ExitSuccess ec
            (rec, rout, rerr) <- readProcessWithExitCode bin [] ""
            assertEqual ("reset_test failed:\n" <> rout <> rerr) ExitSuccess rec
    ]

parityCases :: [(String, FilePath, Bool, [(String, BS.ByteString)])]
parityCases =
  [ ( "Recover"
    , "test/fixtures/Recover.hpeg"
    , False
    , [ ("empty", "")
      , ("bom-only", BS.pack [0xEF, 0xBB, 0xBF])
      , ("valid-simple", "hello world\n")
      , ("valid-cmd", "a [em bold [i x]] b\n\ncd\n")
      , ("multibyte-crlf", TE.encodeUtf8 "こんにちは\r\n[em 世界]\n\n次")
      , ("missing-name", "[123] ok\n\nnext")
      , ("unclosed-cmd", "a [em hi\n\nb")
      , ("nested-unclosed", "[a [b x\n\ny")
      , ("invalid-utf8", BS.pack [0x61, 0x0A, 0xFF])
      ]
    )
  , ( "RecoverInsert"
    , "test/fixtures/RecoverInsert.hpeg"
    , False
    , [ ("empty", "")
      , ("ok", "a=1;b=2;")
      , ("err", "a=;=2;")
      ]
    )
  , ( "RecoverLeft"
    , "test/fixtures/RecoverLeft.hpeg"
    , False
    , [ ("empty", "")
      , ("ok", "1+2+3")
      , ("err", "1++2")
      , ("trailing", "1+")
      ]
    )
  , ( "RecoverShared"
    , "test/fixtures/RecoverShared.hpeg"
    , False
    , [ ("empty", "")
      , ("ok", "a;b;")
      , ("err", "a;;")
      ]
    )
  , ( "RecoverVoidSyntax"
    , "test/fixtures/RecoverVoidSyntax.hpeg"
    , False
    , [ ("empty", "")
      , ("ok", "a;")
      , ("err", "x;")
      ]
    )
  , ( "ExpectSyntax"
    , "test/fixtures/ExpectSyntax.hpeg"
    , False
    , [ ("empty", "")
      , ("ok", "1+2")
      , ("err-start", "+2")
      , ("err-mid", "1+")
      ]
    )
  , ( "UnicodeSyntax"
    , "test/fixtures/UnicodeSyntax.hpeg"
    , False
    , [ ("empty", "")
      , ("jp", TE.encodeUtf8 "あいう")
      , ("bad", TE.encodeUtf8 "123")
      ]
    )
  , ( "Syntax"
    , "test/fixtures/Syntax.hpeg"
    , False
    , [ ("empty", "")
      , ("ok", "1+2*3")
      , ("bad", "1+")
      ]
    )
  , ( "TemplatesSyntax"
    , "test/fixtures/TemplatesSyntax.hpeg"
    , False
    , [ ("empty", "")
      , ("ok", "a,b,c")
      , ("bad", "a,")
      ]
    )
  ]

buildInterp :: Bool -> T.Text -> IO Interpreter
buildInterp ignorePreds src = do
  g0 <- either (assertFailure . show) pure (parseGrammar src)
  g <- either (assertFailure . show) pure (expandTemplates g0)
  an <- either (assertFailure . show) pure (check g)
  let eIp = if ignorePreds then snd (interpreterIgnoringPredicates g an) else interpreter g an
  either (assertFailure . show) pure eIp

withRustc :: (FilePath -> IO ()) -> IO ()
withRustc action =
  findExecutable "rustc" >>= \case
    Nothing -> pure ()
    Just rustc -> action rustc

withTempDir :: String -> (FilePath -> IO a) -> IO a
withTempDir prefix action = do
  tmp <- getTemporaryDirectory
  let dir = tmp </> prefix
  removePathForcibly dir
  createDirectoryIfMissing True dir
  r <- action dir
  removePathForcibly dir
  pure r

compileDriver :: FilePath -> FilePath -> T.Text -> FilePath -> IO ()
compileDriver rustc dir code bin = do
  let rs = dir </> "parser.rs"
      mainRs = dir </> "main.rs"
  TIO.writeFile rs code
  writeFile mainRs $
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
  (ec, out, err) <- readProcessWithExitCode rustc ["--edition", "2021", "--deny", "warnings", mainRs, "-o", bin] ""
  assertEqual ("rustc failed:\n" <> out <> err) ExitSuccess ec

runBin :: FilePath -> BS.ByteString -> IO (Int, BS.ByteString)
runBin bin input =
  withCreateProcess (proc bin []) {std_in = CreatePipe, std_out = CreatePipe, std_err = CreatePipe} $ \mIn mOut mErr ph -> do
    case mIn of
      Just hIn -> BS.hPut hIn input >> hClose hIn
      Nothing -> pure ()
    out <- maybe (pure BS.empty) BS.hGetContents mOut
    err <- maybe (pure BS.empty) BS.hGetContents mErr
    ec <- waitForProcess ph
    when (not (BS.null err)) $ assertFailure ("unexpected stderr: " <> BC.unpack err)
    let code = case ec of
          ExitSuccess -> 0
          ExitFailure n -> n
    pure (code, out)

referenceCbor :: Interpreter -> BS.ByteString -> (Int, BS.ByteString)
referenceCbor ip bytes = case decodeInput bytes of
  Left (Utf8Error p) -> (2, renderInvalidUtf8ErrorCbor p)
  Right txt ->
    let (tree, errs, _) = interpretRecoverWith defaultConfig ip Nothing txt
        cbor = renderParseResultCborPure (interpreterKindName ip) tree errs Nothing
     in (if null errs then 0 else 1, cbor)
