{-# LANGUAGE OverloadedStrings #-}

-- | @peg-hs ffi@: write the Haskell sources of a C library of a grammar
-- (ADR 0111). The library has the entry @<prefix>_parse_cbor@, which
-- returns the CBOR of @peg-hs parse --format cbor@ (ADR 0107), and
-- @<prefix>_free@. The command writes the modules that the compiled path
-- of @peg-hs parse@ generates, a module of @foreign export@s, the sources
-- of peg-runtime and a C header; the user builds the library with GHC.
module Command.Ffi
  ( ffiCommand
  , defaultPrefix
  , validPrefix
  ) where

import Control.Exception (IOException, try)
import Data.Char (isAsciiLower, isDigit, toLower, toUpper)
import Data.List (isPrefixOf)
import Data.Maybe (fromMaybe, isJust)
import qualified Data.Text as T
import Diagnostics (reportErrors)
import Embedded (runtimeSources)
import FileIO (Access (..), FileError (..), Reason (..), readUtf8, reportFileError, writeUtf8)
import Command.Parse (hasAstModule)
import Imports (Loaded (..), loadGrammar)
import Options
import Peg.Codegen (Options (..), generate)
import Peg.Grammar
import Peg.Grammar.Check (Analysis (..), check)
import Peg.Grammar.Templates (expandTemplates, templateNotes)
import System.Directory (createDirectoryIfMissing)
import System.Exit (ExitCode (..))
import System.FilePath (takeDirectory, (</>))
import System.IO (hPutStrLn, stderr)

ffiCommand :: Command
ffiCommand =
  Command
    { cmdName = "ffi"
    , cmdSummary = "write the sources of a C library that parses with a grammar"
    , cmdArguments = "GRAMMAR.hpeg -o DIR"
    , cmdDescription =
        [ "Write the Haskell sources of a C library of the grammar to DIR: the modules that"
        , "peg-hs parse compiles for --format cbor, under DIR/src, the module PegHsFfi.Export"
        , "of the C entry points, the sources of peg-runtime, and the C header DIR/PREFIX.h."
        , "Build a static library from them with ghc -staticlib; peg-hs ffi does not run ghc."
        , ""
        , "The library has PREFIX_parse_cbor, which parses bytes with the start rule and returns"
        , "the CBOR of peg-hs parse --format cbor, and PREFIX_free, which frees it. Call"
        , "hs_init(NULL, NULL) before the first call, and hs_exit() after the last, from one thread."
        , ""
        , "DIR is created if missing; files in it are overwritten, and other files are kept."
        , "PREFIX defaults to the name of %module in lower case with _ for ., such as calc_parser"
        , "for Calc.Parser. Grammars with %env are not supported, nor a %module of PegHsFfi or"
        , "peg-runtime (Peg.Runtime). On an error, DIR is not created and nothing is written."
        ]
    , cmdOptions =
        [ Opt "output" (Just 'o') (Just "DIR") "write the sources and the header to DIR (required)"
        , Opt "prefix" Nothing (Just "NAME") "the prefix of the C functions, of [a-z_][a-z0-9_]* (default: from %module)"
        ]
    , cmdExamples =
        [ ("peg-hs ffi Calc.hpeg -o calc-ffi", "write the sources of the library and calc-ffi/calc_parser.h")
        , ("peg-hs ffi --prefix calc Calc.hpeg -o calc-ffi", "name the functions calc_parse_cbor and calc_free")
        ]
    , cmdRun = run
    }

run :: Parsed -> IO ExitCode
run p = case (parsedArguments p, value "output" p, value "prefix" p) of
  ([_], Nothing, _) -> commandUsageError "ffi" "ffi needs the directory to write to, as -o DIR"
  ([_], _, Just prefix) | not (validPrefix prefix) -> commandUsageError "ffi" ("--prefix takes a name of [a-z_][a-z0-9_]*, not " <> prefix)
  ([grammarFile], Just dir, prefix) ->
    readUtf8 "peg-hs ffi takes a grammar file, not a directory" grammarFile >>= \case
      Left e -> reportFileError e >> pure (ExitFailure 1)
      Right src -> ffiText grammarFile dir prefix src
  ([], _, _) -> commandUsageError "ffi" "ffi needs a grammar file"
  _ -> commandUsageError "ffi" "ffi takes one grammar file"

-- | Whether a name can be the prefix of the C functions.
validPrefix :: String -> Bool
validPrefix = \case
  c : cs -> (isAsciiLower c || c == '_') && all (\x -> isAsciiLower x || isDigit x || x == '_') cs
  [] -> False

-- | The prefix of a module name: in lower case, with @_@ for @.@.
defaultPrefix :: String -> String
defaultPrefix = map (\c -> if c == '.' then '_' else toLower c)

-- Check and generate everything in memory, and only then write.
ffiText :: FilePath -> FilePath -> Maybe String -> T.Text -> IO ExitCode
ffiText grammarFile dir givenPrefix src =
  loadGrammar grammarFile src >>= \loaded -> case loaded >>= \l -> let g0 = loadedGrammar l in either (\ds -> Left (grammarImports g0, templateNotes g0 ds)) (\an -> Right (l, an)) (expandTemplates g0 >>= check) of
    Left (imports, diags) -> reportErrors grammarFile imports diags >> pure (ExitFailure 1)
    Right (Loaded g _, an)
      | isJust (grammarEnv g) -> failWith (grammarFile <> ": peg-hs ffi does not support grammars with %env")
      | collides moduleName -> failWith (grammarFile <> ": %module " <> moduleName <> " is a name of the modules that peg-hs ffi writes (PegHsFfi and Peg.Runtime); give the grammar another %module")
      | not (validPrefix prefix) -> failWith (grammarFile <> ": the default prefix " <> prefix <> " of %module " <> moduleName <> " is not of [a-z_][a-z0-9_]*; give one with --prefix")
      | otherwise ->
          let withAst = hasAstModule g (analysisStart an)
           in case sources g withAst of
                Left diags -> reportErrors grammarFile (grammarImports g) diags >> pure (ExitFailure 1)
                Right files -> write files
      where
        moduleName = T.unpack (unLoc (grammarModule g))
        prefix = fromMaybe (defaultPrefix moduleName) givenPrefix
  where
    failWith msg = hPutStrLn stderr ("peg-hs: " <> msg) >> pure (ExitFailure 1)
    collides m = any (\n -> m == n || (n <> ".") `isPrefixOf` m) ["PegHsFfi", "Peg.Runtime"]
    srcDir = dir </> "src"
    pathOf m = srcDir </> map (\c -> if c == '.' then '/' else c) m <> ".hs"
    sources g withAst =
      let moduleName = T.unpack (unLoc (grammarModule g))
          prefix = fromMaybe (defaultPrefix moduleName) givenPrefix
          modulePath = pathOf moduleName
          astPath = pathOf astName
          syntaxGrammar = g {grammarSyntax = Just (fromMaybe (Loc 0 1 1) (grammarSyntax g))}
          astGrammar = g {grammarModule = Located (locOf (grammarModule g)) (T.pack astName)}
          opts path = Options {optSourceName = grammarFile, optOutputName = path, optDebugEntry = False, optExports = Nothing, optRecoverEntries = True, optJsonValues = False}
          generated =
            (modulePath, generate (opts modulePath) syntaxGrammar)
              : [(astPath, generate (opts astPath) {optJsonValues = True} astGrammar) | withAst]
       in ( \codes ->
              codes
                ++ [(pathOf "PegHsFfi.Export", T.pack (exportSource moduleName prefix withAst))]
                ++ [(srcDir </> path, T.pack text) | (path, text) <- runtimeSources]
                ++ [(dir </> (prefix <> ".h"), T.pack (headerSource prefix))]
          )
            <$> traverse (\(path, m) -> (,) path <$> m) generated
    write files = go files
      where
        go [] = do
          putStrLn ("wrote " <> show (length files) <> " files to " <> dir)
          pure ExitSuccess
        go ((path, text) : rest) =
          try (createDirectoryIfMissing True (takeDirectory path)) >>= \case
            Left (err :: IOException) -> reportFileError (FileError Writing path (OtherError (show err)) []) >> pure (ExitFailure 1)
            Right () ->
              writeUtf8 path text >>= \case
                Left e -> reportFileError e >> pure (ExitFailure 1)
                Right () -> go rest

-- The name of the module of the grammar as written, for the AST.
astName :: String
astName = "PegHsFfi.Ast"

-- | The module of the C entry points (ADR 0111). The CBOR is that of the
-- main module of the compiled path of @peg-hs parse@ (Command.Parse).
exportSource :: String -> String -> Bool -> String
exportSource moduleName prefix withAst =
  unlines $
    [ "{-# LANGUAGE ScopedTypeVariables #-}"
    , ""
    , "-- | The C entry points of the grammar " <> moduleName <> ", written by peg-hs ffi"
    , "-- (ADR 0111). " <> prefix <> "_parse_cbor returns the CBOR of peg-hs parse --format cbor."
    , "module PegHsFfi.Export () where"
    , ""
    , "import Control.Exception (SomeException, evaluate, try)"
    , "import Control.Monad (unless)"
    , "import qualified Data.ByteString as BS"
    , "import qualified Data.ByteString.Unsafe as BU"
    , "import Data.Word (Word8)"
    , "import Foreign.C.Types (CInt (..), CSize (..))"
    , "import Foreign.Marshal.Alloc (free, mallocBytes)"
    , "import Foreign.Marshal.Utils (copyBytes)"
    , "import Foreign.Ptr (Ptr, castPtr, nullPtr)"
    , "import Foreign.Storable (poke)"
    , "import qualified " <> moduleName <> " as G"
    ]
      ++ ["import qualified " <> astName <> " as A" | withAst]
      ++ [ "import Peg.Runtime (Pos (..), Utf8Error (..), decodeInput)"
         , "import Peg.Runtime.Cbor (renderCbor)"
         , "import Peg.Runtime.Json (parseResultJson)"
         , ""
         , "foreign export ccall \"" <> prefix <> "_parse_cbor\""
         , "  parseCbor :: Ptr Word8 -> CSize -> Ptr (Ptr Word8) -> Ptr CSize -> Ptr CSize -> IO CInt"
         , "foreign export ccall \"" <> prefix <> "_free\""
         , "  freeResult :: Ptr Word8 -> IO ()"
         , ""
         , "-- | Parse input[0..len): 0 with the CBOR in *out and its length in *out_len, 1 if the"
         , "-- input is not UTF-8 with the offset in *error_offset, 2 for an invalid argument, and 3"
         , "-- if the parse raised an exception. *out is NULL and *out_len 0 unless it returns 0."
         , "parseCbor :: Ptr Word8 -> CSize -> Ptr (Ptr Word8) -> Ptr CSize -> Ptr CSize -> IO CInt"
         , "parseCbor input len out outLen errorOffset"
         , "  | (input == nullPtr && len > 0) || out == nullPtr || outLen == nullPtr || errorOffset == nullPtr = failed 2"
         , "  | otherwise = do"
         , "      result <- try parsed"
         , "      case result of"
         , "        Left (_ :: SomeException) -> failed 3"
         , "        Right (Left offset) -> poke errorOffset (fromIntegral offset) >> failed 1"
         , "        Right (Right (p, n)) -> poke out p >> poke outLen (fromIntegral n) >> pure 0"
         , "  where"
         , "    failed code = do"
         , "      unless (out == nullPtr) (poke out nullPtr)"
         , "      unless (outLen == nullPtr) (poke outLen 0)"
         , "      pure code"
         , "    -- The input is copied: the caller may free it after the call."
         , "    parsed = do"
         , "      bytes <- if input == nullPtr then pure BS.empty else BS.packCStringLen (castPtr input, fromIntegral len)"
         , "      case decodeInput bytes of"
         , "        Left e -> pure (Left (posOffset (utf8ErrorPos e)))"
         , "        Right text -> do"
         , "          cbor <- evaluate (renderCbor (resultOf text))"
         , "          p <- BU.unsafeUseAsCStringLen cbor (\\(src, n) -> mallocBytes n >>= \\dst -> copyBytes dst (castPtr src) n >> pure dst)"
         , "          pure (Right (p, BS.length cbor))"
         , "    resultOf text ="
         , "      let (tree, errs) = G.parseSyntaxRecover text"
         , "          value = " <> (if withAst then "if null errs then fmap A.peg'jsonValue (fst (A.parseRecover text)) else Nothing" else "Nothing")
         , "       in parseResultJson G.nameOfSyntaxKind tree errs value"
         , ""
         , "-- | Free a result of " <> prefix <> "_parse_cbor. NULL does nothing."
         , "freeResult :: Ptr Word8 -> IO ()"
         , "freeResult p = unless (p == nullPtr) (free p)"
         ]

-- | The C header of the library (ADR 0111). It does not include HsFFI.h.
headerSource :: String -> String
headerSource prefix =
  unlines
    [ "#ifndef " <> guard
    , "#define " <> guard
    , ""
    , "#include <stddef.h>"
    , "#include <stdint.h>"
    , ""
    , "/* Call hs_init(NULL, NULL) once before the first call, and hs_exit() once after the last. */"
    , "void hs_init(int *argc, char ***argv);"
    , "void hs_exit(void);"
    , ""
    , "/* Parse input[0..len) and return:"
    , "   0: *out is CBOR of *out_len bytes, the same as `peg-hs parse --format cbor`; free it with " <> prefix <> "_free."
    , "   1: the input is not UTF-8; *error_offset is the 0-based byte offset of the first invalid byte,"
    , "      counted after a leading byte order mark."
    , "   2: an invalid argument (input is NULL with len > 0, or out, out_len or error_offset is NULL)."
    , "   3: the parse raised a Haskell exception."
    , "   *out is NULL and *out_len is 0 unless the result is 0. */"
    , "int " <> prefix <> "_parse_cbor(const uint8_t *input, size_t len,"
    , replicate 24 ' ' <> "uint8_t **out, size_t *out_len, size_t *error_offset);"
    , ""
    , "/* Free a result of " <> prefix <> "_parse_cbor. NULL does nothing. */"
    , "void " <> prefix <> "_free(uint8_t *p);"
    , ""
    , "#endif"
    ]
  where
    guard = map toUpper prefix <> "_H"
