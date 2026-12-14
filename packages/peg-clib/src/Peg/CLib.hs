{-# LANGUAGE ForeignFunctionInterface #-}

-- | The Haskell side of libpeghs (ADR 0113): the functions that the C
-- functions of @cbits/peghs.c@ call, after they start the runtime and
-- check their arguments.
--
-- 'load' reads a request in JSON and prepares the interpreter of its
-- grammar, ignoring the predicates that it cannot evaluate; 'parse' parses
-- an input with it into the JSON or the CBOR of
-- @peg-hs parse --interpret --ignore-predicates@, or of the same with
-- @--no-ast@ (ADR 0135). The exports write their
-- results to memory from @malloc@, after evaluating them in full; an
-- exception is the code -2, and nothing is written.
module Peg.CLib
  ( Loaded
  , Format (..)
  , load
  , parse
  , versionString
  ) where

import Control.Exception (SomeException, evaluate, try)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Unsafe as BU
import Data.Text (Text)
import qualified Data.Text.Encoding as TE
import Data.Version (showVersion)
import Data.Word (Word8)
import Foreign.C.String (CString, newCString)
import Foreign.C.Types (CInt (..), CSize (..))
import Foreign.Marshal.Alloc (free, mallocBytes)
import Foreign.Marshal.Utils (copyBytes)
import Foreign.Ptr (Ptr, castPtr, nullPtr)
import Foreign.StablePtr (StablePtr, deRefStablePtr, freeStablePtr, newStablePtr)
import Foreign.Storable (poke)
import Paths_peg_clib (version)
import Peg.Grammar.Interpret (Interpreter, interpretRecover, interpretValueRecover, interpreterKindName)
import Peg.Lsp.Interpret (Predicates (..), entryOf, grammarOf, importsOf, interpreted)
import Peg.Lsp.Json (Value (..), object, parseJson, renderJson)
import Peg.Runtime (Pos (..), Utf8Error (..), decodeInput)
import Peg.Runtime.Cbor (renderCbor)
import qualified Peg.Runtime.Json as RJ
import System.IO.Unsafe (unsafePerformIO)

-- | A grammar loaded: its interpreter and the rule of @%entry@ to parse
-- from, the start rule for 'Nothing'.
data Loaded = Loaded Interpreter (Maybe Text)

-- | Load a grammar from a request: the grammar and the warnings of the
-- predicates ignored (a JSON array), or the code 1 with the errors (a JSON
-- array) or the code 2 with @{\"error\": REASON}@ for a request that is not
-- a JSON object of the members @grammar@, @entry@ and @imports@.
load :: BS.ByteString -> Either (Int, BS.ByteString) (BS.ByteString, Loaded)
load bytes = case TE.decodeUtf8' bytes of
  Left _ -> Left (2, reason "the request is not UTF-8")
  Right t -> case parseJson t of
    Nothing -> Left (2, reason "the request is not JSON")
    Just req -> case (,,) <$> grammarOf req <*> entryOf req <*> importsOf req of
      Left e -> Left (2, reason e)
      Right (grammar, entry, libraries) -> case interpreted IgnorePredicates libraries grammar entry of
        Left ds -> Left (1, json (Array ds))
        Right (ws, ip) -> Right (json (Array ws), Loaded ip entry)
  where
    json = TE.encodeUtf8 . renderJson
    reason e = json (object [("error", String e)])

-- | The formats of 'parse', the values of @format@ of @peghs_parse@ from 0:
-- the JSON and the CBOR with the AST, and the same with the AST always
-- @null@, without its parse (ADR 0135).
data Format = Json | Cbor | JsonCst | CborCst
  deriving (Eq, Show)

-- | Parse an input with a grammar loaded, into a format: the code 0
-- without syntax errors, 1 with them, and 2 for an input that is not
-- UTF-8, with @{\"error\":\"invalid UTF-8\",\"offset\":O,\"line\":L,\"column\":C}@.
-- A byte order mark at the start is skipped, as 'decodeInput' does. The
-- CST and the errors of 'JsonCst' and 'CborCst' are those of 'Json' and
-- 'Cbor'.
parse :: Loaded -> Format -> BS.ByteString -> (Int, BS.ByteString)
parse (Loaded ip entry) format bytes = case decodeInput bytes of
  Left (Utf8Error p) ->
    (2, render (RJ.JObject [("error", RJ.JString "invalid UTF-8"), ("offset", RJ.JNumber (posOffset p)), ("line", RJ.JNumber (posLine p)), ("column", RJ.JNumber (posColumn p))]))
  Right text ->
    let (tree, errs, ast) = case format of
          JsonCst -> withoutAst (interpretRecover ip entry text)
          CborCst -> withoutAst (interpretRecover ip entry text)
          _ -> interpretValueRecover ip entry text
     in (if null errs then 0 else 1, render (RJ.parseResultJson (interpreterKindName ip) tree errs ast))
  where
    withoutAst (tree, errs) = (tree, errs, Nothing)
    render v = case format of
      Cbor -> renderCbor v
      CborCst -> renderCbor v
      _ -> TE.encodeUtf8 (RJ.renderJson v)

-- | The format of a value of @format@ of @peghs_parse@.
formatOf :: CInt -> Maybe Format
formatOf = \case
  0 -> Just Json
  1 -> Just Cbor
  2 -> Just JsonCst
  3 -> Just CborCst
  _ -> Nothing

-- The bytes given by C.
bytesOf :: Ptr Word8 -> CSize -> IO BS.ByteString
bytesOf p n
  | n == 0 = pure BS.empty
  | otherwise = BS.packCStringLen (castPtr p, fromIntegral n)

-- Write bytes to memory from malloc, and its address and length.
written :: Ptr (Ptr Word8) -> Ptr CSize -> BS.ByteString -> IO ()
written out len bs = do
  p <- mallocBytes (max 1 (BS.length bs))
  BU.unsafeUseAsCStringLen bs $ \(src, n) -> copyBytes p (castPtr src) n
  poke out p
  poke len (fromIntegral (BS.length bs))

peghsLoad :: Ptr Word8 -> CSize -> Ptr (StablePtr Loaded) -> Ptr (Ptr Word8) -> Ptr CSize -> IO CInt
peghsLoad request n grammar out len = do
  bytes <- bytesOf request n
  r <- try (evaluate (forced (load bytes))) :: IO (Either SomeException (Either (Int, BS.ByteString) (BS.ByteString, Loaded)))
  case r of
    Left _ -> pure (-2)
    Right (Left (code, ds)) -> written out len ds >> pure (fromIntegral code)
    Right (Right (ws, l)) -> do
      written out len ws
      newStablePtr l >>= poke grammar
      pure 0
  where
    forced = \case
      e@(Left (code, ds)) -> code `seq` BS.length ds `seq` e
      e@(Right (ws, _)) -> BS.length ws `seq` e

peghsGrammarFree :: StablePtr Loaded -> IO ()
peghsGrammarFree = freeStablePtr

peghsParse :: StablePtr Loaded -> Ptr Word8 -> CSize -> CInt -> Ptr (Ptr Word8) -> Ptr CSize -> IO CInt
peghsParse grammar input n format out len = case formatOf format of
  Nothing -> pure (-1)
  Just f -> do
    l <- deRefStablePtr grammar
    bytes <- bytesOf input n
    r <- try (evaluate (forced (parse l f bytes))) :: IO (Either SomeException (Int, BS.ByteString))
    case r of
      Left _ -> pure (-2)
      Right (code, bs) -> written out len bs >> pure (fromIntegral code)
  where
    forced r@(code, bs) = code `seq` BS.length bs `seq` r

peghsFree :: Ptr Word8 -> IO ()
peghsFree p = if p == nullPtr then pure () else free p

-- | The text of @peghs_version@, @peghs VERSION@ with the version of
-- @peg-hs --version@, made once and never freed.
versionString :: CString
versionString = unsafePerformIO (newCString ("peghs " <> showVersion version))
{-# NOINLINE versionString #-}

peghsVersion :: IO CString
peghsVersion = pure versionString

foreign export ccall "peghs_hs_grammar_load" peghsLoad :: Ptr Word8 -> CSize -> Ptr (StablePtr Loaded) -> Ptr (Ptr Word8) -> Ptr CSize -> IO CInt
foreign export ccall "peghs_hs_grammar_free" peghsGrammarFree :: StablePtr Loaded -> IO ()
foreign export ccall "peghs_hs_parse" peghsParse :: StablePtr Loaded -> Ptr Word8 -> CSize -> CInt -> Ptr (Ptr Word8) -> Ptr CSize -> IO CInt
foreign export ccall "peghs_hs_free" peghsFree :: Ptr Word8 -> IO ()
foreign export ccall "peghs_hs_version" peghsVersion :: IO CString
