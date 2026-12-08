-- | The WASI reactor of ADR 0078. The caller runs @_initialize@ and
-- @hs_init(0, 0)@ once, then calls 'analyze', 'format' and 'parse' (ADR 0090) with the address
-- and the length in bytes of a request in UTF-8. Each returns the address
-- of a new block: the length in bytes of the response (4 bytes, little
-- endian, unsigned), then the response: JSON in UTF-8, except for a
-- request of 'parse' whose format is @cbor@, whose response is CBOR (ADR
-- 0112). The caller frees the block with @free@. The request is copied
-- before the function returns. An exception gets
-- @{\"error\": \"internal error: ...\"}@, as a CBOR map for the format
-- @cbor@. A length that is negative or reaches past the end of the linear
-- memory gets @{\"error\": \"the request is outside the memory\"}@ (ADR
-- 0080).
module Main (main) where

import Control.Exception (SomeException, displayException, evaluate, try)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Unsafe as BU
import Data.Bits (shiftR)
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import Foreign (Ptr, Word8, castPtr, copyBytes, mallocBytes, plusPtr, pokeByteOff, ptrToWordPtr)
import Foreign.C.Types (CInt (..), CULLong (..))
import Peg.Wasm (Format (..), analyzeJson, errorJson, errorResponse, formatJson, parseInput, requestFormat)

-- | A reactor has no main; GHC needs one for an executable.
main :: IO ()
main = pure ()

foreign export ccall analyze :: Ptr Word8 -> CInt -> IO (Ptr Word8)

foreign export ccall format :: Ptr Word8 -> CInt -> IO (Ptr Word8)

foreign export ccall parse :: Ptr Word8 -> CInt -> IO (Ptr Word8)

analyze :: Ptr Word8 -> CInt -> IO (Ptr Word8)
analyze = serve analyzeJson

format :: Ptr Word8 -> CInt -> IO (Ptr Word8)
format = serve formatJson

parse :: Ptr Word8 -> CInt -> IO (Ptr Word8)
parse = serveIn requestFormat parseInput

-- The size of the linear memory in bytes (reactor/memory.c).
foreign import ccall unsafe "peg_memory_size" memorySize :: IO CULLong

-- Copy the request, answer it with a function from JSON to JSON, and catch
-- every exception, so that the wasm keeps running.
serve :: (Text -> Text) -> Ptr Word8 -> CInt -> IO (Ptr Word8)
serve f = serveIn (const Tree) (TE.encodeUtf8 . f)

-- Copy the request, answer it, and catch every exception, so that the
-- wasm keeps running. A request whose length is negative or reaches past
-- the end of the linear memory is not read (ADR 0080). The format of the
-- request is read first, so that an exception of the answer is written in
-- it (ADR 0112); an exception of the format itself is written in JSON.
serveIn :: (Text -> Format) -> (Text -> BS.ByteString) -> Ptr Word8 -> CInt -> IO (Ptr Word8)
serveIn formatOf f p n = do
  size <- memorySize
  let outside = n < 0 || toInteger (ptrToWordPtr p) + toInteger n > toInteger size
  result <-
    try $
      if outside
        then evaluate (forced (TE.encodeUtf8 (errorJson "the request is outside the memory")))
        else do
          request <- BS.packCStringLen (castPtr p, fromIntegral n)
          case TE.decodeUtf8' request of
            Left _ -> evaluate (forced (TE.encodeUtf8 (errorJson "the request is not UTF-8")))
            Right t ->
              try (evaluate (formatOf t)) >>= \case
                Left e -> pure (errorResponse Tree (internal e))
                Right fmt -> either (errorResponse fmt . internal) id <$> try (evaluate (forced (f t)))
  block (either (errorResponse Tree . internal) id result)
  where
    -- A strict ByteString is the whole response, so evaluating it runs
    -- every part of the answer inside try.
    forced bs = BS.length bs `seq` bs
    internal e = "internal error: " <> T.pack (displayException (e :: SomeException))

-- A new block with the length and the bytes.
block :: BS.ByteString -> IO (Ptr Word8)
block bs = do
  let n = BS.length bs
  q <- mallocBytes (4 + n)
  mapM_ (\i -> pokeByteOff q i (fromIntegral (n `shiftR` (8 * i)) :: Word8)) [0 .. 3]
  BU.unsafeUseAsCStringLen bs $ \(s, len) -> copyBytes (q `plusPtr` 4) (castPtr s) len
  pure q
