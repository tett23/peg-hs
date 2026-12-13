{-# LANGUAGE LambdaCase #-}

-- | Writing a 'Json' value as CBOR (RFC 8949), as @peg-hs parse --format
-- cbor@ writes it (ADR 0107). Only writing: there is no decoder of CBOR
-- here.
--
-- The value is one data item of the same structure as the JSON that
-- 'Peg.Runtime.Json.renderJson' writes:
--
-- * an object is a map of definite length (major type 5) with string keys,
--   in the order of its members, not in the order of RFC 8949 4.2.1;
-- * an array is an array of definite length (major type 4);
-- * a string is a text string (major type 3) of UTF-8, its length counted
--   in bytes;
-- * a number @n@ is an unsigned integer (major type 0) of @n@ when it is 0
--   or more, and a negative integer (major type 1) of @-1 - n@ otherwise;
-- * @false@, @true@ and @null@ are the simple values 20, 21 and 22
--   (@0xf4@, @0xf5@, @0xf6@).
--
-- Every integer and length is in its shortest form (the preferred
-- serialization of RFC 8949 4.1). No indefinite lengths, tags,
-- floating-point numbers, byte strings or other simple values are written.
--
-- @
-- renderCbor (JObject [(\"a\", JArray [JNumber 1, JNull])]) == \"\\xa1\\x61\\x61\\x82\\x01\\xf6\"
-- @
module Peg.Runtime.Cbor
  ( renderCbor
  , hPutCbor
  ) where

import qualified Data.ByteString as BS
import qualified Data.ByteString.Builder as B
import qualified Data.ByteString.Lazy as BL
import Data.Bits (shiftL, (.|.))
import qualified Data.Text.Encoding as TE
import Data.Text (Text)
import Data.Word (Word64, Word8)
import Peg.Runtime.Json (Json (..))
import System.IO (Handle)

-- | The CBOR of a value: one data item, as described above.
renderCbor :: Json -> BS.ByteString
renderCbor = BL.toStrict . B.toLazyByteString . item

-- | Write one CBOR data item to a handle using its current buffering.
-- The handle stays open, and the bytes match 'renderCbor'.
hPutCbor :: Handle -> Json -> IO ()
hPutCbor handle = B.hPutBuilder handle . item

item :: Json -> B.Builder
item = \case
  JNull -> B.word8 0xf6
  JBool False -> B.word8 0xf4
  JBool True -> B.word8 0xf5
  JNumber n
    | n >= 0 -> headOf 0 (fromIntegral n)
    | otherwise -> headOf 1 (fromIntegral (-1 - n))
  JString s -> string s
  JArray vs -> headOf 4 (fromIntegral (length vs)) <> foldMap item vs
  JObject ms -> headOf 5 (fromIntegral (length ms)) <> foldMap (\(k, v) -> string k <> item v) ms

string :: Text -> B.Builder
string s =
  let bytes = TE.encodeUtf8 s
   in headOf 3 (fromIntegral (BS.length bytes)) <> B.byteString bytes

-- The head of a data item: the major type and the argument, in its
-- shortest form.
headOf :: Word8 -> Word64 -> B.Builder
headOf major n
  | n < 24 = initial (fromIntegral n)
  | n < 0x100 = initial 24 <> B.word8 (fromIntegral n)
  | n < 0x10000 = initial 25 <> B.word16BE (fromIntegral n)
  | n < 0x100000000 = initial 26 <> B.word32BE (fromIntegral n)
  | otherwise = initial 27 <> B.word64BE n
  where
    initial info = B.word8 (major `shiftL` 5 .|. info)
