-- | A decoder of CBOR for the tests of ADR 0107 only: the product has no
-- decoder. It reads exactly the forms that 'Peg.Runtime.Cbor.renderCbor'
-- writes (unsigned and negative integers in the range of 'Int', strings,
-- arrays and maps of definite length with string keys, false, true and
-- null), and fails on any other form, on an argument that is not in its
-- shortest form, and on bytes after the data item.
--
-- The tests of peg-cli have a copy of this module (test/CborDecode.hs).
module CborDecode (decodeCbor) where

import Data.Bits (shiftL, shiftR, (.&.), (.|.))
import qualified Data.ByteString as BS
import Data.Text (Text)
import qualified Data.Text.Encoding as TE
import Data.Word (Word64, Word8)
import Peg.Runtime.Json (Json (..))

-- | The one data item of the bytes, or why they are not one.
decodeCbor :: BS.ByteString -> Either String Json
decodeCbor bytes = case item bytes of
  Left e -> Left e
  Right (v, rest)
    | BS.null rest -> Right v
    | otherwise -> Left ("bytes after the data item: " <> show (BS.length rest))

item :: BS.ByteString -> Either String (Json, BS.ByteString)
item bytes = case BS.uncons bytes of
  Nothing -> Left "end of input"
  Just (0xf4, rest) -> Right (JBool False, rest)
  Just (0xf5, rest) -> Right (JBool True, rest)
  Just (0xf6, rest) -> Right (JNull, rest)
  Just (b, rest) -> do
    let major = b `shiftR` 5
    (n, more) <- argument (b .&. 0x1f) rest
    case major of
      0
        | n <= fromIntegral (maxBound :: Int) -> Right (JNumber (fromIntegral n), more)
        | otherwise -> Left "an unsigned integer out of the range of Int"
      1
        | n <= fromIntegral (maxBound :: Int) -> Right (JNumber (-1 - fromIntegral n), more)
        | otherwise -> Left "a negative integer out of the range of Int"
      3 -> do
        (s, after) <- text n more
        Right (JString s, after)
      4 -> do
        (vs, after) <- items n more
        Right (JArray vs, after)
      5 -> do
        (ms, after) <- members n more
        Right (JObject ms, after)
      _ -> Left ("a form that renderCbor does not write: 0x" <> hex b)
  where
    items :: Word64 -> BS.ByteString -> Either String ([Json], BS.ByteString)
    items 0 rest = Right ([], rest)
    items k rest = do
      (v, more) <- item rest
      (vs, after) <- items (k - 1) more
      Right (v : vs, after)
    members :: Word64 -> BS.ByteString -> Either String ([(Text, Json)], BS.ByteString)
    members 0 rest = Right ([], rest)
    members k rest = case BS.uncons rest of
      Just (b, more) | b `shiftR` 5 == 3 -> do
        (n, afterHead) <- argument (b .&. 0x1f) more
        (key, afterKey) <- text n afterHead
        (v, afterValue) <- item afterKey
        (ms, after) <- members (k - 1) afterValue
        Right ((key, v) : ms, after)
      _ -> Left "a key that is not a string"
    text n rest
      | fromIntegral (BS.length rest) < n = Left "a string longer than the input"
      | otherwise = case BS.splitAt (fromIntegral n) rest of
          (utf8, after) -> either (const (Left "a string that is not UTF-8")) (\s -> Right (s, after)) (TE.decodeUtf8' utf8)

-- The argument of a head of the additional information given, in its
-- shortest form only.
argument :: Word8 -> BS.ByteString -> Either String (Word64, BS.ByteString)
argument info rest
  | info < 24 = Right (fromIntegral info, rest)
  | info == 24 = following 1 24
  | info == 25 = following 2 0x100
  | info == 26 = following 4 0x10000
  | info == 27 = following 8 0x100000000
  | otherwise = Left ("additional information " <> show info)
  where
    following :: Int -> Word64 -> Either String (Word64, BS.ByteString)
    following size least
      | BS.length rest < size = Left "an argument longer than the input"
      | otherwise =
          let (bs, more) = BS.splitAt size rest
              n = BS.foldl' (\acc x -> acc `shiftL` 8 .|. fromIntegral x) 0 bs
           in if n < least then Left ("an argument not in its shortest form: " <> show n) else Right (n, more)

hex :: Word8 -> String
hex b = [digits !! fromIntegral (b `shiftR` 4), digits !! fromIntegral (b .&. 0xf)]
  where
    digits = "0123456789abcdef"
