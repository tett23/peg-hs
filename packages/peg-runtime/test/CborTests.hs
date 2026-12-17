{-# LANGUAGE OverloadedStrings #-}

-- | The tests of 'renderCbor' (ADR 0107): the boundaries of the table of
-- the invariants, the examples of RFC 8949 Appendix A that a 'Json' value
-- can express, and the round trip through the decoder of the tests.
module CborTests (cborTests) where

import Control.Exception (ErrorCall, bracket, try)
import qualified Data.ByteString as BS
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import Data.Word (Word8)
import CborDecode (decodeCbor)
import Peg.Runtime.Cbor (renderCbor)
import Peg.Runtime.Cbor.Direct (hPutCbor)
import Peg.Runtime.Json (Json (..))
import System.Directory (getTemporaryDirectory, removeFile)
import System.IO (BufferMode (NoBuffering), Handle, SeekMode (AbsoluteSeek), hClose, hSeek, hSetBuffering, openBinaryTempFile)
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck

cborTests :: TestTree
cborTests =
  testGroup
    "CBOR (ADR 0107)"
    [ testGroup
        "the table of the invariants"
        [ testCase ("ADR 0107 I2: the integer " <> show n) $ renderCbor (JNumber n) @?= BS.pack bytes
        | (n, bytes) <- integers
        ]
    , testGroup
        "the heads of strings, arrays and maps"
        [ testCase ("ADR 0107 I2: " <> name) $ BS.take (length heads) (renderCbor v) @?= BS.pack heads
        | (name, v, heads) <- containers
        ]
    , testCase "ADR 0107 I2: the bytes of a string follow its head" $
        renderCbor (JString (T.replicate 8 "\12354")) @?= BS.pack [0x78, 0x18] <> TE.encodeUtf8 (T.replicate 8 "\12354")
    , testCase "ADR 0107 I2: false, true and null" $
        map renderCbor [JBool False, JBool True, JNull] @?= map (BS.pack . pure) [0xf4, 0xf5, 0xf6]
    , testGroup
        "RFC 8949 Appendix A"
        [ testCase ("ADR 0107 I2: " <> show v) $ renderCbor v @?= hexBytes h
        | (v, h) <- appendixA
        ]
    , testProperty "ADR 0107 I2: the decoder of the tests reads back the value, in the shortest forms" $
        \(J v) -> decodeCbor (renderCbor v) === Right v
    , testCase "ADR 0107 I2: the decoder of the tests rejects the forms that renderCbor does not write" $
        mapM_
          (\bs -> assertBool (show bs) (either (const True) (const False) (decodeCbor (BS.pack bs))))
          [ [0x18, 0x17] -- 23 in two bytes
          , [0x19, 0x00, 0xff] -- 255 in three bytes
          , [0x9f, 0xff] -- an array of indefinite length
          , [0xc1, 0x00] -- a tag
          , [0xf9, 0x00, 0x00] -- a floating-point number
          , [0x40] -- a byte string
          , [0xf7] -- undefined
          , [0xa1, 0x01, 0x02] -- a key that is not a string
          , [0x00, 0x00] -- two data items
          , [0x1b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] -- out of the range of Int
          ]
    , testCase "ADR 0128 I1: writing empty and multibyte values preserves the encoding" $
        mapM_ (\v -> writtenCbor v >>= (@?= renderCbor v))
          [JArray [], JObject [], JString "あ"]
    , testProperty "ADR 0128 I1: writing to a handle produces the same bytes as rendering" $
        \(J v) -> ioProperty ((=== renderCbor v) <$> writtenCbor v)
    , testCase "ADR 0128 I1: a prefix reaches an unbuffered handle before a later value throws" $
        withCborFile $ \handle -> do
          hSetBuffering handle NoBuffering
          let first = JString (T.replicate 65536 "あ")
              expected = BS.take 32 (renderCbor (JArray [first, JNull]))
          result <- try @ErrorCall (hPutCbor handle (JArray [first, error "later value"]))
          assertBool "the later value throws" (either (const True) (const False) result)
          hSeek handle AbsoluteSeek 0
          BS.hGet handle (BS.length expected) >>= (@?= expected)
    ]

writtenCbor :: Json -> IO BS.ByteString
writtenCbor v = withCborFile $ \handle -> do
  hPutCbor handle v
  hSeek handle AbsoluteSeek 0
  BS.hGet handle (BS.length (renderCbor v) + 1)

withCborFile :: (Handle -> IO a) -> IO a
withCborFile act = do
  tmp <- getTemporaryDirectory
  bracket (openBinaryTempFile tmp "peg-runtime-cbor") closeFile (act . snd)
  where
    closeFile (path, handle) = hClose handle >> removeFile path

integers :: [(Int, [Word8])]
integers =
  [ (0, [0x00])
  , (23, [0x17])
  , (24, [0x18, 0x18])
  , (255, [0x18, 0xff])
  , (256, [0x19, 0x01, 0x00])
  , (65535, [0x19, 0xff, 0xff])
  , (65536, [0x1a, 0x00, 0x01, 0x00, 0x00])
  , (4294967295, [0x1a, 0xff, 0xff, 0xff, 0xff])
  , (4294967296, [0x1b, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00])
  , (-1, [0x20])
  , (-24, [0x37])
  , (-25, [0x38, 0x18])
  , (-256, [0x38, 0xff])
  , (-257, [0x39, 0x01, 0x00])
  , (-65536, [0x39, 0xff, 0xff])
  , (-65537, [0x3a, 0x00, 0x01, 0x00, 0x00])
  , (-4294967296, [0x3a, 0xff, 0xff, 0xff, 0xff])
  , (-4294967297, [0x3b, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00])
  , (maxBound, [0x1b, 0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])
  , (minBound, [0x3b, 0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])
  ]

containers :: [(String, Json, [Word8])]
containers =
  [ ("the empty string", JString "", [0x60])
  , ("the string \"a\"", JString "a", [0x61])
  , ("a string of 23 bytes", JString (T.replicate 23 "a"), [0x77])
  , ("a string of 24 bytes", JString (T.replicate 24 "a"), [0x78, 0x18])
  , ("a string of 255 bytes", JString (T.replicate 255 "a"), [0x78, 0xff])
  , ("a string of 256 bytes", JString (T.replicate 256 "a"), [0x79, 0x01, 0x00])
  , ("a string of 8 characters of 3 bytes", JString (T.replicate 8 "\12354"), [0x78, 0x18])
  , ("an array of 0", JArray [], [0x80])
  , ("an array of 23", JArray (replicate 23 JNull), [0x97])
  , ("an array of 24", JArray (replicate 24 JNull), [0x98, 0x18])
  , ("a map of 0", JObject [], [0xa0])
  , ("a map of 23", object 23, [0xb7])
  , ("a map of 24", object 24, [0xb8, 0x18])
  ]
  where
    object n = JObject [(T.pack (show k), JNull) | k <- [1 .. n :: Int]]

-- The examples of RFC 8949 Appendix A that a Json value expresses with
-- definite lengths: not the integers out of the range of Int, the
-- floating-point numbers, the tags, the byte strings, the map with keys
-- that are not strings, the simple values other than false, true and null,
-- and the examples of indefinite length.
appendixA :: [(Json, String)]
appendixA =
  [ (JNumber 0, "00")
  , (JNumber 1, "01")
  , (JNumber 10, "0a")
  , (JNumber 23, "17")
  , (JNumber 24, "1818")
  , (JNumber 25, "1819")
  , (JNumber 100, "1864")
  , (JNumber 1000, "1903e8")
  , (JNumber 1000000, "1a000f4240")
  , (JNumber 1000000000000, "1b000000e8d4a51000")
  , (JNumber (-1), "20")
  , (JNumber (-10), "29")
  , (JNumber (-100), "3863")
  , (JNumber (-1000), "3903e7")
  , (JBool False, "f4")
  , (JBool True, "f5")
  , (JNull, "f6")
  , (JString "", "60")
  , (JString "a", "6161")
  , (JString "IETF", "6449455446")
  , (JString "\"\\", "62225c")
  , (JString "\252", "62c3bc")
  , (JString "\27700", "63e6b0b4")
  , (JString "\65873", "64f0908591")
  , (JArray [], "80")
  , (JArray (map JNumber [1, 2, 3]), "83010203")
  , (JArray [JNumber 1, JArray (map JNumber [2, 3]), JArray (map JNumber [4, 5])], "8301820203820405")
  , (JArray (map JNumber [1 .. 25]), "98190102030405060708090a0b0c0d0e0f101112131415161718181819")
  , (JObject [], "a0")
  , (JObject [("a", JNumber 1), ("b", JArray (map JNumber [2, 3]))], "a26161016162820203")
  , (JArray [JString "a", JObject [("b", JString "c")]], "826161a161626163")
  , (JObject [(k, JString (T.toUpper k)) | k <- ["a", "b", "c", "d", "e"]], "a56161614161626142616361436164614461656145")
  ]

hexBytes :: String -> BS.ByteString
hexBytes = BS.pack . go
  where
    go (a : b : rest) = fromIntegral (digit a * 16 + digit b) : go rest
    go _ = []
    digit c = length (takeWhile (/= c) "0123456789abcdef")

-- Random values, with integers and lengths around the boundaries of the
-- forms of the arguments.
newtype J = J Json
  deriving (Show)

instance Arbitrary J where
  arbitrary = J <$> sized value
    where
      value n
        | n <= 1 = leaf
        | otherwise =
            oneof
              [ leaf
              , JArray <$> (count >>= \k -> vectorOf k (value (n `div` 4)))
              , JObject <$> (count >>= \k -> vectorOf k ((,) <$> text <*> value (n `div` 4)))
              ]
      leaf = oneof [pure JNull, JBool <$> arbitrary, JNumber <$> int, JString <$> text]
      int = oneof [arbitrary, elements (concat [[b - 1, b, b + 1, negate b, negate b - 1, negate b - 2] | b <- boundaries] ++ [maxBound, minBound])]
      boundaries = [24, 256, 65536, 4294967296]
      count = frequency [(8, choose (0, 3)), (1, choose (22, 25))]
      text = frequency [(8, T.pack <$> arbitrary), (1, (\k -> T.replicate k "a") <$> elements [23, 24, 255, 256, 65535, 65536])]
  shrink (J v) = case v of
    JArray vs -> map J vs
    JObject ms -> map (J . snd) ms
    _ -> []
