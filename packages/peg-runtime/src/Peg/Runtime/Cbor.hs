{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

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
  , renderParseResultCbor
  , hPutParseResultCbor
  ) where

import Control.Exception (onException)
import Control.Monad (when)
import Data.Array (Array, listArray, (!))
import Data.Bits (shiftL, shiftR, (.|.))
import qualified Data.ByteString as BS
import qualified Data.ByteString.Builder as B
import qualified Data.ByteString.Builder.Internal as BI
import qualified Data.ByteString.Lazy as BL
import qualified Data.ByteString.Unsafe as BSU
import Data.Char (ord)
import qualified Data.Set as S
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.Foreign as TF
import Data.Word (Word64, Word8)
import Foreign.Marshal.Alloc (allocaBytes, free, mallocBytes, reallocBytes)
import Foreign.Marshal.Utils (copyBytes, moveBytes)
import Foreign.Ptr (Ptr, castPtr, minusPtr, plusPtr)
import Foreign.Storable (peekByteOff, poke, pokeByteOff)
import System.IO (Handle)
import System.IO.Unsafe (unsafeDupablePerformIO)
import Peg.Runtime.Internal (Expected (..), Pos (..), SyntaxError (..), renderSyntaxError)
import Peg.Runtime.Json (Json (..))
import Peg.Runtime.Syntax
  ( GreenElement (..)
  , GreenNode
  , GreenToken
  , SyntaxKind (..)
  , SyntaxNode
  , errorKind
  , greenNodeChildren
  , greenNodeKind
  , greenTokenKind
  , greenTokenText
  , syntaxGreen
  , syntaxLabel
  , syntaxPos
  , syntaxRange
  )

-- | The CBOR of a value: one data item, as described above.
renderCbor :: Json -> BS.ByteString
renderCbor = BL.toStrict . B.toLazyByteString . item

-- | Write one CBOR data item to a handle using its current buffering.
-- The handle stays open, and the bytes match 'renderCbor'.
hPutCbor :: Handle -> Json -> IO ()
hPutCbor handle = B.hPutBuilder handle . item

-- | Directly encode a parse result (CST, optional AST, and syntax errors)
-- as CBOR without constructing an intermediate 'Json' tree (ADR 0144).
-- Produces the exact same bytes as @'renderCbor' . 'Peg.Runtime.Json.parseResultJson'@.
renderParseResultCbor
  :: (SyntaxKind -> Text)
  -- ^ @nameOfSyntaxKind@ of the generated module or interpreter
  -> SyntaxNode
  -- ^ root CST node
  -> [SyntaxError]
  -- ^ syntax errors from recovery
  -> Maybe Json
  -- ^ optional AST value
  -> BS.ByteString
renderParseResultCbor name root errs ast =
  unsafeDupablePerformIO (renderParseResultCborIO name root errs ast)

renderParseResultCborIO :: (SyntaxKind -> Text) -> SyntaxNode -> [SyntaxError] -> Maybe Json -> IO BS.ByteString
renderParseResultCborIO name root errs ast =
  allocaBytes 24 $ \statePtr -> do
    let initCap = max 65536 (min (64 * 1024 * 1024) (snd (syntaxRange root) * 64))
    initBase <- mallocBytes initCap
    pokeByteOff statePtr 0 initBase
    pokeByteOff statePtr 8 (0 :: Int)
    pokeByteOff statePtr 16 initCap
    let cleanup = peekByteOff statePtr 0 >>= \(b :: Ptr Word8) -> free b
    flip onException cleanup $ do
      let ensure :: Int -> IO (Ptr Word8)
          ensure needed = do
            len <- peekByteOff statePtr 8 :: IO Int
            cap <- peekByteOff statePtr 16 :: IO Int
            if len + needed <= cap
              then do
                base <- peekByteOff statePtr 0 :: IO (Ptr Word8)
                pure (base `plusPtr` len)
              else do
                let newCap = max (cap * 2) (len + needed)
                base <- peekByteOff statePtr 0 :: IO (Ptr Word8)
                base' <- reallocBytes base newCap
                pokeByteOff statePtr 0 base'
                pokeByteOff statePtr 16 newCap
                pure (base' `plusPtr` len)

          writeWith :: Int -> (Ptr Word8 -> IO (Ptr Word8)) -> IO ()
          writeWith maxBytes f = do
            p <- ensure maxBytes
            p' <- f p
            base <- peekByteOff statePtr 0 :: IO (Ptr Word8)
            pokeByteOff statePtr 8 (p' `minusPtr` base)

          kindCache :: Array Int BS.ByteString
          kindCache = listArray (0, maxCachedKind) [encodeTextStrict (name (SyntaxKind k)) | k <- [0 .. maxCachedKind]]

          {-# INLINE kindCborBS #-}
          kindCborBS :: SyntaxKind -> BS.ByteString
          kindCborBS (SyntaxKind k)
            | k >= 0 && k <= maxCachedKind = kindCache ! k
            | otherwise = encodeTextStrict (name (SyntaxKind k))

          encodeTextStrict :: Text -> BS.ByteString
          encodeTextStrict s = BL.toStrict (B.toLazyByteString (string s))

          nodeDirect :: Pos -> Maybe Text -> GreenNode -> IO Pos
          nodeDirect !start label gn = do
            let !typeBytes = if greenNodeKind gn == errorKind then valErrorBS else valRuleBS
                !kindBytes = kindCborBS (greenNodeKind gn)
                !lblLen = maybe 0 TF.lengthWord8 label
                !hdrMax = 1 + 6 + BS.length typeBytes + 6 + BS.length kindBytes + 7 + 9 + lblLen + 7 + 1 + 6 + 47 + 4
            writeWith hdrMax $ \p0 -> do
              p1 <- pokeByte p0 0xa5
              p2 <- pokeBS p1 keyTypeBS
              p3 <- pokeBS p2 typeBytes
              p4 <- pokeBS p3 keyKindBS
              p5 <- pokeBS p4 kindBytes
              p6 <- pokeBS p5 keyLabelBS
              p7 <- maybe (pokeByte p6 0xf6) (pokeText p6) label
              p8 <- pokeBS p7 keyRangeBS
              p9 <- pokeByte p8 0xa2
              p10 <- pokeBS p9 keyStartBS
              p11 <- pokePos p10 start
              pokeBS p11 keyEndBS
            !gapStart <- peekByteOff statePtr 8 :: IO Int
            let !gapMax = 47 + 9 + 5
            _ <- ensure gapMax
            pokeByteOff statePtr 8 (gapStart + gapMax)
            let goKids !n !pos [] = pure (n, pos)
                goKids !n !pos ((lbl, el) : rest) = do
                  !pos' <- case el of
                    GreenNodeElement c -> nodeDirect pos lbl c
                    GreenTokenElement t -> tokenDirect pos lbl t
                  goKids (n + 1) pos' rest
            !(numKids, end) <- goKids (0 :: Int) start (greenNodeChildren gn)
            !kidsEnd <- peekByteOff statePtr 8 :: IO Int
            base <- peekByteOff statePtr 0 :: IO (Ptr Word8)
            pAfter <-
              pokePos (base `plusPtr` gapStart) end
                >>= \p -> pokeBS p keyChildrenBS
                >>= \p' -> pokeHeadOf p' 4 (fromIntegral numKids)
            let !actualGap = pAfter `minusPtr` (base `plusPtr` gapStart)
                !shift = gapMax - actualGap
            when (shift > 0) $ do
              let !kidsBytes = kidsEnd - (gapStart + gapMax)
              when (kidsBytes > 0) $
                moveBytes (base `plusPtr` (gapStart + actualGap)) (base `plusPtr` (gapStart + gapMax)) kidsBytes
              pokeByteOff statePtr 8 (kidsEnd - shift)
            pure end

          tokenDirect :: Pos -> Maybe Text -> GreenToken -> IO Pos
          tokenDirect !pos label gt = do
            let !txt = greenTokenText gt
                !end = advance pos txt
                !kindBytes = kindCborBS (greenTokenKind gt)
                !txtLen = TF.lengthWord8 txt
                !lblLen = maybe 0 TF.lengthWord8 label
                !maxBytes = 1 + 6 + BS.length valTokenBS + 6 + BS.length kindBytes + 7 + 9 + lblLen + 7 + 105 + 6 + 9 + txtLen
            writeWith maxBytes $ \p0 -> do
              p1 <- pokeByte p0 0xa5
              p2 <- pokeBS p1 keyTypeBS
              p3 <- pokeBS p2 valTokenBS
              p4 <- pokeBS p3 keyKindBS
              p5 <- pokeBS p4 kindBytes
              p6 <- pokeBS p5 keyLabelBS
              p7 <- maybe (pokeByte p6 0xf6) (pokeText p6) label
              p8 <- pokeBS p7 keyRangeBS
              p9 <- pokeRange p8 pos end
              p10 <- pokeBS p9 keyTextBS
              pokeText p10 txt
            pure end

          writeBuilder :: B.Builder -> IO ()
          writeBuilder b =
            BL.foldrChunks
              (\c next -> writeWith (BS.length c) (`pokeBS` c) >> next)
              (pure ())
              (B.toLazyByteString b)

      writeWith 5 $ \p0 -> do
        p1 <- pokeByte p0 0xa3
        pokeBS p1 keyCstBS
      _ <- nodeDirect (syntaxPos root (fst (syntaxRange root))) (syntaxLabel root) (syntaxGreen root)
      writeWith 16 $ \p0 -> do
        p1 <- pokeBS p0 keyAstBS
        if null errs
          then maybe (pokeByte p1 0xf6) (\_ -> pure p1) ast
          else pokeByte p1 0xf6
      when (null errs) $
        maybe (pure ()) (writeBuilder . item) ast
      writeWith 16 $ \p0 -> do
        p1 <- pokeBS p0 keyErrorsBS
        pokeHeadOf p1 4 (fromIntegral (length errs))
      mapM_ (writeBuilder . syntaxErrorCborWith root) errs
      finalLen <- peekByteOff statePtr 8 :: IO Int
      base <- peekByteOff statePtr 0 :: IO (Ptr Word8)
      if finalLen == 0
        then free base >> pure BS.empty
        else do
          base' <- reallocBytes base finalLen
          BSU.unsafePackMallocCStringLen (castPtr base', finalLen)

-- | Stream a parse result directly as CBOR to a handle using its current
-- buffering (ADR 0144). The handle stays open, and the bytes match
-- 'renderParseResultCbor'.
hPutParseResultCbor
  :: Handle
  -> (SyntaxKind -> Text)
  -> SyntaxNode
  -> [SyntaxError]
  -> Maybe Json
  -> IO ()
hPutParseResultCbor handle name root errs ast =
  B.hPutBuilder handle (parseResultCbor name root errs ast)

maxCachedKind :: Int
maxCachedKind = 255

parseResultCbor :: (SyntaxKind -> Text) -> SyntaxNode -> [SyntaxError] -> Maybe Json -> B.Builder
parseResultCbor name root errs ast =
  map3
    <> keyCst <> syntaxCbor
    <> keyAst <> (if null errs then maybe cborNull item ast else cborNull)
    <> keyErrors <> headOf 4 (fromIntegral (length errs)) <> foldMap syntaxErrorCbor errs
  where
    kindCache :: Array Int BS.ByteString
    kindCache = listArray (0, maxCachedKind) [encodeTextStrict (name (SyntaxKind k)) | k <- [0 .. maxCachedKind]]

    encodeTextStrict :: Text -> BS.ByteString
    encodeTextStrict s = BL.toStrict (B.toLazyByteString (string s))

    syntaxCbor :: B.Builder
    syntaxCbor = fst (nodeCbor (syntaxPos root (fst (syntaxRange root))) (syntaxLabel root) (syntaxGreen root))

    nodeCbor :: Pos -> Maybe Text -> GreenNode -> (B.Builder, Pos)
    nodeCbor !start label gn =
      let !(kidsBuilder, numKids, end) = elements start (greenNodeChildren gn)
          !typeBytes = if greenNodeKind gn == errorKind then valErrorBS else valRuleBS
          !kindBytes = kindCborBS (greenNodeKind gn)
          !lblLen = maybe 0 TF.lengthWord8 label
          !headerB =
            if lblLen <= 2048
              then
                let !maxBytes = 1 + 6 + BS.length typeBytes + 6 + BS.length kindBytes + 7 + 9 + lblLen + 7 + 105 + 10 + 9
                 in writeBounded maxBytes $ \p0 -> do
                      p1 <- pokeByte p0 0xa5
                      p2 <- pokeBS p1 keyTypeBS
                      p3 <- pokeBS p2 typeBytes
                      p4 <- pokeBS p3 keyKindBS
                      p5 <- pokeBS p4 kindBytes
                      p6 <- pokeBS p5 keyLabelBS
                      p7 <- maybe (pokeByte p6 0xf6) (pokeText p6) label
                      p8 <- pokeBS p7 keyRangeBS
                      p9 <- pokeRange p8 start end
                      p10 <- pokeBS p9 keyChildrenBS
                      pokeHeadOf p10 4 (fromIntegral numKids)
              else
                map5
                  <> keyType <> B.byteString typeBytes
                  <> keyKind <> B.byteString kindBytes
                  <> keyLabel <> maybe cborNull string label
                  <> keyRange <> rangeCbor start end
                  <> B.byteString keyChildrenBS <> headOf 4 (fromIntegral numKids)
       in (headerB <> kidsBuilder, end)

    elements :: Pos -> [(Maybe Text, GreenElement)] -> (B.Builder, Int, Pos)
    elements !pos [] = (mempty, 0, pos)
    elements !pos ((lbl, el) : rest) =
      let !(b, p') = case el of
            GreenNodeElement gn -> nodeCbor pos lbl gn
            GreenTokenElement gt -> tokenCbor pos lbl gt
          !(bs, n, end) = elements p' rest
       in (b <> bs, n + 1, end)

    tokenCbor :: Pos -> Maybe Text -> GreenToken -> (B.Builder, Pos)
    tokenCbor !pos label gt =
      let !txt = greenTokenText gt
          !end = advance pos txt
          !kindBytes = kindCborBS (greenTokenKind gt)
          !txtLen = TF.lengthWord8 txt
          !lblLen = maybe 0 TF.lengthWord8 label
          !b =
            if txtLen <= 2048 && lblLen <= 2048
              then
                let !maxBytes = 1 + 6 + BS.length valTokenBS + 6 + BS.length kindBytes + 7 + 9 + lblLen + 7 + 105 + 6 + 9 + txtLen
                 in writeBounded maxBytes $ \p0 -> do
                      p1 <- pokeByte p0 0xa5
                      p2 <- pokeBS p1 keyTypeBS
                      p3 <- pokeBS p2 valTokenBS
                      p4 <- pokeBS p3 keyKindBS
                      p5 <- pokeBS p4 kindBytes
                      p6 <- pokeBS p5 keyLabelBS
                      p7 <- maybe (pokeByte p6 0xf6) (pokeText p6) label
                      p8 <- pokeBS p7 keyRangeBS
                      p9 <- pokeRange p8 pos end
                      p10 <- pokeBS p9 keyTextBS
                      pokeText p10 txt
              else
                map5
                  <> keyType <> B.byteString valTokenBS
                  <> keyKind <> B.byteString kindBytes
                  <> keyLabel <> maybe cborNull string label
                  <> keyRange <> rangeCbor pos end
                  <> keyText <> string txt
       in (b, end)

    {-# INLINE kindCborBS #-}
    kindCborBS :: SyntaxKind -> BS.ByteString
    kindCborBS (SyntaxKind k)
      | k >= 0 && k <= maxCachedKind = kindCache ! k
      | otherwise = encodeTextStrict (name (SyntaxKind k))

    syntaxErrorCbor :: SyntaxError -> B.Builder
    syntaxErrorCbor = syntaxErrorCborWith root

syntaxErrorCborWith :: SyntaxNode -> SyntaxError -> B.Builder
syntaxErrorCborWith root e =
  let !exps = S.toAscList (syntaxErrorExpected e)
   in map5
        <> keyRange <> rangeCbor (syntaxErrorPos e) (syntaxPos root (snd (syntaxErrorRange e)))
        <> keyLabel <> maybe cborNull string (syntaxErrorLabel e)
        <> keyMessage <> maybe cborNull string (syntaxErrorMessage e)
        <> keyExpected <> headOf 4 (fromIntegral (length exps)) <> foldMap expectedCbor exps
        <> keyRendered <> string (renderSyntaxError e)
  where
    expectedCbor :: Expected -> B.Builder
    expectedCbor = \case
      ExpectedName t -> map2 <> keyKind <> valName <> keyText <> string t
      ExpectedLiteral t -> map2 <> keyKind <> valLiteral <> keyText <> string t
      ExpectedClass t -> map2 <> keyKind <> valClass <> keyText <> string t
      ExpectedAny -> map2 <> keyKind <> valAny <> keyText <> cborNull
      ExpectedEnd -> map2 <> keyKind <> valEnd <> keyText <> cborNull

-- The position after a text, matching 'Peg.Runtime.Json.advance'.
advance :: Pos -> Text -> Pos
advance = T.foldl' step
  where
    step (Pos o l c) ch
      | ch == '\n' = Pos (o + 1) (l + 1) 1
      | otherwise = Pos (o + utf8Length ch) l (c + 1)
    utf8Length ch
      | ord ch < 0x80 = 1
      | ord ch < 0x800 = 2
      | ord ch < 0x10000 = 3
      | otherwise = 4

{-# INLINE rangeCbor #-}
rangeCbor :: Pos -> Pos -> B.Builder
rangeCbor s e = map2 <> keyStart <> posCbor s <> keyEnd <> posCbor e

{-# INLINE posCbor #-}
posCbor :: Pos -> B.Builder
posCbor (Pos o l c) =
  map3
    <> keyOffset <> intCbor o
    <> keyLine <> intCbor l
    <> keyColumn <> intCbor c

{-# INLINE intCbor #-}
intCbor :: Int -> B.Builder
intCbor n
  | n >= 0 = headOf 0 (fromIntegral n)
  | otherwise = headOf 1 (fromIntegral (-1 - n))

item :: Json -> B.Builder
item = \case
  JNull -> cborNull
  JBool False -> B.word8 0xf4
  JBool True -> B.word8 0xf5
  JNumber n -> intCbor n
  JString s -> string s
  JArray vs -> headOf 4 (fromIntegral (length vs)) <> foldMap item vs
  JObject ms -> headOf 5 (fromIntegral (length ms)) <> foldMap (\(k, v) -> string k <> item v) ms

{-# INLINE string #-}
string :: Text -> B.Builder
string s =
  let !len = TF.lengthWord8 s
   in headOf 3 (fromIntegral len)
        <> if len > 4096
          then B.byteString (TE.encodeUtf8 s)
          else TE.encodeUtf8Builder s

-- The head of a data item: the major type and the argument, in its
-- shortest form.
{-# INLINE headOf #-}
headOf :: Word8 -> Word64 -> B.Builder
headOf major n
  | n < 24 = B.word8 (major `shiftL` 5 .|. fromIntegral n)
  | n < 0x100 = initial 24 <> B.word8 (fromIntegral n)
  | n < 0x10000 = initial 25 <> B.word16BE (fromIntegral n)
  | n < 0x100000000 = initial 26 <> B.word32BE (fromIntegral n)
  | otherwise = initial 27 <> B.word64BE n
  where
    initial info = B.word8 (major `shiftL` 5 .|. info)

-- Pre-encoded CBOR headers, keys, and constant values (ADR 0144).

{-# INLINE writeBounded #-}
writeBounded :: Int -> (Ptr Word8 -> IO (Ptr Word8)) -> B.Builder
writeBounded maxBytes f = BI.builder step
  where
    step k (BI.BufferRange op ope)
      | ope `minusPtr` op < maxBytes = pure (BI.bufferFull maxBytes op (step k))
      | otherwise = do
          op' <- f op
          k (BI.BufferRange op' ope)

{-# INLINE pokeByte #-}
pokeByte :: Ptr Word8 -> Word8 -> IO (Ptr Word8)
pokeByte p w = poke p w >> pure (p `plusPtr` 1)

{-# INLINE pokeBS #-}
pokeBS :: Ptr Word8 -> BS.ByteString -> IO (Ptr Word8)
pokeBS p bs = BSU.unsafeUseAsCStringLen bs $ \(src, len) -> do
  copyBytes p (castPtr src) len
  pure (p `plusPtr` len)

{-# INLINE pokeHeadOf #-}
pokeHeadOf :: Ptr Word8 -> Word8 -> Word64 -> IO (Ptr Word8)
pokeHeadOf p major n
  | n < 24 = poke p (tag .|. fromIntegral n) >> pure (p `plusPtr` 1)
  | n < 0x100 = do
      poke p (tag .|. 24)
      poke (p `plusPtr` 1) (fromIntegral n :: Word8)
      pure (p `plusPtr` 2)
  | n < 0x10000 = do
      poke p (tag .|. 25)
      poke (p `plusPtr` 1) (fromIntegral (n `shiftR` 8) :: Word8)
      poke (p `plusPtr` 2) (fromIntegral n :: Word8)
      pure (p `plusPtr` 3)
  | n < 0x100000000 = do
      poke p (tag .|. 26)
      poke (p `plusPtr` 1) (fromIntegral (n `shiftR` 24) :: Word8)
      poke (p `plusPtr` 2) (fromIntegral (n `shiftR` 16) :: Word8)
      poke (p `plusPtr` 3) (fromIntegral (n `shiftR` 8) :: Word8)
      poke (p `plusPtr` 4) (fromIntegral n :: Word8)
      pure (p `plusPtr` 5)
  | otherwise = do
      poke p (tag .|. 27)
      poke (p `plusPtr` 1) (fromIntegral (n `shiftR` 56) :: Word8)
      poke (p `plusPtr` 2) (fromIntegral (n `shiftR` 48) :: Word8)
      poke (p `plusPtr` 3) (fromIntegral (n `shiftR` 40) :: Word8)
      poke (p `plusPtr` 4) (fromIntegral (n `shiftR` 32) :: Word8)
      poke (p `plusPtr` 5) (fromIntegral (n `shiftR` 24) :: Word8)
      poke (p `plusPtr` 6) (fromIntegral (n `shiftR` 16) :: Word8)
      poke (p `plusPtr` 7) (fromIntegral (n `shiftR` 8) :: Word8)
      poke (p `plusPtr` 8) (fromIntegral n :: Word8)
      pure (p `plusPtr` 9)
  where
    tag = major `shiftL` 5

{-# INLINE pokeInt #-}
pokeInt :: Ptr Word8 -> Int -> IO (Ptr Word8)
pokeInt p n
  | n >= 0 = pokeHeadOf p 0 (fromIntegral n)
  | otherwise = pokeHeadOf p 1 (fromIntegral (-1 - n))

{-# INLINE pokeText #-}
pokeText :: Ptr Word8 -> Text -> IO (Ptr Word8)
pokeText p s = do
  let !len = TF.lengthWord8 s
  p' <- pokeHeadOf p 3 (fromIntegral len)
  TF.unsafeCopyToPtr s p'
  pure (p' `plusPtr` len)

{-# INLINE pokePos #-}
pokePos :: Ptr Word8 -> Pos -> IO (Ptr Word8)
pokePos p0 (Pos o l c) = do
  p1 <- pokeByte p0 0xa3
  p2 <- pokeBS p1 keyOffsetBS
  p3 <- pokeInt p2 o
  p4 <- pokeBS p3 keyLineBS
  p5 <- pokeInt p4 l
  p6 <- pokeBS p5 keyColumnBS
  pokeInt p6 c

{-# INLINE pokeRange #-}
pokeRange :: Ptr Word8 -> Pos -> Pos -> IO (Ptr Word8)
pokeRange p0 s e = do
  p1 <- pokeByte p0 0xa2
  p2 <- pokeBS p1 keyStartBS
  p3 <- pokePos p2 s
  p4 <- pokeBS p3 keyEndBS
  pokePos p4 e

cborTextLitBS :: BS.ByteString -> BS.ByteString
cborTextLitBS bs =
  let !hdr = BL.toStrict (B.toLazyByteString (headOf 3 (fromIntegral (BS.length bs))))
   in hdr <> bs

cborTextLit :: BS.ByteString -> B.Builder
cborTextLit = B.byteString . cborTextLitBS

map2, map3, map5, cborNull :: B.Builder
map2 = B.word8 0xa2
map3 = B.word8 0xa3
map5 = B.word8 0xa5
cborNull = B.word8 0xf6

keyCstBS, keyAstBS, keyErrorsBS :: BS.ByteString
keyCstBS = cborTextLitBS "cst"
keyAstBS = cborTextLitBS "ast"
keyErrorsBS = cborTextLitBS "errors"

keyCst, keyAst, keyErrors :: B.Builder
keyCst = B.byteString keyCstBS
keyAst = B.byteString keyAstBS
keyErrors = B.byteString keyErrorsBS

keyTypeBS, keyKindBS, keyLabelBS, keyRangeBS, keyChildrenBS, keyTextBS :: BS.ByteString
keyTypeBS = cborTextLitBS "type"
keyKindBS = cborTextLitBS "kind"
keyLabelBS = cborTextLitBS "label"
keyRangeBS = cborTextLitBS "range"
keyChildrenBS = cborTextLitBS "children"
keyTextBS = cborTextLitBS "text"

keyType, keyKind, keyLabel, keyRange, keyText :: B.Builder
keyType = B.byteString keyTypeBS
keyKind = B.byteString keyKindBS
keyLabel = B.byteString keyLabelBS
keyRange = B.byteString keyRangeBS
keyText = B.byteString keyTextBS

keyStartBS, keyEndBS, keyOffsetBS, keyLineBS, keyColumnBS :: BS.ByteString
keyStartBS = cborTextLitBS "start"
keyEndBS = cborTextLitBS "end"
keyOffsetBS = cborTextLitBS "offset"
keyLineBS = cborTextLitBS "line"
keyColumnBS = cborTextLitBS "column"

keyStart, keyEnd, keyOffset, keyLine, keyColumn :: B.Builder
keyStart = B.byteString keyStartBS
keyEnd = B.byteString keyEndBS
keyOffset = B.byteString keyOffsetBS
keyLine = B.byteString keyLineBS
keyColumn = B.byteString keyColumnBS

keyMessage, keyExpected, keyRendered :: B.Builder
keyMessage = cborTextLit "message"
keyExpected = cborTextLit "expected"
keyRendered = cborTextLit "rendered"

valRuleBS, valErrorBS, valTokenBS :: BS.ByteString
valRuleBS = cborTextLitBS "rule"
valErrorBS = cborTextLitBS "error"
valTokenBS = cborTextLitBS "token"

valName, valLiteral, valClass, valAny, valEnd :: B.Builder
valName = cborTextLit "name"
valLiteral = cborTextLit "literal"
valClass = cborTextLit "class"
valAny = cborTextLit "any"
valEnd = cborTextLit "end"
