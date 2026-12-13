{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}
module Main (main) where

import Control.Exception (evaluate)
import Control.Monad (forM_, unless)
import Data.List (mapAccumL)
import qualified Data.ByteString as BS
import qualified Data.Set as Set
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.IO as TIO
import qualified Data.Text.Unsafe as TU
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Conc (getAllocationCounter)
import GHC.Stats
import qualified Golem.Parser.CST as CST
import Golem.Parser.Convert (convert)
import Golem.Parser.Generated (nameOfSyntaxKind, parseSyntaxRecover)
import Peg.Runtime (Pos (..), SyntaxError (..))
import qualified Peg.Runtime.Syntax as S
import System.Environment (getArgs)
import System.IO (hSetEncoding, stdout, utf8)
import System.Mem (performGC)
import Text.Printf (printf)

main :: IO ()
main = do
  hSetEncoding stdout utf8
  getArgs >>= \case
    [mode, path] -> do
      bytes <- BS.readFile path
      input <- either (fail . show) pure (TE.decodeUtf8' bytes)
      _ <- evaluate (T.length input)
      case mode of
        "parse" -> benchmark False input
        "convert" -> benchmark True input
        "verify-cst" -> verifyCst input
        "verify" -> verify bytes input
        _ -> fail ("unknown mode " <> mode)
    _ -> fail "usage: probe (parse|convert|verify) INPUT"

benchmark :: Bool -> T.Text -> IO ()
benchmark convertTree input = do
  performGC
  putStrLn "stage\twall_ms\tallocated_bytes\tgc_ms\tgcs\tmax_live_bytes\tchecksum"
  let result@(tree, errors) = parseSyntaxRecover input
  _ <- measure "root" (rootChecksum result)
  if convertTree
    then do
      _ <- measure "convert" (cstChecksum (convert tree))
      pure ()
    else do
      _ <- measure "walk" (treeChecksum tree + foldl' (\acc err -> acc + errorChecksum err) 0 errors)
      pure ()
  printf "errors\t%d\n" (length errors)

measure :: String -> Int -> IO Int
measure stage value = do
  before <- getRTSStats
  allocBefore <- getAllocationCounter
  start <- getMonotonicTimeNSec
  count <- evaluate value
  end <- getMonotonicTimeNSec
  allocAfter <- getAllocationCounter
  after <- getRTSStats
  let milliseconds n = fromIntegral n / (1000000 :: Double)
  printf "%s\t%.3f\t%d\t%.3f\t%d\t%d\t%d\n"
    stage (milliseconds (end - start)) (allocBefore - allocAfter)
    (milliseconds (gc_elapsed_ns after - gc_elapsed_ns before))
    (gcs after - gcs before) (max_live_bytes after) count
  pure count
{-# NOINLINE measure #-}

rootChecksum :: (S.SyntaxNode, [SyntaxError]) -> Int
rootChecksum (tree, errors) = rangeChecksum (S.syntaxRange tree) + length errors

rangeChecksum :: (Int, Int) -> Int
rangeChecksum (start, end) = end - start

labelChecksum :: Maybe T.Text -> Int
labelChecksum = maybe 0 TU.lengthWord8

treeChecksum :: S.SyntaxNode -> Int
treeChecksum node =
  S.syntaxKind node `seq`
    foldl' step (1 + rangeChecksum (S.syntaxRange node) + labelChecksum (S.syntaxLabel node)) (S.syntaxChildrenWithTokens node)
  where
    step !acc (S.NodeElement child) = acc + treeChecksum child
    step !acc (S.TokenElement token) =
      S.tokenKind token `seq`
        (acc + 1 + rangeChecksum (S.tokenRange token) + labelChecksum (S.tokenLabel token) + TU.lengthWord8 (S.tokenText token))

errorChecksum :: SyntaxError -> Int
errorChecksum err =
  let Pos offset line column = syntaxErrorPos err
   in offset + line + column + rangeChecksum (syntaxErrorRange err) + labelChecksum (syntaxErrorLabel err)
        + Set.foldl' (\acc expected -> expected `seq` (acc + 1)) 0 (syntaxErrorExpected err)

cstChecksum :: CST.Node -> Int
cstChecksum = foldl' step 0 . CST.nodeChildren
  where
    step !acc (CST.ElemNode node) = acc + 1 + cstChecksum node
    step !acc item@(CST.ElemToken _) = acc + 1 + CST.elementWidth item

verify :: BS.ByteString -> T.Text -> IO ()
verify bytes input = do
  let (tree, errors) = parseSyntaxRecover input
  unless (S.syntaxText tree == input && CST.render (convert tree) == input) $
    fail "the tree does not reproduce the input"
  unless (S.syntaxRange tree == (0, BS.length bytes)) $
    fail "the root does not cover the UTF-8 bytes"
  forM_ errors $ \err -> do
    let range@(start, _) = syntaxErrorRange err
        pos = syntaxErrorPos err
    checkRange (0, BS.length bytes) range
    unless (posOffset pos == start && pos == S.syntaxPos tree start) $
      fail "inconsistent error byte offset, line or column"
    print ("error", syntaxErrorLabel err, range, pos)
  walk 0 (0, BS.length bytes) tree
  where
    checkRange (parentStart, parentEnd) (start, end) =
      unless (parentStart <= start && start <= end && end <= parentEnd) $
        fail "a byte range is outside its parent"
    walk depth parent node = do
      let range = S.syntaxRange node
      checkRange parent range
      print ("node", depth :: Int, nameOfSyntaxKind (S.syntaxKind node), range, S.syntaxLabel node)
      forM_ (S.syntaxChildrenWithTokens node) $ \case
        S.NodeElement child -> walk (depth + 1) range child
        S.TokenElement token -> do
          let tokenRange@(start, end) = S.tokenRange token
          checkRange range tokenRange
          unless (TE.encodeUtf8 (S.tokenText token) == BS.take (end - start) (BS.drop start bytes)) $
            fail "a token disagrees with the input at its UTF-8 byte range"
          print ("token", depth + 1, nameOfSyntaxKind (S.tokenKind token), tokenRange, S.tokenLabel token)

verifyCst :: T.Text -> IO ()
verifyCst input = do
  let (tree, errors) = parseSyntaxRecover input
      cst = convert tree
  unless (CST.render cst == input) $ fail "CST failed to reproduce the input"
  forM_ errors (print . syntaxErrorPos)
  emit 0 cst
  where
    emit start node = do
      print ("node" :: String, CST.nodeKind node, start, start + CST.nodeWidth node)
      let place at element = (at + CST.elementWidth element, (at, element))
      forM_ (snd (mapAccumL place start (CST.nodeChildren node))) $ \(at, element) -> case element of
        CST.ElemNode child -> emit at child
        CST.ElemToken token -> print ("token" :: String, CST.tokKind token, at, at + CST.elementWidth element)
