-- | Shared semantic actions for the two self-hosted parsers.
module Peg.Grammar.SelfHostedSupport
  ( here, firstChar, decodeLiteral, classRanges, validHex, nonEmptyRanges,
    paramFormMessage, paramError, param, maxDepth, deeper, withDepth, applyOp
  ) where

import Data.Char (chr, digitToInt, isHexDigit)
import Data.Text (Text)
import qualified Data.Text as T
import Peg.Grammar
import Peg.Grammar.Assemble
import Peg.Runtime (Pos (..), Span (..))

-- | The grammar location of the start of the parser span.
here :: Span -> Loc
here s = Loc 0 (posLine (spanStart s)) (posColumn (spanStart s))

-- | The first character of a token, or a space for an empty recovery token.
firstChar :: Text -> Char
firstChar = T.foldr const ' '

-- Characters of the inside of a literal or class, with escapes decoded.
-- The flag marks an unescaped '-', which can form a range in a class.
tokens :: Text -> [(Char, Bool)]
tokens = go . T.unpack
  where
    -- Recovery (ADR 0035) can reach here with an invalid escape.
    go ('\\' : 'u' : '{' : rest) =
      let (h, rest') = span isHexDigit rest
          n = foldl (\m d -> m * 16 + toInteger (digitToInt d)) 0 h
       in (if n <= 0x10FFFF then chr (fromInteger n) else '\xFFFD', False) : go (drop 1 rest')
    go ('\\' : c : rest) = (escape c, False) : go rest
    go (c : rest) = (c, c == '-') : go rest
    go [] = []
    escape c = case c of
      'n' -> '\n'
      't' -> '\t'
      'r' -> '\r'
      _ -> c

inside :: Text -> Text
inside = T.drop 1 . T.dropEnd 1

-- | Decode the escapes inside a quoted literal.
decodeLiteral :: Text -> Text
decodeLiteral = T.pack . map fst . tokens . inside

-- | Decode a bracketed class into inclusive character ranges.
classRanges :: Text -> [(Char, Char)]
classRanges = go . tokens . inside
  where
    go ((a, _) : (_, True) : (b, _) : rest) = (a, b) : go rest
    go ((a, _) : rest) = (a, a) : go rest
    go [] = []

-- | Check that hexadecimal digits denote a Unicode code point.
validHex :: Text -> Bool
validHex h = not (T.null h) && T.foldl' (\n d -> n * 16 + toInteger (digitToInt d)) 0 h <= (0x10FFFF :: Integer)

-- | Every range of a class item is non-empty.
nonEmptyRanges :: Text -> Bool
nonEmptyRanges item = all (uncurry (<=)) (classRanges (T.concat [T.pack "[", item, T.pack "]"]))

-- | The parser diagnostic for a malformed parameter declaration.
paramFormMessage :: Text
paramFormMessage = T.pack "expected a parameter of the form name :: Type"

-- | Return the diagnostic for a malformed declaration at this location.
paramError :: Loc -> Text -> Maybe Text
paramError l c = either Just (const Nothing) (toParam (Located l c))

-- | Build a parameter, using an empty name after recovery from a malformed declaration.
param :: Loc -> Text -> Param
param l c = either (const (Param T.empty (Located l c))) id (toParam (Located l c))

-- | The limit on the nesting of expressions (ADR 0080).
maxDepth :: Int
maxDepth = 256

-- | A construct one level deeper than what it contains.
deeper :: (a -> Expr) -> (a, Int) -> (Expr, Int)
deeper f (x, n) = (f x, n + 1)

-- | The items of the sequences of a group, and the levels of the deepest.
withDepth :: [[(Item, Int)]] -> ([[Item]], Int)
withDepth ss = (map (map fst) ss, maximum (0 : map snd (concat ss)))

-- | Apply a postfix repetition or optionality operator to an expression.
applyOp :: Expr -> Char -> Expr
applyOp e c = case c of
  '*' -> EStar e
  '+' -> EPlus e
  _ -> EOpt e
