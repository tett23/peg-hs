-- Print Data.Char.toUpper of GHC 9.10.3 as the Lean table
-- HsPrelude's toUpperPairs (ToUpper.lean): each code point that toUpper
-- changes, with its upper case. toUpper keeps every other code point.
-- check-translate-check.sh diffs the output against ToUpper.lean.
import Data.Char (chr, ord, toUpper)
import Numeric (showHex)

main :: IO ()
main = mapM_ line [(p, ord (toUpper (chr p))) | p <- [0 .. 0x10FFFF], ord (toUpper (chr p)) /= p]
  where
    line (a, b) = putStrLn ("  (0x" ++ showHex a "" ++ ", 0x" ++ showHex b "" ++ "),")
