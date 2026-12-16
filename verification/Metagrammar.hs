module Metagrammar (readGrammar) where

import qualified Data.Text.IO as TIO
import Peg.Grammar (Grammar)
import Peg.Grammar.Import (resolveImports)
import Peg.Grammar.Import.Files (readImports)
import Peg.Grammar.Parser (parseGrammar)
import System.Exit (die)

readGrammar :: FilePath -> IO Grammar
readGrammar path = do
  source <- TIO.readFile path
  let checked result = either (die . ((path ++ ": ") ++) . show) pure result
  grammar <- checked (parseGrammar source)
  libraries <- readImports path grammar >>= checked
  checked (resolveImports grammar libraries)
