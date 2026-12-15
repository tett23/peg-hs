{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes #-}

-- A public runtime result shows a stopping label, if any. Catch provenance
-- within an accepted parse is tested by the Lean observer.
module Main (main) where

import Control.Monad (unless)
import Data.Text (Text)
import qualified Data.Text as T
import Peg.Grammar (Diagnostic (..))
import Peg.Grammar.Check (check)
import Peg.Grammar.Labels (labelWarnings)
import Peg.Grammar.Parser (parseGrammar)
import Peg.Grammar.Templates (expandTemplates)
import Peg.Runtime.Internal
import System.Exit (die)

data NoStore s = NoStore

data Result = Accepted | Rejected (Maybe Text)
  deriving (Eq, Show)

-- Consume the same prefix in both runs. The parser under test starts at
-- byte 1 and acceptance always consumes through the end of "xb".
observe :: (forall s. P (NoStore s) s ()) -> Result
observe p = either (Rejected . parseErrorLabel) (const Accepted) $
  fst (runParser defaultConfig (pure NoStore) (lit "x" "'x'" *> p) "xb")

a, b, labelA :: P r s ()
a = lit "a" "'a'"
b = lit "b" "'b'"
labelA = labeled "L" Nothing a

test :: (Eq a, Show a) => String -> a -> a -> IO ()
test name expected actual =
  unless (actual == expected) $
    die (name <> ": expected " <> show expected <> ", got " <> show actual)

checkWarnings :: Text -> IO [Text]
checkWarnings expression = do
  let source = "%module Probe\nS :: ()\nS <- " <> expression <> "\n"
  g <- either (die . show) pure (parseGrammar source >>= expandTemplates)
  _ <- either (die . show) pure (check g)
  pure (map diagMessage (labelWarnings g))

main :: IO ()
main = do
  test "uncaught" (Rejected (Just "L"), Accepted)
    (observe (choice [labelA, b]), observe (choice [a, b]))
  test "caught, same entry acceptance" (Accepted, Accepted)
    (observe (notP labelA *> b), observe (notP a *> b))
  test "caught, changed entry acceptance" (Accepted, Rejected Nothing)
    (observe (notP (choice [labelA, b]) *> b), observe (notP (choice [a, b]) *> b))
  test "caught by positive lookahead" (Rejected Nothing, Rejected Nothing)
    (observe (andP labelA), observe (andP a))
  test "catch before a distinct uncaught emission" (Rejected (Just "M"))
    (observe (notP labelA *> labeled "M" Nothing a))
  unsafeChoice <- checkWarnings "('a' ^L) / 'b'"
  safeLook <- checkWarnings "!('a' ^L) 'b'"
  unsafeLook <- checkWarnings "!(('a' ^L) / 'b') 'b'"
  test "checker warns for the uncaught counterexample" True (any (T.isInfixOf "may reject valid input") unsafeChoice)
  test "checker accepts the immediate lookahead" [] safeLook
  test "checker warns for the caught counterexample" True (any (T.isInfixOf "may reject valid input") unsafeLook)
  putStrLn "ADR 0131: 5 strict runtime cases, 3 static checker cases"
