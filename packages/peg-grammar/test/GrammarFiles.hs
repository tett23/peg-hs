module GrammarFiles (readGrammarFile, checkGrammarFile) where

import qualified Data.Text.IO as TIO
import Peg.Grammar (Diagnostic, Grammar, grammarLibrary)
import Peg.Grammar.Check (check)
import Peg.Grammar.Import (libraryErrors, resolveImports)
import Peg.Grammar.Import.Files (readImports)
import Peg.Grammar.Parser (parseGrammar)
import Peg.Grammar.Templates (expandTemplates, templateNotes)

readGrammarFile :: FilePath -> IO (Either [Diagnostic] Grammar)
readGrammarFile path = do
  parsed <- parseGrammar <$> TIO.readFile path
  case parsed of
    Left diagnostics -> pure (Left diagnostics)
    Right grammar
      | Just _ <- grammarLibrary grammar -> pure (Right grammar)
      | otherwise -> (>>= resolveImports grammar) <$> readImports path grammar

checkGrammarFile :: FilePath -> IO (Either [Diagnostic] Grammar)
checkGrammarFile path = fmap (>>= checked) (readGrammarFile path)
  where
    checked grammar = case grammarLibrary grammar of
      Just _ -> case libraryErrors grammar of
        [] -> Right grammar
        diagnostics -> Left diagnostics
      Nothing -> either (Left . templateNotes grammar) Right $ do
        expanded <- expandTemplates grammar
        expanded <$ check expanded
