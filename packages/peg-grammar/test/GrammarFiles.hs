module GrammarFiles (checkGrammarFile) where

import qualified Data.Text.IO as TIO
import Peg.Grammar (Diagnostic, Grammar, grammarLibrary)
import Peg.Grammar.Check (check)
import Peg.Grammar.Import (libraryErrors, resolveImports)
import Peg.Grammar.Import.Files (readImports)
import Peg.Grammar.Parser (parseGrammar)
import Peg.Grammar.Templates (expandTemplates, templateNotes)

checkGrammarFile :: FilePath -> IO (Either [Diagnostic] Grammar)
checkGrammarFile path = do
  parsed <- parseGrammar <$> TIO.readFile path
  case parsed of
    Left diagnostics -> pure (Left diagnostics)
    Right grammar -> case grammarLibrary grammar of
      Just _ -> pure $ case libraryErrors grammar of
        [] -> Right grammar
        diagnostics -> Left diagnostics
      Nothing -> do
        libraries <- readImports path grammar
        pure $ do
          resolved <- libraries >>= resolveImports grammar
          either (Left . templateNotes resolved) Right $ do
            expanded <- expandTemplates resolved
            expanded <$ check expanded
