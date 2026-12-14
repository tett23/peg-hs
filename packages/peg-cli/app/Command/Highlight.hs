{-# LANGUAGE OverloadedStrings #-}

-- | Generate lexical highlighting definitions and their reference ranges.
module Command.Highlight (highlightCommand) where

import Control.Exception (IOException, try)
import Data.Char (toLower)
import qualified Data.Text as T
import qualified Data.Text.IO as TIO
import Diagnostics (reportErrors, reportWarnings)
import FileIO (Access (..), FileError (..), Reason (..), readUtf8, reportFileError, writeUtf8)
import HighlightTreeSitter (treeSitterDefinition)
import Options
import Peg.Grammar (grammarImports)
import Peg.Grammar.HighlightDefinition (buildDefinition, highlightRanges)
import Peg.Grammar.HighlightTextMate (textMateDefinition)
import Peg.Grammar.Import (resolveHighlightImports)
import Peg.Grammar.Import.Files (readImports)
import Peg.Grammar.Parser (parseGrammar)
import Peg.Runtime.Json (renderJson)
import System.Exit (ExitCode (..))
import System.Directory (createDirectoryIfMissing)
import System.FilePath (takeBaseName, takeDirectory, (</>))
import System.IO (hPutStrLn, stderr)

highlightCommand :: Command
highlightCommand =
  Command
    { cmdName = "highlight"
    , cmdSummary = "generate lexical highlighting"
    , cmdArguments = "GRAMMAR.hpeg"
    , cmdDescription =
        [ "Generate a TextMate grammar or a tree-sitter grammar directory, or print"
        , "reference highlighting ranges. Run tree-sitter generate in the directory."
        , "Ranges are UTF-8 byte offsets, followed by the highlighting category."
        ]
    , cmdOptions =
        [ Opt "format" Nothing (Just "FORMAT") "textmate, tree-sitter or ranges (required)"
        , Opt "name" Nothing (Just "NAME") "language name (defaults to the lowercase grammar basename)"
        , Opt "output" (Just 'o') (Just "PATH") "TextMate file or tree-sitter directory (defaults to NAME.tmLanguage.json or tree-sitter-NAME)"
        , Opt "input" Nothing (Just "FILE") "document for ranges (required for ranges)"
        ]
    , cmdExamples =
        [ ("peg-hs highlight --format textmate Language.hpeg", "write language.tmLanguage.json")
        , ("peg-hs highlight --format tree-sitter Language.hpeg", "write the directory tree-sitter-language")
        , ("peg-hs highlight --format ranges --input example.txt Language.hpeg", "print ranges for example.txt")
        ]
    , cmdRun = run
    }

data Target = TextMate FilePath | TreeSitter FilePath | Ranges FilePath

run :: Parsed -> IO ExitCode
run parsed = case parsedArguments parsed of
  [file] ->
    let name = maybe (map toLower (takeBaseName file)) id (value "name" parsed)
     in case (value "format" parsed, value "input" parsed, value "output" parsed) of
          (Just "ranges", Just input, Nothing) -> withName file name (Ranges input)
          (Just "ranges", _, _) -> usage "--format ranges requires --input and cannot use --output"
          (Just "textmate", Nothing, output) -> withName file name (TextMate (maybe (name <> ".tmLanguage.json") id output))
          (Just "textmate", Just _, _) -> usage "--input is only valid with --format ranges"
          (Just "tree-sitter", Nothing, output) -> withName file name (TreeSitter (maybe ("tree-sitter-" <> name) id output))
          (Just "tree-sitter", Just _, _) -> usage "--input is only valid with --format ranges"
          _ -> usage "--format must be textmate, tree-sitter or ranges"
  _ -> usage "highlight requires one grammar file"
  where
    usage = commandUsageError "highlight"
    withName file name target
      | null name || any invalid name = failure "--name must contain only lowercase ASCII letters, digits, or underscores"
      | otherwise = generate file (T.pack name) target
    invalid c = not (c >= 'a' && c <= 'z' || c >= '0' && c <= '9' || c == '_')

failure :: String -> IO ExitCode
failure message = hPutStrLn stderr ("peg-hs highlight: " <> message) >> pure (ExitFailure 1)

generate :: FilePath -> T.Text -> Target -> IO ExitCode
generate file name target =
  readUtf8 "" file >>= \case
    Left err -> fileFailure err
    Right source -> case parseGrammar source of
      Left diagnostics -> reportErrors file [] diagnostics >> pure (ExitFailure 1)
      Right grammar -> do
        imports <- readImports file grammar
        let paths = grammarImports grammar
        case imports >>= resolveHighlightImports grammar of
          Left diagnostics -> reportErrors file paths diagnostics >> pure (ExitFailure 1)
          Right resolved -> do
            let (definition, errors, warnings) = buildDefinition resolved
            reportWarnings file paths warnings
            case target of
              Ranges input | null errors ->
                readUtf8 "" input >>= \case
                  Left err -> fileFailure err
                  Right document -> do
                    mapM_ writeRange (highlightRanges definition document)
                    pure ExitSuccess
              Ranges _ -> reportErrors file paths errors >> pure (ExitFailure 1)
              TextMate output -> do
                let (json, count, formatErrors, formatWarnings) = textMateDefinition name definition
                reportWarnings file paths formatWarnings
                case errors ++ formatErrors of
                  diagnostics@(_ : _) -> reportErrors file paths diagnostics >> pure (ExitFailure 1)
                  [] | count == 0 -> failure "no rules to highlight"
                  [] -> writeUtf8 output (renderJson json <> "\n") >>= either fileFailure (const (pure ExitSuccess))
              TreeSitter dir -> do
                let (files, count) = treeSitterDefinition name definition
                case errors of
                  diagnostics@(_ : _) -> reportErrors file paths diagnostics >> pure (ExitFailure 1)
                  [] | count == 0 -> failure "no rules to highlight"
                  [] -> writeFiles [(dir </> path, text) | (path, text) <- files]
  where
    fileFailure err = reportFileError err >> pure (ExitFailure 1)
    writeFiles [] = pure ExitSuccess
    writeFiles ((path, text) : rest) =
      try (createDirectoryIfMissing True (takeDirectory path)) >>= \case
        Left (err :: IOException) -> fileFailure (FileError Writing path (OtherError (show err)) [])
        Right () -> writeUtf8 path text >>= either fileFailure (const (writeFiles rest))
    writeRange (start, end, category) = TIO.putStrLn (T.unwords [T.pack (show start), T.pack (show end), category])
