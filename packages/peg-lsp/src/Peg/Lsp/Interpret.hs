-- | The interpreter of a grammar from a request in JSON (ADR 0113), shared
-- by the wasm reactor @peg-hs.wasm@ and the C library @libpeghs@.
--
-- A request is a JSON object with the source of a grammar (@grammar@), the
-- texts of the libraries that it imports (@imports@), the rule of
-- @%entry@ to parse from (@entry@) and whether to ignore the predicates
-- that the interpreter cannot evaluate (@predicates@). The readers below
-- take one member each, and 'interpreted' prepares the interpreter or
-- returns the diagnostics as JSON:
--
-- @
-- prepare :: Value -> Either Text (Either [Value] ([Value], Interpreter))
-- prepare req = do
--   grammar <- grammarOf req
--   entry <- entryOf req
--   libraries <- importsOf req
--   predicates <- predicatesOf req
--   pure (interpreted predicates libraries grammar entry)
-- @
module Peg.Lsp.Interpret
  ( Predicates (..)
  , interpreted
  , interpretedAt
  , grammarOf
  , entryOf
  , importsOf
  , predicatesOf
  , diagnostic
  , diagnosticAt
  ) where

import Data.Maybe (fromMaybe)
import Data.Text (Text)
import qualified Data.Text as T
import Peg.Grammar
import Peg.Grammar.Check (check)
import Peg.Grammar.Import (resolveImports)
import Peg.Grammar.Interpret (Interpreter, interpreter, interpreterIgnoringPredicates)
import Peg.Grammar.Parser (parseGrammar)
import Peg.Grammar.Templates (expandTemplates, templateNotes)
import Peg.Lsp.Json

-- | What the interpreter does with the predicates that it cannot evaluate.
data Predicates
  = -- | Reject the grammar ('interpreter').
    RejectPredicates
  | -- | Ignore them, with a warning for each one
    -- ('interpreterIgnoringPredicates').
    IgnorePredicates
  deriving (Eq, Show)

-- | The interpreter of a grammar for an entry, with the warnings of the
-- predicates ignored, or the diagnostics: the errors of the grammar, of
-- the interpreter and of an entry that is not in @%entry@, in the form of
-- 'diagnostic'. The grammar is given with the texts of its libraries by
-- the paths of its @%import@s (ADR 0092). When the errors are those of the
-- interpreter, the warnings of the predicates ignored come before them.
interpreted :: Predicates -> [(FilePath, Text)] -> Text -> Maybe Text -> Either [Value] ([Value], Interpreter)
interpreted = interpretedAt "Grammar.hpeg"

-- | Like 'interpreted', with the root file name used for embedded positions.
interpretedAt :: FilePath -> Predicates -> [(FilePath, Text)] -> Text -> Maybe Text -> Either [Value] ([Value], Interpreter)
interpretedAt source predicates libraries src entry = case parseGrammar src of
  Left ds -> Left (errors [] ds)
  Right root -> case resolveImports root libraries of
    Left ds -> Left (errors (grammarImports root) ds)
    Right g0 -> case expandTemplates g0 >>= \g -> (,) g <$> check g of
      Left ds -> Left (errors (grammarImports g0) (templateNotes g0 ds))
      Right (g, an)
        | Just e <- entry, e `notElem` map unLoc (grammarEntries g) -> Left (errors [] [Diagnostic (Loc 0 1 1) (e <> " is not a rule of %entry")])
        | otherwise ->
            let (ws, prepared) = case predicates of
                  RejectPredicates -> ([], interpreter g an)
                  IgnorePredicates -> interpreterIgnoringPredicates g an
                imports = grammarImports g0
                warnings = map (diagnosticAt source imports "warning") (templateNotes g0 ws)
             in either (Left . (warnings ++) . errors imports . templateNotes g0) (Right . (,) warnings) prepared
  where
    errors imports = map (diagnosticAt source imports "error")

-- | The grammar of a request, without the byte order mark that peg-hs
-- skips when it reads a file. The errors are
-- @the request has no grammar@ and @grammar is not a string@.
grammarOf :: Value -> Either Text Text
grammarOf req = case member "grammar" req of
  Nothing -> Left "the request has no grammar"
  Just v -> maybe (Left "grammar is not a string") (Right . dropBom) (asText v)

-- | The entry of a request: the member @entry@, a string, or 'Nothing'
-- when it is left out or @null@. The error is
-- @entry is not a string or null@.
entryOf :: Value -> Either Text (Maybe Text)
entryOf req = case member "entry" req of
  Nothing -> Right Nothing
  Just Null -> Right Nothing
  Just v -> maybe (Left "entry is not a string or null") (Right . Just) (asText v)

-- | The texts of the libraries of a request (ADR 0092): the object of
-- @imports@, by path, each without its byte order mark, or none without
-- it. The error is @imports is not an object of strings@.
importsOf :: Value -> Either Text [(FilePath, Text)]
importsOf req = case member "imports" req of
  Nothing -> Right []
  Just (Object kvs) -> mapM (\(k, v) -> maybe (Left "imports is not an object of strings") (\t -> Right (T.unpack k, dropBom t)) (asText v)) kvs
  Just _ -> Left "imports is not an object of strings"

-- | The member @predicates@ of a request: 'IgnorePredicates' for
-- @\"ignore\"@, and 'RejectPredicates' when it is left out or @null@. The
-- error is @predicates is not \"ignore\" or null@.
predicatesOf :: Value -> Either Text Predicates
predicatesOf req = case member "predicates" req of
  Nothing -> Right RejectPredicates
  Just Null -> Right RejectPredicates
  Just (String "ignore") -> Right IgnorePredicates
  Just _ -> Left "predicates is not \"ignore\" or null"

-- | A diagnostic as JSON,
-- @{\"severity\": SEVERITY, \"line\": N, \"column\": N, \"message\": TEXT}@,
-- given the imports of the grammar and the severity (@error@ or
-- @warning@). One in a library has the path of its import as @file@ (ADR
-- 0092).
diagnostic :: [Located FilePath] -> Text -> Diagnostic -> Value
diagnostic = diagnosticAt "Grammar.hpeg"

-- | Like 'diagnostic', with the root file name used for embedded positions.
diagnosticAt :: FilePath -> [Located FilePath] -> Text -> Diagnostic -> Value
diagnosticAt source imports severity d =
  object ([("severity", String severity), ("line", int l), ("column", int c), ("message", String m)] ++ file)
  where
    Loc f l c = diagLoc d
    m = messageText (T.pack . diagnosticFile source imports) d
    file = case drop (f - 1) imports of
      Located _ p : _ | f > 0 -> [("file", String (T.pack p))]
      _ -> []

dropBom :: Text -> Text
dropBom t = fromMaybe t (T.stripPrefix "\xFEFF" t)
