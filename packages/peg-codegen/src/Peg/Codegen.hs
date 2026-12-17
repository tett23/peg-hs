{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Generate a Haskell module from a grammar.
--
-- The generator is a pure function from a grammar to the text of a module
-- (ADR 0002); 'generateFromSource' and 'generate' are its entry points, and
-- @peg-hs gen@ calls them. The generated module depends only on the
-- @peg-runtime@ package. Its public interface is described in ADR 0014.
-- For a start rule @Expr@ of type @T@ it exports:
--
-- * @parse :: Text -> Either ParseError T@ for the start rule, and
--   @parseName@ for each rule @Name@ in @%entry@;
-- * with labels (ADR 0021), @parseRecover :: Text -> (Maybe T, [SyntaxError])@
--   and its @%entry@ variants;
-- * with @%syntax@ (ADR 0019), @parseSyntax@ and, with labels,
--   @parseSyntaxRecover@, which return a @SyntaxNode@, together with the
--   syntax kinds, typed wrappers and accessors described in
--   @Peg.Runtime.Syntax@;
-- * the names listed by @%export@.
--
-- 'optExports' narrows the first three kinds of names to those given, as
-- @peg-hs gen --export NAME@ does (ADR 0061). The names of @%export@ are
-- always exported. The module then has only the declarations that the
-- names exported refer to, so that it compiles without warnings under
-- @-Wall@: the rules that no exported entry point reaches, their fields in
-- the memo tables, and the syntax kinds, wrappers and accessors that are
-- not exported or used are left out.
--
-- With @%env@, every entry point first takes the environment. The types
-- @ParseError@ and @SyntaxError@ come from the @Peg.Runtime@ module of
-- @peg-runtime@, and @SyntaxNode@ from @Peg.Runtime.Syntax@.
--
-- The grammar is checked before generating (see 'generate'), but the
-- warnings about labels are not computed here; call
-- @Peg.Grammar.Labels.labelWarnings@ for them, as @peg-hs gen@ does.
module Peg.Codegen
  ( Options (..)
  , defaultOptions
  , generate
  , generateFromSource
    -- * The steps of @peg-hs gen@
  , Generation (..)
  , generateWithWarnings
  , renderWarning
  , runtimeVersions
  ) where

import Data.Char (toLower, toUpper)
import Data.List (intersperse)
import qualified Data.Map.Strict as M
import Data.Maybe (isJust, isNothing, listToMaybe)
import Numeric.Natural (Natural)
import Data.Set (Set)
import qualified Data.Set as S
import Data.Text (Text)
import qualified Data.Text as T
import Peg.Grammar
import Peg.Grammar.Assemble (isModuleName)
import Peg.Grammar.Check
import Peg.Grammar.Labels (labelWarnings, stripLabelsAs)
import Peg.Grammar.Types (Classification (..), Constructor (..), DataType (..), RuleType (..), ValueType (..), defaultDeriving, fieldItems, typeAtom, typeCode)
import Peg.Grammar.Import (resolveImports)
import Peg.Grammar.JsonShape (Shape (..), Shapes (..), shapes)
import Peg.Grammar.Parser (parseGrammar)
import Peg.Grammar.Templates (expandTemplates, templateNotes)

-- | Options for generation.
data Options = Options
  { optSourceName :: FilePath
  -- ^ The grammar file name written into @LINE@ pragmas. Use the path as
  -- given on the command line, so that the output does not depend on the
  -- directory layout of the machine.
  , optOutputName :: FilePath
  -- ^ The name of the generated file, used to point @LINE@ pragmas back at
  -- the generated code after each fragment of user code.
  , optDebugEntry :: Bool
  -- ^ Also export @peg'parseWith@, which takes a runtime configuration and
  -- returns statistics, and its variants for the syntax tree and recovery
  -- (@peg'parseSyntaxWith@, @peg'parseRecoverWith@,
  -- @peg'parseSyntaxRecoverWith@) when the grammar has them. Only meant for
  -- testing the generator (@peg-hs gen --debug-entry@).
  , optExports :: Maybe [Text]
  -- ^ The names to export of those the generator defines: the entry points
  -- (@parse@, @parseName@, @parseSyntax@, @parseRecover@,
  -- @parseSyntaxRecover@ and their @%entry@ variants) and the names of
  -- @%syntax@ (@nameOfSyntaxKind@, @isTriviaSyntaxKind@, the syntax kinds,
  -- the wrapper types, named without @(..)@, their casts and accessors).
  -- The order and repetitions of the names do not matter. A name that the
  -- generator does not define is an error of 'generate'. The names of
  -- @%export@ and the debugging entry points of 'optDebugEntry' are always
  -- exported, and the code of the grammar is always generated: if it refers
  -- to a declaration that is left out, GHC reports the name as not in
  -- scope, and the name must be exported. 'Nothing', the default, exports
  -- every name (ADR 0061).
  , optRecoverEntries :: Bool
  -- ^ Also generate the recovering entry points (@parseRecover@,
  -- @parseSyntaxRecover@ with @%syntax@, and their @%entry@ variants) when
  -- the grammar has no labels. Its recovery makes the failure of the rule
  -- and the input left over syntax errors, as with labels that have no
  -- recovery rule (ADR 0021). @peg-hs parse --format json@ builds its
  -- parser with it (ADR 0105); @peg-hs gen@ does not.
  , optJsonValues :: Bool
  -- ^ Also generate and export the JSON of the values (ADR 0105):
  -- @peg'jsonValue@ for the start rule and @peg'jsonValueName@ for each
  -- rule @Name@ in @%entry@, of type @T -> Peg.Runtime.Json.Json@ for the
  -- type @T@ of the rule, and @peg'jsonType'Expr@ for each generated type
  -- @Expr@ (ADR 0075). The shapes are those of "Peg.Grammar.JsonShape":
  -- the values that only Haskell computes are @null@. @peg-hs parse
  -- --format json@ builds its parser with it; @peg-hs gen@ does not.
  }
  deriving (Eq, Show)

-- | Options for a grammar named @Grammar.hpeg@ generated into @Grammar.hs@,
-- without the debugging entry points, exporting every name. Override the file names with record
-- update syntax. The entry points of @peg-hs parse --format json@ are
-- off.
defaultOptions :: Options
defaultOptions = Options "Grammar.hpeg" "Grammar.hs" False Nothing False False

-- | Parse, check and generate: 'Peg.Grammar.Parser.parseGrammar' followed
-- by 'generate'. The diagnostics are errors, located in the grammar.
--
-- @
-- import qualified Data.Text.IO as TIO
-- import Peg.Codegen
-- import Peg.Grammar (renderDiagnostic)
--
-- main :: IO ()
-- main = do
--   src <- TIO.readFile \"grammar\/Calc.hpeg\"
--   let opts = defaultOptions {optSourceName = \"grammar\/Calc.hpeg\", optOutputName = \"src\/Calc.hs\"}
--   case generateFromSource opts src of
--     Left diags -> mapM_ (TIO.putStrLn . renderDiagnostic \"grammar\/Calc.hpeg\" []) diags
--     Right code -> TIO.writeFile \"src\/Calc.hs\" code
-- @
--
-- The name of the generated module is the one given by @%module@ in the
-- grammar; 'optOutputName' is only written into @LINE@ pragmas. The
-- grammar imports no library: an @%import@ is an error
-- @cannot import lex\/Ident.hpeg: no such file@. Give the libraries to
-- 'generateWithWarnings' (ADR 0092).
generateFromSource :: Options -> Text -> Either [Diagnostic] Text
generateFromSource opts src = parseGrammar src >>= \g -> resolveImports g [] >>= generate opts

-- | Check a grammar and generate its module. Templates are expanded first
-- ('Peg.Grammar.Templates.expandTemplates', ADR 0031), then the grammar
-- is checked by 'Peg.Grammar.Check.check'; errors inside a template name
-- the call that expanded it ('Peg.Grammar.Templates.templateNotes'). The
-- grammar may be given before or after the expansion of templates.
--
-- With 'optExports', every name given must be one that the generator
-- defines for the grammar; each one that is not is an error at line 1,
-- column 1, in the order given:
-- @the generator does not define NAME@ (ADR 0061).
--
-- The file names of 'optSourceName' and 'optOutputName' are written into
-- the module, so a name with a control character (U+0000 to U+001F, and
-- U+007F), which could end the comment of the first line, is an error at
-- line 1, column 1: @the file name contains a control character@
-- (ADR 0080).
generate :: Options -> Grammar -> Either [Diagnostic] Text
generate opts g0 = do
  if any (any isControlChar) [optSourceName opts, optOutputName opts]
    then Left [Diagnostic (Loc 0 1 1) "the file name contains a control character"]
    else pure ()
  if isModuleName (unLoc (grammarModule g0))
    then pure ()
    else Left [Diagnostic (Loc 0 1 1) ("the generated module name is invalid: " <> unLoc (grammarModule g0))]
  g <- either (Left . templateNotes g0) Right (expandTemplates g0)
  analysis <- either (Left . templateNotes g0) Right (check g)
  case undefinedExports opts g analysis of
    [] ->
      let unmarked = render opts g analysis ""
          marker = freshRestoreMarker (S.fromList (filter (T.isPrefixOf "{-# PEG'RESTORE_") (T.lines unmarked)))
       in Right (finalize opts marker (render opts g analysis marker))
    missing -> Left [Diagnostic (Loc 0 1 1) ("the generator does not define " <> n) | n <- missing]

-- | What 'generateWithWarnings' makes of a grammar that parses and passes
-- the checks.
data Generation = Generation
  { generationGrammar :: Grammar
  -- ^ The grammar that is generated: the grammar with its templates
  -- expanded, or without its labels when they are stripped. Its
  -- 'grammarModule' is the name of the generated module.
  , generationWarnings :: [Diagnostic]
  -- ^ The warnings about labels ('Peg.Grammar.Labels.labelWarnings'), in
  -- the grammar as written. There are none when the labels are stripped.
  , generationModule :: Either [Diagnostic] Text
  -- ^ The text of the module, or the errors of 'generate'. It is not
  -- computed until it is used, so a caller that stops at the warnings does
  -- not pay for the generation.
  }

-- | The steps of @peg-hs gen@ without reading and writing files (ADR 0085):
-- parse the grammar, put the rules of the libraries it imports into it
-- ('Peg.Grammar.Import.resolveImports', ADR 0092), expand its templates,
-- check it, collect the warnings about labels, and generate the module
-- with 'generate'. @peg-hs gen@ and the setup hooks of peg-hooks both call
-- it.
--
-- The second argument strips the labels of the grammar and names the module
-- of the result, as @peg-hs gen --strip-labels MODULE@ does
-- ('Peg.Grammar.Labels.stripLabelsAs'); 'Nothing' keeps them. The third
-- has the texts of the libraries by the paths of their @%import@s
-- ('Peg.Grammar.Import.Files.readImports'), and the fourth is the grammar.
--
-- 'Left' has the errors of parsing and checking, located in the grammar
-- or in a library ('locFile'); inside a template, they name the call that
-- expanded it ('Peg.Grammar.Templates.templateNotes'). The errors of the
-- generation itself are in 'generationModule'. Render them with the
-- @%import@s of the grammar ('grammarImports'), which the grammar of
-- 'generationGrammar' keeps.
--
-- @
-- case generateWithWarnings opts Nothing libraries src of
--   Left errors -> mapM_ (TIO.hPutStrLn stderr . renderDiagnostic file imports) errors
--   Right gen -> do
--     mapM_ (TIO.hPutStrLn stderr . renderWarning file imports) (generationWarnings gen)
--     either (mapM_ (TIO.hPutStrLn stderr . renderDiagnostic file imports)) (TIO.writeFile out) (generationModule gen)
-- @
generateWithWarnings :: Options -> Maybe Text -> [(FilePath, Text)] -> Text -> Either [Diagnostic] Generation
generateWithWarnings opts strip libraries src = do
  g0 <- parseGrammar src >>= \g -> resolveImports g libraries
  g <- either (Left . templateNotes g0) Right (expandTemplates g0 >>= \g -> g <$ check g)
  let target = maybe g (`stripLabelsAs` g) strip
      warnings = maybe (templateNotes g0 (labelWarnings g)) (const []) strip
  pure (Generation target warnings (generate opts target))

-- | Like 'renderDiagnostic', for a warning:
-- @file:line:column: warning: message@ (ADR 0037).
renderWarning :: FilePath -> [Located FilePath] -> Diagnostic -> Text
renderWarning file imports d =
  name f <> ":" <> showT l <> ":" <> showT c <> ": warning: " <> messageText name d
  where
    Loc f l c = diagLoc d
    name = T.pack . diagnosticFile file imports

-- The control characters of ADR 0080.
isControlChar :: Char -> Bool
isControlChar c = c < '\x20' || c == '\x7F'

-- Labels written anywhere in the grammar (ADR 0021).
grammarLabels :: Grammar -> [Text]
grammarLabels g = [name | r <- grammarRules g, a <- ruleAlts r, name <- concatMap (exprLabels . itemExpr) (altItems a)]

-- Fragments of user code ----------------------------------------------------

-- The first render has empty generated placeholders and includes every user
-- line. A set lookup keeps the search bounded by the number of candidate
-- lines in that render.
freshRestoreMarker :: Set Text -> Text
freshRestoreMarker occupied = choose 0
  where
    choose :: Int -> Text
    choose n =
      let marker = "{-# PEG'RESTORE_" <> T.replicate n "x" <> " #-}"
       in if S.member marker occupied then choose (n + 1) else marker

-- Place a fragment of user code so that GHC reports its errors at the
-- fragment's line and column in the grammar file. The pragmas must not
-- start a line that the layout rule would see, so COLUMN shares the line
-- with the fragment and the code after it is indented.
--
-- The first argument gives the path of the file of the fragment from its
-- 'locFile' ('envSources').
fragment :: (Int -> FilePath) -> Text -> Located Text -> Text
fragment sources marker (Located (Loc f l c) t) =
  T.concat
    [ "\n{-# LINE "
    , showT l
    , " "
    , T.pack (show (sources f))
    , " #-}\n {-# COLUMN "
    , showT c
    , " #-}"
    , t
    , "\n"
    , marker
    , "\n    "
    ]

-- Replace each restore marker by a LINE pragma that points at the next line
-- of the generated file.
finalize :: Options -> Text -> Text -> Text
finalize opts marker t = T.unlines (zipWith fix [1 :: Int ..] (T.lines t))
  where
    fix n line
      | line == marker = "{-# LINE " <> showT (n + 1) <> " " <> T.pack (show (optOutputName opts)) <> " #-}"
      | otherwise = line

showT :: Show a => a -> Text
showT = T.pack . show

hsString :: Text -> Text
hsString = T.pack . show . T.unpack

-- Module ------------------------------------------------------------------------

data Env = Env
  { envOpts :: Options
  , envGrammar :: Grammar
  , envAnalysis :: Analysis
  , envRules :: M.Map Text Rule
  , envSyntax :: Bool
  -- ^ @%syntax@: every parser also returns syntax tree children (ADR 0019).
  , envMarker :: Text
  , envRepetitions :: [(Repetition, Text)]
  -- ^ The repetitions of the rule being generated, in the order of their
  -- numbers, each with the expression of its slot (ADR 0122).
  }

fragmentEnv :: Env -> Located Text -> Text
fragmentEnv env = fragment (envSources env) (envMarker env)

-- The path of the file of each location ('locFile') in the LINE pragmas:
-- the grammar as 'optSourceName' names it, or a library that it imports
-- (ADR 0092).
envSources :: Env -> Int -> FilePath
envSources env = diagnosticFile (optSourceName (envOpts env)) (grammarImports (envGrammar env))

-- | The versions of peg-runtime that generated modules need, as a range of
-- Cabal, which the header of every generated module names (ADR 0046).
-- Generated modules use "Peg.Runtime.Internal", whose changes are major
-- changes of peg-runtime under the PVP: the range goes up when the
-- generator needs such a change.
runtimeVersions :: Text
runtimeVersions = "peg-runtime >=0.1 && <0.2"

render :: Options -> Grammar -> Analysis -> Text -> Text
render opts g an marker =
  T.intercalate
    "\n"
    ( [ "-- This module was generated by peg-hs from " <> T.pack (optSourceName opts) <> ". Do not edit it by hand."
      , "-- It needs " <> runtimeVersions <> "."
      ]
        ++ ["{-# LANGUAGE " <> unLoc x <> " #-}" | x <- grammarLanguages g]
        ++ ["{-# OPTIONS_GHC -Wno-unused-imports -Wno-unused-top-binds #-}" | pruned]
        ++ [ "module " <> unLoc (grammarModule g)
      , "  ( " <> T.intercalate "\n  , " exports
      , "  ) where"
      , ""
      ]
        ++ ["import qualified Prelude as PegPrelude" | usesPegPrelude]
        ++ [ "import qualified Peg.Runtime.Internal as PegRt"
           ]
        ++ ["import qualified Peg.Runtime.Json as PegJson" | optJsonValues opts]
        ++ ["import Prelude" | not (importsPrelude g)]
        ++ [""]
        ++ map verbatimBlock (grammarVerbatim g)
        ++ decls
    )
  where
    env = Env opts g an (M.fromList [(ruleName r, r) | r <- grammarRules g]) syntax marker []
    src = envSources env
    syntax = isJust (grammarSyntax g)
    start = analysisStart an
    entries = entryPoints g an
    -- The declarations that are generated (ADR 0061): all of them without
    -- 'optExports'.
    kept = keptDecls opts g an
    keep name = maybe True (S.member name) kept
    -- Declarations are left out: the code of the grammar that only their
    -- actions used, and the import of Prelude for that code, may then be
    -- unused, and the generator, which does not read Haskell, cannot tell
    -- (ADR 0062).
    pruned = case kept of
      Nothing -> False
      Just names -> Just names /= keptDecls opts {optExports = Just (map selectable (generatedNames g an))} g an
    decls =
      dataDecls
        ++ entryDecls
        ++ syntaxEntryDecls
        ++ recoverEntryDecls
        ++ debugDecls
        ++ syntaxDecls env keep
        ++ (if keep "peg'config" then [configDecl] else [])
        ++ (if keep "peg'newStore" then [storeDecl, newStoreDecl] else [])
        ++ [ruleDecl env r | r <- grammarRules g, keep (ruleVar (ruleName r))]
        ++ jsonDecls
    -- Without the entry points and rules, the declarations may not use the
    -- qualified Prelude, whose import would then be redundant.
    usesPegPrelude = isNothing kept || any ("PegPrelude." `T.isInfixOf`) decls
    exports =
      [x | x <- generatedNames g an, maybe True (elem (selectable x)) (optExports opts)]
        ++ [dataName d <> "(..)" | d <- classDataTypes (analysisTypes an), S.member (dataName d) exportedTypes]
        ++ map unLoc (grammarExports g)
        ++ debugNames opts g
        ++ ["parseRecover" <> maybe "" id k | optRecoverEntries opts, not (isRecovering g), (k, _) <- entries]
        ++ ["parseSyntaxRecover" <> maybe "" id k | optRecoverEntries opts, not (isRecovering g), syntax, (k, _) <- entries]
        ++ jsonNames
    recovering = isRecovering g || optRecoverEntries opts
    -- The JSON of the values (ADR 0105).
    shapesOf = shapes g (analysisTypes an)
    jsonNames
      | optJsonValues opts = ["peg'jsonValue" <> maybe "" id k | (k, _) <- entries] ++ [jsonTypeName d | d <- dataTypes, S.member (dataName d) declaredTypes]
      | otherwise = []
    jsonDecls
      | optJsonValues opts =
          concat
            [ [ "-- | The value of the rule @" <> n <> "@ as JSON."
              , "peg'jsonValue" <> maybe "" id k <> " :: (" <> resultType n <> ") -> PegJson.Json"
              , "peg'jsonValue" <> maybe "" id k <> " = " <> shapeCode (ruleShape shapesOf n)
              , ""
              ]
            | (k, n) <- entries
            ]
            ++ [jsonTypeDecl d | d <- dataTypes, S.member (dataName d) declaredTypes]
      | otherwise = []
    -- The JSON of a generated type: each constructor with the JSON of its
    -- fields, by the shapes of the elements of its alternative.
    jsonTypeDecl d =
      T.intercalate "\n" $
        [ "-- | The value of the type @" <> dataName d <> "@ as JSON."
        , jsonTypeName d <> " :: " <> dataName d <> " -> PegJson.Json"
        , jsonTypeName d <> " peg'x = case peg'x of"
        ]
          ++ [ "  " <> T.unwords (conName c : vars) <> " -> PegJson.constructorJson " <> hsString (dataName d) <> " " <> hsString (conName c) <> " [" <> T.intercalate ", " [shapeCode sh <> " " <> v | (sh, v) <- zip fieldShapes vars] <> "]"
             | c <- dataConstructors d
             , let fieldShapes = [exprShape shapesOf (itemExpr i) | a <- maybe [] ruleAlts (M.lookup (dataRule d) (envRules env)), altLoc a == conAltLoc c, i <- fieldItems (analysisUnit an) (altItems a)]
                   vars = ["peg'f" <> showT k | k <- [0 .. length (conFields c) - 1]]
             ]
          ++ [""]
    -- The generated types (ADR 0075): those that the generated rules use,
    -- and of them, those reachable from the types of the entry points
    -- exported.
    dataTypes = classDataTypes (analysisTypes an)
    declaredTypes = typesFrom an [ruleName r | r <- grammarRules g, keep (ruleVar (ruleName r))]
    exportedTypes = case optExports opts of
      Nothing -> S.fromList (map dataName dataTypes)
      Just names -> typesFrom an [n | (k, n) <- entries, any (`elem` names) (entryNamesOf k)]
    entryNamesOf k = [entryName k, "parseSyntax" <> maybe "" id k, "parseRecover" <> maybe "" id k, "parseSyntaxRecover" <> maybe "" id k]
    dataDecls = [dataDecl d | d <- dataTypes, S.member (dataName d) declaredTypes]
    -- In syntax mode a rule returns its value with its tree children.
    valueOf = if syntax then "PegPrelude.fmap PegPrelude.fst " else ""
    wrapValue e = if syntax then valueOf <> "(" <> e <> ")" else e
    hasEnv = isJust (grammarEnv g)
    noTraditionalRecordSyntax =
      any (elem "NoTraditionalRecordSyntax" . map T.strip . T.splitOn "," . unLoc) (grammarLanguages g)
    debugConfig
      | noTraditionalRecordSyntax = "(peg'withTabstop (PegRt.cfgTabstop peg'config) peg'cfg)"
      | otherwise = "peg'cfg {PegRt.cfgTabstop = PegRt.cfgTabstop peg'config}"
    -- When the generator restores the implicit Prelude import, it also uses
    -- it, so that the import is never reported as redundant.
    fstName = if importsPrelude g then "PegPrelude.fst" else "Prelude.fst"
    envType = maybe "()" (fragment src marker) (grammarEnv g)
    resultType n = maybe "()" (ruleTypeFragment env) (M.lookup n (envRules env))
    verbatimBlock (Located (Loc _ l _) t) =
      T.concat ["{-# LINE ", showT l, " ", T.pack (show (optSourceName opts)), " #-}\n", t, "\n", marker, "\n"]
    envArg = if hasEnv then " peg'env" else ""
    envParamType = if hasEnv then "(" <> envType <> ") -> " else ""
    entryDecls =
      concat
        [ [ "-- | Parse the whole input with the rule @" <> n <> "@."
          , entryName k <> " :: " <> envParamType <> "PegRt.Text -> PegPrelude.Either PegRt.ParseError (" <> resultType n <> ")"
          , entryName k <> envArg <> " peg'input ="
          , "  " <> wrapValue (fstName <> " (PegRt.runParser peg'config (peg'newStore" <> envArg <> ") " <> ruleVar n <> " peg'input)")
          , ""
          ]
        | (k, n) <- entries
        , keep (entryName k)
        ]
    syntaxEntryDecls
      | syntax =
          concat
            [ [ "-- | Parse the whole input with the rule @" <> n <> "@ and return its lossless syntax tree."
              , "parseSyntax" <> maybe "" id k <> " :: " <> envParamType <> "PegRt.Text -> PegPrelude.Either PegRt.ParseError PegRt.SyntaxNode"
              , "parseSyntax" <> maybe "" id k <> envArg <> " peg'input ="
              , "  PegPrelude.fmap (\\peg'r -> PegRt.syntaxRoot peg'input " <> kindVar n <> " (PegPrelude.snd peg'r)) (" <> fstName <> " (PegRt.runParser peg'config (peg'newStore" <> envArg <> ") " <> ruleVar n <> " peg'input))"
              , ""
              ]
            | (k, n) <- entries
            , keep ("parseSyntax" <> maybe "" id k)
            ]
      | otherwise = []
    recoverEntryDecls
      | recovering =
          concat
            [ ( if keep ("parseRecover" <> maybe "" id k)
                  then
                    [ "-- | Parse the whole input with the rule @" <> n <> "@, recovering from labelled failures."
                    , "-- The value is 'PegPrelude.Nothing' only if the rule could not be recovered."
                    , "parseRecover" <> maybe "" id k <> " :: " <> envParamType <> "PegRt.Text -> (PegPrelude.Maybe (" <> resultType n <> "), [PegRt.SyntaxError])"
                    , "parseRecover" <> maybe "" id k <> envArg <> " peg'input ="
                    , "  let (peg'v, peg'e, _) = PegRt.runParserRecover peg'config (peg'newStore" <> envArg <> ") " <> ruleVar n <> " peg'input"
                    , "   in (" <> valueOf <> "peg'v, peg'e)"
                    , ""
                    ]
                  else []
              )
                ++ ( if syntax && keep ("parseSyntaxRecover" <> maybe "" id k)
                       then
                         [ "-- | The lossless syntax tree of the whole input, recovering from labelled failures."
                         , "-- Always returns a tree; unrecovered input becomes error nodes."
                         , "parseSyntaxRecover" <> maybe "" id k <> " :: " <> envParamType <> "PegRt.Text -> (PegRt.SyntaxNode, [PegRt.SyntaxError])"
                         , "parseSyntaxRecover" <> maybe "" id k <> envArg <> " peg'input ="
                         , "  let (peg'n, peg'e, _) = PegRt.runSyntaxRecover peg'config (peg'newStore" <> envArg <> ") " <> ruleVar n <> " " <> kindVar n <> " peg'input"
                         , "   in (peg'n, peg'e)"
                         , ""
                         ]
                       else []
                   )
            | (k, n) <- entries
            ]
            ++ ( if optDebugEntry opts
                   then
                     [ "-- | Like 'peg'parseWith', recovering. Only meant for testing the generator."
                     , "peg'parseRecoverWith :: PegRt.Config -> " <> envParamType <> "PegRt.Text -> (PegPrelude.Maybe (" <> resultType start <> "), [PegRt.SyntaxError], PegRt.Stats)"
                     , "peg'parseRecoverWith peg'cfg" <> envArg <> " peg'input ="
                     , "  let (peg'v, peg'e, peg's) = PegRt.runParserRecover " <> debugConfig <> " (peg'newStore" <> envArg <> ") " <> ruleVar start <> " peg'input"
                     , "   in (" <> valueOf <> "peg'v, peg'e, peg's)"
                     , ""
                     ]
                       ++ ( if syntax
                              then
                                [ "-- | Like 'peg'parseSyntaxWith', recovering. Only meant for testing the generator."
                                , "peg'parseSyntaxRecoverWith :: PegRt.Config -> " <> envParamType <> "PegRt.Text -> (PegRt.SyntaxNode, [PegRt.SyntaxError], PegRt.Stats)"
                                , "peg'parseSyntaxRecoverWith peg'cfg" <> envArg <> " peg'input ="
                                , "  PegRt.runSyntaxRecover " <> debugConfig <> " (peg'newStore" <> envArg <> ") " <> ruleVar start <> " " <> kindVar start <> " peg'input"
                                , ""
                                ]
                              else []
                          )
                   else []
               )
      | otherwise = []
    debugDecls
      | optDebugEntry opts =
          [ "-- | Run the start rule with a runtime configuration and return statistics."
          , "-- Only meant for testing the generator."
          , "peg'parseWith :: PegRt.Config -> " <> envParamType <> "PegRt.Text -> (PegPrelude.Either PegRt.ParseError (" <> resultType start <> "), PegRt.Stats)"
          , "peg'parseWith peg'cfg" <> envArg <> " peg'input ="
          ]
            ++ ( if syntax
                   then
                     [ "  let (peg'r, peg's) = PegRt.runParser " <> debugConfig <> " (peg'newStore" <> envArg <> ") " <> ruleVar start <> " peg'input"
                     , "   in (" <> valueOf <> "peg'r, peg's)"
                     ]
                   else ["  PegRt.runParser " <> debugConfig <> " (peg'newStore" <> envArg <> ") " <> ruleVar start <> " peg'input"]
               )
            ++ [""]
            ++ ( if syntax
                   then
                     [ "-- | Like 'peg'parseWith', for the syntax tree. Only meant for testing the generator."
                     , "peg'parseSyntaxWith :: PegRt.Config -> " <> envParamType <> "PegRt.Text -> (PegPrelude.Either PegRt.ParseError PegRt.SyntaxNode, PegRt.Stats)"
                     , "peg'parseSyntaxWith peg'cfg" <> envArg <> " peg'input ="
                     , "  let (peg'r, peg's) = PegRt.runParser " <> debugConfig <> " (peg'newStore" <> envArg <> ") " <> ruleVar start <> " peg'input"
                     , "   in (PegPrelude.fmap (\\peg'x -> PegRt.syntaxRoot peg'input " <> kindVar start <> " (PegPrelude.snd peg'x)) peg'r, peg's)"
                     , ""
                     ]
                   else []
               )
      | otherwise = []
    configDecl =
      T.intercalate
        "\n"
        ( [ "peg'config :: PegRt.Config"
          , "peg'config = "
              <> ( if noTraditionalRecordSyntax
                     then maybe "PegRt.defaultConfig" (\t -> "peg'withTabstop " <> showT (unLoc t) <> " PegRt.defaultConfig") (grammarTabstop g)
                     else "PegRt.defaultConfig" <> maybe "" (\t -> " {PegRt.cfgTabstop = " <> showT (unLoc t) <> "}") (grammarTabstop g)
                 )
          , ""
          ]
            ++ ( if noTraditionalRecordSyntax && (isJust (grammarTabstop g) || optDebugEntry opts)
                   then [ "peg'withTabstop :: PegPrelude.Int -> PegRt.Config -> PegRt.Config"
                        , "peg'withTabstop peg'tabstop peg'cfg ="
                        , "  PegRt.Config (PegRt.cfgMemo peg'cfg) (PegRt.cfgDiscard peg'cfg)"
                        , "    (PegRt.cfgDiscardAll peg'cfg) (PegRt.cfgCount peg'cfg)"
                        , "    peg'tabstop (PegRt.cfgRecover peg'cfg)"
                        , ""
                        ]
                   else []
               )
        )
    memoised = [r | r <- grammarRules g, ruleMemoisation g an r /= NotMemoised, keep (ruleVar (ruleName r))]
    -- The table of each rule memoised, followed by those of its
    -- repetitions memoised (ADR 0122).
    storeTables = concat [(memoVar r, tableType r, newTable r) : [(repVar r k, repTableType r, newRepTable r) | k <- memoisedRepetitions g an r] | r <- memoised]
    storeFields =
      [("peg'env", "(" <> envType <> ")") | hasEnv]
        ++ [(name, ty) | (name, ty, _) <- storeTables]
    tableType r = case ruleParams r of
      [] -> "PegRt.Table peg's " <> resultTypeText env r
      ps -> "PegRt.ArgTable peg's (" <> keyType ps <> ") " <> resultTypeText env r
    repTableType r = case ruleParams r of
      [] -> "PegRt.RepTable peg's"
      ps -> "PegRt.RepArgTable peg's (" <> keyType ps <> ")"
    keyType [p] = keyParamType p
    keyType ps = T.intercalate ", " ["(" <> keyParamType p <> ")" | p <- ps]
    keyParamType p
      | paramName p == "_" = "()"
      | otherwise = fragment src marker (paramType p)
    storeDecl
      | null storeFields = "data Peg'Store peg's = Peg'Store\n"
      | not noTraditionalRecordSyntax =
          T.intercalate
            "\n"
            [ "data Peg'Store peg's = Peg'Store"
            , "  { " <> T.intercalate "\n  , " [name <> " :: " <> ty | (name, ty) <- storeFields]
            , "  }"
            , ""
            ]
      | otherwise =
          T.intercalate "\n" $
            ["data Peg'Store peg's = Peg'Store " <> T.unwords (map (\(_, ty) -> "(" <> ty <> ")") storeFields), ""]
              ++ concat
                [ [name <> " :: Peg'Store peg's -> " <> ty
                  , name <> " (Peg'Store " <> T.unwords [if j == i then "peg'field" else "_" | j <- [0 .. length storeFields - 1]] <> ") = peg'field"
                  , ""
                  ]
                | (i, (name, ty)) <- zip [0 :: Int ..] storeFields
                ]
    newStoreDecl =
      T.intercalate
        "\n"
        [ "peg'newStore :: " <> envParamType <> "PegRt.ST peg's (Peg'Store peg's)"
        , "peg'newStore" <> envArg <> " ="
        , if null memoised
            then "  PegPrelude.pure (Peg'Store" <> envArg <> ")"
            else
              "  Peg'Store" <> envArg
                <> T.concat (zipWith (<>) (" PegPrelude.<$> " : repeat " PegPrelude.<*> ") [new | (_, _, new) <- storeTables])
        , ""
        ]
    newTable r = if null (ruleParams r) then "PegRt.newTable" else "PegRt.newArgTable"
    newRepTable r = if null (ruleParams r) then "PegRt.newRepTable" else "PegRt.newRepArgTable"

-- Generated types (ADR 0075) ---------------------------------------------------

-- The declaration of a generated type, with a constructor on each line.
dataDecl :: DataType -> Text
dataDecl d =
  T.intercalate "\n" $
    ["-- | The value of the rule @" <> dataRule d <> "@."]
      ++ ( case dataConstructors d of
             [c] | [_] <- conFields c -> [keyword "newtype" <> " = " <> con c]
             cs -> keyword "data" : zipWith (\k c -> "  " <> k <> " " <> con c) ("=" : repeat "|") cs
         )
      ++ ["  deriving (" <> T.intercalate ", " (map derived (dataDeriving d)) <> ")" | not (null (dataDeriving d))]
      ++ [""]
  where
    keyword k = k <> " " <> dataName d
    con c = T.unwords (conName c : map (typeAtom . typeCode) (conFields c))
    -- The default classes are those of the qualified Prelude; the classes
    -- of %deriving are written as given.
    derived c = if dataDeriving d == defaultDeriving then "PegPrelude." <> c else c

-- The name of the JSON of a generated type (ADR 0105).
jsonTypeName :: DataType -> Text
jsonTypeName d = "peg'jsonType'" <> dataName d

-- The code of a function from a value of a shape to its JSON (ADR 0105).
shapeCode :: Shape -> Text
shapeCode = \case
  ShapeNull -> "PegJson.nullJson"
  ShapeText -> "PegJson.JString"
  ShapeList s -> "(PegJson.arrayJson " <> shapeCode s <> ")"
  ShapeMaybe s -> "(PegJson.maybeJson " <> shapeCode s <> ")"
  ShapeData t -> "peg'jsonType'" <> t

-- The generated types that the types of the given rules refer to.
typesFrom :: Analysis -> [Text] -> Set Text
typesFrom an = go S.empty . concatMap ruleTypes
  where
    cls = analysisTypes an
    byName = M.fromList [(dataName d, d) | d <- classDataTypes cls]
    ruleTypes n = case M.lookup n (classRules cls) of
      Just (Inferred t) -> named t
      Just (Generated d) -> [dataName d]
      _ -> []
    named = \case
      TList t -> named t
      TMaybe t -> named t
      TNamed t -> [t | M.member t byName]
      TText -> []
    go seen [] = seen
    go seen (t : ts)
      | S.member t seen = go seen ts
      | otherwise = go (S.insert t seen) (maybe [] (concatMap named . concatMap conFields . dataConstructors) (M.lookup t byName) ++ ts)

-- Selecting the exports (ADR 0061) -------------------------------------------

-- The entry points: the start rule, then the rules of @%entry@.
entryPoints :: Grammar -> Analysis -> [(Maybe Text, Text)]
entryPoints g an = (Nothing, analysisStart an) : [(Just (unLoc e), unLoc e) | e <- grammarEntries g]

entryName :: Maybe Text -> Text
entryName = ("parse" <>) . maybe "" id

isRecovering :: Grammar -> Bool
isRecovering = not . null . grammarLabels

-- The public names that the generator defines, as the export list writes
-- them, in its order: the entry points, then the names of @%syntax@.
generatedNames :: Grammar -> Analysis -> [Text]
generatedNames g an =
  [entryName k | (k, _) <- entries]
    ++ ["parseSyntax" <> maybe "" id k | syntax, (k, _) <- entries]
    ++ ["parseRecover" <> maybe "" id k | recovering, (k, _) <- entries]
    ++ ["parseSyntaxRecover" <> maybe "" id k | recovering, syntax, (k, _) <- entries]
    ++ syntaxExports g
  where
    entries = entryPoints g an
    syntax = isJust (grammarSyntax g)
    recovering = isRecovering g

-- The entry points of @--debug-entry@, which are always exported with it.
debugNames :: Options -> Grammar -> [Text]
debugNames opts g =
  ["peg'parseWith" | optDebugEntry opts]
    ++ ["peg'parseSyntaxWith" | optDebugEntry opts, syntax]
    ++ ["peg'parseRecoverWith" | optDebugEntry opts, recovering]
    ++ ["peg'parseSyntaxRecoverWith" | optDebugEntry opts, recovering, syntax]
  where
    syntax = isJust (grammarSyntax g)
    recovering = isRecovering g

-- The name by which a public name is selected: a type without @(..)@.
selectable :: Text -> Text
selectable x = maybe x id (T.stripSuffix "(..)" x)

-- The names of 'optExports' that the generator does not define, each once,
-- in the order given.
undefinedExports :: Options -> Grammar -> Analysis -> [Text]
undefinedExports opts g an = case optExports opts of
  Nothing -> []
  Just names -> nubOrd [n | n <- names, not (S.member n defined)]
  where
    defined = S.fromList (map selectable (generatedNames g an))
    nubOrd = go S.empty
    go _ [] = []
    go seen (x : xs)
      | S.member x seen = go seen xs
      | otherwise = x : go (S.insert x seen) xs

-- The declarations to generate with 'optExports': those reachable from the
-- selected names and the debugging entry points, by the references of the
-- generated code. 'Nothing' without 'optExports': every declaration. A
-- declaration is named by its Haskell name; @Peg'Store@ goes with
-- @peg'newStore@, and a field of the store with its rule.
keptDecls :: Options -> Grammar -> Analysis -> Maybe (Set Text)
keptDecls opts g an = case optExports opts of
  Nothing -> Nothing
  Just names ->
    let selected = S.fromList names
        roots = [x | x <- map selectable (generatedNames g an), S.member x selected] ++ debugNames opts g
     in Just (reach S.empty roots)
  where
    reach seen [] = seen
    reach seen (x : xs)
      | S.member x seen = reach seen xs
      | otherwise = reach (S.insert x seen) (M.findWithDefault [] x refs ++ xs)
    syntax = isJust (grammarSyntax g)
    start = analysisStart an
    runner n withKind = [ruleVar n, "peg'config", "peg'newStore"] ++ [kindVar n | withKind]
    refs =
      M.fromList $
        concat
          [ [ (entryName k, runner n False)
            , ("parseSyntax" <> maybe "" id k, runner n True)
            , ("parseRecover" <> maybe "" id k, runner n False)
            , ("parseSyntaxRecover" <> maybe "" id k, runner n True)
            ]
          | (k, n) <- entryPoints g an
          ]
          ++ [ ("peg'parseWith", runner start False)
             , ("peg'parseSyntaxWith", runner start True)
             , ("peg'parseRecoverWith", runner start False)
             , ("peg'parseSyntaxRecoverWith", runner start True)
             ]
          ++ [(ruleVar (ruleName r), ruleRefs r) | r <- grammarRules g]
          ++ [("isTriviaSyntaxKind", [kindVar (unLoc t) | t <- grammarTrivia g])]
          ++ concat
            [ (castName n, [syntaxTypeName n, kindVar n])
                : [(accessorName n b, syntaxTypeName n : accessRefs a) | (b, a) <- accessors g r]
            | r <- nodeRules g
            , let n = ruleName r
            ]
    ruleRefs r =
      [ruleVar m | alt <- ruleAlts r, i <- altItems alt, m <- exprRefs (itemExpr i)]
        ++ [ruleVar rec | alt <- ruleAlts r, i <- altItems alt, l <- exprLabels (itemExpr i), rec : _ <- [[unLoc x | (Located _ l', x) <- grammarRecovers g, l' == l]]]
        ++ [kindVar (ruleName r) | syntax, not (isInline g (ruleName r))]
    accessRefs a = case a of
      OneNode x -> [syntaxTypeName x, kindVar x]
      ManyNodes x -> [syntaxTypeName x, kindVar x]
      OneToken x -> [kindVar x]
      ManyTokens x -> [kindVar x]
      Elements -> ["isTriviaSyntaxKind"]

-- The rules that an expression refers to.
exprRefs :: Expr -> [Text]
exprRefs e = case e of
  ERef _ n _ -> [n]
  EGroup alts -> concatMap (concatMap (exprRefs . itemExpr)) alts
  EStar x -> exprRefs x
  EPlus x -> exprRefs x
  EOpt x -> exprRefs x
  EAnd x -> exprRefs x
  ENot x -> exprRefs x
  ECapture x -> exprRefs x
  ELabel _ x _ -> exprRefs x
  EDiscard x -> exprRefs x
  _ -> []

-- The labels written in an expression.
exprLabels :: Expr -> [Text]
exprLabels e = case e of
  ELabel _ x name -> name : exprLabels x
  EGroup alts -> concatMap (concatMap (exprLabels . itemExpr)) alts
  EStar x -> exprLabels x
  EPlus x -> exprLabels x
  EOpt x -> exprLabels x
  EAnd x -> exprLabels x
  ENot x -> exprLabels x
  ECapture x -> exprLabels x
  EDiscard x -> exprLabels x
  _ -> []

-- The generated code imports Prelude qualified, which turns off the implicit
-- import of Prelude for the user's code. Restore it unless the user's code
-- imports Prelude itself, as GHC would.
importsPrelude :: Grammar -> Bool
importsPrelude g =
  any isPreludeImport (concatMap (T.lines . unLoc) (grammarVerbatim g))
    || "NoImplicitPrelude" `elem` map unLoc (grammarLanguages g)
  where
    isPreludeImport line = case T.words line of
      "import" : rest -> "Prelude" `elem` take 2 rest
      _ -> False

ruleVar :: Text -> Text
ruleVar n = "peg'rule'" <> n

memoVar :: Rule -> Text
memoVar r = "peg'memo'" <> ruleName r

-- The field of the store of the suffixes of a repetition (ADR 0122).
repVar :: Rule -> Int -> Text
repVar r k = "peg'rep'" <> ruleName r <> "'" <> showT k

-- The numbers of the repetitions of a rule whose suffixes are memoised.
memoisedRepetitions :: Grammar -> Analysis -> Rule -> [Int]
memoisedRepetitions g an r = [k | (k, rp) <- zip [1 ..] (ruleRepetitions g an r), repetitionMemoised rp]

-- Rules -----------------------------------------------------------------------

-- The type of a rule's result: its value, and in syntax mode also its tree
-- children.
resultTypeText :: Env -> Rule -> Text
resultTypeText env r
  | envSyntax env = "((" <> ty <> "), [PegRt.Child])"
  | otherwise = "(" <> ty <> ")"
  where
    ty = ruleTypeFragment env r

-- The type of a rule as written, pointing at the grammar. A rule without a
-- type annotation has type () (ADR 0066), the type inferred for it, or the
-- type generated for it (ADR 0075), which no line of the grammar states.
ruleTypeFragment :: Env -> Rule -> Text
ruleTypeFragment env r = case ruleAnnotation r of
  Just _ -> fragmentEnv env (ruleType r)
  Nothing -> case M.lookup (ruleName r) (classRules (classes env)) of
    Just (Inferred t) -> typeCode t
    Just (Generated d) -> dataName d
    _ -> "()"

ruleDecl :: Env -> Rule -> Text
ruleDecl env r =
  T.intercalate
    "\n"
    [ ruleVar (ruleName r) <> " :: " <> T.concat ["(" <> fragmentEnv env (paramType p) <> ") -> " | p <- ruleParams r]
        <> "PegRt.P (Peg'Store peg's) peg's "
        <> resultTypeText env r
    , ruleVar (ruleName r) <> T.concat [" " <> paramName p | p <- ruleParams r] <> " ="
    , keyLet <> "  " <> memoCall <> "\n    (" <> expectWrap <> treeWrap <> "PegRt.choice\n      [ " <> T.intercalate "\n      , " alts <> "\n      ])" <> treeClose <> expectClose
    , ""
    ]
  where
    name = ruleName r
    an = envAnalysis env
    reps = ruleRepetitions g an r
    -- The key of the memo tables of the repetitions of a rule with
    -- arguments: the arguments, bound before the bindings of the
    -- alternatives can hide them (ADR 0122).
    withKey = not (null (ruleParams r)) && any repetitionMemoised reps
    keyLet
      | withKey = "  let peg'key = " <> keyOf (ruleParams r) <> " in\n"
      | otherwise = ""
    keyOf [p] = keyParam p
    keyOf ps = "(" <> T.intercalate ", " (map keyParam ps) <> ")"
    slotOf k
      | null (ruleParams r) = "(PegRt.repSlot PegPrelude.. " <> repVar r k <> ")"
      | otherwise = "(PegRt.repArgSlot peg'key PegPrelude.. " <> repVar r k <> ")"
    env' = env {envRepetitions = [(rp, slotOf k) | (k, rp) <- zip [1 ..] reps]}
    -- The choice is shared with the interpreter (ADR 0090).
    memoCall = case ruleMemoisation (envGrammar env) (envAnalysis env) r of
      NotMemoised -> "PegRt.nomemo " <> hsString name
      MemoisedLeftRecursive -> "PegRt.memoLR " <> memoVar r <> " " <> hsString name
      Memoised -> "PegRt.memo " <> memoVar r <> " " <> hsString name
      MemoisedWithArguments -> case ruleParams r of
        [p] -> "PegRt.memoArg " <> memoVar r <> " " <> hsString name <> " " <> keyParam p
        ps -> "PegRt.memoArg " <> memoVar r <> " " <> hsString name <> " (" <> T.intercalate ", " (map keyParam ps) <> ")"
    keyParam p
      | paramName p == "_" = "()"
      | otherwise = paramName p
    alts
      | envSyntax env = zipWith wrapCommit commits (fst (runGen (mapM (altCodeS env' name) (ruleAlts r)) (GenState 0 0)))
      | otherwise = zipWith wrapCommit commits (fst (runGen (mapM (altCode env' name) (ruleAlts r)) (GenState 0 0)))
    commits = disjointCommitAlts env (ruleAlts r)
    wrapCommit True body = "PegRt.commitWindow (" <> body <> ")"
    wrapCommit False body = body
    g = envGrammar env
    -- The display name of the rule, inside the memoising function (ADR 0089).
    (expectWrap, expectClose) = case [unLoc d | (Located _ n, d) <- grammarExpects g, n == name] of
      d : _ -> ("PegRt.expecting " <> hsString d <> " (", ")")
      [] -> ("", "")
    (treeWrap, treeClose)
      | not (envSyntax env) = ("", "")
      | isInline g name = ("", "")
      | isToken g name = ("PegRt.token " <> kindVar name <> " (", ")")
      | otherwise = ("PegRt.node " <> kindVar name <> " (", ")")

-- A counter for fresh variable names, and the number of the last
-- repetition of the rule generated (ADR 0122).
data GenState = GenState !Natural !Int

newtype Gen a = Gen {runGen :: GenState -> (a, GenState)}

instance Functor Gen where
  fmap f (Gen g) = Gen $ \n -> let (a, n') = g n in (f a, n')

instance Applicative Gen where
  pure x = Gen $ \n -> (x, n)
  Gen f <*> Gen x = Gen $ \n -> let (f', n') = f n; (x', n'') = x n' in (f' x', n'')

instance Monad Gen where
  Gen g >>= k = Gen $ \n -> let (a, n') = g n in runGen (k a) n'

fresh :: Gen Text
fresh = Gen $ \(GenState n k) -> ("peg'v" <> showT n, GenState (n + 1) k)

-- The number of the next repetition of the rule. The repetitions are
-- numbered as 'ruleRepetitions' numbers them: the code of the alternatives
-- and of their elements is generated in order, and that of a repetition
-- takes its number before the code of the expression repeated.
nextRepetition :: Gen Int
nextRepetition = Gen $ \(GenState n k) -> (k + 1, GenState n (k + 1))

-- The repetition of the given number of the rule generated, and the
-- expression of its slot.
repetitionAt :: Env -> Int -> (Repetition, Text)
repetitionAt env k = envRepetitions env !! (k - 1)

doBlock :: [Text] -> Text
doBlock stmts = "do { " <> T.concat (intersperse "\n          ; " stmts) <> "\n          }"

-- The code of an alternative of the named rule.
altCode :: Env -> Text -> Alt -> Gen Text
altCode env rule a = do
  let envStmt = ["_env <- PegRt.askStore peg'env" | isJust (grammarEnv (envGrammar env))]
      items = altItems a
  case altAction a of
    Just act -> do
      stmts <- mapM (itemStmt env True) items
      pure $
        doBlock
          ( envStmt
              ++ ["peg'start <- PegRt.getOffset"]
              ++ stmts
              ++ ["_span <- PegRt.spanFrom peg'start", "PegPrelude.pure (" <> fragmentEnv env act <> ")"]
          )
    Nothing
      -- An alternative of a rule of type () whose action is omitted, because
      -- it has no value but unit (ADR 0063): its value is (), even when it
      -- counts one element (ADR 0064). It is generated as with the action
      -- (), so the unbound items discard their values and the bound ones
      -- stay for the predicates.
      | omitsUnitAction (units env) rule items -> do
          stmts <- mapM (itemStmt env True) items
          pure (doBlock (envStmt ++ stmts ++ ["PegPrelude.pure ()"]))
      -- An alternative of a rule whose type is generated: the constructor
      -- applied to the values of the elements (ADR 0075).
      | Just (Generated d) <- M.lookup rule (classRules (classes env)) -> do
          let con = [c | c <- dataConstructors d, conAltLoc c == altLoc a]
              fields = fieldItems (units env) items
          (stmts, vs) <- applied env fields items
          pure (doBlock (envStmt ++ stmts ++ ["PegPrelude.pure " <> parenthesise (T.unwords (maybe (dataName d) conName (listToMaybe con) : vs))]))
      -- An alternative of a rule whose type is inferred returns its only
      -- value other than unit (ADR 0075).
      | Just (Inferred _) <- M.lookup rule (classRules (classes env)) -> do
          (stmts, result) <- passThroughOf env True (listToMaybe (fieldItems (units env) items)) items
          pure (doBlock (envStmt ++ stmts ++ ["PegPrelude.pure " <> result]))
      | otherwise -> do
          (stmts, result) <- passThrough env True items
          pure (doBlock (envStmt ++ stmts ++ ["PegPrelude.pure " <> result]))

-- Statements for a sequence whose values of the given items are the
-- arguments of a constructor, and the names of the values.
applied :: Env -> [Item] -> [Item] -> Gen ([Text], [Text])
applied env fields = go
  where
    go [] = pure ([], [])
    go (i : is)
      | i `elem` fields = do
          e <- exprCode env (itemExpr i)
          v <- maybe fresh pure (itemBind i)
          (rest, vs) <- go is
          pure ((v <> " <- " <> e) : rest, v : vs)
      | otherwise = do
          s' <- itemStmt env True i
          (rest, vs) <- go is
          pure (s' : rest, vs)

parenthesise :: Text -> Text
parenthesise t = if T.any (== ' ') t then "(" <> t <> ")" else t

-- The item whose value a sequence without an action returns (ADR 0030).
passedItem :: Env -> [Item] -> Maybe Item
passedItem env items = case countedItems (units env) items of
  [i] -> Just i
  _ -> Nothing

classes :: Env -> Classification
classes = analysisTypes . envAnalysis

units :: Env -> Set Text
units = analysisUnit . envAnalysis

-- Statements for a sequence whose single value is returned unchanged.
passThrough :: Env -> Bool -> [Item] -> Gen ([Text], Text)
passThrough env honorBind items = passThroughOf env honorBind (passedItem env items) items

-- 'passThrough' of the given item.
passThroughOf :: Env -> Bool -> Maybe Item -> [Item] -> Gen ([Text], Text)
passThroughOf env honorBind chosen items = go items
  where
    go [] = pure ([], "()")
    go (i : is)
      | Just i == chosen = do
          e <- exprCode env (itemExpr i)
          v <- case itemBind i of
            Just n | honorBind -> pure n
            _ -> fresh
          rest <- mapM (itemStmt env honorBind) is
          pure ((v <> " <- " <> e) : rest, v)
      | otherwise = do
          s <- itemStmt env honorBind i
          (rest, v) <- go is
          pure (s : rest, v)

itemStmt :: Env -> Bool -> Item -> Gen Text
itemStmt env honorBind i = do
  e <- exprCodeU env (valueUsed env honorBind i) (itemExpr i)
  pure $
    if hasValue (units env) (itemExpr i)
      then case itemBind i of
        Just n | honorBind -> n <> " <- " <> e
        _ -> "_ <- " <> e
      else e

-- Whether the value of an item in a sequence is used: only a bound item's
-- is, when bindings are honoured (ADR 0026).
valueUsed :: Env -> Bool -> Item -> Bool
valueUsed env honorBind i = honorBind && hasValue (units env) (itemExpr i) && isJust (itemBind i)

exprCode :: Env -> Expr -> Gen Text
exprCode env = exprCodeU env True

-- Code for an expression whose value is used, or discarded. A discarded
-- group is generated as a group without a value, so that its alternatives
-- need not have values of the same type (ADR 0026).
exprCodeU :: Env -> Bool -> Expr -> Gen Text
exprCodeU env used expr = case expr of
  ELit t orig -> pure ("PegRt.lit " <> hsString t <> " " <> hsString orig)
  EClass ranges orig ->
    pure
      ( "PegRt.cls ["
          <> T.intercalate ", " ["(" <> showT a <> ", " <> showT b <> ")" | (a, b) <- ranges]
          <> "] "
          <> hsString orig
      )
  EAny -> pure "PegRt.anyChar"
  ERef _ n [] -> pure (ruleVar n)
  ERef _ n args ->
    pure ("PegRt.withCol (\\_col -> " <> ruleVar n <> T.concat [" (" <> fragmentEnv env x <> ")" | x <- args] <> ")")
  EGroup alts
    | used && hasValue (units env) expr -> do
        bodies <- mapM (\is -> passThrough env False is >>= \(stmts, v) -> pure (doBlock (stmts ++ ["PegPrelude.pure " <> v]))) alts
        pure ("PegRt.choice [" <> T.intercalate ", " bodies <> "]")
    | otherwise -> do
        bodies <- mapM (\is -> mapM (itemStmt env False) is >>= \stmts -> pure (doBlock (stmts ++ ["PegPrelude.pure ()"]))) alts
        pure ("PegRt.choice [" <> T.intercalate ", " bodies <> "]")
  EStar x -> repetition (if valued x then "many" else "skipMany") x
  EPlus x -> repetition (if valued x then "many1" else "skipMany1") x
  EOpt x -> wrap (if valued x then "PegRt.optional" else "PegRt.skipOptional") used x
  EAnd x -> wrap "PegRt.andP" False x
  ENot x -> wrap "PegRt.notP" False x
  ECapture x -> wrap "PegRt.capture" False x
  ELabel _ x name -> do
    e <- exprCodeU env used x
    pure (labelCall env False (valued x) name e)
  EPred True f -> pure ("PegRt.predicate (\\_col -> " <> fragmentEnv env f <> ")")
  EPred False f -> pure ("PegRt.predicate (\\_col -> PegPrelude.not (" <> fragmentEnv env f <> "))")
  EDiscard x -> wrap "PegRt.voidP" False x
  ETemplate {} -> error "a template call must be expanded before generating code: call Peg.Grammar.Templates.expandTemplates first"
  where
    valued x = used && hasValue (units env) x
    wrap f inner x = do
      e <- exprCodeU env inner x
      pure (f <> " (" <> e <> ")")
    -- A repetition whose suffixes are memoised, or a loop whose iterations
    -- are counted (ADR 0122).
    repetition f x = do
      k <- nextRepetition
      e <- exprCodeU env used x
      let (rp, slot) = repetitionAt env k
          name = hsString (repetitionName rp)
      pure $
        if repetitionMemoised rp
          then "PegRt." <> f <> "Memo " <> slot <> " " <> name <> " (" <> e <> ")"
          else "PegRt." <> f <> " (PegRt.iteration " <> name <> " (" <> e <> "))"

-- Syntax trees (ADR 0019) ------------------------------------------------------

isToken :: Grammar -> Text -> Bool
isToken g n = n `elem` map unLoc (grammarTokens g)

isInline :: Grammar -> Text -> Bool
isInline g n = n `elem` map unLoc (grammarInline g)

-- Rules that appear in the tree as nodes and have a typed wrapper.
nodeRules :: Grammar -> [Rule]
nodeRules g = [r | r <- grammarRules g, not (isToken g (ruleName r)), not (isInline g (ruleName r))]

upperFirst :: Text -> Text
upperFirst t = case T.uncons t of
  Just (c, rest) -> T.cons (toUpper c) rest
  Nothing -> t

lowerFirst :: Text -> Text
lowerFirst t = case T.uncons t of
  Just (c, rest) -> T.cons (toLower c) rest
  Nothing -> t

kindVar :: Text -> Text
kindVar n = "syntaxKind" <> upperFirst n

castName :: Text -> Text
castName n = "cast" <> syntaxTypeName n

accessorName :: Text -> Text -> Text
accessorName rule binding = lowerFirst rule <> upperFirst binding

-- Kinds 0 and 1 are the text and error kinds of the runtime.
kindNumbers :: Grammar -> [(Text, Int)]
kindNumbers g = zip [ruleName r | r <- grammarRules g, not (isInline g (ruleName r))] [2 ..]

-- What an accessor returns.
data Access = OneNode Text | ManyNodes Text | OneToken Text | ManyTokens Text | Elements
  deriving (Eq)

accessors :: Grammar -> Rule -> [(Text, Access)]
accessors g r =
  [ (b, if all (== a) rest then a else Elements)
  | (b, a : rest) <- M.toList (M.fromListWith (flip (++)) [(b, [classify (itemExpr i)]) | alt <- ruleAlts r, i <- altItems alt, Just b <- [itemBind i]])
  ]
  where
    classify e = case e of
      ERef _ n _ | isToken g n -> OneToken n
      ERef _ n _ | not (isInline g n) -> OneNode n
      EOpt x -> classify x
      EStar x -> many x
      EPlus x -> many x
      _ -> Elements
    many x = case x of
      ERef _ n _ | isToken g n -> ManyTokens n
      ERef _ n _ | not (isInline g n) -> ManyNodes n
      _ -> Elements

syntaxExports :: Grammar -> [Text]
syntaxExports g
  | not (isJust (grammarSyntax g)) = []
  | otherwise =
      ["nameOfSyntaxKind", "isTriviaSyntaxKind"]
        ++ [kindVar n | (n, _) <- kindNumbers g]
        ++ concat
          [ [syntaxTypeName (ruleName r) <> "(..)", castName (ruleName r)]
              ++ [accessorName (ruleName r) b | (b, _) <- accessors g r]
          | r <- nodeRules g
          ]

-- The declarations of @%syntax@ that 'keep' accepts.
syntaxDecls :: Env -> (Text -> Bool) -> [Text]
syntaxDecls env keep
  | not (envSyntax env) = []
  | otherwise =
      concat
        [ [ "-- | The syntax kind of @" <> n <> "@."
          , kindVar n <> " :: PegRt.SyntaxKind"
          , kindVar n <> " = PegRt.SyntaxKind " <> showT k
          , ""
          ]
        | (n, k) <- kinds
        , keep (kindVar n)
        ]
        ++ (if keep "nameOfSyntaxKind" then nameDecl else [])
        ++ (if keep "isTriviaSyntaxKind" then triviaDecl else [])
        ++ concatMap typed (nodeRules g)
  where
    g = envGrammar env
    kinds = kindNumbers g
    nameDecl =
           [ "-- | The name of a syntax kind."
           , "nameOfSyntaxKind :: PegRt.SyntaxKind -> PegRt.Text"
           , "nameOfSyntaxKind peg'k = PegRt.labelText (case peg'k of"
           , "  { PegRt.SyntaxKind 0 -> " <> hsString "TEXT"
           , "  ; PegRt.SyntaxKind 1 -> " <> hsString "ERROR"
           ]
        ++ ["  ; PegRt.SyntaxKind " <> showT k <> " -> " <> hsString n | (n, k) <- kinds]
        ++ [ "  ; _ -> " <> hsString "UNKNOWN"
           , "  })"
           , ""
           ]
    triviaDecl =
      [ "-- | Whether a syntax kind is trivia (@%trivia@)."
      , "isTriviaSyntaxKind :: PegRt.SyntaxKind -> PegPrelude.Bool"
      , "isTriviaSyntaxKind peg'k = PegPrelude.elem peg'k [" <> T.intercalate ", " [kindVar n | n <- map unLoc (grammarTrivia g)] <> "]"
      , ""
      ]
    typed r =
      let n = ruleName r
          ty = syntaxTypeName n
       in ( if keep ty
              then
                [ "-- | A node of the rule @" <> n <> "@."
                , "newtype " <> ty <> " = " <> ty <> " PegRt.SyntaxNode"
                , "  deriving (PegPrelude.Eq, PegPrelude.Show)"
                , ""
                ]
              else []
          )
            ++ ( if keep (castName n)
                   then
                     [ "-- | The node, if it is a node of the rule @" <> n <> "@."
                     , castName n <> " :: PegRt.SyntaxNode -> PegPrelude.Maybe " <> ty
                     , castName n <> " peg'n ="
                     , "  if PegRt.syntaxKind peg'n PegPrelude.== " <> kindVar n <> " then PegPrelude.Just (" <> ty <> " peg'n) else PegPrelude.Nothing"
                     , ""
                     ]
                   else []
               )
            ++ concat [accessorDecl n ty b a | (b, a) <- accessors g r, keep (accessorName n b)]
    accessorDecl n ty b a =
      let name = accessorName n b
          lbl = "(PegRt.labelText " <> hsString b <> ")"
          (resTy, body) = case a of
            OneNode x -> ("PegPrelude.Maybe " <> syntaxTypeName x, "PegPrelude.fmap " <> syntaxTypeName x <> " (PegRt.labeledNode " <> kindVar x <> " " <> lbl <> " peg'n)")
            ManyNodes x -> ("[" <> syntaxTypeName x <> "]", "PegPrelude.map " <> syntaxTypeName x <> " (PegRt.labeledNodes " <> kindVar x <> " " <> lbl <> " peg'n)")
            OneToken x -> ("PegPrelude.Maybe PegRt.SyntaxToken", "PegRt.labeledToken " <> kindVar x <> " " <> lbl <> " peg'n")
            ManyTokens x -> ("[PegRt.SyntaxToken]", "PegRt.labeledTokens " <> kindVar x <> " " <> lbl <> " peg'n")
            Elements -> ("[PegRt.SyntaxElement]", "PegRt.labeledElements isTriviaSyntaxKind " <> lbl <> " peg'n")
       in [ "-- | The children bound to @" <> b <> "@ in the rule @" <> n <> "@."
          , name <> " :: " <> ty <> " -> " <> resTy
          , name <> " (" <> ty <> " peg'n) = " <> body
          , ""
          ]

freshK :: Gen Text
freshK = Gen $ \(GenState n k) -> ("peg'k" <> showT n, GenState (n + 1) k)

doReturn :: [Text] -> Text -> [Text] -> Text
doReturn stmts value kids = doBlock (stmts ++ ["PegPrelude.pure (" <> value <> ", " <> kidsExpr kids <> ")"])

kidsExpr :: [Text] -> Text
kidsExpr [] = "[]"
kidsExpr [k] = k
kidsExpr ks = "PegPrelude.concat [" <> T.intercalate ", " ks <> "]"

-- 'altCode' for grammars with @%syntax@.
altCodeS :: Env -> Text -> Alt -> Gen Text
altCodeS env rule a = do
  let envStmt = ["_env <- PegRt.askStore peg'env" | isJust (grammarEnv (envGrammar env))]
      items = altItems a
  case altAction a of
    Just act -> do
      rs <- mapM (itemStmtS env True) items
      pure $
        doReturn
          (envStmt ++ ["peg'start <- PegRt.getOffset"] ++ map fst rs ++ ["_span <- PegRt.spanFrom peg'start"])
          ("(" <> fragmentEnv env act <> ")")
          (map snd rs)
    Nothing
      -- As in 'altCode' (ADR 0063). The bound items keep their labels, so
      -- that the children are those of the alternative with { () }. A rule
      -- without a type annotation does the same whatever the values of its
      -- elements (ADR 0068).
      | omitsUnitAction (units env) rule items || discardsValues (discardingRules (envGrammar env)) rule items -> do
          rs <- mapM (itemStmtS env True) items
          pure (doReturn (envStmt ++ map fst rs) "()" (map snd rs))
      | otherwise -> do
          (stmts, value, kids) <- passThroughS env True items
          pure (doReturn (envStmt ++ stmts) value kids)

-- Statements for a sequence whose single value is returned unchanged.
passThroughS :: Env -> Bool -> [Item] -> Gen ([Text], Text, [Text])
passThroughS env honorBind items = go items
  where
    chosen = passedItem env items
    go [] = pure ([], "()", [])
    go (i : is)
      | Just i == chosen = do
          e <- exprCodeS env (itemExpr i)
          k <- freshK
          -- The labels of the children are shared with the interpreter
          -- (ADR 0090).
          (v, stmt) <- case childLabel (units env) i of
            Just n | honorBind -> pure (n, "(" <> n <> ", " <> k <> ") <- PegRt.label " <> hsString n <> " (" <> e <> ")\n          ; PegRt.touch " <> n)
            _ -> fresh >>= \v -> pure (v, "(" <> v <> ", " <> k <> ") <- " <> e)
          rest <- mapM (itemStmtS env honorBind) is
          pure (stmt : map fst rest, v, k : map snd rest)
      | otherwise = do
          (s, k) <- itemStmtS env honorBind i
          (rest, v, ks) <- go is
          pure (s : rest, v, k : ks)

itemStmtS :: Env -> Bool -> Item -> Gen (Text, Text)
itemStmtS env honorBind i = do
  e <- exprCodeSU env (valueUsed env honorBind i) (itemExpr i)
  k <- freshK
  pure $ case childLabel (units env) i of
    Just n | honorBind -> ("(" <> n <> ", " <> k <> ") <- PegRt.label " <> hsString n <> " (" <> e <> ")\n          ; PegRt.touch " <> n, k)
    _ -> ("(_, " <> k <> ") <- " <> e, k)

exprCodeS :: Env -> Expr -> Gen Text
exprCodeS env = exprCodeSU env True

-- 'exprCodeU' for grammars with @%syntax@.
exprCodeSU :: Env -> Bool -> Expr -> Gen Text
exprCodeSU env used expr = case expr of
  ELit {} -> plainOf
  EClass {} -> plainOf
  EAny -> plainOf
  EPred {} -> plainOf
  ERef {} -> exprCode env expr
  EGroup alts
    | used && hasValue (units env) expr -> do
        bodies <- mapM (\is -> passThroughS env False is >>= \(stmts, v, ks) -> pure (doReturn stmts v ks)) alts
        pure ("PegRt.choice [" <> T.intercalate ", " bodies <> "]")
    | otherwise -> do
        bodies <- mapM (\is -> mapM (itemStmtS env False) is >>= \rs -> pure (doReturn (map fst rs) "()" (map snd rs))) alts
        pure ("PegRt.choice [" <> T.intercalate ", " bodies <> "]")
  EStar x -> repetition "manyS" "manyMemoS" x
  EPlus x -> repetition "many1S" "many1MemoS" x
  EOpt x -> wrap "PegRt.optionalS" used x
  EAnd x -> wrap "PegRt.plain PegPrelude.. PegRt.andP" False x
  ENot x -> wrap "PegRt.plain PegPrelude.. PegRt.notP" False x
  ECapture x -> wrap "PegRt.captureS" False x
  ELabel _ x name -> do
    e <- exprCodeSU env used x
    pure (labelCall env True (used && hasValue (units env) x) name e)
  EDiscard x -> wrap "PegRt.voidS" False x
  ETemplate {} -> error "a template call must be expanded before generating code: call Peg.Grammar.Templates.expandTemplates first"
  where
    plainOf = do
      e <- exprCode env expr
      pure ("PegRt.plain (" <> e <> ")")
    wrap f inner x = do
      e <- exprCodeSU env inner x
      pure ("(" <> f <> ") (" <> e <> ")")
    -- As in 'exprCodeU' (ADR 0122).
    repetition loop memoised x = do
      k <- nextRepetition
      e <- exprCodeSU env used x
      let (rp, slot) = repetitionAt env k
          name = hsString (repetitionName rp)
      pure $
        if repetitionMemoised rp
          then "(PegRt." <> memoised <> " " <> slot <> " " <> name <> ") (" <> e <> ")"
          else "(PegRt." <> loop <> " PegPrelude.. PegRt.iteration " <> name <> ") (" <> e <> ")"

-- The function of a label and its arguments before the recovery: with the
-- message of the label, if the grammar gives one (ADR 0089).
labeledCode :: Env -> Bool -> Text -> Text
labeledCode env syntaxMode name =
  case [unLoc m | (Located _ l, m) <- grammarMessages (envGrammar env), l == name] of
    m : _ -> (if syntaxMode then "PegRt.labeledMessageS " else "PegRt.labeledMessage ") <> hsString name <> " " <> hsString m
    [] -> (if syntaxMode then "PegRt.labeledS " else "PegRt.labeled ") <> hsString name

-- The call of a label on the code of its expression. A label whose recovery
-- the grammar gives (ADR 0021) on an expression whose value is not used
-- discards the values of both the recovery and the expression, so that the
-- two have the same type @()@ (ADR 0094): in the discarding context, a
-- reference to a rule with a value, and in a grammar with @%syntax@ also @*@,
-- @+@ and @?@, keep their values.
labelCall :: Env -> Bool -> Bool -> Text -> Text -> Text
labelCall env syntaxMode valued name e =
  case [unLoc r | (Located _ l, r) <- grammarRecovers (envGrammar env), l == name] of
    r : _
      | valued -> call ("(PegPrelude.Just " <> ruleVar r <> ")") (wrapLeaf r e)
      | otherwise -> call ("(PegPrelude.Just (" <> void <> " " <> ruleVar r <> "))") (void <> " (" <> wrapLeaf r e <> ")")
    [] -> call "PegPrelude.Nothing" e
  where
    call recovery body = labeledCode env syntaxMode name <> " " <> recovery <> " (" <> body <> ")"
    void = if syntaxMode then "PegRt.voidS" else "PegRt.voidP"
    ruleMap = M.fromList [(ruleName rl, rl) | rl <- grammarRules (envGrammar env)]
    wrapLeaf r body = case M.lookup r ruleMap of
      Just rl | ruleMemoisation (envGrammar env) (envAnalysis env) rl == NotMemoised ->
        "PegRt.commitWindow (" <> body <> ")"
      _ -> body

-- Static first-character disjointness for choice window commits (ADR 0149).
disjointCommitAlts :: Env -> [Alt] -> [Bool]
disjointCommitAlts _ [] = []
disjointCommitAlts _ [_] = [False]
disjointCommitAlts env [a1, a2] =
  [disjointAlts [a1] [a2] || commonLeafPrefixDisjoint a1 a2, False]
  where
    g = envGrammar env
    an = envAnalysis env
    ruleMap = M.fromList [(ruleName rl, rl) | rl <- grammarRules g]
    nullableSet = analysisNullable an
    isLeafItem i = isLeafE (itemExpr i)
    isLeafE = \case
      ELit _ _ -> True
      EClass _ _ -> True
      EAny -> True
      ERef _ n _ -> maybe False (\rl -> ruleMemoisation g an rl == NotMemoised) (M.lookup n ruleMap)
      EGroup gs -> all (all isLeafItem) gs
      EStar x -> isLeafE x
      EPlus x -> isLeafE x
      EOpt x -> isLeafE x
      EAnd x -> isLeafE x
      ENot x -> isLeafE x
      ECapture x -> isLeafE x
      ELabel _ x _ -> isLeafE x
      EDiscard x -> isLeafE x
      _ -> False
    commonLeafPrefixDisjoint x y =
      let (rem1, rem2) = stripPrefix (altItems x) (altItems y)
       in case (seqFirst ruleMap nullableSet rem1, seqFirst ruleMap nullableSet rem2) of
            (Just s1, Just s2) -> S.disjoint s1 s2
            _ -> False
    stripPrefix (i1 : is1) (i2 : is2)
      | sameExpr (itemExpr i1) (itemExpr i2) && isLeafItem i1 = stripPrefix is1 is2
    stripPrefix is1 is2 = (is1, is2)
    sameExpr (ELit t1 _) (ELit t2 _) = t1 == t2
    sameExpr (EClass r1 _) (EClass r2 _) = r1 == r2
    sameExpr EAny EAny = True
    sameExpr (ERef _ n1 args1) (ERef _ n2 args2) = n1 == n2 && map unLoc args1 == map unLoc args2
    sameExpr (EDiscard x1) (EDiscard x2) = sameExpr x1 x2
    sameExpr _ _ = False
    disjointAlts xs ys =
      case (altsFirst ruleMap nullableSet xs, altsFirst ruleMap nullableSet ys) of
        (Just s1, Just s2) -> S.disjoint s1 s2
        _ -> False
disjointCommitAlts env (a : rest) =
  let ruleMap = M.fromList [(ruleName rl, rl) | rl <- grammarRules (envGrammar env)]
      nullableSet = analysisNullable (envAnalysis env)
      canCommit = case (seqFirst ruleMap nullableSet (altItems a), altsFirst ruleMap nullableSet rest) of
        (Just s1, Just s2) -> S.disjoint s1 s2
        _ -> False
   in canCommit : disjointCommitAlts env rest

altsFirst :: M.Map Text Rule -> Set Text -> [Alt] -> Maybe (Set Char)
altsFirst ruleMap nullableSet alts =
  fmap S.unions (mapM (seqFirst ruleMap nullableSet . altItems) alts)

seqFirst :: M.Map Text Rule -> Set Text -> [Item] -> Maybe (Set Char)
seqFirst ruleMap nullableSet = goSeq S.empty (4 :: Int)
  where
    goSeq _ _ [] = Nothing
    goSeq seen depth (i : is) = do
      let e = itemExpr i
      s <- exprFirst seen depth e
      if exprIsNullable e
        then case is of
          [] -> pure s
          _ -> S.union s <$> goSeq seen depth is
        else pure s
    exprIsNullable = \case
      EStar _ -> True
      EOpt _ -> True
      EAnd _ -> True
      ENot _ -> True
      ELit t _ -> T.null t
      ERef _ n _ -> S.member n nullableSet
      EGroup alts -> any (all (exprIsNullable . itemExpr)) alts
      EPlus x -> exprIsNullable x
      ECapture x -> exprIsNullable x
      ELabel _ x _ -> exprIsNullable x
      EDiscard x -> exprIsNullable x
      _ -> False
    exprFirst seen depth = \case
      ELit t _ -> case T.uncons t of
        Just (c, _) -> Just (S.singleton c)
        Nothing -> Nothing
      EClass rs _ ->
        let total = sum [fromEnum b - fromEnum a + 1 | (a, b) <- rs]
         in if total <= 256
              then Just (S.fromList [c | (a, b) <- rs, c <- [a .. b]])
              else Nothing
      EAny -> Nothing
      ERef _ n _
        | S.member n seen || depth <= 0 -> Nothing
        | otherwise -> do
            rl <- M.lookup n ruleMap
            fmap S.unions (mapM (goSeqAlt (S.insert n seen) (depth - 1) . altItems) (ruleAlts rl))
      EGroup alts -> fmap S.unions (mapM (goSeqAlt seen depth) alts)
      EPlus x -> exprFirst seen depth x
      EStar x -> exprFirst seen depth x
      EOpt x -> exprFirst seen depth x
      ECapture x -> exprFirst seen depth x
      ELabel _ x _ -> exprFirst seen depth x
      EDiscard x -> exprFirst seen depth x
      _ -> Nothing
    goSeqAlt _ _ [] = Nothing
    goSeqAlt seen depth (i : is) = do
      let e = itemExpr i
      s <- exprFirst seen depth e
      if exprIsNullable e
        then case is of
          [] -> pure s
          _ -> S.union s <$> goSeqAlt seen depth is
        else pure s
