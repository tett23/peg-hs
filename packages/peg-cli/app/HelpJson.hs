-- | Machine-readable JSON help output for @peg-hs help --ai@ (ADR 0153).
module HelpJson
  ( HelpMode (..)
  , HelpAiDocument (..)
  , HelpAiArg (..)
  , HelpAiOption (..)
  , HelpAiSubcommand (..)
  , rootHelpAiDocument
  , commandHelpAiDocument
  , renderHelpAiJson
  , escapeJsonString
  ) where

import Data.Char (ord)
import Data.List (intercalate, isInfixOf, isPrefixOf)
import Data.Maybe (isJust)
import Numeric (showHex)
import Options (Command (..), Opt (..))

data HelpMode
  = HelpHuman
  | HelpAi
  deriving (Eq, Show)

data HelpAiDocument = HelpAiDocument
  { haSchemaVersion :: String
  , haCommand :: String
  , haPath :: [String]
  , haAbout :: Maybe String
  , haUsage :: String
  , haArgs :: [HelpAiArg]
  , haOptions :: [HelpAiOption]
  , haSubcommands :: [HelpAiSubcommand]
  , haExamples :: [String]
  }
  deriving (Eq, Show)

data HelpAiArg = HelpAiArg
  { haaName :: String
  , haaValueName :: Maybe String
  , haaRequired :: Bool
  , haaMultiple :: Bool
  , haaHelp :: Maybe String
  , haaPossibleValues :: [String]
  }
  deriving (Eq, Show)

data HelpAiOption = HelpAiOption
  { haoLong :: Maybe String
  , haoShort :: Maybe Char
  , haoValueName :: Maybe String
  , haoRequired :: Bool
  , haoTakesValue :: Bool
  , haoHelp :: Maybe String
  , haoPossibleValues :: [String]
  , haoEnv :: Maybe String
  }
  deriving (Eq, Show)

data HelpAiSubcommand = HelpAiSubcommand
  { hasName :: String
  , hasAbout :: Maybe String
  }
  deriving (Eq, Show)

rootHelpAiDocument :: [Command] -> HelpAiDocument
rootHelpAiDocument cmds =
  HelpAiDocument
    { haSchemaVersion = "1"
    , haCommand = "peg-hs"
    , haPath = ["peg-hs"]
    , haAbout = Just "Command line interface of the peg-hs parser generator"
    , haUsage = "peg-hs <command> [options] [arguments]"
    , haArgs = []
    , haOptions =
        [ HelpAiOption (Just "help") (Just 'h') Nothing False False (Just "show this help") [] Nothing
        , HelpAiOption (Just "version") Nothing Nothing False False (Just "show the version of peg-hs") [] Nothing
        ]
    , haSubcommands = [HelpAiSubcommand (cmdName c) (Just (cmdSummary c)) | c <- cmds]
    , haExamples =
        [ "peg-hs help --ai"
        , "peg-hs help gen --ai"
        ]
    }

commandHelpAiDocument :: Command -> HelpAiDocument
commandHelpAiDocument c =
  HelpAiDocument
    { haSchemaVersion = "1"
    , haCommand = cmdName c
    , haPath = ["peg-hs", cmdName c]
    , haAbout = Just (cmdSummary c)
    , haUsage = "peg-hs " <> cmdName c <> " [options]" <> if null (cmdArguments c) then "" else " " <> cmdArguments c
    , haArgs = parseCommandArgs (cmdArguments c)
    , haOptions = map optToAi (cmdOptions c ++ [Opt "help" (Just 'h') Nothing "show this help"])
    , haSubcommands = []
    , haExamples = map fst (cmdExamples c)
    }

optToAi :: Opt -> HelpAiOption
optToAi o =
  HelpAiOption
    { haoLong = Just (optLong o)
    , haoShort = optShort o
    , haoValueName = optValue o
    , haoRequired = "(required)" `isInfixOf` optHelp o
    , haoTakesValue = isJust (optValue o)
    , haoHelp = Just (optHelp o)
    , haoPossibleValues = []
    , haoEnv = Nothing
    }

parseCommandArgs :: String -> [HelpAiArg]
parseCommandArgs = go . words
  where
    go [] = []
    go (tok : rest)
      | "-" `isPrefixOf` tok = case rest of
          _ : rest' -> go rest'
          [] -> []
      | otherwise = parseArgToken tok : go rest

parseArgToken :: String -> HelpAiArg
parseArgToken tok =
  let (inner, req) = case tok of
        '[' : cs | not (null cs) && last cs == ']' -> (init cs, False)
        _ -> (tok, True)
      (base, mult) =
        if "..." `isSuffixOf` inner
          then (take (length inner - 3) inner, True)
          else (inner, False)
      name = case base of
        '<' : cs | not (null cs) && last cs == '>' -> init cs
        _ -> base
   in HelpAiArg
        { haaName = name
        , haaValueName = Just name
        , haaRequired = req
        , haaMultiple = mult
        , haaHelp = Nothing
        , haaPossibleValues = []
        }
  where
    isSuffixOf suffix str = drop (length str - length suffix) str == suffix

renderHelpAiJson :: HelpAiDocument -> String
renderHelpAiJson doc =
  renderObject
    [ ("schema_version", renderString (haSchemaVersion doc))
    , ("command", renderString (haCommand doc))
    , ("path", renderArray (map renderString (haPath doc)))
    , ("about", renderMaybe renderString (haAbout doc))
    , ("usage", renderString (haUsage doc))
    , ("args", renderArray (map renderArg (haArgs doc)))
    , ("options", renderArray (map renderOption (haOptions doc)))
    , ("subcommands", renderArray (map renderSubcommand (haSubcommands doc)))
    , ("examples", renderArray (map renderString (haExamples doc)))
    ]

renderArg :: HelpAiArg -> String
renderArg a =
  renderObject
    [ ("name", renderString (haaName a))
    , ("value_name", renderMaybe renderString (haaValueName a))
    , ("required", renderBool (haaRequired a))
    , ("multiple", renderBool (haaMultiple a))
    , ("help", renderMaybe renderString (haaHelp a))
    , ("possible_values", renderArray (map renderString (haaPossibleValues a)))
    ]

renderOption :: HelpAiOption -> String
renderOption o =
  renderObject
    [ ("long", renderMaybe renderString (haoLong o))
    , ("short", renderMaybe (\c -> renderString [c]) (haoShort o))
    , ("value_name", renderMaybe renderString (haoValueName o))
    , ("required", renderBool (haoRequired o))
    , ("takes_value", renderBool (haoTakesValue o))
    , ("help", renderMaybe renderString (haoHelp o))
    , ("possible_values", renderArray (map renderString (haoPossibleValues o)))
    , ("env", renderMaybe renderString (haoEnv o))
    ]

renderSubcommand :: HelpAiSubcommand -> String
renderSubcommand s =
  renderObject
    [ ("name", renderString (hasName s))
    , ("about", renderMaybe renderString (hasAbout s))
    ]

renderObject :: [(String, String)] -> String
renderObject fields =
  "{" <> intercalate "," [renderString k <> ":" <> v | (k, v) <- fields] <> "}"

renderArray :: [String] -> String
renderArray xs = "[" <> intercalate "," xs <> "]"

renderMaybe :: (a -> String) -> Maybe a -> String
renderMaybe _ Nothing = "null"
renderMaybe f (Just x) = f x

renderBool :: Bool -> String
renderBool True = "true"
renderBool False = "false"

renderString :: String -> String
renderString s = "\"" <> escapeJsonString s <> "\""

escapeJsonString :: String -> String
escapeJsonString = concatMap escapeChar
  where
    escapeChar '"' = "\\\""
    escapeChar '\\' = "\\\\"
    escapeChar '\b' = "\\b"
    escapeChar '\f' = "\\f"
    escapeChar '\n' = "\\n"
    escapeChar '\r' = "\\r"
    escapeChar '\t' = "\\t"
    escapeChar c
      | ord c < 0x20 =
          let hex = showHex (ord c) ""
           in "\\u" <> replicate (4 - length hex) '0' <> hex
      | otherwise = [c]
