-- | @peg-hs@: the command line tool of peg-hs (ADR 0037).
module Main (main) where

import Command.Ffi (ffiCommand)
import Command.Fmt (fmtCommand)
import Command.Gen (genCommand)
import Command.Highlight (highlightCommand)
import Command.Label (labelCommand)
import Command.Lint (lintCommand)
import Command.Lsp (lspCommand)
import Command.Parse (parseCommand)
import Command.Test (testCommand)
import Data.List (find, intercalate, isPrefixOf, isSuffixOf)
import Data.Version (showVersion)
import EditDistance (suggestions)
import FileIO (setUtf8StdHandles)
import HelpJson
import Options
import Paths_peg_cli (version)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStrLn, stderr)

commands :: [Command]
commands = [genCommand, fmtCommand, lintCommand, labelCommand, lspCommand, parseCommand, testCommand, ffiCommand, highlightCommand]

overview :: String
overview =
  unlines $
    ["usage: peg-hs <command> [options] [arguments]", "", "commands:"]
      ++ ["  " <> cmdName c <> replicate (commandWidth - length (cmdName c)) ' ' <> cmdSummary c | c <- commands]
      ++ [ "  help" <> replicate (commandWidth - 4) ' ' <> "show the commands, or the help of a command"
         , ""
         , "options:"
         , "  -h, --help    show this help"
         , "  --version     show the version of peg-hs"
         , ""
         , "Run peg-hs help <command> for the options and examples of a command. An option that"
         , "takes a value takes it as --name VALUE or as --name=VALUE."
         , ""
         , "AI Help:"
         , "  Run `peg-hs help [<SUBCOMMAND>...] --ai` for machine-readable JSON help."
         ]

helpCommand :: Command
helpCommand =
  Command
    { cmdName = "help"
    , cmdSummary = "show the commands, or the help of a command"
    , cmdArguments = "[<SUBCOMMAND>...]"
    , cmdDescription =
        [ "Show the list of commands and global options, or the help of a specific"
        , "command. Use --ai for machine-readable JSON output."
        ]
    , cmdOptions =
        [ Opt "human" Nothing Nothing "show human-readable help (default)"
        , Opt "ai" Nothing Nothing "show machine-readable JSON help"
        ]
    , cmdExamples =
        [ ("peg-hs help", "show the root help")
        , ("peg-hs help --ai", "show the root help as JSON")
        , ("peg-hs help gen --ai", "show the help of gen as JSON")
        ]
    , cmdRun = \_ -> putStr overview >> pure ExitSuccess
    }

commandWidth :: Int
commandWidth = 2 + maximum (map (length . cmdName) commands)

main :: IO ()
main = setUtf8StdHandles >> getArgs >>= dispatch >>= exitWith

dispatch :: [String] -> IO ExitCode
dispatch = \case
  [] -> putStr overview >> pure ExitSuccess
  ["--version"] -> putStrLn ("peg-hs " <> showVersion version) >> pure ExitSuccess
  [a] | a `elem` ["-h", "--help"] -> putStr overview >> pure ExitSuccess
  "help" : rest -> dispatchHelp rest
  name : rest -> case lookupCommand name of
    Just c
      | any (`elem` ["-h", "--help"]) rest -> putStr (commandHelp c) >> pure ExitSuccess
      | otherwise -> either (commandUsageError (cmdName c)) (cmdRun c) (parseOptions (cmdOptions c) rest)
    Nothing
      | any (`isSuffixOf` name) [".hpeg", ".peg"] -> usageError ("no command: to generate a module, use peg-hs gen " <> name)
      | otherwise -> unknown name
  where
    lookupCommand name = find ((== name) . cmdName) commands

dispatchHelp :: [String] -> IO ExitCode
dispatchHelp args = case parseHelpArgs args of
  Left err -> usageError err
  Right (hasHuman, hasAi, hasLegacyHelp, targets)
    | hasHuman && hasAi -> usageError "--human and --ai cannot be used together"
    | hasLegacyHelp && not hasAi && null targets -> putStr overview >> pure ExitSuccess
    | otherwise ->
        let mode = if hasAi then HelpAi else HelpHuman
         in case targets of
              [] -> case mode of
                HelpHuman -> putStr overview >> pure ExitSuccess
                HelpAi -> putStrLn (renderHelpAiJson (rootHelpAiDocument (commands ++ [helpCommand]))) >> pure ExitSuccess
              [name] -> case find ((== name) . cmdName) (commands ++ [helpCommand]) of
                Just c -> case mode of
                  HelpHuman -> putStr (commandHelp c) >> pure ExitSuccess
                  HelpAi -> putStrLn (renderHelpAiJson (commandHelpAiDocument c)) >> pure ExitSuccess
                Nothing -> unknown name
              _ -> usageError "help takes at most one command"

parseHelpArgs :: [String] -> Either String (Bool, Bool, Bool, [String])
parseHelpArgs = go False False False []
  where
    go h a lh ts [] = Right (h, a, lh, reverse ts)
    go h a lh ts (x : xs)
      | x == "--human" = go True a lh ts xs
      | x == "--ai" = go h True lh ts xs
      | x == "-h" || x == "--help" = go h a True ts xs
      | "-" `isPrefixOf` x = Left ("unknown option " <> x)
      | otherwise = go h a lh (x : ts) xs

unknown :: String -> IO ExitCode
unknown name = do
  hPutStrLn stderr ("peg-hs: unknown command " <> name)
  case suggestions ("help" : map cmdName commands) name of
    [] -> pure ()
    cs -> hPutStrLn stderr ("Did you mean " <> intercalate " or " cs <> "?")
  hPutStrLn stderr "Run peg-hs help for the commands."
  pure (ExitFailure 2)
