{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The fixtures generated as @peg-hs parse --format json@ generates the
-- module of the grammar as written (ADR 0105): with the recovering entry
-- points without labels and the JSON of the values. @peg-hs gen@ does not
-- generate these, so @scripts/regen-fixtures.sh@ writes them with
-- 'writeJsonFixtures', and the tests check that they are up to date with
-- 'generateJsonFixture'.
--
-- The module of the fixture @Name@ is @Fixture.Json.Name@, in
-- @test/generated/Fixture/Json/Name.hs@.
module JsonFixtures
  ( jsonFixtures
  , jsonFixturePath
  , generateJsonFixture
  , writeJsonFixtures
  ) where

import qualified Data.ByteString as BS
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import Peg.Codegen (Options (..), generate)
import Peg.Grammar (Diagnostic, Grammar (..), Located (..))
import Peg.Grammar.Import (resolveImports)
import Peg.Grammar.Parser (parseGrammar)

-- | The fixtures: those of the generated types (ADR 0075), and one with
-- labels.
jsonFixtures :: [String]
jsonFixtures = ["Generated", "GeneratedNames", "GeneratedPlain", "RecoverVoid"]

-- | The committed module of a fixture, from the directory of the package.
jsonFixturePath :: String -> FilePath
jsonFixturePath n = "test/generated/Fixture/Json/" <> n <> ".hs"

-- | The module of a fixture, generated from @test/fixtures@ with the
-- options of @peg-hs parse --format json@ (ADR 0105).
generateJsonFixture :: String -> IO (Either [Diagnostic] Text)
generateJsonFixture n = do
  src <- TE.decodeUtf8 <$> BS.readFile ("test/fixtures/" <> n <> ".hpeg")
  let opts =
        Options
          { optSourceName = "test/fixtures/" <> n <> ".hpeg"
          , optOutputName = jsonFixturePath n
          , optDebugEntry = False
          , optExports = Nothing
          , optRecoverEntries = True
          , optJsonValues = True
          }
  pure $ do
    g <- parseGrammar src >>= \g -> resolveImports g []
    generate opts g {grammarModule = Located (locOf (grammarModule g)) ("Fixture.Json." <> T.pack n)}

-- | Write the modules of the fixtures, from the directory of the package.
writeJsonFixtures :: IO ()
writeJsonFixtures =
  mapM_
    ( \n ->
        generateJsonFixture n >>= \case
          Left ds -> fail (n <> ": " <> show ds)
          Right code -> BS.writeFile (jsonFixturePath n) (TE.encodeUtf8 code)
    )
    jsonFixtures
