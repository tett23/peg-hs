{-# LANGUAGE OverloadedStrings #-}

-- | Tests for TextMate and range highlighting extensions (ADR 0143).
module HighlightTests (highlightLoweringTests) where

import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.IO as TIO
import Peg.Grammar (Diagnostic (..))
import Peg.Grammar.HighlightDefinition
import Peg.Grammar.HighlightTextMate (textMateDefinition)
import Peg.Grammar.Import (resolveHighlightImports)
import Peg.Grammar.Parser (parseGrammar)
import Test.Tasty
import Test.Tasty.HUnit

lowerTextMate :: Text -> Either String ([Diagnostic], [Diagnostic], [(Int, Int, Text)], Text)
lowerTextMate src = case parseGrammar src of
  Left err -> Left ("parse failed: " <> show err)
  Right g ->
    let (def, defErrs, defWarns) = buildDefinition g
        (tmJson, _count, tmErrs, tmWarns) = textMateDefinition "test" def
        sample = highlightRanges def "foo 'a\\n' '\\u{41}' [a-z] { case x of { \"}\" -> 1 } }"
     in Right (defErrs ++ tmErrs, defWarns ++ tmWarns, sample, T.pack (show tmJson))

highlightLoweringTests :: TestTree
highlightLoweringTests =
  testGroup
    "highlight lowering (ADR 0143)"
    [ testCase "I1: dead predicate branch with Any does not fail readsAcrossLine" $ do
        let src =
              T.unlines
                [ "%module M"
                , "%highlight Ident variable"
                , "Ident <- $(IdentStart IdentChar*)"
                , "IdentStart <- [A-Za-z_] / c:$. &{ isIdentStart (firstChar c) } { () }"
                , "IdentChar <- [A-Za-z0-9_'] / c:$. &{ isIdentChar (firstChar c) } { () }"
                ]
        case lowerTextMate src of
          Left err -> assertFailure err
          Right (errs, _warns, ranges, _) -> do
            errs @?= []
            take 1 ranges @?= [(0, 3, "variable")]
    , testCase "I3: single-line delimited literal with safe escape labels lowers to TextMate" $ do
        let src =
              T.unlines
                [ "%module M"
                , "%highlight Lit1 string"
                , "Lit1 <- '\\'' (Escape / !['\\\\\\r\\n] .)* ('\\'' ^literal)"
                , "Escape <- '\\\\' (EscapeBody ^escape)"
                , "EscapeBody <- [ntr\\\\'\\\"]"
                , "           / 'u' ('{' ^ubrace) [0-9a-fA-F]+ ('}' ^uclose)"
                ]
        case lowerTextMate src of
          Left err -> assertFailure err
          Right (errs, _warns, _, _) -> errs @?= []
    , testCase "I4: HighlightEmbed with nested braces, strings and chars lowers to TextMate" $ do
        let src =
              T.unlines
                [ "%module M"
                , "%highlight Action embed haskell"
                , "Action <- '{' ActionCode ('}' ^action)"
                , "ActionCode <- HsPart*"
                , "HsPart <- HsNested / HsString / HsChar / ![{}\"'\\\\] ."
                , "HsNested <- '{' HsInner* '}'"
                , "HsInner <- HsNested / HsString / HsChar / ![{}\"'\\\\] ."
                , "HsString <- '\"' ('\\\\' . / !'\"' .)* ('\"' ^hsstring)"
                , "HsChar <- '\\'' '\\\\' . (!'\\'' .)* ('\\'' ^hschar)"
                , "       / '\\'' . '\\''"
                , "       / '\\'' !'\\\\'"
                ]
        case lowerTextMate src of
          Left err -> assertFailure err
          Right (errs, _warns, _, _) -> errs @?= []
    , testCase "I2: Peg.hpeg lowers to TextMate without errors" $ do
        src <- TIO.readFile "grammar/Peg.hpeg"
        rulesSrc <- TIO.readFile "grammar/PegRules.hpeg"
        case parseGrammar src of
          Left err -> assertFailure ("parse Peg.hpeg failed: " <> show err)
          Right g0 -> case resolveHighlightImports g0 [("PegRules.hpeg", rulesSrc)] of
            Left err -> assertFailure ("resolveHighlightImports failed: " <> show err)
            Right g -> do
              let (def, defErrs, _) = buildDefinition g
                  (_tmJson, count, tmErrs, _) = textMateDefinition "hpeg" def
              defErrs @?= []
              tmErrs @?= []
              assertBool "expected at least 15 highlight candidates in Peg.hpeg" (count >= 15)
    ]
