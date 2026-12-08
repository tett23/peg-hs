{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The JSON of the interpreter (ADR 0105): the values of the rules as
-- JSON, and the CST and the errors of random grammars.
module InterpretJson (interpretJsonTests) where

import qualified Data.ByteString as BS
import Data.Char (chr, isDigit, isHexDigit)
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import Labels (genGrammar, grammar, inputs)
import Peg.Grammar
import Peg.Grammar.Check
import Peg.Grammar.Interpret
import Peg.Grammar.Parser (parseGrammar)
import Peg.Grammar.Templates (expandTemplates, templateNotes)
import Numeric (readHex)
import Peg.Runtime.Json
import Shard (chunkedProperty)
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck

interpretJsonTests :: TestTree
interpretJsonTests =
  testGroup
    "the JSON of the interpreter (ADR 0105)"
    ( [ testCase "ADR 0105 I4: the values of the generated types, and of the inferred types inside them" $ do
          ip <- prepared (grammar ["Expr <- Expr '+' Atom / Atom", "Atom <- Num / '(' Expr ')'", "Num <- $[0-9]+"])
          let (_, errs, ast) = interpretValueRecover ip Nothing "1+(2)"
              atom1 t = con "Atom" "Atom1" [JString t]
          errs @?= []
          ast @?= Just (con "Expr" "Expr1" [con "Expr" "Expr2" [atom1 "1"], con "Atom" "Atom2" [con "Expr" "Expr2" [atom1 "2"]]])
      , testCase "ADR 0105 I4: the values of rules with type annotations are null, and a list of them has one null for each" $ do
          ip <- prepared (grammar ["S <- N* ',' $'x' M? O?", "N :: Int", "N <- 'n' { 1 }", "M <- 'm'", "O <- $'o'"])
          let value t = let (_, _, ast) = interpretValueRecover ip Nothing t in ast
          value "nn,x" @?= Just (con "S" "S" [JArray [JNull, JNull], JString "x", JNull])
          value ",xmo" @?= Just (con "S" "S" [JArray [], JString "x", JString "o"])
      , testCase "ADR 0105 I4, ADR 0108 I1: an inferred rule whose values may come from a rule with a type annotation is null" $ do
          ip <- prepared (grammar ["S <- $'a' / B", "B :: Text", "B <- s:$'b' { s }"])
          [ast | t <- ["a", "b"], let (_, _, ast) = interpretValueRecover ip Nothing t] @?= [Just JNull, Just JNull]
      , testCase "ADR 0105 I4, ADR 0108 I1: the value of an inferred rule of captures is a string" $ do
          ip <- prepared (grammar ["S <- $'a' / '(' S ')'"])
          let (_, _, ast) = interpretValueRecover ip Nothing "((a))"
          ast @?= Just (JString "a")
      , testCase "ADR 0105 I4: a grammar with %syntax has no AST" $ do
          ip <- prepared (grammar ["%syntax", "S <- A ',' $'x'", "A <- $'a'"])
          let (_, _, ast) = interpretValueRecover ip Nothing "a,x"
          ast @?= Just JNull
      , testCase "ADR 0105 I5: with syntax errors, there is no AST" $ do
          ip <- prepared (grammar ["S <- A ',' $'x'", "A <- $'a'"])
          let (_, errs, ast) = interpretValueRecover ip Nothing "a,y"
          (length errs, ast) @?= (1, Nothing)
          let (_, _, ok) = interpretValueRecover ip Nothing "a,x"
          ok @?= Just (con "S" "S" [JString "a", JString "x"])
      ]
        ++ chunkedProperty "ADR 0105 I3, I5, I6, ADR 0108 I2: the JSON of the interpreter of random grammars" 1000 (\part ->
          forAll (variant part ((,) <$> genGrammar <*> arbitrary)) $ \(src0, untyped) ->
            let src = if untyped then withoutTypes src0 else src0
             in case prepare src of
                  Left _ -> discard
                  Right ip ->
                    let bad =
                          [ (t, reason)
                          | t <- inputs
                          , let (tree, errs, ast) = interpretValueRecover ip Nothing (T.pack t)
                                json = parseResultJson (interpreterKindName ip) tree errs ast
                          , Just reason <- [maybe (rootProblem (length t) json) Just (problem json (null errs))]
                          ]
                     in label (if untyped then "without types" else "with types") (counterexample (T.unpack src <> "\n" <> show (take 3 bad)) (null bad))
        )
    )
  where
    con t c fs = JObject [("type", JString t), ("constructor", JString c), ("fields", JArray fs)]

-- The random grammar without its type annotations and actions, so that its
-- rules get inferred and generated types (ADR 0075).
withoutTypes :: Text -> Text
withoutTypes = T.unlines . map (T.replace " { () }" "") . filter (not . (" :: ()" `T.isSuffixOf`)) . T.lines

-- What is wrong with the JSON of a parse, given whether it had no errors:
-- I6, the text is JSON that reads back as the value; I5, the errors are
-- empty exactly without errors, and the AST is null with errors; I3, the
-- ranges of the tree.
problem :: Json -> Bool -> Maybe String
problem json ok
  | readJson rendered /= Just json = Just "I6: the text does not read back as the value"
  | T.any (== '\n') rendered = Just "I6: the text has a newline"
  | otherwise = case json of
      JObject [("cst", cst), ("ast", ast), ("errors", JArray errs)]
        | null errs /= ok -> Just "I5: the errors are not empty exactly with syntax errors"
        | not ok && ast /= JNull -> Just "I5: an AST with syntax errors"
        | not (rangesOk cst) -> Just "I3: the ranges of the tree"
        | otherwise -> Nothing
      _ -> Just "the members of the object"
  where
    rendered = renderJson json

-- What is wrong with the root of the CST of the start rule S, given the
-- length of the input (ADR 0108 I2). The errors without a label are those
-- of the input left over after the start rule, and of a start rule that
-- fails as a whole: an error node at the root, which holds the whole
-- input. Otherwise the root is the node of S, and the rest is in an error
-- node, its last child.
rootProblem :: Int -> Json -> Maybe String
rootProblem len json = case (member "cst" json, member "errors" json) of
  (Just cst, Just (JArray errs)) -> case (member "type" cst, member "kind" cst) of
    (Just (JString "error"), Just (JString "ERROR"))
      | range cst /= Just (0, len) -> Just "I2: the error node at the root does not hold the whole input"
      | otherwise -> Nothing
    (Just (JString "rule"), Just (JString "S")) -> case [range e | e <- errs, member "label" e == Just JNull] of
      [] -> Nothing
      [rest@(Just (_, end))]
        | end == len && lastChild cst == Just ("ERROR", rest) -> Nothing
      _ -> Just "I2: the rest is not in the last child of the root, an error node"
    _ -> Just "I2: the root is neither the node of the start rule nor an error node"
  _ -> Just "the members of the object"
  where
    lastChild e = case member "children" e of
      Just (JArray kids@(_ : _)) | Just (JString k) <- member "kind" (last kids) -> Just (k, range (last kids))
      _ -> Nothing

-- I3: the range of every element, and the ranges of its children.
rangesOk :: Json -> Bool
rangesOk e = case (member "type" e, range e) of
  (Just (JString "token"), Just (s, end)) ->
    s <= end && fmap (BS.length . TE.encodeUtf8) (text e) == Just (end - s)
  (Just (JString _), Just (s, end)) -> case member "children" e of
    Just (JArray kids) -> s <= end && chain s end kids && all rangesOk kids
    _ -> False
  _ -> False
  where
    text x = case member "text" x of
      Just (JString t) -> Just t
      _ -> Nothing
    chain s end [] = s == end
    chain s end (k : ks) = case range k of
      Just (ks', ke) -> ks' == s && chain ke end ks
      Nothing -> False

range :: Json -> Maybe (Int, Int)
range e = do
  r <- member "range" e
  (,) <$> (member "start" r >>= offset) <*> (member "end" r >>= offset)
  where
    offset p = case member "offset" p of
      Just (JNumber n) -> Just n
      _ -> Nothing

member :: Text -> Json -> Maybe Json
member k = \case
  JObject ms -> lookup k ms
  _ -> Nothing

-- A reader of the JSON of RFC 8259, for the values that 'renderJson'
-- writes: integers, strings and the literals, arrays and objects, with the
-- whitespace of the RFC between the tokens. 'Nothing' if the text is not
-- one JSON value. The test of the language server reads JSON with the
-- parser of peg-lsp, which peg-grammar cannot depend on.
readJson :: Text -> Maybe Json
readJson t = case value (T.unpack t) of
  Just (v, rest) | all isWs rest -> Just v
  _ -> Nothing
  where
    isWs c = c `elem` (" \t\n\r" :: String)
    ws = dropWhile isWs
    value s0 = case ws s0 of
      'n' : 'u' : 'l' : 'l' : r -> Just (JNull, r)
      't' : 'r' : 'u' : 'e' : r -> Just (JBool True, r)
      'f' : 'a' : 'l' : 's' : 'e' : r -> Just (JBool False, r)
      '"' : r -> (\(x, r') -> (JString (T.pack x), r')) <$> str r
      '[' : r -> (\(xs, r') -> (JArray xs, r')) <$> items ']' value r
      '{' : r -> (\(xs, r') -> (JObject xs, r')) <$> items '}' pair r
      s@(c : _) | c == '-' || isDigit c -> number s
      _ -> Nothing
    pair s = case ws s of
      '"' : r -> do
        (k, r') <- str r
        case ws r' of
          ':' : r'' -> (\(v, r3) -> ((T.pack k, v), r3)) <$> value r''
          _ -> Nothing
      _ -> Nothing
    items close one s = case ws s of
      c : r | c == close -> Just ([], r)
      _ -> go s
      where
        go s' = do
          (x, r) <- one s'
          case ws r of
            ',' : r' -> (\(xs, r'') -> (x : xs, r'')) <$> go r'
            c : r' | c == close -> Just ([x], r')
            _ -> Nothing
    number s =
      let (sign, s') = case s of
            '-' : r -> (-1, r)
            _ -> (1, s)
          (ds, r) = span isDigit s'
       in case ds of
            '0' : _ : _ -> Nothing
            [] -> Nothing
            _ -> Just (JNumber (sign * read ds), r)
    str = \case
      '"' : r -> Just ("", r)
      '\\' : c : r -> do
        (x, n) <- case c of
          '"' -> Just ('"', r)
          '\\' -> Just ('\\', r)
          '/' -> Just ('/', r)
          'b' -> Just ('\b', r)
          'f' -> Just ('\f', r)
          'n' -> Just ('\n', r)
          'r' -> Just ('\r', r)
          't' -> Just ('\t', r)
          'u' | (h, r') <- splitAt 4 r, length h == 4, all isHexDigit h, [(n, "")] <- readHex h -> Just (chr n, r')
          _ -> Nothing
        (\(xs, r'') -> (x : xs, r'')) <$> str n
      c : r | c >= ' ' -> (\(xs, r') -> (c : xs, r')) <$> str r
      _ -> Nothing

prepare :: Text -> Either [Diagnostic] Interpreter
prepare src = do
  g0 <- parseGrammar src
  g <- either (Left . templateNotes g0) Right (expandTemplates g0)
  an <- check g
  interpreter g an

prepared :: Text -> IO Interpreter
prepared src = either (\ds -> assertFailure (show ds) >> error "unreachable") pure (prepare src)

