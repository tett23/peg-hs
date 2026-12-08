{-# LANGUAGE LambdaCase #-}

-- | How the values of rules are written as JSON by @peg-hs parse --format
-- json@ (ADR 0105). The compiled parser converts the Haskell values of a
-- generated module, and the interpreter converts the values it computes;
-- both follow the shapes of this module, so that they write the same JSON.
--
-- A shape is decided by the grammar alone, from the classification of the
-- rules (ADR 0075):
--
-- * the value of a rule whose type is generated is an object of its type,
--   constructor and fields ('ShapeData');
-- * the text of a capture is a string ('ShapeText');
-- * a list is an array, and @Maybe@ is @null@ or the value;
-- * the value of a rule whose type is inferred has the shape of the values
--   of its alternatives;
-- * any other value is @null@ ('ShapeNull'): @()@, and the values that only
--   Haskell computes, of the rules with type annotations or actions, of
--   the rules of a grammar with @%syntax@, and of template calls.
--
-- When the alternatives of an inferred rule (or of a group) give values of
-- different shapes, the shapes are merged: where they differ, the value is
-- @null@. An inferred rule of type @Text@ whose alternatives are a capture
-- and a call of a rule with a type annotation is @null@: the interpreter
-- cannot compute the value of the annotated rule, and the compiled parser
-- cannot tell from the value which alternative gave it.
module Peg.Grammar.JsonShape
  ( Shape (..)
  , Shapes (..)
  , shapes
  ) where

import qualified Data.Map.Strict as M
import Data.Text (Text)
import Peg.Grammar
import Peg.Grammar.Types (Classification (..), DataType (..), RuleType (..), countedItems, fieldItems)

-- | How a value is written.
data Shape
  = -- | @null@, whatever the value.
    ShapeNull
  | -- | A string: the text of a capture.
    ShapeText
  | -- | An array of the elements, each of the shape given.
    ShapeList Shape
  | -- | @null@ for 'Nothing', and the value for 'Just'.
    ShapeMaybe Shape
  | -- | An object of a type generated for a rule (ADR 0075), named by the
    -- name of the type.
    ShapeData Text
  deriving (Eq, Ord, Show)

-- | The shapes of the values of a grammar.
data Shapes = Shapes
  { ruleShape :: Text -> Shape
  -- ^ The shape of the value of a rule; 'ShapeNull' for a name that is not
  -- a rule.
  , exprShape :: Expr -> Shape
  -- ^ The shape of the value of an expression with a value.
  }

-- A shape while the fixed point is computed, with the values not known yet.
data Partial = PUnknown | PNull | PText | PList Partial | PMaybe Partial | PData Text
  deriving (Eq)

-- | The shapes of a grammar whose templates are expanded, given its
-- classification ('Peg.Grammar.Types.classify').
shapes :: Grammar -> Classification -> Shapes
shapes g cls = Shapes final (close . exprPartial (known . final))
  where
    units = classUnits cls
    types = classRules cls
    inferred = [r | r <- grammarRules g, Just (Inferred _) <- [M.lookup (ruleName r) types]]
    -- The shapes of the inferred rules, from all unknown, up to a fixed
    -- point. The shapes only grow, and the types of inferred rules are
    -- finite, so it ends; the bound is a safety net.
    fixed = go (length inferred * 4 + 8) (M.fromList [(ruleName r, PUnknown) | r <- inferred])
    go :: Int -> M.Map Text Partial -> M.Map Text Partial
    go k st =
      let st' = M.fromList [(ruleName r, step st r) | r <- inferred]
       in if st' == st || k <= 0 then st' else go (k - 1) st'
    step st r = mergeAll [exprPartial (partial st) (itemExpr i) | a <- ruleAlts r, i : _ <- [fieldItems units (altItems a)]]
    partial st n = case M.lookup n types of
      Just (Generated d) -> PData (dataName d)
      Just (Inferred _) -> M.findWithDefault PNull n st
      _ -> PNull
    final n = case M.lookup n types of
      Just (Generated d) -> ShapeData (dataName d)
      Just (Inferred _) -> close (M.findWithDefault PNull n fixed)
      _ -> ShapeNull
    exprPartial :: (Text -> Partial) -> Expr -> Partial
    exprPartial rule = \case
      ERef _ n _ -> rule n
      ECapture _ -> PText
      EStar x -> PList (exprPartial rule x)
      EPlus x -> PList (exprPartial rule x)
      EOpt x -> PMaybe (exprPartial rule x)
      ELabel _ x _ -> exprPartial rule x
      EGroup alts -> mergeAll [exprPartial rule (itemExpr i) | is <- alts, [i] <- [countedItems units is]]
      _ -> PNull

-- A shape as a partial one.
known :: Shape -> Partial
known = \case
  ShapeNull -> PNull
  ShapeText -> PText
  ShapeList s -> PList (known s)
  ShapeMaybe s -> PMaybe (known s)
  ShapeData t -> PData t

-- The shape of a partial one, with @null@ for what is still not known.
close :: Partial -> Shape
close = \case
  PUnknown -> ShapeNull
  PNull -> ShapeNull
  PText -> ShapeText
  PList s -> ShapeList (close s)
  PMaybe s -> ShapeMaybe (close s)
  PData t -> ShapeData t

-- The shape of values that may have each of the shapes given: where they
-- differ, @null@.
mergeAll :: [Partial] -> Partial
mergeAll = foldr merge PUnknown

merge :: Partial -> Partial -> Partial
merge a b = case (a, b) of
  (PUnknown, _) -> b
  (_, PUnknown) -> a
  (PList x, PList y) -> PList (merge x y)
  (PMaybe x, PMaybe y) -> PMaybe (merge x y)
  _ | a == b -> a
  _ -> PNull
