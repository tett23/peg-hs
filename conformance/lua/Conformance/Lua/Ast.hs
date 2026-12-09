-- | The abstract syntax of Lua 5.5 (ADR 0022). The grammar checks the
-- lexical rules without Haskell (ADR 0114).
module Conformance.Lua.Ast
  ( Block (..)
  , Stat (..)
  , FuncName (..)
  , FuncBody (..)
  , Field (..)
  , Exp (..)
  ) where

import Data.Text (Text)

-- | Statements and an optional return statement.
data Block = Block [Stat] (Maybe [Exp])
  deriving (Eq, Show)

data Stat
  = SEmpty
  | SAssign [Exp] [Exp]
  | SCall Exp
  | SLabel Text
  | SBreak
  | SGoto Text
  | SDo Block
  | SWhile Exp Block
  | SRepeat Block Exp
  | SIf [(Exp, Block)] (Maybe Block)
  | SForNum Text Exp Exp (Maybe Exp) Block
  | SForIn [Text] [Exp] Block
  | SFunction FuncName FuncBody
  | SLocalFunction Text FuncBody
  | SGlobalFunction Text FuncBody
  | -- | The attribute before the names, the names with their attributes,
    -- and the initial values.
    SLocal (Maybe Text) [(Text, Maybe Text)] [Exp]
  | SGlobal (Maybe Text) [(Text, Maybe Text)] [Exp]
  | -- | @global *@, with its attribute.
    SGlobalAll (Maybe Text)
  deriving (Eq, Show)

-- | Names separated by dots, and the method name after a colon.
data FuncName = FuncName [Text] (Maybe Text)
  deriving (Eq, Show)

-- | Parameters, the vararg parameter (@Just Nothing@ for an anonymous
-- @...@), and the body.
data FuncBody = FuncBody [Text] (Maybe (Maybe Text)) Block
  deriving (Eq, Show)

data Field
  = FKey Exp Exp
  | FName Text Exp
  | FPos Exp
  deriving (Eq, Show)

-- | Numerals and strings keep their lexeme.
data Exp
  = ENil
  | ETrue
  | EFalse
  | ENum Text
  | EStr Text
  | EVararg
  | EFunction FuncBody
  | ETable [Field]
  | EBin Text Exp Exp
  | EUn Text Exp
  | EName Text
  | EIndex Exp Exp
  | EField Exp Text
  | ECall Exp [Exp]
  | EMethod Exp Text [Exp]
  | EParen Exp
  deriving (Eq, Show)
