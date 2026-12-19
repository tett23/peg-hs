-- Translate the strict runtime of Peg.Runtime.Internal into Lean.
--
-- Each translated function is cut from the source at its defining equation
-- and ends at the next blank line. Every source line, or run of lines, must
-- be a key of that function's dictionary; the value is its Lean text. A line
-- that is not a key stops the translation. A deleted or reordered line is
-- translated as it stands, so the proofs, not this program, decide whether
-- the change is harmless. The vocabulary is defined in RuntimeCore.lean,
-- whose data types are compared with the source declarations below.
module Main (main) where

import Control.Monad (forM_, unless)
import Data.List (isPrefixOf, sortOn)
import Data.Ord (Down (..))
import System.Environment (getArgs)
import System.Exit (die)

type Rule = ([String], [String])

-- With the argument `forms`, the forms that generated code uses around the
-- control combinators (capture, predicate, withCol, getOffset, spanFrom and
-- what they call) instead, over the translation of Peg.Runtime.Position
-- (PositionTranslated, by TranslateHaskell.hs).
main :: IO ()
main = do
  args <- getArgs
  (path, forms) <- case args of
    [p] -> pure (p, False)
    [p, "forms"] -> pure (p, True)
    _ -> die "usage: ExtractRuntimeCore SOURCE [forms]"
  source <- lines <$> readFile path
  forM_ (if forms then formDeclarations else declarations) $ \decl ->
    unless (decl `isInfixOfLines` source) $
      die ("runtime declaration changed: " ++ concat (take 1 decl))
  if forms
    then mapM_ putStrLn ["import TranslatedRuntimeCore", "import PositionTranslated"]
    else putStrLn "import RuntimeCore"
  let namespaceName = if forms then "PegHs.GeneratedRuntimeForms" else "PegHs.RuntimeCore"
  putStrLn ("namespace " ++ namespaceName)
  if forms then putStrLn "open PegHs.RuntimeCore" else pure ()
  putStrLn "noncomputable section"
  mapM_ putStrLn (if forms then formPrelude else corePrelude)
  forM_ (if forms then formFunctions else functions) $ \(header, rules, epilogue) -> do
    body <- cut header source
    lean <- translate header rules body
    mapM_ putStrLn lean
    mapM_ putStrLn epilogue
    putStrLn ""
  putStrLn "end"
  putStrLn ("end " ++ namespaceName)

isInfixOfLines :: [String] -> [String] -> Bool
isInfixOfLines needle hay = any (needle `isPrefixOf`) (suffixes hay)
  where
    suffixes [] = [[]]
    suffixes xs@(_ : rest) = xs : suffixes rest

cut :: String -> [String] -> IO [String]
cut header source =
  case filter (header `isPrefixOf`) source of
    [_] -> pure (takeWhile (not . null) (dropWhile (not . (header `isPrefixOf`)) source))
    [] -> die ("missing runtime function: " ++ header)
    _ -> die ("ambiguous runtime function: " ++ header)

translate :: String -> [Rule] -> [String] -> IO [String]
translate name rules = go
  where
    ordered = sortOn (Down . length . fst) rules
    go [] = pure []
    go ls@(first : _) = case [(k, v) | (k, v) <- ordered, k `isPrefixOf` ls] of
      (k, v) : _ -> (v ++) <$> go (drop (length k) ls)
      [] -> die ("unsupported line in " ++ name ++ ": " ++ first)

one :: String -> String -> Rule
one h l = ([h], [l])

drop' :: String -> Rule
drop' h = ([h], [])

-- The source declarations that RuntimeCore.lean restates.
declarations :: [[String]]
declarations =
  [ [ "data Expected"
    , "  = -- | The display name of a rule, given by @%expect@ (ADR 0089). It"
    , "    -- replaces the terminals that the rule expected at its start."
    , "    ExpectedName !Text"
    , "  | -- | A literal, as written in the grammar (including its quotes)."
    , "    ExpectedLiteral !Text"
    , "  | -- | A character class, as written in the grammar."
    , "    ExpectedClass !Text"
    , "  | -- | Any single character."
    , "    ExpectedAny"
    , "  | -- | The end of the input."
    , "    ExpectedEnd"
    , "  deriving (Eq, Ord, Show)" ]
  , [ "data Failure", "  = NoFailure", "  | Failure !Int (Set Expected)", "  deriving (Eq, Show)" ]
  , [ "data Res a", "  = Ok !Int a", "  | Fail"
    , "  | -- | A labelled failure: the position where the labelled expression was"
    , "    -- tried, the label (ADR 0021) and its message (ADR 0089)."
    , "    Throw !Int !Text !(Maybe Text)" ]
  , [ "data ErrLog = ErrLog !Int [SyntaxError]" ]
  , [ "data ErrSlice = ErrSlice !Int [SyntaxError]" ]
  , [ "newtype P r s a = P {unP :: Ctx r s -> Int# -> State# s -> (# State# s, Res# a #)}" ]
  , [ "data Entry a"
    , "  = EntryOkPure {-# UNPACK #-} !Int a"
    , "  | EntryOk {-# UNPACK #-} !Int a !Failure"
    , "  | EntryOkFull {-# UNPACK #-} !Int a !Failure !ErrSlice !IntSet"
    , "  | EntryFailEmpty"
    , "  | EntryFailPure !Failure"
    , "  | EntryFail !Failure !IntSet"
    , "  | EntryThrow {-# UNPACK #-} !Int !Text !(Maybe Text) !Failure !IntSet" ]
  , [ "type Table s a = ChunkTable s (Entry a)" ]
  , [ "type ArgTable s k a = ChunkTable s (Map k (Entry a))" ]
  , [ "emptyStats = Stats M.empty 0 M.empty" ]
  , [ "data Config = Config", "  { cfgMemo :: !Bool" ]
  , [ "  , cfgDiscard :: !Bool" ], [ "  , cfgDiscardAll :: !Bool" ], [ "  , cfgCount :: !Bool" ]
  , [ "  , cfgTabstop :: !Int" ], [ "  , cfgRecover :: !Bool" ]
  ]

corePrelude :: [String]
corePrelude =
  [ "def noErrors : ErrSlice := ErrSlice.ErrSlice 0 []"
  , ""
  , "def failed {α β : Type} : Res α → Res β"
  , "  | Throw i l m => Throw i l m"
  , "  | _ => Fail"
  , ""
  , "def saveErrors {ρ σ : Type} (c : Ctx ρ) : ST σ (Option ErrLog) :="
  , "  if cfgRecover (ctxConfig c) then some <$> readSTRef (ctxErrors c)"
  , "  else pure none"
  , ""
  , "def restoreErrors {ρ σ : Type} (c : Ctx ρ) : Option ErrLog → ST σ Unit :="
  , "  maybe (pure ()) (writeSTRef (ctxErrors c))"
  , ""
  , "def newErrors {ρ σ : Type} : Ctx ρ → Option ErrLog → ST σ ErrSlice"
  , "  | _, none => pure noErrors"
  , "  | c, some (ErrLog.ErrLog old _) => do"
  , "    let ⟨now, xs⟩ ← readSTRef (ctxErrors c)"
  , "    pure (ErrSlice.ErrSlice (now - old) xs)"
  , ""
  ]

functions :: [(String, [Rule], [String])]
functions =
  [ ("defaultConfig =",
      [ one "defaultConfig = Config {cfgMemo = True, cfgDiscard = True, cfgDiscardAll = False, cfgCount = False, cfgTabstop = 0, cfgRecover = False}"
            "def defaultConfig : Config := { cfgMemo := true, cfgDiscard := true, cfgDiscardAll := false, cfgCount := false, cfgTabstop := 0, cfgRecover := false }" ], [])
  , ("noErrors =", [ drop' "noErrors = ErrSlice 0 []" ], [])
  , ("mergeFailure NoFailure",
      [ (["mergeFailure NoFailure f = f"], ["def mergeFailure : Failure → Failure → Failure", "  | NoFailure, f => f"])
      , one "mergeFailure f NoFailure = f" "  | f, NoFailure => f"
      , one "mergeFailure a@(Failure i xs) b@(Failure j ys)" "  | a@(Failure.Failure i xs), b@(Failure.Failure j ys) =>"
      , one "  | i > j = a" "    if i > j then a"
      , one "  | i < j = b" "    else if i < j then b"
      , one "  | otherwise = Failure i (S.union xs ys)" "    else Failure.Failure i (S.union xs ys)" ], [])
  , ("instance Monad (P r s)",
      [ drop' "instance Monad (P r s) where"
      , drop' "  {-# INLINE (>>=) #-}"
      , ( [ "  P p >>= k = P $ \\c i# s ->"
          , "    case p c i# s of"
          , "      (# s', (# (# j#, x #) | | #) #) -> unP (k x) c j# s'"
          , "      (# s', (# | (# #) | #) #) -> (# s', (# | (# #) | #) #)"
          , "      (# s', (# | | err #) #) -> (# s', (# | | err #) #)"
          , "  {-# INLINE (>>) #-}"
          , "  (>>) = (*>)" ],
          [ "def bindP {ρ σ α β : Type} (p : P ρ σ α) (k : α → P ρ σ β) : P ρ σ β :="
          , "  fun c i =>"
          , "    p c i >>= fun"
          , "      | Ok j x => unP (k x) c j"
          , "      | bad => pure (failed bad)" ] ) ], [])
  , ("instance Functor (P r s)",
      [ drop' "instance Functor (P r s) where"
      , drop' "  {-# INLINE fmap #-}"
      , ( [ "  fmap f (P p) = P $ \\c i# s ->"
          , "    case p c i# s of"
          , "      (# s', (# (# j#, x #) | | #) #) -> (# s', (# (# j#, f x #) | | #) #)"
          , "      (# s', (# | (# #) | #) #) -> (# s', (# | (# #) | #) #)"
          , "      (# s', (# | | err #) #) -> (# s', (# | | err #) #)"
          , "  {-# INLINE (<$) #-}"
          , "  x <$ P p = P $ \\c i# s ->"
          , "    case p c i# s of"
          , "      (# s', (# (# j#, _ #) | | #) #) -> (# s', (# (# j#, x #) | | #) #)"
          , "      (# s', (# | (# #) | #) #) -> (# s', (# | (# #) | #) #)"
          , "      (# s', (# | | err #) #) -> (# s', (# | | err #) #)" ],
          [ "def fmapP {ρ σ α β : Type} (f : α → β) (p : P ρ σ α) : P ρ σ β :="
          , "  fun c i =>"
          , "    p c i >>= fun"
          , "      | Ok j x => pure (Ok j (f x))"
          , "      | bad => pure (failed bad)" ] ) ], monotoneFmap)
  , ("instance Applicative (P r s)",
      [ drop' "instance Applicative (P r s) where"
      , drop' "  {-# INLINE pure #-}"
      , one "  pure x = P $ \\_ i# s -> (# s, (# (# i#, x #) | | #) #)" "def pureP {ρ σ α : Type} (x : α) : P ρ σ α := fun _ i => pure (Ok i x)"
      , drop' "  {-# INLINE (<*>) #-}"
      , ( [ "  P pf <*> P px = P $ \\c i# s ->"
          , "    case pf c i# s of"
          , "      (# s', (# (# j#, f #) | | #) #) ->"
          , "        case px c j# s' of"
          , "          (# s'', (# (# k#, x #) | | #) #) -> (# s'', (# (# k#, f x #) | | #) #)"
          , "          (# s'', (# | (# #) | #) #) -> (# s'', (# | (# #) | #) #)"
          , "          (# s'', (# | | err #) #) -> (# s'', (# | | err #) #)"
          , "      (# s', (# | (# #) | #) #) -> (# s', (# | (# #) | #) #)"
          , "      (# s', (# | | err #) #) -> (# s', (# | | err #) #)"
          , "  {-# INLINE (*>) #-}"
          , "  P p *> P q = P $ \\c i# s ->"
          , "    case p c i# s of"
          , "      (# s', (# (# j#, _ #) | | #) #) -> q c j# s'"
          , "      (# s', (# | (# #) | #) #) -> (# s', (# | (# #) | #) #)"
          , "      (# s', (# | | err #) #) -> (# s', (# | | err #) #)"
          , "  {-# INLINE (<*) #-}"
          , "  P p <* P q = P $ \\c i# s ->"
          , "    case p c i# s of"
          , "      (# s', (# (# j#, x #) | | #) #) ->"
          , "        case q c j# s' of"
          , "          (# s'', (# (# k#, _ #) | | #) #) -> (# s'', (# (# k#, x #) | | #) #)"
          , "          (# s'', (# | (# #) | #) #) -> (# s'', (# | (# #) | #) #)"
          , "          (# s'', (# | | err #) #) -> (# s'', (# | | err #) #)"
          , "      (# s', (# | (# #) | #) #) -> (# s', (# | (# #) | #) #)"
          , "      (# s', (# | | err #) #) -> (# s', (# | | err #) #)" ],
          [ "def apP {ρ σ α β : Type} (pf : P ρ σ (α → β)) (px : P ρ σ α) : P ρ σ β :="
          , "  bindP pf fun f => bindP px fun x => pureP (f x)" ] ) ], [])
  , ("mergeFail ctx f =",
      [ (["mergeFail ctx f = modifySTRef' (ctxFail ctx) (`mergeFailure` f)"],
         [ "def mergeFail {ρ σ : Type} (ctx : Ctx ρ) (f : Failure) : ST σ Unit :="
         , "  modifySTRef' (ctxFail ctx) (fun x => mergeFailure x f)" ]) ], [])
  , ("failAt ctx i e =",
      [ one "failAt ctx i e = do" "def failAt {ρ σ α : Type} (ctx : Ctx ρ) (i : Nat) (e : Expected) : ST σ (Res α) := do"
      , drop' "  -- A failure before the farthest one changes nothing: skip building it."
      , one "  cur <- readSTRef (ctxFail ctx)" "  let cur ← readSTRef (ctxFail ctx)"
      -- The guard falls through to the wildcard alternative.
      , ([ "  case cur of", "    Failure j _ | j > i -> pure ()"
         , "    _ -> writeSTRef (ctxFail ctx) $! mergeFailure cur (Failure i (S.singleton e))" ],
         [ "  match cur with"
         , "    | Failure.Failure j _ =>"
         , "      if j > i then pure () else writeSTRef (ctxFail ctx) (mergeFailure cur (Failure.Failure i (S.singleton e)))"
         , "    | _ => writeSTRef (ctxFail ctx) (mergeFailure cur (Failure.Failure i (S.singleton e)))"
         , "  pure Fail" ]) ], [])
  , ("currentError ctx failLabel msg =",
      [ one "currentError ctx failLabel msg =" "def currentError {ρ σ : Type} (ctx : Ctx ρ) (failLabel msg : Option Text) : ST σ ParseError :="
      , one "  readSTRef (ctxFail ctx) >>= \\case" "  readSTRef (ctxFail ctx) >>= fun"
      , one "    NoFailure -> pure (ParseError (posAt ctx 0) S.empty failLabel msg)" "    | NoFailure => pure (ParseError.mk (posAt ctx 0) S.empty failLabel msg)"
      , one "    Failure i xs -> pure (ParseError (posAt ctx i) xs failLabel msg)" "    | Failure.Failure i xs => pure (ParseError.mk (posAt ctx i) xs failLabel msg)" ], [])
  , ("newCtx cfg mkStore input =",
      [ one "newCtx cfg mkStore input = do" "def newCtx {ρ σ : Type} (cfg : Config) (mkStore : ST σ ρ) (input : Text) : ST σ (Ctx ρ) := do"
      , one "  st <- mkStore" "  let st ← mkStore"
      , one "  fref <- newSTRef NoFailure" "  let _fref ← newFailRef NoFailure"
      , one "  errs <- newSTRef (ErrLog 0 [])" "  let _errs ← newErrorsRef (ErrLog.ErrLog 0 [])"
      , one "  logs <- newSTRef []" "  let _logs ← newLogsRef []"
      , one "  deps <- newSTRef IS.empty" "  let _deps ← newDepsRef IS.empty"
      , one "  depth <- newSTRef 0" "  let _depth ← newDepthRef 0"
      , one "  stats <- newSTRef emptyStats" "  let _stats ← newStatsRef emptyStats"
      , drop' "  win <- newSTRef maxBound"
      , one "  pure" "  pure"
      , drop' "    Ctx"
      , one "      { ctxInput = input" "      { ctxInput := input"
      , one "      , ctxLen = TU.lengthWord8 input" "        ctxLen := TU.lengthWord8 input"
      , one "      , ctxStore = st" "        ctxStore := st"
      -- R1: the refs are the fixed fields allocated above.
      , drop' "      , ctxFail = fref", drop' "      , ctxErrors = errs", drop' "      , ctxDeps = deps"
      , drop' "      , ctxDepth = depth", drop' "      , ctxLogs = logs", drop' "      , ctxStats = stats"
      , one "      , ctxConfig = cfg" "        ctxConfig := cfg"
      -- R4: positions are kept as byte offsets.
      , drop' "      , ctxLines = lineIndex input"
      , drop' "      , ctxWindow = win"
      , one "      }" "      }" ], [])
  , ("runParser cfg mkStore start input =",
      [ (["runParser cfg mkStore start input = runST $ do"],
         [ "def runParser {ρ σ α : Type} (cfg : Config) (mkStore : ST σ ρ) (start : P ρ σ α) (input : Text) :"
         , "    World σ → Option (Except ParseError α × Stats) := runST <| do" ])
      , one "  ctx <- newCtx cfg {cfgRecover = False} mkStore input" "  let ctx ← newCtx { cfg with cfgRecover := false } mkStore input"
      , ( [ "  r <- ST $ \\s ->"
          , "    case unP start ctx 0# s of"
          , "      (# s', (# (# j#, x #) | | #) #) -> (# s', Ok (I# j#) x #)"
          , "      (# s', (# | (# #) | #) #) -> (# s', Fail #)"
          , "      (# s', (# | | (# ti#, l, m #) #) #) -> (# s', Throw (I# ti#) l m #)" ],
          ["  let r ← unP start ctx 0"] )
      , one "  res <- case r of" "  let res ← match r with"
      , (["    Ok j x | j == ctxLen ctx -> pure (Right x)", "    Ok j _ -> do"],
         ["    | Ok j x => if j == ctxLen ctx then pure (Except.ok x) else do"])
      , one "      mergeFail ctx (Failure j (S.singleton ExpectedEnd))" "      mergeFail ctx (Failure.Failure j (S.singleton ExpectedEnd))"
      , one "      Left <$> currentError ctx Nothing Nothing" "      Except.error <$> currentError ctx none none"
      , one "    Throw _ l m -> Left <$> currentError ctx (Just l) m" "    | Throw _ l m => Except.error <$> currentError ctx (some l) m"
      , one "    Fail -> Left <$> currentError ctx Nothing Nothing" "    | Fail => Except.error <$> currentError ctx none none"
      , one "  s <- readSTRef (ctxStats ctx)" "  let s ← readSTRef (ctxStats ctx)"
      , one "  pure (res, s)" "  pure (res, s)" ], [])
  , ("lit s orig =",
      [ ( [ "lit s orig ="
          , "  let !(Text tarr toff n@(I# n#)) = T.pack s"
          , "      expected = ExpectedLiteral (T.pack orig)"
          , "      -- Compare the bytes in place, without slicing the input."
          , "      matchesAt (Text arr off len) i = i + n <= len && go 0"
          , "        where"
          , "          go k"
          , "            | k == n = True"
          , "            | TA.unsafeIndex arr (off + i + k) == TA.unsafeIndex tarr (toff + k) = go (k + 1)"
          , "            | otherwise = False"
          , "   in P $ \\c i# s0 ->"
          , "        if matchesAt (ctxInput c) (I# i#)"
          , "          then (# s0, (# (# i# +# n#, () #) | | #) #)"
          , "          else case runST# (failAt c (I# i#) expected) s0 of"
          , "            (# s1, () #) -> (# s1, (# | (# #) | #) #)" ],
          [ "def lit {ρ σ : Type} (s orig : String) : P ρ σ Unit := fun c i =>"
          , "  if matchesAt (ctxInput c) i"
          , "    then pure (Ok (i + n) ())"
          , "    else failAt c i expected"
          , "  where"
          , "    tarr : ByteArray := (T.pack s).toUTF8"
          , "    toff : Nat := 0"
          , "    n : Nat := TU.lengthWord8 (T.pack s)"
          , "    expected : Expected := ExpectedLiteral (T.pack orig)"
          , "    matchesAt (input : Text) (i : Nat) : Bool := decide (i + n ≤ TU.lengthWord8 input) && go input.toUTF8 0 i 0"
          , "    go (arr : ByteArray) (off i k : Nat) : Bool :="
          , "      if k == n then true"
          , "      else if h : k < n then if TA.unsafeIndex arr (off + i + k) == TA.unsafeIndex tarr (toff + k) then go arr off i (k + 1)"
          , "        else false"
          , "      else false"
          , "    termination_by lit.n s - k" ] ) ], [])
  , ("cls ranges orig =",
      [ ( [ "cls ranges orig ="
          , "  let expected = ExpectedClass (T.pack orig)"
          , "   in P $ \\c i# s0 ->"
          , "        let i = I# i#"
          , "         in if i < ctxLen c"
          , "              then"
          , "                let !(TU.Iter ch (I# d#)) = TU.iter (ctxInput c) i"
          , "                 in if any (\\(a, b) -> a <= ch && ch <= b) ranges"
          , "                      then (# s0, (# (# i# +# d#, () #) | | #) #)"
          , "                      else case runST# (failAt c i expected) s0 of"
          , "                        (# s1, () #) -> (# s1, (# | (# #) | #) #)"
          , "              else case runST# (failAt c i expected) s0 of"
          , "                (# s1, () #) -> (# s1, (# | (# #) | #) #)" ],
          [ "def cls {ρ σ : Type} (ranges : List (Char × Char)) (orig : String) : P ρ σ Unit := fun c i =>"
          , "  if i < ctxLen c"
          , "    then"
          , "      let ⟨ch, d⟩ := TU.iter (ctxInput c) i"
          , "      if ranges.any (fun (a, b) => decide (a ≤ ch) && decide (ch ≤ b))"
          , "            then pure (Ok (i + d) ())"
          , "            else failAt c i expected"
          , "    else failAt c i expected"
          , "  where"
          , "    expected : Expected := ExpectedClass (T.pack orig)" ] ) ], [])
  , ("anyChar = ",
      [ ( [ "anyChar = P $ \\c i# s0 ->"
          , "  let i = I# i#"
          , "   in if i < ctxLen c"
          , "        then let !(TU.Iter _ (I# d#)) = TU.iter (ctxInput c) i in (# s0, (# (# i# +# d#, () #) | | #) #)"
          , "        else case runST# (failAt c i ExpectedAny) s0 of"
          , "          (# s1, () #) -> (# s1, (# | (# #) | #) #)" ],
          [ "def anyChar {ρ σ : Type} : P ρ σ Unit := fun c i =>"
          , "  if i < ctxLen c"
          , "    then let ⟨_, d⟩ := TU.iter (ctxInput c) i; pure (Ok (i + d) ())"
          , "    else failAt c i ExpectedAny" ] ) ], [])
  , ("choice ps =",
      [ ( [ "choice ps = P $ \\c i# s0 ->"
          , "  let !i = I# i#"
          , "   in case enterWindow# c i s0 of"
          , "        (# sW, savedWin #) ->"
          , "          if cfgRecover (ctxConfig c)"
          , "            then case runST# (readSTRef (ctxErrors c)) sW of"
          , "              (# s1, saved #) ->"
          , "                let go [] s ="
          , "                      case leaveWindow# c i savedWin s of"
          , "                        (# s', () #) -> (# s', (# | (# #) | #) #)"
          , "                    go [p] s ="
          , "                      case leaveWindow# c i savedWin s of"
          , "                        (# s', () #) -> unP p c i# s'"
          , "                    go (p : rest) s ="
          , "                      case unP p c i# s of"
          , "                        (# s', r@(# (# _, _ #) | | #) #) ->"
          , "                          case leaveWindow# c i savedWin s' of"
          , "                            (# s'', () #) -> (# s'', r #)"
          , "                        (# s', (# | (# #) | #) #) ->"
          , "                          case runST# (writeSTRef (ctxErrors c) saved) s' of"
          , "                            (# s'', () #) -> go rest s''"
          , "                        (# s', r@(# | | _ #) #) ->"
          , "                          case runST# (writeSTRef (ctxErrors c) saved) s' of"
          , "                            (# s'', () #) ->"
          , "                              case leaveWindow# c i savedWin s'' of"
          , "                                (# s''', () #) -> (# s''', r #)"
          , "                 in go ps s1"
          , "            else"
          , "              let go [] s ="
          , "                    case leaveWindow# c i savedWin s of"
          , "                      (# s', () #) -> (# s', (# | (# #) | #) #)"
          , "                  go [p] s ="
          , "                    case leaveWindow# c i savedWin s of"
          , "                      (# s', () #) -> unP p c i# s'"
          , "                  go (p : rest) s ="
          , "                    case unP p c i# s of"
          , "                      (# s', r@(# (# _, _ #) | | #) #) ->"
          , "                        case leaveWindow# c i savedWin s' of"
          , "                          (# s'', () #) -> (# s'', r #)"
          , "                      (# s', (# | (# #) | #) #) -> go rest s'"
          , "                      (# s', r@(# | | _ #) #) ->"
          , "                        case leaveWindow# c i savedWin s' of"
          , "                          (# s'', () #) -> (# s'', r #)"
          , "               in go ps sW" ],
          [ "def choice {ρ σ α : Type} (ps : List (P ρ σ α)) : P ρ σ α := fun c i => do"
          , "  let saved ← saveErrors c"
          , "  let rec go : List (P ρ σ α) → ST σ (Res α)"
          , "    | [] => pure Fail"
          , "    | p :: rest =>"
          , "        unP p c i >>= fun"
          , "          | r@(Ok ..) => pure r"
          , "          | Fail => restoreErrors c saved >>= fun _ => go rest"
          , "          | r => restoreErrors c saved >>= fun _ => pure r"
          , "  go ps" ] )
      , drop' "choice [] = P $ \\_ _ s0 -> (# s0, (# | (# #) | #) #)"
      , drop' "choice [p] = p" ], [])
  , ("many p =",
      [ ( [ "many p = P $ \\c i# s0 ->"
          , "  let !startI = I# i#"
          , "   in case runST# (readSTRef (ctxWindow c)) s0 of"
          , "        (# sW, savedWin #) ->"
          , "          if cfgRecover (ctxConfig c)"
          , "            then"
          , "              let go :: Int# -> [a] -> State# s -> (# State# s, Res# [a] #)"
          , "                  go j# acc s ="
          , "                    case (if I# j# < savedWin then runST# (writeSTRef (ctxWindow c) (I# j#)) s else (# s, () #)) of"
          , "                      (# s0', () #) ->"
          , "                        case runST# (readSTRef (ctxErrors c)) s0' of"
          , "                          (# s1, saved #) ->"
          , "                            case unP p c j# s1 of"
          , "                              (# s2, (# (# k#, x #) | | #) #)"
          , "                                | I# k# > I# j# -> go k# (x : acc) s2"
          , "                                | otherwise ->"
          , "                                    case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                                      (# s3, () #) ->"
          , "                                        case leaveWindow# c startI savedWin s3 of"
          , "                                          (# s4, () #) -> (# s4, (# (# j#, reverse acc #) | | #) #)"
          , "                              (# s2, (# | (# #) | #) #) ->"
          , "                                case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                                  (# s3, () #) ->"
          , "                                    case leaveWindow# c startI savedWin s3 of"
          , "                                      (# s4, () #) -> (# s4, (# (# j#, reverse acc #) | | #) #)"
          , "                              (# s2, (# | | err #) #) ->"
          , "                                case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                                  (# s3, () #) ->"
          , "                                    case leaveWindow# c startI savedWin s3 of"
          , "                                      (# s4, () #) -> (# s4, (# | | err #) #)"
          , "               in go i# [] sW"
          , "            else"
          , "              let go :: Int# -> [a] -> State# s -> (# State# s, Res# [a] #)"
          , "                  go j# acc s ="
          , "                    case (if I# j# < savedWin then runST# (writeSTRef (ctxWindow c) (I# j#)) s else (# s, () #)) of"
          , "                      (# s0', () #) ->"
          , "                        case unP p c j# s0' of"
          , "                          (# s1, (# (# k#, x #) | | #) #)"
          , "                            | I# k# > I# j# -> go k# (x : acc) s1"
          , "                            | otherwise ->"
          , "                                case leaveWindow# c startI savedWin s1 of"
          , "                                  (# s2, () #) -> (# s2, (# (# j#, reverse acc #) | | #) #)"
          , "                          (# s1, (# | (# #) | #) #) ->"
          , "                            case leaveWindow# c startI savedWin s1 of"
          , "                              (# s2, () #) -> (# s2, (# (# j#, reverse acc #) | | #) #)"
          , "                          (# s1, (# | | err #) #) ->"
          , "                            case leaveWindow# c startI savedWin s1 of"
          , "                              (# s2, () #) -> (# s2, (# | | err #) #)"
          , "               in go i# [] sW" ],
          [ "def manyGo {ρ σ α : Type} (p : P ρ σ α) (c : Ctx ρ) (j : Nat) (acc : List α) : ST σ (Res (List α)) := do"
          , "  let saved ← saveErrors c"
          , "  unP p c j >>= fun"
          , "    | Ok k x => if k > j then manyGo p c k (x :: acc) else restoreErrors c saved >>= fun _ => pure (Ok j acc.reverse)"
          , "    | Throw t l m => restoreErrors c saved >>= fun _ => pure (Throw t l m)"
          , "    | _ => restoreErrors c saved >>= fun _ => pure (Ok j acc.reverse)"
          , "partial_fixpoint"
          , ""
          , "def many {ρ σ α : Type} (p : P ρ σ α) : P ρ σ (List α) := fun c i => manyGo p c i []" ] ) ], [])
  , ("skipMany p =",
      [ ( [ "skipMany p = P $ \\c i# s0 ->"
          , "  let !startI = I# i#"
          , "   in case runST# (readSTRef (ctxWindow c)) s0 of"
          , "        (# sW, savedWin #) ->"
          , "          if cfgRecover (ctxConfig c)"
          , "            then"
          , "              let go :: Int# -> State# s -> (# State# s, Res# () #)"
          , "                  go j# s ="
          , "                    case (if I# j# < savedWin then runST# (writeSTRef (ctxWindow c) (I# j#)) s else (# s, () #)) of"
          , "                      (# s0', () #) ->"
          , "                        case runST# (readSTRef (ctxErrors c)) s0' of"
          , "                          (# s1, saved #) ->"
          , "                            case unP p c j# s1 of"
          , "                              (# s2, (# (# k#, _ #) | | #) #)"
          , "                                | I# k# > I# j# -> go k# s2"
          , "                                | otherwise ->"
          , "                                    case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                                      (# s3, () #) ->"
          , "                                        case leaveWindow# c startI savedWin s3 of"
          , "                                          (# s4, () #) -> (# s4, (# (# j#, () #) | | #) #)"
          , "                              (# s2, (# | (# #) | #) #) ->"
          , "                                case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                                  (# s3, () #) ->"
          , "                                    case leaveWindow# c startI savedWin s3 of"
          , "                                      (# s4, () #) -> (# s4, (# (# j#, () #) | | #) #)"
          , "                              (# s2, (# | | err #) #) ->"
          , "                                case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                                  (# s3, () #) ->"
          , "                                    case leaveWindow# c startI savedWin s3 of"
          , "                                      (# s4, () #) -> (# s4, (# | | err #) #)"
          , "               in go i# sW"
          , "            else"
          , "              let go :: Int# -> State# s -> (# State# s, Res# () #)"
          , "                  go j# s ="
          , "                    case (if I# j# < savedWin then runST# (writeSTRef (ctxWindow c) (I# j#)) s else (# s, () #)) of"
          , "                      (# s0', () #) ->"
          , "                        case unP p c j# s0' of"
          , "                          (# s1, (# (# k#, _ #) | | #) #)"
          , "                            | I# k# > I# j# -> go k# s1"
          , "                            | otherwise ->"
          , "                                case leaveWindow# c startI savedWin s1 of"
          , "                                  (# s2, () #) -> (# s2, (# (# j#, () #) | | #) #)"
          , "                          (# s1, (# | (# #) | #) #) ->"
          , "                            case leaveWindow# c startI savedWin s1 of"
          , "                              (# s2, () #) -> (# s2, (# (# j#, () #) | | #) #)"
          , "                          (# s1, (# | | err #) #) ->"
          , "                            case leaveWindow# c startI savedWin s1 of"
          , "                              (# s2, () #) -> (# s2, (# | | err #) #)"
          , "               in go i# sW" ],
          [ "def skipManyGo {ρ σ α : Type} (p : P ρ σ α) (c : Ctx ρ) (j : Nat) : ST σ (Res Unit) := do"
          , "  let saved ← saveErrors c"
          , "  unP p c j >>= fun"
          , "    | Ok k _ => if k > j then skipManyGo p c k else restoreErrors c saved >>= fun _ => pure (Ok j ())"
          , "    | Throw t l m => restoreErrors c saved >>= fun _ => pure (Throw t l m)"
          , "    | _ => restoreErrors c saved >>= fun _ => pure (Ok j ())"
          , "partial_fixpoint"
          , ""
          , "def skipMany {ρ σ α : Type} (p : P ρ σ α) : P ρ σ Unit := fun c i => skipManyGo p c i" ] ) ], [])
  , ("many1 p =",
      [ (["many1 p = (:) <$> p <*> many p"],
         ["def many1 {ρ σ α : Type} (p : P ρ σ α) : P ρ σ (List α) := apP (fmapP List.cons p) (many p)"]) ], [])
  , ("skipMany1 p =",
      [ (["skipMany1 p = p >> skipMany p"],
         ["def skipMany1 {ρ σ α : Type} (p : P ρ σ α) : P ρ σ Unit := bindP p fun _ => skipMany p"]) ], [])
  , ("optional p =",
      [ ( [ "optional p = P $ \\c i# s0 ->"
          , "  let !i = I# i#"
          , "   in case enterWindow# c i s0 of"
          , "        (# sW, savedWin #) ->"
          , "          if cfgRecover (ctxConfig c)"
          , "            then case runST# (readSTRef (ctxErrors c)) sW of"
          , "              (# s1, saved #) ->"
          , "                case unP p c i# s1 of"
          , "                  (# s2, (# (# j#, x #) | | #) #) ->"
          , "                    case leaveWindow# c i savedWin s2 of"
          , "                      (# s3, () #) -> (# s3, (# (# j#, Just x #) | | #) #)"
          , "                  (# s2, (# | (# #) | #) #) ->"
          , "                    case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                      (# s3, () #) ->"
          , "                        case leaveWindow# c i savedWin s3 of"
          , "                          (# s4, () #) -> (# s4, (# (# i#, Nothing #) | | #) #)"
          , "                  (# s2, (# | | err #) #) ->"
          , "                    case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                      (# s3, () #) ->"
          , "                        case leaveWindow# c i savedWin s3 of"
          , "                          (# s4, () #) -> (# s4, (# | | err #) #)"
          , "            else case unP p c i# sW of"
          , "              (# s1, (# (# j#, x #) | | #) #) ->"
          , "                case leaveWindow# c i savedWin s1 of"
          , "                  (# s2, () #) -> (# s2, (# (# j#, Just x #) | | #) #)"
          , "              (# s1, (# | (# #) | #) #) ->"
          , "                case leaveWindow# c i savedWin s1 of"
          , "                  (# s2, () #) -> (# s2, (# (# i#, Nothing #) | | #) #)"
          , "              (# s1, (# | | err #) #) ->"
          , "                case leaveWindow# c i savedWin s1 of"
          , "                  (# s2, () #) -> (# s2, (# | | err #) #)" ],
          [ "def optional {ρ σ α : Type} (p : P ρ σ α) : P ρ σ (Option α) := fun c i => do"
          , "  let saved ← saveErrors c"
          , "  unP p c i >>= fun"
          , "    | Ok j x => pure (Ok j (some x))"
          , "    | Fail => restoreErrors c saved >>= fun _ => pure (Ok i none)"
          , "    | r => restoreErrors c saved >>= fun _ => pure (failed r)" ] ) ], [])
  , ("skipOptional p =",
      [ (["skipOptional p = () <$ optional p"],
         ["def skipOptional {ρ σ α : Type} (p : P ρ σ α) : P ρ σ Unit := fmapP (fun _ => ()) (optional p)"]) ], [])
  , ("andP p =",
      [ ( [ "andP p = P $ \\c i# s0 ->"
          , "  let !i = I# i#"
          , "   in case enterWindow# c i s0 of"
          , "        (# sW, savedWin #) ->"
          , "          if cfgRecover (ctxConfig c)"
          , "            then case runST# (readSTRef (ctxErrors c)) sW of"
          , "              (# s1, saved #) ->"
          , "                case unP p c i# s1 of"
          , "                  (# s2, (# (# _, _ #) | | #) #) ->"
          , "                    case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                      (# s3, () #) ->"
          , "                        case leaveWindow# c i savedWin s3 of"
          , "                          (# s4, () #) -> (# s4, (# (# i#, () #) | | #) #)"
          , "                  (# s2, (# | (# #) | #) #) ->"
          , "                    case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                      (# s3, () #) ->"
          , "                        case leaveWindow# c i savedWin s3 of"
          , "                          (# s4, () #) -> (# s4, (# | (# #) | #) #)"
          , "                  (# s2, (# | | _ #) #) ->"
          , "                    case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                      (# s3, () #) ->"
          , "                        case leaveWindow# c i savedWin s3 of"
          , "                          (# s4, () #) -> (# s4, (# | (# #) | #) #)"
          , "            else case unP p c i# sW of"
          , "              (# s1, (# (# _, _ #) | | #) #) ->"
          , "                case leaveWindow# c i savedWin s1 of"
          , "                  (# s2, () #) -> (# s2, (# (# i#, () #) | | #) #)"
          , "              (# s1, (# | (# #) | #) #) ->"
          , "                case leaveWindow# c i savedWin s1 of"
          , "                  (# s2, () #) -> (# s2, (# | (# #) | #) #)"
          , "              (# s1, (# | | _ #) #) ->"
          , "                case leaveWindow# c i savedWin s1 of"
          , "                  (# s2, () #) -> (# s2, (# | (# #) | #) #)" ],
          [ "def andP {ρ σ α : Type} (p : P ρ σ α) : P ρ σ Unit := fun c i => do"
          , "  let saved ← saveErrors c"
          , "  let r ← unP p c i"
          , "  restoreErrors c saved"
          , "  match r with"
          , "    | Ok _ _ => pure (Ok i ())"
          , "    | _ => pure Fail" ] ) ], [])
  , ("notP p =",
      [ one "notP p = P $ \\c i# s0 ->" "def notP {ρ σ α : Type} (p : P ρ σ α) : P ρ σ Unit := fun c i => do"
      , drop' "  let !i = I# i#"
      , drop' "   in case enterWindow# c i s0 of"
      , drop' "        (# sW, savedWin #) ->"
      , one "          case runST# (readSTRef (ctxFail c)) sW of" "  let saved ← readSTRef (ctxFail c)"
      , drop' "            (# s1, saved #) ->"
      , ( [ "              if cfgRecover (ctxConfig c)"
          , "                then case runST# (readSTRef (ctxErrors c)) s1 of"
          , "                  (# s2, savedErrors #) ->"
          , "                    case unP p c i# s2 of"
          , "                      (# s3, (# (# _, _ #) | | #) #) ->"
          , "                        case runST# (writeSTRef (ctxFail c) saved >> writeSTRef (ctxErrors c) savedErrors) s3 of"
          , "                          (# s4, () #) ->"
          , "                            case leaveWindow# c i savedWin s4 of"
          , "                              (# s5, () #) -> (# s5, (# | (# #) | #) #)"
          , "                      (# s3, (# | (# #) | #) #) ->"
          , "                        case runST# (writeSTRef (ctxFail c) saved >> writeSTRef (ctxErrors c) savedErrors) s3 of"
          , "                          (# s4, () #) ->"
          , "                            case leaveWindow# c i savedWin s4 of"
          , "                              (# s5, () #) -> (# s5, (# (# i#, () #) | | #) #)"
          , "                      (# s3, (# | | _ #) #) ->"
          , "                        case runST# (writeSTRef (ctxFail c) saved >> writeSTRef (ctxErrors c) savedErrors) s3 of"
          , "                          (# s4, () #) ->"
          , "                            case leaveWindow# c i savedWin s4 of"
          , "                              (# s5, () #) -> (# s5, (# (# i#, () #) | | #) #)"
          , "                else case unP p c i# s1 of"
          , "                  (# s2, (# (# _, _ #) | | #) #) ->" ],
          [ "  let savedErrors ← saveErrors c"
          , "  let r ← unP p c i" ] )
      , one "                    case runST# (writeSTRef (ctxFail c) saved) s2 of" "  writeSTRef (ctxFail c) saved"
      , ( [ "                      (# s3, () #) ->"
          , "                        case leaveWindow# c i savedWin s3 of"
          , "                          (# s4, () #) -> (# s4, (# | (# #) | #) #)"
          , "                  (# s2, (# | (# #) | #) #) ->"
          , "                    case runST# (writeSTRef (ctxFail c) saved) s2 of"
          , "                      (# s3, () #) ->"
          , "                        case leaveWindow# c i savedWin s3 of"
          , "                          (# s4, () #) -> (# s4, (# (# i#, () #) | | #) #)"
          , "                  (# s2, (# | | _ #) #) ->"
          , "                    case runST# (writeSTRef (ctxFail c) saved) s2 of"
          , "                      (# s3, () #) ->"
          , "                        case leaveWindow# c i savedWin s3 of"
          , "                          (# s4, () #) -> (# s4, (# (# i#, () #) | | #) #)" ],
          [ "  restoreErrors c savedErrors"
          , "  match r with"
          , "    | Ok _ _ => pure Fail"
          , "    | _ => pure (Ok i ())" ] ) ], [])
  , ("countEval c name i =",
      [ one "countEval c name i =" "def countEval {ρ σ : Type} (c : Ctx ρ) (name : Text) (i : Nat) : ST σ Unit :="
      , one "  when (cfgCount (ctxConfig c)) $" "  when (cfgCount (ctxConfig c)) <|"
      , one "    modifySTRef' (ctxStats c) $ \\st ->" "    modifySTRef' (ctxStats c) <| fun st =>"
      , one "      st {statsEvaluations = M.insertWith (+) (name, i) 1 (statsEvaluations st)}"
            "      { st with statsEvaluations := M.insertWith (· + ·) (name, i) 1 (statsEvaluations st) }" ], [])
  , ("bumpEntries c name d =",
      [ one "bumpEntries c name d =" "def bumpEntries {ρ σ : Type} (c : Ctx ρ) (name : Text) (d : Int) : ST σ Unit :="
      , one "  when (cfgCount (ctxConfig c)) $" "  when (cfgCount (ctxConfig c)) <|"
      , one "    modifySTRef' (ctxStats c) $ \\st ->" "    modifySTRef' (ctxStats c) <| fun st =>"
      , one "      st" "      { st with"
      , one "        { statsMemoEntries = statsMemoEntries st + d" "        statsMemoEntries := statsMemoEntries st + d"
      , one "        , statsEntriesByRule = M.insertWith (+) name d (statsEntriesByRule st)" "        statsEntriesByRule := M.insertWith (· + ·) name d (statsEntriesByRule st)"
      , one "        }" "      }" ], [])
  , ("appendSlice _ (ErrSlice 0 _)",
      [ (["appendSlice _ (ErrSlice 0 _) = pure ()"], ["def appendSlice {ρ σ : Type} : Ctx ρ → ErrSlice → ST σ Unit", "  | _, ErrSlice.ErrSlice 0 _ => pure ()"])
      , one "appendSlice c (ErrSlice k xs) = modifySTRef' (ctxErrors c) (\\(ErrLog n ys) -> ErrLog (n + k) (take k xs ++ ys))"
            "  | c, ErrSlice.ErrSlice k xs => modifySTRef' (ctxErrors c) (fun | ErrLog.ErrLog n ys => ErrLog.ErrLog (n + k) (xs.take k ++ ys))" ], [])
  , ("evalBody# c name i@(I# i#) body s0 =",
      [ one "evalBody# c name i@(I# i#) body s0 =" "def evalBody {ρ σ α : Type} (c : Ctx ρ) (name : Text) (i : Nat) (body : P ρ σ α) : ST σ (Res α × Failure × ErrSlice × IntSet) := do"
      , one "  case (if cfgCount (ctxConfig c) then runST# (countEval c name i) s0 else (# s0, () #)) of" "  countEval c name i"
      , drop' "    (# s1, () #) ->"
      , one "      case runST# (readSTRef (ctxFail c)) s1 of" "  let saved ← readSTRef (ctxFail c)"
      , drop' "        (# s2, saved #) ->"
      , one "          case runST# (writeSTRef (ctxFail c) NoFailure) s2 of" "  writeSTRef (ctxFail c) NoFailure"
      , drop' "            (# s3, () #) ->"
      , ( [ "              case runST# (readSTRef (ctxDepth c)) s3 of"
          , "                (# s4, depth #) ->"
          , "                  if depth > 0"
          , "                    then case runST# (readSTRef (ctxDeps c)) s4 of"
          , "                      (# s', savedDeps #) ->"
          , "                        case runST# (writeSTRef (ctxDeps c) IS.empty) s' of"
          , "                          (# s5, () #) ->"
          , "                            if cfgRecover (ctxConfig c)"
          , "                              then case runST# (readSTRef (ctxErrors c)) s5 of"
          , "                                (# s6, before@(ErrLog old _) #) ->"
          , "                                  case unP body c i# s6 of"
          , "                                    (# s7, r #) ->"
          , "                                      case runST# (readSTRef (ctxFail c)) s7 of"
          , "                                        (# s8, f #) ->"
          , "                                          case runST# (writeSTRef (ctxFail c) (mergeFailure saved f)) s8 of"
          , "                                            (# s9, () #) ->"
          , "                                              case runST# (readSTRef (ctxDeps c)) s9 of"
          , "                                                (# s9', d' #) ->"
          , "                                                  case runST# (writeSTRef (ctxDeps c) (IS.union savedDeps d')) s9' of"
          , "                                                    (# s10, () #) ->"
          , "                                                      case r of"
          , "                                                        (# (# _, _ #) | | #) ->"
          , "                                                          case runST# (readSTRef (ctxErrors c)) s10 of"
          , "                                                            (# s11, ErrLog now xs #) ->"
          , "                                                              let !new = if now == old then noErrors else ErrSlice (now - old) xs"
          , "                                                               in (# s11, r, f, new, d' #)"
          , "                                                        _ ->"
          , "                                                          case runST# (writeSTRef (ctxErrors c) before) s10 of"
          , "                                                            (# s11, () #) -> (# s11, r, f, noErrors, d' #)"
          , "                              else case unP body c i# s5 of"
          , "                                (# s6, r #) ->"
          , "                                  case runST# (readSTRef (ctxFail c)) s6 of"
          , "                                    (# s7, f #) ->"
          , "                                      case runST# (writeSTRef (ctxFail c) (mergeFailure saved f)) s7 of"
          , "                                        (# s8, () #) ->"
          , "                                          case runST# (readSTRef (ctxDeps c)) s8 of"
          , "                                            (# s8', d' #) ->"
          , "                                              case runST# (writeSTRef (ctxDeps c) (IS.union savedDeps d')) s8' of"
          , "                                                (# s9, () #) -> (# s9, r, f, noErrors, d' #)"
          , "                    else"
          , "                      if cfgRecover (ctxConfig c)"
          , "                        then case runST# (readSTRef (ctxErrors c)) s4 of"
          , "                          (# s6, before@(ErrLog old _) #) ->"
          , "                            case unP body c i# s6 of"
          , "                              (# s7, r #) ->"
          , "                                case runST# (readSTRef (ctxFail c)) s7 of"
          , "                                  (# s8, f #) ->"
          , "                                    case runST# (writeSTRef (ctxFail c) (mergeFailure saved f)) s8 of"
          , "                                      (# s9, () #) ->"
          , "                                        case r of"
          , "                                          (# (# _, _ #) | | #) ->"
          , "                                            case runST# (readSTRef (ctxErrors c)) s9 of"
          , "                                              (# s11, ErrLog now xs #) ->"
          , "                                                let !new = if now == old then noErrors else ErrSlice (now - old) xs"
          , "                                                 in (# s11, r, f, new, IS.empty #)"
          , "                                          _ ->"
          , "                                            case runST# (writeSTRef (ctxErrors c) before) s9 of"
          , "                                              (# s11, () #) -> (# s11, r, f, noErrors, IS.empty #)"
          , "                        else case unP body c i# s4 of"
          , "                          (# s6, r #) ->"
          , "                            case runST# (readSTRef (ctxFail c)) s6 of"
          , "                              (# s7, f #) ->"
          , "                                case runST# (writeSTRef (ctxFail c) (mergeFailure saved f)) s7 of"
          , "                                  (# s8, () #) -> (# s8, r, f, noErrors, IS.empty #)" ],
          [ "  let savedDeps ← readSTRef (ctxDeps c)"
          , "  writeSTRef (ctxDeps c) IS.empty"
          , "  let before ← saveErrors c"
          , "  let r ← unP body c i"
          , "  let f ← readSTRef (ctxFail c)"
          , "  writeSTRef (ctxFail c) (mergeFailure saved f)"
          , "  let d ← readSTRef (ctxDeps c)"
          , "  writeSTRef (ctxDeps c) (IS.union savedDeps d)"
          , "  let new ← match r with"
          , "    | Ok .. => newErrors c before"
          , "    | _ => (fun _ => noErrors) <$> restoreErrors c before"
          , "  pure (r, f, new, d)" ] ) ], monotoneEvalBody)
  , ("replay# c entry s0 =",
      [ ( [ "replay# c entry s0 ="
          , "  case entry of"
          , "    EntryOkPure (I# j#) x -> (# s0, (# (# j#, x #) | | #) #)"
          , "    EntryFailEmpty -> (# s0, (# | (# #) | #) #)"
          , "    _ ->"
          , "      let (f, d) = case entry of"
          , "            EntryOk _ _ f' -> (f', IS.empty)"
          , "            EntryOkFull _ _ f' _ d' -> (f', d')"
          , "            EntryFailPure f' -> (f', IS.empty)"
          , "            EntryFail f' d' -> (f', d')"
          , "            EntryThrow _ _ _ f' d' -> (f', d')" ],
          [ "def replay {ρ σ α : Type} (c : Ctx ρ) (entry : Entry α) : ST σ (Res α) := do"
          , "  let ⟨r, f, errs, d⟩ := entry" ] )
      , one "       in case runST# (mergeFail c f) s0 of" "  mergeFail c f"
      , ( [ "            (# s1, () #) ->"
          , "              case (if IS.null d then (# s1, () #) else runST# (modifySTRef' (ctxDeps c) (IS.union d)) s1) of"
          , "                (# s2, () #) ->"
          , "                  case entry of"
          , "                    EntryOk (I# j#) x _ -> (# s2, (# (# j#, x #) | | #) #)"
          , "                    EntryOkFull (I# j#) x _ errs _ ->"
          , "                      case runST# (appendSlice c errs) s2 of"
          , "                        (# s3, () #) -> (# s3, (# (# j#, x #) | | #) #)"
          , "                    EntryFailPure _ -> (# s2, (# | (# #) | #) #)"
          , "                    EntryFail _ _ -> (# s2, (# | (# #) | #) #)"
          , "                    EntryThrow (I# ti#) l m _ _ -> (# s2, (# | | (# ti#, l, m #) #) #)" ],
          [ "  when (not (IS.null d)) (modifySTRef' (ctxDeps c) (IS.union d))"
          , "  match r with"
          , "    | Ok .. => appendSlice c errs"
          , "    | _ => pure ()"
          , "  pure r" ] ) ], [])
  , ("logUndo c deps undo =",
      [ one "logUndo c deps undo =" "def logUndo {ρ σ : Type} (c : Ctx ρ) (deps : IntSet) (_undo : ST σ Unit) : ST σ Unit :="
      , one "  when (not (IS.null deps) || cfgDiscardAll (ctxConfig c)) $" "  when (not (IS.null deps) || cfgDiscardAll (ctxConfig c)) <|"
      , one "    readSTRef (ctxLogs c) >>= \\case" "    readSTRef (ctxLogs c) >>= fun"
      -- R5: the undo action is erased.
      , one "      l : ls -> writeSTRef (ctxLogs c) (((deps, undo) : l) : ls)" "      | l :: ls => writeSTRef (ctxLogs c) (((deps, ()) :: l) :: ls)"
      , one "      [] -> pure ()" "      | [] => pure ()" ], [])
  , ("memo sel rawName body =",
      [ ( [ "memo sel rawName body ="
          , "  let name = T.pack rawName"
          , "   in P $ \\c i# s0 ->"
          , "        let i = I# i#"
          , "         in if not (cfgMemo (ctxConfig c))"
          , "              then case evalBody# c name i body s0 of"
          , "                (# s1, r, _, _, _ #) -> (# s1, r #)"
          , "              else"
          , "                let t = sel (ctxStore c)"
          , "                 in chunkLookupRes#"
          , "                      t"
          , "                      i"
          , "                      s0"
          , "                      ( \\s1 ->"
          , "                          case evalBody# c name i body s1 of"
          , "                            (# s2, r, f, errs, d #) ->"
          , "                              let !entry = mkEntry r f errs d"
          , "                               in case pruneWindow# c t i s2 of"
          , "                                    (# s2', () #) ->"
          , "                                      case chunkInsert# t i entry s2' of"
          , "                                        (# s3, () #) ->"
          , "                                          case (if cfgCount (ctxConfig c) then runST# (bumpEntries c name 1) s3 else (# s3, () #)) of"
          , "                                            (# s4, () #) ->"
          , "                                              case (if not (IS.null d) || cfgDiscardAll (ctxConfig c) then runST# (logUndo c d (chunkDelete t i >> bumpEntries c name (-1))) s4 else (# s4, () #)) of"
          , "                                                (# s5, () #) -> (# s5, r #)"
          , "                      )"
          , "                      (\\e s1 -> replay# c e s1)" ],
          [ "def memo {ρ σ α : Type} (sel : ρ → Table σ α) (rawName : String) (body : P ρ σ α) : P ρ σ α := fun c i =>"
          , "  if not (cfgMemo (ctxConfig c))"
          , "    then (fun (r, _, _, _) => r) <$> evalBody c name i body"
          , "    else do"
          , "      let t := sel (ctxStore c)"
          , "      IM.lookup i <$> readSTRef t >>= fun"
          , "        | some e => replay c e"
          , "        | none => do"
          , "          let (r, f, errs, d) ← evalBody c name i body"
          , "          modifySTRef' t (IM.insert i (Entry.Entry r f errs d))"
          , "          bumpEntries c name 1"
          , "          logUndo c d (modifySTRef' t (IM.delete i) >>= fun _ => bumpEntries c name (-1))"
          , "          pure r"
          , "  where"
          , "    name : Text := T.pack rawName" ] ) ], [])
  , ("memoArg sel rawName k body =",
      [ ( [ "memoArg sel rawName k body ="
          , "  let name = T.pack rawName"
          , "   in P $ \\c i# s0 ->"
          , "        let i = I# i#"
          , "         in if not (cfgMemo (ctxConfig c))"
          , "              then case evalBody# c name i body s0 of"
          , "                (# s1, r, _, _, _ #) -> (# s1, r #)"
          , "              else"
          , "                let t = sel (ctxStore c)"
          , "                    onMiss s1 ="
          , "                      case evalBody# c name i body s1 of"
          , "                        (# s2, r, f, errs, d #) ->"
          , "                          let !entry = mkEntry r f errs d"
          , "                           in case pruneWindow# c t i s2 of"
          , "                                (# s2', () #) ->"
          , "                                  case runST# (chunkInsertWith M.union t i (M.singleton k entry)) s2' of"
          , "                                    (# s3, () #) ->"
          , "                                      case (if cfgCount (ctxConfig c) then runST# (bumpEntries c name 1) s3 else (# s3, () #)) of"
          , "                                        (# s4, () #) ->"
          , "                                          case (if not (IS.null d) || cfgDiscardAll (ctxConfig c) then runST# (logUndo c d (chunkAdjust (M.delete k) t i >> bumpEntries c name (-1))) s4 else (# s4, () #)) of"
          , "                                            (# s5, () #) -> (# s5, r #)"
          , "                 in chunkLookupRes#"
          , "                      t"
          , "                      i"
          , "                      s0"
          , "                      onMiss"
          , "                      ( \\m s1 ->"
          , "                          case M.lookup k m of"
          , "                            Just e -> replay# c e s1"
          , "                            Nothing -> onMiss s1"
          , "                      )" ],
          [ "def memoArg {ρ σ κ α : Type} [DecidableEq κ] (sel : ρ → ArgTable σ κ α) (rawName : String) (k : κ) (body : P ρ σ α) : P ρ σ α := fun c i =>"
          , "  if not (cfgMemo (ctxConfig c))"
          , "    then (fun (r, _, _, _) => r) <$> evalBody c name i body"
          , "    else do"
          , "      let t := sel (ctxStore c)"
          , "      (IM.lookup i <$> readSTRef t) >>= fun m => match m >>= M.lookup k with"
          , "        | some e => replay c e"
          , "        | none => do"
          , "          let (r, f, errs, d) ← evalBody c name i body"
          , "          modifySTRef' t (IM.insertWith M.union i (M.singleton k (Entry.Entry r f errs d)))"
          , "          bumpEntries c name 1"
          , "          logUndo c d (modifySTRef' t (IM.adjust (M.delete k) i) >>= fun _ => bumpEntries c name (-1))"
          , "          pure r"
          , "  where"
          , "    name : Text := T.pack rawName" ] ) ], [])
  , ("nomemo rawName body =",
      [ ( [ "nomemo rawName body ="
          , "  let name = T.pack rawName"
          , "   in P $ \\c i# s0 ->"
          , "        case evalBody# c name (I# i#) body s0 of"
          , "          (# s1, r, _, _, _ #) -> (# s1, r #)" ],
          [ "def nomemo {ρ σ α : Type} (rawName : String) (body : P ρ σ α) : P ρ σ α := fun c i => (fun (r, _, _, _) => r) <$> evalBody c name i body"
          , "  where"
          , "    name : Text := T.pack rawName" ] ) ], [])
  ] ++ repetitions ++
  [ ("plainRecovery _ _ v =",
      [ one "plainRecovery _ _ v = v" "def plainRecovery {α : Type} (_ _ : Nat) (v : α) : α := v" ], [])
  , ("labeledWith wrap rawLabel msg recovery p =",
      [ ( [ "labeledWith wrap rawLabel msg recovery p ="
          , "  let l = T.pack rawLabel"
          , "   in P $ \\c i# s0 ->"
          , "        let i = I# i#"
          , "         in case runST# (readSTRef (ctxFail c)) s0 of"
          , "              (# s1, savedFail #) ->"
          , "                case runST# (writeSTRef (ctxFail c) NoFailure) s1 of"
          , "                  (# s2, () #) ->"
          , "                    let recoverMode = cfgRecover (ctxConfig c)"
          , "                        hasRecovery = case recovery of Just _ -> recoverMode; Nothing -> False"
          , "                     in case (if recoverMode then runST# (readSTRef (ctxErrors c)) s2 else (# s2, ErrLog 0 [] #)) of"
          , "                          (# s3, savedErrors #) ->"
          , "                            case (if hasRecovery then enterWindow# c i s3 else (# s3, maxBound #)) of"
          , "                              (# s3', savedWin #) ->"
          , "                                case unP p c i# s3' of"
          , "                                  (# s4, res #) ->"
          , "                                    case (if hasRecovery then leaveWindow# c i savedWin s4 else (# s4, () #)) of"
          , "                                      (# s4', () #) ->"
          , "                                        case runST# (readSTRef (ctxFail c)) s4' of"
          , "                                          (# s5, local #) ->"
          , "                                            case runST# (writeSTRef (ctxFail c) (mergeFailure savedFail local)) s5 of"
          , "                                              (# s6, () #) ->"
          , "                                                case res of"
          , "                                                  (# | (# #) | #) ->"
          , "                                                    case (if recoverMode then runST# (writeSTRef (ctxErrors c) savedErrors) s6 else (# s6, () #)) of"
          , "                                                      (# s7, () #) ->"
          , "                                                        case recovery of"
          , "                                                          Just q | recoverMode ->"
          , "                                                            case unP q c i# s7 of"
          , "                                                              (# s8, (# (# j#, v #) | | #) #) ->"
          , "                                                                let !inp = ctxInput c"
          , "                                                                    !ls = ctxLines c"
          , "                                                                    expected = case local of"
          , "                                                                      Failure _ xs -> xs"
          , "                                                                      NoFailure -> S.empty"
          , "                                                                    err = SyntaxError (Just l) (i, I# j#) (posIn inp ls i) expected msg"
          , "                                                                 in case runST# (modifySTRef' (ctxErrors c) (\\(ErrLog n xs) -> ErrLog (n + 1) (err : xs))) s8 of"
          , "                                                                      (# s9, () #) -> (# s9, (# (# j#, wrap i (I# j#) v #) | | #) #)"
          , "                                                              (# s8, _ #) ->"
          , "                                                                case runST# (writeSTRef (ctxErrors c) savedErrors) s8 of"
          , "                                                                  (# s9, () #) -> (# s9, (# | | (# i#, l, msg #) #) #)"
          , "                                                          _ -> (# s7, (# | | (# i#, l, msg #) #) #)"
          , "                                                  _ -> (# s6, res #)" ],
          [ "def labeledWith {ρ σ α : Type} (wrap : Nat → Nat → α → α) (rawLabel : String) (msg : Option Text) (recovery : Option (P ρ σ α)) (p : P ρ σ α) : P ρ σ α := fun c i => do"
          , "  let savedFail ← readSTRef (ctxFail c)"
          , "  writeSTRef (ctxFail c) NoFailure"
          , "  let savedErrors ← saveErrors c"
          , "  let r ← unP p c i"
          , "  let loc ← readSTRef (ctxFail c)"
          , "  writeSTRef (ctxFail c) (mergeFailure savedFail loc)"
          , "  match r with"
          , "    | Fail => do"
          , "      restoreErrors c savedErrors"
          , "      match recovery with"
          , "        | some q =>"
          , "          if cfgRecover (ctxConfig c) then"
          , "          unP q c i >>= fun"
          , "            | Ok j v => do"
          , "              let expected := match loc with"
          , "                    | Failure.Failure _ xs => xs"
          , "                    | NoFailure => S.empty"
          , "              modifySTRef' (ctxErrors c) (fun | ErrLog.ErrLog n xs => ErrLog.ErrLog (n + 1) (SyntaxError.mk (some l) (i, j) (posAt c i) expected msg :: xs))"
          , "              pure (Ok j (wrap i j v))"
          , "            | _ => restoreErrors c savedErrors >>= fun _ => pure (Throw i l msg)"
          , "          else pure (Throw i l msg)"
          , "        | _ => pure (Throw i l msg)"
          , "    | _ => pure r"
          , "  where"
          , "    l : Text := T.pack rawLabel" ] ) ], [])
  , ("labeled rawLabel =",
      [ (["labeled rawLabel = labeledWith plainRecovery rawLabel Nothing"],
         [ "def labeled {ρ σ α : Type} (rawLabel : String) : Option (P ρ σ α) → P ρ σ α → P ρ σ α :="
         , "  labeledWith plainRecovery rawLabel none" ]) ], [])
  , ("labeledMessage rawLabel msg =",
      [ (["labeledMessage rawLabel msg = labeledWith plainRecovery rawLabel (Just (T.pack msg))"],
         [ "def labeledMessage {ρ σ α : Type} (rawLabel msg : String) : Option (P ρ σ α) → P ρ σ α → P ρ σ α :="
         , "  labeledWith plainRecovery rawLabel (some (T.pack msg))" ]) ], [])
  , ("expecting rawName p =",
      [ ( [ "expecting rawName p ="
          , "  let name = T.pack rawName"
          , "   in P $ \\c i# s0 ->"
          , "        case runST# (readSTRef (ctxFail c) >>= \\saved -> writeSTRef (ctxFail c) NoFailure >> pure saved) s0 of"
          , "          (# s1, saved #) ->"
          , "            case unP p c i# s1 of"
          , "              (# s2, res #) ->"
          , "                case runST#"
          , "                  ( do"
          , "                      local <- readSTRef (ctxFail c)"
          , "                      let renamed = case local of"
          , "                            Failure j _ | j == I# i# -> Failure (I# i#) (S.singleton (ExpectedName name))"
          , "                            f -> f"
          , "                      writeSTRef (ctxFail c) (mergeFailure saved renamed)"
          , "                  )"
          , "                  s2 of"
          , "                  (# s3, () #) -> (# s3, res #)" ],
          [ "def expecting {ρ σ α : Type} (rawName : String) (p : P ρ σ α) : P ρ σ α := fun c i => do"
          , "  let saved ← readSTRef (ctxFail c)"
          , "  writeSTRef (ctxFail c) NoFailure"
          , "  let r ← unP p c i"
          , "  let loc ← readSTRef (ctxFail c)"
          , "  let renamed := match loc with"
          , "        | Failure.Failure j xs => if j == i then Failure.Failure i (S.singleton (ExpectedName name)) else Failure.Failure j xs"
          , "        | f => f"
          , "  writeSTRef (ctxFail c) (mergeFailure saved renamed)"
          , "  pure r"
          , "  where"
          , "    name : Text := T.pack rawName" ] ) ], [])
  ]

-- The monotonicity of the parsers that the recursion of `suffixes` passes
-- through (root ADR 0142): `partial_fixpoint` proves the lifted `suffix` and
-- `step` monotone in their recursive calls with these lemmas.
monotoneFmap :: [String]
monotoneFmap =
  [ ""
  , "open Lean.Order in"
  , "@[partial_fixpoint_monotone]"
  , "theorem unP_monotone {ρ σ α γ : Type} [PartialOrder γ] (p : γ → P ρ σ α) (h : monotone p)"
  , "    (c : Ctx ρ) (i : Nat) : monotone (fun g => unP (p g) c i) := by"
  , "  unfold unP"
  , "  exact monotone_apply i _ (monotone_apply c _ h)"
  , ""
  , "open Lean.Order in"
  , "@[partial_fixpoint_monotone]"
  , "theorem fmapP_monotone {ρ σ α β γ : Type} [PartialOrder γ] (f : α → β) (p : γ → P ρ σ α)"
  , "    (h : monotone p) : monotone (fun g => fmapP f (p g)) := by"
  , "  unfold fmapP"
  , "  apply monotone_of_monotone_apply; intro c"
  , "  apply monotone_of_monotone_apply; intro i"
  , "  exact monotone_bind _ _ _ (monotone_apply i _ (monotone_apply c _ h)) (monotone_const _)" ]

monotoneEvalBody :: [String]
monotoneEvalBody =
  [ ""
  , "open Lean.Order in"
  , "@[partial_fixpoint_monotone]"
  , "theorem evalBody_monotone {ρ σ α γ : Type} [PartialOrder γ] (c : Ctx ρ) (name : Text) (i : Nat)"
  , "    (body : γ → P ρ σ α) (h : monotone body) : monotone (fun g => evalBody c name i (body g)) := by"
  , "  unfold evalBody"
  , "  repeat' (first | monotonicity | exact monotone_apply _ _ h)" ]

-- The memoised repetitions of root ADR 0122, as root ADR 0142 models them.
-- RepTable and RepArgTable are in RuntimeCore.lean with the type of their
-- values; Entry Any and unsafeCoerce are the typed entry, so toAny and
-- fromAny are the identity. The generated parsers do not use many1Memo,
-- skipMany1Memo, the syntax-tree forms, newRepTable and newRepArgTable.
repetitions :: [(String, [Rule], [String])]
repetitions =
  [ ("iteration rawName p =",
      [ ( [ "iteration rawName p ="
          , "  let name = T.pack rawName"
          , "   in P $ \\c i# s0 ->"
          , "        if cfgCount (ctxConfig c)"
          , "          then case runST# (countEval c name (I# i#)) s0 of"
          , "            (# s1, () #) -> unP p c i# s1"
          , "          else unP p c i# s0" ],
          [ "def iteration {ρ σ α : Type} (rawName : String) (p : P ρ σ α) : P ρ σ α := fun c i => countEval c name i >>= fun _ => unP p c i"
          , "  where"
          , "    name : Text := T.pack rawName" ] ) ], [])
  , ("data RepSlot s = RepSlot",
      [ ( [ "data RepSlot s = RepSlot"
          , "  { slotLookup#"
          , "      :: forall a"
          , "       . Int"
          , "      -> State# s"
          , "      -> (State# s -> (# State# s, Res# a #))"
          , "      -> (Entry Any -> State# s -> (# State# s, Res# a #))"
          , "      -> (# State# s, Res# a #)"
          , "  , slotInsert# :: Int -> Entry Any -> State# s -> (# State# s, () #)"
          , "  , slotDelete :: Int -> ST s ()"
          , "  , slotPrune# :: Ctx () s -> Int -> State# s -> (# State# s, () #)"
          , "  }" ],
          [ "structure RepSlot (σ α : Type) where"
          , "  slotLookup : Nat → ST σ (Option (Entry α))"
          , "  slotInsert : Nat → Entry α → ST σ Unit"
          , "  slotDelete : Nat → ST σ Unit" ] ) ], ["export RepSlot (slotLookup slotInsert slotDelete)"])
  , ("repSlot (RepTable t) =",
      [ ( [ "repSlot (RepTable t) ="
          , "  RepSlot"
          , "    { slotLookup# = chunkLookupRes# t"
          , "    , slotInsert# = chunkInsert# t"
          , "    , slotDelete = chunkDelete t"
          , "    , slotPrune# = \\c i s -> pruneWindow# (unsafeCoerce c) t i s"
          , "    }" ],
          [ "def repSlot {σ α : Type} (t : RepTable σ α) : RepSlot σ α :="
          , "  { slotLookup := fun i => IM.lookup i <$> readSTRef t"
          , "    slotInsert := fun i e => modifySTRef' t (IM.insert i e)"
          , "    slotDelete := fun i => modifySTRef' t (IM.delete i)"
          , "  }" ] ) ], [])
  , ("repArgSlot k (RepArgTable t) =",
      [ ( [ "repArgSlot k (RepArgTable t) ="
          , "  RepSlot"
          , "    { slotLookup# = \\i s0 onMiss onHit ->"
          , "        chunkLookupRes#"
          , "          t"
          , "          i"
          , "          s0"
          , "          onMiss"
          , "          ( \\m s1 ->"
          , "              case M.lookup k m of"
          , "                Just e -> onHit e s1"
          , "                Nothing -> onMiss s1"
          , "          )"
          , "    , slotInsert# = \\i e s -> runST# (chunkInsertWith M.union t i (M.singleton k e)) s"
          , "    , slotDelete = \\i -> chunkAdjust (M.delete k) t i"
          , "    , slotPrune# = \\c i s -> pruneWindow# (unsafeCoerce c) t i s"
          , "    }" ],
          [ "def repArgSlot {σ κ α : Type} [DecidableEq κ] (k : κ) (t : RepArgTable σ κ α) : RepSlot σ α :="
          , "  { slotLookup := fun i => (fun m => IM.lookup i m >>= M.lookup k) <$> readSTRef t"
          , "    slotInsert := fun i e => modifySTRef' t (IM.insertWith M.union i (M.singleton k e))"
          , "    slotDelete := fun i => modifySTRef' t (IM.adjust (M.delete k) i)"
          , "  }" ] ) ], [])
  , ("suffixes cons nil unmemoised sel rawName p =",
      [ ( [ "suffixes cons nil unmemoised sel rawName p = suffix"
          , "  where"
          , "    name = T.pack rawName"
          , "    suffix = P $ \\c i# s0 ->"
          , "      if not (cfgMemo (ctxConfig c))"
          , "        then unP unmemoised c i# s0"
          , "        else"
          , "          let i = I# i#"
          , "              slot = sel (ctxStore c)"
          , "           in slotLookup#"
          , "                slot"
          , "                i"
          , "                s0"
          , "                ( \\s1 ->"
          , "                    case evalBody# c name i step s1 of"
          , "                      (# s2, r, f, errs, d #) ->"
          , "                        let !entry = toAny (mkEntry r f errs d)"
          , "                         in case slotPrune# slot (unsafeCoerce c) i s2 of"
          , "                              (# s2', () #) ->"
          , "                                case slotInsert# slot i entry s2' of"
          , "                                  (# s3, () #) ->"
          , "                                    case (if cfgCount (ctxConfig c) then runST# (bumpEntries c name 1) s3 else (# s3, () #)) of"
          , "                                      (# s4, () #) ->"
          , "                                        case (if not (IS.null d) || cfgDiscardAll (ctxConfig c) then runST# (logUndo c d (slotDelete slot i >> bumpEntries c name (-1))) s4 else (# s4, () #)) of"
          , "                                          (# s5, () #) -> (# s5, r #)"
          , "                )"
          , "                (\\e s1 -> replay# c (fromAny e) s1)"
          , "    step = P $ \\c j# s0 ->"
          , "      let !j = I# j#"
          , "       in case enterWindow# c j s0 of"
          , "            (# sW, savedWin #) ->"
          , "              if cfgRecover (ctxConfig c)"
          , "                then case runST# (readSTRef (ctxErrors c)) sW of"
          , "                  (# s1, saved #) ->"
          , "                    case unP p c j# s1 of"
          , "                      (# s2, (# (# k#, x #) | | #) #)"
          , "                        | I# k# > j ->"
          , "                            case leaveWindow# c j savedWin s2 of"
          , "                              (# s2', () #) ->"
          , "                                case unP suffix c k# s2' of"
          , "                                  (# s3, (# (# e#, xs #) | | #) #) -> (# s3, (# (# e#, cons x xs #) | | #) #)"
          , "                                  (# s3, (# | (# #) | #) #) -> (# s3, (# | (# #) | #) #)"
          , "                                  (# s3, (# | | err #) #) -> (# s3, (# | | err #) #)"
          , "                        | otherwise ->"
          , "                            case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                              (# s3, () #) ->"
          , "                                case leaveWindow# c j savedWin s3 of"
          , "                                  (# s4, () #) -> (# s4, (# (# j#, nil #) | | #) #)"
          , "                      (# s2, (# | (# #) | #) #) ->"
          , "                        case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                          (# s3, () #) ->"
          , "                            case leaveWindow# c j savedWin s3 of"
          , "                              (# s4, () #) -> (# s4, (# (# j#, nil #) | | #) #)"
          , "                      (# s2, (# | | err #) #) ->"
          , "                        case runST# (writeSTRef (ctxErrors c) saved) s2 of"
          , "                          (# s3, () #) ->"
          , "                            case leaveWindow# c j savedWin s3 of"
          , "                              (# s4, () #) -> (# s4, (# | | err #) #)"
          , "                else case unP p c j# sW of"
          , "                  (# s1, (# (# k#, x #) | | #) #)"
          , "                    | I# k# > j ->"
          , "                        case leaveWindow# c j savedWin s1 of"
          , "                          (# s1', () #) ->"
          , "                            case unP suffix c k# s1' of"
          , "                              (# s2, (# (# e#, xs #) | | #) #) -> (# s2, (# (# e#, cons x xs #) | | #) #)"
          , "                              (# s2, (# | (# #) | #) #) -> (# s2, (# | (# #) | #) #)"
          , "                              (# s2, (# | | err #) #) -> (# s2, (# | | err #) #)"
          , "                    | otherwise ->"
          , "                        case leaveWindow# c j savedWin s1 of"
          , "                          (# s2, () #) -> (# s2, (# (# j#, nil #) | | #) #)"
          , "                  (# s1, (# | (# #) | #) #) ->"
          , "                    case leaveWindow# c j savedWin s1 of"
          , "                      (# s2, () #) -> (# s2, (# (# j#, nil #) | | #) #)"
          , "                  (# s1, (# | | err #) #) ->"
          , "                    case leaveWindow# c j savedWin s1 of"
          , "                      (# s2, () #) -> (# s2, (# | | err #) #)"
          , "    toAny :: Entry b -> Entry Any"
          , "    toAny = unsafeCoerce"
          , "    fromAny :: Entry Any -> Entry b"
          , "    fromAny = unsafeCoerce" ],
         [ "mutual"
         , "def suffixesSuffix {ρ σ α β : Type} (cons : α → β → β) (nil : β) (unmemoised : P ρ σ β) (sel : ρ → RepSlot σ β) (rawName : String) (p : P ρ σ α) (c : Ctx ρ) (i : Nat) : ST σ (Res β) :="
         , "  if not (cfgMemo (ctxConfig c))"
         , "    then unP unmemoised c i"
         , "    else do"
         , "      let slot := sel (ctxStore c)"
         , "      slotLookup slot i >>= fun"
         , "        | some e => replay c e"
         , "        | none => do"
         , "          let (r, f, errs, d) ← evalBody c (T.pack rawName) i (suffixesStep cons nil unmemoised sel rawName p)"
         , "          slotInsert slot i (Entry.Entry r f errs d)"
         , "          bumpEntries c (T.pack rawName) 1"
         , "          logUndo c d (slotDelete slot i >>= fun _ => bumpEntries c (T.pack rawName) (-1))"
         , "          pure r"
         , "partial_fixpoint"
         , ""
         , "def suffixesStep {ρ σ α β : Type} (cons : α → β → β) (nil : β) (unmemoised : P ρ σ β) (sel : ρ → RepSlot σ β) (rawName : String) (p : P ρ σ α) (c : Ctx ρ) (j : Nat) : ST σ (Res β) := do"
         , "  let saved ← saveErrors c"
         , "  unP p c j >>= fun"
         , "    | Ok k x => if k > j then unP (fmapP (cons x) (suffixesSuffix cons nil unmemoised sel rawName p)) c k else restoreErrors c saved >>= fun _ => pure (Ok j nil)"
         , "    | Throw t l m => restoreErrors c saved >>= fun _ => pure (Throw t l m)"
         , "    | _ => restoreErrors c saved >>= fun _ => pure (Ok j nil)"
         , "partial_fixpoint"
         , "end"
         , ""
         , "def suffixes {ρ σ α β : Type} (cons : α → β → β) (nil : β) (unmemoised : P ρ σ β) (sel : ρ → RepSlot σ β) (rawName : String) (p : P ρ σ α) : P ρ σ β :="
         , "  fun c i => suffixesSuffix cons nil unmemoised sel rawName p c i" ]) ], [])
  , ("manyMemo sel name p =",
      [ one "manyMemo sel name p = suffixes (:) [] (many (iteration name p)) sel name p"
            "def manyMemo {ρ σ α : Type} (sel : ρ → RepSlot σ (List α)) (name : String) (p : P ρ σ α) : P ρ σ (List α) := suffixes (fun x xs => x :: xs) [] (many (iteration name p)) sel name p" ], [])
  , ("skipManyMemo sel name p =",
      [ one "skipManyMemo sel name p = suffixes (\\_ _ -> ()) () (skipMany (iteration name p)) sel name p"
            "def skipManyMemo {ρ σ α : Type} (sel : ρ → RepSlot σ Unit) (name : String) (p : P ρ σ α) : P ρ σ Unit := suffixes (fun _ _ => ()) () (skipMany (iteration name p)) sel name p" ], [])
  ]

-- The source declarations that the forms restate.
formDeclarations :: [[String]]
formDeclarations =
  [ [ "data Span = Span", "  { spanStart :: !Pos", "  , spanEnd :: !Pos", "  }" ]
  -- newCtx builds the line index of the input, and nothing changes it.
  , [ "      , ctxLines = lineIndex input" ]
  ]

-- The vocabulary of the forms: the line index that newCtx stores, and Span.
formPrelude :: [String]
formPrelude =
  [ "def ctxLines {ρ : Type} (c : Ctx ρ) : HsUArray Int := PositionTranslated.lineIndex (ctxInput c)"
  , ""
  , "structure Span where"
  , "  Span ::"
  , "  spanStart : PositionTranslated.Pos"
  , "  spanEnd : PositionTranslated.Pos"
  , "  deriving Inhabited"
  , ""
  ]

formFunctions :: [(String, [Rule], [String])]
formFunctions =
  [ ("slice (Text arr off len) from to =",
      [ ( [ "slice (Text arr off len) from to ="
          , "  let !s' = max 0 (min len from)"
          , "      !e' = max s' (min len to)"
          , "   in Text arr (off + s') (e' - s')" ],
          ["def slice (t : Text) (start stop : Nat) : Text := HsTextU.takeWord8 (Int.ofNat stop - Int.ofNat start) (HsTextU.dropWord8 (Int.ofNat start) t)"] ) ], [])
  -- RuntimeCore.posAt keeps the offset of this position (posAtPos_offset).
  , ("posAt ctx =",
      [ one "posAt ctx = posIn (ctxInput ctx) (ctxLines ctx)"
            "def posAtPos {ρ : Type} (ctx : Ctx ρ) (off : Nat) : PositionTranslated.Pos := PositionTranslated.posIn (ctxInput ctx) (ctxLines ctx) (Int.ofNat off)" ], [])
  , ("colAt ctx off =",
      [ one "colAt ctx off = T.foldl' step 0 (slice (ctxInput ctx) start off)"
            "def colAt {ρ : Type} (ctx : Ctx ρ) (off : Nat) : Int := HsText.foldl' step 0 (slice (ctxInput ctx) start off)"
      , one "  where" "  where"
      , one "    start = ctxLines ctx ! lineOf (ctxLines ctx) off"
            "    start : Nat := (HsUArray.index (ctxLines ctx) (PositionTranslated.lineOf (ctxLines ctx) (Int.ofNat off))).toNat"
      , one "    ts = cfgTabstop (ctxConfig ctx)" "    ts : Int := Int.ofNat (cfgTabstop (ctxConfig ctx))"
      , one "    step col ch" "    step (col : Int) (ch : HsChar) : Int :="
      , one "      | ch == '\\t' && ts > 0 = (col `div` ts + 1) * ts" "      if ch == HsChar.ofNat 9 && ts > 0 then (Int.fdiv col ts + 1) * ts"
      , one "      | otherwise = col + 1" "      else col + 1" ], [])
  , ("capture p =",
      [ ( [ "capture p = P $ \\c i# s0 ->"
          , "  case unP p c i# s0 of"
          , "    (# s1, (# (# j#, _ #) | | #) #) -> (# s1, (# (# j#, slice (ctxInput c) (I# i#) (I# j#) #) | | #) #)"
          , "    (# s1, (# | (# #) | #) #) -> (# s1, (# | (# #) | #) #)"
          , "    (# s1, (# | | err #) #) -> (# s1, (# | | err #) #)" ],
          [ "def capture {ρ σ α : Type} (p : P ρ σ α) : P ρ σ Text := fun c i =>"
          , "  unP p c i >>= fun"
          , "    | Ok j _ => pure (Ok j (slice (ctxInput c) i j))"
          , "    | bad => pure (failed bad)" ] ) ], [])
  , ("predicate f =",
      [ ( [ "predicate f = P $ \\c i# s0 ->"
          , "  if f (colAt c (I# i#))"
          , "    then (# s0, (# (# i#, () #) | | #) #)"
          , "    else (# s0, (# | (# #) | #) #)" ],
          [ "def predicate {ρ σ : Type} (f : Int → Bool) : P ρ σ Unit := fun c i =>"
          , "  pure (if f (colAt c i) then Ok i () else Fail)" ] ) ], [])
  , ("withCol f =",
      [ one "withCol f = P $ \\c i# s0 -> unP (f (colAt c (I# i#))) c i# s0"
            "def withCol {ρ σ α : Type} (f : Int → P ρ σ α) : P ρ σ α := fun c i => unP (f (colAt c i)) c i" ], [])
  , ("getOffset =",
      [ one "getOffset = P $ \\_ i# s0 -> (# s0, (# (# i#, I# i# #) | | #) #)" "def getOffset {ρ σ : Type} : P ρ σ Int := fun _ i => pure (Ok i (Int.ofNat i))" ], [])
  , ("spanFrom start =",
      [ one "spanFrom start = P $ \\c i# s0 -> (# s0, (# (# i#, Span (posAt c start) (posAt c (I# i#)) #) | | #) #)"
            "def spanFrom {ρ σ : Type} (start : Int) : P ρ σ Span := fun c i => pure (Ok i (Span.Span (posAtPos c start.toNat) (posAtPos c i)))" ], [])
  ]
