{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Arena-backed, safe Rust (@#![forbid(unsafe_code)]@) code generation for
-- @.hpeg@ grammars (ADR 0154).
--
-- The generator shares 'Peg.Grammar.Templates.expandTemplates',
-- 'Peg.Grammar.Check.check', 'Peg.Grammar.Check.ruleMemoisation',
-- 'Peg.Grammar.Check.ruleRepetitions', and 'Peg.Grammar.Check.childLabel'
-- with the Haskell generator and interpreter. Generated modules depend only
-- on the Rust standard library (@std@), forbid @unsafe@ code, reuse a
-- single 'ParserArena' across parses via O(1) generation-stamped chunked
-- memo tables, and encode CBOR CST output matching @PEGHS_CBOR_CST@
-- (@peg-hs parse --interpret --ignore-predicates --no-ast --format cbor@).
module Peg.Codegen.Rust
  ( RustOptions (..)
  , defaultRustOptions
  , RustGeneration
  , generateRust
  , generateRustFromSource
  , generateRustWithWarnings
  ) where

import Data.Char (ord)
import Data.List (sortBy)
import qualified Data.Map.Strict as M
import Data.Maybe (fromMaybe)
import Data.Ord (comparing)
import Data.Set (Set)
import qualified Data.Set as S
import Data.Text (Text)
import qualified Data.Text as T
import Numeric (showHex)
import Peg.Codegen (Generation (..))
import Peg.Grammar
import Peg.Grammar.Check
  ( Analysis (..)
  , Memoisation (..)
  , Repetition (..)
  , check
  , childLabel
  , ruleMemoisation
  , ruleRepetitions
  , unitRules
  )
import Peg.Grammar.Import (resolveImports)
import Peg.Grammar.Labels (labelWarnings, stripLabelsAs)
import Peg.Grammar.Parser (parseGrammar)
import Peg.Grammar.Templates (expandTemplates, templateNotes)

-- | Options for Rust arena code generation.
data RustOptions = RustOptions
  { rustSourceName :: FilePath
  -- ^ Source grammar path recorded in the generated header comment.
  , rustIgnorePredicates :: Bool
  -- ^ Ignore Haskell semantic predicates (@&{ ... }@ and @!{ ... }@)
  -- instead of rejecting grammars that contain them.
  }
  deriving (Eq, Show)

-- | Default options for Rust code generation.
defaultRustOptions :: RustOptions
defaultRustOptions =
  RustOptions
    { rustSourceName = "Grammar.hpeg"
    , rustIgnorePredicates = False
    }

-- | Result of 'generateRustWithWarnings'.
type RustGeneration = Generation

-- | Parse, expand templates, check, and generate a self-contained Rust module.
generateRustFromSource :: RustOptions -> Text -> Either [Diagnostic] Text
generateRustFromSource opts src =
  parseGrammar src >>= \g -> resolveImports g [] >>= generateRust opts

-- | Check a grammar (expanding templates first) and generate a self-contained
-- safe Rust parser module.
generateRust :: RustOptions -> Grammar -> Either [Diagnostic] Text
generateRust opts g0 = do
  g <- either (Left . templateNotes g0) Right (expandTemplates g0)
  an <- either (Left . templateNotes g0) Right (check g)
  case unsupportedDiagnostics opts g of
    [] -> Right (renderRust opts g an)
    ds -> Left (templateNotes g0 ds)

-- | The steps of @peg-hs gen --target rust@ without reading or writing files.
generateRustWithWarnings :: RustOptions -> Maybe Text -> [(FilePath, Text)] -> Text -> Either [Diagnostic] RustGeneration
generateRustWithWarnings opts strip libraries src = do
  g0 <- parseGrammar src >>= \g -> resolveImports g libraries
  g <- either (Left . templateNotes g0) Right (expandTemplates g0 >>= \g' -> g' <$ check g')
  let target = maybe g (`stripLabelsAs` g) strip
      warnings = maybe (templateNotes g0 (labelWarnings g)) (const []) strip
  pure (Generation target warnings (generateRust opts target))

-- | Reject Phase 1 unsupported constructs.
unsupportedDiagnostics :: RustOptions -> Grammar -> [Diagnostic]
unsupportedDiagnostics opts g = concatMap checkRule (grammarRules g)
  where
    checkRule r =
      [ Diagnostic (ruleLoc r) "Rust code generation Phase 1 does not support parameterized rules"
      | not (null (ruleParams r))
      ]
        ++ concatMap (concatMap checkItem . altItems) (ruleAlts r)
    checkItem i = checkExpr (itemLoc i) (itemExpr i)
    checkExpr loc = \case
      EPred _ (Located ploc _)
        | not (rustIgnorePredicates opts) ->
            [Diagnostic ploc "Rust code generation does not support semantic predicates without --ignore-predicates"]
        | otherwise -> []
      ERef rloc _ (_ : _) ->
        [Diagnostic rloc "Rust code generation Phase 1 does not support parameterized rules"]
      EGroup alts -> concatMap (concatMap checkItem) alts
      EStar x -> checkExpr loc x
      EPlus x -> checkExpr loc x
      EOpt x -> checkExpr loc x
      EAnd x -> checkExpr loc x
      ENot x -> checkExpr loc x
      ECapture x -> checkExpr loc x
      ELabel lloc x _ -> checkExpr lloc x
      EDiscard x -> checkExpr loc x
      ETemplate tloc _ _ _ ->
        [Diagnostic tloc "template call must be expanded before Rust code generation"]
      ELit {} -> []
      EClass {} -> []
      EAny -> []
      ERef _ _ [] -> []

-- Static tables ---------------------------------------------------------------

data ExpKind = ExpName | ExpLiteral | ExpClass | ExpAny | ExpEnd
  deriving (Eq, Ord, Show)

data ExpEntry = ExpEntry !ExpKind !Text
  deriving (Eq, Ord, Show)

data RustEnv = RustEnv
  { reGrammar :: !Grammar
  , reAnalysis :: !Analysis
  , reUnits :: !(Set Text)
  , reIgnorePreds :: !Bool
  , reRuleIds :: !(M.Map Text Int)
  , reKindIds :: !(M.Map Text Int)
  , reTokens :: !(Set Text)
  , reInline :: !(Set Text)
  , reLabels :: !(M.Map Text Int)
  , reLabelMsgs :: !(M.Map Text Int) -- label name -> index into MESSAGES
  , reRecover :: !(M.Map Text Text)
  , reExpect :: !(M.Map Text Text)
  , reExpected :: !(M.Map ExpEntry Int)
  , reMemoRuleTable :: !(M.Map Text Int)
  , reRepTables :: !(M.Map (Text, Int) Int) -- (ruleName, 1-based rep index) -> tableId
  }

renderRust :: RustOptions -> Grammar -> Analysis -> Text
renderRust opts g an =
  T.unlines $
    [ "// This module was generated by peg-hs (--target rust) from " <> T.pack (rustSourceName opts) <> ". Do not edit it by hand."
    , "// Target: ADR 0154 Phase 1 (safe index-based arena parser, std only, zero external crates)."
    , "#![forbid(unsafe_code)]"
    , ""
    , "pub type NodeId = u32;"
    , "pub type TokenId = u32;"
    , "pub type KindId = u32;"
    , "pub type LabelId = u32;"
    , ""
    , "#[derive(Clone, Copy, Debug, PartialEq, Eq)]"
    , "pub struct Span {"
    , "    pub start: u32,"
    , "    pub end: u32,"
    , "}"
    , ""
    , "#[derive(Clone, Copy, Debug, PartialEq, Eq)]"
    , "pub struct GreenNode {"
    , "    pub kind: KindId,"
    , "    pub is_error: bool,"
    , "    pub span: Span,"
    , "    pub children_start: u32,"
    , "    pub children_len: u32,"
    , "}"
    , ""
    , "#[derive(Clone, Copy, Debug, PartialEq, Eq)]"
    , "pub struct GreenToken {"
    , "    pub kind: KindId,"
    , "    pub span: Span,"
    , "}"
    , ""
    , "#[derive(Clone, Copy, Debug, PartialEq, Eq)]"
    , "pub enum ChildRef {"
    , "    Node { id: NodeId, label: Option<LabelId> },"
    , "    Token { id: TokenId, label: Option<LabelId> },"
    , "}"
    , ""
    , "#[allow(dead_code)]"
    , "#[derive(Clone, Copy, Debug, PartialEq, Eq)]"
    , "pub enum Expected {"
    , "    Name(u32),"
    , "    Literal(u32),"
    , "    Class(u32),"
    , "    Any,"
    , "    End,"
    , "}"
    , ""
    , "#[derive(Clone, Debug, PartialEq, Eq)]"
    , "pub struct SyntaxError {"
    , "    pub label: Option<LabelId>,"
    , "    pub message: Option<u32>,"
    , "    pub span: Span,"
    , "    pub expected_start: u32,"
    , "    pub expected_len: u32,"
    , "}"
    , ""
    , "pub struct ParseOutput<'a> {"
    , "    pub code: u8, // 0: ok, 1: syntax errors, 2: invalid UTF-8"
    , "    pub cbor: &'a [u8],"
    , "}"
    , ""
    , "pub const KIND_TEXT: KindId = 0;"
    , "pub const KIND_ERROR: KindId = 1;"
    , "pub const KIND_START: KindId = " <> showT startKind <> ";"
    , ""
    , "pub const KIND_NAMES: &[&str] = &["
    ]
      ++ ["    " <> rustStr k <> "," | k <- kindNames]
      ++ [ "];"
         , ""
         , "#[allow(dead_code)]"
         , "pub const TRIVIA_KINDS: &[KindId] = &[" <> T.intercalate ", " (map showT triviaKindIds) <> "];"
         , ""
         , "pub const LABELS: &[&str] = &["
         ]
      ++ ["    " <> rustStr l <> "," | l <- labelsList]
      ++ [ "];"
         , ""
         , "pub const MESSAGES: &[&str] = &["
         ]
      ++ ["    " <> rustStr m <> "," | m <- messagesList]
      ++ [ "];"
         , ""
         , "// (expected_value, kind_str, text_opt, render_text), sorted matching Haskell Ord Expected."
         , "pub const EXPECTED_DEFS: &[(Expected, &str, Option<&str>, &str)] = &["
         ]
      ++ [ "    (" <> expCtor i ek <> ", " <> rustStr (expKindStr ek) <> ", " <> expTextOpt ek txt <> ", " <> rustStr (expRender ek txt) <> "),"
         | (i, ExpEntry ek txt) <- zip [0 :: Int ..] expectedList
         ]
      ++ [ "];"
         , ""
         , "const NO_IDX: u32 = u32::MAX;"
         , "const NUM_TABLES: usize = " <> showT numTables <> ";"
         , "const EXP_END_ID: u32 = " <> showT (expectedId env (ExpEntry ExpEnd "")) <> ";"
         , ""
         , "#[allow(dead_code)]"
         , "#[derive(Clone, Copy)]"
         , "struct ChildSpan {"
         , "    start: u32,"
         , "    len: u32,"
         , "    next: u32,"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "#[derive(Clone, Copy)]"
         , "struct ErrSpan {"
         , "    start: u32,"
         , "    len: u32,"
         , "    next: u32,"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "#[derive(Clone, Copy)]"
         , "struct MemoEntry {"
         , "    tag: u8, // 0=Ok, 1=Fail, 2=Throw"
         , "    deps_overflow: bool,"
         , "    end: u32,"
         , "    children_start: u32,"
         , "    children_len: u32, // u32::MAX => children_start is ChildSpan index"
         , "    fail_pos: u32,"
         , "    fail_exp: u32, // inline exp id when fail_len == 1, else start in memo_exps"
         , "    fail_len: u32,"
         , "    err_start: u32,"
         , "    err_len: u32, // u32::MAX => err_start is ErrSpan index"
         , "    throw_label: u32,"
         , "    throw_msg: u32,"
         , "    deps: u64,"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "impl MemoEntry {"
         , "    const EMPTY: Self = Self {"
         , "        tag: 1,"
         , "        deps_overflow: false,"
         , "        end: 0,"
         , "        children_start: 0,"
         , "        children_len: 0,"
         , "        fail_pos: NO_IDX,"
         , "        fail_exp: 0,"
         , "        fail_len: 0,"
         , "        err_start: 0,"
         , "        err_len: 0,"
         , "        throw_label: 0,"
         , "        throw_msg: NO_IDX,"
         , "        deps: 0,"
         , "    };"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "struct MemoChunk {"
         , "    mask: u32,"
         , "    entries: [MemoEntry; 32],"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "impl MemoChunk {"
         , "    fn empty() -> Self {"
         , "        Self { mask: 0, entries: [MemoEntry::EMPTY; 32] }"
         , "    }"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "struct MemoTable {"
         , "    dir: Vec<u32>,"
         , "    dir_gen: Vec<u32>,"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "impl MemoTable {"
         , "    fn new() -> Self {"
         , "        Self { dir: Vec::new(), dir_gen: Vec::new() }"
         , "    }"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "#[derive(Clone, Copy)]"
         , "struct FailSnap {"
         , "    pos: u32,"
         , "    exp: u32,"
         , "    len: u32,"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "#[derive(Clone, Copy)]"
         , "struct SavedFail {"
         , "    pos: u32,"
         , "    stack_mark: usize,"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "#[derive(Clone, Copy)]"
         , "struct UndoEntry {"
         , "    table_id: u32,"
         , "    offset: u32,"
         , "    deps: u64,"
         , "    deps_overflow: bool,"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "#[derive(Clone, Copy)]"
         , "struct RepFrame {"
         , "    offset: u32,"
         , "    saved_fail: SavedFail,"
         , "    iter_fail: FailSnap,"
         , "    saved_deps: u64,"
         , "    saved_deps_overflow: bool,"
         , "    iter_deps: u64,"
         , "    iter_deps_overflow: bool,"
         , "    saved_err: usize,"
         , "    iter_err_len: usize,"
         , "    iter_child_mark: usize,"
         , "    iter_child_len: usize,"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "#[derive(Clone, Copy)]"
         , "enum Res {"
         , "    Ok(u32),"
         , "    Fail,"
         , "    Throw { pos: u32, label: LabelId, msg: u32 },"
         , "}"
         , ""
         , "#[derive(Clone, Copy)]"
         , "struct Pos {"
         , "    offset: u32,"
         , "    line: u32,"
         , "    column: u32,"
         , "}"
         , ""
         , "enum CborFrame {"
         , "    Node { kind: KindId, label: Option<LabelId>, start: u32, end: u32, children_start: u32, children_len: u32, next_idx: u32, cur_pos: Pos },"
         , "    EndArray,"
         , "}"
         , ""
         , "pub struct ParserArena {"
         , "    pub nodes: Vec<GreenNode>,"
         , "    pub tokens: Vec<GreenToken>,"
         , "    pub children: Vec<ChildRef>,"
         , "    pub errors: Vec<SyntaxError>,"
         , "    pub expected: Vec<Expected>,"
         , "    pub out_cbor: Vec<u8>,"
         , "    pub memo_gen: u32,"
         , "    child_stack: Vec<ChildRef>,"
         , "    child_spans: Vec<ChildSpan>,"
         , "    memo_errs: Vec<SyntaxError>,"
         , "    err_spans: Vec<ErrSpan>,"
         , "    memo_exps: Vec<u32>,"
         , "    cur_fail_pos: u32,"
         , "    cur_fail_exps: Vec<u32>,"
         , "    fail_save_stack: Vec<u32>,"
         , "    merge_buf: Vec<u32>,"
         , "    lr_depth: usize,"
         , "    cur_deps: u64,"
         , "    cur_deps_overflow: bool,"
         , "    undo_logs: Vec<Vec<UndoEntry>>,"
         , "    rep_frames: Vec<RepFrame>,"
         , "    tables: Vec<MemoTable>,"
         , "    chunk_pool: Vec<MemoChunk>,"
         , "    chunk_pool_len: usize,"
         , "    line_starts: Vec<u32>,"
         , "    cbor_stack: Vec<CborFrame>,"
         , "}"
         , ""
         , "impl Default for ParserArena {"
         , "    fn default() -> Self {"
         , "        Self::new()"
         , "    }"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "impl ParserArena {"
         , "    pub fn new() -> Self {"
         , "        let mut tables = Vec::with_capacity(NUM_TABLES);"
         , "        for _ in 0..NUM_TABLES {"
         , "            tables.push(MemoTable::new());"
         , "        }"
         , "        Self {"
         , "            nodes: Vec::new(),"
         , "            tokens: Vec::new(),"
         , "            children: Vec::new(),"
         , "            errors: Vec::new(),"
         , "            expected: Vec::new(),"
         , "            out_cbor: Vec::new(),"
         , "            memo_gen: 1,"
         , "            child_stack: Vec::new(),"
         , "            child_spans: Vec::new(),"
         , "            memo_errs: Vec::new(),"
         , "            err_spans: Vec::new(),"
         , "            memo_exps: Vec::new(),"
         , "            cur_fail_pos: NO_IDX,"
         , "            cur_fail_exps: Vec::new(),"
         , "            fail_save_stack: Vec::new(),"
         , "            merge_buf: Vec::new(),"
         , "            lr_depth: 0,"
         , "            cur_deps: 0,"
         , "            cur_deps_overflow: false,"
         , "            undo_logs: Vec::new(),"
         , "            rep_frames: Vec::new(),"
         , "            tables,"
         , "            chunk_pool: Vec::new(),"
         , "            chunk_pool_len: 0,"
         , "            line_starts: Vec::new(),"
         , "            cbor_stack: Vec::new(),"
         , "        }"
         , "    }"
         , ""
         , "    pub fn reset(&mut self) {"
         , "        self.nodes.clear();"
         , "        self.tokens.clear();"
         , "        self.children.clear();"
         , "        self.errors.clear();"
         , "        self.expected.clear();"
         , "        self.out_cbor.clear();"
         , "        self.child_stack.clear();"
         , "        self.child_spans.clear();"
         , "        self.memo_errs.clear();"
         , "        self.err_spans.clear();"
         , "        self.memo_exps.clear();"
         , "        self.cur_fail_pos = NO_IDX;"
         , "        self.cur_fail_exps.clear();"
         , "        self.fail_save_stack.clear();"
         , "        self.merge_buf.clear();"
         , "        self.lr_depth = 0;"
         , "        self.cur_deps = 0;"
         , "        self.cur_deps_overflow = false;"
         , "        self.undo_logs.clear();"
         , "        self.rep_frames.clear();"
         , "        self.chunk_pool_len = 0;"
         , "        self.memo_gen = self.memo_gen.wrapping_add(1);"
         , "        if self.memo_gen == 0 {"
         , "            for t in &mut self.tables {"
         , "                for g in &mut t.dir_gen {"
         , "                    *g = 0;"
         , "                }"
         , "            }"
         , "            self.memo_gen = 1;"
         , "        }"
         , "        self.line_starts.clear();"
         , "        self.cbor_stack.clear();"
         , "    }"
         , ""
         , "    pub fn total_capacity(&self) -> usize {"
         , "        let mut total = self.nodes.capacity()"
         , "            + self.tokens.capacity()"
         , "            + self.children.capacity()"
         , "            + self.errors.capacity()"
         , "            + self.expected.capacity()"
         , "            + self.out_cbor.capacity()"
         , "            + self.child_stack.capacity()"
         , "            + self.child_spans.capacity()"
         , "            + self.memo_errs.capacity()"
         , "            + self.err_spans.capacity()"
         , "            + self.memo_exps.capacity()"
         , "            + self.cur_fail_exps.capacity()"
         , "            + self.fail_save_stack.capacity()"
         , "            + self.merge_buf.capacity()"
         , "            + self.undo_logs.capacity()"
         , "            + self.rep_frames.capacity()"
         , "            + self.tables.capacity()"
         , "            + self.chunk_pool.capacity()"
         , "            + self.line_starts.capacity()"
         , "            + self.cbor_stack.capacity();"
         , "        for t in &self.tables {"
         , "            total += t.dir.capacity() + t.dir_gen.capacity();"
         , "        }"
         , "        for l in &self.undo_logs {"
         , "            total += l.capacity();"
         , "        }"
         , "        total"
         , "    }"
         , ""
         , "    pub fn parse_cbor_cst(&mut self, input: &[u8]) -> ParseOutput<'_> {"
         , "        self.parse_rule_cbor_cst(input, KIND_START, Self::rule_" <> showT startId <> ")"
         , "    }"
         , ""
         ]
      ++ concatMap (entryMethod env) extraEntries
      ++ [ "    fn parse_rule_cbor_cst(&mut self, input: &[u8], start_kind: KindId, start_fn: fn(&mut Self, &str, u32) -> Res) -> ParseOutput<'_> {"
         , "        self.reset();"
         , "        let body = if input.starts_with(&[0xEF, 0xBB, 0xBF]) { &input[3..] } else { input };"
         , "        let text = match std::str::from_utf8(body) {"
         , "            Ok(s) => s,"
         , "            Err(e) => {"
         , "                let pos = advance_pos(Pos { offset: 0, line: 1, column: 1 }, &body[..e.valid_up_to()]);"
         , "                encode_invalid_utf8(&mut self.out_cbor, pos);"
         , "                return ParseOutput { code: 2, cbor: &self.out_cbor };"
         , "            }"
         , "        };"
         , "        self.build_line_starts(body);"
         , "        let input_len = body.len() as u32;"
         , "        let r = start_fn(self, text, 0);"
         , "        let (root_kind, root_cs, root_cl) = match r {"
         , "            Res::Ok(j) if j == input_len => {"
         , "                if self.child_stack.len() == 1 {"
         , "                    if let ChildRef::Node { id, .. } = self.child_stack[0] {"
         , "                        let gn = self.nodes[id as usize];"
         , "                        if gn.span.start == 0 && gn.span.end == input_len {"
         , "                            (gn.kind, gn.children_start, gn.children_len)"
         , "                        } else {"
         , "                            let (cs, cl) = self.store_children(0);"
         , "                            (start_kind, cs, cl)"
         , "                        }"
         , "                    } else {"
         , "                        let (cs, cl) = self.store_children(0);"
         , "                        (start_kind, cs, cl)"
         , "                    }"
         , "                } else {"
         , "                    let (cs, cl) = self.store_children(0);"
         , "                    (start_kind, cs, cl)"
         , "                }"
         , "            }"
         , "            Res::Ok(j) => {"
         , "                self.fail_at(j, EXP_END_ID);"
         , "                let snap = self.snapshot_fail();"
         , "                self.push_error(None, None, j, input_len, snap);"
         , "                let err_id = self.alloc_node(KIND_ERROR, true, Span { start: j, end: input_len }, 0, 0);"
         , "                self.child_stack.push(ChildRef::Node { id: err_id, label: None });"
         , "                let (cs, cl) = self.store_children(0);"
         , "                (start_kind, cs, cl)"
         , "            }"
         , "            Res::Throw { label, msg, .. } => {"
         , "                let snap = self.snapshot_fail();"
         , "                self.errors.clear();"
         , "                let msg_opt = if msg == NO_IDX { None } else { Some(msg) };"
         , "                self.push_error(Some(label), msg_opt, 0, input_len, snap);"
         , "                (KIND_ERROR, 0, 0)"
         , "            }"
         , "            Res::Fail => {"
         , "                let snap = self.snapshot_fail();"
         , "                self.errors.clear();"
         , "                self.push_error(None, None, 0, input_len, snap);"
         , "                (KIND_ERROR, 0, 0)"
         , "            }"
         , "        };"
         , "        self.errors.sort_by_key(|e| (e.span.start, e.span.end));"
         , "        let code = if self.errors.is_empty() { 0 } else { 1 };"
         , "        self.encode_result_cbor(body, input_len, root_kind, root_cs, root_cl);"
         , "        ParseOutput { code, cbor: &self.out_cbor }"
         , "    }"
         , ""
         , "    fn build_line_starts(&mut self, body: &[u8]) {"
         , "        self.line_starts.clear();"
         , "        self.line_starts.push(0);"
         , "        for (i, &b) in body.iter().enumerate() {"
         , "            if b == 0x0A {"
         , "                self.line_starts.push((i + 1) as u32);"
         , "            }"
         , "        }"
         , "    }"
         , ""
         , "    fn pos_at(&self, body: &[u8], offset: u32) -> Pos {"
         , "        let off = offset as usize;"
         , "        let line_idx = match self.line_starts.binary_search(&offset) {"
         , "            Ok(i) => i,"
         , "            Err(i) => i - 1,"
         , "        };"
         , "        let line_start = self.line_starts[line_idx] as usize;"
         , "        let mut col: u32 = 1;"
         , "        for &b in &body[line_start..off] {"
         , "            if (b & 0xC0) != 0x80 {"
         , "                col += 1;"
         , "            }"
         , "        }"
         , "        Pos { offset, line: (line_idx + 1) as u32, column: col }"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn alloc_node(&mut self, kind: KindId, is_error: bool, span: Span, cs: u32, cl: u32) -> NodeId {"
         , "        let id = self.nodes.len() as NodeId;"
         , "        self.nodes.push(GreenNode { kind, is_error, span, children_start: cs, children_len: cl });"
         , "        id"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn alloc_token(&mut self, kind: KindId, span: Span) -> TokenId {"
         , "        let id = self.tokens.len() as TokenId;"
         , "        self.tokens.push(GreenToken { kind, span });"
         , "        id"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn store_children(&mut self, mark: usize) -> (u32, u32) {"
         , "        let len = self.child_stack.len() - mark;"
         , "        if len == 0 {"
         , "            return (0, 0);"
         , "        }"
         , "        let start = self.children.len() as u32;"
         , "        self.children.extend_from_slice(&self.child_stack[mark..]);"
         , "        (start, len as u32)"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn child_span(&self, c: ChildRef) -> Span {"
         , "        match c {"
         , "            ChildRef::Node { id, .. } => self.nodes[id as usize].span,"
         , "            ChildRef::Token { id, .. } => self.tokens[id as usize].span,"
         , "        }"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn apply_label(&mut self, mark: usize, start: u32, end: u32, lbl: LabelId) {"
         , "        if self.child_stack.len() == mark {"
         , "            if end > start {"
         , "                let tid = self.alloc_token(KIND_TEXT, Span { start, end });"
         , "                self.child_stack.push(ChildRef::Token { id: tid, label: Some(lbl) });"
         , "            }"
         , "        } else {"
         , "            for c in &mut self.child_stack[mark..] {"
         , "                match c {"
         , "                    ChildRef::Node { label, .. } if label.is_none() => *label = Some(lbl),"
         , "                    ChildRef::Token { label, .. } if label.is_none() => *label = Some(lbl),"
         , "                    _ => {}"
         , "                }"
         , "            }"
         , "        }"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn syntax_recovery(&mut self, start: u32, end: u32, mark: usize) {"
         , "        let len = self.child_stack.len() - mark;"
         , "        let (cs, cl) = if len == 1 {"
         , "            match self.child_stack[mark] {"
         , "                ChildRef::Node { id, label: None } => {"
         , "                    let gn = self.nodes[id as usize];"
         , "                    (gn.children_start, gn.children_len)"
         , "                }"
         , "                _ => self.store_children(mark),"
         , "            }"
         , "        } else {"
         , "            self.store_children(mark)"
         , "        };"
         , "        let err_id = self.alloc_node(KIND_ERROR, true, Span { start, end }, cs, cl);"
         , "        self.child_stack.truncate(mark);"
         , "        self.child_stack.push(ChildRef::Node { id: err_id, label: None });"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn fail_at(&mut self, pos: u32, exp_id: u32) {"
         , "        if self.cur_fail_pos != NO_IDX && self.cur_fail_pos > pos {"
         , "            return;"
         , "        }"
         , "        if self.cur_fail_pos == NO_IDX || pos > self.cur_fail_pos {"
         , "            self.cur_fail_pos = pos;"
         , "            self.cur_fail_exps.clear();"
         , "            self.cur_fail_exps.push(exp_id);"
         , "        } else if let Err(idx) = self.cur_fail_exps.binary_search(&exp_id) {"
         , "            self.cur_fail_exps.insert(idx, exp_id);"
         , "        }"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn save_fail(&mut self) -> SavedFail {"
         , "        let stack_mark = self.fail_save_stack.len();"
         , "        let pos = self.cur_fail_pos;"
         , "        if pos != NO_IDX {"
         , "            self.fail_save_stack.extend_from_slice(&self.cur_fail_exps);"
         , "        }"
         , "        self.cur_fail_pos = NO_IDX;"
         , "        self.cur_fail_exps.clear();"
         , "        SavedFail { pos, stack_mark }"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn restore_fail(&mut self, saved: SavedFail) {"
         , "        self.cur_fail_pos = saved.pos;"
         , "        self.cur_fail_exps.clear();"
         , "        if saved.pos != NO_IDX {"
         , "            self.cur_fail_exps.extend_from_slice(&self.fail_save_stack[saved.stack_mark..]);"
         , "        }"
         , "        self.fail_save_stack.truncate(saved.stack_mark);"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn snapshot_fail(&mut self) -> FailSnap {"
         , "        let pos = self.cur_fail_pos;"
         , "        if pos == NO_IDX {"
         , "            return FailSnap { pos: NO_IDX, exp: 0, len: 0 };"
         , "        }"
         , "        let len = self.cur_fail_exps.len() as u32;"
         , "        if len == 0 {"
         , "            FailSnap { pos, exp: 0, len: 0 }"
         , "        } else if len == 1 {"
         , "            FailSnap { pos, exp: self.cur_fail_exps[0], len: 1 }"
         , "        } else {"
         , "            let start = self.memo_exps.len() as u32;"
         , "            self.memo_exps.extend_from_slice(&self.cur_fail_exps);"
         , "            FailSnap { pos, exp: start, len }"
         , "        }"
         , "    }"
         , ""
         , "    fn merge_fail_slices(&mut self, a_pos: u32, a_start: usize, a_len: usize, b_pos: u32, b_start: usize, b_len: usize) {"
         , "        if a_pos == NO_IDX {"
         , "            return;"
         , "        }"
         , "        if b_pos == NO_IDX || a_pos > b_pos {"
         , "            self.cur_fail_pos = a_pos;"
         , "            self.cur_fail_exps.clear();"
         , "            self.cur_fail_exps.extend_from_slice(&self.fail_save_stack[a_start..a_start + a_len]);"
         , "            return;"
         , "        }"
         , "        if b_pos > a_pos {"
         , "            return;"
         , "        }"
         , "        let _ = (b_start, b_len);"
         , "        self.merge_buf.clear();"
         , "        let mut i = 0;"
         , "        let mut j = 0;"
         , "        while i < a_len && j < self.cur_fail_exps.len() {"
         , "            let va = self.fail_save_stack[a_start + i];"
         , "            let vb = self.cur_fail_exps[j];"
         , "            if va < vb {"
         , "                self.merge_buf.push(va);"
         , "                i += 1;"
         , "            } else if vb < va {"
         , "                self.merge_buf.push(vb);"
         , "                j += 1;"
         , "            } else {"
         , "                self.merge_buf.push(va);"
         , "                i += 1;"
         , "                j += 1;"
         , "            }"
         , "        }"
         , "        if i < a_len {"
         , "            self.merge_buf.extend_from_slice(&self.fail_save_stack[a_start + i..a_start + a_len]);"
         , "        }"
         , "        if j < self.cur_fail_exps.len() {"
         , "            self.merge_buf.extend_from_slice(&self.cur_fail_exps[j..]);"
         , "        }"
         , "        std::mem::swap(&mut self.cur_fail_exps, &mut self.merge_buf);"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn merge_saved_fail(&mut self, saved: SavedFail) {"
         , "        if saved.pos != NO_IDX {"
         , "            let a_len = self.fail_save_stack.len() - saved.stack_mark;"
         , "            let b_pos = self.cur_fail_pos;"
         , "            let b_len = self.cur_fail_exps.len();"
         , "            self.merge_fail_slices(saved.pos, saved.stack_mark, a_len, b_pos, 0, b_len);"
         , "        }"
         , "        self.fail_save_stack.truncate(saved.stack_mark);"
         , "    }"
         , ""
         , "    fn merge_fail_snap(&mut self, snap: FailSnap) {"
         , "        if snap.pos == NO_IDX {"
         , "            return;"
         , "        }"
         , "        if self.cur_fail_pos == NO_IDX || snap.pos > self.cur_fail_pos {"
         , "            self.cur_fail_pos = snap.pos;"
         , "            self.cur_fail_exps.clear();"
         , "            if snap.len == 1 {"
         , "                self.cur_fail_exps.push(snap.exp);"
         , "            } else if snap.len > 1 {"
         , "                let s = snap.exp as usize;"
         , "                self.cur_fail_exps.extend_from_slice(&self.memo_exps[s..s + snap.len as usize]);"
         , "            }"
         , "            return;"
         , "        }"
         , "        if self.cur_fail_pos > snap.pos {"
         , "            return;"
         , "        }"
         , "        if snap.len == 1 {"
         , "            if let Err(idx) = self.cur_fail_exps.binary_search(&snap.exp) {"
         , "                self.cur_fail_exps.insert(idx, snap.exp);"
         , "            }"
         , "        } else if snap.len > 1 {"
         , "            let s = snap.exp as usize;"
         , "            let e = s + snap.len as usize;"
         , "            self.merge_buf.clear();"
         , "            let mut i = s;"
         , "            let mut j = 0;"
         , "            while i < e && j < self.cur_fail_exps.len() {"
         , "                let va = self.memo_exps[i];"
         , "                let vb = self.cur_fail_exps[j];"
         , "                if va < vb {"
         , "                    self.merge_buf.push(va);"
         , "                    i += 1;"
         , "                } else if vb < va {"
         , "                    self.merge_buf.push(vb);"
         , "                    j += 1;"
         , "                } else {"
         , "                    self.merge_buf.push(va);"
         , "                    i += 1;"
         , "                    j += 1;"
         , "                }"
         , "            }"
         , "            if i < e {"
         , "                self.merge_buf.extend_from_slice(&self.memo_exps[i..e]);"
         , "            }"
         , "            if j < self.cur_fail_exps.len() {"
         , "                self.merge_buf.extend_from_slice(&self.cur_fail_exps[j..]);"
         , "            }"
         , "            std::mem::swap(&mut self.cur_fail_exps, &mut self.merge_buf);"
         , "        }"
         , "    }"
         , ""
         , "    fn merge_snaps(&mut self, a: FailSnap, b: FailSnap) -> FailSnap {"
         , "        if a.pos == NO_IDX { return b; }"
         , "        if b.pos == NO_IDX { return a; }"
         , "        if a.pos > b.pos { return a; }"
         , "        if b.pos > a.pos { return b; }"
         , "        let saved = self.save_fail();"
         , "        self.merge_fail_snap(a);"
         , "        self.merge_fail_snap(b);"
         , "        let out = self.snapshot_fail();"
         , "        self.restore_fail(saved);"
         , "        out"
         , "    }"
         , ""
         , "    fn push_error(&mut self, label: Option<LabelId>, message: Option<u32>, start: u32, end: u32, snap: FailSnap) {"
         , "        let exp_start = self.expected.len() as u32;"
         , "        if snap.pos != NO_IDX {"
         , "            if snap.len == 1 {"
         , "                self.expected.push(EXPECTED_DEFS[snap.exp as usize].0);"
         , "            } else if snap.len > 1 {"
         , "                let s = snap.exp as usize;"
         , "                for &id in &self.memo_exps[s..s + snap.len as usize] {"
         , "                    self.expected.push(EXPECTED_DEFS[id as usize].0);"
         , "                }"
         , "            }"
         , "        }"
         , "        let exp_len = self.expected.len() as u32 - exp_start;"
         , "        self.errors.push(SyntaxError { label, message, span: Span { start, end }, expected_start: exp_start, expected_len: exp_len });"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn memo_get(&self, table_id: usize, offset: u32) -> Option<MemoEntry> {"
         , "        let ci = (offset >> 5) as usize;"
         , "        let si = offset & 31;"
         , "        let t = &self.tables[table_id];"
         , "        if ci >= t.dir.len() || t.dir_gen[ci] != self.memo_gen {"
         , "            return None;"
         , "        }"
         , "        let chunk = &self.chunk_pool[t.dir[ci] as usize];"
         , "        if (chunk.mask & (1u32 << si)) == 0 {"
         , "            None"
         , "        } else {"
         , "            Some(chunk.entries[si as usize])"
         , "        }"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn memo_set(&mut self, table_id: usize, offset: u32, entry: MemoEntry) {"
         , "        let ci = (offset >> 5) as usize;"
         , "        let si = offset & 31;"
         , "        let gen = self.memo_gen;"
         , "        let pool_idx = {"
         , "            let t = &mut self.tables[table_id];"
         , "            if ci >= t.dir.len() {"
         , "                let new_len = (ci + 1).max(t.dir.len().saturating_mul(2)).max(8);"
         , "                t.dir.resize(new_len, 0);"
         , "                t.dir_gen.resize(new_len, 0);"
         , "            }"
         , "            if t.dir_gen[ci] != gen {"
         , "                let idx = self.chunk_pool_len;"
         , "                if idx < self.chunk_pool.len() {"
         , "                    self.chunk_pool[idx].mask = 0;"
         , "                } else {"
         , "                    self.chunk_pool.push(MemoChunk::empty());"
         , "                }"
         , "                self.chunk_pool_len = idx + 1;"
         , "                t.dir[ci] = idx as u32;"
         , "                t.dir_gen[ci] = gen;"
         , "                idx"
         , "            } else {"
         , "                t.dir[ci] as usize"
         , "            }"
         , "        };"
         , "        let chunk = &mut self.chunk_pool[pool_idx];"
         , "        chunk.entries[si as usize] = entry;"
         , "        chunk.mask |= 1u32 << si;"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn memo_delete(&mut self, table_id: usize, offset: u32) {"
         , "        let ci = (offset >> 5) as usize;"
         , "        let si = offset & 31;"
         , "        let t = &self.tables[table_id];"
         , "        if ci < t.dir.len() && t.dir_gen[ci] == self.memo_gen {"
         , "            let chunk = &mut self.chunk_pool[t.dir[ci] as usize];"
         , "            chunk.mask &= !(1u32 << si);"
         , "        }"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn replay_children(&mut self, cs: u32, cl: u32) {"
         , "        if cl == 0 {"
         , "            return;"
         , "        }"
         , "        if cl == NO_IDX {"
         , "            let mut cur = cs;"
         , "            while cur != NO_IDX {"
         , "                let sp = self.child_spans[cur as usize];"
         , "                if sp.len > 0 {"
         , "                    let s = sp.start as usize;"
         , "                    self.child_stack.extend_from_slice(&self.children[s..s + sp.len as usize]);"
         , "                }"
         , "                cur = sp.next;"
         , "            }"
         , "        } else {"
         , "            let s = cs as usize;"
         , "            self.child_stack.extend_from_slice(&self.children[s..s + cl as usize]);"
         , "        }"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn replay_errors(&mut self, es: u32, el: u32) {"
         , "        if el == 0 {"
         , "            return;"
         , "        }"
         , "        if el == NO_IDX {"
         , "            let mut cur = es;"
         , "            while cur != NO_IDX {"
         , "                let sp = self.err_spans[cur as usize];"
         , "                if sp.len > 0 {"
         , "                    let s = sp.start as usize;"
         , "                    for i in s..s + sp.len as usize {"
         , "                        self.errors.push(self.memo_errs[i].clone());"
         , "                    }"
         , "                }"
         , "                cur = sp.next;"
         , "            }"
         , "        } else {"
         , "            let s = es as usize;"
         , "            for i in s..s + el as usize {"
         , "                self.errors.push(self.memo_errs[i].clone());"
         , "            }"
         , "        }"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn store_memo_errs(&mut self, mark: usize) -> (u32, u32) {"
         , "        let len = self.errors.len() - mark;"
         , "        if len == 0 {"
         , "            return (0, 0);"
         , "        }"
         , "        let start = self.memo_errs.len() as u32;"
         , "        for i in mark..self.errors.len() {"
         , "            self.memo_errs.push(self.errors[i].clone());"
         , "        }"
         , "        (start, len as u32)"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn replay_entry(&mut self, e: MemoEntry) -> Res {"
         , "        self.merge_fail_snap(FailSnap { pos: e.fail_pos, exp: e.fail_exp, len: e.fail_len });"
         , "        self.cur_deps |= e.deps;"
         , "        self.cur_deps_overflow |= e.deps_overflow;"
         , "        match e.tag {"
         , "            0 => {"
         , "                self.replay_children(e.children_start, e.children_len);"
         , "                self.replay_errors(e.err_start, e.err_len);"
         , "                Res::Ok(e.end)"
         , "            }"
         , "            1 => Res::Fail,"
         , "            _ => Res::Throw { pos: e.end, label: e.throw_label, msg: e.throw_msg },"
         , "        }"
         , "    }"
         , ""
         , "    #[inline]"
         , "    fn log_undo(&mut self, table_id: usize, offset: u32, deps: u64, deps_overflow: bool) {"
         , "        if deps != 0 || deps_overflow {"
         , "            if let Some(log) = self.undo_logs.last_mut() {"
         , "                log.push(UndoEntry { table_id: table_id as u32, offset, deps, deps_overflow });"
         , "            }"
         , "        }"
         , "    }"
         , ""
         , "    fn end_iteration(&mut self, loop_bit: u64, overflow: bool) {"
         , "        if let Some(mut log) = self.undo_logs.pop() {"
         , "            let mut kept_end = 0;"
         , "            for i in 0..log.len() {"
         , "                let u = log[i];"
         , "                let stale = overflow || u.deps_overflow || (u.deps & loop_bit) != 0;"
         , "                if stale {"
         , "                    self.memo_delete(u.table_id as usize, u.offset);"
         , "                } else {"
         , "                    log[kept_end] = u;"
         , "                    kept_end += 1;"
         , "                }"
         , "            }"
         , "            log.truncate(kept_end);"
         , "            if let Some(parent) = self.undo_logs.last_mut() {"
         , "                parent.extend_from_slice(&log);"
         , "            }"
         , "        }"
         , "    }"
         , ""
         , "    fn memo_call(&mut self, table_id: usize, input: &str, start: u32, body: fn(&mut Self, &str, u32) -> Res) -> Res {"
         , "        if let Some(e) = self.memo_get(table_id, start) {"
         , "            return self.replay_entry(e);"
         , "        }"
         , "        let saved_fail = self.save_fail();"
         , "        let track_deps = self.lr_depth > 0;"
         , "        let saved_deps = self.cur_deps;"
         , "        let saved_ov = self.cur_deps_overflow;"
         , "        if track_deps {"
         , "            self.cur_deps = 0;"
         , "            self.cur_deps_overflow = false;"
         , "        }"
         , "        let err_mark = self.errors.len();"
         , "        let child_mark = self.child_stack.len();"
         , "        let res = body(self, input, start);"
         , "        let local_fail = self.snapshot_fail();"
         , "        self.merge_saved_fail(saved_fail);"
         , "        let (d, ov) = if track_deps {"
         , "            let ld = self.cur_deps;"
         , "            let lov = self.cur_deps_overflow;"
         , "            self.cur_deps = saved_deps | ld;"
         , "            self.cur_deps_overflow = saved_ov | lov;"
         , "            (ld, lov)"
         , "        } else {"
         , "            (0, false)"
         , "        };"
         , "        let entry = match res {"
         , "            Res::Ok(end) => {"
         , "                let (cs, cl) = self.store_children(child_mark);"
         , "                let (es, el) = self.store_memo_errs(err_mark);"
         , "                MemoEntry {"
         , "                    tag: 0, deps_overflow: ov, end, children_start: cs, children_len: cl,"
         , "                    fail_pos: local_fail.pos, fail_exp: local_fail.exp, fail_len: local_fail.len,"
         , "                    err_start: es, err_len: el, throw_label: 0, throw_msg: NO_IDX, deps: d,"
         , "                }"
         , "            }"
         , "            Res::Fail => {"
         , "                self.errors.truncate(err_mark);"
         , "                self.child_stack.truncate(child_mark);"
         , "                MemoEntry {"
         , "                    tag: 1, deps_overflow: ov, end: 0, children_start: 0, children_len: 0,"
         , "                    fail_pos: local_fail.pos, fail_exp: local_fail.exp, fail_len: local_fail.len,"
         , "                    err_start: 0, err_len: 0, throw_label: 0, throw_msg: NO_IDX, deps: d,"
         , "                }"
         , "            }"
         , "            Res::Throw { pos, label, msg } => {"
         , "                self.errors.truncate(err_mark);"
         , "                self.child_stack.truncate(child_mark);"
         , "                MemoEntry {"
         , "                    tag: 2, deps_overflow: ov, end: pos, children_start: 0, children_len: 0,"
         , "                    fail_pos: local_fail.pos, fail_exp: local_fail.exp, fail_len: local_fail.len,"
         , "                    err_start: 0, err_len: 0, throw_label: label, throw_msg: msg, deps: d,"
         , "                }"
         , "            }"
         , "        };"
         , "        self.memo_set(table_id, start, entry);"
         , "        self.log_undo(table_id, start, d, ov);"
         , "        res"
         , "    }"
         , ""
         , "    fn memo_lr_call(&mut self, table_id: usize, input: &str, start: u32, body: fn(&mut Self, &str, u32) -> Res) -> Res {"
         , "        if let Some(e) = self.memo_get(table_id, start) {"
         , "            return self.replay_entry(e);"
         , "        }"
         , "        let saved_fail = self.save_fail();"
         , "        let saved_deps = self.cur_deps;"
         , "        let saved_ov = self.cur_deps_overflow;"
         , "        let saved_depth = self.lr_depth;"
         , "        let k = saved_depth + 1;"
         , "        let (loop_bit, loop_ov) = if k <= 64 { (1u64 << (k - 1), false) } else { (0u64, true) };"
         , "        self.lr_depth = k;"
         , "        let err_mark = self.errors.len();"
         , "        let child_mark = self.child_stack.len();"
         , "        self.memo_set(table_id, start, MemoEntry {"
         , "            tag: 1, deps_overflow: loop_ov, end: 0, children_start: 0, children_len: 0,"
         , "            fail_pos: NO_IDX, fail_exp: 0, fail_len: 0,"
         , "            err_start: 0, err_len: 0, throw_label: 0, throw_msg: NO_IDX, deps: loop_bit,"
         , "        });"
         , "        let mut last_res = Res::Fail;"
         , "        let mut last_end: i64 = -1;"
         , "        let mut last_cs: u32 = 0;"
         , "        let mut last_cl: u32 = 0;"
         , "        let mut last_es: u32 = 0;"
         , "        let mut last_el: u32 = 0;"
         , "        let mut deps: u64 = 0;"
         , "        let mut deps_ov = false;"
         , "        loop {"
         , "            self.errors.truncate(err_mark);"
         , "            self.child_stack.truncate(child_mark);"
         , "            self.cur_deps = 0;"
         , "            self.cur_deps_overflow = false;"
         , "            self.undo_logs.push(Vec::new());"
         , "            let r = body(self, input, start);"
         , "            deps |= self.cur_deps;"
         , "            deps_ov |= self.cur_deps_overflow;"
         , "            self.end_iteration(loop_bit, loop_ov);"
         , "            match r {"
         , "                Res::Ok(j) if (j as i64) > last_end => {"
         , "                    let (cs, cl) = self.store_children(child_mark);"
         , "                    let (es, el) = self.store_memo_errs(err_mark);"
         , "                    last_res = Res::Ok(j);"
         , "                    last_end = j as i64;"
         , "                    last_cs = cs;"
         , "                    last_cl = cl;"
         , "                    last_es = es;"
         , "                    last_el = el;"
         , "                    self.memo_set(table_id, start, MemoEntry {"
         , "                        tag: 0, deps_overflow: loop_ov, end: j, children_start: cs, children_len: cl,"
         , "                        fail_pos: NO_IDX, fail_exp: 0, fail_len: 0,"
         , "                        err_start: es, err_len: el, throw_label: 0, throw_msg: NO_IDX, deps: loop_bit,"
         , "                    });"
         , "                }"
         , "                Res::Throw { .. } => {"
         , "                    last_res = r;"
         , "                    last_cs = 0;"
         , "                    last_cl = 0;"
         , "                    last_es = 0;"
         , "                    last_el = 0;"
         , "                    break;"
         , "                }"
         , "                _ => break,"
         , "            }"
         , "        }"
         , "        let final_deps = deps & !loop_bit;"
         , "        let final_ov = deps_ov;"
         , "        self.lr_depth = saved_depth;"
         , "        self.cur_deps = saved_deps | final_deps;"
         , "        self.cur_deps_overflow = saved_ov | final_ov;"
         , "        self.errors.truncate(err_mark);"
         , "        self.child_stack.truncate(child_mark);"
         , "        if let Res::Ok(_) = last_res {"
         , "            self.replay_children(last_cs, last_cl);"
         , "            self.replay_errors(last_es, last_el);"
         , "        }"
         , "        let f = self.snapshot_fail();"
         , "        self.merge_saved_fail(saved_fail);"
         , "        let entry = match last_res {"
         , "            Res::Ok(end) => MemoEntry {"
         , "                tag: 0, deps_overflow: final_ov, end, children_start: last_cs, children_len: last_cl,"
         , "                fail_pos: f.pos, fail_exp: f.exp, fail_len: f.len,"
         , "                err_start: last_es, err_len: last_el, throw_label: 0, throw_msg: NO_IDX, deps: final_deps,"
         , "            },"
         , "            Res::Fail => MemoEntry {"
         , "                tag: 1, deps_overflow: final_ov, end: 0, children_start: 0, children_len: 0,"
         , "                fail_pos: f.pos, fail_exp: f.exp, fail_len: f.len,"
         , "                err_start: 0, err_len: 0, throw_label: 0, throw_msg: NO_IDX, deps: final_deps,"
         , "            },"
         , "            Res::Throw { pos, label, msg } => MemoEntry {"
         , "                tag: 2, deps_overflow: final_ov, end: pos, children_start: 0, children_len: 0,"
         , "                fail_pos: f.pos, fail_exp: f.exp, fail_len: f.len,"
         , "                err_start: 0, err_len: 0, throw_label: label, throw_msg: msg, deps: final_deps,"
         , "            },"
         , "        };"
         , "        self.memo_set(table_id, start, entry);"
         , "        self.log_undo(table_id, start, final_deps, final_ov);"
         , "        last_res"
         , "    }"
         , ""
         , "    fn nomemo_call(&mut self, input: &str, start: u32, body: fn(&mut Self, &str, u32) -> Res) -> Res {"
         , "        let saved_fail = self.save_fail();"
         , "        let track_deps = self.lr_depth > 0;"
         , "        let saved_deps = self.cur_deps;"
         , "        let saved_ov = self.cur_deps_overflow;"
         , "        if track_deps {"
         , "            self.cur_deps = 0;"
         , "            self.cur_deps_overflow = false;"
         , "        }"
         , "        let err_mark = self.errors.len();"
         , "        let child_mark = self.child_stack.len();"
         , "        let res = body(self, input, start);"
         , "        self.merge_saved_fail(saved_fail);"
         , "        if track_deps {"
         , "            let ld = self.cur_deps;"
         , "            let lov = self.cur_deps_overflow;"
         , "            self.cur_deps = saved_deps | ld;"
         , "            self.cur_deps_overflow = saved_ov | lov;"
         , "        }"
         , "        match res {"
         , "            Res::Ok(_) => res,"
         , "            _ => {"
         , "                self.errors.truncate(err_mark);"
         , "                self.child_stack.truncate(child_mark);"
         , "                res"
         , "            }"
         , "        }"
         , "    }"
         , ""
         , "    fn rep_memo(&mut self, table_id: usize, input: &str, start: u32, body: fn(&mut Self, &str, u32) -> Res) -> Res {"
         , "        if let Some(e) = self.memo_get(table_id, start) {"
         , "            return self.replay_entry(e);"
         , "        }"
         , "        let frame_base = self.rep_frames.len();"
         , "        let mut pos = start;"
         , "        let tail_res: Res;"
         , "        let mut tail_child_span: u32 = NO_IDX;"
         , "        let mut tail_err_span: u32 = NO_IDX;"
         , "        let mut tail_fail: FailSnap;"
         , "        let mut tail_deps: u64;"
         , "        let mut tail_ov: bool;"
         , "        let track_deps = self.lr_depth > 0;"
         , "        loop {"
         , "            if let Some(e) = self.memo_get(table_id, pos) {"
         , "                tail_fail = FailSnap { pos: e.fail_pos, exp: e.fail_exp, len: e.fail_len };"
         , "                tail_deps = e.deps;"
         , "                tail_ov = e.deps_overflow;"
         , "                match e.tag {"
         , "                    0 => {"
         , "                        if e.children_len == NO_IDX {"
         , "                            tail_child_span = e.children_start;"
         , "                        } else if e.children_len > 0 {"
         , "                            let idx = self.child_spans.len() as u32;"
         , "                            self.child_spans.push(ChildSpan { start: e.children_start, len: e.children_len, next: NO_IDX });"
         , "                            tail_child_span = idx;"
         , "                        }"
         , "                        if e.err_len == NO_IDX {"
         , "                            tail_err_span = e.err_start;"
         , "                        } else if e.err_len > 0 {"
         , "                            let idx = self.err_spans.len() as u32;"
         , "                            self.err_spans.push(ErrSpan { start: e.err_start, len: e.err_len, next: NO_IDX });"
         , "                            tail_err_span = idx;"
         , "                        }"
         , "                        self.replay_children(e.children_start, e.children_len);"
         , "                        self.replay_errors(e.err_start, e.err_len);"
         , "                        tail_res = Res::Ok(e.end);"
         , "                    }"
         , "                    1 => tail_res = Res::Fail,"
         , "                    _ => tail_res = Res::Throw { pos: e.end, label: e.throw_label, msg: e.throw_msg },"
         , "                }"
         , "                break;"
         , "            }"
         , "            let saved_fail = self.save_fail();"
         , "            let saved_deps = self.cur_deps;"
         , "            let saved_ov = self.cur_deps_overflow;"
         , "            if track_deps {"
         , "                self.cur_deps = 0;"
         , "                self.cur_deps_overflow = false;"
         , "            }"
         , "            let saved_err = self.errors.len();"
         , "            let iter_child_mark = self.child_stack.len();"
         , "            let r = body(self, input, pos);"
         , "            let iter_fail = self.snapshot_fail();"
         , "            let (iter_deps, iter_ov) = if track_deps { (self.cur_deps, self.cur_deps_overflow) } else { (0, false) };"
         , "            match r {"
         , "                Res::Ok(k) if k > pos => {"
         , "                    let iter_child_len = self.child_stack.len() - iter_child_mark;"
         , "                    let iter_err_len = self.errors.len() - saved_err;"
         , "                    self.rep_frames.push(RepFrame {"
         , "                        offset: pos,"
         , "                        saved_fail,"
         , "                        iter_fail,"
         , "                        saved_deps,"
         , "                        saved_deps_overflow: saved_ov,"
         , "                        iter_deps,"
         , "                        iter_deps_overflow: iter_ov,"
         , "                        saved_err,"
         , "                        iter_err_len,"
         , "                        iter_child_mark,"
         , "                        iter_child_len,"
         , "                    });"
         , "                    pos = k;"
         , "                }"
         , "                Res::Throw { pos: tp, label, msg } => {"
         , "                    self.errors.truncate(saved_err);"
         , "                    self.child_stack.truncate(iter_child_mark);"
         , "                    let entry = MemoEntry {"
         , "                        tag: 2, deps_overflow: iter_ov, end: tp, children_start: 0, children_len: 0,"
         , "                        fail_pos: iter_fail.pos, fail_exp: iter_fail.exp, fail_len: iter_fail.len,"
         , "                        err_start: 0, err_len: 0, throw_label: label, throw_msg: msg, deps: iter_deps,"
         , "                    };"
         , "                    self.memo_set(table_id, pos, entry);"
         , "                    self.log_undo(table_id, pos, iter_deps, iter_ov);"
         , "                    self.restore_fail(saved_fail);"
         , "                    self.cur_deps = saved_deps;"
         , "                    self.cur_deps_overflow = saved_ov;"
         , "                    tail_res = Res::Throw { pos: tp, label, msg };"
         , "                    tail_fail = iter_fail;"
         , "                    tail_deps = iter_deps;"
         , "                    tail_ov = iter_ov;"
         , "                    break;"
         , "                }"
         , "                _ => {"
         , "                    self.errors.truncate(saved_err);"
         , "                    self.child_stack.truncate(iter_child_mark);"
         , "                    let entry = MemoEntry {"
         , "                        tag: 0, deps_overflow: iter_ov, end: pos, children_start: 0, children_len: 0,"
         , "                        fail_pos: iter_fail.pos, fail_exp: iter_fail.exp, fail_len: iter_fail.len,"
         , "                        err_start: 0, err_len: 0, throw_label: 0, throw_msg: NO_IDX, deps: iter_deps,"
         , "                    };"
         , "                    self.memo_set(table_id, pos, entry);"
         , "                    self.log_undo(table_id, pos, iter_deps, iter_ov);"
         , "                    self.restore_fail(saved_fail);"
         , "                    self.cur_deps = saved_deps;"
         , "                    self.cur_deps_overflow = saved_ov;"
         , "                    tail_res = Res::Ok(pos);"
         , "                    tail_fail = iter_fail;"
         , "                    tail_deps = iter_deps;"
         , "                    tail_ov = iter_ov;"
         , "                    break;"
         , "                }"
         , "            }"
         , "        }"
         , "        while self.rep_frames.len() > frame_base {"
         , "            let fr = self.rep_frames.pop().unwrap();"
         , "            let f_merged = self.merge_snaps(fr.iter_fail, tail_fail);"
         , "            let d_merged = fr.iter_deps | tail_deps;"
         , "            let ov_merged = fr.iter_deps_overflow | tail_ov;"
         , "            let entry = match tail_res {"
         , "                Res::Ok(end) => {"
         , "                    if fr.iter_child_len > 0 {"
         , "                        let cs = self.children.len() as u32;"
         , "                        self.children.extend_from_slice(&self.child_stack[fr.iter_child_mark..fr.iter_child_mark + fr.iter_child_len]);"
         , "                        let idx = self.child_spans.len() as u32;"
         , "                        self.child_spans.push(ChildSpan { start: cs, len: fr.iter_child_len as u32, next: tail_child_span });"
         , "                        tail_child_span = idx;"
         , "                    }"
         , "                    if fr.iter_err_len > 0 {"
         , "                        let es = self.memo_errs.len() as u32;"
         , "                        for i in fr.saved_err..fr.saved_err + fr.iter_err_len {"
         , "                            self.memo_errs.push(self.errors[i].clone());"
         , "                        }"
         , "                        let idx = self.err_spans.len() as u32;"
         , "                        self.err_spans.push(ErrSpan { start: es, len: fr.iter_err_len as u32, next: tail_err_span });"
         , "                        tail_err_span = idx;"
         , "                    }"
         , "                    let (cs, cl) = if tail_child_span == NO_IDX { (0, 0) } else { (tail_child_span, NO_IDX) };"
         , "                    let (es, el) = if tail_err_span == NO_IDX { (0, 0) } else { (tail_err_span, NO_IDX) };"
         , "                    MemoEntry {"
         , "                        tag: 0, deps_overflow: ov_merged, end, children_start: cs, children_len: cl,"
         , "                        fail_pos: f_merged.pos, fail_exp: f_merged.exp, fail_len: f_merged.len,"
         , "                        err_start: es, err_len: el, throw_label: 0, throw_msg: NO_IDX, deps: d_merged,"
         , "                    }"
         , "                }"
         , "                Res::Fail => {"
         , "                    self.errors.truncate(fr.saved_err);"
         , "                    self.child_stack.truncate(fr.iter_child_mark);"
         , "                    MemoEntry {"
         , "                        tag: 1, deps_overflow: ov_merged, end: 0, children_start: 0, children_len: 0,"
         , "                        fail_pos: f_merged.pos, fail_exp: f_merged.exp, fail_len: f_merged.len,"
         , "                        err_start: 0, err_len: 0, throw_label: 0, throw_msg: NO_IDX, deps: d_merged,"
         , "                    }"
         , "                }"
         , "                Res::Throw { pos: tp, label, msg } => {"
         , "                    self.errors.truncate(fr.saved_err);"
         , "                    self.child_stack.truncate(fr.iter_child_mark);"
         , "                    MemoEntry {"
         , "                        tag: 2, deps_overflow: ov_merged, end: tp, children_start: 0, children_len: 0,"
         , "                        fail_pos: f_merged.pos, fail_exp: f_merged.exp, fail_len: f_merged.len,"
         , "                        err_start: 0, err_len: 0, throw_label: label, throw_msg: msg, deps: d_merged,"
         , "                    }"
         , "                }"
         , "            };"
         , "            self.memo_set(table_id, fr.offset, entry);"
         , "            self.log_undo(table_id, fr.offset, d_merged, ov_merged);"
         , "            self.restore_fail(fr.saved_fail);"
         , "            self.cur_deps = fr.saved_deps;"
         , "            self.cur_deps_overflow = fr.saved_deps_overflow;"
         , "            tail_fail = f_merged;"
         , "            tail_deps = d_merged;"
         , "            tail_ov = ov_merged;"
         , "        }"
         , "        self.merge_fail_snap(tail_fail);"
         , "        self.cur_deps |= tail_deps;"
         , "        self.cur_deps_overflow |= tail_ov;"
         , "        tail_res"
         , "    }"
         , ""
         , "    fn encode_result_cbor(&mut self, body: &[u8], input_len: u32, root_kind: KindId, root_cs: u32, root_cl: u32) {"
         , "        let out = &mut self.out_cbor;"
         , "        let nodes = &self.nodes;"
         , "        let tokens = &self.tokens;"
         , "        let children = &self.children;"
         , "        let errors = &self.errors;"
         , "        let expected = &self.expected;"
         , "        let line_starts = &self.line_starts;"
         , "        let cbor_stack = &mut self.cbor_stack;"
         , "        out.push(0xa3);"
         , "        cbor_bytes_str(out, b\"cst\");"
         , "        cbor_stack.clear();"
         , "        cbor_stack.push(CborFrame::Node {"
         , "            kind: root_kind,"
         , "            label: None,"
         , "            start: 0,"
         , "            end: input_len,"
         , "            children_start: root_cs,"
         , "            children_len: root_cl,"
         , "            next_idx: 0,"
         , "            cur_pos: Pos { offset: 0, line: 1, column: 1 },"
         , "        });"
         , "        while let Some(frame) = cbor_stack.pop() {"
         , "            match frame {"
         , "                CborFrame::EndArray => {}"
         , "                CborFrame::Node { kind, label, start, end, children_start, children_len, next_idx, cur_pos } => {"
         , "                    if next_idx == 0 {"
         , "                        let start_pos = if start == 0 {"
         , "                            Pos { offset: 0, line: 1, column: 1 }"
         , "                        } else {"
         , "                            cur_pos"
         , "                        };"
         , "                        let end_pos = if end == start {"
         , "                            start_pos"
         , "                        } else {"
         , "                            advance_pos(start_pos, &body[start as usize..end as usize])"
         , "                        };"
         , "                        let total_kids = count_kids_with_gaps(nodes, tokens, children, start, end, children_start, children_len);"
         , "                        out.push(0xa5);"
         , "                        cbor_bytes_str(out, b\"type\");"
         , "                        if kind == KIND_ERROR {"
         , "                            cbor_bytes_str(out, b\"error\");"
         , "                        } else {"
         , "                            cbor_bytes_str(out, b\"rule\");"
         , "                        }"
         , "                        cbor_bytes_str(out, b\"kind\");"
         , "                        cbor_str(out, KIND_NAMES[kind as usize]);"
         , "                        cbor_bytes_str(out, b\"label\");"
         , "                        match label {"
         , "                            Some(l) => cbor_str(out, LABELS[l as usize]),"
         , "                            None => out.push(0xf6),"
         , "                        }"
         , "                        cbor_bytes_str(out, b\"range\");"
         , "                        encode_range(out, start_pos, end_pos);"
         , "                        cbor_bytes_str(out, b\"children\");"
         , "                        cbor_head(out, 4, total_kids as u64);"
         , "                        cbor_stack.push(CborFrame::EndArray);"
         , "                    }"
         , "                    if next_idx < children_len {"
         , "                        let ch = children[(children_start + next_idx) as usize];"
         , "                        let ch_span = child_ref_span(nodes, tokens, ch);"
         , "                        let mut pos_after_gap = cur_pos;"
         , "                        if ch_span.start > cur_pos.offset {"
         , "                            pos_after_gap = advance_pos(cur_pos, &body[cur_pos.offset as usize..ch_span.start as usize]);"
         , "                            encode_token(out, KIND_TEXT, None, cur_pos, pos_after_gap, &body[cur_pos.offset as usize..ch_span.start as usize]);"
         , "                        }"
         , "                        let end_of_ch = advance_pos(pos_after_gap, &body[ch_span.start as usize..ch_span.end as usize]);"
         , "                        cbor_stack.push(CborFrame::Node {"
         , "                            kind, label, start, end, children_start, children_len,"
         , "                            next_idx: next_idx + 1,"
         , "                            cur_pos: end_of_ch,"
         , "                        });"
         , "                        match ch {"
         , "                            ChildRef::Node { id, label: clbl } => {"
         , "                                let gn = nodes[id as usize];"
         , "                                cbor_stack.push(CborFrame::Node {"
         , "                                    kind: gn.kind,"
         , "                                    label: clbl,"
         , "                                    start: gn.span.start,"
         , "                                    end: gn.span.end,"
         , "                                    children_start: gn.children_start,"
         , "                                    children_len: gn.children_len,"
         , "                                    next_idx: 0,"
         , "                                    cur_pos: pos_after_gap,"
         , "                                });"
         , "                            }"
         , "                            ChildRef::Token { id, label: clbl } => {"
         , "                                let gt = tokens[id as usize];"
         , "                                encode_token(out, gt.kind, clbl, pos_after_gap, end_of_ch, &body[gt.span.start as usize..gt.span.end as usize]);"
         , "                            }"
         , "                        }"
         , "                    } else if end > cur_pos.offset {"
         , "                        let end_pos = advance_pos(cur_pos, &body[cur_pos.offset as usize..end as usize]);"
         , "                        encode_token(out, KIND_TEXT, None, cur_pos, end_pos, &body[cur_pos.offset as usize..end as usize]);"
         , "                    }"
         , "                }"
         , "            }"
         , "        }"
         , "        cbor_bytes_str(out, b\"ast\");"
         , "        out.push(0xf6);"
         , "        cbor_bytes_str(out, b\"errors\");"
         , "        cbor_head(out, 4, errors.len() as u64);"
         , "        for err in errors {"
         , "            let s_pos = pos_at_lines(line_starts, body, err.span.start);"
         , "            let e_pos = pos_at_lines(line_starts, body, err.span.end);"
         , "            out.push(0xa5);"
         , "            cbor_bytes_str(out, b\"range\");"
         , "            encode_range(out, s_pos, e_pos);"
         , "            cbor_bytes_str(out, b\"label\");"
         , "            match err.label {"
         , "                Some(l) => cbor_str(out, LABELS[l as usize]),"
         , "                None => out.push(0xf6),"
         , "            }"
         , "            cbor_bytes_str(out, b\"message\");"
         , "            match err.message {"
         , "                Some(m) => cbor_str(out, MESSAGES[m as usize]),"
         , "                None => out.push(0xf6),"
         , "            }"
         , "            cbor_bytes_str(out, b\"expected\");"
         , "            let exps = &expected[err.expected_start as usize..(err.expected_start + err.expected_len) as usize];"
         , "            cbor_head(out, 4, exps.len() as u64);"
         , "            for &ex in exps {"
         , "                let def = EXPECTED_DEFS[expected_def_index(ex)];"
         , "                out.push(0xa2);"
         , "                cbor_bytes_str(out, b\"kind\");"
         , "                cbor_str(out, def.1);"
         , "                cbor_bytes_str(out, b\"text\");"
         , "                match def.2 {"
         , "                    Some(t) => cbor_str(out, t),"
         , "                    None => out.push(0xf6),"
         , "                }"
         , "            }"
         , "            cbor_bytes_str(out, b\"rendered\");"
         , "            encode_rendered_error(out, s_pos, err.message, exps);"
         , "        }"
         , "    }"
         , ""
         , "    fn count_kids_with_gaps(&self, start: u32, end: u32, cs: u32, cl: u32) -> usize {"
         , "        let mut count = 0usize;"
         , "        let mut pos = start;"
         , "        for i in 0..cl {"
         , "            let sp = self.child_span(self.children[(cs + i) as usize]);"
         , "            if sp.start > pos {"
         , "                count += 1;"
         , "            }"
         , "            count += 1;"
         , "            pos = sp.end;"
         , "        }"
         , "        if end > pos {"
         , "            count += 1;"
         , "        }"
         , "        count"
         , "    }"
         , ""
         ]
      ++ concatMap (renderRule env) (grammarRules g)
      ++ [ "}"
         , ""
         , "#[inline]"
         , "fn pos_at_lines(line_starts: &[u32], body: &[u8], offset: u32) -> Pos {"
         , "    let off = offset as usize;"
         , "    let line_idx = match line_starts.binary_search(&offset) {"
         , "        Ok(i) => i,"
         , "        Err(i) => i - 1,"
         , "    };"
         , "    let line_start = line_starts[line_idx] as usize;"
         , "    let mut col: u32 = 1;"
         , "    for &b in &body[line_start..off] {"
         , "        if (b & 0xC0) != 0x80 {"
         , "            col += 1;"
         , "        }"
         , "    }"
         , "    Pos { offset, line: (line_idx + 1) as u32, column: col }"
         , "}"
         , ""
         , "#[inline]"
         , "fn child_ref_span(nodes: &[GreenNode], tokens: &[GreenToken], c: ChildRef) -> Span {"
         , "    match c {"
         , "        ChildRef::Node { id, .. } => nodes[id as usize].span,"
         , "        ChildRef::Token { id, .. } => tokens[id as usize].span,"
         , "    }"
         , "}"
         , ""
         , "fn count_kids_with_gaps(nodes: &[GreenNode], tokens: &[GreenToken], children: &[ChildRef], start: u32, end: u32, cs: u32, cl: u32) -> usize {"
         , "    let mut count = 0usize;"
         , "    let mut pos = start;"
         , "    for i in 0..cl {"
         , "        let sp = child_ref_span(nodes, tokens, children[(cs + i) as usize]);"
         , "        if sp.start > pos {"
         , "            count += 1;"
         , "        }"
         , "        count += 1;"
         , "        pos = sp.end;"
         , "    }"
         , "    if end > pos {"
         , "        count += 1;"
         , "    }"
         , "    count"
         , "}"
         , ""
         , "#[inline]"
         , "fn expected_def_index(e: Expected) -> usize {"
         , "    match e {"
         , "        Expected::Name(i) | Expected::Literal(i) | Expected::Class(i) => i as usize,"
         , "        Expected::Any => " <> showT (expectedId env (ExpEntry ExpAny "")) <> ","
         , "        Expected::End => " <> showT (expectedId env (ExpEntry ExpEnd "")) <> ","
         , "    }"
         , "}"
         , ""
         , "#[inline]"
         , "fn advance_pos(mut pos: Pos, bytes: &[u8]) -> Pos {"
         , "    let mut i = 0usize;"
         , "    while i < bytes.len() {"
         , "        let b = bytes[i];"
         , "        if b < 0x80 {"
         , "            if b == 0x0A {"
         , "                pos.line += 1;"
         , "                pos.column = 1;"
         , "            } else {"
         , "                pos.column += 1;"
         , "            }"
         , "            i += 1;"
         , "        } else if b < 0xE0 {"
         , "            pos.column += 1;"
         , "            i += 2;"
         , "        } else if b < 0xF0 {"
         , "            pos.column += 1;"
         , "            i += 3;"
         , "        } else {"
         , "            pos.column += 1;"
         , "            i += 4;"
         , "        }"
         , "    }"
         , "    pos.offset += bytes.len() as u32;"
         , "    pos"
         , "}"
         , ""
         , "#[allow(dead_code)]"
         , "#[inline]"
         , "fn next_char(input: &str, pos: u32) -> Option<(char, u32)> {"
         , "    let rest = input.get(pos as usize..)?;"
         , "    let ch = rest.chars().next()?;"
         , "    Some((ch, ch.len_utf8() as u32))"
         , "}"
         , ""
         , "#[inline]"
         , "fn cbor_head(out: &mut Vec<u8>, major: u8, n: u64) {"
         , "    let tag = major << 5;"
         , "    if n < 24 {"
         , "        out.push(tag | (n as u8));"
         , "    } else if n < 0x100 {"
         , "        out.push(tag | 24);"
         , "        out.push(n as u8);"
         , "    } else if n < 0x10000 {"
         , "        out.push(tag | 25);"
         , "        out.extend_from_slice(&(n as u16).to_be_bytes());"
         , "    } else if n < 0x1_0000_0000 {"
         , "        out.push(tag | 26);"
         , "        out.extend_from_slice(&(n as u32).to_be_bytes());"
         , "    } else {"
         , "        out.push(tag | 27);"
         , "        out.extend_from_slice(&n.to_be_bytes());"
         , "    }"
         , "}"
         , ""
         , "#[inline]"
         , "fn cbor_bytes_str(out: &mut Vec<u8>, s: &[u8]) {"
         , "    cbor_head(out, 3, s.len() as u64);"
         , "    out.extend_from_slice(s);"
         , "}"
         , ""
         , "#[inline]"
         , "fn cbor_str(out: &mut Vec<u8>, s: &str) {"
         , "    cbor_bytes_str(out, s.as_bytes());"
         , "}"
         , ""
         , "#[inline]"
         , "fn encode_pos(out: &mut Vec<u8>, p: Pos) {"
         , "    out.push(0xa3);"
         , "    cbor_bytes_str(out, b\"offset\");"
         , "    cbor_head(out, 0, p.offset as u64);"
         , "    cbor_bytes_str(out, b\"line\");"
         , "    cbor_head(out, 0, p.line as u64);"
         , "    cbor_bytes_str(out, b\"column\");"
         , "    cbor_head(out, 0, p.column as u64);"
         , "}"
         , ""
         , "#[inline]"
         , "fn encode_range(out: &mut Vec<u8>, start: Pos, end: Pos) {"
         , "    out.push(0xa2);"
         , "    cbor_bytes_str(out, b\"start\");"
         , "    encode_pos(out, start);"
         , "    cbor_bytes_str(out, b\"end\");"
         , "    encode_pos(out, end);"
         , "}"
         , ""
         , "#[inline]"
         , "fn encode_token(out: &mut Vec<u8>, kind: KindId, label: Option<LabelId>, start: Pos, end: Pos, text: &[u8]) {"
         , "    out.push(0xa5);"
         , "    cbor_bytes_str(out, b\"type\");"
         , "    cbor_bytes_str(out, b\"token\");"
         , "    cbor_bytes_str(out, b\"kind\");"
         , "    cbor_str(out, KIND_NAMES[kind as usize]);"
         , "    cbor_bytes_str(out, b\"label\");"
         , "    match label {"
         , "        Some(l) => cbor_str(out, LABELS[l as usize]),"
         , "        None => out.push(0xf6),"
         , "    }"
         , "    cbor_bytes_str(out, b\"range\");"
         , "    encode_range(out, start, end);"
         , "    cbor_bytes_str(out, b\"text\");"
         , "    cbor_bytes_str(out, text);"
         , "}"
         , ""
         , "fn encode_invalid_utf8(out: &mut Vec<u8>, pos: Pos) {"
         , "    out.push(0xa4);"
         , "    cbor_bytes_str(out, b\"error\");"
         , "    cbor_bytes_str(out, b\"invalid UTF-8\");"
         , "    cbor_bytes_str(out, b\"offset\");"
         , "    cbor_head(out, 0, pos.offset as u64);"
         , "    cbor_bytes_str(out, b\"line\");"
         , "    cbor_head(out, 0, pos.line as u64);"
         , "    cbor_bytes_str(out, b\"column\");"
         , "    cbor_head(out, 0, pos.column as u64);"
         , "}"
         , ""
         , "fn encode_rendered_error(out: &mut Vec<u8>, pos: Pos, message: Option<u32>, exps: &[Expected]) {"
         , "    use std::fmt::Write;"
         , "    let mut s = String::new();"
         , "    let _ = write!(s, \"{}:{}: \", pos.line, pos.column);"
         , "    if let Some(m) = message {"
         , "        s.push_str(MESSAGES[m as usize]);"
         , "    } else if exps.is_empty() {"
         , "        s.push_str(\"parse error\");"
         , "    } else {"
         , "        s.push_str(\"expected \");"
         , "        for (i, &ex) in exps.iter().enumerate() {"
         , "            if i > 0 {"
         , "                if i + 1 == exps.len() {"
         , "                    s.push_str(\" or \");"
         , "                } else {"
         , "                    s.push_str(\", \");"
         , "                }"
         , "            }"
         , "            s.push_str(EXPECTED_DEFS[expected_def_index(ex)].3);"
         , "        }"
         , "    }"
         , "    cbor_str(out, &s);"
         , "}"
         ]
  where
    rules = grammarRules g
    units = unitRules g {grammarSyntax = Just (fromMaybe (Loc 0 1 1) (grammarSyntax g))}
    inlineSet = S.fromList (map unLoc (grammarInline g))
    tokenSet = S.fromList (map unLoc (grammarTokens g))
    nonInlineNames = [ruleName r | r <- rules, S.notMember (ruleName r) inlineSet]
    kindIds = M.fromList (zip nonInlineNames [2 ..])
    kindNames = "TEXT" : "ERROR" : nonInlineNames
    triviaKindIds = [M.findWithDefault 0 (unLoc t) kindIds | t <- grammarTrivia g, M.member (unLoc t) kindIds]
    ruleIds = M.fromList (zip (map ruleName rules) [0 ..])
    startName = analysisStart an
    startId = M.findWithDefault 0 startName ruleIds
    startKind = M.findWithDefault 0 startName kindIds
    extraEntries = [(unLoc e, M.findWithDefault 0 (unLoc e) ruleIds, M.findWithDefault 0 (unLoc e) kindIds) | e <- grammarEntries g, unLoc e /= startName]
    recoverMap = M.fromList [(unLoc l, unLoc r) | (l, r) <- grammarRecovers g]
    expectMap = M.fromList [(unLoc r, unLoc d) | (r, d) <- grammarExpects g]
    messageMap = M.fromList [(unLoc l, unLoc m) | (l, m) <- grammarMessages g]
    (labelsSet, messagesSet, expectedSet) = collectStatics units messageMap expectMap g
    labelsList = S.toAscList labelsSet
    messagesList = S.toAscList messagesSet
    expectedList = sortBy (comparing (\(ExpEntry ek t) -> (expTag ek, t))) (S.toList expectedSet)
    labelsMap = M.fromList (zip labelsList [0 ..])
    messagesMap = M.fromList (zip messagesList [0 ..])
    labelMsgsMap = M.mapMaybe (`M.lookup` messagesMap) messageMap
    expectedMap = M.fromList (zip expectedList [0 ..])
    (memoRuleMap, repTableMap, numTables) = allocateTables g an
    env =
      RustEnv
        { reGrammar = g
        , reAnalysis = an
        , reUnits = units
        , reIgnorePreds = rustIgnorePredicates opts
        , reRuleIds = ruleIds
        , reKindIds = kindIds
        , reTokens = tokenSet
        , reInline = inlineSet
        , reLabels = labelsMap
        , reLabelMsgs = labelMsgsMap
        , reRecover = recoverMap
        , reExpect = expectMap
        , reExpected = expectedMap
        , reMemoRuleTable = memoRuleMap
        , reRepTables = repTableMap
        }

entryMethod :: RustEnv -> (Text, Int, Int) -> [Text]
entryMethod _ (name, rid, kid) =
  [ "    #[allow(non_snake_case)]"
  , "    pub fn parse_" <> sanitizeIdent name <> "_cbor_cst(&mut self, input: &[u8]) -> ParseOutput<'_> {"
  , "        self.parse_rule_cbor_cst(input, " <> showT kid <> ", Self::rule_" <> showT rid <> ")"
  , "    }"
  , ""
  ]

sanitizeIdent :: Text -> Text
sanitizeIdent t = T.map (\c -> if isIdentCh c then c else '_') t
  where
    isIdentCh c = ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '_'

allocateTables :: Grammar -> Analysis -> (M.Map Text Int, M.Map (Text, Int) Int, Int)
allocateTables g an = (ruleMap, repMap, nextId)
  where
    step (rm, rpm, tid) r =
      let memoMode = ruleMemoisation g an r
          (rm', tid1) = case memoMode of
            NotMemoised -> (rm, tid)
            MemoisedLeftRecursive -> (M.insert (ruleName r) tid rm, tid + 1)
            Memoised -> (M.insert (ruleName r) tid rm, tid + 1)
            MemoisedWithArguments -> (rm, tid)
          reps = ruleRepetitions g an r
          repStep (m, t) (k, rep)
            | repetitionMemoised rep = (M.insert (ruleName r, k) t m, t + 1)
            | otherwise = (m, t)
          (rpm', tid2) = foldl' repStep (rpm, tid1) (zip [1 :: Int ..] reps)
       in (rm', rpm', tid2)
    (ruleMap, repMap, nextId) =
      foldl' step (M.empty, M.empty, 0) (grammarRules g)

collectStatics :: Set Text -> M.Map Text Text -> M.Map Text Text -> Grammar -> (Set Text, Set Text, Set ExpEntry)
collectStatics units msgMap expMap g =
  let baseExps =
        S.fromList
          ( [ExpEntry ExpAny "", ExpEntry ExpEnd ""]
              ++ [ExpEntry ExpName d | d <- M.elems expMap]
          )
      baseMsgs = S.fromList (M.elems msgMap)
      go (ls, ms, es) r = foldl' goAlt (ls, ms, es) (ruleAlts r)
      goAlt acc a = foldl' goItem acc (altItems a)
      goItem (ls, ms, es) i =
        let ls' = case childLabel units i of
              Just l -> S.insert l ls
              Nothing -> ls
         in goExpr (ls', ms, es) (itemExpr i)
      goExpr (ls, ms, es) = \case
        ELit _ orig -> (ls, ms, S.insert (ExpEntry ExpLiteral orig) es)
        EClass _ orig -> (ls, ms, S.insert (ExpEntry ExpClass orig) es)
        EAny -> (ls, ms, es)
        ERef {} -> (ls, ms, es)
        EGroup alts -> foldl' (\acc items -> foldl' goItemNoLabel acc items) (ls, ms, es) alts
        EStar x -> goExpr (ls, ms, es) x
        EPlus x -> goExpr (ls, ms, es) x
        EOpt x -> goExpr (ls, ms, es) x
        EAnd x -> goExpr (ls, ms, es) x
        ENot x -> goExpr (ls, ms, es) x
        ECapture x -> goExpr (ls, ms, es) x
        ELabel _ x l -> goExpr (S.insert l ls, ms, es) x
        EPred {} -> (ls, ms, es)
        EDiscard x -> goExpr (ls, ms, es) x
        ETemplate {} -> (ls, ms, es)
      goItemNoLabel acc i = goExpr acc (itemExpr i)
   in foldl' go (S.empty, baseMsgs, baseExps) (grammarRules g)

expTag :: ExpKind -> Int
expTag = \case
  ExpName -> 0
  ExpLiteral -> 1
  ExpClass -> 2
  ExpAny -> 3
  ExpEnd -> 4

expKindStr :: ExpKind -> Text
expKindStr = \case
  ExpName -> "name"
  ExpLiteral -> "literal"
  ExpClass -> "class"
  ExpAny -> "any"
  ExpEnd -> "end"

expCtor :: Int -> ExpKind -> Text
expCtor i = \case
  ExpName -> "Expected::Name(" <> showT i <> ")"
  ExpLiteral -> "Expected::Literal(" <> showT i <> ")"
  ExpClass -> "Expected::Class(" <> showT i <> ")"
  ExpAny -> "Expected::Any"
  ExpEnd -> "Expected::End"

expTextOpt :: ExpKind -> Text -> Text
expTextOpt ek txt = case ek of
  ExpAny -> "None"
  ExpEnd -> "None"
  _ -> "Some(" <> rustStr txt <> ")"

expRender :: ExpKind -> Text -> Text
expRender ek txt = case ek of
  ExpAny -> "any character"
  ExpEnd -> "end of input"
  _ -> txt

expectedId :: RustEnv -> ExpEntry -> Int
expectedId env e = M.findWithDefault 0 e (reExpected env)

labelId :: RustEnv -> Text -> Int
labelId env l = M.findWithDefault 0 l (reLabels env)

-- Rule & expression emission --------------------------------------------------

data RGenState = RGenState !Int !Int !(M.Map Int [Text]) -- fresh counter, rep counter, helper fns
data RGen a = RGen {runRGen :: RGenState -> (a, RGenState)}

instance Functor RGen where
  fmap f (RGen g) = RGen $ \s -> let (a, s') = g s in (f a, s')

instance Applicative RGen where
  pure a = RGen $ \s -> (a, s)
  RGen f <*> RGen x = RGen $ \s -> let (g, s1) = f s; (a, s2) = x s1 in (g a, s2)

instance Monad RGen where
  RGen g >>= k = RGen $ \s -> let (a, s1) = g s in runRGen (k a) s1

freshVar :: RGen Int
freshVar = RGen $ \(RGenState v r hs) -> (v, RGenState (v + 1) r hs)

nextRep :: RGen Int
nextRep = RGen $ \(RGenState v r hs) -> (r + 1, RGenState v (r + 1) hs)

addHelper :: Int -> [Text] -> RGen ()
addHelper hid lines' = RGen $ \(RGenState v r hs) -> ((), RGenState v r (M.insert hid lines' hs))

renderRule :: RustEnv -> Rule -> [Text]
renderRule env r =
  let name = ruleName r
      rid = M.findWithDefault 0 name (reRuleIds env)
      memoMode = ruleMemoisation (reGrammar env) (reAnalysis env) r
      (bodyLines, RGenState _ _ helpers) = runRGen (genRuleBody env r) (RGenState 0 0 M.empty)
      wrapper = case memoMode of
        NotMemoised -> "self.nomemo_call(input, start, Self::rule_" <> showT rid <> "_body)"
        MemoisedLeftRecursive -> "self.memo_lr_call(" <> showT (M.findWithDefault 0 name (reMemoRuleTable env)) <> ", input, start, Self::rule_" <> showT rid <> "_body)"
        Memoised -> "self.memo_call(" <> showT (M.findWithDefault 0 name (reMemoRuleTable env)) <> ", input, start, Self::rule_" <> showT rid <> "_body)"
        MemoisedWithArguments -> "Res::Fail"
      expectRaw = case M.lookup name (reExpect env) of
        Nothing -> bodyLines
        Just d ->
          let eid = expectedId env (ExpEntry ExpName d)
           in [ "        let exp_saved = self.save_fail();"
              , "        let exp_res = {"
              ]
                ++ map ("    " <>) bodyLines
                ++ [ "        };"
                   , "        if self.cur_fail_pos == start {"
                   , "            self.cur_fail_exps.clear();"
                   , "            self.cur_fail_exps.push(" <> showT eid <> ");"
                   , "        }"
                   , "        self.merge_saved_fail(exp_saved);"
                   , "        exp_res"
                   ]
      cleanWrapTree = genRuleWrapped env rid name expectRaw
   in [ "    // rule: " <> name
      , "    fn rule_" <> showT rid <> "(&mut self, input: &str, start: u32) -> Res {"
      , "        " <> wrapper
      , "    }"
      , ""
      , "    fn rule_" <> showT rid <> "_body(&mut self, input: &str, start: u32) -> Res {"
      , "        let _ = (input, start);"
      ]
        ++ cleanWrapTree
        ++ ["    }", ""]
        ++ concat (M.elems helpers)

genRuleWrapped :: RustEnv -> Int -> Text -> [Text] -> [Text]
genRuleWrapped env _ name inner
  | S.member name (reInline env) = inner
  | S.member name (reTokens env) =
      let kid = M.findWithDefault 0 name (reKindIds env)
       in [ "        let tree_mark = self.child_stack.len();"
          , "        let tree_res = {"
          ]
            ++ map ("    " <>) inner
            ++ [ "        };"
               , "        match tree_res {"
               , "            Res::Ok(end) => {"
               , "                self.child_stack.truncate(tree_mark);"
               , "                let tid = self.alloc_token(" <> showT kid <> ", Span { start, end });"
               , "                self.child_stack.push(ChildRef::Token { id: tid, label: None });"
               , "                Res::Ok(end)"
               , "            }"
               , "            other => {"
               , "                self.child_stack.truncate(tree_mark);"
               , "                other"
               , "            }"
               , "        }"
               ]
  | otherwise =
      let kid = M.findWithDefault 0 name (reKindIds env)
       in [ "        let tree_mark = self.child_stack.len();"
          , "        let tree_res = {"
          ]
            ++ map ("    " <>) inner
            ++ [ "        };"
               , "        match tree_res {"
               , "            Res::Ok(end) => {"
               , "                let (cs, cl) = self.store_children(tree_mark);"
               , "                let nid = self.alloc_node(" <> showT kid <> ", false, Span { start, end }, cs, cl);"
               , "                self.child_stack.truncate(tree_mark);"
               , "                self.child_stack.push(ChildRef::Node { id: nid, label: None });"
               , "                Res::Ok(end)"
               , "            }"
               , "            other => {"
               , "                self.child_stack.truncate(tree_mark);"
               , "                other"
               , "            }"
               , "        }"
               ]

genRuleBody :: RustEnv -> Rule -> RGen [Text]
genRuleBody env r = genChoice env (ruleName r) True "start" (map altItems (ruleAlts r))

genChoice :: RustEnv -> Text -> Bool -> Text -> [[Item]] -> RGen [Text]
genChoice _ _ _ _ [] = pure ["        Res::Fail"]
genChoice env rname honorBind posVar [items] = genSeq env rname honorBind posVar items
genChoice env rname honorBind posVar alts = do
  v <- freshVar
  let resVar = "ch_r_" <> showT v
      errVar = "ch_e_" <> showT v
      markVar = "ch_m_" <> showT v
      blk = "ch_b_" <> showT v
  bodies <- mapM (genSeq env rname honorBind posVar) alts
  let headLines =
        [ "        let " <> errVar <> " = self.errors.len();"
        , "        let " <> markVar <> " = self.child_stack.len();"
        , "        let " <> resVar <> ": Res = '" <> blk <> ": {"
        ]
      altLines = concatMap (emitAlt errVar markVar blk) (zip [1 :: Int ..] bodies)
      total = length bodies
      emitAlt errV markV b (idx, ls)
        | idx < total =
            [ "            match {"
            ]
              ++ map ("        " <>) ls
              ++ [ "            } {"
                 , "                Res::Ok(j) => break '" <> b <> " Res::Ok(j),"
                 , "                Res::Throw { pos, label, msg } => {"
                 , "                    self.errors.truncate(" <> errV <> ");"
                 , "                    self.child_stack.truncate(" <> markV <> ");"
                 , "                    break '" <> b <> " Res::Throw { pos, label, msg };"
                 , "                }"
                 , "                Res::Fail => {"
                 , "                    self.errors.truncate(" <> errV <> ");"
                 , "                    self.child_stack.truncate(" <> markV <> ");"
                 , "                }"
                 , "            }"
                 ]
        | otherwise =
            map ("    " <>) ls
  pure (headLines ++ altLines ++ ["        };", "        " <> resVar])

genSeq :: RustEnv -> Text -> Bool -> Text -> [Item] -> RGen [Text]
genSeq _ _ _ posVar [] = pure ["        Res::Ok(" <> posVar <> ")"]
genSeq env rname honorBind posVar items = do
  v <- freshVar
  let blk = "sq_" <> showT v
      curPos = "p_" <> showT v
      go [] = pure ["            Res::Ok(" <> curPos <> ")"]
      go (i : rest) = do
        itemLines <- genItem env rname honorBind curPos i
        restLines <- go rest
        pure $
          [ "            match {"
          ]
            ++ map ("        " <>) itemLines
            ++ [ "            } {"
               , "                Res::Ok(nx) => " <> curPos <> " = nx,"
               , "                other => break '" <> blk <> " other,"
               , "            }"
               ]
            ++ restLines
  inner <- go items
  pure $
    [ "        let mut " <> curPos <> " = " <> posVar <> ";"
    , "        '" <> blk <> ": {"
    ]
      ++ inner
      ++ ["        }"]

genItem :: RustEnv -> Text -> Bool -> Text -> Item -> RGen [Text]
genItem env rname honorBind posVar i = do
  body <- genExpr env rname posVar (itemExpr i)
  case (honorBind, childLabel (reUnits env) i) of
    (True, Just lbl) -> do
      v <- freshVar
      let lid = labelId env lbl
          mk = "lm_" <> showT v
          rs = "lr_" <> showT v
      pure $
        [ "        let " <> mk <> " = self.child_stack.len();"
        , "        let " <> rs <> " = {"
        ]
          ++ map ("    " <>) body
          ++ [ "        };"
             , "        match " <> rs <> " {"
             , "            Res::Ok(end) => {"
             , "                self.apply_label(" <> mk <> ", " <> posVar <> ", end, " <> showT lid <> ");"
             , "                Res::Ok(end)"
             , "            }"
             , "            other => other,"
             , "        }"
             ]
    _ -> pure body

genExpr :: RustEnv -> Text -> Text -> Expr -> RGen [Text]
genExpr env rname posVar = \case
  ELit lit orig -> do
    let eid = expectedId env (ExpEntry ExpLiteral orig)
    if T.null lit
      then pure ["        Res::Ok(" <> posVar <> ")"]
      else
        pure
          [ "        if input.as_bytes()[" <> posVar <> " as usize..].starts_with(" <> rustBytes lit <> ") {"
          , "            Res::Ok(" <> posVar <> " + " <> showT (utf8ByteLen lit) <> ")"
          , "        } else {"
          , "            self.fail_at(" <> posVar <> ", " <> showT eid <> ");"
          , "            Res::Fail"
          , "        }"
          ]
  EClass ranges orig -> do
    let eid = expectedId env (ExpEntry ExpClass orig)
        predExpr = rangePred "ch" ranges
    pure
      [ "        match next_char(input, " <> posVar <> ") {"
      , "            Some((ch, clen)) if " <> predExpr <> " => Res::Ok(" <> posVar <> " + clen),"
      , "            _ => {"
      , "                self.fail_at(" <> posVar <> ", " <> showT eid <> ");"
      , "                Res::Fail"
      , "            }"
      , "        }"
      ]
  EAny -> do
    let eid = expectedId env (ExpEntry ExpAny "")
    pure
      [ "        match next_char(input, " <> posVar <> ") {"
      , "            Some((_, clen)) => Res::Ok(" <> posVar <> " + clen),"
      , "            None => {"
      , "                self.fail_at(" <> posVar <> ", " <> showT eid <> ");"
      , "                Res::Fail"
      , "            }"
      , "        }"
      ]
  ERef _ target [] ->
    let tid = M.findWithDefault 0 target (reRuleIds env)
     in pure ["        self.rule_" <> showT tid <> "(input, " <> posVar <> ")"]
  ERef {} -> pure ["        Res::Fail"]
  EGroup alts -> genChoice env rname False posVar alts
  EStar x -> genRepeat env rname posVar False x
  EPlus x -> genRepeat env rname posVar True x
  EOpt x -> do
    v <- freshVar
    let ev = "oe_" <> showT v
        mv = "om_" <> showT v
    body <- genExpr env rname posVar x
    pure $
      [ "        let " <> ev <> " = self.errors.len();"
      , "        let " <> mv <> " = self.child_stack.len();"
      , "        match {"
      ]
        ++ map ("    " <>) body
        ++ [ "        } {"
           , "            Res::Ok(end) => Res::Ok(end),"
           , "            Res::Fail => {"
           , "                self.errors.truncate(" <> ev <> ");"
           , "                self.child_stack.truncate(" <> mv <> ");"
           , "                Res::Ok(" <> posVar <> ")"
           , "            }"
           , "            Res::Throw { pos, label, msg } => {"
           , "                self.errors.truncate(" <> ev <> ");"
           , "                self.child_stack.truncate(" <> mv <> ");"
           , "                Res::Throw { pos, label, msg }"
           , "            }"
           , "        }"
           ]
  EAnd x -> do
    v <- freshVar
    let ev = "ae_" <> showT v
        mv = "am_" <> showT v
    body <- genExpr env rname posVar x
    pure $
      [ "        let " <> ev <> " = self.errors.len();"
      , "        let " <> mv <> " = self.child_stack.len();"
      , "        let ar = {"
      ]
        ++ map ("    " <>) body
        ++ [ "        };"
           , "        self.errors.truncate(" <> ev <> ");"
           , "        self.child_stack.truncate(" <> mv <> ");"
           , "        match ar {"
           , "            Res::Ok(_) => Res::Ok(" <> posVar <> "),"
           , "            _ => Res::Fail,"
           , "        }"
           ]
  ENot x -> do
    v <- freshVar
    let fv = "nf_" <> showT v
        ev = "ne_" <> showT v
        mv = "nm_" <> showT v
    body <- genExpr env rname posVar x
    pure $
      [ "        let " <> fv <> " = self.save_fail();"
      , "        let " <> ev <> " = self.errors.len();"
      , "        let " <> mv <> " = self.child_stack.len();"
      , "        let nr = {"
      ]
        ++ map ("    " <>) body
        ++ [ "        };"
           , "        self.restore_fail(" <> fv <> ");"
           , "        self.errors.truncate(" <> ev <> ");"
           , "        self.child_stack.truncate(" <> mv <> ");"
           , "        match nr {"
           , "            Res::Ok(_) => Res::Fail,"
           , "            _ => Res::Ok(" <> posVar <> "),"
           , "        }"
           ]
  ECapture x -> genExpr env rname posVar x
  EDiscard x -> genExpr env rname posVar x
  EPred _ _ ->
    if reIgnorePreds env
      then pure ["        Res::Ok(" <> posVar <> ")"]
      else pure ["        Res::Fail"]
  ELabel _ x lbl -> do
    v <- freshVar
    let lid = labelId env lbl
        mOpt = M.lookup lbl (reLabelMsgs env)
        msgExpr = maybe "NO_IDX" showT mOpt
        msgOptExpr = maybe "None" (\m -> "Some(" <> showT m <> ")") mOpt
        fv = "lf_" <> showT v
        ev = "le_" <> showT v
        mv = "lm_" <> showT v
        lv = "ll_" <> showT v
        rv = "lr_" <> showT v
    body <- genExpr env rname posVar x
    case M.lookup lbl (reRecover env) of
      Nothing ->
        pure $
          [ "        let " <> fv <> " = self.save_fail();"
          , "        let " <> ev <> " = self.errors.len();"
          , "        let " <> mv <> " = self.child_stack.len();"
          , "        let " <> rv <> " = {"
          ]
            ++ map ("    " <>) body
            ++ [ "        };"
               , "        self.merge_saved_fail(" <> fv <> ");"
               , "        match " <> rv <> " {"
               , "            Res::Fail => {"
               , "                self.errors.truncate(" <> ev <> ");"
               , "                self.child_stack.truncate(" <> mv <> ");"
               , "                Res::Throw { pos: " <> posVar <> ", label: " <> showT lid <> ", msg: " <> msgExpr <> " }"
               , "            }"
               , "            other => other,"
               , "        }"
               ]
      Just recRule ->
        let recId = M.findWithDefault 0 recRule (reRuleIds env)
         in pure $
              [ "        let " <> fv <> " = self.save_fail();"
              , "        let " <> ev <> " = self.errors.len();"
              , "        let " <> mv <> " = self.child_stack.len();"
              , "        let " <> rv <> " = {"
              ]
                ++ map ("    " <>) body
                ++ [ "        };"
                   , "        let " <> lv <> " = self.snapshot_fail();"
                   , "        self.merge_saved_fail(" <> fv <> ");"
                   , "        match " <> rv <> " {"
                   , "            Res::Fail => {"
                   , "                self.errors.truncate(" <> ev <> ");"
                   , "                self.child_stack.truncate(" <> mv <> ");"
                   , "                match self.rule_" <> showT recId <> "(input, " <> posVar <> ") {"
                   , "                    Res::Ok(end) => {"
                   , "                        self.syntax_recovery(" <> posVar <> ", end, " <> mv <> ");"
                   , "                        self.push_error(Some(" <> showT lid <> "), " <> msgOptExpr <> ", " <> posVar <> ", end, " <> lv <> ");"
                   , "                        Res::Ok(end)"
                   , "                    }"
                   , "                    _ => {"
                   , "                        self.errors.truncate(" <> ev <> ");"
                   , "                        self.child_stack.truncate(" <> mv <> ");"
                   , "                        Res::Throw { pos: " <> posVar <> ", label: " <> showT lid <> ", msg: " <> msgExpr <> " }"
                   , "                    }"
                   , "                }"
                   , "            }"
                   , "            other => other,"
                   , "        }"
                   ]
  ETemplate {} -> pure ["        Res::Fail"]

genRepeat :: RustEnv -> Text -> Text -> Bool -> Expr -> RGen [Text]
genRepeat env rname posVar isPlus x = do
  repNum <- nextRep
  case M.lookup (rname, repNum) (reRepTables env) of
    Just tid -> do
      let rid = M.findWithDefault 0 rname (reRuleIds env)
          fnName = "rep_" <> showT rid <> "_" <> showT repNum
      body <- genExpr env rname "start" x
      addHelper
        tid
        ( [ "    fn " <> fnName <> "(&mut self, input: &str, start: u32) -> Res {"
          , "        let _ = (input, start);"
          ]
            ++ body
            ++ ["    }", ""]
        )
      if isPlus
        then
          pure
            [ "        match self.rep_memo(" <> showT tid <> ", input, " <> posVar <> ", Self::" <> fnName <> ") {"
            , "            Res::Ok(end) if end == " <> posVar <> " => Res::Fail,"
            , "            other => other,"
            , "        }"
            ]
        else pure ["        self.rep_memo(" <> showT tid <> ", input, " <> posVar <> ", Self::" <> fnName <> ")"]
    Nothing -> do
      v <- freshVar
      let pv = "rp_" <> showT v
          ev = "re_" <> showT v
          mv = "rm_" <> showT v
          rv = "rr_" <> showT v
      body <- genExpr env rname pv x
      let loopLines =
            [ "        let mut " <> pv <> " = " <> posVar <> ";"
            , "        let " <> rv <> ": Res = loop {"
            , "            let " <> ev <> " = self.errors.len();"
            , "            let " <> mv <> " = self.child_stack.len();"
            , "            match {"
            ]
              ++ map ("        " <>) body
              ++ [ "            } {"
                 , "                Res::Ok(nx) if nx > " <> pv <> " => " <> pv <> " = nx,"
                 , "                Res::Ok(_) | Res::Fail => {"
                 , "                    self.errors.truncate(" <> ev <> ");"
                 , "                    self.child_stack.truncate(" <> mv <> ");"
                 , "                    break Res::Ok(" <> pv <> ");"
                 , "                }"
                 , "                Res::Throw { pos, label, msg } => {"
                 , "                    self.errors.truncate(" <> ev <> ");"
                 , "                    self.child_stack.truncate(" <> mv <> ");"
                 , "                    break Res::Throw { pos, label, msg };"
                 , "                }"
                 , "            }"
                 , "        };"
                 ]
      if isPlus
        then
          pure $
            loopLines
              ++ [ "        match " <> rv <> " {"
                 , "            Res::Ok(end) if end == " <> posVar <> " => Res::Fail,"
                 , "            other => other,"
                 , "        }"
                 ]
        else pure (loopLines ++ ["        " <> rv])

-- Helpers ---------------------------------------------------------------------

showT :: Show a => a -> Text
showT = T.pack . show

utf8ByteLen :: Text -> Int
utf8ByteLen = T.foldl' (\n c -> n + charUtf8Len c) 0
  where
    charUtf8Len c
      | ord c < 0x80 = 1
      | ord c < 0x800 = 2
      | ord c < 0x10000 = 3
      | otherwise = 4

rustStr :: Text -> Text
rustStr t = "\"" <> T.concatMap esc t <> "\""
  where
    esc '"' = "\\\""
    esc '\\' = "\\\\"
    esc '\n' = "\\n"
    esc '\r' = "\\r"
    esc '\t' = "\\t"
    esc '\0' = "\\0"
    esc c
      | ord c < 0x20 || ord c == 0x7F = "\\u{" <> T.pack (showHex (ord c) "") <> "}"
      | otherwise = T.singleton c

rustBytes :: Text -> Text
rustBytes t = "b" <> rustStrEscAscii t
  where
    rustStrEscAscii s = "\"" <> T.concat (map escByte (concatMap utf8Bytes (T.unpack s))) <> "\""
    utf8Bytes c
      | n < 0x80 = [n]
      | n < 0x800 = [0xC0 + (n `div` 64), 0x80 + (n `mod` 64)]
      | n < 0x10000 =
          [ 0xE0 + (n `div` 4096)
          , 0x80 + ((n `div` 64) `mod` 64)
          , 0x80 + (n `mod` 64)
          ]
      | otherwise =
          [ 0xF0 + (n `div` 262144)
          , 0x80 + ((n `div` 4096) `mod` 64)
          , 0x80 + ((n `div` 64) `mod` 64)
          , 0x80 + (n `mod` 64)
          ]
      where
        n = ord c
    escByte b
      | b == 0x22 = "\\\""
      | b == 0x5C = "\\\\"
      | b == 0x0A = "\\n"
      | b == 0x0D = "\\r"
      | b == 0x09 = "\\t"
      | b >= 0x20 && b < 0x7F = T.singleton (toEnum b)
      | otherwise = "\\x" <> (if b < 16 then "0" else "") <> T.pack (showHex b "")

rangePred :: Text -> [(Char, Char)] -> Text
rangePred _ [] = "false"
rangePred var rs = "matches!(" <> var <> ", " <> T.intercalate " | " (map fmt rs) <> ")"
  where
    fmt (a, b)
      | a == b = rustChar a
      | otherwise = rustChar a <> "..=" <> rustChar b

rustChar :: Char -> Text
rustChar c = "'" <> esc c <> "'"
  where
    esc '\'' = "\\'"
    esc '\\' = "\\\\"
    esc '\n' = "\\n"
    esc '\r' = "\\r"
    esc '\t' = "\\t"
    esc '\0' = "\\0"
    esc ch
      | ord ch < 0x20 || ord ch >= 0x7F = "\\u{" <> T.pack (showHex (ord ch) "") <> "}"
      | otherwise = T.singleton ch
