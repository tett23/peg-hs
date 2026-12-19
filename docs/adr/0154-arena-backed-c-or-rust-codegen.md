# ADR 0154: STW GC を起こさないアリーナ方式の Rust コード生成バックエンドを追加する

Status: accepted

## 文脈

[STW 停止を発生させない手段の調査](../research/2026-12-16-zero-stw-parsing.md) が示すとおり、GHC のランタイムシステム（RTS）では `--nonmoving-gc` を用いても Gen 0 などの Stop-the-World（STW）停止を完全に 0 にできない。
そのため、[ロードマップ](../roadmap.md) では、`mimoid` 経路（[ADR 0136](0136-compile-generated-parsers-with-mimoid.md)）の拡張または `peg-codegen` からの C もしくは Rust アリーナコード生成により、STW GC なしでパースと CBOR 出力を実行する方針が挙げられている。

しかし、[2026-12-19 の再計測記録](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md) では、`mimoid` `9acdc6e` で `Peg.Runtime.Cbor.Direct` を有効化しても、Emet 20 KB 入力の全体中央値は 6,508.421 ms であった。
これは GHC `-O2`（[ボトルネック調査](../research/2026-12-18-mimoid-parser-bottleneck.md) の 20 KB 全体 488.773 ms）の約 13.3 倍にあたる。
プロファイル上位のワーカースレッドシンボルは `__mimoid_drop`（919）、`__mimoid_alloc_uninit`（436）、`_mimoid_free_cell`（379）、`_mimoid_force`（361）、`__mimoid_dup`（242）、`_mimoid_dispatch`（143）、`_mimoid_apply1`（70）と、すべて `mimoid` ランタイムの参照カウント（RC）、確保と解放、サンク強制、およびクロージャ適用が占めている。

過去に [ADR 0113](0113-c-library-of-the-grammar-interpreter.md) と [ADR 0136](0136-compile-generated-parsers-with-mimoid.md) は、解析の意味論が二つになり [ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の Lean 4 証明が及ばなくなることを理由に、Rust コード生成を採らなかった。
この制約は今も変わらないが、`mimoid` 経路だけでは Perceus RC とサンク評価のオーバーヘッドが残り、言語サーバー（LSP）の 16 ms 予算（[docs/budgets.md](../budgets.md)）との間に大きな隔たりがある。

そこで本 ADR は、既存の Haskell 生成経路（[ADR 0002](0002-standalone-code-generator.md)）と `mimoid` 経路（[ADR 0136](0136-compile-generated-parsers-with-mimoid.md)）を置き換えずに、任意選択（opt-in）のアリーナ方式ネイティブコード生成バックエンドを設計する。
生成対象言語は C11 と Rust を比較したうえで、Phase 1 の MVP 範囲、不変条件、および `PEGHS_CBOR_CST` とのパリティ検証手順を定める。

## 調査した事項

リポジトリのコードと記録から確認した事実は次のとおりである。

- `peg-codegen` は `packages/peg-codegen/src/Peg/Codegen.hs` の単一モジュールで構成され、Haskell モジュール生成のみを担当する（`Codegen.hs:4-47, 143-228, 330-390`）。テンプレート展開（`Peg.Grammar.Templates.expandTemplates`、`Codegen.hs:170, 225`）と文法検査（`Peg.Grammar.Check.check`、`Codegen.hs:171, 225`）は `Codegen.hs` から呼ばれており、生成対象言語に依存しない。
- `peg-hs gen`（`packages/peg-cli/app/Command/Gen.hs:17-51`）の現行オプションは `--output`（`-o`）、`--export`、`--debug-entry`、`--Werror`、`--strip-labels` のみであり、ターゲット言語を切り替えるオプションはない。
- `Peg.Grammar`（`packages/peg-grammar/src/Peg/Grammar.hs:107-161, 232-261`）の `Grammar` は `%syntax`、`%token`、`%trivia`、`%inline`、`%recover`、`%safe`、`%expect`、`%message`、`%nomemo`、`%start`、`%entry`、`%env`、`%tabstop`、`%{ ... }%` を保持し、`Expr` は `ELit`、`EClass`、`EAny`、`ERef`、`EGroup`、`EStar`、`EPlus`、`EOpt`、`EAnd`、`ENot`、`ECapture`、`ELabel`、`EPred`、`ETemplate`、`EDiscard` を持つ。
- `Peg.Runtime.Syntax`（`packages/peg-runtime/src/Peg/Runtime/Syntax.hs:109-160`）では、`SyntaxKind` が `Int` の `newtype` で `textKind = SyntaxKind 0`、`errorKind = SyntaxKind 1` が固定されており、CST は `GreenNode`、`GreenToken`、`GreenElement` の木構造で表される。
- `PEGHS_CBOR_CST` の参照実装コマンドは `peg-hs parse --interpret --ignore-predicates --no-ast --format cbor` であり（`scripts/test-entry-parity.sh:15-17, 309`）、`Entry.parseCborCst` と同様に正常時 `0`、構文エラーあり `1`、不正 UTF-8 時 `2` のコードを返す。
- [2026-12-19 の再計測記録](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md) の 20 KB 入力（`92b581dc8bb18a45.emet`、CBOR 6,637,137 B）での `mimoid` `9acdc6e`（`Direct.hs` 有効）の所要時間は 6,508.421 ms、最大 RSS は単発で 502,005,760 B、6 回連続で 503,169,024 B であり、ワーカースレッドの上位 7 シンボル（`<deduplicated_symbol>` を除く順位 1 から 5 および 7 から 8）はすべて `mimoid` ランタイム関数であった。

## C と Rust の比較と選定

アリーナ方式のコード生成先として C11 と Rust を比較した結果を表に示す。

| 比較項目 | C11 | Rust |
| --- | --- | --- |
| メモリ安全性と UB 防止 | 手動の境界検査とポインタ管理が必要であり、CI で ASan と UBSan が必須になる | インデックスベースのアリーナにより `#![forbid(unsafe_code)]` でパーサー本体と CBOR エンコーダを記述できる |
| ビルド依存 | `cc` や `clang`、`musl-gcc` のみでコンパイルでき、外部クレート依存なし | `rustc` が必要（外部クレート依存はゼロにできる） |
| Wasm 対応 | WASI SDK や Emscripten が必要 | `wasm32-unknown-unknown` と `wasm32-wasip1` を標準ツールチェーンで直接ビルドできる |
| 主な利用先（Emet 等）との統合 | `cc` ビルドスクリプトと `unsafe` FFI ラッパが必要 | Rust からそのままモジュールとして `include!` またはリンクでき、型安全な API になる |
| 他言語からの利用（C ABI） | そのまま C ABI の静的ライブラリになる | 薄い `extern "C"` ラッパを追加すれば C ABI で公開できる |
| パース間のメモリ解放 | バンプアリーナのオフセットを 0 に戻すだけ（O(1)） | `Vec::clear()` で確保済み容量を再利用しつつオフセットを 0 に戻す（O(1)） |

本 ADR では、Phase 1 の出力言語として **Rust（標準ライブラリのみ、外部クレート依存なし、パーサー本体は `#![forbid(unsafe_code)]`）** を採る。
主な理由は三つある。
第一に、インデックスベースのアリーナ（`u32` インデックスで `Vec` 内のノード、子要素、メモ表エントリを参照する構造）を採れば、ポインタ演算や寿命注釈の複雑さを避けてメモリ安全性と O(1) のアリーナリセットを両立できる。
第二に、現時点で最も切実な利用先である Emet が Rust 製であり、`wasm32` ビルドも Rust 標準ツールチェーンで完結する。
第三に、生成コードの不具合が未定義動作（UB）にならず、境界超過や不正インデックスが即座に検出可能なパニックまたはエラーとして顕在化する。

C11 バックエンドは、将来 `rustc` を置けない埋め込み先や純 C ホストから直接コンパイルする要件が具体化したときに、別 ADR で追加を検討する。

## 実装すること

### 1. Rust コード生成モジュールの追加

`packages/peg-codegen/src/Peg/Codegen/Rust.hs`（または同等モジュール）を新設し、既存の `Peg.Grammar.Templates.expandTemplates` と `Peg.Grammar.Check.check` を経由した `Grammar` および `Analysis` から、単一の自己完結した Rust ソースファイルを生成する関数 `generateRust` を実装する。
生成される Rust ファイルは外部クレートに依存せず、`std` のみ（将来的な `no_std` + `alloc` 移行を妨げない構成）でコンパイルできるようにする。

### 2. Phase 1（MVP）で対応する文法機能と非対応処理

Phase 1 で対応する文法機能は次のとおりである。

- `%syntax`、`%token`、`%trivia`、`%inline` によるロスレス構文木（`GreenNode` と `GreenToken` 相当）の構築。
- `%start`、`%entry`、`%nomemo`、`%expect`、`%message`、`%recover`、およびラベル付き式（`ELabel`）による packrat メモ化とエラー回復。
- `ELit`、`EClass`、`EAny`、`ERef`、`EGroup`、`EStar`、`EPlus`、`EOpt`、`EAnd`、`ENot`、`ECapture`、`EDiscard`、および展開済みテンプレート（`ETemplate`）。
- 入力の UTF-8 検証と先頭 BOM（`EF BB BF`）のスキップ（`Peg.Runtime.Input.decodeInput` 相当）。

`EPred`（`&{ ... }` および `!{ ... }`）を含む文法については、既定で生成を拒否し、エラー診断を返す。
ただし、`--ignore-predicates` に相当する明示オプションを与えた場合のみ、パリティ検証用に述語を無視して生成する。

### 3. アリーナと Packrat メモ表とエラー回復

生成されたパーサーは、`ParserArena` 構造体に構文木ノード、子要素参照、トークン（入力スライスへのバイト範囲 `(offset, len)`）、メモ表エントリ、およびエラー一覧を保持する。
すべての要素を `u32` インデックスで結びつけ、文字列は入力 `&[u8]` のゼロコピー参照で表すため、パース中のヒープ解放や RC 更新、サンク強制は一切発生しない。

連続パースでは、`ParserArena::reset` が各 `Vec` の長さを `0` に戻すだけで確保済みバッファを再利用する。
メモ表は世代カウンタ（`generation: u32`）で無効化するか、使用済みスロットだけを記録してリセットすることで、入力長に比例する全領域ゼロクリアを避ける。

### 4. 直接 CBOR CST エンコーダ

生成コードには、出力 `Vec<u8>` へ中間 JSON 木を作らずに直接書き出す CBOR エンコーダを含める。
エンコード形式は `PEGHS_CBOR_CST` 仕様（`{"cst": ..., "ast": null, "errors": [...]}`、および不正 UTF-8 時の `{"error": "invalid UTF-8", "offset": O, "line": L, "column": C}`）と 1 バイトも違わず一致させる。
位置情報（`offset`、`line`、`column`）の進行は、改行 `0x0A` で行番号を 1 増やして列番号を 1 に戻し、非 ASCII 文字は UTF-8 コードポイント単位で列番号を 1 増やす規則（`Peg.Runtime.Cbor.Direct.advance#` と同一）に従う。

### 5. CLI オプションの追加

`peg-hs gen`（`packages/peg-cli/app/Command/Gen.hs`）に `--target rust` オプション（既定値 `haskell`）と、述語を無視する `--ignore-predicates` オプションを追加する。
`--ignore-predicates` は `--target rust` 指定時のみ許可し、既定の `haskell` ターゲットと併用したときは終了コード 2 のエラーとする。
既存の `peg-hs gen GRAMMAR.hpeg` の既定動作（Haskell モジュール生成）は変更しない。

## 実装しないこと

- 既存の Haskell コード生成（`Peg.Codegen`）、`peg-runtime`、`libpeghs`、および `mimoid` 経路（[ADR 0136](0136-compile-generated-parsers-with-mimoid.md)、[ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md)）を削除または置き換えない。
- 任意の Haskell 述語（`EPred`）、Haskell アクション、`%{ ... }%` ブロック、`%env`、および `ast` フィールド（常に `null`）は Phase 1 では評価しない。
- [ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の Lean 4 形式検証を Rust 生成コードへ拡張する作業は Phase 1 に含めない。
- C11 バックエンドと `extern "C"` 静的ライブラリ生成の完全な公開 ABI 設計は、Phase 1 の実測とレビュー後に別 ADR で扱う。
- `peg-hs` のビルド依存やテスト必須要件に Rust コンパイラを無条件で追加することはしない（CI の専用ジョブまたは `rustc` 検出時実行として分離する）。

## 型とデータ構造

生成される Rust ランタイムの最小データ構造案は次のとおりである。
すべての木構造とエラー一覧は `ParserArena` 内の `Vec` に格納され、`u32` インデックスで参照される。

```rust
#![forbid(unsafe_code)]

pub type NodeId = u32;
pub type TokenId = u32;
pub type KindId = u32;
pub type LabelId = u32; // 生成コード内の静的ラベル文字列テーブル `LABELS` への添字

#[derive(Clone, Copy, Debug)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct GreenNode {
    pub kind: KindId,
    pub is_error: bool,
    pub span: Span,
    pub children_start: u32,
    pub children_len: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct GreenToken {
    pub kind: KindId,
    pub span: Span,
}

#[derive(Clone, Copy, Debug)]
pub enum ChildRef {
    Node { id: NodeId, label: Option<LabelId> },
    Token { id: TokenId, label: Option<LabelId> },
}

#[derive(Clone, Copy, Debug)]
pub enum Expected {
    Name(u32),    // 静的期待名テーブルへの添字
    Literal(u32),
    Class(u32),
    Any,
    End,
}

#[derive(Clone, Debug)]
pub struct SyntaxError {
    pub label: Option<LabelId>,
    pub message: Option<u32>, // 静的メッセージテーブルへの添字
    pub span: Span,
    pub expected_start: u32,
    pub expected_len: u32,
}

pub struct ParserArena {
    pub nodes: Vec<GreenNode>,
    pub tokens: Vec<GreenToken>,
    pub children: Vec<ChildRef>,
    pub errors: Vec<SyntaxError>,
    pub expected: Vec<Expected>,
    pub out_cbor: Vec<u8>,
    // Packrat memo table (chunked/generational, reset in O(1) or touched slots)
    pub memo_gen: u32,
}

pub struct ParseOutput<'a> {
    pub code: u8, // 0: ok, 1: syntax errors, 2: invalid UTF-8
    pub cbor: &'a [u8],
}
```

## CLI の呼び出しとヘルプ

`peg-hs gen` の呼び出し構文と実行例は次のとおりである。

```sh
# 既定（Haskell）
peg-hs gen grammar/Expr.hpeg -o src/Expr/Parser.hs

# Rust アリーナバックエンド（Phase 1 MVP）
peg-hs gen --target rust grammar/Doc.hpeg -o src/doc_parser.rs

# パリティ検証向けに述語を無視して Rust コードを生成
peg-hs gen --target rust --ignore-predicates grammar/Emet.hpeg -o emet_parser.rs
```

`peg-hs gen --help` で追加されるオプション行は次のとおりである。

```text
  --target LANG          output target: haskell (default) or rust
  --ignore-predicates    ignore Haskell predicates when generating with --target rust
```

## 不変条件

- `I1`: `--target rust` が受け入れた任意の `%syntax` 付き文法（ラベルあり）と任意の有効な UTF-8 入力について、生成された Rust パーサーの `parse_cbor_cst` の戻り値 `(code, cbor)` は `peg-hs parse --interpret --ignore-predicates --no-ast --format cbor` の終了コードおよび出力バイト列と 1 バイトも違わず一致する。
- `I2`: 任意の不正 UTF-8 入力（BOM 直後の不正バイト、過長エンコード、サロゲート、末尾切断を含む）について、`parse_cbor_cst` はパース規則を実行せず、終了コード `2` と `Peg.Runtime.Cbor.renderInvalidUtf8ErrorCbor` と同一のバイト列を返す。
- `I3`: 生成された Rust パーサーモジュールは `#![forbid(unsafe_code)]` の下で警告なしにコンパイルでき、外部クレートへ依存せず、トレーシング GC や Stop-the-World 停止を起こさない。
- `I4`: 同一の `ParserArena` インスタンスで最大規模の入力を用いて 1 回ウォームアップした後、その規模以下の任意の入力列を `N` 回繰り返しパースしたとき、各回の出力バイト列は単発実行時の出力バイト列と同一であり、`ParserArena` 内の各 `Vec::capacity()` の合計は増加しない。
- `I5`: `--target rust` を指定せずに `peg-hs gen` を実行したときの出力は、変更前と 1 バイトも違わない。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空入力（0 B）と BOM のみ（`EF BB BF`） | `peg-hs parse` と同一の終了コードと CBOR バイト列を返す | I1 |
| マルチバイト UTF-8 文字と改行（`\n`, `\r\n`）が混在する正常入力 | `offset`、`line`、`column` を含め `peg-hs parse` と完全一致する | I1 |
| 構文エラー回復と幅 0 の回復ノードを含む入力 | 終了コード `1`、`ast = null`、エラー一覧を含め完全一致する | I1 |
| 不正 UTF-8 バイト列（例: `[0x61, 0x0A, 0xFF]`、BOM 後の不正バイト） | パースせず終了コード `2` と所定のエラー CBOR を返す | I2 |
| 生成された `.rs` ファイルを `rustc --crate-type lib` でコンパイル | `#![forbid(unsafe_code)]` 下で外部クレートなし、かつエラーなしで通る | I3 |
| 同じ `ParserArena` で同一または同規模の入力を 100 回連続パース | 毎回同一バイト列を返し、ウォームアップ後の `Vec` 容量増分が 0 | I4 |
| `peg-hs gen`（`--target` 省略） | 既存 Haskell 出力と完全一致する | I5 |

## 受けいれ条件

- `A1`: `Recover.hpeg` および `Emet.hpeg`（代表入力 `empty.txt`、4 KB、20 KB）について、生成された Rust パーサーが `I1` と `I2` を満たし、`scripts/test-entry-parity.sh --rust`（新規追加予定）が通る。
- `A2`: 生成された Rust パーサーが `#![forbid(unsafe_code)]` 下で外部クレートなしにコンパイルできる（`I3`）。
- `A3`: 同一 `ParserArena` での反復パースで状態漏れがなく、ウォームアップ後のアリーナ容量増加が 0 であることを自動テストで検証する（`I4`）。
- `A4`: `Emet.hpeg` の 4 KB および 20 KB 入力における Rust アリーナパーサーの経過時間、最大 RSS、およびアロケーション回数を、GHC `-O2`（[ボトルネック調査](../research/2026-12-18-mimoid-parser-bottleneck.md) の 20 KB 488.773 ms）および `mimoid` `9acdc6e` Direct（[再計測記録](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md) の 20 KB 6,508.421 ms）と同一環境で比較し、`docs/benchmarks/` に記録する。性能予算（例: GHC `-O2` 同等以下）の設定は初回実測記録を基に別 ADR で確定する。
- `A5`: 実装時に `docs/specifications.md`、`docs/roadmap.md`、および `README.md` を更新し、CI に Rust パリティ検証ジョブを追加する。

## テスト設計

- `ADR 0154 I1: Rust arena parser matches peg-hs parse CBOR parity`: `scripts/test-entry-parity.sh` に `--rust` モードを追加し、`packages/peg-codegen/test/fixtures/`、`packages/peg-clib/test/grammars/` の `%syntax` + ラベル付き文法、および `Emet.hpeg` について、生成した Rust パーサーの出力と終了コードを `peg-hs parse --interpret --ignore-predicates --no-ast --format cbor` と比較する。
- `ADR 0154 I2: Rust arena parser rejects invalid UTF-8 without parsing`: `packages/peg-clib/test/inputs/Boundary/` および `expected/Boundary.tsv` を用い、BOM 直後の不正バイトや末尾切断などで終了コード `2` とバイト列一致を確かめる。
- `ADR 0154 I3: generated Rust module compiles with forbid(unsafe_code) and no crates`: テストスクリプト内で `rustc --crate-type lib --deny warnings` を外部クレート指定なしで実行して確認する。
- `ADR 0154 I4: ParserArena reset reuses buffers without growth or state leak`: 生成した Rust テストドライバ内で、正常入力、エラー入力、空入力を交互に 100 回パースし、初回ウォームアップ後の各 `Vec::capacity()` 合計が増加しないことと、毎回単発結果と一致することを確かめる。
- `ADR 0154 I5: default peg-hs gen output is unchanged`: `packages/peg-codegen` および `packages/peg-cli` の既存テスト全件通過で確認する。
- `A4` は計測完了後に `docs/benchmarks/` へ新しい記録ファイルを追加して確かめる。

## トレードオフ

最大の欠点は、[ADR 0113](0113-c-library-of-the-grammar-interpreter.md) と [ADR 0136](0136-compile-generated-parsers-with-mimoid.md) が指摘したとおり、Haskell と Rust の二つのバックエンド間で解析の意味論が乖離するリスクがあることである。
このリスクに対し、本 ADR は三つの緩和策を採る。
第一に、文法フロントエンド（`Peg.Grammar.Templates.expandTemplates` と `Peg.Grammar.Check.check`）を完全に共有する。
第二に、Rust バックエンドを既定ではない任意選択（opt-in）にとどめ、Haskell 生成と Lean 4 形式検証（[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md)）を正典の意味論として維持する。
第三に、`PEGHS_CBOR_CST` に対する 1 バイト完全一致のパリティ試験（`I1`, `I2`）を継続実行して乖離を機械的に検知する。

一方、最大の利点は、`mimoid` ランタイムの Perceus RC やサンク強制（20 KB 入力で GHC `-O2` 比約 13.3 倍）および GHC RTS の STW GC を根本から排除できることである。
インデックスベースのアリーナと `reset()` の再利用により、常駐 LSP サーバーや `wasm32` 環境でも予測可能なレイテンシとメモリ使用量が期待できる（実測値は Phase 1 実装後の `A4` で確定する）。

また、出力言語を C11 ではなく Rust にすることで、`rustc` へのビルド時依存が生じる点は制約になる。
将来 C11 が必要になった場合でも、本 ADR で確定する `GreenNode` / `GreenToken` / `ChildRef` / `ParserArena` のインデックスベース設計はそのまま C11 に写像できる。

## 参考文献

- [ADR 0002: スタンドアロン生成器と純関数の生成コア](0002-standalone-code-generator.md)
- [ADR 0097: Lean で hpeg の構文解析と生成した Haskell の構文を検証する](0097-verify-hpeg-and-generated-haskell-in-lean.md)
- [ADR 0113: 文法のインタプリタを C の ABI のライブラリにし、CST と AST を JSON と CBOR で返す](0113-c-library-of-the-grammar-interpreter.md)
- [ADR 0136: 生成したパーサーを mimoid でコンパイルする経路を置く](0136-compile-generated-parsers-with-mimoid.md)
- [ADR 0153: Peg.Runtime.Entry を直接 CBOR 符号化へ切り替え mimoid を 9acdc6e に更新する](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md)
- [peg-hs における Stop-The-World 停止を発生させない手段の調査（2026-12-16）](../research/2026-12-16-zero-stw-parsing.md)
- [mimoid でコンパイルした Emet パーサーのボトルネック調査（2026-12-18）](../research/2026-12-18-mimoid-parser-bottleneck.md)
- [2026-12-19 の Emet パーサー再計測記録](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md)
- [ロードマップ](../roadmap.md)
- [予算の一覧](../budgets.md)
