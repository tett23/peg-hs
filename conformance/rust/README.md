# Rust の適合性テスト

このディレクトリは、Rust 1.100.1 の文法 `Rust.hpeg` と、それを rustc のテストで検証するための材料を置く ([ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)、[ADR 0115](../../docs/adr/0115-rust-conformance.md))。
二つの ADR は、この README を書いた時点ではまだ採択されていない (`Status: proposed`)。

## ファイル

| パス | 中身 |
| --- | --- |
| `Rust.hpeg` | 文法。`%syntax` を付け、インタプリタが評価できる述語だけを使う |
| `SOURCE` | テストを取得するリポジトリの URL、タグ、コミット、アーカイブの SHA-256、ライセンス。一行に `キー=値` を書き、`scripts/fetch-conformance.sh` が読む |
| `manifest.tsv` | 入力の一覧。パス、期待、入口、群 (版) をタブで区切る |
| `golden/make-manifest.sh` | `manifest.tsv` を rustc で作るスクリプト |
| `cases/` | [ADR 0115](../../docs/adr/0115-rust-conformance.md) の不変条件を確かめる小さな入力 |

## 正解の作り方

`golden/make-manifest.sh` は、候補の入力を一つずつ `RUSTC_BOOTSTRAP=1 rustc +1.100.1 --edition E -Zunpretty=normal` で解析する。
終了コードが 0 なら `accept`、1 なら `reject` とし、それ以外の終了コードと時間切れ (60 秒) と版 `future` の候補は除く。
候補は、`tests/ui` の `.rs` のうちヘッダ `//@ check-pass`、`//@ run-pass`、`//@ build-pass` のどれかを持つものと、`tests/ui/parser` の全ての `.rs` である。
ヘッダは、`//@` の後の空白が無いもの (`//@edition:2021` など) も読む。
リビジョンつきのヘッダ (`//@[e2021] edition:2021` など) は読まない。

`manifest.tsv` は、GitHub Actions のワークフロー `.github/workflows/golden-rust.yml` で作った。
ワークフローは、ブランチ `golden/rust` への push で動き、スクリプトを二回動かして `cmp` で同じ結果になることを確かめ ([ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md) I5)、`manifest.tsv` とアーカイブの SHA-256 を成果物として残す。
2026-12-09 の実行 (run 48251819594) では、候補 8,802 のうち `accept` が 8,100、`reject` が 700 で、版 `future` の 2 を除いた。
このランでは、二回の結果が `cmp` で一致した ([ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md) T5)。
群 (版) ごとの数は、2015 が 8,013、2018 が 332、2021 が 311、2024 が 144 である。

## 文法の書き方

[ADR 0115](../../docs/adr/0115-rust-conformance.md) が挙げた文脈で決まる構文は、次のように書いた。

- 生の文字列: `RawOpen(n)` が開きの `#` を `n + 1` で数え (`n < 255` まで)、`RawClose(n)` が閉じの `#` を `n - 1` で数えて `n == 0` で終わる。
- ブロックコメント: `BlockCommentRest` が `/*` を見るたびに自分を呼び、入れ子を読む。
- 文書のコメント (`///`、`//!`、`/** */`、`/*! */`): 空白ではなく、属性 (`OuterDoc`、`InnerDoc`) として読む。rustc は、何も文書にしない文書のコメントを誤りにするためである。
- マクロの本体: 括弧の対応だけを見るトークン木 (`DelimTokenTree`) として読む。
- 型の `>>` と `>=` と `>>=`: 型引数の閉じは `>` 一文字だけを読むので、残りの文字は次の字句になる。
- 版で違う予約語 (`async`、`await`、`dyn`、`try`、`gen`): 予約語の一覧 (`Keyword`) に入れず、構文の語として読める位置で先に試す。
- 条件の位置の構造体の式: 式の規則に `Int` の引数 `ns` を持たせ、`ns == 1` のときは構造体の式と、範囲の右の `{` を読まない。
- `let` の式: `if` と `while` の条件と、マッチの腕のガードにだけ書け、`&&` でだけつなぐ (`Condition`)。
- frontmatter: 開きと閉じの `-` の数を `Int` の引数で合わせる。

## 結果

2026-12-09 に、`manifest.tsv` の全ての入力を `peg-hs parse --interpret --format json` で解析した。
終了コード 0 を受けいれ、1 を拒みとして数えた。

| 期待 | 一致 | 件数 | 割合 |
| --- | --- | --- | --- |
| accept | 8087 | 8100 | 99.8% |
| reject | 683 | 700 | 97.6% |

文法のコミットは 4680fdc である。

文法は、`peg-hs parse --interpret --ignore-predicates` で警告を一つも出さない。
`cases/` の入力は、全てファイル名の期待のとおりの終了コードを返す。

### 残った失敗

外れた 30 件を、原因ごとにまとめる。
件数の多い五つを挙げ、残りは最後にまとめる。

1. エディションで変わる予約語 (拒むべき 5 件)。文法はエディションを受け取らないので、2018 年版からの `async`、`try`、`gen` の誤用を拒めない。例は `tests/ui/parser/keyword-try-as-identifier-edition2018.rs` と `tests/ui/async-await/async-closures/mut-ref-reborrow.rs`。
2. 書けていない型の形 (受けいれるべき 5 件)。`impl <'a + Trait>::X` のような修飾パス、括弧つきのトレイトオブジェクト、括弧つきの型引数、型の後の一つのコロン、`impl Trait for ..` である。例は `tests/ui/parser/impl-qpath.rs` と `tests/ui/parser/trait-object-trait-parens.rs`。
3. 文と式の境目の細かい規則 (拒むべき 3 件)。`x..if c {a} else {b}[n]` や、`}` で終わる式の後の `let ... else` を拒めない。例は `tests/ui/parser/assoc/assoc-oddities-1.rs` と `tests/ui/parser/bad-let-else-statement.rs`。
4. 字句の値の検査 (拒むべき 4 件)。サロゲートや U+10FFFF を超える `\u{...}`、doc コメントの中の裸の CR、双方向制御の文字を拒めない。例は `tests/ui/parser/new-unicode-escapes-3.rs` と `tests/ui/parser/unicode-control-codepoints.rs`。
5. 実験的な構文 (受けいれるべき 6 件)。return type notation の `(..)`、const の既定値の `= const {}`、`reuse impl` の一部、`&pin` のパターンである。例は `tests/ui/associated-type-bounds/return-type-notation/unpretty-parenthesized.rs` と `tests/ui/delegation/impl-reuse-pass.rs`。

ほかに 7 件が残った。受けいれるべきものは CRLF のフロントマター (`tests/ui/frontmatter/frontmatter-crlf.rs`) とマクロの波括弧の後の `.?` (`tests/ui/parser/macro/macro-braces-dot-question.rs`) である。拒むべきものは、本体の無いメソッドの引数のパターン (`tests/ui/parser/issues/error-pattern-issue-50571.rs`)、`where` の境界の誤り、量化つきのクロージャ、マッチの腕の頭の括弧、const ブロックの項目の内側の属性である。

## CST の形

[ADR 0115](../../docs/adr/0115-rust-conformance.md) は、CST の形で確かめる不変条件を持たない。
そのため、`cases/` に `cst.json` は置いていない。
