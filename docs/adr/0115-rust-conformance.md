# ADR 0115: Rust の文法を、rustc のテストで検証する

Status: accepted

## 文脈

[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) は、6 つの言語の文法を、公式のコンパイラのテストコードで、インタプリタの経路で検証すると決めた。
この ADR は、そのうち Rust の文法、版、入力、正解を決める。

Rust は、利用者の言語ではないが、peg-hs が手本とする rust-analyzer の言語である。
構文には、生の文字列の `#` の数を合わせる規則と、入れ子のブロックコメントと、マクロの本体のトークン木がある。

## 調査した事項

2026-12-09 に調べた。

- 最新の安定版は 1.100.1 である。`git ls-remote --tags https://github.com/rust-lang/rust` で、`refs/tags/1.100.1^{}` は 20ddd0171 だった。これは `refs/heads/stable` と同じコミットだった。
- 構文の公式の参照は rust-lang/reference である。各章の `grammar-` の記法の節が規則で、記法の説明は `src/notation.md` にある。生の文字列の規則は `src/tokens.md:218` で、`r #{n:1..=255} ^ " RAW_STRING_CONTENT_HASHED " #{n}` と、`#` の数を 1 から 255 とする。
- タグ 1.100.1 の `tests/` には、`.rs` が 27,037 ファイル、822,865 行ある。そのうち `tests/ui` が 21,426、`tests/ui/parser` が 920 ファイルである。
- `tests/ui` の `.rs` のうち、ヘッダ `//@ check-pass`、`//@ run-pass`、`//@ build-pass` のどれかを持つものは 7,996 ファイル、277,913 行である。
- `tests/ui/parser` の `.rs` のうち、上の三つのヘッダを持たないものは 811 である。
- 版はヘッダ `//@ edition:` で指定する。`tests/ui` での分布は、2015 が 337、2018 が 690、2021 が 713、2024 が 311、`2015..2021` の範囲が 124、`future` が 5 である。指定の無いファイルの版は確かめていない。
- `rustc` に構文解析だけを行う `-Zparse-only` は無い。nightly 2026-04-18 で `error: unknown unstable option: parse-only` だった。
- `RUSTC_BOOTSTRAP=1 rustc +1.100.1 --edition 2021 -Zunpretty=normal FILE.rs` は、構文だけを検査した。`Vec<Vec<u8>>` と生の文字列を含む入力は終了コード 0、`let x = 3 }` を含む入力は 1、意味の誤りだけを含む入力は 0 を返した。
- `tests/**` のライセンスは `MIT OR Apache-2.0` である (`REUSE.toml:19,33`)。

## 実装すること

### 文法

- `conformance/rust/Rust.hpeg` に、rust-lang/reference の規則を、できるだけ同じ名前と形で書く。式の優先順位と結合性は、reference の「Expression precedence」の表のとおりにする。
- 版の違う予約語 (`async`、`await`、`dyn`、`try`、`gen`) は、文脈で決まる語として扱う。名前として読める位置では名前として読み、構文の語として読める位置では構文の語として読む。
- 生の文字列 (`r#"..."#`、`br#"..."#`、`cr#"..."#`) は、開きの `#` を `Int` の引数で数え、閉じの `#` の数を `n == 0` まで減らして合わせる。
- ブロックコメント (`/* */`) と、文書のコメントは、再帰の規則で入れ子を読む。
- `macro_rules!` とマクロの呼び出しの本体は、括弧の対応だけを見るトークン木として読む。
- 型の文脈の `>>` と `>=` と `>>=` は、閉じの `>` 一つとして読めるようにする。
- doc コメント (`///`、`//!`、`/** */`、`/*! */`) は、空白ではなく属性として読む。`rustc` は、何も文書にしない doc コメントを誤りにするためである。
- 条件の位置 (`if`、`while`、`match` の検査の式) では、構造体の式を読まない。式の規則に `Int` の引数を渡して切り替える。
- `let` の連鎖は、`if`、`while`、マッチのガードの条件の中にだけ書け、`&&` でだけつなぐ。
- 先頭の frontmatter (`---` で囲む部分) は、開きと閉じの `-` の数を `Int` の引数で合わせる。
- 名前の無い関数の引数は、トレイトと `extern` の中でだけ許す。規則に `Int` の引数を渡して切り替える。
- リテラルのサフィックスは、どの識別子も受けいれる。`rustc -Zunpretty=normal` が、不正なサフィックスを誤りにしないためである。
- 文法は `%syntax` を付けて書く。

### 入力と正解

- `SOURCE` のコミットは、タグ 1.100.1 のコミットとする。
- 入力の候補は、`tests/ui` の `.rs` のうち上の三つのヘッダのどれかを持つものと、`tests/ui/parser` の全ての `.rs` である。
- `golden/` のスクリプトは、各候補を `RUSTC_BOOTSTRAP=1 rustc +1.100.1 --edition <版> -Zunpretty=normal` で解析する。版は、リビジョンの無い最初のヘッダ `//@ edition:` (`//@edition:` のように空白の無いものも含む) の版、範囲ならその最初の版、指定が無ければ 2015 とする。リビジョンつきのヘッダ (`//@[x] edition:`) は読まない。版が `future` の候補は除く。終了コードが 0 なら `accept`、1 なら `reject` とする。時間切れ (既定は 60 秒) は `perl` の `alarm` で止め、終了コード 142 を時間切れとして除く。それ以外の終了コードの候補も除く。
- `manifest.tsv` の入口は全て `-` で、群は版である。
- 一つの候補が別のファイルを読む (`mod foo;`、`#[path]`、`include!`) ときも、その候補のファイルだけを解析する。`-Zunpretty=normal` も、読めないモジュールのファイルを誤りにすることがある。その候補は `rustc` の結果に従う。

## 実装しないこと

- 版ごとに別の文法。
- マクロの展開と、マクロの本体の中の構文の検査。
- 属性による条件付きのコンパイル (`#[cfg]`) の評価。
- `tests/run-make` などの、`tests/ui` のほかのテスト。
- 名前の解決、型検査、借用検査。

## 不変条件

- I1: `cases/` の `accept` の入力は全て 0 を返し、`reject` の入力は全て 1 を返す。
- I2: `#` が 0 個、1 個、255 個の生の文字列を受けいれ、閉じの `#` が開きより一つ少ない生の文字列を拒む。
- I3: 三重に入れ子のブロックコメントを受けいれ、閉じが一つ足りない入れ子のブロックコメントを拒む。
- I4: `Vec<Vec<u8>>` と `let x: Vec<Vec<u8>>= v;` を受けいれる。
- I5: `async`、`dyn`、`try` を名前として使う入力と、構文の語として使う入力 (`async fn`、`dyn Trait`、`try { }`) を、どちらも受けいれる。

I2 から I5 の入力は、項目の位置に書けないものを `fn main() { ... }` で包んで `cases/` に置く。
境界の入力は次のとおりである。
どれも `cases/` に置く。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空のファイル | accept | I1 |
| `fn main() {}` | accept | I1 |
| `fn main() { let x = 3; }` の最後の `}` を除いたもの | reject | I1 |
| `r""`、`r#""#`、`#` が 255 個の生の文字列 | accept | I2 |
| `r##"a"#` | reject | I2 |
| `/* /* /* */ */ */` | accept | I3 |
| `/* /* */` | reject | I3 |
| `let v: Vec<Vec<u8>> = vec![];` | accept | I4 |
| `fn f(v: u8) { let x: Vec<Vec<u8>>= v; }` | accept | I4 |
| `fn f(async: u8, dyn: u8, try: u8) {}` | accept | I5 |
| `async fn f() { let _ = try { 1 }; }` | accept | I5 |
| `fn f(x: &dyn Fn()) -> Box<dyn Send> { x(); loop {} }` | accept | I5 |

## 受けいれ条件

- A1: [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) A1 と A2 を、Rust で満たす。
- A2: 記録に、`accept` の数と 0 を返した数、`reject` の数と 1 を返した数を書く。期待と違った `accept` の入力を、最初の構文エラーの期待した記号の集合ごとに数えて挙げる。

## テスト設計

- T1 (I1 から I5): CI の Rust のジョブで、`cases/` の入力を `codes.c` で解析し、ファイル名の期待と比べる。入力の名前は、[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) の `cases/` の形にする。
- T2 (A1、A2): [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) T1 から T5。

## 実装の結果

CI のラン 48281463868 (プルリクエスト tett23/peg-hs#191) で、`manifest.tsv` の 8,800 の入力を解析した。

- `golden-rust.yml` のラン 48251819594 は、候補 8,802 のうち `accept` を 8,100、`reject` を 700 とし、版 `future` の 2 を除いた。
- `accept` の 8,100 のうち 8,087 が 0 を返し、`reject` の 700 のうち 683 が 1 を返した。
- `cases/` の入力は全て期待どおりだった。

## トレードオフ

- 版ごとの予約語を文脈で決めるので、2018 年版以降で予約語を名前に使う誤った入力を受けいれる。
- マクロの本体を検査しないので、マクロの中の構文の誤りは受けいれる。`rustc -Zunpretty=normal` も、`macro_rules!` の本体を展開しない限り検査しないと見込むが、確かめていない。
- 正解は nightly の機能 (`RUSTC_BOOTSTRAP=1` と `-Zunpretty`) に頼る。

## 参考文献

- [The Rust Reference](https://doc.rust-lang.org/reference/)
- [rust-lang/rust 1.100.1](https://github.com/rust-lang/rust/tree/1.100.1)
