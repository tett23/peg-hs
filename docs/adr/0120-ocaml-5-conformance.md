# ADR 0120: OCaml 5 の文法を、OCaml のコンパイラのテストで検証する

Status: proposed

## 文脈

[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) は、6 つの言語の文法を、公式のコンパイラのテストコードで、インタプリタの経路で検証すると決めた。
この ADR は、そのうち OCaml 5 の文法、版、入力、正解を決める。

OCaml は、F# の元になった言語であり、効果の処理 (OCaml 5) を持つ点で Koka に近い。
構文は字下げを読まないが、優先順位の段が多く、`{id|...|id}` の引用の文字列は開きと閉じの名前を合わせる。

## 調査した事項

2026-12-09 に調べた。

- 最新の安定版は 5.5.2 である。`git ls-remote` で 5.5.2 より新しい版は 5.6.0-alpha1 だけだった。タグ `5.5.2` のコミットは c7b6787eb4c2b4a89e2c190e7ffdfa25082d1a6d である。
- 文法は `parsing/parser.mly` (4,388 行、Menhir)、字句は `parsing/lexer.mll` (1,021 行) である。優先順位の宣言 (`%nonassoc`、`%left`、`%right`) は 36 行ある (`parser.mly:907` から)。
- 効果の構文は `parser.mly:773` の `%token EFFECT` と、`:3011` の `EFFECT pattern_gen COMMA simple_pattern` である。`:4281` は `effect` を名前としても読めるように見えるが、`lexer.mll` は `effect` を予約語の表に持ち、`ocamlc -stop-after parsing` は `let effect = 1` を `Syntax error` で拒んだ (`conformance/ocaml/README.md`)。
- タグ 5.5.2 の `testsuite/tests` に、`.ml` と `.mli` が 1,833 ファイル (174,785 行) ある。
  - `[%%expect` を含む `.ml` は 371 である。これは対話環境の期待の出力を含むテストである。
  - `.reference` に `Syntax error` を含むテストの `.ml` は 32 である。
- `ocamlc -stop-after parsing` で構文解析の後に止められる (`driver/main_args.ml:116-121`、`utils/clflags.ml:490,497`)。この開発機に OCaml は無く、動かしていない。
- コンパイラとテストのライセンスは LGPL 2.1 に、リンクの特例を付けたものである (`LICENSE:5-7`)。

## 実装すること

### 文法

- `conformance/ocaml/OCaml.hpeg` に、`parser.mly` の規則を書く。優先順位の宣言の 36 行は、段ごとに一つの規則にする。左結合は左再帰で、右結合は右再帰で書く。
- `match` と `function` と `try` の腕は、PEG の選択で最も長く読む。`parser.mly` のぶら下がりの解き方と同じである。
- 入れ子のコメント `(* *)` は、再帰の規則で読む。コメントの中の文字列と引用の文字列も、字句として読む。
- 引用の文字列 `{id|...|id}` は、開きの `id` の長さを `Int` の引数で数え、閉じの `|` の後に同じ長さの名前の文字と `}` が続く位置で閉じる。名前の文字の一致は見ない。
- 属性と拡張 (`[@...]`、`[@@...]`、`[@@@...]`、`[%...]`、`[%%...]`) を読む。
- `effect` は予約語とし、効果の腕のパターンの位置で構文の語として読む。OCaml 5.5.2 の `lexer.mll` は `effect` を予約語の表に持ち、`ocamlc -stop-after parsing` は `let effect = 1` を `Syntax error` で拒むためである。
- 文法は `%syntax` を付けて書く。

### 入力と正解

- `SOURCE` のコミットは、タグ `5.5.2` のコミットとする。
- 入力の候補は、`testsuite/tests` の `.ml` と `.mli` から、`[%%expect` を含むものを除いたものである。
- `golden/` のスクリプトは、OCaml 5.5.2 の `ocamlc -stop-after parsing` で各候補を解析する。終了コードが 0 なら `accept`、出力に `Syntax error`、`Illegal character`、`not terminated` のどれかを含めば `reject` とする。照合は大文字と小文字を区別する。60 秒の時間切れの候補は除く。どちらにも当たらない候補は除く。`parse-errors` と `lexing` の候補のうち除いたものは、スクリプトが一覧にし、`manifest.tsv` を作る人が出力の文を確かめる。
- `manifest.tsv` の入口は、`.mli` では `Interface`、`.ml` では `-` (開始規則の `Implementation`) である。群は、拡張子 (`ml`、`mli`) である。
- `OCaml.hpeg` は、`parser.mly` の二つの入口に合わせ、開始規則 `Implementation` と `%entry` の `Interface` を持つ。

## 実装しないこと

- 引用の文字列の閉じの名前の一致の検査。
- 型検査と、ppx による書き換え。
- `[%%expect` を含む対話環境のテスト。
- Camlp4 などの構文の拡張。

## 不変条件

- I1: `cases/` の `accept` の入力は全て 0 を返し、`reject` の入力は全て 1 を返す。
- I2: `a + b * c` と `a :: b :: c` と `a := b := c` を、`parser.mly` の優先順位と結合性のとおりに読む。
- I3: `{|a|}`、`{x|a|x}`、`{xy|a|z}|xy}` を受けいれ、閉じの無い `{x|a` を拒む。
- I4: コメントの中の `"*)"` を文字列として読み、コメントを閉じない。
- I5: `match f () with effect E, k -> 1 | v -> v` を受けいれ、`let effect = 1` を拒む。
- I6: 入れ子の `match` の内側の腕が、外側の残りの腕を取る。CST の形で確かめる。

境界の入力は次のとおりである。
どれも `cases/` に置く。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空のファイル | accept | I1 |
| `let () = ()` | accept | I1 |
| `let x = (1` | reject | I1 |
| `val x : int` (入口 `Interface`) | accept | I1 |
| `let x = a + b * c` | accept | I2 |
| `let x = a :: b :: c` | accept | I2 |
| `let x = a := b := c` | accept | I2 |
| `let s = {|a|}` | accept | I3 |
| `let s = {x|a|x}` | accept | I3 |
| `let s = {xy|a|z}|xy}` | accept | I3 |
| `let s = {x|a` | reject | I3 |
| `(* "*)" *)` | accept | I4 |
| `match f () with effect E, k -> 1 \| v -> v` | accept | I5 |
| `let effect = 1` | reject | I5 |
| `let _ = match a with 1 -> match b with 2 -> 3 \| _ -> 4 \| _ -> 5` (`\| _ -> 5` は内側の腕) | accept | I6 |

## 受けいれ条件

- A1: [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) A1 と A2 を、OCaml 5 で満たす。
- A2: 記録に、`accept` の数と 0 を返した数、`reject` の数と 1 を返した数を、拡張子ごとに書く。期待と違った `accept` の入力を、最初の構文エラーの期待した記号の集合ごとに数えて挙げる。

## テスト設計

- T1 (I1 から I6): CI の OCaml のジョブで、`cases/` の入力を `codes.c` で解析し、ファイル名の期待と比べる。入力の名前は、[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) の `cases/` の形にする。I2 と I6 の入力には `cst.json` を置く。
- T2 (A1、A2): [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) T1 から T5。

## 実装の結果

CI のラン 48281463868 (プルリクエスト tett23/peg-hs#191) で、`manifest.tsv` の 1,457 の入力を解析した。

- `golden-ocaml.yml` は、候補 1,833 のうち `[%%expect` を含む 371 を除いた 1,462 を解析し、`accept` にも `reject` にも当たらない 5 を除いた。5 は、どれも構文ではなく字句の値の検査 (範囲外の行番号など) で止まるものだった。
- `accept` の 1,419 は全て 0 を返し、`reject` の 38 は全て 1 を返した。
- `cases/` の入力は全て期待どおりだった。

## トレードオフ

- 引用の文字列は、閉じの名前の長さだけを合わせる。中に同じ長さの別の名前の閉じ (`{ab|x|cd}y|ab}`) を含む文字列は、早く閉じて誤りになる。
- テストのファイルは LGPL なので、[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) のとおり、コミットせずに取得する。ocaml/ocaml の GitHub のアーカイブは `testsuite/tests` を含まないので、`SOURCE` は `sha256` の代わりに `tree-path=testsuite/tests` と、その木のハッシュ `tree` を持ち、git で取得する。
- `reject` の入力は 38 と少なく、大半は `parse-errors/` と、`#` の指示を使う対話環境のテストである。そのため、文法が受けいれすぎる誤りは、記録の数にはほとんど表れない。

## 参考文献

- [The OCaml Manual 5.5](https://ocaml.org/manual/5.5/)
- [ocaml/ocaml 5.5.2](https://github.com/ocaml/ocaml/tree/5.5.2)
