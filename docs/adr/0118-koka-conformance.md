# ADR 0118: Koka の文法を、Koka のコンパイラのテストで検証する

Status: accepted

## 文脈

[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) は、6 つの言語の文法を、公式のコンパイラのテストコードで、インタプリタの経路で検証すると決めた。
この ADR は、そのうち Koka の文法、版、入力、正解を決める。

Koka は peg-hs の利用者の言語である。
Koka のコンパイラは、字下げから波括弧とセミコロンを補う段 (layout) を、字句解析と構文解析のあいだに持つ。

## 調査した事項

2026-12-09 に調べた。

- 最新のタグは `v3.2.9` (facb7932、2026-09-18) である。
- 字句は `src/Syntax/Lexer.x`、補う段は `src/Syntax/Layout.hs`、構文は `src/Syntax/Parse.hs` にある。公式の文法は `doc/spec/grammar/` (`lexer.l`、`parser.y`) と、`doc/spec/spec.kk.md` の Layout の節 (286 行) にある。
- テストは `test/<分類>/*.kk` で、期待の出力は `*.kk.out` である。タグ `v3.2.9` の `test/` に `.kk` が 729 ファイル (29,277 行)、`.out` が 441 ファイルある。295 の `.kk` には `.out` が無い。
- `test/syntax/wrong/` に `.kk` が 8 ファイルある。そのうち `braces1` と `braces2` の `.out` は `parse error` を含む。
- `parse error`、`lexical error`、`layout` のどれかを含む `.out` は 8 ファイルである。
- `Layout.hs:351` の、セミコロンを補う規則は次のとおりである。この規則は `lineLayout` のもので、コンパイラが使うのは `indentLayout` である (`conformance/koka/README.md`)。前の字句が前の行にあり、前の字句が終わりの字句 (名前、構成子、数、文字、文字列、`)`、`]`、`}`、`>`) で、次の字句が続きの字句 (`then`、`else`、`elif`、`=`、`:`、`->`、`{`、`)`、`]`、`>`) でないときに、セミコロンを補う。
- 囲む文脈より字下げの小さい行は、字句の誤りになる (`Layout.hs:259`)。
- 生の文字列 `r#"..."#` の閉じの `#` の数は、開きと等しい (`Lexer.x:167`、`191-202`)。ブロックコメントは入れ子になる (`Lexer.x:124`、`208-210`)。
- コンパイラに、構文解析だけを行うオプションは無い (`src/Compile/Options.hs`)。構文の誤りは、出力の `parse error:` で見分けられる。
- ライセンスは Apache License 2.0 である。

## 実装すること

### 文法

- `conformance/koka/Koka.hpeg` に、`doc/spec/grammar/parser.y` の規則を、できるだけ同じ名前で書く。
- 字下げの規則は、`Layout.hs` の `indentLayout` に従い、囲む文脈の字下げを `Int` の引数で渡して書く。I3 の字句は、下の継続の行の字句から選んだものである。
  - 改行の後の行が囲む文脈より深く、継続の行でないときに、暗黙の `{` を開く。その行の `_col` を、新しい文脈の字下げとする。
  - 改行の後の行が文脈の字下げと同じ列で、継続の行でないときに、文を区切る。`;` でも区切れる。
  - 改行の後の行が文脈の字下げより浅いときと、入力の終わりで、文脈を閉じる。
  - 明示の `{` の後の行は、囲む文脈より深くなければならない。
  - 継続の行は、行の頭の字句 (`)`、`]`、`,`、`{`、`}`、`then`、`else`、`elif`、`->`、`=`、`|`、`:`、`.`、`:=`、`<` を除く演算子) か、前の行の終わりの字句 (`(`、`[`、`,`、`{`、`.`、`>` を除く演算子) で決まる。
- 生の文字列は、開きの `#` を `Int` の引数で数え、閉じの `#` の数を `n == 0` まで減らして合わせる。
- 入れ子のブロックコメントは、再帰の規則で読む。
- 文法は `%syntax` を付けて書く。

### 入力と正解

- `SOURCE` のコミットは、タグ `v3.2.9` のコミットとする。
- 入力の候補は、`test/` の全ての `.kk` である。
- `golden/` のスクリプトは、Koka v3.2.9 のコンパイラで、上流のテストの実行器 (`test/Spec.hs`) と同じフラグ (`-c -v0 --console=raw -itest --buildtag=test --no-buildhash`) を付けて各候補をコンパイルし、出力に `parse error:`、`lexical error`、`line must be indented more than the enclosing layout context` (`Layout.hs:259`) のどれかを含めば `reject` とする。コンパイルが終わるか、ほかの誤りだけを報告すれば `accept` とする。600 秒の時間切れと、シグナルでの異常終了の候補は除く。`test/syntax/wrong/` の候補のうち `accept` に分けたものは、スクリプトが一覧にし、`manifest.tsv` を作る人が文を確かめる。
- `manifest.tsv` の入口は全て `-` で、群は、`test/` の下の分類のディレクトリの名前である。

## 実装しないこと

- 型、効果、種の検査。
- モジュールの読み込み。そのため、読み込んだ別のファイルに構文の誤りがある入力は拒めない。

## 不変条件

- I1: `cases/` の `accept` の入力は全て 0 を返し、`reject` の入力は全て 1 を返す。
- I2: 波括弧とセミコロンで書いた関数と、同じ関数を字下げで書いたものは、どちらも受けいれる。
- I3: 次の行が `then`、`else`、`elif`、`=`、`:`、`->`、`{`、`)`、`]`、`>` のどれかで始まるときは、前の行の続きとして読む。CST の形で確かめる。
- I4: 囲む文脈より左に始まり、外側の文脈の字下げとも合わない行は拒む。
- I5: `#` が 0 個、1 個、3 個の生の文字列を受けいれ、閉じの `#` が足りない生の文字列を拒む。
- I6: 三重に入れ子のブロックコメントを受けいれる。

境界の入力は次のとおりである。
どれも `cases/` に置く。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空のファイル | accept | I1 |
| `fun main() { println("a"); println("b") }` | accept | I1, I2 |
| `fun main()` の次の行から字下げした二つの `println` | accept | I2 |
| `val x = if c` の次の行に字下げした `then 1` | accept | I3 |
| 次の行が `else`、`elif`、`=`、`:`、`->`、`{`、`)`、`]`、`>` で始まる入力 (それぞれ一つ) | accept | I3 |
| `fun main()` の本体の二行目が一行目より左で、`fun` より右 | reject | I4 |
| `r"a"`、`r#"a"#`、`r###"a"###` | accept | I5 |
| `r##"a"#` | reject | I5 |
| `/* /* /* */ */ */` | accept | I6 |

## 受けいれ条件

- A1: [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) A1 と A2 を、Koka で満たす。
- A2: 記録に、`accept` の数と 0 を返した数、`reject` の数と 1 を返した数を書く。期待と違った `accept` の入力を、最初の構文エラーの期待した記号の集合ごとに数えて挙げる。

## テスト設計

- T1 (I1 から I6): CI の Koka のジョブで、`cases/` の入力を `codes.c` で解析し、ファイル名の期待と比べる。入力の名前は、[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) の `cases/` の形にする。I3 の入力には `cst.json` を置く。
- T2 (A1、A2): [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) T1 から T5。

## 実装の結果

CI のラン 48281463868 (プルリクエスト tett23/peg-hs#191) で、`manifest.tsv` の 729 の入力を解析した。

- `golden-koka.yml` は、候補 729 のうち `accept` を 652、`reject` を 77 とし、除いた候補は無かった。三度動かした `manifest.tsv` は `cmp` で同じだった。
- `accept` の 652 のうち 649 が 0 を返し、`reject` の 77 のうち 75 が 1 を返した。
- 1 を返さなかった `reject` の 2 の入力は、構文の誤りが読み込んだ別のファイル (`open0.kk`、`splay-trees-fbip.kk`) にあり、その入力自身は正しい。
- 0 を返さなかった `accept` の 3 の入力は、コンパイラがモジュールを見つけられずに止まったので `accept` に分けられたもので、構文が正しいことを示さない。
- `test/syntax/wrong/` の候補のうち `accept` に分けた 3 (`eta-expand1.kk`、`eta-expand2.kk`、`utf1.kk`) は、どれも型の誤りで止まり、上流の期待の出力も型の誤りだった。
- `cases/` の入力は全て期待どおりだった。

## トレードオフ

- コンパイラは前の字句の種類でセミコロンを補う。この文法は、その条件を式の構造で表す。二つが食い違う入力があるかは確かめていない。
- 正解は、コンパイラの全ての段を動かした出力の文で決める。構文解析の後の段の誤りの文に、構文の誤りと同じ語が含まれると、正しい入力を `reject` に分ける。

## 参考文献

- [The Koka Programming Language](https://koka-lang.github.io/koka/doc/book.html)
- [koka-lang/koka v3.2.9](https://github.com/koka-lang/koka/tree/v3.2.9)
