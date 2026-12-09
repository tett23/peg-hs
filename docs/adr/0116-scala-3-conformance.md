# ADR 0116: Scala 3 の文法を、Scala 3 のコンパイラのテストで検証する

Status: proposed

## 文脈

[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) は、6 つの言語の文法を、公式のコンパイラのテストコードで、インタプリタの経路で検証すると決めた。
この ADR は、そのうち Scala 3 の文法、版、入力、正解を決める。

Scala は peg-hs の利用者の言語である。
Scala 3 は、字下げで構造を決める構文 (省略できる波括弧、`end` の印、行末のコロン、`then` と `do`) を持つ。
この構文を、`_col` と `Int` の引数だけで書けるかが、この ADR の主な検証である。

## 調査した事項

2026-12-09 に調べた。

- 最新の安定版は 3.10.1 である。`gh release list -R scala/scala3` で `3.10.1 Latest 2026-11-11` だった。タグ `3.10.1` のコミットは d08f0b68e5 である。
- 構文の参照は `docs/_docs/internals/syntax.md` (564 行) である。`docs/_docs/reference/syntax.md` は、非推奨と実験の機能を除いた構文である (その 8 行目)。
- 次の数は、タグではなく 2026-12-09 の `main` で数えた。
  - `tests/pos` に `.scala` が 4,287 ファイル、`tests/run` に 2,109 ファイル、`tests/neg` に 2,114 ファイルある。
  - `tests/pos` と `tests/run` の直下の `.scala` は 5,284 ファイル、145,998 行である。
  - そのうち `//> using` を含むものは 697 ファイルである。
- コンパイラは `-Ystop-after` を持つ (`compiler/src/dotty/tools/dotc/config/ScalaSettings.scala:516`)。`scala-cli compile -S 3.10.1 -O -Ystop-after:parser f.scala` は、動かしていない。
- ライセンスは Apache License 2.0 で、`NOTICE.md` がある。

## 実装すること

### 文法

- `conformance/scala3/Scala3.hpeg` に、`docs/_docs/internals/syntax.md` の規則を、できるだけ同じ名前で書く。
- 字下げの領域は、外側の領域の字下げを `Int` の引数で渡して書く。
  - 領域の中の文は、`_col` が領域の字下げ以上の行から始まる。コンパイラも、領域の列より右から始まる文を受けいれる。
  - 波括弧の領域で、`{` と同じ行に最初の文があるときは、領域の字下げを 0 とする。
  - 領域を開く位置 (行末の `:`、`=`、`then`、`else`、`do`、`with` などの後の改行) では、次の行の `_col` が外側の字下げより大きいときだけ、新しい領域を開く。
  - 行の継続 (前の行が中置の演算子で終わる、次の行が中置の演算子で始まる、括弧の中である) は、改行を空白として読む。
  - `end` の印は、閉じる構文が始まる行の字下げ (外側の領域の字下げ) と等しい `_col` にあり、その構文の領域を閉じる。
- 波括弧の領域では、字下げを読まない。
- 文字列の補間 (`s"...${...}..."`) は、`${` と `}` の対応を再帰の規則で読む。
- 入れ子のブロックコメントは、再帰の規則で読む。
- XML のリテラルは書かない。
- `docs/_docs/internals/syntax.md` に無い実験の機能のうち、コンパイラが `-Ystop-after:parser` で受けいれる次の四つは書く。副 case (`if x match`)、字下げを除く文字列 (`'''`)、`given A is B` の形、修飾子 `tracked` である。
- Unicode の文字と演算子の文字の区分は、文字の範囲で近似する。
- 後置の演算子は、文の終わりか `=` の前だけで認める。
- 引用の識別子 (`'x`) は、引用の文脈を追わずにどこでも受けいれる。
- 文法は `%syntax` を付けて書く。

### 入力と正解

- `SOURCE` のコミットは、タグ 3.10.1 のコミットとする。
- 入力の候補は、`tests/pos` と `tests/run` と `tests/neg` の直下の `.scala` である。
- `golden/` のスクリプト (`Golden.scala`) は、一つの JVM の中で Scala 3.10.1 のコンパイラの `Driver` を動かし、各候補を `-Ystop-after:parser` を付けて解析する。`//> using` の `options` があれば、`-rewrite` と `-Ystop-*` を外して渡す。構文の誤りを報告しなければ `accept`、報告すれば `reject` とする。コンパイラは scala-cli 1.5.0 と JDK 21 で動かす。
- 解析した木に `scala.xml` への参照がある候補 (XML のリテラル) と、`//> using options` の `-source` が移行の版か `2.` で始まる版の候補は除く。`import language.\`3.0-migration\`` を含む候補は除かない。
- オプションの誤り、60 秒の時間切れ、コンパイラの例外の候補も除く。
- `manifest.tsv` の入口は全て `-` で、群は、`pos`、`run`、`neg` のどれかである。

## 実装しないこと

- XML のリテラル。
- Scala 2 の構文と、移行の構文 (`-source 3.0-migration` など)。
- `docs/_docs/internals/syntax.md` に無い実験の機能のうち、上の四つのほかのもの。
- `tests/pos` などの下の、複数のファイルからなるテスト。
- 型検査。

## 不変条件

- I1: `cases/` の `accept` の入力は全て 0 を返し、`reject` の入力は全て 1 を返す。
- I2: 波括弧で書いた定義と、同じ定義を字下げで書いたものは、どちらも受けいれる。
- I3: 字下げの領域の中で、領域の字下げより左に始まる文は、その領域を閉じる。領域の字下げより左で、外側の領域の字下げとも合わない行は拒む。領域の字下げより右に始まる文は、領域の中の文として受けいれる。
- I4: `end` の印は、閉じる構文が始まる行の字下げと同じ列にあるときだけ受けいれる。
- I5: 前の行が中置の演算子で終わる行と、中置の演算子で始まる行は、前の式の続きとして読む。CST の形は、一行に書いた同じ式のものと等しい。
- I6: `${` の中に文字列と波括弧を含む補間を受けいれる。

境界の入力は次のとおりである。
どれも `cases/` に置く。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空のファイル | accept | I1 |
| `object A { def f = 1 }` | accept | I1, I2 |
| `object A:` の次の行に字下げした `def f = 1` | accept | I2 |
| `object A:` の中の二行目の文が、一行目の文より左で `object` より右 | reject | I3 |
| `object A:` の中の二行目の文が、一行目の文より右 | accept | I3 |
| `end A` が `object A:` と同じ列 | accept | I4 |
| `end A` が `object A:` より一つ右 | reject | I4 |
| `val x = 1 + 2` (I5 の比べる元) | accept | I5 |
| `val x = 1 +` の次の行に `2` | accept | I5 |
| `val x = 1` の次の行に `+ 2` (字下げあり) | accept | I5 |
| `s"a${ "b" + s"${ 1 }" }c"` | accept | I6 |

## 受けいれ条件

- A1: [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) A1 と A2 を、Scala 3 で満たす。
- A2: 記録に、`accept` の数と 0 を返した数、`reject` の数と 1 を返した数を、`pos`、`run`、`neg` に分けて書く。期待と違った `accept` の入力を、最初の構文エラーの期待した記号の集合ごとに数えて挙げる。

## テスト設計

- T1 (I1 から I6): CI の Scala 3 のジョブで、`cases/` の入力を `codes.c` で解析し、ファイル名の期待と比べる。入力の名前は、[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) の `cases/` の形にする。I5 の入力には `cst.json` を置く。
- T2 (A1、A2): [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) T1 から T5。

## 実装の結果

CI のラン 48281463868 (プルリクエスト tett23/peg-hs#191) で、`manifest.tsv` の 7,128 の入力を解析した。

- `golden-scala3.yml` は、候補 7,141 のうち、移行の版の 9 と XML のリテラルの 4 を除いた。
- `accept` の 6,865 のうち 6,845 が 0 を返し、`reject` の 263 のうち 188 が 1 を返した。
- 1 を返さなかった `reject` の入力の多くは、コンパイラが構文解析の中で行う意味の検査 (修飾子の組み合わせなど) で拒まれるものだった。
- `cases/` の入力は全て期待どおりだった。

## トレードオフ

- コンパイラは、字下げを字句の段で領域の印に変える。この文法は、それを `_col` と `Int` の引数で構文の段に書く。改行と文の区切りの規則の全てを、この形で書けるかは確かめていない。書けなかった規則は、記録の期待と違った入力に表れる。
- XML のリテラルを書かないので、それを含む正しい入力は除く。

## 参考文献

- [Scala 3 Syntax Summary](https://docs.scala-lang.org/scala3/reference/syntax.html)
- [Scala 3: Optional Braces](https://docs.scala-lang.org/scala3/reference/other-new-features/indentation.html)
- [scala/scala3 3.10.1](https://github.com/scala/scala3/tree/3.10.1)
