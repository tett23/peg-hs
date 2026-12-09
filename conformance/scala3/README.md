# Scala 3 の適合性テスト

このディレクトリは、Scala 3 の文法 `Scala3.hpeg` を、Scala 3.10.1 のコンパイラのテストコードで検証するための文法、入力の一覧、正解、境界の入力を置く。
決まりは、共通の ADR 0114 と Scala 3 の ADR 0116 の草案に従う。
二つの ADR はまだ採択されておらず、この README の「ADR との違い」の節に、草案と違うところを挙げる。

## ファイル

ファイルと役目は次のとおりである。

| パス | 中身 |
| --- | --- |
| `Scala3.hpeg` | Scala 3 の文法。`%syntax` を付けて書く |
| `SOURCE` | 入力を取る scala/scala3 の URL、タグ、コミット、アーカイブの sha256、ライセンス |
| `manifest.tsv` | 入力の一覧。列は、パス、`accept` か `reject`、入口 (全て `-`)、群 (`pos`、`run`、`neg`) |
| `golden/Golden.scala` | 各入力を Scala 3.10.1 のコンパイラで解析し、正解を決めるプログラム |
| `golden/make-manifest.sh` | `Golden.scala` を動かし、`manifest.tsv` を書くスクリプト |
| `cases/` | ADR 0116 の不変条件の境界の入力 |
| `cst-shape.jq` | CST を形だけに縮める jq のフィルタ |
| `evaluate.sh` | `manifest.tsv` の全ての入力を文法で解析し、正解と比べるスクリプト |

## 正解の作り方

正解は、Scala 3.10.1 のコンパイラが構文の誤りを報告するかで決める。
`Golden.scala` は、一つの JVM の中でコンパイラの `Driver` を動かし、各入力を `-Ystop-after:parser` と、入力の `//> using options` の値を付けて解析する。
誤りを報告しなければ `accept`、報告すれば `reject` とする。
オプションの `-rewrite` と `-Ystop-*` は外す。

候補は、`tests/pos`、`tests/run`、`tests/neg` の直下の `.scala` の 7141 ファイルである。
そのうち次の 13 ファイルを除き、`manifest.tsv` は 7128 行になった。

| 理由 | 数 | 決め方 |
| --- | --- | --- |
| `source-migration` | 9 | `//> using options` の `-source` が `3.0-migration` などの移行の版か、`2.` で始まる版 |
| `xml` | 4 | 解析した木に `scala.xml` への参照がある (XML のリテラル) |
| `options`、`timeout`、`crash` | 0 | オプションの誤り、60 秒の時間切れ、コンパイラの例外 |

`manifest.tsv` の内訳は、`pos` が accept 3542、`run` が accept 1655、`neg` が accept 1668 と reject 263 である。

正解は、GitHub Actions のワークフロー `.github/workflows/golden-scala3.yml` で作る。
このワークフローは、ブランチ `golden/scala3` への push で動く。
`golden` のジョブは、`make-manifest.sh` を二度動かして結果が同じであることを確かめ、`manifest.tsv` を成果物 `golden-scala3` に上げる。
手元で作るときは、scala-cli と JDK を入れて次を動かす。

```sh
conformance/scala3/golden/make-manifest.sh SRC conformance/scala3/manifest.tsv
```

`SRC` は、`SOURCE` のコミットのアーカイブを展開したディレクトリである。

## 評価の方法

評価は、同じワークフローの `evaluate` のジョブで行う。
このジョブは `peg-hs` を作り、`cases/` の入力を確かめてから、`evaluate.sh` で `manifest.tsv` の全ての入力を解析する。
手元では次のように動かす。

```sh
conformance/scala3/evaluate.sh "$(cabal-3.16.1.0 list-bin exe:peg-hs)" SRC OUT_DIR 2
```

`evaluate.sh` は、文法が警告なしに読めることを確かめてから、各入力を `peg-hs parse --interpret` で解析する。
終了コードは `OUT_DIR/codes.tsv` に、群ごとの割合は `OUT_DIR/summary.txt` に書く。
`accept` の入力で失敗したものは、最初の構文の誤りが期待した字句の集合ごとに数え、`OUT_DIR/expected.tsv` に書く。
このスクリプトは、ADR 0114 の共通のスクリプトができるまでのつなぎである。

## 境界の入力と CST の形

`cases/` の入力の名前は `adr0116_i<n>_<内容>.<accept|reject>.scala` である。
`evaluate` のジョブは、各入力の終了コードが名前の期待と合うことを確かめる。
同じジョブの `golden` の側では、コンパイラも同じ入力を判定し、10 の入力の全てで名前の期待と合った。

I5 の入力には、CST の形を `<同じ名前>.cst.json` に置く。
形は、`peg-hs parse --interpret --format json` の出力の `cst` を、`cst-shape.jq` で縮めたものである。
`cst-shape.jq` は、各節点から `kind` と、子のうち規則の節点 (`type` が `rule`) だけを残す。
そのため、範囲、字句、空白、コメント、改行は形に入らない。
I5 の三つの入力 (一行の式、行末の演算子、行頭の演算子) の形は、全て同じである。

## 文法の書き方

字下げの領域は、`Int` の引数 `n` と `b` で書く。
`n` は領域の文の列に 1 を足した値で、括弧の中では 0 とする。
`b` は、波括弧の領域とファイルの最上位では 1、字下げの領域では 0 とする。
述語は、`_col`、整数のリテラル、`Int` の引数と、それらの足し算と引き算だけを使う。
`peg-hs parse --interpret --ignore-predicates` は、この文法で警告を出さない。

文脈に依存する構文は、次のように書いた。

- 領域を開く (行末の `:`、`=`、`then` などの後): 次の行の `_col` が `n` 以上のときだけ、`Block(_col + 1, 0)` で新しい領域を読む (`IndentBlock`)。
- 文の区切り (`StatSep`): `b` が 1 なら改行だけで区切り、0 なら次の行の `_col` が `n - 1` 以上のときに区切る。
- 領域の終わり (`RegionEnd`): 字下げの領域の後の行は、`.`、`case`、閉じ括弧、ファイルの終わりのほかは、外側の領域の列より右に始まってはならない。I3 と I4 の拒みは、この規則による。
- 行の継続: 行末の中置の演算子の後の改行は空白として読む。行頭の中置の演算子 (`LeadingInfixOp`) は、記号の演算子で、後ろに空白と式の始まりがあるときだけ、前の行の式の続きとして読む。次の行の `(`、`[`、`{` は、字下げが領域より右なら前の式の引数として読む。
- `end` の印: `end` と、閉じる構文の名前の後に行の終わりが来るときだけ、印として読む。
- 文字列の補間: `${` と `}` の対応は、`BlockExpr` の再帰で読む。
- 入れ子のブロックコメント: `BlockComment` の再帰で読む。
- 字下げを除く文字列 (`'''`): 閉じる引用符を、行の初めの空白の後にだけ認める。

## 結果

GitHub Actions の run 48267337839 (コミット df2c127) で、`manifest.tsv` の全ての入力を評価した結果は次のとおりである。
accept の列は受けいれた数、reject の列は拒んだ数である。

| 群 | accept | reject |
| --- | --- | --- |
| `pos` | 3529/3542 (99.6%) | なし |
| `run` | 1652/1655 (99.8%) | なし |
| `neg` | 1664/1668 (99.8%) | 188/263 (71.5%) |
| 全体 | 6845/6865 (99.7%) | 188/263 (71.5%) |

## 残った失敗

`accept` の入力の失敗の主な原因は、次のとおりである。

1. 字下げの深い行の継続。前の行より深く字下げした行頭の演算子や、領域の列より左の閉じ括弧の後の継続を、前の式の続きとして読めない (`tests/run/rainwater.scala`、`tests/pos/multiLineOps.scala`、`tests/pos/i22527.scala`、`tests/pos/closure-args.scala`)。
2. 移行の構文と古い版の構文。`language.\`3.0-migration\`` の import や `-source:3.3` で許される `do ... while` と型の `with` を書いていない (`tests/pos/doWhile.scala`、`tests/pos/with-type-operator-3.3.scala`、`tests/pos/i21768.scala`)。
3. 実験とプレビューの機能。単一の `case` の式 (`-preview`)、一行の副 case、`uses` の節、`-Xkind-projector:underscores` を書いていない (`tests/run/single-case-expr.scala`、`tests/pos/match-single-sub-case.scala`、`tests/neg/i26416.scala`、`tests/pos/kind-projector-underscores.scala`)。
4. 次の行に置いた構文の続き。次の行の型の引数の節や、次の行の `match` を読めない (`tests/run/i13087.scala`、`tests/pos/matches.scala`)。
5. 型の行頭の演算子と、修飾子だけのクラスの引数 (`tests/neg/i8736.scala`、`tests/neg/publicInBinary.scala`)。

`reject` の入力のうち受けいれてしまうものの多くは、コンパイラが構文の解析の中で行う意味の検査である。
例は、修飾子の組み合わせ (`tests/neg/i2712.scala` の `lazy var` は拒むが、`tests/neg/i17981.scala` の `final final` は受けいれる)、束縛のない `_` の型 (`tests/neg/unboundWildcard.scala`)、`-source future` や `language.future` で変わる規則 (`tests/neg/i22440.scala`)、実験の機能のフラグ (`tests/neg/tracked.scala`) である。

## ADR との違い

ADR 0114 と ADR 0116 の草案と違うところは、次のとおりである。

- 正解は手元ではなく GitHub Actions で作った。正解を作るワークフローに、文法を評価する `evaluate` のジョブと `evaluate.sh` を足した。
- コンパイラは scala-cli 1.5.0 と JDK 21 で動かした。
- `SOURCE` は `key=value` の行で書いた。
- 移行の版は、`-source` の値だけで除いた。`import language.\`3.0-migration\`` を含む入力は除いていない。
- `cases/` の入力は、文法に加えてコンパイラでも判定した。
- ADR 0116 は、領域の中の文が領域の字下げと等しい列から始まると書く。文法は、コンパイラと同じく、領域の列以上の列から始まる文を受けいれる。
- 波括弧の領域で、`{` と同じ行に最初の文があるときは、領域の列を 0 (`n` を 1) とする。
- ADR 0116 は、`syntax.md` に無い実験の機能を書かないとする。コンパイラが `-Ystop-after:parser` で受けいれるため、副 case (`if x match`)、字下げを除く文字列 (`'''`)、`given A is B` の形の型、`tracked` の修飾子は書いた。
- Unicode の文字と演算子の文字の区分は、文字の範囲で近似した。
- 後置の演算子は、文の終わりか `=` の前だけで認める。
- 引用の識別子 (`'x`) は、引用の文脈を追わずにどこでも受けいれる。
