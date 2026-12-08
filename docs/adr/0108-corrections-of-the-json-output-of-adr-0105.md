# ADR 0108: [ADR 0105](0105-json-output-of-the-parse-command.md) の JSON の出力の決めの抜けと表の誤りを直す

Status: accepted-pending

## 文脈

[ADR 0105](0105-json-output-of-the-parse-command.md) は、`peg-hs parse --format json` が CST、AST、構文の誤りを一つの JSON で出すと決め、プルリクエスト 168 で実装された。
実装は [ADR 0105](0105-json-output-of-the-parse-command.md) と二点で食い違っている。
どちらも、[ADR 0105](0105-json-output-of-the-parse-command.md) の決めに抜けがあるか、[ADR 0105](0105-json-output-of-the-parse-command.md) の予想が実際の振る舞いと違っていたためで、実装のほうが正しい。

一点めは、型を推論する規則の値の形である。
[ADR 0105](0105-json-output-of-the-parse-command.md) は「推論した型の値の形」と書くだけで、選択肢ごとに値の形が違うときを決めていない。
実装は、形が違う位置を `null` にしている。

二点めは、[ADR 0105](0105-json-output-of-the-parse-command.md) の不変条件の表の一行である。
表は、途中に解釈できない文字を一つ足した入力で、根が入力全体を持つ `ERROR` のノードになると予想した。
実際の根は開始規則のノードで、読めない残りがその中の `ERROR` の子になる。

ほかに、`--interpret` に `--format ast` か `--format all` を付けたときの使い方の誤りの文言が、今の振る舞いと合わない。
この誤りは [ADR 0090](0090-grammar-interpreter-without-ghc.md) が決め、文言は「`--interpret` は CST だけを出す」と書いている。
しかし [ADR 0105](0105-json-output-of-the-parse-command.md) と [ADR 0107](0107-cbor-output-of-the-parse-command.md) の後は、`--interpret` も JSON と CBOR で AST を出す。

この ADR は、初めの二つを今の振る舞いに合わせて決め直し、三つめの文言を改める。

## 調査した事項

- [ADR 0105](0105-json-output-of-the-parse-command.md) の値の形の表（`docs/adr/0105-json-output-of-the-parse-command.md:89`）は、型を推論する規則の型を「推論した型の値の形（構築子で包まない）」とする。選択肢ごとに形が違う場合の決めは、[ADR 0105](0105-json-output-of-the-parse-command.md) のどこにもない。
- `packages/peg-grammar/src/Peg/Grammar/JsonShape.hs` は、形を不動点の計算で決める。
  - 計算の途中で形がまだ分からない推論の規則は `PUnknown` で表す（同 62 行と 76 行）。最後まで分からないものは `null` にする（同 113 行）。
  - `merge`（同 126-132 行）は、推論する規則と、値をちょうど一つ持つグループ（同 99-101 行）の選択肢の形を合わせる。`PUnknown` はほかの形に従い、リストどうしと `Maybe` どうしは中身を合わせ、同じ形はそのまま残し、それ以外で違えば `null`（`PNull`）にする。
  - 同 21-26 行の注釈は理由を二つ挙げる。インタプリタは型注釈の規則の値を計算できない。コンパイルした値からは、どの選択肢が作った値かを見分けられない。
- テスト `ADR 0105 I4: an inferred rule whose values may come from a rule with a type annotation is null`（`packages/peg-grammar/test/InterpretJson.hs:41`）が、インタプリタの経路でこの振る舞いを確かめている。peg-cli の、二つの経路を比べる表 `jsonCases`（`packages/peg-cli/test/Main.hs:1568` から）には、この場合の行がない。
- 英語版の仕様書の「JSON of a parse」の節（`docs/specifications.md:256` から）と日本語版の「解析の JSON」の節（`docs/specifications.ja.md:256` から、324-325 行）は、すでにこの振る舞いを書いている。
- [ADR 0105](0105-json-output-of-the-parse-command.md) の表の一行（`docs/adr/0105-json-output-of-the-parse-command.md:187`）は、「`exprGrammar` で、途中に解釈できない文字を一つ足した入力」に「根は入力全体を持つ `ERROR` のノード」を期待する。
- peg-cli の `jsonCases` の行 `a character that the grammar does not read, in the middle`（`packages/peg-cli/test/Main.hs:1582-1591`、入力 `1 + 2x2`）は、根の `kind` が `Expr` で、子の `type` が `rule`、`error` の順であることを確かめる。
  行 `a start rule that fails`（同 1592-1599 行、入力 `x1 + 2`）は、開始規則が全体として失敗したとき、根の `type` が `error`、`kind` が `ERROR`、終わりの位置が 6 であることを確かめる。
  テストの名前は、同 1722 行が `jsonCases` のすべての行に `ADR 0105 I1, I3, I5, I6: ` を付けて作る。main の 46543f8 の CI は、これらのテストを含めて成功した。
- 仕様書の同じ節は、根を「usually the node of the start rule, and an `ERROR` node that holds the whole input when the start rule fails as a whole」と書いている。
- [ADR 0090](0090-grammar-interpreter-without-ghc.md) の 178 行は、`--interpret` での `--format ast` と `--format all` を使い方の誤り（終了状態 2）とし、`--interpret` を外せば表示できることを伝えると決めた。[ADR 0105](0105-json-output-of-the-parse-command.md) の 147 行は、この決まりを変えないとする。
- `packages/peg-cli/app/Command/Parse.hs:118` の文言は「--interpret shows only the CST: the AST is the value of the actions, which the interpreter does not run; leave out --interpret to show it」である。`git grep 'shows only the CST'` は、この 1 行のほかに当たらない。
  一方、`--interpret` は `--format json` と `--format cbor` で AST も出す（`packages/peg-cli/test/golden/help-parse.txt:22-25`）。
- テスト `with --format ast or all, or --ghc-arg, a usage error`（`packages/peg-cli/test/Main.hs:673-675`）は、これらの組み合わせの終了状態が 2 であることだけを確かめ、文言を比べていない。

## 実装すること

### 型を推論する規則とグループの値の形

- 型を推論する規則の値と、値をちょうど一つ持つグループの値の形は、選択肢ごとの値の形を合わせたものとする。
- 合わせ方は次のとおりとする。
  - 再帰のために形がまだ決まらない推論の規則の呼び出しは、ほかの選択肢の形に従う。
  - リストどうしは要素の形を、`Maybe` どうしは中身の形を合わせる。
  - 同じ形はその形のままにする。
  - それ以外で形が違えば、その位置を `null` にする。
  - 最後まで形が決まらない位置（`S <- '(' S ')'` だけの規則など）は `null` にする。

### 不変条件の表の一行

- [ADR 0105](0105-json-output-of-the-parse-command.md) の不変条件の表の「`exprGrammar` で、途中に解釈できない文字を一つ足した入力」の行の期待を、次のとおりに直す。
  根は開始規則のノードで、その最後の子が、読めない残りを持つ `ERROR` のノードである。`errors` は一つ、`ast` は `null`、終了状態は 1 である。
- 開始規則が全体として失敗した入力の行（根が入力全体を持つ `ERROR` のノード）を、[ADR 0105](0105-json-output-of-the-parse-command.md) の表に足す。

### `--interpret` の使い方の誤りの文言

- `--interpret` と `--format ast` か `--format all` の組み合わせは、これまでどおり使い方の誤り（終了状態 2）とする。
- 文言を「--interpret does not show the AST of --format ast or all: it is the value of the actions, which the interpreter does not run; leave out --interpret, or use --format json or cbor」に改める。
- peg-cli の CHANGELOG に、この文言の変更を書く。

### 文書

- 英語版の仕様書の「JSON of a parse」の節と、日本語版の「解析の JSON」の節の、推論する規則の段落と根の文に、この ADR へのリンクを足す。
- 仕様書の `--interpret` の項は、`--format ast` と `--format all` が使い方の誤りであることだけを書き、文言を書いていないので変えない。

### ステータス

- [ADR 0105](0105-json-output-of-the-parse-command.md) のステータスを次にする。
  `superseded [{"part":"JSON の形（実装すること）","by":["docs/adr/0108-corrections-of-the-json-output-of-adr-0105.md"],"kind":"supplement"},{"part":"不変条件","by":["docs/adr/0108-corrections-of-the-json-output-of-adr-0105.md"],"kind":"replace"}]`
- [ADR 0090](0090-grammar-interpreter-without-ghc.md) のステータスの配列に、次の要素を足す。
  `{"part":"`peg-hs parse`（実装すること）","by":["docs/adr/0108-corrections-of-the-json-output-of-adr-0105.md"],"kind":"replace"}`

## 実装しないこと

- JSON と CBOR の値の形、CST の形、終了状態を変えること。変わるのは、標準エラーに出す使い方の誤りの文言だけである。
- インタプリタで `--format ast` を出すこと。アクションを実行しないためである。
- [ADR 0107](0107-cbor-output-of-the-parse-command.md) の決めを変えること。CBOR は JSON と同じ値なので、この ADR の決めがそのまま当てはまる。

## 不変条件

- `I1`: `%env` のない、インタプリタが解釈できる文法とどの入力についても、型を推論する規則か、値をちょうど一つ持つグループの値で、選択肢ごとの形が違う位置は、`--interpret` の有無によらず `null` である。
- `I2`: 開始規則が成功し、その後に読めない入力が残るとき、`cst` の根は開始規則のノードで、最後の子が残りを持つ `ERROR` のノードである。開始規則が全体として失敗したとき、`cst` の根は入力全体を持つ `ERROR` のノードである。
- `I3`: `--interpret` に `--format ast` か `--format all` を付けた実行は、「`--interpret` の使い方の誤りの文言」の節の文言を標準エラーに出し、終了状態 2 で終わる。`--format json` と `--format cbor` は誤りにならない。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `S <- $'a' / B`、`B :: Text`、`B <- s:$'b' { s }` と入力 `a`、`b` | `ast` は `null`（両方の経路で同じ） | I1 |
| 選択肢がどれもキャプチャである推論の規則 | その値は文字列 | I1 |
| `exprGrammar` と入力 `1 + 2x2` | 根の `kind` は `Expr`、子の `type` は `rule`、`error` の順 | I2 |
| `exprGrammar` と入力 `x1 + 2` | 根の `type` は `error`、範囲は 0 から 6 | I2 |
| `--interpret --format ast`、`--interpret --format all` | 新しい文言、終了状態 2 | I3 |
| `--interpret --format json`、`--interpret --format cbor` | 誤りにならない | I3 |

## 受けいれ条件

- `A1`: 英語版と日本語版の仕様書の該当の段落と文が、この ADR へのリンクを持つ。

## テスト設計

- `jsonCases` に、テストの名前に足す番号の列を加え、該当する行の名前を `ADR 0105 I1, I3, I5, I6, ADR 0108 I2: …` の形にする。[ADR 0107](0107-cbor-output-of-the-parse-command.md) のテスト（`packages/peg-cli/test/Main.hs:1749`、1758 行）も同じ表を回すので、同じ列を使う。
- I1：`jsonCases` に、不変条件の表の一行め（入力 `a` と `b` の二行）を足し、両方の経路で `ast` が `null` であることを確かめる。名前は `ADR 0105 I1, I3, I5, I6, ADR 0108 I1: …` の形になる。
- I1：`packages/peg-grammar/test/InterpretJson.hs:41` と 44 行のテストの名前を、`ADR 0105 I4, ADR 0108 I1: …` に付け直す。
- I2：`a character that the grammar does not read, in the middle` の行に、`ERROR` の子が最後の子であることの確かめを足す。`a start rule that fails` の行に、開始の位置 0 の確かめを足す。
- I2：`ADR 0105 I3, I5, I6: the JSON of the interpreter of random grammars`（`packages/peg-grammar/test/InterpretJson.hs:59`）の性質に、I2 の述語を足し、名前に `ADR 0108 I2` を足す。開始規則が成功して残りがあるときと、全体として失敗したときを、根の種類で分けて確かめる。
- I3：`with --format ast or all, or --ghc-arg, a usage error`（`packages/peg-cli/test/Main.hs:673`）に、`--format ast` と `--format all` の標準エラーが新しい文言であることの確かめを足し、名前の先頭に `ADR 0108 I3: ` を付ける。先に書き、いまの文言で失敗させる。`--format json` と `--format cbor` が誤りにならないことは、1722 行と 1749 行のテストが確かめている。
- A1 は、実装のプルリクエストで仕様書を読んで確かめる。

## トレードオフ

- 推論する規則の値は、形の違う位置で、Haskell では値があるのに JSON では `null` になる。[ADR 0105](0105-json-output-of-the-parse-command.md) I1（二つの経路が同じ JSON を出す）を保つための代償である。
- 値をより細かく出すには、どの選択肢が値を作ったかを生成した型に持たせる必要があり、生成する型が変わる。この ADR では行わない。

## 参考文献

- [ADR 0075](0075-generated-types-for-rules-without-actions.md)：アクションのない規則の型を生成する
- [ADR 0090](0090-grammar-interpreter-without-ghc.md)：GHC を使わない文法のインタプリタ
- [ADR 0105](0105-json-output-of-the-parse-command.md)：`peg-hs parse` の CST と AST を JSON で出す
- [ADR 0107](0107-cbor-output-of-the-parse-command.md)：`peg-hs parse` の CST と AST を CBOR でも出す
