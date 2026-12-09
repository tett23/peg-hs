# OCaml 5 の適合性テスト

このディレクトリは、OCaml 5.5 の文法 `OCaml.hpeg` を、OCaml のコンパイラのテスト (`testsuite/tests`) で検証するためのものである (root ADR 0114、root ADR 0120。どちらもまだ提案の段階である)。
文法はインタプリタ (`peg-hs parse --interpret`、libpeghs) で動かし、生成した Haskell のパーサーでは動かさない。

## ファイル

| パス | 中身 |
| --- | --- |
| `OCaml.hpeg` | 文法。開始規則は `Implementation` (`.ml`)、`%entry` は `Interface` (`.mli`) |
| `SOURCE` | テストを取る ocaml/ocaml のタグ、コミット、`testsuite/tests` の木のハッシュ、ライセンス。`scripts/fetch-conformance.sh` が読む |
| `manifest.tsv` | 入力の一覧。パス、期待 (`accept` か `reject`)、入口 (`.mli` は `Interface`、`.ml` は `-`)、群 (`ml` か `mli`) |
| `golden/make-manifest.sh` | `ocamlc -stop-after parsing -c` で候補を解析し、`manifest.tsv` を書く |
| `cases/` | ADR 0120 の境界の入力と、CST の形 (`*.cst.json`) |

## 正解の作り方

`manifest.tsv` は、GitHub Actions の `.github/workflows/golden-ocaml.yml` が作る。
ブランチ `golden/ocaml` に push すると、`ocaml/setup-ocaml` で OCaml 5.5.2 を入れ、タグ 5.5.2 を clone し、`golden/make-manifest.sh` を二回動かして `cmp` で比べ (ADR 0114 I5)、成果物 `manifest-ocaml` に `manifest.tsv` とログを上げる。
同じジョブは、`cases/` の入力を `ocamlc -stop-after parsing` に掛けた結果も `cases.tsv` に書く。

候補は `testsuite/tests` の `.ml` と `.mli` の 1,833 ファイルから、`[%%expect` を含む 371 を除いた 1,462 である。
終了コードが 0 なら `accept`、出力に `Syntax error`、`Illegal character`、`not terminated` のどれかがあれば `reject` とし、どちらでもない 5 つを除いた。
除いた 5 つは次のとおりで、どれも構文の誤りではなく字句の値の検査で止まる。

| パス | ocamlc の出力 |
| --- | --- |
| `testsuite/tests/lexing/escape.ml` | `Illegal backslash escape in string or character (\999)` |
| `testsuite/tests/lexing/reject_bad_encoding.ml` | UTF-8 でない入力 (出力の一行目は空) |
| `testsuite/tests/lexing/uchar_esc.ml` | `Illegal backslash escape in string or character (\u{0D800})` |
| `testsuite/tests/parsing/latin9.ml` | `Là cannot be used as a quoted string delimiter` |
| `testsuite/tests/parsing/pr7165.ml` | `Invalid lexer directive ... line number out of range` |

## cases と CST の形

`cases/` の名前は `adr0120_i<番号>_<内容>[.<入口>].<accept|reject>.<拡張子>` である。
`*.cst.json` は、`peg-hs parse --interpret --format json` の `cst` を、`scripts/conformance-languages.sh` の縮め方で縮めた値である。
規則と誤りのノードだけを残し、`type`、種類 (`kind`)、子の入れ子を書く。
字句 (名前のない字句を含む)、空白、コメント、範囲は落とす。

## 文脈に依存する構文の書き方

述語は、インタプリタが評価できる `_col`、`Int` の引数、整数の比較だけを使う。
`peg-hs parse --interpret --ignore-predicates` は、この文法で警告を一つも出さない。

- 引用の文字列 `{id|...|id}`: `QuotedDelim(n)` が開きの名前の文字を数え、`QuotedEnd(n)` が `|` の後に名前の文字が `n` 個と `}` が続く位置で閉じる。`DelimN(n)` は `&{ n == 0 }` と `&{ n > 0 }` で数を減らす。名前の文字の一致は見ない。拡張の引用 `{%id|...|}`、`{%id d|...|d}` と、コメントの中の引用も同じ規則で読む。
- 行番号の指示 `# 1 "file"`: 行の先頭であることを `&{ _col == 0 }` で確かめる。
- 入れ子のコメント: `Comment` が `(*` と `*)` を再帰で数える。中の文字列、引用の文字列、文字のリテラル、名前 (`it's` の `'` を文字のリテラルにしない) を字句として読む。
- 予約語: `!Keyword` の否定の先読みと、語の後の `!IdentChar` で書く。`let*` と `and*` は `KLet`、`KAnd` が後ろの演算子の文字で区別する。
- 優先順位: `parser.mly` の 36 行の宣言を段ごとの規則 (`Expr` から `SimpleExpr`、`Pattern` から `SimplePattern`、`CoreType` から `AtomicType`、`ModuleType`) にした。左結合は左再帰、右結合は右再帰である。`let`、`match`、`fun`、`function`、`if` などの右に開いた式は、最も強い段 (`AppCore`) に置き、どの演算子の右の項にもなる。PEG の選択は最も長く読むので、`match` の腕と `else` は内側に付く (I6)。
- 字句の最長一致: 演算子は記号の文字の並びを最後まで読み、`=`、`|`、`->` などの記号の規則は後に記号の文字が続かないことを確かめる。`~x:` と `?x:` は一つの字句として、`~` と `?` より先に試す。

## 結果

2026-12-09 に、`peg-hs parse --interpret --format json [--entry Interface] OCaml.hpeg FILE` の終了コードを `manifest.tsv` の全ての入力 (1,457) で期待と比べた。

| 群 | accept で 0 | reject で 1 |
| --- | --- | --- |
| `ml` | 1,338 / 1,338 (100%) | 35 / 35 (100%) |
| `mli` | 81 / 81 (100%) | 3 / 3 (100%) |
| 全体 | 1,419 / 1,419 (100%) | 38 / 38 (100%) |

期待と違った入力は無く、文法の読み込みも警告を出さなかった。
`cases/` の 15 の入力は全て期待どおりで、`*.cst.json` とも一致した。
GitHub Actions の `ocamlc -stop-after parsing` も、`cases/` の 15 の期待と同じ結果を返した。

`reject` の 38 は少なく、大半は `parse-errors/` と、`#` の指示を使う対話環境のテストである。
そのため、文法が受けいれすぎる誤りは、この数ではほとんど見えない。
手で試して見つけた受けいれすぎは次のとおりである。

- `(f x) <- 1`: `<-` の左を `SimpleExpr` 全体にしたので、ラベルと `.` と添字のほかの左も受けいれる。
- 優先順位の近似: `e [@attr]` の属性は、どの演算子の右の項にも付く。`(p as x), y` の形の、`as` を左の項に持つ組と `::` は書いていない。
- 字句の値: `\999` のような範囲外のエスケープ、引用の文字列の大文字の名前、範囲外の行番号は拒まない (`manifest.tsv` からは除いてある)。

## ADR との違い

- `effect`: ADR 0120 I5 は `let effect = 1` を受けいれるとするが、OCaml 5.5.2 の `ocamlc -stop-after parsing` は `Syntax error` で拒む (`effect` は 5.3 から予約語で、`lexer.mll` の表にある)。文法は参照実装に合わせて `effect` を予約語とし、`cases/adr0120_i5_let_effect.reject.ml` を拒む入力にした。
- テストのファイルの取得: ocaml/ocaml の `.gitattributes` は `testsuite/tests` を `export-ignore` にしているので、GitHub のアーカイブに `testsuite/tests` は無い。そのため、`SOURCE` にはアーカイブの SHA-256 の代わりに、`tree-path=testsuite/tests` と、コミットの `testsuite/tests` の木のハッシュ `tree` を書いた。`scripts/fetch-conformance.sh` は、`tree` のある `SOURCE` では、コミットだけを git で取得し (`--depth 1`)、木のハッシュが一致しなければ、何も展開せずに終了コード 1 で終わる。
- 正解を作る場所: ADR 0114 は CI で参照実装を動かさないとするが、この `manifest.tsv` は GitHub Actions の `golden-ocaml` で作った。ジョブはブランチ `golden/ocaml` への push と手動でだけ動く。
- ADR 0120 I2 の `a :: b :: c` と `a := b := c` は、ADR の境界の表に無いが、CST の形で確かめるために `cases/` に足した。
