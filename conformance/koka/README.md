# Koka の適合性テスト

このディレクトリは、Koka の構文を peg-hs の文法 `Koka.hpeg` で書き、Koka のコンパイラの判定と比べる適合性テストを置く ([ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)、[ADR 0118](../../docs/adr/0118-koka-conformance.md))。
参照の実装は koka-lang/koka の v3.2.9 であり、版とアーカイブの sha256 は `SOURCE` に書いてある。

## ファイル

ディレクトリの中身は次のとおりである。

| パス | 中身 |
| --- | --- |
| `Koka.hpeg` | Koka の文法。`Parse.hs`、`Lexer.x`、`Layout.hs` の `indentLayout` に従う |
| `SOURCE` | 参照の実装の URL、タグ、コミット、アーカイブの sha256、ライセンス |
| `manifest.tsv` | 入力ごとの期待の一覧。列は パス、`accept` か `reject`、入口の規則 (`-` は既定)、グループ |
| `golden/make-manifest.sh` | `manifest.tsv` をコンパイラで作るスクリプト |
| `cases/` | [ADR 0118](../../docs/adr/0118-koka-conformance.md) の境界の入力 |

## manifest.tsv の作り方

`manifest.tsv` は、`.github/workflows/golden-koka.yml` が Koka v3.2.9 のコンパイラで作る。
ワークフローは、ブランチ `golden/koka` への push か手動の起動で動き、成果物 `golden-koka` に `manifest.tsv`、件数の要約、コンパイラの出力を置く。
手元で作るときは、ソースのアーカイブを展開したディレクトリとコンパイラを渡す。

```sh
conformance/koka/golden/make-manifest.sh SRC KOKA 4 > conformance/koka/manifest.tsv
```

候補は `test/` の下のすべての `.kk` (729 件) である。
スクリプトは、上流のテストの実行器 (`test/Spec.hs`) と同じフラグで一件ずつコンパイルし、出力の文字列で分ける。

- 出力に `parse error:`、`lexical error`、`line must be indented more than the enclosing layout context` のどれかがあれば `reject` とする。
- コンパイルが終わったか、ほかのエラー (型のエラー、モジュールが見つからないなど) だけを出したときは `accept` とする。
- 時間切れ (600 秒) とシグナルでの異常終了は除外し、理由ごとの件数を標準エラーに出す。

v3.2.9 では、729 件のうち 652 件が `accept`、77 件が `reject` で、除外は 0 件だった。
同じワークフローを三度動かし、三つの `manifest.tsv` がバイト単位で同じことを `cmp` で確かめた。
ワークフローは、スクリプトを二回動かし、二つの一覧を `cmp` で比べる ([ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md) I5)。
run 48291536073 (コミット 1df7d09) では二つの一覧が一致し、コミットした `manifest.tsv` ともバイト単位で同じだった ([ADR 0114](../../docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md) T5)。

`test/syntax/wrong/` の下で `accept` になった 3 件は、手で確かめた。
`eta-expand1.kk`、`eta-expand2.kk`、`utf1.kk` は、どれも型のエラーで止まり、上流の期待の出力 (`.kk.out`) も型のエラーである。

## cases/

`cases/` には [ADR 0118](../../docs/adr/0118-koka-conformance.md) の不変条件の境界の入力を置く。
ファイル名は `adr0118_i<n>_<内容>.<accept|reject>.kk` であり、`<n>` は ADR の不変条件の番号である。

I3 (継続の行) は、受理に加えて CST の形で確かめる。
そのため、I3 の入力には同じ名前の `.cst.json` を置く。
`.cst.json` は、`peg-hs parse --interpret --format json` の `cst` を、`scripts/conformance-languages.sh` の縮め方で縮めたものである。

- 規則と誤りのノード (`"type"` が `"rule"` か `"error"`) だけを残し、`type` と `kind` と `children` の入れ子だけを持たせる。
- トークンのノード、空白とコメント、範囲 (`range`)、ラベルは落とす。

ワークフローは、`cases/` の入力もコンパイラで分け、結果をログに出す。
この手順はジョブを失敗させず、期待は [ADR 0118](../../docs/adr/0118-koka-conformance.md) から取る。
v3.2.9 のコンパイラの分け方は、17 件すべてでファイル名の期待と一致した。

## 文法の組み立て

Koka のレイアウトは、`Layout.hs` の `indentLayout` が字句の列に暗黙の `{`、`;`、`}` を差し込む仕組みである。
`Koka.hpeg` は、これを Int の引数で表す。
規則 `X(n)` の `n` は、囲むレイアウトの文脈の列 (`_col` で 0 始まり) である。

- 暗黙の `{` は、改行の後の行が `n` より深く、継続の行でないときに開く。開いた位置の `_col` が新しい文脈の列 `m` になる。
- 暗黙の `;` は、改行の後の行が `m` と同じ列で、継続の行でないときに入る。
- 暗黙の `}` は、改行の後の行が `m` より浅いときか、入力の終わりで入る。
- 明示の `{` の後の行は、囲む文脈より深くなければならない。
- 継続の行は、行の頭のトークン (`)`、`]`、`,`、`{`、`}`、`then`、`else`、`elif`、`->`、`=`、`|`、`:`、`.`、`:=`、`<` を除く演算子) か、前の行の終わりのトークン (`(`、`[`、`,`、`{`、`.`、`>` を除く演算子) で決まる。

述語は `&{ _col > n }` などの比較だけであり、インタープリタで評価できる。
生の文字列 `r#"…"#` の `#` の数も、Int の引数で数える。

## 結果

手元の peg-hs (`peg-hs parse --interpret`) で `manifest.tsv` の全件を流した結果は次のとおりである。

| 期待 | 件数 | 一致 | 割合 |
| --- | --- | --- | --- |
| `accept` | 652 | 649 | 99.5% |
| `reject` | 77 | 75 | 97.4% |

`cases/` の 17 件はすべて期待どおりで、文法は `--ignore-predicates` で警告を出さない。

## 残る不一致

残る 5 件の原因は次のとおりである。

| ファイル | 期待 | 原因 |
| --- | --- | --- |
| `test/cgen/open1a.kk` | reject | 構文のエラーは取り込んだ `open0.kk` にあり、このファイルは正しい。一つのファイルを見る文法では拒否できない |
| `test/perf/sets/testsuite.kk` | reject | 構文のエラーは取り込んだ `splay-trees-fbip.kk` にある。同上 |
| `test/lib/calendar.kk` | accept | コンパイラはモジュール `std/num/fixed` が見つからずに止まる。37 行の `has-year-zero?` を文法は識別子として読めない (未確認: コンパイラがこの行まで構文を読むか) |
| `test/lib/isomonth.kk` | accept | 同じくモジュールが見つからずに止まる。19 行の関数の本体が `val` で終わり、文法は「ブロックの最後は式」の規則で拒否する |
| `test/lib/http-server1.kk` | accept | 同じくモジュールが見つからずに止まる。8 行の頭にタブがあり、文法は字句のエラーとして拒否する |

`accept` の 3 件は、コンパイラがモジュールの解決で止まったために `accept` と分けられたものであり、構文が正しいことを示さない。
