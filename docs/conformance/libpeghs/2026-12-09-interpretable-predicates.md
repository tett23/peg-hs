# libpeghs で、インタプリタが評価できる述語の Lua の文法を解析した結果（2026-12-09）

[ADR 0114](../../adr/0114-conformance-of-six-languages-with-the-interpreter.md) の受けいれ条件 A3 のスナップショットである。
`conformance/lua/Lua.hpeg` の 5 つの述語を、インタプリタが評価できる形に書き換えた後で、`scripts/conformance-peghs.sh` を動かした。
Lua の文法は警告なしで読め、34 の入力の全てで `peghs_parse` は 0 を返した。
書き換える前の記録（`2026-12-09-ignored-predicates.md`）では、5 つの述語の警告があり、34 のうち 20 が 1 を返していた。

ほかの三つの文法は書き換えていないので、警告の数と結果は前の記録と同じである。

## 測定の条件

- ライブラリ：`scripts/build-peghs.sh` で作った動的ライブラリ（`lib/shared/`）
- 判定：`scripts/conformance-peghs.sh`。`count.c` で戻り値を数え、Lua では `codes.c` で入力ごとの戻り値も見て、0 のほかを返す入力が一つでもあれば終了コード 1 で終わる
- 環境：CI の `peghs-ubuntu-latest` のジョブ（ubuntu-latest、GHC 9.10.3）、ワークフロー `ci` の run 48284770573、ジョブ 148236500591、コミット `d151b46`（プルリクエスト tett23/peg-hs#191）
- 入力
  - TOML：toml-test 1.1.0 の `files-toml-1.1.0` に載る `valid/` の `.toml` ファイル
  - Lua：lua-5.5.1-tests の `.lua` ファイル。テストと同じく Latin-1 として読み、UTF-8 にし、`#` で始まる先頭の行を空にした
  - CommonMark Block：spec 0.31.2 の 652 の例
  - CommonMark Inline：652 の例を Block の文法で解析した木の、段落と見出しの葉の文字列（`commonmark-conformance --write-inputs`）

## 結果

| 文法 | 無視した述語の警告 | 入力 | 0（構文エラーなし） | 1（構文エラーあり） | ほかの値 |
|---|---:|---:|---:|---:|---:|
| `conformance/toml/Toml.hpeg` | 6 | 214 | 214 | 0 | 0 |
| `conformance/lua/Lua.hpeg` | 0 | 34 | 34 | 0 | 0 |
| `conformance/commonmark/Block.hpeg` | 27 | 652 | 652 | 0 | 0 |
| `conformance/commonmark/Inline.hpeg` | 12 | 728 | 728 | 0 | 0 |

ジョブのログの該当する行は次のとおりである（警告の一覧は省いた）。

```
toml/Toml.hpeg: 214 inputs, 214 with 0, 0 with 1, 0 with others
lua/Lua.hpeg: load 0 []
lua/Lua.hpeg: 34 inputs, 34 with 0, 0 with 1, 0 with others
commonmark/Block.hpeg: 652 inputs, 652 with 0, 0 with 1, 0 with others
commonmark/Inline.hpeg: 728 inputs, 728 with 0, 0 with 1, 0 with others
```
