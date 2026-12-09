# libpeghs で適合性テストの正しい入力を解析した結果（2026-12-09）

[ADR 0113](../../adr/0113-c-library-of-the-grammar-interpreter.md) の受けいれ条件 A4 のスナップショットである。
四つの適合性テストの文法を `peghs_grammar_load` で読み、各テストの正しい入力の全てを `peghs_parse` で解析した。
四つの文法はどれも読め、全ての入力で `peghs_parse` は 0 か 1 を返した。

libpeghs は、インタプリタが評価できない Haskell の述語を無視する。
そのため、0 を返した数は、Haskell の述語で解析したときの受理の数と一致しない。
Lua では、34 ファイルのうち 20 ファイルで構文エラー (1) になった。
ADR の調査した事項で推測したとおり、予約語を退ける `!{ isKeyword n }` と、長い括弧の `=` の数を合わせる `&{ T.length e == n }` などを無視したためと考えられる。
どの述語がどのファイルを誤りにしたかは調べていない。

## 測定の条件

- ライブラリ：`scripts/build-peghs.sh` で作った動的ライブラリ（`lib/shared/`）
- 判定：`scripts/conformance-peghs.sh`。入力ごとに `peghs_parse` を `PEGHS_JSON` で呼び、戻り値を数える
- 環境：CI の `peghs-ubuntu-latest` のジョブ（GHC 9.10.3）。同じ数を、開発機の macOS（aarch64）の動的ライブラリでも得た
- 入力
  - TOML：toml-test 1.1.0 の `files-toml-1.1.0` に載る `valid/` の `.toml` ファイル
  - Lua：lua-5.5.1-tests の `.lua` ファイル。テストと同じく Latin-1 として読み、UTF-8 にし、`#` で始まる先頭の行を空にした
  - CommonMark Block：spec 0.31.2 の 652 の例
  - CommonMark Inline：652 の例を Block の文法で解析した木の、段落と見出しの葉の文字列（`commonmark-conformance --write-inputs`）

## 結果

| 文法 | 無視した述語の警告 | 入力 | 0（構文エラーなし） | 1（構文エラーあり） | ほかの値 |
|---|---:|---:|---:|---:|---:|
| `conformance/toml/Toml.hpeg` | 6 | 214 | 214 | 0 | 0 |
| `conformance/lua/Lua.hpeg` | 5 | 34 | 14 | 20 | 0 |
| `conformance/commonmark/Block.hpeg` | 27 | 652 | 652 | 0 | 0 |
| `conformance/commonmark/Inline.hpeg` | 12 | 728 | 728 | 0 | 0 |
