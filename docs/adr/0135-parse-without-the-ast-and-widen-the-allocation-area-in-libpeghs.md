# ADR 0135: libpeghs で AST を作らない解析を選べるようにし、割り当て領域を広げる

Status: accepted-pending

## 文脈

Emet は、[ADR 0113](0113-c-library-of-the-grammar-interpreter.md) の libpeghs でソースを解析している（[Emet ADR 0063](https://github.com/tett23/emet/blob/main/docs/adr/0063-parse-sources-with-peg-hs.md)）。
解析を libpeghs に切り替えた後、Emet の言語サーバーの `didChange` の中央値は 0.73 ms から約 200 ms に延び、Emet の予算 16 ms（[Emet ADR 0030](https://github.com/tett23/emet/blob/main/docs/adr/0030-lsp-and-ci-performance-budgets.md)）を 12 倍ほど超えた。
Emet での調べ（[Emet の調査の文書](https://github.com/tett23/emet/blob/main/docs/research/2026-12-14-lsp-didchange-after-peg-hs.md)）では、その時間の約 96% が `peghs_parse` の中にあった。

`peghs_parse` の時間には、利用者が使わない仕事が二つ含まれている。
一つは AST を作るための 2 回目の解析である。
`peghs_parse` は、CST を作る解析と、AST の値を作る解析を、同じ入力に対して別々に走らせる。
Emet は CST と構文エラーだけを読み、AST を読まない。
もう一つは GC である。
libpeghs は GHC の実行時システム（RTS）を既定の割り当て領域で起動するので、1 回の解析で数百 MB を割り当てる入力では、時間の約半分が GC になる。

この ADR は、この二つを libpeghs で取り除く。
解析そのものの速さ（インタプリタの作り）と、Emet の言語サーバーでの使い回しは、この ADR の範囲の外とする。

## 調査した事項

調べたのは peg-hs `6643a4119444992d3e0ea0818041db06abeb0fe6`（Emet が固定する版）と、Emet の `feat/adr-0063-stage2` の `07706e2` である。
計測は 2026-12-14 に Apple M1 Max、macOS 27.0 で行った。
入力は Emet の言語サーバーの計測入力（`tests/fixtures/lsp_bench_202.emet`、4,273 バイト）で、値は Emet の `scripts/bench/lsp-budget.sh didChange`（ウォームアップ 3 回の後の 15 回の中央値）である。

### 解析は 2 回走っている

`packages/peg-clib/src/Peg/CLib.hs` の `parse` は `interpretValueRecover` を呼ぶ。
`packages/peg-grammar/src/Peg/Grammar/Interpret.hs` の `interpretValueRecoverWith` は、CST を `interpretRecoverWith` で作り、AST の値を `runParserRecover` で作る。
二つは同じ入力を最初から読む別々の解析である。
AST の値は、構文エラーが無いときだけ JSON に入る。

GHC のプロファイル（`cabal build exe:peg-hs --enable-profiling --profiling-detail=toplevel-functions`、`peg-hs parse --interpret --format cbor grammar/Emet.hpeg <入力> +RTS -p`）では、4,202 バイトの入力で、時間の内訳は次のとおりだった。

| 段 | 全体の % | 文法の読み込みを除いた割合 |
| --- | ---: | ---: |
| 文法の読み込み（`loadGrammar`。libpeghs では 1 回だけ） | 29.2 | 対象外 |
| CST を作る解析（`interpretRecoverWith`） | 27.3 | 39 |
| AST を作る解析（`runParserRecover`） | 32.5 | 46 |
| CBOR への書き出し（`hPutCbor`） | 7.1 | 10 |

Emet の `src/cst.rs` の `try_parse_module` は、`out.cst` と `out.errors` だけを `cst_to_module` に渡す。
Emet がホストのコールバックの応答を組み立てるときも、`"ast"` に `null` を入れている。

### GC が時間の半分を占める

`packages/peg-clib/cbits/peghs.c` の `peghs_start` は、`rts_opts` を `"--install-signal-handlers=no"` だけにして `hs_init_ghc` を呼ぶ。
割り当て領域は RTS の既定のままである。
`rts_opts_enabled` が `RtsOptsAll` なので、環境変数 `GHCRTS` は効く。
CLI の `peg-hs` は `-with-rtsopts=-A64m` で作っている（`packages/peg-cli/peg-cli.cabal`）が、libpeghs には同じ設定が無い。

macOS の `sample`（`/usr/bin/sample <pid> 8 1`、Emet の言語サーバーに `didChange` を続けて送る間）では、`peghs_parse` の下の 5,104 サンプルのうち、RTS の自己時間が 2,593（`evacuate1` 1,202、`scavenge_block1` 620、`alloc_for_copy` 272）、GC の関数から呼ばれる `_tlv_get_addr` が 581 だった。
CLI の `+RTS -s` では、同じ入力の 1 回の解析で約 364 MB を割り当て、最大の常駐は約 31 MB だった。

### 取り除いたときの時間

AST を作らない形を試すため、`Peg/CLib.hs` の `parse` を、`interpretRecover` を呼んで `ast` を `Nothing` にするように手元で書き換え、`scripts/build-peghs.sh` で libpeghs を作った。
この試作はテストを通していない。

| libpeghs | `GHCRTS` | `didChange` の中央値（ms） |
| --- | --- | ---: |
| `6643a41` のまま | なし | 199.2 |
| `6643a41` のまま | `-A64m` | 168.3 |
| `6643a41` のまま | `-A256m` | 120.1 |
| AST を作らない試作 | なし | 140.5 |
| AST を作らない試作 | `-A64m` | 95.8 |

試作の値は 3 回の計測の中央値である（なしで 140.1、140.9、140.5 ms、`-A64m` で 95.4、95.8、98.2 ms）。
プロファイルで AST の解析が占めた割合（46%）ほどには縮まず、縮んだのは約 30% だった。
差の理由は確かめていない。

## 実装すること

### AST を作らない形式

`peghs.h` に形式を二つ足す。

```c
enum { PEGHS_JSON = 0, PEGHS_CBOR = 1, PEGHS_JSON_CST = 2, PEGHS_CBOR_CST = 3 };
```

`PEGHS_JSON_CST` と `PEGHS_CBOR_CST` は、それぞれ `PEGHS_JSON` と `PEGHS_CBOR` と同じ形の値を返す。
違いは `ast` の値だけで、構文エラーの有無によらず常に `null` とする。
`cst` と `errors` は、同じ入力の `PEGHS_JSON` と `PEGHS_CBOR` の値と同じにする。
この二つの形式では、AST の値を作る解析を走らせない。

`peg-hs parse --interpret` に `--no-ast` を足す。
`--no-ast` は `--format json` か `--format cbor` と一緒にだけ使え、libpeghs の二つの形式と同じ値を書く。
コンパイルの経路（`--interpret` なし）では、`--no-ast` を使い方の誤りとする。

### 割り当て領域の既定

`peghs_start` の `rts_opts` を `"--install-signal-handlers=no -A64m"` にする。
値は CLI の `-with-rtsopts=-A64m` と揃える。
`GHCRTS` は、今までどおり既定の後に読まれ、既定を上書きできる。

### 文書

仕様書（英語版と日本語版）の libpeghs の節と `peg-hs parse` の節、`packages/peg-clib/README.md` を、二つの形式、`--no-ast`、割り当て領域の既定に合わせて直す。

## 実装しないこと

- 解析そのものを速くする変更（メモ表、インタプリタの作り）は、この ADR では行わない。プロファイルの自己時間は `memo`、`evalBody`、`parsers` などに広く散らばっていた。
- 生成したパーサーを mimoid でコンパイルする経路は、[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) で扱う。
- CBOR の形を詰めること（範囲を長さだけにする、種類を番号にする）は行わない。今の形のまま、AST だけを省く。
- 割り当て領域を利用者が API で選ぶ関数は足さない。`GHCRTS` で足りる。
- `-A256m` は既定にしない。言語サーバーのように常駐するプロセスでは、256 MB の割り当て領域は重い。

## 型とデータ構造

`Peg.CLib` の `parse` は、今は CBOR かどうかを `Bool` で受け取る（`parse :: Loaded -> Bool -> BS.ByteString -> ...`）。
この `Bool` を、次の形式の型に置き換える。

```haskell
data Format = Json | Cbor | JsonCst | CborCst

parse :: Loaded -> Format -> BS.ByteString -> (Int, BS.ByteString)
```

`JsonCst` と `CborCst` では、`interpretRecover` の木と構文エラーから、`ast` を `Nothing` にした値を作る。
`peghsParse` は、C から受け取った整数を `Format` に直し、0 から 3 のほかには -1 を返す。
`peghs.c` の形式の検査（今は `PEGHS_JSON` と `PEGHS_CBOR` のほかを拒む）は、0 から 3 を受けいれるように広げる。

## 不変条件

- `I1`: どの文法と入力でも、戻り値が 0 か 1 のとき、`PEGHS_CBOR_CST` の値を復号した `cst` と `errors` は、`PEGHS_CBOR` の値を復号した `cst` と `errors` と等しい。
- `I2`: どの文法と入力でも、戻り値が 0 か 1 のとき、`PEGHS_JSON_CST` の値の `cst` と `errors` は、`PEGHS_JSON` の値の `cst` と `errors` と等しい。
- `I3`: どの文法と入力でも、戻り値が 0 か 1 のとき、`PEGHS_JSON_CST` と `PEGHS_CBOR_CST` の値の `ast` は `null` である。
- `I4`: どの文法と入力でも、`PEGHS_JSON_CST` と `PEGHS_CBOR_CST` の戻り値は、同じ入力の `PEGHS_JSON` と `PEGHS_CBOR` の戻り値と等しい（0、1、2 のどれか）。
- `I5`: 0 から 3 のほかの形式を渡した `peghs_parse` は -1 を返し、何も書かない。
- `I6`: どの文法と入力でも、`peg-hs parse --interpret --no-ast --format cbor` の標準出力は、同じ入力の `PEGHS_CBOR_CST` の値と同じバイト列である。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空の入力 | `cst` と `errors` は `PEGHS_CBOR` と同じ、`ast` は `null` | I1, I2, I3 |
| 構文エラーの無い 1 文字の入力 | 戻り値 0、`ast` は `null`（`PEGHS_CBOR` では AST が入る） | I1, I3, I4 |
| 構文エラーのある入力 | 戻り値 1、`cst` と `errors` は `PEGHS_CBOR` と同じ | I1, I2, I4 |
| UTF-8 でない入力 | 戻り値 2、`PEGHS_CBOR` と同じエラーの値 | I4 |
| 形式 4 と -1 | 戻り値 -1、`*out` に書かない | I5 |

## 受けいれ条件

- `A1`: Emet の `scripts/bench/lsp-budget.sh didChange` を、この ADR の libpeghs を `PEGHS_CBOR_CST` で呼ぶ Emet（[Emet ADR 0072](https://github.com/tett23/emet/blob/main/docs/adr/0072-reuse-parses-of-top-level-declarations-in-the-language-server.md) の形式の切り替えだけを入れ、使い回しを入れる前の版）で測り、中央値が 6643a41 の libpeghs での値の 60% 以下になる。手元の Mac での参考値とし、同じ Mac で両方を測る。
- `A2`: `peghs_start` の既定の `-A64m` が効いていることを、`GHCRTS` を設定しない libpeghs で確かめる。

## テスト設計

- `packages/peg-clib/test/` の C のテストに、`ADR 0135 I1, I2, I3, I4: ...` を足す。conformance の文法と入力の組（`packages/peg-clib/test/grammars` と `inputs`）のすべてで、四つの形式の値を比べる。
- 同じテストに `ADR 0135 I5: ...` を足し、形式 4 と -1 を渡す。
- `packages/peg-cli/test/` に `ADR 0135 I6: ...` を足し、CLI の出力と libpeghs の値を比べる。`--no-ast` をコンパイルの経路と `--format cst` に付けたときの使い方の誤りも確かめる。
- A1 は手で確かめる。Emet の言語サーバーの計測の手順は、上の「調査した事項」と同じとする。
- A2 は、`GHCRTS` を設定しないプロセスで `peghs_parse` を一度呼んだ後に、`Rts.h` の `RtsFlags.GcFlags.minAllocAreaSize` と `BLOCK_SIZE` の積が 64 MiB であることを確かめる C のテストで確かめる。テストの名前は `ADR 0135 A2: ...` とする。

## トレードオフ

AST を作らない形式は、`peghs_parse` に形式の値を二つ足す。
引数に旗を足す形（`format | PEGHS_NO_AST`）も考えたが、形式の値で表す今の作りに合わせた。
古い libpeghs は形式 2 と 3 に -1 を返すので、利用者は -1 を見て `PEGHS_CBOR` に戻れる。

割り当て領域を 64 MB にすると、libpeghs を読み込んだプロセスの常駐が増える。
言語サーバーのように編集のたびに解析するプロセスでは、時間の短縮のほうが大きいと判断した。
常駐を抑えたい利用者は、`GHCRTS=-A4m` などで戻せる。

二つを入れても、Emet の 4 KB の文書で約 96 ms かかり、Emet の予算 16 ms には届かない。
この ADR は、libpeghs の利用者すべてに効く、小さくて確かめ済みの改善に範囲を絞る。
Emet の予算は、Emet の言語サーバーでの使い回し（[Emet ADR 0072](https://github.com/tett23/emet/blob/main/docs/adr/0072-reuse-parses-of-top-level-declarations-in-the-language-server.md)）で満たす。
[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) の経路は、Emet の予算の条件にしない。

## 参考文献

- [Emet の調査の文書: peg-hs に切り替えた後の LSP didChange の遅さ](https://github.com/tett23/emet/blob/main/docs/research/2026-12-14-lsp-didchange-after-peg-hs.md)
- GHC User's Guide, "Running a compiled program", `-A ⟨size⟩` の節（GHC 9.10）
