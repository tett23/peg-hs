# [ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md) 三つのパーサーの性能計測（2026-12-18）

## 概要

[ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md) の受けいれ条件 `A3` として、インタプリタ（`peg-hs parse --interpret`）、GHC `-O2`、mimoid の三つのパーサーの実行時間を同じ入力で測った。
小さい文法（`Recover`、28 B 入力）では mimoid が中央値 8.22 ms で、インタプリタ（22.10 ms）と GHC `-O2`（18.72 ms）より速かった。
一方、Emet の文法（598 規則、9,385 行の生成パーサー）では、4,273 B の入力でインタプリタが 81.31 ms、GHC `-O2` が 73.31 ms だったのに対し、mimoid は 2,812.01 ms かかり、GHC `-O2` の約 38.4 倍遅かった。
この結果は、各入力についてプロセスの起動、ファイル読み込み、`PEGHS_CBOR_CST` の CBOR 生成と標準出力への書き出しまでを含む壁時計時間（ウォームアップ 1 回、計測 10 回の中央値）に基づく。

## 測定経路

```mermaid
flowchart TD
  Input["入力ファイル（Recover / Emet）"] --> Interp["peg-hs parse --interpret"]
  Input --> Ghc["GHC -O2 実行ファイル（Main.hs + PegHsEntry）"]
  Input --> Mimoid["mimoid staticlib + C ドライバ（driver.c）"]
  Interp --> Record["壁時計時間を Python time.perf_counter で記録"]
  Ghc --> Record
  Mimoid --> Record
```

## 環境と方法

- peg-hs: `15f8709aed4616c6bd5f67639d371250540cf0a8` に `scripts/build-mimoid-parser.sh`、`scripts/gen-entry-binding.sh`、`scripts/test-entry-parity.sh` の更新を加えた作業ツリー。
- mimoid: `6d3f431a37ad653933f78350bdb0db87dba81104`（`languages/haskell` を `cargo build --release --locked` でビルド）。
- Emet 文法と入力: `8553bdc98671dc4aff0bdb780f64d6ef7aa05f84`（`grammar/Emet.hpeg`、`tests/fixtures/adr0063/sources/`）。
- OS とハードウェア: macOS 27.0（arm64、Apple M1 Max、メモリ 64 GiB）。
- コンパイラ: GHC 9.10.3（`peg-hs` のビルド）、GHC 9.14.1（`-O2` の比較用バイナリのビルド）、Apple clang（`-O2`、`driver.c` と `libparser.a` のリンク）。
- 計測対象:
  - インタプリタ（ベースライン）: `peg-hs parse --interpret --ignore-predicates --no-ast --format cbor GRAMMAR INPUT`
  - GHC `-O2`: `scripts/test-entry-parity.sh` の `Main.hs` と `Gen.hs`、`PegHsEntry.hs` を `ghc --make -O2` でビルドした実行ファイル。
  - mimoid: `mimoid-hs --export peghs_parse_cbor_cst --emit staticlib` の出力を、`scripts/test-entry-parity.sh` の `driver.c`（64 MiB スタックの `pthread` で `peghs_parse_cbor_cst` を呼ぶ）と `cc -O2` でリンクした実行ファイル。
- 反復とウォームアップ: 各組でウォームアップを 1 回走らせた後、10 回の壁時計時間を Python 3 の `time.perf_counter()` で測った。

## 結果

値はすべて 10 回の実行の壁時計時間（ms）である。

| ケース | 指標と単位 | 反復数 | ベースライン（インタプリタ中央値） | GHC `-O2`（中央値） | mimoid（中央値） | GHC `-O2` との比（mimoid / GHC） | 生ログ（min..max ms） |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| `Recover`（`accepted.txt`、28 B） | 壁時計時間 (ms) | 10 | 22.10 | 18.72 | 8.22 | 0.44x | interp 20.09..61.34 / ghc 18.03..20.43 / mimoid 7.74..9.02 |
| `Emet`（`a275c32349f9fcf0.emet`、4,273 B） | 壁時計時間 (ms) | 10 | 81.31 | 73.31 | 2,812.01 | 38.36x | interp 75.52..90.82 / ghc 64.81..78.02 / mimoid 2,785.08..2,848.00 |
| `Emet`（`aedf9bdd46ef8e1d.emet`、4,907 B） | 壁時計時間 (ms) | 10 | 98.51 | 78.19 | 3,236.57 | 41.39x | interp 91.21..102.72 / ghc 72.57..86.85 / mimoid 3,198.83..3,269.70 |
| `Emet`（`92b581dc8bb18a45.emet`、20,000 B） | 壁時計時間 (ms) | 10 | 243.47 | 258.41 | 13,882.59 | 53.72x | interp 234.05..249.41 / ghc 252.34..267.34 / mimoid 13,821.96..13,990.70 |

## 詳細と再現

`Recover` では mimoid が 8.22 ms で最も速く、GHC ランタイムの起動を持たない利点が表れた。
`Emet` では 4,273 B で 2,812.01 ms、4,907 B で 3,236.57 ms、20,000 B で 13,882.59 ms となり、入力長にほぼ比例して時間が増えている（約 0.66 ms/byte から 0.69 ms/byte）。
この傾向は、mimoid の [ADR 0120](https://github.com/tett23/mimoid/blob/main/docs/adr/0120-peghs-0136-parser-compilation.md) がトレードオフとして挙げた、`readWord32Array#` や `writeWord32Array#`、`copyMutableArray#`、`copyMutableByteArray#` を既存プリミティブ上のループとバイト合成ヘルパで実装したことによるオーバーヘッドと整合する。

再現するには、`PEG_HS` に `peg-hs`、`MIMOID_HS` に mimoid `6d3f431a37ad653933f78350bdb0db87dba81104` の `mimoid-hs` を置き、`scripts/gen-entry-binding.sh` で `PegHsEntry.hs` を生成して、GHC `-O2` 版と `mimoid-hs --export peghs_parse_cbor_cst --emit staticlib` 版をそれぞれビルドし、`a275c32349f9fcf0.emet`、`aedf9bdd46ef8e1d.emet`、`92b581dc8bb18a45.emet`、`packages/peg-clib/test/inputs/Recover/accepted.txt` に対して実行する。

## 限界

- 計測はすべて CLI プロセスの起動を含む壁時計時間であり、パーサー関数単体のインプロセス呼び出し時間やヒープ割り当て量は分離して測っていない。
- `Emet` の入力は `tests/fixtures/adr0063/sources/` から選んだ 3 ファイル（4,273 B、4,907 B、20,000 B）であり、33 KB の入力は含めていない。
- `mimoid` 側のどのプリミティブまたはメモ化処理が 2.8 秒の大部分を占めるかのプロファイリングは、この計測の範囲外である。

## 参考文献

- [P1] [ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md)、2026-12-18 参照。
- [P2] [mimoid ADR 0120](https://github.com/tett23/mimoid/blob/main/docs/adr/0120-peghs-0136-parser-compilation.md)（`6d3f431a37ad653933f78350bdb0db87dba81104`）、トレードオフの節、2026-12-18 参照。
- [P3] [scripts/test-entry-parity.sh](../../scripts/test-entry-parity.sh) および [scripts/gen-entry-binding.sh](../../scripts/gen-entry-binding.sh)、2026-12-18 参照。
