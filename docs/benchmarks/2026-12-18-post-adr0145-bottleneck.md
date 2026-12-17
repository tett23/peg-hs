# [ADR 0144](../adr/0144-direct-cbor-encoding-from-green-tree.md)–0147 適用後の新たなボトルネック調査（2026-12-18）

## 概要

[ADR 0144](../adr/0144-direct-cbor-encoding-from-green-tree.md)、[ADR 0145](../adr/0145-speed-up-packrat-parser-runtime.md)、[ADR 0146](../adr/0146-reduce-stw-gc-pauses.md)、[ADR 0147](../adr/0147-separate-pure-cbor-builder-for-mimoid-entry.md) を適用した最新コミット（`3a74cee7f734953d0744998c2707979ad52617dd`）を対象に、残存するボトルネックを実測とプロファイルで特定した。
`json large` の `combined` 経過時間中央値は、ベースラインの 36,746.019 ms から既定 RTS で 2,964.619 ms（12.39 倍高速化）、`-A64m` 指定で 2,135.686 ms（17.21 倍高速化）に短縮した。
しかし、`-A64m` 環境でも `parse` 段が全体時間の 73.4%（`json large`）から 90.1%（`peg large`）を占めており、最大の問題は `parse` 段における 215 MiB から 418 MiB のライブヒープ常駐量と、それに起因する GC 経過時間（`parse` 時間の 67.3% から 80.5%）である。
一方、`cbor` 段の経過時間は 419.252 ms（`json large`）まで低下し GC 時間は 0.285 ms に抑えられたが、出力サイズ 189 MB に対して 1,135 MB のヒープ割り当てが発生している。

## 測定経路

```mermaid
flowchart TD
  Data["入力 Text / UTF-8 ByteString"] --> Base["ベースライン (parseCborCst / Json 経由)"]
  Data --> Parse["比較対象 parse 段 (parseSyntaxRecover + forceGreen)"]
  Parse --> Tree["SyntaxNode と SyntaxError"]
  Tree --> Direct["比較対象 cbor 段 (renderParseResultCbor)"]
  Data --> Combined["比較対象 combined 段 (decodeInput + parse + renderParseResultCbor)"]
  Base --> Record["GHC.Clock と GHC.Stats で記録"]
  Parse --> Record
  Direct --> Record
  Combined --> Record
```

## 環境と方法

対象リポジトリは `.worktrees/impl-adr-0145` の `HEAD`（コミット `3a74cee7f734953d0744998c2707979ad52617dd`）であり、作業ツリーは変更していない。
実行環境は macOS 27.0（Build 26A428、Apple M1 Max、メモリ 64 GiB）で、GHC 9.10.3 を用いた。
計測用ハーネス `/tmp/peg-hs-bench-0145/app/Main.hs` は、ベースライン（[2026-12-16 計測](2026-12-16-parse-cbor-baseline.md)）と同じ入力と反復数（`small` 21 回、`medium` 11 回、`large` 5 回）を用い、`cbor` 段と `combined` 段を [ADR 0144](../adr/0144-direct-cbor-encoding-from-green-tree.md) の `renderParseResultCbor` に置き換えた。
ビルドは `-O1 -threaded -rtsopts` の通常版と、`-O1 -threaded -rtsopts -prof -fprof-auto` のプロファイル版の 2 種類を作成した。
なお、`Peg.Runtime.Internal` と `Peg.Runtime.Syntax` はモジュール先頭の `OPTIONS_GHC` により `-O2` でコンパイルされる。

計測は、ベースラインと条件を揃えた既定 RTS（`+RTS -T`）と、[ADR 0146](../adr/0146-reduce-stw-gc-pauses.md) の `peg-cli` 既定設定に相当する `-A64m`（`+RTS -T -A64m`）の 2 通りで実施した。
また、`single` サブコマンドを用いて全 18 ケースの `+RTS -s`（`reps=1`）と、`medium` 条件の `+RTS -p -A64m` プロファイルを取得した。
なお、`runSingle` の `cbor` 経路は `replicateM_` 内で純粋式 `renderParseResultCbor` が GHC の最適化によりループ外へ浮上するため、解析処理を含めた全体から `Cbor.Direct` のコスト中心を抽出する形で確認した。

## 結果

### ベースライン比の経過時間と割り当て

各数値は反復の中央値であり、生ログは [bench-default.tsv](2026-12-18-post-adr0145-bottleneck/bench-default.tsv) と [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv) に保存した。
`-A64m` 実行時の `small` ケースでは 1 反復の割り当てが 64 MiB nursery 内に収まるため、`getRTSStats` の差分は 0 B として記録される。

| ケース | ベースライン (ms) | 既定 RTS (ms) | 既定比 | `-A64m` (ms) | `-A64m` 比 | 割り当て (B, 既定) | 割り当て比 | GC 時間 (ms, `-A64m`) | 生ログ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| json small / parse | 72.988 | 5.104 | 14.30x | 2.485 | 29.37x | 12,366,992 | 59.4% | 0.000 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L2) |
| json small / cbor | 340.159 | 3.576 | 95.12x | 3.626 | 93.81x | 8,428,264 | 4.7% | 0.000 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L3) |
| json small / combined | 424.798 | 11.382 | 37.32x | 6.196 | 68.56x | 20,820,984 | 10.1% | 0.000 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L4) |
| json medium / parse | 1,036.027 | 134.198 | 7.72x | 57.978 | 17.87x | 138,647,152 | 51.3% | 27.750 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L5) |
| json medium / cbor | 4,856.912 | 39.457 | 123.09x | 41.258 | 117.72x | 112,876,264 | 6.0% | 0.029 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L6) |
| json medium / combined | 6,661.577 | 179.295 | 37.15x | 125.095 | 53.25x | 252,199,328 | 11.7% | 57.136 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L7) |
| json large / parse | 9,194.173 | 2,047.434 | 4.49x | 1,568.012 | 5.86x | 1,422,243,376 | 48.7% | 1,262.729 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L8) |
| json large / cbor | 29,964.687 | 394.059 | 76.04x | 419.252 | 71.47x | 1,169,890,024 | 6.2% | 0.285 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L9) |
| json large / combined | 36,746.019 | 2,964.619 | 12.39x | 2,135.686 | 17.21x | 2,592,766,056 | 11.8% | 1,432.461 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L10) |
| peg small / parse | 59.608 | 13.389 | 4.45x | 5.826 | 10.23x | 16,617,936 | 56.8% | 0.000 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L11) |
| peg small / cbor | 55.367 | 1.046 | 52.93x | 1.056 | 52.43x | 0 | — | 0.000 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L12) |
| peg small / combined | 110.495 | 15.892 | 6.95x | 6.992 | 15.80x | 20,921,440 | 24.9% | 0.000 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L13) |
| peg medium / parse | 1,290.808 | 245.492 | 5.26x | 142.915 | 9.03x | 222,791,504 | 52.3% | 68.825 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L14) |
| peg medium / cbor | 1,315.339 | 13.625 | 96.54x | 14.786 | 88.96x | 41,918,016 | 6.1% | 0.000 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L15) |
| peg medium / combined | 2,205.837 | 267.179 | 8.26x | 157.299 | 14.02x | 264,801,328 | 23.8% | 68.312 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L16) |
| peg large / parse | 3,852.679 | 1,729.917 | 2.23x | 1,129.620 | 3.41x | 1,115,412,144 | 49.9% | 760.318 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L17) |
| peg large / cbor | 2,930.488 | 68.018 | 43.08x | 73.436 | 39.91x | 209,038,680 | 6.1% | 0.069 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L18) |
| peg large / combined | 4,677.089 | 2,067.033 | 2.26x | 1,253.949 | 3.73x | 1,328,740,976 | 23.5% | 805.345 | [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv#L19) |

### RTS 統計（Gen 0 / Gen 1 回数と最大常駐量）

`+RTS -s`（`reps=1`）で採取した GC 回数と最大ヒープ常駐量は次のとおりである。
`-A64m` により `Gen 0` 回数は大幅に減ったが、大規模入力の `parse` では 215 MiB から 418 MiB のライブヒープが残るため、`Gen 1` が 4 回から 5 回発生して生産性（Productivity elapsed）を 21.5% から 34.2% に押し下げている。

| ケース | RTS | 割り当て (B) | 最大常駐量 (B) | Gen 0 回数 | Gen 1 回数 | 経過時間 (s) | 生産性 (elapsed) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| json large / parse | 既定 | 1,526,005,368 | 393,883,624 | 332 | 11 | 2.536 | 12.1% |
| json large / parse | `-A64m` | 1,524,843,472 | 418,099,072 | 17 | 5 | 1.493 | 21.5% |
| json large / combined | `-A64m` | 2,696,654,952 | 418,098,952 | 34 | 5 | 2.061 | 34.7% |
| peg large / parse | 既定 | 1,119,646,000 | 246,387,928 | 236 | 8 | 1.759 | 21.6% |
| peg large / parse | `-A64m` | 1,118,695,448 | 215,231,416 | 12 | 4 | 1.066 | 34.2% |
| peg large / combined | `-A64m` | 1,330,165,776 | 215,231,296 | 14 | 5 | 1.177 | 36.9% |

## 詳細と再現

### パース側のボトルネック（`parse` 段）

`json medium parse`（総時間 2.07 s、総割り当て 1,102,671,888 B）と `peg medium parse`（総時間 19.78 s、総割り当て 2,108,357,232 B）の上位コスト中心を示す。

| ケース | コスト中心 | モジュールと位置 | %time | %alloc |
| --- | --- | --- | ---: | ---: |
| `json medium parse` | `>>=.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(456,5)-(459,56)`） | 74.0 | 33.8 |
| `json medium parse` | `peg'rule'Unit` | `Conformance.Bench.JsonRecover`（`bench/Conformance/Bench/JsonRecover.hs:(1021,1)-(1038,9)`） | 3.5 | 5.5 |
| `json medium parse` | `peg'rule'Ws` | `Conformance.Bench.JsonRecover`（`bench/Conformance/Bench/JsonRecover.hs:(1148,1)-(1154,9)`） | 2.7 | 3.1 |
| `json medium parse` | `fmap.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(412,5)-(415,56)`） | 1.5 | 5.3 |
| `json medium parse` | `build.go` | `Peg.Runtime.Syntax`（`src/Peg/Runtime/Syntax.hs:(378,5)-(381,65)`） | 1.3 | 16.5 |
| `json medium parse` | `slotInsert#` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:1523:5-15`） | 1.3 | 0.0 |
| `json medium parse` | `peg'rule'Value` | `Conformance.Bench.JsonRecover`（`bench/Conformance/Bench/JsonRecover.hs:(702,1)-(758,9)`） | 1.2 | 2.1 |
| `json medium parse` | `newSmallArray.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(978,3)-(979,52)`） | 0.5 | 6.1 |
| `peg medium parse` | `>>=.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(456,5)-(459,56)`） | 83.1 | 39.7 |
| `peg medium parse` | `fmap.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(412,5)-(415,56)`） | 1.2 | 5.6 |
| `peg medium parse` | `*>.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(438,5)-(441,56)`） | 0.8 | 5.6 |
| `peg medium parse` | `peg'rule'Ws` | `PegSyntaxBench`（`src/Peg/Grammar/SelfHostedSyntax.hs:(1745,1)-(1755,8)`） | 0.8 | 1.3 |
| `peg medium parse` | `newSmallArray.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(978,3)-(979,52)`） | 0.1 | 6.1 |
| `peg medium parse` | `build.go` | `Peg.Runtime.Syntax`（`src/Peg/Runtime/Syntax.hs:(378,5)-(381,65)`） | 0.1 | 3.2 |

現在の `parse` 段で最大のボトルネックは、巨大なライブヒープ常駐量（`json large` で 418 MiB）による GC 時間である。
`-A64m` 実行時の `json large parse` では経過時間 1,568.012 ms のうち 1,262.729 ms（80.5%）を GC が占めており、実計算（mutator）時間は 305 ms に過ぎない。
高常駐量の原因は 2 つある。
第一に、`ChunkTable`（`Internal.hs:1013-1030`）がすべてのメモ化対象ルール（文字単位の `peg'rule'Unit` や `peg'rule'Ws` を含む）に対して 32 要素の `SmallMutableArray`（`newSmallArray.\` が両文法とも 6.1% 割り当て）と `Entry` を解析終了まで保持し続ける点である。
第二に、`Child` 中間木（`Syntax.hs:348-350`）から `GreenNode` / `GreenToken` 木（`Syntax.hs:372-381` の `build.go` が `json` で 16.5% 割り当て）を二段階で構築しており、2,747,263 要素の構文木に対して数百 MiB のヒープを消費する点である。

実計算時間と一時割り当ての面では、`P r s` モナド（`Internal.hs:407`）の `>>=.\`（`Internal.hs:456-459`）が `json` で 74.0% 時間と 33.8% 割り当て、`peg` で 83.1% 時間と 39.7% 割り当てを占めている。
生成モジュール側（`JsonRecover.hs` 等）は `-O1` でコンパイルされるため、`do` 記法内の各ステップで継続クロージャ `k x` が割り当てられ、`PegPrelude.concat` による `[Child]` リスト連結が繰り返されている。
なお、プロファイル版では `-fprof-auto` の SCC 境界が `>>=` のインライン化を阻害するため、非プロファイル版より `>>=.\` の割合が強調されている可能性がある。

### CBOR 出力側のボトルネック（`cbor` 段）

`json medium cbor 200`（総時間 0.51 s、総割り当て 397,603,656 B）に含まれる `Peg.Runtime.Cbor.Direct` の上位コスト中心は次のとおりである。

| コスト中心 | モジュールと位置 | %time | %alloc |
| --- | --- | ---: | ---: |
| `tokenDirect` 内 `pokeRange` | `Peg.Runtime.Cbor.Direct`（`src/Peg/Runtime/Cbor/Direct.hs:182:15-40`） | 1.8 | 8.7 |
| `nodeDirect` | `Peg.Runtime.Cbor.Direct`（`src/Peg/Runtime/Cbor/Direct.hs:(121,11)-(163,20)`） | 1.8 | 0.0 |
| `nodeDirect` 内 `pokePos >>= pokeBS >>= pokeHeadOf` | `Peg.Runtime.Cbor.Direct`（`src/Peg/Runtime/Cbor/Direct.hs:(152,13)-(155,65)`） | 1.4 | 2.6 |
| `nodeDirect` 内 `actualGap` / `shift` 計算 | `Peg.Runtime.Cbor.Direct`（`src/Peg/Runtime/Cbor/Direct.hs:(156,13)-(157,43)`） | 1.2 | 1.1 |
| `tokenDirect` 内 `pokeBS keyKindBS` | `Peg.Runtime.Cbor.Direct`（`src/Peg/Runtime/Cbor/Direct.hs:176:15-40`） | 1.0 | 1.1 |
| `tokenDirect` | `Peg.Runtime.Cbor.Direct`（`src/Peg/Runtime/Cbor/Direct.hs:(166,11)-(185,20)`） | 0.6 | 3.4 |
| `ensure` 内再割り当て分岐 | `Peg.Runtime.Cbor.Direct`（`src/Peg/Runtime/Cbor/Direct.hs:(89,13)-(99,42)`） | 0.7 | 2.3 |

`cbor` 段は `json large` で 29,964.687 ms から 419.252 ms（GC 0.285 ms）へ劇的に高速化されたが、なお 189 MB の CBOR 出力に対して 1,135,423,736 B（約 6 倍）のヒープ割り当てを伴う。
ソースコードを確認すると、ボトルネックは 3 点に絞られる。
第一に、`nodeDirect`（`Direct.hs:158-162`）が各 `GreenNode` の子要素をすべて書き出した後に、予約領域 `gapMax`（61 B）の余剰分 `shift` を詰めるため `moveBytes` で子要素全体のバイト列を前方移動している点である。
この設計により、深い木やルート配列では同じ子要素バイト列が親ノードの階層数だけ繰り返しメモリ移動される。
第二に、`Direct.hs` には `{-# OPTIONS_GHC -O2 #-}` が指定されておらず、`writeWith`（`Direct.hs:101-106`）や `tokenDirect`（`Direct.hs:166-185`）、`nodeDirect` 内の `IO` バインドごとにクロージャと `Pos` ボックスが割り当てられている点である。
第三に、`tokenDirect`（`Direct.hs:168`）が全トークンに対して `advance pos txt`（`Direct.hs:349-350`）を呼び出し、行と列の更新のために `Text` を毎回 1 文字ずつ走査している点である。

### 再現手順

```sh
cabal build peg-hs-bench --project-dir=/tmp/peg-hs-bench-0145 --builddir=/tmp/peg-hs-bench-0145/dist
BIN=/tmp/peg-hs-bench-0145/dist/build/aarch64-osx/ghc-9.10.3/peg-hs-bench-0.1.0.0/x/peg-hs-bench/build/peg-hs-bench/peg-hs-bench
"$BIN" bench +RTS -T > /tmp/peg-hs-bench-0145/logs/bench-default.tsv
"$BIN" bench +RTS -T -A64m > /tmp/peg-hs-bench-0145/logs/bench-a64m.tsv
```

## 限界

本計測の比較対象（`cbor` 段と `combined` 段）は [ADR 0144](../adr/0144-direct-cbor-encoding-from-green-tree.md) の `renderParseResultCbor` を直接呼び出しており、[ADR 0147](../adr/0147-separate-pure-cbor-builder-for-mimoid-entry.md) で分離された非 GHC 向け経路 `Peg.Runtime.Entry.parseCborCst` の性能は測っていない。
また、プロファイル版は `-fprof-auto` による最適化阻害（特に `P` モナドの `>>=` インライン化抑止）を含むため、`>>=.\` の非プロファイル版での正確な寄与率は `perf` 等のサンプリングプロファイラによる検証が未実施である。
さらに、`runSingle` の `cbor` 経路では `replicateM_` 内の `renderParseResultCbor` が GHC によりループ外へ浮上したため、`cbor` 単体の高倍率プロファイルは分離できていない。

## 参考文献

- [P1] ベースライン計測記録: [2026-12-16-parse-cbor-baseline.md](2026-12-16-parse-cbor-baseline.md)、2026-12-18 参照。
- [P2] 本計測サマリー: [bench-default.tsv](2026-12-18-post-adr0145-bottleneck/bench-default.tsv) および [bench-a64m.tsv](2026-12-18-post-adr0145-bottleneck/bench-a64m.tsv)、2026-12-18 参照。
- [P3] RTS 統計およびプロファイル: `/tmp/peg-hs-bench-0145/logs/rts-*.log`、`/tmp/peg-hs-bench-0145/prof/*.prof`、2026-12-18 参照。
- [P4] パーサーランタイム実装: `Peg.Runtime.Internal`（`packages/peg-runtime/src/Peg/Runtime/Internal.hs`、コミット `3a74cee7f734953d0744998c2707979ad52617dd`、407–461, 976–1080, 1495–1555 行）、2026-12-18 参照。
- [P5] 構文木構築実装: `Peg.Runtime.Syntax`（`packages/peg-runtime/src/Peg/Runtime/Syntax.hs`、コミット `3a74cee7f734953d0744998c2707979ad52617dd`、348–391 行）、2026-12-18 参照。
- [P6] 直接 CBOR 出力実装: `Peg.Runtime.Cbor.Direct`（`packages/peg-runtime/src/Peg/Runtime/Cbor/Direct.hs`、コミット `3a74cee7f734953d0744998c2707979ad52617dd`、75–216, 349–350, 423–500 行）、2026-12-18 参照。
- [P7] 生成 JSON パーサー: `Conformance.Bench.JsonRecover`（`conformance/bench/Conformance/Bench/JsonRecover.hs`、コミット `3a74cee7f734953d0744998c2707979ad52617dd`、1016–1038 行）、2026-12-18 参照。
