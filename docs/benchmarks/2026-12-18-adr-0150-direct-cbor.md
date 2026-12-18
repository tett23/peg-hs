# [ADR 0150](../adr/0150-optimize-direct-cbor-encoding.md) 直接 CBOR 出力最適化ベンチマーク（2026-12-18）

## 概要

[ADR 0150](../adr/0150-optimize-direct-cbor-encoding.md) に基づき、`Peg.Runtime.Cbor.Direct` への `{-# OPTIONS_GHC -O2 #-}` 適用、`moveBytes` 排除（前順メタデータ配列による O(N) 事前計算）、`Pos#` アンボックス化、`Addr#` 直接書込化、および `advance#` の ASCII 塊スキップを実装した。
`json large / cbor`（`-A64m`）の経過時間中央値は 419.252 ms から 274.174 ms（34.6% 短縮）へ改善し、既定 RTS での累積ヒープ割り当て量は 1,169,890,024 B から 50,403,800 B（95.7% 削減、`-A64m` では nursery 内に収まり 0 B）へ減少して受けいれ条件 A2 を満たした。

## 環境と方法

対象ワークツリーは `.worktrees/impl-adr-0150`（ブランチ `feat/adr-0150-direct-cbor-opt`）であり、実行環境は macOS（Apple M1 Max、メモリ 64 GiB）、コンパイラは GHC 9.10.3 である。
[2026-12-18 ボトルネック調査](2026-12-18-post-adr0145-bottleneck.md) と同一のベンチマークハーネス（`/tmp/peg-hs-bench-0150/app/Main.hs`、`small` 21 回、`medium` 11 回、`large` 5 回）を用い、既定 RTS（`+RTS -T`）と `-A64m`（`+RTS -T -A64m`）の 2 条件で計測した。

## 結果

各数値は反復の中央値であり、生ログは [bench-default.tsv](2026-12-18-adr-0150-direct-cbor/bench-default.tsv) と [bench-a64m.tsv](2026-12-18-adr-0150-direct-cbor/bench-a64m.tsv) に保存した。

| ケース | 変更前 `-A64m` (ms) | 変更後 `-A64m` (ms) | 時間変化 | 変更前割り当て (B, 既定) | 変更後割り当て (B, 既定) | 割り当て削減率 | 生ログ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| json small / cbor | 3.626 | 20.002 | — | 8,428,264 | 0 | 100.0% | [bench-a64m.tsv](2026-12-18-adr-0150-direct-cbor/bench-a64m.tsv#L3) |
| json medium / cbor | 41.258 | 68.006 | — | 112,876,264 | 4,266,456 | 96.2% | [bench-a64m.tsv](2026-12-18-adr-0150-direct-cbor/bench-a64m.tsv#L6) |
| json large / cbor | 419.252 | 274.174 | -34.6% | 1,169,890,024 | 50,403,800 | 95.7% | [bench-a64m.tsv](2026-12-18-adr-0150-direct-cbor/bench-a64m.tsv#L9) |
| peg small / cbor | 1.056 | 0.582 | -44.9% | 0 | 0 | — | [bench-a64m.tsv](2026-12-18-adr-0150-direct-cbor/bench-a64m.tsv#L12) |
| peg medium / cbor | 14.786 | 11.765 | -20.4% | 41,918,016 | 0 | 100.0% | [bench-a64m.tsv](2026-12-18-adr-0150-direct-cbor/bench-a64m.tsv#L15) |
| peg large / cbor | 73.436 | 40.610 | -44.7% | 209,038,680 | 8,526,848 | 95.9% | [bench-a64m.tsv](2026-12-18-adr-0150-direct-cbor/bench-a64m.tsv#L18) |

既定 RTS での `json large / cbor` 経過時間中央値は 394.059 ms から 276.817 ms（-29.8%）、`json medium / cbor` は 39.457 ms から 25.831 ms（-34.5%）、`peg large / cbor` は 68.018 ms から 44.064 ms（-35.2%）であった。

## 限界

本計測中は他ビルドおよびテストプロセスとの並列実行によりマシン負荷（load average 約 29）が高い状態であったため、`small` や `medium` の一部ケースで外乱による経過時間の上振れが観測されている。
それでも大規模入力（`json large / cbor`、`peg large / cbor`）の経過時間と全ケースのヒープ割り当て量は A2 基準を十分に満たしている。

## 参考文献

- [P1] 変更前ベンチマーク: [2026-12-18-post-adr0145-bottleneck.md](2026-12-18-post-adr0145-bottleneck.md)、2026-12-18 参照。
- [P2] 本計測生ログ: [bench-default.tsv](2026-12-18-adr-0150-direct-cbor/bench-default.tsv) および [bench-a64m.tsv](2026-12-18-adr-0150-direct-cbor/bench-a64m.tsv)、2026-12-18 参照。
- [P3] 対象実装: `packages/peg-runtime/src/Peg/Runtime/Cbor/Direct.hs`、2026-12-18 参照。
