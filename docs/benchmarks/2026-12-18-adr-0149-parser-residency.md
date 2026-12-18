# [ADR 0149](../adr/0149-reduce-parser-live-residency-and-tree-allocations.md) 適用後のパーサ常駐量と経過時間の計測（2026-12-18）

## 概要

[ADR 0149](../adr/0149-reduce-parser-live-residency-and-tree-allocations.md) の 3 つの最適化（軽量葉規則の自動無メモ化、`ChunkTable` のスライディングウィンドウ回収および先頭文字非交差時のウィンドウ確定、`Peg.Runtime.Syntax.build` の単一走査化）を適用した状態で、`-A64m` 環境のベンチマークを計測した。
`json large / parse` の最大ヒープ常駐量は 418,099,072 B から 170,565,768 B（59.2% 削減）へ減少し、経過時間中央値は 1,568.012 ms から 876.457 ms（44.1% 短縮）へ短縮して受けいれ条件 A2 を満たした。
`peg large / parse` の最大ヒープ常駐量は 215,231,416 B から 80,237,792 B（62.7% 削減）へ減少し、経過時間中央値は 1,129.620 ms から 617.878 ms（45.3% 短縮）へ短縮して受けいれ条件 A3 を満たした。

## 環境と方法

計測対象は `.worktrees/impl-adr-0149` の [ADR 0149](../adr/0149-reduce-parser-live-residency-and-tree-allocations.md) 実装であり、実行環境は macOS（Apple M1 Max、メモリ 64 GiB、GHC 9.10.3）である。
ハーネス `/tmp/peg-hs-bench-0149` は [ADR 0145 後の計測](2026-12-18-post-adr0145-bottleneck.md) と同一の入力・反復数（`small` 21 回、`medium` 11 回、`large` 5 回）と `-O1 -threaded -rtsopts` ビルドを用い、`+RTS -T -A64m` で計測した。
また、`single` サブコマンドに `+RTS -s -A64m`（`reps=1`）を指定して `json large / parse` と `peg large / parse` の最大ヒープ常駐量および GC 統計を採取した。

## 結果

### 経過時間と割り当て（`+RTS -T -A64m`）

| ケース | 変更前 (ms) | 変更後 (ms) | 短縮率 | 割り当て (B) | GC 時間 (ms) | 生ログ |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| json small / parse | 2.485 | 2.011 | 19.1% | 0 | 0.000 | [bench-a64m.tsv](2026-12-18-adr-0149-parser-residency/bench-a64m.tsv#L2) |
| json medium / parse | 57.978 | 32.109 | 44.6% | 77,995,552 | 6.373 | [bench-a64m.tsv](2026-12-18-adr-0149-parser-residency/bench-a64m.tsv#L5) |
| json large / parse | 1,568.012 | 876.457 | 44.1% | 1,134,623,152 | 610.704 | [bench-a64m.tsv](2026-12-18-adr-0149-parser-residency/bench-a64m.tsv#L8) |
| json large / combined | 2,135.686 | 1,325.854 | 37.9% | 2,274,185,952 | 661.507 | [bench-a64m.tsv](2026-12-18-adr-0149-parser-residency/bench-a64m.tsv#L10) |
| peg small / parse | 5.826 | 6.155 | -5.6% | 0 | 0.000 | [bench-a64m.tsv](2026-12-18-adr-0149-parser-residency/bench-a64m.tsv#L11) |
| peg medium / parse | 142.915 | 95.276 | 33.3% | 152,216,176 | 15.335 | [bench-a64m.tsv](2026-12-18-adr-0149-parser-residency/bench-a64m.tsv#L14) |
| peg large / parse | 1,129.620 | 617.878 | 45.3% | 1,073,658,344 | 221.182 | [bench-a64m.tsv](2026-12-18-adr-0149-parser-residency/bench-a64m.tsv#L17) |
| peg large / combined | 1,253.949 | 772.578 | 38.4% | 1,343,721,272 | 293.373 | [bench-a64m.tsv](2026-12-18-adr-0149-parser-residency/bench-a64m.tsv#L19) |

### 最大ヒープ常駐量と GC 統計（`+RTS -s -A64m`, `reps=1`）

| ケース | 変更前最大常駐量 (B) | 変更後最大常駐量 (B) | 削減率 | Gen 0 回数 | Gen 1 回数 | 生産性 (elapsed) | 生ログ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| json large / parse | 418,099,072 | 170,565,768 | 59.2% | 11 | 6 | 33.0% | [rts-json-large-parse-a64m.log](2026-12-18-adr-0149-parser-residency/rts-json-large-parse-a64m.log) |
| peg large / parse | 215,231,416 | 80,237,792 | 62.7% | 10 | 5 | 60.8% | [rts-peg-large-parse-a64m.log](2026-12-18-adr-0149-parser-residency/rts-peg-large-parse-a64m.log) |

## 限界

本計測は [ADR 0145 後の計測](2026-12-18-post-adr0145-bottleneck.md) の `-A64m` 計測結果を比較対象としており、既定 RTS（`+RTS -T`）単独の計測および `cbor` 段の最適化（[ADR 0150](../adr/0150-optimize-direct-cbor-encoding.md) の対象）は含まない。

## 参考文献

- [P1] 変更前計測記録: [2026-12-18-post-adr0145-bottleneck.md](2026-12-18-post-adr0145-bottleneck.md)、2026-12-18 参照。
- [P2] 計測結果: [bench-a64m.tsv](2026-12-18-adr-0149-parser-residency/bench-a64m.tsv)、[rts-json-large-parse-a64m.log](2026-12-18-adr-0149-parser-residency/rts-json-large-parse-a64m.log)、[rts-peg-large-parse-a64m.log](2026-12-18-adr-0149-parser-residency/rts-peg-large-parse-a64m.log)、2026-12-18 参照。
