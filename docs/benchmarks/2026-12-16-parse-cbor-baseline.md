# parse と CBOR 出力のベースライン計測（2026-12-16）

## 概要

`parseCborCst` による回復付き構文解析と CBOR 出力のベースラインを、JSON 文法と PEG 文法の各 3 サイズで計測した。
`json large`（入力 861,683 B、構文木 2,747,263 要素、CBOR 189,347,663 B）では、全体の中央値 36,746.019 ms のうち `cbor` 段が 29,964.687 ms と 19,003,447,880 B のヒープ割り当てを占めた。
一方、`peg large`（入力 508,440 B、構文木 786,721 要素、CBOR 34,225,898 B）では、`parse` 段の中央値が 3,852.679 ms、`cbor` 段の中央値が 2,930.488 ms であり、両段が同程度の割合を占めた。
計測は macOS 27.0（Apple M1 Max、64 GiB RAM）上の GHC 9.10.3（`-O1 -rtsopts`）による `peg-hs-bench` で行った。

## 測定経路

```mermaid
flowchart TD
  Input["入力 Text / UTF-8 ByteString"] --> Parse["parse 段: parseSyntaxRecover + forceGreen"]
  Parse --> Tree["SyntaxNode と SyntaxError リスト"]
  Tree --> JsonBuild["cbor 段の前半: parseResultJson（中間 Json 木の構築）"]
  JsonBuild --> CborEnc["cbor 段の後半: renderCbor（ByteString Builder 出力）"]
  Input --> Combined["combined 段: parseCborCst（decodeInput + parse + parseResultJson + renderCbor）"]
  Parse --> Record["GHC.Clock と GHC.Stats で中央値、最小、最大、割り当て、GC 時間を記録"]
  CborEnc --> Record
  Combined --> Record
```

## 環境と方法

対象リポジトリの基準コミットは `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582` である。
実行環境は macOS 27.0（Build 26A428、Apple M1 Max、メモリ 64 GiB）で、ビルドには `cabal.project` で指定した GHC 9.10.3 と `-O1 -rtsopts` を用いた。
計測用ハーネス `/tmp/peg-hs-bench/app/Main.hs` は、JSON 文法（`Conformance.Bench.JsonRecover`）に対して合成配列 `syntheticJson n`（`n` は 100, 1000, 10000）、PEG 文法（`PegSyntaxBench`）に対して `PegRules.hpeg` の `k` 回連結（`k` は 1, 12, 60）を入力とした。

各条件では `measureN` によりウォームアップ 2 回と `performMajorGC` を先に行い、反復ごとにも `performMajorGC` を挟んで `getMonotonicTimeNSec` と `getRTSStats` の差分を取得した。
反復数は `small` が 21 回、`medium` が 11 回、`large` が 5 回である。
`cbor` 段の計測では、事前解析済みの `SyntaxNode` と `[SyntaxError]` を入力として `renderCbor (parseResultJson kindName tree errs Nothing)` の厳密な `ByteString` 長までを評価した。
`combined` 段の計測では `parseCborCst` により UTF-8 デコードから CBOR 生成までを一括評価した。

別途、RTS 統計ログ（`+RTS -s`、各条件 `reps=1`）と時間と割り当てのプロファイル（`-p`、`medium` 条件 `reps=3`）を `single` サブコマンドで取得した。

## 結果

各数値は反復の中央値であり、生ログは [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv) に保存した。

| ケース | 入力 (B) | 構文木要素数 | CBOR (B) | 反復数 | 経過時間中央値 (ms) | 最小–最大 (ms) | 割り当て (B) | GC 経過時間 (ms) | 生ログ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| json small / parse | 8,027 | 26,099 | 1,728,540 | 21 | 72.988 | 33.805–173.635 | 20,812,176 | 60.142 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L2) |
| json small / cbor | 8,027 | 26,099 | 1,728,540 | 21 | 340.159 | 254.390–543.416 | 180,924,632 | 158.280 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L3) |
| json small / combined | 8,027 | 26,099 | 1,728,540 | 21 | 424.798 | 328.070–621.699 | 205,853,792 | 218.610 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L4) |
| json medium / parse | 83,180 | 267,756 | 17,748,926 | 11 | 1,036.027 | 891.064–1,270.841 | 270,175,120 | 784.191 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L5) |
| json medium / cbor | 83,180 | 267,756 | 17,748,926 | 11 | 4,856.912 | 3,437.420–5,581.324 | 1,874,900,768 | 2,398.395 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L6) |
| json medium / combined | 83,180 | 267,756 | 17,748,926 | 11 | 6,661.577 | 5,197.900–8,464.440 | 2,146,377,840 | 3,408.211 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L7) |
| json large / parse | 861,683 | 2,747,263 | 189,347,663 | 5 | 9,194.173 | 8,795.460–10,471.396 | 2,920,631,064 | 6,680.184 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L8) |
| json large / cbor | 861,683 | 2,747,263 | 189,347,663 | 5 | 29,964.687 | 27,324.014–37,843.298 | 19,003,447,880 | 15,256.078 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L9) |
| json large / combined | 861,683 | 2,747,263 | 189,347,663 | 5 | 36,746.019 | 28,041.163–41,016.657 | 21,926,217,808 | 17,490.511 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L10) |
| peg small / parse | 8,474 | 13,113 | 543,335 | 21 | 59.608 | 40.800–133.996 | 29,281,528 | 32.103 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L11) |
| peg small / cbor | 8,474 | 13,113 | 543,335 | 21 | 55.367 | 34.552–97.238 | 54,697,880 | 25.474 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L12) |
| peg small / combined | 8,474 | 13,113 | 543,335 | 21 | 110.495 | 83.404–139.301 | 83,982,504 | 57.396 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L13) |
| peg medium / parse | 101,688 | 157,345 | 6,715,466 | 11 | 1,290.808 | 1,126.636–2,933.533 | 425,855,904 | 913.256 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L14) |
| peg medium / cbor | 101,688 | 157,345 | 6,715,466 | 11 | 1,315.339 | 843.435–5,972.704 | 683,195,112 | 567.532 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L15) |
| peg medium / combined | 101,688 | 157,345 | 6,715,466 | 11 | 2,205.837 | 1,315.314–4,908.383 | 1,111,055,984 | 1,311.870 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L16) |
| peg large / parse | 508,440 | 786,721 | 34,225,898 | 5 | 3,852.679 | 3,392.047–4,727.784 | 2,234,502,464 | 2,562.046 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L17) |
| peg large / cbor | 508,440 | 786,721 | 34,225,898 | 5 | 2,930.488 | 2,848.523–3,624.355 | 3,417,426,864 | 2,033.264 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L18) |
| peg large / combined | 508,440 | 786,721 | 34,225,898 | 5 | 4,677.089 | 4,452.996–4,778.062 | 5,653,832,280 | 3,230.690 | [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv#L19) |

## 詳細と再現

### RTS 統計（GC と最大常駐量）

`+RTS -s` で記録した代表ケースのヒープ統計では、両段とも GC 時間が総時間の半分以上を占めた。
`json large` の `parse`（1 回実行）では最大ヒープ常駐量 485,226,120 B、総メモリ使用量 945 MiB、GC 時間 1.873 s（elapsed 2.197 s）、Productivity 31.0%（elapsed 27.0%）であった。
`json large` の `combined`（1 回実行）では最大ヒープ常駐量 1,002,795,504 B、総メモリ使用量 2,684 MiB、GC 時間 6.207 s（elapsed 8.328 s）、Productivity 49.7%（elapsed 45.1%）であった。
`peg large` の `parse`（1 回実行）では最大ヒープ常駐量 447,861,400 B、総メモリ使用量 874 MiB、GC 時間 1.947 s（elapsed 2.764 s）、Productivity 31.2%（elapsed 26.5%）であった。
`peg large` の `combined`（1 回実行）では最大ヒープ常駐量 447,859,872 B、総メモリ使用量 1,040 MiB、GC 時間 3.504 s（elapsed 5.109 s）、Productivity 35.0%（elapsed 31.3%）であった。

### プロファイルの上位コスト中心

`medium` 条件（`reps=3`）の `-p` プロファイルにより、`cbor` 段と `parse` 段それぞれのボトルネック箇所が特定できた。

`json medium cbor`（総時間 2.84 s、総割り当て 3,024,844,688 B）の上位コスト中心は `Peg.Runtime.Cbor` に集中した。

| コスト中心 | モジュールと位置 | %time | %alloc |
| --- | --- | ---: | ---: |
| `headOf.initial` | `Peg.Runtime.Cbor`（`src/Peg/Runtime/Cbor.hs:78:5-54`） | 15.6 | 19.0 |
| `string` | `Peg.Runtime.Cbor`（`src/Peg/Runtime/Cbor.hs:(64,1)-(66,69)`） | 14.5 | 17.4 |
| `item.\`（`JObject`） | `Peg.Runtime.Cbor`（`src/Peg/Runtime/Cbor.hs:61:17-97`） | 11.3 | 10.8 |
| `item.\`（`JArray`） | `Peg.Runtime.Cbor`（`src/Peg/Runtime/Cbor.hs:60:16-69`） | 8.0 | 8.1 |
| `headOf` | `Peg.Runtime.Cbor`（`src/Peg/Runtime/Cbor.hs:(71,1)-(78,54)`） | 6.2 | 4.8 |
| `string.bytes` | `Peg.Runtime.Cbor`（`src/Peg/Runtime/Cbor.hs:65:7-29`） | 3.8 | 6.8 |
| `item.\.\`（`JObject` 内） | `Peg.Runtime.Cbor`（`src/Peg/Runtime/Cbor.hs:61:76-93`） | 3.5 | 5.0 |
| `item` | `Peg.Runtime.Cbor`（`src/Peg/Runtime/Cbor.hs:(52,1)-(61,97)`） | 3.4 | 0.0 |

`json medium parse`（総時間 2.34 s、総割り当て 1,272,530,960 B）と `peg medium parse`（総時間 5.80 s、総割り当て 2,564,433,760 B）では、`Peg.Runtime.Internal` のモナド結合子、ルール評価枠組み、メモ化が上位を占めた。

| ケース | コスト中心 | モジュールと位置 | %time | %alloc |
| --- | --- | --- | ---: | ---: |
| `json medium parse` | `>>=.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(419,7)-(421,32)`） | 8.0 | 2.1 |
| `json medium parse` | `evalBody.\.\.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:801:3-19`） | 6.0 | 0.0 |
| `json medium parse` | `>>=.\.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:420:19-31`） | 3.7 | 0.5 |
| `json medium parse` | `saveErrors` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(647,1)-(649,28)`） | 3.7 | 3.4 |
| `json medium parse` | `choice.\.\.go` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(636,7)-(641,46)`） | 3.4 | 0.0 |
| `json medium parse` | `memo.\.\.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:871:11-57`） | 2.9 | 11.4 |
| `peg medium parse` | `>>=.\.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:420:19-31`） | 13.9 | 0.7 |
| `peg medium parse` | `evalBody.\.\.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:801:3-19`） | 11.2 | 0.0 |
| `peg medium parse` | `>>=.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(419,7)-(421,32)`） | 9.5 | 3.3 |
| `peg medium parse` | `choice.\.\.go` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(636,7)-(641,46)`） | 3.4 | 0.0 |
| `peg medium parse` | `>>=` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:(417,3)-(421,32)`） | 3.1 | 5.5 |
| `peg medium parse` | `memo.\.\.\` | `Peg.Runtime.Internal`（`src/Peg/Runtime/Internal.hs:871:11-57`） | 2.0 | 12.0 |

`cbor` 段での高割り当ての理由は、`parseResultJson`（`src/Peg/Runtime/Json.hs:98-180`）が CST の全ノード、全トークン、全範囲に対して中間データ型 `Json`（`JObject` の連想リストや `JArray`、`JString`）を一度すべて構築しているためである。
さらに、`renderCbor`（`src/Peg/Runtime/Cbor.hs:44-78`）が `headOf` ごとに `Builder` を生成し、`string` ごとに `TE.encodeUtf8` で `ByteString` を割り当てている点も割り当てを増やしている。
加えて、`json` 文法はトークン粒度が細かく構文木要素数が大きいため、入力 861,683 B に対して `Json` 経由の CBOR 出力が 189,347,663 B（入力の約 220 倍）に膨らんでいる。

### 再現手順

`/tmp/peg-hs-bench` で以下を実行すると `bench.tsv` と同様の計測を再現できる。

```sh
cabal build peg-hs-bench --project-dir=/tmp/peg-hs-bench
cabal exec peg-hs-bench --project-dir=/tmp/peg-hs-bench -- bench
cabal exec peg-hs-bench --project-dir=/tmp/peg-hs-bench -- single json medium cbor 3 +RTS -p
```

## 限界

`bench.tsv` の計測は単一プロセス内のループで実施しており、OS の省電力制御やバックグラウンド負荷による外れ値（例として `peg medium cbor` の最小 843.435 ms に対する最大 5,972.704 ms）が含まれる。
また、`peg-hs-bench` のビルドオプションは `-O1` であり、`-O2` や非プロファイル版での最適化差は未計測である。
さらに、`single ... cbor 1` の RTS 統計ログ（`/tmp/peg-hs-bench/logs/rts-*-cbor.log`）には、前処理の `forceParse`（`Main.hs:176`）の割り当てと最大常駐量も含まれているため、`cbor` 段単独のピーク常駐量は `combined` との差分から間接的にしか読み取れない。
また、本計測の生成ログ原本（`rts-*.log` および `prof-*.prof`）は `/tmp/peg-hs-bench/logs/` に置かれており、永続化されていない。

## 参考文献

- [P1] 計測ハーネスソース: `/tmp/peg-hs-bench/app/Main.hs`（1–203 行）、2026-12-16 参照。
- [P2] 計測結果サマリー: [bench.tsv](2026-12-16-parse-cbor-baseline/bench.tsv)（`/tmp/peg-hs-bench/logs/bench.tsv` のコピー）、2026-12-16 参照。
- [P3] RTS 統計およびプロファイル: `/tmp/peg-hs-bench/logs/rts-*.log`、`/tmp/peg-hs-bench/logs/prof-*.prof`、2026-12-16 参照。
- [P4] CBOR エンコーダ実装: [Cbor.hs](../../packages/peg-runtime/src/Peg/Runtime/Cbor.hs#L43-L78)（コミット `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582`）、2026-12-16 参照。
- [P5] JSON 変換実装: [Json.hs](../../packages/peg-runtime/src/Peg/Runtime/Json.hs#L98-L180)（コミット `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582`）、2026-12-16 参照。
- [P6] エントリポイント実装: [Entry.hs](../../packages/peg-runtime/src/Peg/Runtime/Entry.hs#L39-L60)（コミット `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582`）、2026-12-16 参照。
- [P7] パーサーランタイム実装: [Internal.hs](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L399-L421) および [Internal.hs](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L793-L895)（コミット `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582`）、2026-12-16 参照。
