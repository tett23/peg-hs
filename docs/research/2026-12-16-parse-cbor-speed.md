# parse と CBOR 出力の高速化に関する調査（2026-12-16）

## 概要

`parseCborCst` による回復付き構文解析と CBOR 出力の高速化に向け、実装の一次資料、ベースライン計測結果、および関連する先行研究の書誌情報を照合した。
リポジトリ内ソースと実測プロファイルからは、CBOR 出力段での中間 `Json` 木構築と `Builder` および UTF-8 エンコードの繰り返し、さらに構文解析段でのモナド結合子、メモ表更新、`syntaxChildrenWithTokens` の位置計算が主なコスト源であることを確認した。
一方、本調査環境はネットワーク未アクセスであるため、7 件の論文と RFC（`[P1]`–`[P7]`）は書誌情報の確認にとどまり、本文（定理、アルゴリズム詳細、実験条件、RFC 規定文）の照合は未確認として切り分けた。

## 範囲と方法

調査対象は `peg-runtime`（コミット `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582`）の `Cbor.hs`、`Entry.hs`、`Json.hs`、`Syntax.hs`、`Internal.hs`、および同時期の計測記録 [2026-12-16-parse-cbor-baseline.md](../benchmarks/2026-12-16-parse-cbor-baseline.md) である。
補助資料としてメインワークツリーの先行調査 `docs/research/2026-12-13-golem-green-cst.md` も参照した。
文献調査の対象は、指示された Packrat 構文解析、PEG 構文解析機械、Pika 構文解析、CBOR 仕様の 7 件（`[P1]`–`[P7]`）とした。
本環境では外部ネットワークへのアクセス手段を用いない条件であったため、論文 PDF や RFC 本文の取得は行わず、書誌情報のみを記録した。

## 詳細

| 項目 | 確認した事実（一次資料に基づく） | 根拠 | 限界と未確認範囲 |
| --- | --- | --- | --- |
| CBOR 出力経路の中間データ構造 | `parseCborCst` は `parseResultJson` で CST 全要素を `Json` 値に変換したのち `renderCbor` で `ByteString` へ変換する。 | `Entry.hs:59-60`、`Json.hs:98-148`、`Cbor.hs:43-66` | 変換をバイパスして CST から直接 CBOR を書き出す場合の改善幅は未計測である。 |
| `Json` 構築と位置計算 | `syntaxJson` は `syntaxChildrenWithTokens` を走査しつつ `advance` で `Text` を文字単位に畳み込んで `Pos` を再計算する。 | `Json.hs:115-161` | green tree 直接走査で `SyntaxElement` 割り当てを抑えた前例は Golem 変換（`2026-12-13-golem-green-cst.md:5-6`）で確認済みだが、CBOR 出力への適用効果は未計測である。 |
| `renderCbor` の上位コスト | `json medium cbor` のプロファイルで `headOf.initial`（15.6% time / 19.0% alloc）、`string`（14.5% time / 17.4% alloc）、`item.\`（11.3% と 8.0%）が上位を占めた。 | `prof-json-medium-cbor.prof`、`Cbor.hs:51-78` | キー文字列（`"type"`, `"kind"` 等）の事前エンコードや直接バッファ書き込みの定数倍は未計測である。 |
| CBOR の符号化仕様 | `Cbor.hs` は整数と長さを最短形式（RFC 8949 Section 4.1 の Preferred Serialization）で出力し、マップのキー順は入力順のままとし RFC 8949 Section 4.2.1 のソートを行わないと明記している。 | `Cbor.hs:10-22` | `[P7]`（RFC 8949）本文の Section 4.1・4.2 との厳密な逐条照合は本文未取得のため未確認である。 |
| `parse` 段の上位コスト | `json medium parse` と `peg medium parse` のプロファイルで `>>=.\`、`>>=.\.\`、`evalBody.\.\.\`、`choice.\.\.go`、`saveErrors`、`memo.\.\.\` が時間・割り当ての上位を占めた。 | `prof-json-medium-parse.prof`、`prof-peg-medium-parse.prof`、`Internal.hs:403-421, 634-649, 793-895` | `P r s a` の CPS 化や非モナド化、エラー記録の軽量化による改善幅は未計測である。 |
| Packrat メモ化と空間削減（`[P1]`–`[P3]`） | `Internal.hs` は `IntMap` ベースの `memo`・`memoArg`・`suffixes` を持ち、全位置のメモ表を保持する。 | `Internal.hs:861-895, 1037-1054` | `[P1]`（Ford 2002）、`[P2]`（Mizushima et al. 2010）、`[P3]`（Kuramitsu 2015）はいずれも本文未取得のため、カット導入やスライディングウィンドウの適用条件と定数倍は未確認である。 |
| PEG 実行モデル（`[P4]`–`[P6]`） | 現在の実装は再帰下降コンビネータ `P r s a` に `ST` 参照のメモ表と左再帰成長ログを組み合わせる方式である。 | `Internal.hs:399-421, 793-895` | `[P4]`（Parsing Machine）、`[P5]`（限定バックトラック再帰下降）、`[P6]`（Pika parsing）はいずれも本文未取得のため、エラー回復との両立性や移行コストは未確認である。 |

## 再現と残る問い

本調査のソース照合はコミット `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582` の `packages/peg-runtime/src/Peg/Runtime/` 配下のファイルと、`/tmp/peg-hs-bench/logs/` のプロファイル出力を直接読むことで再現できる。
残る問いは次の 2 点である。

1. ネットワーク接続環境またはローカルに論文 PDF・RFC 文書を取得した上で、`[P1]`–`[P7]` の本文（特に `[P2]` のカット規則、`[P3]` のウィンドウ幅、`[P4]` の命令列、`[P7]` の Section 4.1・4.2）を読み、一次資料として検証すること。
2. ベースラインで最大のボトルネックである `cbor` 段（`parseResultJson` + `renderCbor`）について、green tree 直接走査による中間 `Json` 排除と固定キーの事前 CBOR バイト列化のプロトタイプを作り、A/B 計測を行うこと。

## 参考文献

- [P1] 一次資料・未取得。Bryan Ford, "Packrat Parsing: Simple, Powerful, Lazy, Linear Time", ACM SIGPLAN ICFP 2002, DOI: `10.1145/581478.581483`。ネットワーク未アクセス環境のため論文本文（PDF）未取得・未読、書誌情報のみ確認（2026-12-16）。
- [P2] 一次資料・未取得。Kota Mizushima, Atusi Maeda, Yoshinori Yamaguchi, "Packrat Parsers Can Handle Practical Grammars in Mostly Constant Space", ACM SIGPLAN PEPM 2010。ネットワーク未アクセス環境のため論文本文（PDF）未取得・未読、書誌情報のみ確認（2026-12-16）。
- [P3] 一次資料・未取得。Kimio Kuramitsu, "Packrat Parsing with Elastic Sliding Window", Journal of Information Processing, Vol. 23, No. 4, pp. 505-512, 2015, DOI: `10.2197/ipsjjip.23.505`。ネットワーク未アクセス環境のため論文本文（PDF）未取得・未読、書誌情報のみ確認（2026-12-16）。
- [P4] 一次資料・未取得。Sérgio Medeiros, Roberto Ierusalimschy, "A Parsing Machine for PEGs", ACM DLS 2008。ネットワーク未アクセス環境のため論文本文（PDF）未取得・未読、書誌情報のみ確認（2026-12-16）。
- [P5] 一次資料・未取得。Roman R. Redziejowski, "Parsing Expression Grammar as a Primitive Recursive-Descent Parser with Backtracking", Fundamenta Informaticae, Vol. 79, No. 3-4, pp. 513-524, 2007。ネットワーク未アクセス環境のため論文本文（PDF）未取得・未読、書誌情報のみ確認（2026-12-16）。
- [P6] 一次資料・未取得。Luke A. D. Hutchison, "Pika parsing: reformulating packrat parsing as a dynamic programming algorithm solves the left recursion and error recovery problems", `arXiv:2005.06444`, 2020。ネットワーク未アクセス環境のため論文本文（PDF）未取得・未読、書誌情報のみ確認（2026-12-16）。
- [P7] 一次資料・未取得。C. Bormann, P. Hoffman, "Concise Binary Object Representation (CBOR)", IETF RFC 8949, 2020（Section 4.1 Preferred Serialization, Section 4.2 Deterministic Encoding）。ネットワーク未アクセス環境のため RFC 本文未取得・未読、書誌情報のみ確認（2026-12-16）。
- [P8] 一次資料（リポジトリ内ソース）。[Cbor.hs](../../packages/peg-runtime/src/Peg/Runtime/Cbor.hs#L10-L78)、コミット `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582`、2026-12-16 参照。
- [P9] 一次資料（リポジトリ内ソース）。[Entry.hs](../../packages/peg-runtime/src/Peg/Runtime/Entry.hs#L39-L60)、コミット `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582`、2026-12-16 参照。
- [P10] 一次資料（リポジトリ内ソース）。[Json.hs](../../packages/peg-runtime/src/Peg/Runtime/Json.hs#L98-L180)、コミット `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582`、2026-12-16 参照。
- [P11] 一次資料（リポジトリ内ソース）。[Syntax.hs](../../packages/peg-runtime/src/Peg/Runtime/Syntax.hs#L1-L120) および [Syntax.hs](../../packages/peg-runtime/src/Peg/Runtime/Syntax.hs#L350-L388)、コミット `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582`、2026-12-16 参照。
- [P12] 一次資料（リポジトリ内ソース）。[Internal.hs](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L399-L421) および [Internal.hs](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L634-L895)、コミット `cd37a7cb4eae498d3a05cc8a9c91c4b210ad9582`、2026-12-16 参照。
- [P13] 一次資料（計測記録）。[2026-12-16-parse-cbor-baseline.md](../benchmarks/2026-12-16-parse-cbor-baseline.md) および `/tmp/peg-hs-bench/logs/prof-*.prof`、2026-12-16 参照。
- [P14] 一次資料（先行調査、メインワークツリー）。`/Users/tett23/repositories/src/github.com/tett23/peg-hs/docs/research/2026-12-13-golem-green-cst.md`（1–101 行）、2026-12-16 参照。
