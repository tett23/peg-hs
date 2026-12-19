# ADR 0155: mimoid の固定リビジョンを 1a5382d に更新する

Status: proposed

## 文脈

[ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md) は、`Peg.Runtime.Entry.parseCborCst` を `Peg.Runtime.Cbor.Direct.renderParseResultCbor` へ切り替え、`scripts/build-mimoid-parser.sh` が固定する `mimoid_rev` を `9acdc6e3acffe95de580e4581b06e29488116be8` に更新する提案である。
同 ADR は PR #259 で提案中としてすでにコミットされており、リポジトリの決まりによりコミット済み ADR の本文は変更できない。

その後、`mimoid` は `9acdc6e` 以降に 4 件の ADR 実装と 2 件の CI 更新を取り込み、`1a5382d5de3ea2524eae9316a2e36bf46745b841` まで進んだ。
PR #260 の調査記録 [2026-12-19-parse-rss-and-full-parity.md](https://github.com/tett23/peg-hs/blob/0fdbaf89fc8fb4bebab9162c2c347d8614c4bd83/docs/research/2026-12-19-parse-rss-and-full-parity.md) は、この `1a5382d` 上で `emet` 全 1,256 フィクスチャの直接 CBOR パリティ、既定 `%syntax` 7 文法のパリティ、GHC `-O2` との同一時刻比較、および `raw_is_thunk=0` を検証した。

したがって、本 ADR は [ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md) の本文を変更せずに、`mimoid_rev` の固定値だけを `9acdc6e3acffe95de580e4581b06e29488116be8` から `1a5382d5de3ea2524eae9316a2e36bf46745b841` へ更新する。
`Peg.Runtime.Entry` の `Direct.hs` への切り替えや、`Direct.hs` 除外の解除といった他の決定は、[ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md) のまま維持する。

## 調査した事項

ローカルの `mimoid` リポジトリと PR #260 の調査記録（`0fdbaf89fc8fb4bebab9162c2c347d8614c4bd83`）から確かめた事実は次のとおりである。

`mimoid` の `9acdc6e` から `1a5382d5de3ea2524eae9316a2e36bf46745b841` までに含まれる主な変更は次の 6 件である。

- `mimoid` [ADR 0136](https://github.com/tett23/mimoid/blob/main/docs/adr/0136-haskell-pattern-guards-pattern-synonyms-and-view-patterns.md)（PR #75、`d4b79a6`）: `PatternGuards`、`PatternSynonyms`、および `ViewPatterns` の対応。
- `mimoid` [ADR 0137](https://github.com/tett23/mimoid/blob/main/docs/adr/0137-system-directory-and-io-error-for-peg-grammar.md)（PR #74、`5461df6`）: `System.Directory` および `System.IO.Error` の対応。
- `mimoid` [ADR 0139](https://github.com/tett23/mimoid/blob/main/docs/adr/0139-peg-hs-pure-stdlib-symbols.md)（PR #79、`3602e64`）: `peg-hs` が参照する純粋標準ライブラリシンボルの追加。
- `mimoid` [ADR 0140](https://github.com/tett23/mimoid/blob/main/docs/adr/0140-standalone-native-host-dispatch-bs-io-and-lib-api.md)（PR #80、`9c65bcd`）: スタンドアロンネイティブのホストディスパッチ、`ByteString` I/O、および `BASE_LIBRARY` API。
- CI 更新 PR #78（`3626b13`、`fix/languages-ci-blockers`）: 各言語 CI ブロッカーの解消および分割実行。
- CI 更新 PR #81（`1a5382d`、`ci/nightly-libpeghs-inputs`）: `only_cache` による任意の `libpeghs` リビジョンの事前キャッシュ。

現行リポジトリ（`docs/proposal-adrs-0153-0154`、`e8c9fd9`）では、`scripts/build-mimoid-parser.sh:23` がまだ `6d3f431a37ad653933f78350bdb0db87dba81104` を保持しており、`scripts/test-entry-parity.sh:37` は `scripts/build-mimoid-parser.sh --mimoid-rev` を参照している。
そのため、`mimoid_rev` を変更する箇所は `scripts/build-mimoid-parser.sh:23` の 1 箇所のみである。
[ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md) では、`9acdc6e3acffe95de580e4581b06e29488116be8` を `scripts/build-mimoid-parser.sh:23`、不変条件 `I4` と `I5`、および受けいれ条件 `A2` と `A4` に記載している。

PR #260 の調査記録で採取された `mimoid` `1a5382d` の単発計測（`/usr/bin/time -l`、ウォームアップ無し、同一時間帯に GHC 9.10.3 `-O2` と比較、`peg-hs` `4ced2f0`、`emet` `ef2faa5` / 文法 `563af19`）の結果は次のとおりである。
表中の「除外」は `Peg/Runtime/Cbor/Direct.hs` をビルドから除外した構成を指す。

| 入力と経路 | エンジン | `instructions retired` | 対 GHC 比 | `cycles elapsed` | 対 GHC 比 | `ru_maxrss` (B) | 対 GHC 比 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `4 KB` `cbor`（除外） | GHC `-O2` | 434,681,394 | 1.0x | 187,786,835 | 1.0x | 47,824,896 | 1.0x |
| `4 KB` `cbor`（除外） | `mimoid` `1a5382d` | 18,257,692,963 | 42.0x | 5,304,718,567 | 28.2x | 470,843,392 | 9.8x |
| `4 KB` `direct` | GHC `-O2` | 362,526,656 | 1.0x | 162,539,158 | 1.0x | 47,923,200 | 1.0x |
| `4 KB` `direct` | `mimoid` `1a5382d` | 18,202,381,387 | 50.2x | 5,391,901,708 | 33.2x | 471,105,536 | 9.8x |
| `20 KB` `cbor`（除外） | GHC `-O2` | 1,683,859,641 | 1.0x | 416,344,507 | 1.0x | 69,386,240 | 1.0x |
| `20 KB` `cbor`（除外） | `mimoid` `1a5382d` | 72,499,094,496 | 43.1x | 17,176,324,822 | 41.3x | 734,658,560 | 10.6x |
| `20 KB` `direct` | GHC `-O2` | 1,133,069,713 | 1.0x | 281,471,052 | 1.0x | 80,658,432 | 1.0x |
| `20 KB` `direct` | `mimoid` `1a5382d` | 71,452,008,140 | 63.1x | 18,742,450,789 | 66.6x | 501,989,376 | 6.2x |

同じ `1a5382d` の `N=5` 中央値（ウォームアップ 1 回、ロードアベレージは `mimoid` 計測時 9.65 から 15.41、GHC 計測時 14.82 から 15.41）と 6 回連続 `ru_maxrss` は次のとおりである。

| 入力と経路 | エンジン | 中央値 (ms) | min..max (ms) | 6 回連続 `ru_maxrss` (B) |
| --- | --- | ---: | --- | ---: |
| `4 KB` `parse`（Direct バイナリ） | `mimoid` `1a5382d` | 1,854.480 | 1,755.258..2,247.328 | 471,269,376 |
| `4 KB` `cbor`（除外） | `mimoid` `1a5382d` | 2,082.785 | 1,983.805..4,097.769 | 472,825,856 |
| `4 KB` `cbor`（Direct バイナリ） | `mimoid` `1a5382d` | 2,285.647 | 2,210.063..2,293.094 | 473,088,000 |
| `4 KB` `direct` | `mimoid` `1a5382d` | 2,019.521 | 1,967.036..2,081.936 | 472,891,392 |
| `20 KB` `parse`（Direct バイナリ） | `mimoid` `1a5382d` | 12,149.174 | 11,222.693..29,025.632 | 2,429,665,280 |
| `20 KB` `cbor`（除外） | `mimoid` `1a5382d` | 7,098.515 | 6,443.066..9,163.347 | 738,885,632 |
| `20 KB` `cbor`（Direct バイナリ） | `mimoid` `1a5382d` | 8,982.869 | 7,218.566..10,156.701 | 739,082,240 |
| `20 KB` `direct` | `mimoid` `1a5382d` | 7,170.435 | 6,723.085..12,534.237 | 503,136,256 |
| `4 KB` `direct` | GHC `-O2` | 46.573 | 45.018..50.932 | 未個別採取 |
| `20 KB` `direct` | GHC `-O2` | 93.580 | 89.833..97.977 | 未個別採取 |

`1a5382d` の `ru_maxrss` を呼び出し回数別に見ると、無変更の `20 KB parse`（6 回連続）は 2,429,665,280 B（除外構成は 2,429,599,744 B）に達する。
この増加原因は [ADR 0156](0156-break-syntax-error-ctx-cycle-and-optimize-hot-runtime.md) が扱う `SyntaxError` と `Ctx` の参照循環であり、`1a5382d` に一時修正（`src_noctx`）を適用した計測では 1 回、2 回、6 回のいずれでも `final_heap_in_use=0` となり、`20 KB parse` の `ru_maxrss` は 1 回が 437,485,568 B、2 回が 440,778,752 B、6 回が 440,778,752 B（無変更比 -81.9%）に収まった。
なお、`1a5382d` の `bench_direct` では全実行で `raw_is_thunk=0` であった。

パリティ検証の結果、`1a5382d` は `emet` 全 1,256 フィクスチャおよび `peg-hs` 内のラベル付き 7 文法で完全一致した。

- `emet` 全 1,256 フィクスチャ（`peghs_parse_cbor_direct`）: 1,256 / 1,256 一致、不一致 0、タイムアウト 0、所要時間 121.622 s。終了コード内訳は `code=0` が 1,180 件、`code=1` が 76 件、`code=2` が 0 件、合計 CBOR 27,207,240 B。
- `emet` 代表 3 入力（`empty.txt`、`4 KB`、`20 KB`）: `Direct.hs` 除外と有効の双方で 6 / 6 一致。
- 既定 `%syntax` 14 文法: ラベル付き 7 文法（`DiscardSyntax`、`ExpectSyntax`、`Recover`、`RecoverInsert`、`RecoverLeft`、`RecoverVoidSyntax`、`UnitRepeatsSyntax`）の各 10 パース、合計 70 / 70 が `Direct.hs` 除外（`peghs_parse_cbor_cst`）と有効（`peghs_parse_cbor_direct`）の双方で完全一致。残る 7 文法はラベルを持たず `parseSyntaxRecover` を生成しないためスキップ。

一方、PR #260 の調査記録には次の限界が残っている。
`1a5382d` では `Direct.hs` 除外（`peghs_parse_cbor_cst`）での `emet` 全 1,256 件一括再実行は行っていない（`9acdc6e` では双方で全 1,256 件一致を確認済み）。
また、`mimoid` 側の `strict_fields` 欠落バグ（`languages/haskell/src/infer.rs:3563-3564` と `languages/haskell/src/lower.rs:1930-1934`）は `1a5382d` でも未修正である。

## 実装すること

### 1. scripts/build-mimoid-parser.sh の mimoid_rev 更新

`scripts/build-mimoid-parser.sh:23` の `mimoid_rev` を `1a5382d5de3ea2524eae9316a2e36bf46745b841` に設定する。
本 ADR は [ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md) と組み合わせた実装を前提とする。
[ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md) が定める `Peg.Runtime.Entry` の `Direct.hs` 切り替えおよび `Direct.hs` 除外解除を実装する際、またはその後続コミットで、`mimoid_rev` だけを `1a5382d5de3ea2524eae9316a2e36bf46745b841` に置き換える。

### 2. 先行 ADR との関係と文書の更新

本 ADR は [ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md) のうち `mimoid_rev` の値（`9acdc6e3acffe95de580e4581b06e29488116be8`）に関する部分だけを置き換える。
[ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md) の `I1`、`I2`、`I3`、および `Direct.hs` 除外解除の方針はそのまま有効であり、`I4` と `I5` は `mimoid` の固定リビジョンだけを本 ADR の `I1` と `I3` に置き換えて維持する。
コミット済みの [ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md) の本文は変更しない。
実装時には `docs/specifications.md` および `docs/roadmap.md` に記録された `mimoid` 固定リビジョンを `1a5382d5de3ea2524eae9316a2e36bf46745b841` に合わせる（`docs/specifications.ja.md` も同時に更新する）。

## 実装しないこと

- `Peg.Runtime.Entry.hs` の切り替え手順や `Direct.hs` 除外の解除手順は、[ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md) に委ね、本 ADR では再定義しない。
- `SyntaxError` と `Ctx` の参照循環解消および `Internal.hs` のホットパス最適化は [ADR 0156](0156-break-syntax-error-ctx-cycle-and-optimize-hot-runtime.md) で扱う。
- `mimoid` リポジトリ側の `strict_fields` 修正（`languages/haskell/src/infer.rs:3563-3564`、`languages/haskell/src/lower.rs:1930-1934`）および Perceus RC やサンク評価の高速化は本リポジトリの対象外である。
- `.github/workflows/ci.yml` の `mimoid-parser` ジョブにある `continue-on-error: true` は本 ADR では外さない。
- Rust アリーナコード生成バックエンドの実装は [ADR 0154](0154-arena-backed-c-or-rust-codegen.md) で扱う。

## 型とデータ構造

公開インタフェースおよび内部データ型の変更はない。

## 不変条件

- `I1`: `scripts/build-mimoid-parser.sh --mimoid-rev` は完全なコミットハッシュ `1a5382d5de3ea2524eae9316a2e36bf46745b841` を返し、`scripts/test-entry-parity.sh --mimoid` が参照する `mimoid` リビジョンもその値と一致する。
- `I2`: `mimoid` `1a5382d5de3ea2524eae9316a2e36bf46745b841`（`Peg/Runtime/Cbor/Direct.hs` を含む）でコンパイルした `peghs_parse_cbor_cst` の出力バイト列および終了コードは、`peg-hs parse --interpret --ignore-predicates --no-ast --format cbor`（不正 UTF-8 入力は `packages/peg-clib/test/expected/Boundary.tsv`）と完全に一致する。
- `I3`: `mimoid` `1a5382d5de3ea2524eae9316a2e36bf46745b841` でコンパイルした `peghs_parse_cbor_cst` の公開 FFI 戻り値は、検証入力で未強制サンクでない（`raw_is_thunk=0`）。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `scripts/build-mimoid-parser.sh --mimoid-rev` の実行 | `1a5382d5de3ea2524eae9316a2e36bf46745b841` を 1 行で出力し終了コード `0` | I1 |
| 空入力（0 B）と不正 UTF-8 境界入力（`Boundary/*`） | 終了コード `0` または `2`、出力バイト列が参照値と一致、`raw_is_thunk=0` | I2, I3 |
| 既定 `%syntax` のラベル付き 7 文法の入力群 | 70 / 70 件で終了コードと CBOR バイト列が完全一致、`raw_is_thunk=0` | I2, I3 |
| `Emet.hpeg` の代表入力（`4 KB`、`20 KB`）および全 1,256 フィクスチャ | 1,256 / 1,256 件で終了コード（`0`: 1,180、`1`: 76、`2`: 0）とバイト列が一致（代表入力では `raw_is_thunk=0`） | I2, I3 |

## 受けいれ条件

- `A1`: `scripts/build-mimoid-parser.sh --mimoid-rev` が `1a5382d5de3ea2524eae9316a2e36bf46745b841` を返す（`I1`）。
- `A2`: `mimoid` `1a5382d5de3ea2524eae9316a2e36bf46745b841` で `scripts/test-entry-parity.sh --mimoid` が通り、`Recover.hpeg`、`Emet.hpeg`（代表 3 入力）、および既定のラベル付き 7 文法で一致する（`I2`）。
- `A3`: `mimoid` `1a5382d5de3ea2524eae9316a2e36bf46745b841` で `scripts/test-mimoid-reproducible.sh` が通る。
- `A4`: `mimoid` `1a5382d5de3ea2524eae9316a2e36bf46745b841` でコンパイルした `peghs_parse_cbor_cst` の戻り値タグ検査で `raw_is_thunk=0` を確認し、CI の `mimoid-parser` ジョブ内の全ステップが成功する（`I3`）。
- `A5`: `docs/specifications.md`、`docs/specifications.ja.md`、および `docs/roadmap.md` の `mimoid` 固定リビジョン記載が最新になっている。

## テスト設計

- `ADR 0155 I1: build-mimoid-parser.sh pins mimoid revision 1a5382d`: `scripts/build-mimoid-parser.sh --mimoid-rev` の出力が `1a5382d5de3ea2524eae9316a2e36bf46745b841` と一致し、`scripts/test-entry-parity.sh` 内に別リビジョンの固定値がないことをシェル検査で確認する。
- `ADR 0155 I2: mimoid 1a5382d preserves CBOR parity across default grammars and Emet`: CI の `mimoid-parser` ジョブおよびローカルで `MIMOID_HS`（`1a5382d5de3ea2524eae9316a2e36bf46745b841` ビルド）を用いて `scripts/test-entry-parity.sh --mimoid` と `Emet.hpeg` パリティ検証を実行して確認する。
- `ADR 0155 I3: mimoid 1a5382d peghs_parse_cbor_cst returns raw_is_thunk=0`: C テストハーネスまたは `scripts/test-entry-parity.sh --mimoid` のタグ検査で、検証入力の戻り値が未強制サンクでないことを確認する。
- `A3` は `scripts/test-mimoid-reproducible.sh` の通過で確認する。
- `A4` は CI の `mimoid-parser` ジョブのログと終了状態で確認する（`continue-on-error: true` による見かけの成功は不可）。
- `A5` は実装 PR の差分と精読で確認する。

## トレードオフ

`mimoid_rev` を `9acdc6e` から `1a5382d` に更新することで、`PatternGuards`、`PatternSynonyms`、`ViewPatterns`、`System.Directory`、`System.IO.Error`、純粋標準ライブラリシンボル、スタンドアロンホストディスパッチ、および CI の安定化をまとめて取り込める。
また、`instructions retired` の対 GHC `-O2` 比は `4 KB` 除外 42.0 倍、`4 KB direct` 50.2 倍、`20 KB` 除外 43.1 倍、`20 KB direct` 63.1 倍であり、`9acdc6e`（42.1 倍、50.2 倍、42.8 倍、62.6 倍）からの性能退行は認められなかった。

一方で、`1a5382d` でも `mimoid` 側の `strict_fields` 欠落バグは未修正であり、GHC `-O2` との命令数差（42.0 倍から 63.1 倍）も解消されていない。
しかし、`mimoid_rev` の更新は [ADR 0153](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md) の本文を変更せず単一リビジョンのみに閉じるため、リスクは小さい。
残る RSS 増加問題と `peg-hs` ランタイム側の改善は [ADR 0156](0156-break-syntax-error-ctx-cycle-and-optimize-hot-runtime.md) で切り離して進める。

## 参考文献

- [ADR 0136: 生成したパーサーを mimoid でコンパイルする経路を置く](0136-compile-generated-parsers-with-mimoid.md)
- [ADR 0153: Peg.Runtime.Entry を直接 CBOR 符号化へ切り替え mimoid を 9acdc6e に更新する](0153-switch-entry-to-direct-cbor-and-bump-mimoid.md)
- [ADR 0154: STW GC を起こさないアリーナ方式の Rust コード生成バックエンドを追加する](0154-arena-backed-c-or-rust-codegen.md)
- [ADR 0156: SyntaxError と Ctx の参照循環を断ちランタイムのホットパスを最適化する](0156-break-syntax-error-ctx-cycle-and-optimize-hot-runtime.md)
- [2026-12-19 の調査記録（PR #260、`0fdbaf8`）](https://github.com/tett23/peg-hs/blob/0fdbaf89fc8fb4bebab9162c2c347d8614c4bd83/docs/research/2026-12-19-parse-rss-and-full-parity.md)
- `mimoid` `1a5382d5de3ea2524eae9316a2e36bf46745b841`（[ADR 0136](https://github.com/tett23/mimoid/blob/main/docs/adr/0136-haskell-pattern-guards-pattern-synonyms-and-view-patterns.md)、[ADR 0137](https://github.com/tett23/mimoid/blob/main/docs/adr/0137-system-directory-and-io-error-for-peg-grammar.md)、[ADR 0139](https://github.com/tett23/mimoid/blob/main/docs/adr/0139-peg-hs-pure-stdlib-symbols.md)、[ADR 0140](https://github.com/tett23/mimoid/blob/main/docs/adr/0140-standalone-native-host-dispatch-bs-io-and-lib-api.md)、PR #78、PR #81）
