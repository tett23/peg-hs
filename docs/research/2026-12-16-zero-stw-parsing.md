# peg-hs における Stop-The-World 停止を発生させない手段の調査

## 概要

本調査では、`peg-hs` のパースおよび CBOR 出力において、GHC の非移動型コレクタ（`--nonmoving-gc`）でも残る Gen 0 の Stop-The-World（STW）停止を完全に発生させない手段があるかを検証した。
結論として、通常の GHC Haskell ランタイム（RTS）上で任意のヒープ割り当てを行う限り、STW 停止を完全に 0 にするランタイムフラグは存在せず、実行中に STW を起こさない現実的な選択肢は三つに分かれる。

第一の選択肢は、短期的に有効な「割り当て削減と大きな nursery（`-A`）による単発処理中の Gen 0 回避」である。
`peg-hs-bench`（GHC 9.10.3）での実測では、`-A256m` または `-A512m` を与えることで `small combined` および `medium parse` において実行中の Gen 0 回数を 0 回に抑えられた（プロセス終了時 `hs_exit_` の最終 Gen 1 のみ 1 回発生）。
しかし、割り当てが nursery 上限を超える `medium combined`（1.03 GiB から 2.01 GiB）では Gen 0 が発火するため、[ADR 0144](../adr/0144-direct-cbor-encoding-from-green-tree.md) と [ADR 0145](../adr/0145-speed-up-packrat-parser-runtime.md) による割り当て削減を先行させる必要がある。

第二の選択肢は、GHC プロセス内でのオフヒープ化（`ForeignPtr` や `mallocBytes`）および Linear Haskell（`-XLinearTypes` と `linear-base`）の適用である。
`ByteArray#` は GHC ヒープ上のオブジェクトであり、`GHC.Compact` も `STRef` や pinned 配列を格納できないため単体では解決にならない。
一方、C ヒープへの完全オフヒープ化や線形型アリーナは技術的に可能だが、`Peg.Runtime.Internal`、`Peg.Runtime.Syntax`、生成コード、および Lean 4 形式検証モデルの全面書き換えを伴い、既存の Haskell ライブラリ群と互換性を失う。

第三の選択肢は、長期的かつ構造的な解決策である「STW GC を持たない実行系へのコード生成」である。
`peg-hs` にはすでに [ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md) で進めている `mimoid` 経路が存在し、`mimoid` は STW GC ではなく Perceus 参照カウントと `__mimoid_reset_heap` でメモリを管理する。
本調査では、`mimoid` 側の未実装部分（`ST`/`STRef` や標準ライブラリ）と、`peg-codegen`（現時点では Haskell 出力のみ）の拡張余地を確認した。

## 範囲と方法

本調査の対象は、`peg-hs` リポジトリ（`.worktrees/proposal-adrs`、コミット `9c9bfdd`）のランタイム（`packages/peg-runtime`）、コード生成器（`packages/peg-codegen`）、適合性テスト（`conformance/`）、関連 ADR（[ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md)、[ADR 0144](../adr/0144-direct-cbor-encoding-from-green-tree.md)、[ADR 0145](../adr/0145-speed-up-packrat-parser-runtime.md)、[ADR 0146](../adr/0146-reduce-stw-gc-pauses.md)）、GHC ソースツリー（コミット `9c726e1797`）、および `mimoid` リポジトリの仕様と ADR である。
また、`/tmp/peg-hs-bench` の非スレッド版バイナリ（GHC 9.10.3、`-O1 -rtsopts`）を用いて、小規模および中規模入力に対する `-A256m` と `-A512m` の `+RTS -s` 実測を行った。

本調査の対象外としたのは、`linear-base` を用いたプロトタイプ実装の作成、オフヒープ版メモ表のベンチマーク実装、および GHC 9.14.1 でのベンチマーク再ビルドである。
GHC RTS のソースコード読解はローカルの GHC リポジトリ（`9c726e1797`）で行い、`docs/users_guide/` が同チェックアウトに存在しなかった箇所と Linear Haskell の仕様は公開ウェブ資料で補った。

## 詳細

各調査観点について確認した事実と根拠、および限界を以下の表にまとめる。

| 調査項目 | 確認した事実 | 根拠 | 限界 |
| --- | --- | --- | --- |
| GHC RTS の STW 回避フラグの有無 | GHC RTS には GC や Capability 同期による STW を完全に無効化するフラグが存在しない。`GarbageCollect` はすべての Capability を停止した状態で実行される。 | `rts/sm/GC.c:278`、`rts/Schedule.c:1823,1902-1904`、`rts/RtsFlags.c` [P1] | 確認した GHC ソースは `9c726e1797` であり、実測バイナリは GHC 9.10.3 でビルドされている。 |
| `--nonmoving-gc` における STW 残存 | `--nonmoving-gc` は最古世代のみを並行マークスイープする方式であり、各 GC サイクルの準備段階（Gen 0 退避）、スナップショット更新、ルート収集、最終同期では STW が発生する。 | `rts/sm/NonMoving.c:136-165` [P1]、GHC User's Guide [P2] | 並行フェーズの細部（`NonMovingMark.c`）は未読。 |
| プロセス終了時の強制 GC | `hs_exit_` は終了処理の `exitScheduler` 内で `scheduleDoGC` を呼び出し、主要な実行中に GC が 0 回でも終了時に Gen 1 を 1 回実行する。 | `rts/RtsStartup.c:452,485`、`rts/Schedule.c:2796` [P1]、実測ログ [P6] | ライブラリ常駐実行（`hs_exit` を呼ばない場合）の計測は未実施。 |
| `-A` 拡大による実行中 Gen 0 = 0 回 | `json small combined`（210 MB 割り当て）と `peg small combined`（87.6 MB 割り当て）は `-A256m` で、また `json medium parse`（281 MB）と `peg medium parse`（427 MB）は `-A512m` で、実行中の Gen 0 が 0 回となった。 | `/tmp/peg-hs-bench` 実測（`-A256m`, `-A512m`） [P6] | 割り当てが 1.03 GiB から 2.01 GiB に達する `medium combined` では `-A512m` でも Gen 0 が発火した。 |
| `ByteArray#` と `GHC.Compact` の限界 | `ByteArray#` は GHC ヒープ上のオブジェクトであり、`LARGE_OBJECT_THRESHOLD` 以上でも `g0->large_objects` に計上されて GC 契機になる。`GHC.Compact` は `STRef` や pinned 配列を受け付けない。 | `rts/sm/Storage.c:1113-1148`、`rts/sm/ShouldCompact.h:18` [P1]、既存調査 [P4] | GHC 9.14.1 での `GHC.Compact` 再試験は未実施。 |
| GHC 内での完全オフヒープ・アリーナ | `ForeignPtr` や `mallocBytes` で C ヒープへメモ表と CST を逃がすことは可能だが、Haskell 側のモナドクロージャや `Text` 等を 1 つでも作れば Gen 0 割り当てが生じる。さらに `Peg.Runtime.Internal`、`Peg.Runtime.Syntax`、および Lean 抽出器への影響が大きい。 | `packages/peg-runtime/src/Peg/Runtime/Internal.hs:399,758,990`、`Syntax.hs:124-137`、`verification/ExtractRuntimeCore.hs` [P4] | オフヒープ実装の具体的な工数や速度の見積りは未実施。 |
| Linear Haskell (`-XLinearTypes`, `linear-base`) | `-XLinearTypes` は関数の引数使用回数を 1 回に制限する型システムであり、GHC GC を無効化する機構ではない。`linear-base` の線形アリーナや可変配列は CPS コールバックで安全な手動解放を行えるが、標準 `Prelude` や `text` 等と互換性がない。 | Bernardy et al. (POPL 2018) [P3]、`linear-base` 資料 [S1] | `linear-base` を用いたパーサモナドの試作は未実施。 |
| `mimoid` による STW レス実行 | `mimoid` は Perceus 参照カウント（`dup`、`drop`、`drop_reuse`）と `__mimoid_reset_heap` を採用し、STW GC を持たない。`peg-hs` は [ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md) で `mimoid-hs` 経路を策定済みだが、`ST`/`STRef` や標準ライブラリの実装が未完了である。 | `mimoid/docs/specifications.md:62,118`、`mimoid/docs/adr/0048-0050` [P5]、`scripts/build-mimoid-parser.sh` [P4] | `mimoid` 経路でのベンチマーク実測は未コンパイルのため未実施。 |
| `peg-codegen` と `conformance/` の現状 | `peg-codegen`（`Peg.Codegen`）は Haskell モジュール生成のみを担当する。`conformance/rust/` 等は他言語を生成する出力先ではなく、`peg-hs` インタプリタの構文網羅性を検証するためのテスト入力群である。 | `packages/peg-codegen/src/Peg/Codegen.hs:4-47`、`conformance/rust/README.md:1-15` [P4] | C または Rust バックエンドの新規設計は対象外。 |

### GHC ランタイムの構造的限界

GHC RTS では、すべてのミューテータが共通の世代別ヒープ上で動作するため、コレクション実行時に整合性を保つ仕組みとして全 Capability の停止が組み込まれている。
`GarbageCollect` の事前条件として「すべての Capability のロックを保持すること」が明記されており、`scheduleDoGC` 内で `waitForGcThreads` を経て全スレッドの到達を待ってからコレクションを開始する（`rts/sm/GC.c:278`、`rts/Schedule.c:1823,1902` [P1]）。
そのため、`--nonmoving-gc` を指定して最古世代（Gen 1）のマークとスイープを並行化しても、準備段階の Gen 0 マイナー GC、ルート収集、最終同期のそれぞれで STW が発生する（`rts/sm/NonMoving.c:136-165` [P1]）。

さらに、大きな `-A` オプションによって nursery サイズを 1 リクエストの総割り当て量より大きくすれば、その処理の実行中に Gen 0 を発火させないことは可能である。
ただし、この回避策には二つの構造的な限界がある。
第一に、プロセスが処理を終了して `hs_exit_` を呼ぶと、`exitScheduler` が終了時の強制メジャー GC を 1 回実行する（`rts/RtsStartup.c:485`、`rts/Schedule.c:2796` [P1]）。
第二に、常駐プロセス（LSP サーバーなど）で複数リクエストを処理し続ける場合、いずれ累積割り当て量が `-A` に達して巨大な nursery 全体の STW マイナー GC が発生し、同時にプロセスの RSS も `-A` 分だけ膨張する。

### GHC 内でのオフヒープ技術と Linear Haskell

GHC 内で GC 対象からデータを逃がす手段として、`ByteArray#`、`GHC.Compact`、`ForeignPtr` / `mallocBytes`、および Linear Haskell が考えられる。
まず、`ByteArray#`（unpinned / pinned を含む）は GHC ヒープ上に確保されるプリミティブ配列であり、サイズが `LARGE_OBJECT_THRESHOLD` を超えても `g0->large_objects` に登録されてマイナー GC の契機となる（`rts/sm/Storage.c:1113-1148` [P1]）。
また、`GHC.Compact` は不変データを GC 走査から外す機能だが、GHC RTS 側で `SHOULDCOMPACT_PINNED` 等の制約により `STRef`（可変セル）や pinned な `ByteString` を格納できず（`rts/sm/ShouldCompact.h:18` [P1]、既存調査 [P4]）、構築途中のヒープ割り当て自体をなくすこともできない。

次に、`Foreign.Marshal.Alloc.mallocBytes` や `ForeignPtr` を用いて C ヒープ上に独自のアリーナを構築し、メモ表や `GreenNode` をオフヒープに配置する方式を検討した。
この方式ではデータ本体を GC 対象から外せるが、Haskell の関数呼び出しやモナド結合（`P r s a` のクロージャ、`Text` 値、エラーリスト）が 1 バイトでも GHC ヒープを割り当てれば Gen 0 の対象になり続ける。
加えて、`peg-runtime` の公開データ型（`Syntax.hs:124-173`）や `ExtractRuntimeCore.hs` の Lean 4 抽出辞書を全面的に変更する必要があり、既存資産への影響が極めて大きい。

最後に、Linear Haskell（`-XLinearTypes` および `linear-base`）は、関数の引数に多重度 1（`%1`）を強制することで、GC に頼らずに可変バッファや外部リソースをスコープ末尾で確実に解放できる（Bernardy et al., POPL 2018 [P3]、`linear-base` [S1]）。
しかし、`-XLinearTypes` 自体は GHC のヒープ割り当て機構や GC を止める機能ではなく、通常の Haskell データ型やクロージャは依然として GHC ヒープに作られる。
さらに、`linear-base` の線形データ構造をパーサ全体へ導入すると、標準の `Prelude`、`text`、`bytestring`、`containers`、および現行の `peg-codegen` が生成するモナドコードと互換性が失われる。

### GC レス実行系へのコード生成と現実的ロードマップ

真に「STW ゼロ」を達成するには、STW GC を持つ GHC RTS の外へパーサの実行環境を移す必要がある。
リポジトリ内の `conformance/rust/` や `conformance/ocaml/` 等は、他言語のパーサを生成するバックエンドではなく、`peg-hs` インタプリタが各言語の構文を正しく解析できるかを確認するための適合性テスト資産である（`conformance/rust/README.md:1-15` [P4]）。
また、現在の `peg-codegen`（`Peg.Codegen`）は Haskell モジュールのみを生成する設計になっている（`packages/peg-codegen/src/Peg/Codegen.hs:4-47` [P4]）。

一方で、`peg-hs` にはすでに [ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md) で規定された `mimoid` コンパイル経路が存在する。
`mimoid` は STW 型のトレーシング GC を持たず、Perceus 方式の参照カウント（`dup`、`drop`、`drop_reuse`、`alloc_reuse`）と、組み込み用途向けのヒープ一括リセット（`__mimoid_reset_heap`）によってメモリを管理する（`mimoid/docs/specifications.md:62,118` [P5]）。
したがって、`mimoid-hs` が `peg-runtime` の `ST`/`STRef` と `containers`/`text`/`bytestring` 相当の機能をコンパイルできるようになれば（`mimoid` [ADR 0048](https://github.com/tett23/mimoid/blob/main/docs/adr/0048-haskell-syntax-for-peg-hs-generated-parsers.md)、[ADR 0049](https://github.com/tett23/mimoid/blob/main/docs/adr/0049-haskell-base-library-for-peg-runtime.md)、[ADR 0050](https://github.com/tett23/mimoid/blob/main/docs/adr/0050-call-haskell-functions-from-a-host-with-byte-strings.md) [P5]）、GHC RTS を一切リンクせずにネイティブおよび Wasm で STW ゼロのパーサを実行できる。

現実的なロードマップは、短期と長期の二段階に分かれる。
短期では、[ADR 0144](../adr/0144-direct-cbor-encoding-from-green-tree.md)（Green tree からの直接 CBOR 符号化による割り当て 1/4 以下削減）と [ADR 0145](../adr/0145-speed-up-packrat-parser-runtime.md)（CPS 化とチャンク配列メモ表による割り当て 50% 以上削減）を実装したうえで、ワンショット実行やプロセス分離ワーカーに対して十分な `-A` を設定し、実行中の Gen 0 = 0 回を狙う。
長期では、`mimoid` 経路（[ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md)）の完成、あるいは `peg-codegen` への C/Rust アリーナバックエンド追加によって、GHC RTS への依存そのものを解消する。

## 再現と残る問い

`-A` 拡大により実行中の Gen 0 を 0 回に抑えられるかを検証するため、`/tmp/peg-hs-bench` の非スレッド版バイナリ（GHC 9.10.3、`-O1 -rtsopts`）を macOS arm64（Apple M1 Max、64 GiB RAM）上で実行した。
以下に実測コマンドと `+RTS -s` の観察結果を示す。

```sh
BIN=/tmp/peg-hs-bench/dist/build/aarch64-osx/ghc-9.10.3/peg-hs-bench-0.1.0.0/x/peg-hs-bench/build/peg-hs-bench/peg-hs-bench
"$BIN" single json small combined 1 +RTS -A1m -s
"$BIN" single json small combined 1 +RTS -A256m -s
"$BIN" single peg small combined 1 +RTS -A1m -s
"$BIN" single peg small combined 1 +RTS -A256m -s
"$BIN" single json medium parse 1 +RTS -A512m -s
"$BIN" single peg medium parse 1 +RTS -A512m -s
"$BIN" single json medium combined 1 +RTS -A256m -s
"$BIN" single peg medium combined 1 +RTS -A512m -s
```

| ケース | RTS オプション | 総割り当て (Bytes) | コピー量 (Bytes) | Gen 0 回数 | Gen 1 回数 | Productivity (user / elapsed) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `json small combined` | `-A1m` | 210,143,792 | 145,314,240 | 186 | 15 | 40.6% / 34.8% |
| `json small combined` | `-A256m` | 210,079,080 | 3,856 | 0 | 1 | 72.2% / 90.6% |
| `peg small combined` | `-A1m` | 87,683,488 | 43,254,520 | 74 | 10 | 47.5% / 55.7% |
| `peg small combined` | `-A256m` | 87,637,576 | 3,856 | 0 | 1 | 57.1% / 73.9% |
| `json medium parse` | `-A512m` | 281,240,728 | 3,856 | 0 | 1 | 68.9% / 81.5% |
| `peg medium parse` | `-A512m` | 426,839,520 | 3,856 | 0 | 1 | 82.2% / 93.4% |
| `json medium combined` | `-A256m` | 2,155,685,480 | 221,445,536 | 6 | 2 | 69.2% / 72.5% |
| `peg medium combined` | `-A512m` | 1,110,064,416 | 34,675,600 | 1 | 1 | 84.2% / 87.7% |

`Gen 0 = 0` となった 4 ケースでは、いずれもコピー量が `3,856 bytes` のみであり、`Gen 1 = 1` はプロセス終了時の `hs_exit_` による 1 回だけであった。
一方で、`medium combined` のように総割り当てが 1 GiB を超える場合は `-A512m` でも Gen 0 が発火した。

残る問いとして、[ADR 0144](../adr/0144-direct-cbor-encoding-from-green-tree.md) と [ADR 0145](../adr/0145-speed-up-packrat-parser-runtime.md) の実装後に `medium combined` が `-A512m` 以下で `Gen 0 = 0` に収まるかの再計測、および `mimoid` 経路（[ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md)）がコンパイル可能になった段階での Perceus 実行時スループット計測が挙げられる。

## 参考文献

- [P1] 一次資料。GHC Team, GHC Runtime System ソースコード（`rts/sm/GC.c`, `rts/sm/NonMoving.c`, `rts/sm/Storage.c`, `rts/sm/ShouldCompact.h`, `rts/Schedule.c`, `rts/RtsStartup.c`, `rts/RtsFlags.c`）、ローカルリポジトリ `/Users/tett23/repositories/src/github.com/ghc/ghc`（コミット `9c726e1797`、参照日: 2026-12-16）。
- [P2] 一次資料。GHC Team, "GHC User's Guide: Runtime system (RTS) options (`--nonmoving-gc`)", https://downloads.haskell.org/ghc/latest/docs/users_guide/runtime_control.html （ローカル GHC チェックアウトに `docs/users_guide/` が含まれていなかったため検索経由で概要照合、参照日: 2026-12-16）。
- [P3] 一次資料。Jean-Philippe Bernardy, Mathieu Boespflug, Ryan R. Newton, Simon Peyton Jones, Arnaud Spiwack, "Linear Haskell: Practical Linearity in a Higher-Order Polymorphic Language", ACM SIGPLAN Symposium on Principles of Programming Languages (POPL 2018), 2018（論文要約の検索経由で参照、本文 PDF はオフライン環境のため未取得、参照日: 2026-12-16）。
- [P4] リポジトリ一次資料。`peg-hs`（コミット `9c9bfdd`）の `packages/peg-runtime/src/Peg/Runtime/Internal.hs`, `packages/peg-runtime/src/Peg/Runtime/Syntax.hs`, `packages/peg-codegen/src/Peg/Codegen.hs`, `verification/ExtractRuntimeCore.hs`, `conformance/rust/README.md`, `scripts/build-mimoid-parser.sh`, `docs/research/2026-12-16-stop-the-world-gc.md`（参照日: 2026-12-16）。
- [P5] リポジトリ一次資料。`mimoid`（`/Users/tett23/repositories/src/github.com/tett23/mimoid`）の `docs/specifications.md`, `docs/adr/0048-haskell-syntax-for-peg-hs-generated-parsers.md`, `docs/adr/0049-haskell-base-library-for-peg-runtime.md`, `docs/adr/0050-call-haskell-functions-from-a-host-with-byte-strings.md`（参照日: 2026-12-16）。
- [P6] 実測データ（一次資料）。`/tmp/peg-hs-bench/dist/build/aarch64-osx/ghc-9.10.3/peg-hs-bench-0.1.0.0/x/peg-hs-bench/build/peg-hs-bench/peg-hs-bench` による `+RTS -s` 出力（計測日: 2026-12-16）。
- [S1] 二次情報。Tweag `linear-base` ドキュメントおよび解説（`Data.Array.Mutable.Linear` 等による CPS 線形スコープ割り当ての概要、参照日: 2026-12-16）。
