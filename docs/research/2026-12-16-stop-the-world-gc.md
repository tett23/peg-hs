# peg-hs のパースと CBOR 出力における GC 回数および Stop-The-World 停止の削減調査

## 概要

本調査では、`peg-hs` の大規模入力に対するパースおよび CBOR 出力で、GHC ランタイムシステム（RTS）のオプション、コード上のデータ構造変更、および非移動型コレクタ（`--nonmoving-gc` / `-xn`）によって GC 回数と Stop-The-World（STW）停止時間をどこまで削減できるかを検証した。
既定の RTS 設定（`-A1m`, `rts_v`）では、実行時間の 50.7% から 73.1% が GC に費やされ、Gen 1（メジャー GC）の最大停止時間は `json-large-cbor` で 0.733s（負荷時 `rts_thr` で 8.985s）、`peg-large-cbor` で 0.724s（同 14.969s）に達した。

実測の結果、RTS の nursery サイズ拡大（`-A64m`）により Gen 0 回数は 93.9% から 94.6% 減少し、Gen 1 回数も 37.5% から 56.3% 減少することが分かった。
さらに、スレッド有効ランタイム（`-threaded`）で `--nonmoving-gc` を有効にすると、Gen 1 の最大停止時間は 94.7% から 98.0% 短縮され（0.185s から 0.309s）、LSP などの対話的応答に効く長い STW スパイクを抑えられることを確認した。
一方で、Gen 0（マイナー GC）は依然として STW であり、`-A64m` と `--nonmoving-gc` を併用すると 1 回あたりの Gen 0 停止時間が延びる点と、大量割り当てを行う CBOR 出力では総経過時間および最大 RSS が増加する点が残る制約として判明した。

なお、GHC の非移動型コレクタおよび並行 GC に関する学術論文（[P1], [P2]）の本文は本調査では取得できていないため、その設計原理の細部は未確認とし、GHC 9.10.3 の実機計測とリポジトリ内ソースの検証結果に基づいて結論をまとめた。

## 範囲と方法

調査対象はリポジトリ `peg-hs`（コミット `cd37a7c`）のランタイム（`peg-runtime`）、CLI（`peg-cli`）、LSP（`peg-lsp`）、C ライブラリ（`peg-clib`）、および WebAssembly ターゲット（`peg-wasm`）である。
ベンチマークには `/tmp/peg-hs-bench` の `peg-hs-bench`（GHC 9.10.3、`-O1 -rtsopts`）を使用し、非スレッド版（`rts_v`）とスレッド版（`rts_thr`、`-threaded -rtsopts`）の両方をビルドして `single <json|peg> large <parse|cbor> 1` を `+RTS -s` および `/usr/bin/time -l` で計測した。

対象外とした範囲は、無負荷状態での複数回反復による中央値計測、プロファイラ（`-p` / `-hc`）を用いた個別ヒープ割り当て元の再分離、および GHC ソースコード（`rts/sm/NonMoving.c`）の直接読解である。

## 詳細

| 主張または比較項目 | 確認した事実 | 根拠 | 限界 |
| --- | --- | --- | --- |
| 既定 RTS (`rts_v`) での GC 負荷 | `json-large-cbor` で Gen 0 が 5,137 回、Gen 1 が 16 回発生し、GC 時間は 5.474s / 10.799s（50.7%）。`peg-large-cbor` では Gen 0 が 1,285 回、Gen 1 が 16 回で 5.850s / 8.435s（69.4%）。 | `/tmp/peg-hs-bench/logs/rts-*.log` | 単発計測の結果であり、分散は未測定。 |
| nursery 拡大 (`-A64m`, `-A128m`) による GC 回数削減 | `-A64m` で Gen 0 回数は 93.9% から 94.6% 減少（`json-large-cbor` 5,137→313、`peg-large-cbor` 1,285→75、`json-large-parse` 672→36、`peg-large-parse` 488→27）。`-A128m` でさらに約半減。 | `/tmp/peg-hs-bench/logs/gc-rts-matrix.tsv` | ピーク RSS は `-A128m` で最大 3,027 MB まで増加する。 |
| 初期ヒープ指定 (`-H256m`, `-H512m`) とチャンク (`-n4m`)、compacting (`-c`) | `-H512m` は割り当てが小さい `parse` で Gen 0 を減らすが、22 GB 割り当てる `json-large-cbor` では 5,137→4,450 回に留まる。単一スレッド `rts_v` では `-n4m` は回数を変えない。`-c` はコピー量と RSS を減らすが Gen 1 時間が 5 倍から 9 倍に悪化する。 | `/tmp/peg-hs-bench/logs/gc-rts-matrix.tsv` | `-A64m` と `-H512m` の併用は最小回数になるが、高負荷環境下の時間計測である。 |
| `--nonmoving-gc` (`-xn`) による Gen 1 STW 短縮 | `-N1 --nonmoving-gc` により Gen 1 最大停止が 94.7% から 98.0% 減少（`json-large-parse` 3.687s→0.192s、`json-large-cbor` 8.985s→0.185s、`peg-large-parse` 4.140s→0.220s、`peg-large-cbor` 14.969s→0.309s）。 | `/tmp/peg-hs-bench/logs/gc-nonmoving-matrix.tsv` | 測定時ロードアベレージ 59 から 100 の高負荷下であり、絶対時間は無負荷時より長い。 |
| `--nonmoving-gc` と `-A64m` 併用およびスループット代償 | Gen 0 は依然 STW であり、`-A64m` 併用で Gen 0 平均停止が延びる（`json-large-cbor` で 0.017s→0.403s）。また `cbor` 系では書き込みバリア等のため総時間と最大 RSS（`json-large-cbor` で 2,155 MB→3,384 MB）が増加した。 | `/tmp/peg-hs-bench/logs/gc-nonmoving-matrix.tsv`, [P3] | 並列実行（`-N2`）の最適チャンク調整は未検証。 |
| ターゲット別の `--nonmoving-gc` 制約と既存 RTS 設定 | `peg-cli`（`packages/peg-cli/peg-cli.cabal:62`）と `peg-clib`（`packages/peg-clib/cbits/peghs.c:26`）は `-A64m` を設定済み。`peg-clib` は `-threaded` 済みだが、`peg-cli` は非 `-threaded` のため現状不可。`peg-wasm` は `wasm32-wasi` 単一スレッドのため不可。GHC 9.10.3 では `-G1` および `-c` との併用がエラーとなる。 | `packages/peg-cli/peg-cli.cabal:62`, `packages/peg-clib/cbits/peghs.c:22-28`, `scripts/build-peghs.sh:58`, `wasm/peg-wasm.cabal:50-70` | `peg-cli` に `-threaded` を入れた場合の起動時・定常時のオーバーヘッドは未実測。 |
| `GHC.Compact` (`ghc-compact`) の適用可能性 | GHC 9.10.3 上で `Text`（unpinned `ByteArray#`）は `compact` が成功するが、`ByteString`（pinned）と `IORef`/`STRef`（mutable）は失敗した。よって `STRef` を含むメモ表には使えず、不変 CST（`GreenNode`）でもワンショット実行ではコピーが増える。 | `/tmp/peg-hs-bench/logs/test_compact.hs`, `packages/peg-runtime/src/Peg/Runtime/Internal.hs:761`, `packages/peg-runtime/src/Peg/Runtime/Syntax.hs:124-173` | LSP で長寿命 CST を複数保持する場合の削減効果は未実測。 |
| `IntMap` から `MutableArray` / `PrimArray` への移行 | `Table s a` の `IntMap (Entry a)` はノード割り当てとメジャー GC 走査の主因である。unboxed な `PrimArray` へはオフセット等のスカラー値のみ移行でき、`Res a` や `Failure` 用の boxed 配列と分離する必要がある。 | `packages/peg-runtime/src/Peg/Runtime/Internal.hs:758-761, 873, 960`, `docs/research/2026-12-13-golem-recovering-parser.md:191` | undo ログ機構と Lean 4 形式検証モデルの更新コストは未見積り。 |

## 再現と残る問い

実行環境は macOS Darwin 27.0.0（Apple M1 Max、64 GiB RAM）、コンパイラは GHC 9.10.3 である。
すべての実測コマンドと生ログは `/tmp/peg-hs-bench/logs/` に保存されている。

```sh
# 1. rts_v による RTS オプション比較
BIN=/tmp/peg-hs-bench/dist/build/aarch64-osx/ghc-9.10.3/peg-hs-bench-0.1.0.0/x/peg-hs-bench/build/peg-hs-bench/peg-hs-bench
/usr/bin/time -l "$BIN" single json large cbor 1 +RTS -A64m -s/tmp/peg-hs-bench/logs/repro-rts.log

# 2. rts_thr による --nonmoving-gc 比較
BIN_THR=/tmp/peg-hs-bench/dist-thr/build/aarch64-osx/ghc-9.10.3/peg-hs-bench-0.1.0.0/x/peg-hs-bench/build/peg-hs-bench/peg-hs-bench
/usr/bin/time -l "$BIN_THR" single peg large cbor 1 +RTS -N1 --nonmoving-gc -s/tmp/peg-hs-bench/logs/repro-nm.log
```

残る問いとして、無負荷環境下における `peg-hs lsp` の対話的レイテンシ（`didChange` 中央値および p99 停止時間）に対する `-threaded --nonmoving-gc` と `-A` サイズの組み合わせ（例: `-A8m` や `-A16m` と `-A64m` の比較）の実測が必要である。
また、論文 [P1] と [P2] の一次資料の取得および `NonMoving.c` のセグメント解放条件の確認は今後の課題として残る。

## 参考文献

- [P1] 一次資料・未取得。Ben Gamari, Laura Dietz, "Alligator Collector: A Latency-Optimized Garbage Collector for Functional Programming Languages", ACM SIGPLAN International Symposium on Memory Management (ISMM '20), 2020。オフライン環境かつ ACM DL へのアクセスを行っていないため本文未取得（参照日: 2026-12-16）。
- [P2] 一次資料・未取得。Katsuhiro Ueno, Atsushi Ohori, "A Fully Concurrent Garbage Collector for Functional Programs on Multicore Processors", ACM SIGPLAN International Conference on Functional Programming (ICFP '16), 2016。同上の理由により本文未取得（参照日: 2026-12-16）。
- [P3] 一次資料。GHC Team, "GHC User's Guide: RTS options to control the garbage collector (`--nonmoving-gc` / `-xn`, `-A`, `-H`, `-c`, `-n`)"、GHC 9.10.3 実行時ヘルプおよび実機挙動（`-G1`/`-c` との排他エラー）で検証（参照日: 2026-12-16）。
- [P4] 実測データ（一次資料）。`/tmp/peg-hs-bench/logs/rts-*.log`, `/tmp/peg-hs-bench/logs/gc-rts-matrix.tsv`, `/tmp/peg-hs-bench/logs/gc-nonmoving-matrix.tsv`, `/tmp/peg-hs-bench/logs/test_compact.hs`（計測日: 2026-12-16）。
- [P5] リポジトリ一次資料。`packages/peg-cli/peg-cli.cabal`, `packages/peg-lsp/peg-lsp.cabal`, `packages/peg-clib/peg-clib.cabal`, `packages/peg-clib/cbits/peghs.c`, `scripts/build-peghs.sh`, `wasm/peg-wasm.cabal`, `packages/peg-runtime/src/Peg/Runtime/Internal.hs`, `packages/peg-runtime/src/Peg/Runtime/Syntax.hs`（コミット `cd37a7c`、参照日: 2026-12-16）。
