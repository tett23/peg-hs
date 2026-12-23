# ADR 0146: 非移動型コレクタと割り当て領域設定で Stop-The-World GC 停止を抑える

Status: superseded [{"part":"`libpeghs`（`peg-clib`）での `--nonmoving-gc` 既定有効化","by":["docs/adr/0158-default-libpeghs-to-the-copying-gc.md"],"kind":"replace"},{"part":"I3 と A3","by":["docs/adr/0158-default-libpeghs-to-the-copying-gc.md"],"kind":"replace"}]

## 文脈

`peg-hs` の大規模入力に対するパースと CBOR 出力では、GHC ランタイムシステム（RTS）の世代別コピー GC が実行時間の 50.7% から 73.1% を占めている。
すでに `peg-cli`（[ADR 0070](0070-faster-checks-in-the-language-server.md)）と `libpeghs`（[ADR 0135](0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)）は `-A64m` を導入して GC 回数を減らしている。
しかし、既定のコピー GC では Gen 1（メジャー GC）がすべて Stop-The-World（STW）で実行されるため、対話的な言語サーバー（`peg-hs lsp` や `libpeghs` を組み込むホスト）では数百ミリ秒から数秒の停止スパイクが発生する問題が残っている。

## 調査した事項

詳細な実測値とデータ構造の検討は[Stop-The-World GC 削減調査](../research/2026-12-16-stop-the-world-gc.md)に記録した。
ここでは、ターゲット別の RTS 設定を決める根拠となった事実だけを整理する。

### RTS オプションによる GC 回数と STW 停止の測定

GHC 9.10.3（macOS arm64、Apple M1 Max）の `peg-hs-bench` で大規模入力を計測した結果、`-A64m` により Gen 0 回数は 93.9% から 94.6% 減少し（例として `json-large-cbor` で 5,137 回から 313 回）、Gen 1 回数も 37.5% から 56.3% 減少した。
一方で、compacting GC（`-c`）はコピー量とピーク RSS を抑えるものの、Gen 1 時間が 5 倍から 9 倍に増加した。

さらに `-threaded` でビルドした `peg-hs-bench` に `--nonmoving-gc`（`-xn`）を適用すると、Gen 1 の最大停止時間は 94.7% から 98.0% 短縮された（`json-large-parse` で 3.687s から 0.192s、`peg-large-cbor` で 14.969s から 0.309s）。
ただし、GHC 9.10.3 の `--nonmoving-gc` には次の制約がある。

- `-threaded` ランタイムが必須であり、非スレッド版（`rts_v`）や `wasm32-wasi` 単一スレッド環境では起動できない。
- `-G1`（`internal error: The non-moving collector doesn't support -G1`）および `-c`（`The non-moving collector cannot be used in conjunction with the compacting collector.`）と併用できない。
- Gen 0（マイナー GC）は依然として STW であり、`-A64m` と `--nonmoving-gc` を併用すると Gen 0 の 1 回あたり停止時間は延びる（`json-large-cbor` の Gen 0 平均停止が 0.017s から 0.403s に増加）。
- 大量割り当てを行う CBOR 出力（`json-large-cbor` で 22.03 GB 割り当て）では、書き込みバリアと非移動セグメント管理のため総経過時間および最大 RSS（2,155 MB から 3,384 MB）が増加する。

### ターゲット別の現行 RTS 構成

各ターゲットの現在のビルド設定を確認したところ、構成が分かれている。

- `peg-cli`（`packages/peg-cli/peg-cli.cabal:62`）: `"-with-rtsopts=-A64m"` を埋め込み済みだが、`-threaded` を指定していない。
- `peg-clib`（`packages/peg-clib/cbits/peghs.c:22-28`, `scripts/build-peghs.sh:58,76`）: `-threaded` でビルドされ、`peghs_start` が `hs_init_ghc` に `--install-signal-handlers=no -A64m` を渡している。
- `peg-wasm`（`wasm/peg-wasm.cabal:50-70`, `cabal.project.wasm`）: `wasm32-wasi` のリアクタとしてビルドされ、単一スレッド RTS のみに対応する。

## 実装すること

バッチ処理のスループット維持と対話的応答の STW スパイク抑制を両立するため、ターゲットの実行形態に応じて次のとおり RTS 設定を分ける。

### `peg-cli`（`peg-hs`）への `-threaded` 導入と選択的 `--nonmoving-gc`

`packages/peg-cli/peg-cli.cabal` の `executable peg-hs` に `-threaded -rtsopts` を追加し、既定の `"-with-rtsopts=-A64m"` は維持する。
`peg-hs` は単一の実行ファイルでバッチ系サブコマンド（`gen`、`parse`、`test`）と対話系サブコマンド（`lsp`）の両方を担うため、既定値に `--nonmoving-gc` を埋め込むとバッチ処理の CBOR 出力速度と RSS が劣化する。
そのため、バッチ既定は `-A64m` のコピー GC のままとし、`peg-hs lsp` を起動するエディタ連携や利用者が `+RTS --nonmoving-gc -RTS` または `GHCRTS=--nonmoving-gc` で非移動型コレクタを選択できる構成にする。

### `libpeghs`（`peg-clib`）での `--nonmoving-gc` 既定有効化

`packages/peg-clib/cbits/peghs.c` の `peghs_start` が渡す `conf.rts_opts` を、`--install-signal-handlers=no -A64m --nonmoving-gc` に更新する。
`libpeghs`（[ADR 0113](0113-c-library-of-the-grammar-interpreter.md)）は外部プロセスに組み込まれるライブラリであり、主な利用形態は言語サーバー等の対話的呼び出し（[ADR 0135](0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)）であるため、Gen 1 の STW 停止を抑える設定を既定にする。
ただし、`GHCRTS` 環境変数が `conf.rts_opts` より後に評価されて上書きする仕組みと、ホストプロセスが先に `hs_init` を呼んでいる場合はホスト側の RTS 初期化設定に従う制約はそのまま維持する。

## 実装しないこと

- `peg-wasm`（`wasm/peg-wasm.cabal`）への `-threaded` および `--nonmoving-gc` の導入（`wasm32-wasi` ターゲットは単一スレッド RTS であり非対応）。
- `peg-cli` の既定 `-with-rtsopts` への `--nonmoving-gc` 埋め込み（バッチ実行時の CBOR 出力とピーク RSS 劣化を避けるため）。
- `GHC.Compact` のメモ表またはワンショット CST への適用（`STRef` を含むメモ表はコンパクト化できず、ワンショット処理では追加コピーになるため）。
- `Peg.Runtime.Internal` の `IntMap` から `MutableArray` / `PrimArray` への置換（アルゴリズムとデータ構造の刷新は [ADR 0145](0145-speed-up-packrat-parser-runtime.md) 側の範囲で扱う）。

## 不変条件

- I1: `peg-hs` 実行ファイルは `-threaded` ランタイムでリンクされ、既定の起動時（追加の `+RTS` や `GHCRTS` なし）に `-A64m` で動作し、`--nonmoving-gc` は既定では有効にならない。
- I2: `peg-hs` 実行ファイルに `+RTS --nonmoving-gc -RTS` または `GHCRTS=--nonmoving-gc` を与えて起動したとき、`-G1` および `-c` を併用しない限りエラー終了せず非移動型コレクタで実行できる。
- I3: `libpeghs` が自ら `hs_init_ghc` を呼んで RTS を初期化する経路（非 Haskell ホスト、かつ `GHCRTS` 未設定）では `--install-signal-handlers=no -A64m --nonmoving-gc` が有効になり、`GHCRTS` が設定されている場合は `GHCRTS` 側の設定が優先され、ホストが先に `hs_init` を呼んだ場合はエラーにならずホスト側の RTS で動作を継続する。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `peg-hs +RTS --info`（追加指定なし） | `RTS way` が `rts_thr` であり、`Flag -with-rtsopts` に `-A64m` が含まれ `--nonmoving-gc` を含まない | I1 |
| `GHCRTS=--nonmoving-gc peg-hs --version` | 終了コード 0 で正常終了する | I2 |
| `GHCRTS=--nonmoving-gc peg-hs parse ...`（`-G1` や `-c` を含まない） | 終了コード 0 で正常終了する | I2 |
| `GHCRTS="--nonmoving-gc -c" peg-hs --version` | GHC RTS が非互換エラーを返して非ゼロ終了する | I2 |
| 非 Haskell ホストから `peghs_version()` を `GHCRTS` 未設定で呼ぶ | RTS 初期化が成功し、`--nonmoving-gc` と `-A64m` が有効な状態で文字列を返す | I3 |
| 非 Haskell ホストから `GHCRTS="-A16m"` で `peghs_version()` を呼ぶ | `GHCRTS` が優先されて初期化が成功し、文字列を返す | I3 |
| すでに `hs_init` 済みのホストから `peghs_version()` を呼ぶ | 二重初期化エラーを起こさずホスト側 RTS のまま文字列を返す | I3 |

## 受けいれ条件

- A1: `packages/peg-cli/peg-cli.cabal` に `-threaded -rtsopts` と `"-with-rtsopts=-A64m"` が設定され、`peg-hs +RTS --info` で `rts_thr` が確認できる。
- A2: `peg-hs` を `GHCRTS=--nonmoving-gc` 付きで起動したとき、`peg-hs lsp` および `peg-hs parse` が正常に動作し、既存のテストスイート（`cabal test`）がすべて通る。
- A3: `packages/peg-clib/cbits/peghs.c` の `peghs_start` が `--install-signal-handlers=no -A64m --nonmoving-gc` を渡し、`scripts/test-peghs.sh` が成功する。
- A4: `peg-wasm` のビルド（`scripts/build-wasm.sh` または `cabal.project.wasm`）に影響を与えない。

## テスト設計

自動テストは既存のテストスイートおよび C ライブラリ結合スクリプトに次の検証を追加する形で実装する。

- `ADR 0146 I1, A1: peg-cli builds with threaded RTS and -A64m default`: `peg-hs +RTS --info` の出力を検証し、`RTS way` が `rts_thr` かつ `Flag -with-rtsopts` に `-A64m` を含み `--nonmoving-gc` を含まないことを確認する。
- `ADR 0146 I2, A2: peg-hs accepts --nonmoving-gc via GHCRTS`: `GHCRTS=--nonmoving-gc` を設定して `peg-hs --version` および最小の `peg-hs parse` 実行が終了コード 0 で完了し、出力が既定実行と一致することを確認する。
- `ADR 0146 I3, A3: libpeghs enables nonmoving-gc and honors GHCRTS override`: `scripts/test-peghs.sh` 内の C テストで `GHCRTS` 未設定時および `GHCRTS="-A16m"` 設定時の `peghs_version()` と `peghs_parse()` が正常に動作することを確認する。
- `ADR 0146 A4: wasm build remains unaffected`: `cabal build --project-file=cabal.project.wasm`（Wasm ツールチェーン導入環境）でリグレッションがないことを手作業または CI で確認する。

## トレードオフ

`peg-cli` に `-threaded` を追加すると実行時ライブラリとしてスレッド対応 RTS がリンクされ、単一スレッド版に比べてわずかなスレッド管理コストとバイナリサイズ増加が生じる。
しかし、`--nonmoving-gc` は `-threaded` なしでは利用できないため、対話的用途での STW 停止削減を可能にするために `-threaded` を受け入れる。

`--nonmoving-gc` を有効にしても、Gen 0（マイナー GC）の STW 停止は残る。
特に `-A64m` のような大きな nursery と `--nonmoving-gc` を併用すると、Gen 0 発生回数は減る一方で 1 回あたりの Gen 0 停止時間は延びるため、LSP 等でさらなる低レイテンシが必要な場合は `GHCRTS="--nonmoving-gc -A16m"` のように nursery サイズを調整する余地を残す。

`libpeghs` 側では既定で `--nonmoving-gc` を有効にするため、大量のデータを一度に CBOR 出力するバッチ用途を C ABI 経由で行う場合は総経過時間や RSS が増加し得る。
この点は `GHCRTS` での上書き、または将来の初期化オプション拡張で回避できるため、まずは言語サーバー組み込み時の最大停止時間短縮を優先する。

## 参考文献

- [P1] [Stop-The-World GC 削減調査](../research/2026-12-16-stop-the-world-gc.md)（2026-12-16 実測データおよびデータ構造分析）
- [P2] [ADR 0070: 言語サーバーの検査を速くする](0070-faster-checks-in-the-language-server.md)（`peg-cli` の `-A64m` 導入）
- [P3] [ADR 0113: C ライブラリとしての文法インタプリタ](0113-c-library-of-the-grammar-interpreter.md)（`libpeghs` の設計）
- [P4] [ADR 0135: libpeghs で AST を作らない解析を選べるようにし、割り当て領域を広げる](0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)（`peghs.c` の `-A64m` 導入）
- [P5] [ADR 0145: Packrat パーサランタイムの継続渡し化とメモ表構造の改善で解析を高速化する](0145-speed-up-packrat-parser-runtime.md)（`IntMap` と割り当て削減の設計）
