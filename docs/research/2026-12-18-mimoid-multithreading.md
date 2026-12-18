# mimoid のマルチスレッド対応による peg-hs 高速化可能性の調査

## 概要

本調査では、最新の `mimoid`（`origin/main` コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`）に導入されたマルチスレッド機能を、`peg-hs` の解析や CBOR 符号化の高速化に活用できるかを検証した。
結論として、現時点では `mimoid` のマルチスレッド機能を使って `peg-hs` を高速化する具体的な設計は成り立たず、新規 ADR（`0151`）の作成は見送る判断とした。

理由は二つある。
第一に、`mimoid` のマルチスレッド実装（[mimoid ADR 0095](https://github.com/tett23/mimoid/blob/755c17731763d79c7d50194cfd0f4f3ecce73952/docs/adr/0095-multithreaded-concurrent-runtime.md)、`Status: accepted-pending`）は、外部ホスト（C の `pthread` 呼び出し元や Wasm の `Worker`）がコンパイル済みモジュールを複数スレッドから同時に呼ぶ際のランタイム安全性（原子 Perceus 参照カウント、スレッド安全なサンク評価、Wasm 共有メモリ）を提供するものであり、Haskell や `mcore-ir` に対して `forkIO`、`par`、`WorkStealingPool` などの並列実行プリミティブを公開していない。
第二に、`mimoid-hs` および `mimoid compile` の CLI には `ConcurrencyMode::MultiThread` を有効化するオプションが存在せず、生成コードは常に既定値の `ConcurrencyMode::SingleThread` で出力される。

一方、単一スレッドのコンパイル可否については進展を確認した。
`scripts/build-mimoid-parser.sh` に `Recover.hpeg` を渡して最新 `mimoid-hs` を実行したところ、終了コード `0` で `379K` の MCOR を出力した。
ただし、生成したパーサーを実行する `scripts/test-entry-parity.sh --mimoid` の全件通過、および GHC `-threaded` 経路との実行速度比較は未確認である。

## 範囲と方法

調査対象は `mimoid`（`755c17731763d79c7d50194cfd0f4f3ecce73952`）の ADR、仕様書、ランタイム、バックエンド、および `languages/haskell` の実装と、`peg-hs`（`14cf6ae045563b9c7d50194cfd0f4f3ecbfddab`）の [ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md)、[ADR 0147](../adr/0147-separate-pure-cbor-builder-for-mimoid-entry.md)、`packages/peg-cli`、`packages/peg-runtime`、`scripts/build-mimoid-parser.sh` である。
対象外としたのは、`mimoid` 側の CLI や Haskell 標準ライブラリを改造して並列プリミティブを新設する作業である。

調査は `mimoid` の作業ツリーを汚さないよう `/private/tmp/mimoid-latest` に detached worktree を作成して実施した。
検索語には `thread`、`parallel`、`forkIO`、`Concurrent`、`par`、`ConcurrencyMode`、`WorkStealing`、`MultiThread`、`STRef` を用い、`rg` と `git log` で該当箇所を特定したうえで前後のコードと ADR を通読した。
あわせて、`peg-hs` の `scripts/build-mimoid-parser.sh` を最新の `mimoid-hs` バイナリで実測した。

## 詳細

`mimoid` におけるマルチスレッド実装の仕様と、`peg-hs` での高速化経路の成立可否を、一次資料の根拠とともに以下の表へ整理した。

| 主張または比較項目 | 確認した事実 | 根拠 | 限界 |
| --- | --- | --- | --- |
| `mimoid` のマルチスレッド仕様 | `ConcurrencyMode::MultiThread` 時に、原子 Perceus RC（AArch64 `ldaxrw`/`stlxrw`、x86_64 `lock cmpxchg`、Wasm `i32.atomic.rmw.*`）、`THUNK_STATE_EVALUATING` による単一評価、Wasm 共有メモリ、Rust 側 `WorkStealingPool` を提供する。 | [P1] 36–140 行、[P2] 36–40 行、[P3] 7–227 行、[P4] 886,1330–1427 行、[P5] 868,1306–1402 行、[P6] 268,1397–1633 行 | [mimoid ADR 0095](https://github.com/tett23/mimoid/blob/755c17731763d79c7d50194cfd0f4f3ecce73952/docs/adr/0095-multithreaded-concurrent-runtime.md) は `accepted-pending` であり、TLA+ と Lean 4 の形式検証（[mimoid ADR 0103](https://github.com/tett23/mimoid/blob/755c17731763d79c7d50194cfd0f4f3ecce73952/docs/adr/0103-multithreaded-safety-proofs.md)）は `proposed` かつ `by sorry` の骨格段階である（[P7] 3,48 行）。 |
| CLI からの `MultiThread` 有効化 | `CompileOptions.concurrency` の既定値は `SingleThread` であり、`mimoid compile` と `mimoid-hs` の CLI 引数に `MultiThread` を指定するオプションはない。 | [P8] 226,244 行、[P9] 90 行、[P10] 531–575 行 | `MultiThread` を有効化しているのはテストコード内からの Rust API 呼び出しのみである（[P11] 452,580,747 行）。 |
| Haskell からの並列実行プリミティブ | `languages/haskell/lib/` に `Control.Concurrent`、`forkIO`、`MVar`、`TVar`、`Control.Parallel`（`par`、`pseq`）はなく、`builtins.rs` にも並列タスク起動プリミティブはない。 | [P12]（`rg` 出力 0 件）、[P13] 1–4 行、[P14] 8–23 行 | `MIMOID_PARSE_THREADS` は `mimoid-{lang}` コンパイラ自身の構文解析を並列化する環境変数であり、生成パーサー実行時の機能ではない（[P10] 344–493 行）。 |
| `ST` と `STRef` のスレッド安全性 | `ST s a` は `IO a` の `newtype`、`STRef s a` は `IORef a` の `newtype` であり、型引数 `s` による状態分離は検査しない。また [mimoid ADR 0095](https://github.com/tett23/mimoid/blob/755c17731763d79c7d50194cfd0f4f3ecce73952/docs/adr/0095-multithreaded-concurrent-runtime.md) は可変セルへの暗黙ロック付与を対象外としている。 | [P15] 207 行、[P13] 1–4 行、[P14] 8–23 行、[P1] 74 行 | 1 パース呼び出しごとに `runST` で新規 `STRef` を作る範囲ではスレッド間競合しないが、現状 `MultiThread` モード自体を CLI から選べない。 |
| `mimoid-hs` による生成パーサーのビルド可否 | `Recover.hpeg` に対し `scripts/build-mimoid-parser.sh` を `mimoid` `755c177` の `mimoid-hs` で実行したところ、MCOR 出力に成功した（`379K`）。 | [P16]、[P17] 23–64 行、`build-mimoid-parser.sh` 実行結果 | `scripts/test-entry-parity.sh --mimoid` による実行結果一致と `Emet.hpeg` でのコンパイル可否は今回未実施である。 |
| 複数ファイル一括パースと並列 CBOR 符号化 | `mimoid-hs` でコンパイルした Haskell バイナリ内部ではスレッドを起動できない。外部ホストから `peghs_parse_cbor_cst` を並列呼び出しする経路も、`mimoid-hs` から `MultiThread` モードでコード生成できないため安全性が保証されない。 | [P9] 90 行、[P10] 531–575 行、[P11] 452–747 行 | `mimoid-hs` に `--concurrency multi-thread` 等が追加され、[mimoid ADR 0095](https://github.com/tett23/mimoid/blob/755c17731763d79c7d50194cfd0f4f3ecce73952/docs/adr/0095-multithreaded-concurrent-runtime.md) が `accepted` になれば外部ホスト並列呼び出しは可能になる。 |
| GHC `-threaded` 経路との比較 | `peg-cli` はすでに `-threaded -rtsopts`（`-A64m`、ベンチマークは `-N`）でビルドされ、`Control.Concurrent.forkIO` と `MVar` を利用している。 | [P18] 63,105 行、[P19] 6–23 行 | `mimoid` 側には STW GC 停止がない潜在的利点があるものの、現状ではマルチスレッド実行の前提機能が欠けている。 |

以上より、[ADR 0151](../adr/0151-enforce-zero-test-skips-budget.md) として `peg-hs` の高速化設計を起案するために不足している前提は次の三点に集約される。

1. `mimoid-hs` および `mimoid compile` の CLI（または MCOR リンカ）に `ConcurrencyMode::MultiThread` を有効化するオプションがないこと。
2. `mimoid` の Haskell フロントエンド（`languages/haskell`）および `mcore-ir` に、`forkIO`、`par`、または `WorkStealingPool` を呼び出すユーザーレベルの並列実行プリミティブがないこと。
3. [mimoid ADR 0095](https://github.com/tett23/mimoid/blob/755c17731763d79c7d50194cfd0f4f3ecce73952/docs/adr/0095-multithreaded-concurrent-runtime.md) が `accepted-pending` であり、形式検証（[mimoid ADR 0103](https://github.com/tett23/mimoid/blob/755c17731763d79c7d50194cfd0f4f3ecce73952/docs/adr/0103-multithreaded-safety-proofs.md)）が `proposed` 段階にあること。

なお、[mimoid ADR 0105](https://github.com/tett23/mimoid/blob/755c17731763d79c7d50194cfd0f4f3ecce73952/docs/adr/0105-compile-speed-and-crate-splitting.md) では `languages/haskell` のテスト実行時に `libpeghs` が既定スレッド数で停滞するため `RUST_TEST_THREADS=1` を指定している（[P20] 11,33 行）。
`mimoid` 側で上記 1 と 2 が実装された後に再び検討する場合でも、Rust ホストからの並列呼び出しと `peg-hs` 単体 CLI 内の並列化のどちらを狙うかを切り分けて設計する必要がある。

## 再現と残る問い

調査に用いた `mimoid` の確認コマンドと `scripts/build-mimoid-parser.sh` の実測手順は以下のとおりである。
環境は macOS（`aarch64-apple-darwin`）、`peg-hs` worktree `14cf6ae045563b9c7d50194cfd0f4f3ecbfddab`、`mimoid` `755c17731763d79c7d50194cfd0f4f3ecce73952` である。

```sh
git -C /Users/tett23/repositories/src/github.com/tett23/mimoid fetch origin
git -C /Users/tett23/repositories/src/github.com/tett23/mimoid worktree add --detach /private/tmp/mimoid-latest origin/main
rg -n "ConcurrencyMode|WorkStealing|forkIO|Control\.Concurrent|par\b|pseq|spark" \
  /private/tmp/mimoid-latest/crates/ /private/tmp/mimoid-latest/src/ /private/tmp/mimoid-latest/languages/haskell/
```

`scripts/build-mimoid-parser.sh` の実測は次のコマンドで実行し、終了コード `0` で `/tmp/test-recover.mcor`（`379K`）が生成された。

```sh
MIMOID_HS=/Users/tett23/repositories/src/github.com/tett23/mimoid/languages/haskell/target/release/mimoid-hs \
PEG_HS=/Users/tett23/.local/bin/peg-hs \
sh scripts/build-mimoid-parser.sh packages/peg-codegen/test/fixtures/Recover.hpeg /tmp/test-recover.mcor
```

残る問い（未確認事項）は次の二点である。
一点目は、`mimoid` `755c177` の `mimoid-hs --emit exe` によって生成パーサーが実行時にも `scripts/test-entry-parity.sh --mimoid` の全件で `libpeghs` と一致するかである。
二点目は、`Emet.hpeg` のように大きな文法でも `scripts/build-mimoid-parser.sh` が `755c177` で MCOR 生成まで通るかである。

## 参考文献

- [P1] tett23/mimoid、`docs/adr/0095-multithreaded-concurrent-runtime.md`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、36–140 行、2026-12-18 参照。
- [P2] tett23/mimoid、`crates/mimoid-ir/src/mssa.rs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、36–40 行、2026-12-18 参照。
- [P3] tett23/mimoid、`crates/mimoid-ir/src/runtime.rs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、7–227 行、2026-12-18 参照。
- [P4] tett23/mimoid、`crates/mimoid-native/src/aarch64.rs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、886, 1330–1427 行、2026-12-18 参照。
- [P5] tett23/mimoid、`crates/mimoid-native/src/x86_64.rs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、868, 1306–1402 行、2026-12-18 参照。
- [P6] tett23/mimoid、`crates/mimoid-wasm/src/wasm.rs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、268, 1397–1633 行、2026-12-18 参照。
- [P7] tett23/mimoid、`docs/adr/0103-multithreaded-safety-proofs.md`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、3, 48 行、2026-12-18 参照。
- [P8] tett23/mimoid、`crates/mimoid-ir/src/options.rs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、226, 244 行、2026-12-18 参照。
- [P9] tett23/mimoid、`src/main.rs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、90 行、2026-12-18 参照。
- [P10] tett23/mimoid、`languages/common/src/cli.rs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、344–575 行、2026-12-18 参照。
- [P11] tett23/mimoid、`tests/multithreaded_runtime_adr0095.rs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、452, 580, 747 行、2026-12-18 参照。
- [P12] tett23/mimoid、`src/`、`crates/mimoid-ir/src/builtins.rs`、`crates/mimoid-ir/src/frontend_ir.rs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、2026-12-18 参照。
- [P13] tett23/mimoid、`languages/haskell/lib/Control/Monad/ST.hs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、1–4 行、2026-12-18 参照。
- [P14] tett23/mimoid、`languages/haskell/lib/Data/STRef.hs`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、8–23 行、2026-12-18 参照。
- [P15] tett23/mimoid、`docs/specifications.md`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、207 行、2026-12-18 参照。
- [P16] tett23/peg-hs、[ADR 0147: Peg.Runtime.Cbor の純粋 Builder 経路と Foreign 直接書込経路を分離する](../adr/0147-separate-pure-cbor-builder-for-mimoid-entry.md)、コミット `14cf6ae045563b9c7d50194cfd0f4f3ecbfddab`、2026-12-18 参照。
- [P17] tett23/peg-hs、[scripts/build-mimoid-parser.sh](../../scripts/build-mimoid-parser.sh)、コミット `14cf6ae045563b9c7d50194cfd0f4f3ecbfddab`、23–64 行、2026-12-18 参照。
- [P18] tett23/peg-hs、[packages/peg-cli/peg-cli.cabal](../../packages/peg-cli/peg-cli.cabal)、コミット `14cf6ae045563b9c7d50194cfd0f4f3ecbfddab`、63, 105 行、2026-12-18 参照。
- [P19] tett23/peg-hs、[packages/peg-cli/app/ProcessBytes.hs](../../packages/peg-cli/app/ProcessBytes.hs)、コミット `14cf6ae045563b9c7d50194cfd0f4f3ecbfddab`、6–23 行、2026-12-18 参照。
- [P20] tett23/mimoid、`docs/adr/0105-compile-speed-and-crate-splitting.md`、コミット `755c17731763d79c7d50194cfd0f4f3ecce73952`、11, 33 行、2026-12-18 参照。
