# `20 KB parse` の RSS 増加原因、同一時刻比較、および `emet` 全件パリティ検証（2026-12-19）

## 概要

本調査は、`peg-hs`（`main` `4ced2f0`）と `mimoid`（履歴 `9acdc6e` および最新 `1a5382d`）の組み合わせについて、先の [mimoid ADR 0131 および ADR 0132 再計測](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md) が限界として残した三つの問いと、初版の本調査に残っていた未検証項目を実測で検証した。
検証項目は、`20 KB parse` 反復計測で `ru_maxrss` が約 2.43 GB に達する原因の特定と修正検証、GHC `-O2` との同一時刻比較、および `emet` 全 1,256 件と `peg-hs` 内のラベル付き `%syntax` 文法群のパリティ確認である。

第一の問いである `20 KB parse` の RSS 増加原因は、`SyntaxError` の遅延フィールド `syntaxErrorPos`（[`Internal.hs:231`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L231)）が `posAt ctx`（[`Internal.hs:626`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L626)、[`637-638`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L637-L638)、[`2089`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L2089)）経由で `ctx` を捕捉して参照循環を作る点であると特定した。
`peghs_phase_parse` は `length errs` しか呼ばず `syntaxErrorPos` を評価しないため、循環回収を持たない `mimoid` の Perceus 参照カウントでは `ctx` が 1 回あたり正確に 183,339,784 B（2 B の構文エラー入力 `081e5307b4da6cd4.emet` でも 483,568 B）残留する。
`Internal.hs:626` および `Internal.hs:2089` のみを一時コピー上で修正して `!inp` と `!ls` のみを捕捉させた `src_noctx` では、`mimoid` `9acdc6e` と `1a5382d` の双方で `20 KB parse` が 1 回、2 回、6 回のいずれでも `final_heap_in_use=0`（入力 `ByteString` も含めて完全解放）となり、6 回連続の `ru_maxrss` は 440,729,600 B（`9acdc6e`、無変更比 -81.9%）および 440,778,752 B（`1a5382d`、無変更 2,429,665,280 B 比 -81.9%、単発比 +0.8%）に収まった。
また、`src_force`（`posLine` のみ評価）が 183,368,568 B/iter 残留し続けた原因も、`mimoid` の `infer.rs`（`9acdc6e` の 3306-3307 行、`1a5382d` の 3563-3564 行）と `lower.rs`（`9acdc6e` の 1598-1602 行、`1a5382d` の 1930-1934 行）の二点により `Pos` の `!Int` 注釈が失われ、未評価の `posColumn` サンクが `ctxInput` 経由で `ctx` を保持し続けるためと特定した（`1a5382d` でも当該ロジックは未修正である）。

第二の問いである GHC `-O2` との同一時刻比較は、`9acdc6e` 実施時はホスト負荷が 30.70 から 52.36 と高く壁時計時間の解釈が限定的であったが、`1a5382d` 再計測時は 9.65 から 15.41 まで低下し、GHC 9.10.3 `-O2` の `N=5` 中央値が `4 KB direct` で 46.573 ms、`20 KB direct` で 93.580 ms と安定して採取できた。
一方、負荷変動に強い単発 `instructions retired` の対 GHC `-O2` 比は、`1a5382d` で `4 KB` 除外構成が 42.0 倍（18,257,692,963 対 434,681,394）、`4 KB direct` が 50.2 倍（18,202,381,387 対 362,526,656）、`20 KB` 除外構成が 43.1 倍（72,499,094,496 対 1,683,859,641）、`20 KB direct` が 63.1 倍（71,452,008,140 対 1,133,069,713）であり、履歴の `9acdc6e`（それぞれ 42.1 倍、50.2 倍、42.8 倍、62.6 倍）と -0.5% から -0.2% の範囲で一致した。

第三の問いであるパリティ試験は、`emet` 全 1,256 フィクスチャ（`code=0` が 1,180 件、`code=1` が 76 件、`code=2` が 0 件、合計 CBOR 27,207,240 B）について、履歴 `9acdc6e` では `peghs_parse_cbor_direct` と `peghs_parse_cbor_cst` の双方で、最新 `1a5382d` でも `peghs_parse_cbor_direct` 全 1,256 件（および `Direct.hs` 除外と有効の代表 3 入力）で 100% 終了コードと出力 CBOR バイト列が完全一致した。
さらに、`peg-hs` 内の既定 `%syntax` 14 文法に対しても `9acdc6e` と `1a5382d` の双方で `scripts/test-entry-parity.sh --mimoid`（`Direct.hs` 除外）および `Direct.hs` 有効構成を実行し、ラベル付き 7 文法で各 70 件（合計 140 件）すべてが完全一致し、ラベル無し 7 文法は `parseSyntaxRecover` 未定義のためスキップされた。

## 測定経路

三つの検証では、履歴の `mimoid` `9acdc6e` 実行バイナリ（`/tmp/mimoid-rebench-0132/`）および検証スクリプト（`/tmp/peg-hs-investigate-2026-12-19/`）に加え、最新の `mimoid` `1a5382d` で再ビルドした各バイナリと再計測ログを `/tmp/mimoid-rebench-1a5382d/` に置いた。

```mermaid
flowchart TD
  Src["emet 入力と peg-hs 既定文法"] --> T1["検証 1: __mimoid_heap_in_use と mcore 診断"]
  Src --> T2["検証 2: 同一時刻比較（N=5, time -l）"]
  Src --> T3["検証 3: 全件パリティ（Direct / 純粋 CBOR / 7 文法）"]
  T1 --> C1["参照循環と mimoid の strict_fields 欠落を特定"]
  C1 -.-> Fix["src_noctx を mimoid 9acdc6e と 1a5382d で再ビルド"]
  Fix --> Zero["20 KB parse 1/2/6 回で final_heap_in_use=0"]
  T2 --> M2["GHC -O2 対 mimoid 1a5382d（履歴 9acdc6e 併記）"]
  T3 --> M3["emet 1,256 件と 7 文法 70 件で完全一致"]
```

## 環境と方法

計測対象のリポジトリ版、実行環境、およびツールは次のとおりである。

- `peg-hs`: `main` `4ced2f0`（ソースコードは無変更）。`peg-hs` CLI は GHC 9.10.3 ビルド済みの `dist-newstyle/build/aarch64-osx/ghc-9.10.3/peg-cli-0.1.0.0/x/peg-hs/build/peg-hs/peg-hs` を使用した。なお、`/tmp/mimoid-rebench-0132/bench_direct_entry/src/Peg` と `packages/peg-runtime/src/Peg` に差分が無いことを `diff -rq` で確認した。
- `mimoid`: 履歴比較には `9acdc6e` でビルドした `/tmp/mimoid-rebench-0132/` と `/tmp/peg-hs-investigate-2026-12-19/noctx_9acdc6e/` を、最新再計測には `1a5382d5de3ea2524eae9316a2e36bf46745b841`（`9acdc6e` 以降に [ADR 0136](https://github.com/tett23/mimoid/blob/main/docs/adr/0136-haskell-pattern-guards-pattern-synonyms-and-view-patterns.md)、[ADR 0137](https://github.com/tett23/mimoid/blob/main/docs/adr/0137-system-directory-and-io-error-for-peg-grammar.md)、[ADR 0139](https://github.com/tett23/mimoid/blob/main/docs/adr/0139-peg-hs-pure-stdlib-symbols.md)、[ADR 0140](https://github.com/tett23/mimoid/blob/main/docs/adr/0140-standalone-native-host-dispatch-bs-io-and-lib-api.md)、および CI 更新を含む）の一時ワークツリー `/Users/tett23/repositories/src/github.com/tett23/mimoid/.worktrees/rebench-1a5382d`（`LIBPEGHS_DIR=.../mimoid/languages/.libpeghs/7b924e0`）でビルドした `mimoid-hs` と `/tmp/mimoid-rebench-1a5382d/` を使用し、完了後に一時ワークツリーだけを削除した。初回の切り分け比較（`src_orig`、`src_force`、`src_noctx` の三者比較および `src_force.mcore`）のみ、手元にあった `mimoid/languages/haskell/target/release/mimoid-hs`（2026-12-18 20:43 ビルド、`mimoid` [ADR 0131](https://github.com/tett23/mimoid/blob/main/docs/adr/0131-auto-force-ffi-return-and-reclaim-remaining-parser-heap.md) と [ADR 0132](https://github.com/tett23/mimoid/blob/main/docs/adr/0132-support-ghc-io-and-cbor-direct-for-parser-speedup.md) 反映前）を使用した。
- `emet`: ローカル `HEAD` は `ef2faa5`（`grammar/Emet.hpeg` の最新コミットは `563af19`）。フィクスチャ `tests/fixtures/adr0063/sources/` は全 1,256 ファイル、合計 174,538 B、最小 2 B、中央値 47 B、90 パーセンタイル 250 B、99 パーセンタイル 1,325 B、最大 20,000 B であった。代表入力は `a275c32349f9fcf0.emet`（4,273 B、構文エラー無し、CBOR 651,137 B）、`92b581dc8bb18a45.emet`（20,000 B、構文エラー 1 件、CBOR 6,637,137 B）、および最小構文エラー入力 `081e5307b4da6cd4.emet`（2 B、`b':q'`、構文エラー有り、CBOR 1,071 B）を使用した。
- OS とハードウェア: macOS 27.0（Build 26A428、arm64）、Apple M1 Max、メモリ 64 GiB（68,719,476,736 B）、GHC 9.10.3（`-O2`）、Python 3.15.3。

検証 1 では、まず既存 `bench_direct` と `bench` を `/usr/bin/time -l` 配下で 1 回（`parse 0`）、2 回（`parse 1`）、6 回（`parse 5`）実行して RSS の線形増加を確認した。
次に `libemet_direct.a` 内の `__mimoid_heap_in_use` を呼ぶ診断ドライバ `diag_parse_rss.c` で戻り値タグと 1 回ごとのヒープ差分を計測し、小さい方から 200 ファイルで終了コードとリーク有無の相関を調べた。
さらに、`src_force` の `--dump-mcore`、`Cycle5.hs` の最小再現、および `mimoid` `9acdc6e` での `src_noctx` 再ビルド（`Direct.hs` 有効構成と除外構成、1 回、2 回、6 回、`code=0` / `1` / `2` パリティ）で原因と解消を実証した。

検証 2 では、`/tmp/mimoid-rebench-0132/bench_direct_entry/src`（`PegHsEntryDirect.hs` を含む）を GHC 9.10.3 `-O2` でコンパイルした `ghc_bench` を作成した。
以前の [ボトルネック調査](2026-12-18-mimoid-parser-bottleneck.md) の `ghc_phases` は `peg-hs` `7b924e0`（[ADR 0152](../adr/0152-encode-pure-cbor-directly-from-green-tree.md) 前）かつ別実装の `countGreen` を使っていたため、本検証では同一の `PegHsEntryDirect.hs` と `GHC.Clock.getMonotonicTimeNSec` を用いて条件を揃えた。
実行前後に `uptime`、`sysctl -n vm.loadavg`、および `ps -Arco pcpu,pmem,pid,comm` の上位 15 プロセスを記録し、ウォームアップ 1 回後の本番 5 回（`N=5`）の中央値と、`/usr/bin/time -l` による単発実行（ウォームアップ無し）の指標を同一時間帯に採取した。

検証 3 では、`parity_bulk.py`（`peghs_parse_cbor_direct`）と `parity_cbor_and_codes.py`（`peghs_parse_cbor_cst`）を使い、全 1,256 フィクスチャをサイズ昇順に 4 並列（タイムアウト 180 秒）で処理し、`peg-hs parse --interpret --ignore-predicates --no-ast --format cbor` との終了コード、CBOR バイト列長、および SHA-256 を比較した。
加えて、`scripts/test-entry-parity.sh --mimoid`（`Direct.hs` 除外）と `test_direct_grammars.sh`（`Direct.hs` 有効）で `peg-hs` 内の既定 `%syntax` 文法群を検証した。
本調査では `peg-hs` および `mimoid` のソースコードと既存ワークツリーを変更せず、すべての一時ファイルを `/tmp/peg-hs-investigate-2026-12-19/` に置いた。

## 結果

### 1. `20 KB parse` の RSS 増加原因と `mimoid` `9acdc6e` 上での修正検証

既存 `bench_direct`（`mimoid` `9acdc6e`）および `bench` に対して `/usr/bin/time -l` を用いた反復回数別 RSS 計測の結果は次のとおりである。

| バイナリと入力 | 呼び出し回数 | `ru_maxrss` (B) | `peak memory footprint` (B) | `instructions retired` |
| --- | ---: | ---: | ---: | ---: |
| `bench_direct parse` `20 KB` | 1 | 472,580,096 | 462,570,216 | 55,246,042,584 |
| `bench_direct parse` `20 KB` | 2 | 864,026,624 | 854,213,640 | 110,347,442,168 |
| `bench_direct parse` `20 KB` | 6 | 2,429,681,664 | 2,420,623,448 | 330,987,250,383 |
| `bench parse` `20 KB` | 1 | 472,465,408 | 462,570,216 | 55,193,210,012 |
| `bench parse` `20 KB` | 2 | 863,911,936 | 854,213,640 | 110,245,065,059 |
| `bench_direct parse` `4 KB` | 1 | 470,876,160 | 457,016,064 | 16,591,384,253 |
| `bench_direct parse` `4 KB` | 6 | 471,236,608 | 457,278,208 | 99,054,976,313 |

`20 KB parse` では 1 回増えるごとに `ru_maxrss` と `peak memory footprint` の双方が約 391.4 MB から 391.6 MB ずつ線形に増加した。
一方、`4 KB parse` では 6 回実行しても `ru_maxrss` の増加は約 360 KB、`peak memory footprint` の増加は約 262 KB にとどまった。

次に、`__mimoid_heap_in_use()` を計測した `diag_parse_rss`（`mimoid` `9acdc6e` の `libemet_direct.a` をリンク）の結果は次のとおりである。

| モードと入力 | 反復数 | 戻り値 `raw` | 1 回あたり `heap_in_use` 差分 (B) | 解放後 / 最終 `heap_in_use` (B) | `ru_maxrss` (B) |
| --- | ---: | --- | ---: | ---: | ---: |
| `parse` `20 KB` | 3 | `0x1d4c9`（タグ付き `Int` 60004） | +183,339,784 | 550,080,792 | 1,255,424,000 |
| `parse_drop` `20 KB` | 3 | `0x1d4c9`（タグ付き `Int` 60004） | +183,339,784 | 550,080,792 | 1,255,424,000 |
| `parse_drop_in` `20 KB` | 1 | `0x1d4c9`（タグ付き `Int` 60004） | +183,339,784 | 183,339,784 | 472,596,480 |
| `direct` `20 KB` | 3 | `rc=1, tag=0x69`（タプル） | +6,619,168 | 0 | 503,152,640 |
| `cbor` `20 KB` | 3 | `rc=1, tag=0x69`（タプル） | +6,619,168 | 0 | 739,098,624 |
| `parse` `4 KB` | 3 | `0x2faf`（タグ付き `Int` 6103） | -8,192 | 0 | 471,236,608 |
| `parse` `empty.txt` | 3 | `0x3`（タグ付き `Int` 1） | -16 | 0 | 12,697,600 |
| `parse` `081e5307b4da6cd4.emet`（2 B） | 2 | `0x15`（タグ付き `Int` 10） | +483,568 | 967,184 | 14,712,832 |
| `direct` `081e5307b4da6cd4.emet`（2 B） | 2 | `rc=1, tag=0x69`（タプル） | +4,104 | 0 | 15,056,896 |
| `cbor` `081e5307b4da6cd4.emet`（2 B） | 2 | `rc=1, tag=0x69`（タプル） | +4,104 | 0 | 13,926,400 |

表のとおり、`peghs_phase_parse` の戻り値はタグ付き整数であり、ドライバ側（`driver_bench_direct.c:80`）が `__mimoid_drop` を呼ばないことはリーク原因ではない。
また、`parse_drop_in` で入力 `ByteString`（20,480 B）を C 側から解放しても、183,339,784 B の残留は一切減らなかった。
小さい方から 200 個の `emet` フィクスチャを調べたところ、`code=0`（構文エラー無し）の 153 件は全件 `final_heap_in_use=0`、`code=1`（構文エラー有り）の 47 件は全件 `final_heap_in_use > 0` と完全に一致し、最小の再現入力は 2 B の `b':q'`（`081e5307b4da6cd4.emet`）であった。

この 100% の相関と `packages/peg-runtime/src/Peg/Runtime/Internal.hs` の読解により、次の参照循環を特定した。

- `SyntaxError`（[`Internal.hs:224-240`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L224-L240)）の `syntaxErrorPos :: Pos`（[`231`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L231)）は正格化注釈（`!`）の無い遅延フィールドである。
- `SyntaxError` を構築する箇所は `peg-runtime` 全体に [`Internal.hs:626`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L626)（`recoverCore` の `wholeError`）と [`Internal.hs:2089`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L2089)（`labeledWith`）の 2 箇所のみであり、いずれも `(posAt ctx from)` または `(posAt c i)` を渡している。
- `posAt ctx`（[`Internal.hs:637-638`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L637-L638)）は `posIn (ctxInput ctx) (ctxLines ctx)` の定義であり、遅延サンクが `ctx :: Ctx r s` 全体（`ctxStore`、メモ表、`ctxInput`、`ctxErrors` など）を捕捉する。
- `Ctx`（[`Internal.hs:380-385`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L380-L385)）は `ctxErrors :: !(STRef s ErrLog)` を保持し、`labeledWith`（[`Internal.hs:2090`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L2090)）が生成した `SyntaxError` を `ctxErrors` へ格納するため、`ctx -> ctxErrors (STRef) -> ErrLog -> SyntaxError -> thunk(posAt ctx from) -> ctx` の参照循環が成立する。
- `peghs_phase_parse`（`PegHsEntryDirect.hs:21-27`）は `length errs` しか呼ばず `syntaxErrorPos` を評価しないため、循環回収を持たない Perceus 参照カウントでは `ctx` 全体と入力 `ByteString` が回収されない。
- 一方、`peghs_parse_cbor_direct`（[`Direct.hs:470`](../../packages/peg-runtime/src/Peg/Runtime/Cbor/Direct.hs#L470)）と `peghs_parse_cbor_cst`（[`Json.hs:176`](../../packages/peg-runtime/src/Peg/Runtime/Json.hs#L176)）は出力時に `posLine` と `posColumn` の双方を評価し、`mimoid` ランタイム（`9acdc6e` の `crates/mimoid-native/src/aarch64.rs:2360-2363`）が評価完了時にサンクのクロージャを `__mimoid_drop` するため循環が切れて `final_heap_in_use=0` となる。

初回の切り分け（`mimoid` 2026-12-18 20:43 ビルド、`Direct.hs` 除外）の結果は次のとおりである。

| バリアント | `2 B` x3 `delta/iter` (B) | `2 B` `maxrss` (B) | `20 KB` x3 `delta/iter` (B) | `20 KB` x3 `maxrss` (B) |
| --- | ---: | ---: | ---: | ---: |
| `src_orig`（無変更） | 511,656 | 15,728,640 | 183,367,872 | 1,249,935,360 |
| `src_force`（`posLine (syntaxErrorPos e)` + `en - en`） | 512,352 | 15,712,256 | 183,368,568 | 1,249,918,976 |
| `src_noctx`（`Internal.hs:626, 2089` で `!inp` と `!ls` を捕捉） | 32,352 | 12,828,672 | 11,896 | 433,602,560 |

`src_force` が依然として 183,368,568 B/iter リークした原因は、`src_force.mcore` と `mimoid` `9acdc6e` のソース読解により特定した。
`src_force.mcore` の `peghs_phase_parse` は `Prelude__foldl_p` と `BangPattern`（`_bang_24470`）で実際に `syntaxErrorPos` と `posLine` を評価していた。
しかし、`posIn` の lowered IR は `Peg.Runtime.Position.Pos`（[`Position.hs:17-22`](../../packages/peg-runtime/src/Peg/Runtime/Position.hs#L17-L22)）の `!Int` フィールド `posColumn` を未評価の `LetThunk`（`_t_2606`）として構築し、そのサンクが `_x0`（`ctxInput _lx_5663` の未評価サンク `_t_3433`）を保持していた。
`posLine` だけを評価しても `_t_2606` は評価されないため、参照循環が `SyntaxError -> Pos -> thunk(posColumn) -> thunk(ctxInput ctx) -> ctx` の形へ移動したまま残る（`src_force` の +696 B/iter は評価済み `Pos` と付随サンクの確保分）。

さらに、`mimoid` が `Pos` の `!Int` 注釈を落として `LetThunk` にする原因として、フロントエンドの二箇所のバグを確認した（行番号は `9acdc6e` / `1a5382d` の順）。

- `languages/haskell/src/infer.rs:3306-3307`（`1a5382d` では `3563-3564`）の `FieldDecl` 検査は `fd.has_token("!") || fd.collect_text().trim_start().starts_with('!')` を使っており、レコードフィールド構文（`posLine :: !Int`）の `!` を検出できない。
- `languages/haskell/src/lower.rs:1598-1602`（`1a5382d` では `1930-1934`）の `build_con` は `name.split_once('.')` で `prog.ctors`（`infer.rs:2964`、`1a5382d` では `3206` が `(c.module.clone(), c.name.clone())` をキーに登録）を引いており、`"Peg.Runtime.Position.Pos"` のようなドット入りモジュール名を `("Peg", "Runtime.Position.Pos")` と誤分割して全 `strict_fields` を取りこぼす。

なお、`1a5382d` での差分確認により、これら二箇所のロジックがいずれも未変更であることを確認した（`aarch64.rs` のサンク評価後クロージャ解放も `2360-2363` 行から `2398-2401` 行へ移動したのみで同等のままである）。

最小再現 `Cycle5.hs`（`mimoid` `9acdc6e` でビルド、要素数 10,000 のリストを `ctx` に保持）で `posLine` のみ、`posColumn` のみ、および双方を評価したところ、`t_line` は `delta=704 B`（`ctxInput` 側が残留）、`t_col` は `delta=640,528 B`（`ctxLines` 側が残留しリストも評価済みで残留）、`t_both` は `delta=0 B` となり、機構を完全に再現した。

続いて、`src_noctx`（`Internal.hs:626` と `Internal.hs:2089` の 2 箇所で `!inp = ctxInput ctx` と `!ls = ctxLines ctx` を束縛して `posIn inp ls ...` を渡す）を `mimoid` `1a5382d`（および履歴として `9acdc6e`）で再ビルドし、`Direct.hs` 有効構成と除外構成の双方で計測した結果は次のとおりである。

| 構成と計測 | 呼び出し回数 | `9acdc6e` `ru_maxrss` (B) | `1a5382d` `ru_maxrss` (B) | `1a5382d` `peak memory footprint` (B) | `final_heap_in_use` (B) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `diag_noctx_direct parse` `20 KB` | 1 | 437,452,800 | 437,518,336 | 未採取 | 0 |
| `diag_noctx_direct parse` `20 KB` | 2 | 440,713,216 | 440,778,752 | 未採取 | 0 |
| `diag_noctx_direct parse` `20 KB` | 6 | 440,713,216 | 440,778,752 | 未採取 | 0 |
| `diag_noctx_direct parse` `2 B` | 2 | 13,205,504 | 13,287,424 | 未採取 | 0 |
| `diag_noctx_direct parse` `4 KB` | 2 | 471,252,992 | 471,236,608 | 未採取 | 0 |
| `diag_noctx_direct direct` `20 KB` | 2 | 442,384,384 | 442,417,152 | 未採取 | 0 |
| `bench_noctx_direct parse` `20 KB`（`time -l`） | 1 | 437,420,032 | 437,485,568 | 427,459,280 | 未採取 |
| `bench_noctx_direct parse` `20 KB`（`time -l`） | 2 | 440,696,832 | 440,778,752 | 430,719,744 | 未採取 |
| `bench_noctx_direct parse` `20 KB`（`time -l`） | 6 | 440,729,600 | 440,778,752 | 430,686,928 | 未採取 |
| `bench_noctx_excl parse` `20 KB`（`time -l`） | 1 | 437,452,800 | 437,354,496 | 427,459,280 | 未採取 |
| `bench_noctx_excl parse` `20 KB`（`time -l`） | 2 | 440,713,216 | 440,614,912 | 430,670,544 | 未採取 |
| `bench_noctx_excl parse` `20 KB`（`time -l`） | 6 | 440,729,600 | 440,631,296 | 430,686,928 | 未採取 |

`mimoid` `1a5382d` 上の `src_noctx` でも（`9acdc6e` と同様に）、`mimoid` [ADR 0131](https://github.com/tett23/mimoid/blob/main/docs/adr/0131-auto-force-ffi-return-and-reclaim-remaining-parser-heap.md) 反映前の版に残っていた 1 回あたり 11,896 B（および入力長を合わせた 32,376 B）の残留は完全に消滅し、`20 KB`、`4 KB`、`2 B` のすべてで毎回 `final_heap_in_use=0`（`20 KB` は `h_before=20480` から `h_after=0`、`20 KB direct` は `after_drop_tup heap_in_use=0`）になった。
`20 KB parse` の 6 回連続 `ru_maxrss` は `1a5382d` の `Direct.hs` 有効構成で 440,778,752 B（無変更 `1a5382d` の 2,429,665,280 B 比 -81.9%、単発比 +0.8%）、除外構成で 440,631,296 B（無変更 `1a5382d` の 2,429,599,744 B 比 -81.9%、単発比 +0.7%）へ縮小した。
さらに `20 KB direct` の 2 回実行 `ru_maxrss` も無変更 `1a5382d` の 503,119,872 B から 442,417,152 B（-12.1%）へ低下した（`src_noctx` 計測時のロードアベレージは開始時 12.51、終了時 6.72 であった）。
なお、`9acdc6e` でのパリティ確認では、`bench_noctx_direct` の `empty.txt`（`code=0`, 121 B）、`2 B`（`code=1`, 1,071 B）、`4 KB`（`code=0`, 651,137 B）、`20 KB`（`code=1`, 6,637,137 B）、および `Boundary/*` 全 8 ファイル（`code=0` 2 件、`code=1` 3 件、`code=2` 3 件を `Boundary.tsv` および CLI と照合）のすべてで完全一致している。

### 2. `mimoid`（`1a5382d` と履歴 `9acdc6e`）および GHC `-O2` の同一時刻比較

`1a5382d` 再計測時のロードアベレージは、除外計測開始 `2026-12-19T13:10:28Z` が `14.09 28.13 37.68`（終了 `13:13:17Z` が `9.65 20.21 32.66`）、`Direct.hs` 有効計測開始 `13:13:17Z` が `9.65 20.21 32.66`（終了 `13:19:00Z` が `15.41 17.79 27.47`）、GHC 9.10.3 `-O2` 計測開始 `13:19:00Z` が `15.41 17.79 27.47`（終了 `13:19:03Z` が `14.82 17.63 27.35`）、`sample` 採取終了 `13:19:17Z` が `12.90 17.07 26.98` であった。
比較の履歴として、先に採取した `9acdc6e`（`2026-12-19T12:08:33Z` から `12:26:16Z`、ロードアベレージ `30.70` から `52.36`）の測定値も以下に示す。

`1a5382d` の単発実行（`/usr/bin/time -l`、ウォームアップ無し）における負荷耐性の高い指標の比較は次のとおりである。

| 入力と経路 | エンジン | `instructions retired` | 対 GHC 比 | `cycles elapsed` | 対 GHC 比 | `ru_maxrss` (B) | 対 GHC 比 | `involuntary ctx sw` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `4 KB` `cbor`（除外） | GHC `-O2` | 434,681,394 | 1.0x | 187,786,835 | 1.0x | 47,824,896 | 1.0x | 87 |
| `4 KB` `cbor`（除外） | `mimoid` `1a5382d` | 18,257,692,963 | 42.0x | 5,304,718,567 | 28.2x | 470,843,392 | 9.8x | 1,509 |
| `4 KB` `direct` | GHC `-O2` | 362,526,656 | 1.0x | 162,539,158 | 1.0x | 47,923,200 | 1.0x | 42 |
| `4 KB` `direct` | `mimoid` `1a5382d` | 18,202,381,387 | 50.2x | 5,391,901,708 | 33.2x | 471,105,536 | 9.8x | 3,510 |
| `20 KB` `cbor`（除外） | GHC `-O2` | 1,683,859,641 | 1.0x | 416,344,507 | 1.0x | 69,386,240 | 1.0x | 118 |
| `20 KB` `cbor`（除外） | `mimoid` `1a5382d` | 72,499,094,496 | 43.1x | 17,176,324,822 | 41.3x | 734,658,560 | 10.6x | 5,112 |
| `20 KB` `direct` | GHC `-O2` | 1,133,069,713 | 1.0x | 281,471,052 | 1.0x | 80,658,432 | 1.0x | 73 |
| `20 KB` `direct` | `mimoid` `1a5382d` | 71,452,008,140 | 63.1x | 18,742,450,789 | 66.6x | 501,989,376 | 6.2x | 14,067 |

`1a5382d` の `N=5`（ウォームアップ 1 回）壁時計時間の中央値と範囲、および 6 回連続 `ru_maxrss` は次のとおりである。

| 入力と経路 | エンジン | 中央値 (ms) | min..max (ms) | `ru_maxrss` (B) |
| --- | --- | ---: | --- | ---: |
| `4 KB` `parse` | GHC `-O2` | 45.256 | 39.452..49.609 | 未個別採取 |
| `4 KB` `cbor` | GHC `-O2` | 50.411 | 46.724..55.964 | 未個別採取 |
| `4 KB` `direct` | GHC `-O2` | 46.573 | 45.018..50.932 | 未個別採取 |
| `20 KB` `parse` | GHC `-O2` | 85.680 | 81.503..94.427 | 未個別採取 |
| `20 KB` `cbor` | GHC `-O2` | 126.493 | 125.125..132.703 | 未個別採取 |
| `20 KB` `direct` | GHC `-O2` | 93.580 | 89.833..97.977 | 未個別採取 |
| `4 KB` `cbor`（除外） | `mimoid` `1a5382d` | 2,082.785 | 1,983.805..4,097.769 | 472,825,856 |
| `20 KB` `cbor`（除外） | `mimoid` `1a5382d` | 7,098.515 | 6,443.066..9,163.347 | 738,885,632 |
| `4 KB` `parse`（Direct バイナリ） | `mimoid` `1a5382d` | 1,854.480 | 1,755.258..2,247.328 | 471,269,376 |
| `4 KB` `cbor`（Direct バイナリ） | `mimoid` `1a5382d` | 2,285.647 | 2,210.063..2,293.094 | 473,088,000 |
| `4 KB` `direct` | `mimoid` `1a5382d` | 2,019.521 | 1,967.036..2,081.936 | 472,891,392 |
| `20 KB` `parse`（Direct バイナリ） | `mimoid` `1a5382d` | 12,149.174 | 11,222.693..29,025.632 | 2,429,665,280 |
| `20 KB` `cbor`（Direct バイナリ） | `mimoid` `1a5382d` | 8,982.869 | 7,218.566..10,156.701 | 739,082,240 |
| `20 KB` `direct` | `mimoid` `1a5382d` | 7,170.435 | 6,723.085..12,534.237 | 503,136,256 |

`1a5382d` の `bench_direct` における全実行で `raw_is_thunk=0` を確認した。
また、`1a5382d` の `20 KB direct`（`sample_20k_direct.txt`、`__ulock_wait` 3,316 サンプルを除く）の上位ワーカースレッドシンボルは、`__mimoid_drop`（887）、`__mimoid_alloc_uninit`（440）、`_mimoid_force`（382）、`_mimoid_free_cell`（364）、`__mimoid_dup`（246）、`<deduplicated_symbol>`（150）、`_mimoid_dispatch`（123）、`_mimoid_apply1`（77）、`Peg__Runtime__Internal__chunkLookupRes_`（34）、`Peg__Runtime__Internal__evalBody_`（31）であり、履歴 `9acdc6e` と同じボトルネック構成であった。
`GHC -O2` との同一時間帯比較では、`direct` の壁時計時間中央値比が `4 KB` で 43.4 倍（2,019.521 ms 対 46.573 ms）、`20 KB` で 76.6 倍（7,170.435 ms 対 93.580 ms）であった（`20 KB rss_direct 6x` の各回は 5,733.788 ms から 7,115.495 ms、単発 `GHC -O2` `direct` は 82.483 ms）。

履歴として、`9acdc6e` 時の単発実行（`/usr/bin/time -l`、ウォームアップ無し）は次のとおりであった。

| 入力と経路 | エンジン | `instructions retired` | 対 GHC 比 | `cycles elapsed` | 対 GHC 比 | `ru_maxrss` (B) | 対 GHC 比 | `involuntary ctx sw` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `4 KB` `cbor`（除外） | GHC `-O2` | 436,291,547 | 1.0x | 194,960,558 | 1.0x | 47,857,664 | 1.0x | 243 |
| `4 KB` `cbor`（除外） | `mimoid` `9acdc6e` | 18,351,844,601 | 42.1x | 6,087,955,973 | 31.2x | 470,794,240 | 9.8x | 8,732 |
| `4 KB` `direct` | GHC `-O2` | 364,291,914 | 1.0x | 174,905,074 | 1.0x | 47,955,968 | 1.0x | 202 |
| `4 KB` `direct` | `mimoid` `9acdc6e` | 18,276,279,143 | 50.2x | 6,315,140,081 | 36.1x | 470,990,848 | 9.8x | 11,862 |
| `20 KB` `cbor`（除外） | GHC `-O2` | 1,697,895,142 | 1.0x | 443,645,059 | 1.0x | 69,369,856 | 1.0x | 682 |
| `20 KB` `cbor`（除外） | `mimoid` `9acdc6e` | 72,659,828,112 | 42.8x | 18,212,791,801 | 41.1x | 734,560,256 | 10.6x | 19,221 |
| `20 KB` `direct` | GHC `-O2` | 1,143,658,520 | 1.0x | 295,652,152 | 1.0x | 80,674,816 | 1.0x | 352 |
| `20 KB` `direct` | `mimoid` `9acdc6e` | 71,618,505,806 | 62.6x | 20,002,035,459 | 67.7x | 502,022,144 | 6.2x | 32,660 |

`GHC -O2` では `direct` が純粋 `cbor` 比で命令数を `4 KB` で -16.5%、`20 KB` で -32.6% 削減した。
これに対し `mimoid` `9acdc6e` では `direct` の命令数削減は `4 KB` で -0.4%、`20 KB` で -1.4%（約 10.4 億命令削減）にとどまる一方、`20 KB` の最大 RSS は 734,560,256 B から 502,022,144 B（-31.7%）へ減少した。
また、`mimoid` 側の `instructions retired` は [前回再計測](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md) と比較して `4 KB` 除外が +0.84%、`4 KB` Direct が +0.85%、`20 KB` 除外が -0.09%、`20 KB` Direct が +0.42% と極めて安定していた。

参考として、同時間帯の `N=5`（ウォームアップ 1 回）壁時計時間の中央値と範囲を次に示す（CPU 競合が大きいため、時間比率の解釈は限定的である）。

| 入力と経路 | エンジン | 中央値 (ms) | min..max (ms) | `ru_maxrss` (B) |
| --- | --- | ---: | --- | ---: |
| `4 KB` `parse` | GHC `-O2` | 165.387 | 134.889..377.553 | 未個別採取 |
| `4 KB` `cbor` | GHC `-O2` | 412.338 | 208.889..506.927 | 未個別採取 |
| `4 KB` `direct` | GHC `-O2` | 145.222 | 123.578..238.246 | 未個別採取 |
| `20 KB` `parse` | GHC `-O2` | 187.242 | 172.383..202.905 | 未個別採取 |
| `20 KB` `cbor` | GHC `-O2` | 269.427 | 246.118..300.915 | 未個別採取 |
| `20 KB` `direct` | GHC `-O2` | 187.990 | 179.653..439.319 | 未個別採取 |
| `4 KB` `cbor`（除外） | `mimoid` `9acdc6e` | 3,771.614 | 2,757.368..7,694.030 | 472,809,472 |
| `20 KB` `cbor`（除外） | `mimoid` `9acdc6e` | 13,570.238 | 10,959.648..14,332.316 | 738,770,944 |
| `4 KB` `parse`（Direct バイナリ） | `mimoid` `9acdc6e` | 3,516.887 | 2,451.726..9,760.451 | 471,236,608 |
| `4 KB` `cbor`（Direct バイナリ） | `mimoid` `9acdc6e` | 3,868.916 | 3,411.942..12,034.297 | 473,055,232 |
| `4 KB` `direct` | `mimoid` `9acdc6e` | 11,208.865 | 10,218.537..12,896.153 | 472,875,008 |
| `20 KB` `parse`（Direct バイナリ） | `mimoid` `9acdc6e` | 15,895.742 | 8,187.831..29,820.679 | 2,195,210,240 |
| `20 KB` `cbor`（Direct バイナリ） | `mimoid` `9acdc6e` | 44,504.713 | 19,989.002..52,960.693 | 739,065,856 |
| `20 KB` `direct` | `mimoid` `9acdc6e` | 74,755.238 | 38,809.013..132,975.364 | 502,562,816 |

`mimoid` `20 KB direct` の `N=5` 中央値（74,755.238 ms）は、ロードアベレージ 15 から 18 であった [前回再計測](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md) の 6,508.421 ms の約 11.5 倍に膨張しており、他プロセスの CPU 競合が壁時計時間を支配していた。

### 3. `emet` 全 1,256 フィクスチャおよび `peg-hs` 既定文法のパリティ試験

`9acdc6e` と `1a5382d` の双方で実施した全件パリティ試験の結果は次のとおりである（4 並列、タイムアウト 180 秒、SHA-256 照合）。

| 対象と経路 | `mimoid` 版 | 対象総数 | 実行数 | 一致 | 不一致 | タイムアウト / スキップ | 所要時間 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `emet` 全件 `peghs_parse_cbor_direct` | `9acdc6e`（履歴） | 1,256 | 1,256 | 1,256 | 0 | 0 / 0 | 171.343 s |
| `emet` 全件 `peghs_parse_cbor_cst` | `9acdc6e`（履歴） | 1,256 | 1,256 | 1,256 | 0 | 0 / 0 | 180.001 s |
| `emet` 全件 `peghs_parse_cbor_direct` | `1a5382d` | 1,256 | 1,256 | 1,256 | 0 | 0 / 0 | 121.622 s |
| `emet` 代表 3 入力（除外 / Direct） | `1a5382d` | 3 x 2 | 6 | 6 | 0 | 0 / 0 | 該当なし |

`emet` 全 1,256 件の終了コード内訳は、`code=0` が 1,180 件、`code=1` が 76 件、`code=2` が 0 件であった。
出力 CBOR バイト列の合計は 27,207,240 B（25.95 MiB）、最小は 755 B（`0fcc0755840ecbd5.emet`）、最大は 6,637,137 B（`92b581dc8bb18a45.emet`）であった。

続いて、`peg-hs` 内の既定 `%syntax` 14 文法（`packages/peg-codegen/test/fixtures/*.hpeg` および `packages/peg-clib/test/grammars/*.hpeg`）について、`Direct.hs` 除外構成（`scripts/test-entry-parity.sh --mimoid`）と `Direct.hs` 有効構成（`test_direct_grammars.sh`）を `9acdc6e` と `1a5382d` の双方で検証した結果は次のとおりである。

| 構成 | `mimoid` 版 | 対象文法数 | 検証文法数 | スキップ文法数 | 総パース数 | 一致 / 失敗 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `Direct.hs` 除外（`peghs_parse_cbor_cst`） | `9acdc6e`（履歴） | 14 | 7 | 7 | 70 | 70 / 0 |
| `Direct.hs` 有効（`peghs_parse_cbor_direct`） | `9acdc6e`（履歴） | 14 | 7 | 7 | 70 | 70 / 0 |
| `Direct.hs` 除外（`peghs_parse_cbor_cst`） | `1a5382d` | 14 | 7 | 7 | 70 | 70 / 0 |
| `Direct.hs` 有効（`peghs_parse_cbor_direct`） | `1a5382d` | 14 | 7 | 7 | 70 | 70 / 0 |

検証に通過したラベル付き 7 文法は、`DiscardSyntax`、`ExpectSyntax`、`Recover`、`RecoverInsert`、`RecoverLeft`、`RecoverVoidSyntax`、`UnitRepeatsSyntax`（各 10 パース、合計 70 パース）である。
スキップされた 7 文法は、`RunsSyntax`、`Syntax`、`TemplatesSyntax`、`UnicodeSyntax`、`UnitActionsSyntax`、`UnitsSyntax`、`UntypedSyntax` であり、いずれもラベルを持たないため `peg-hs gen` が `parseSyntaxRecover` を生成しない（`build-mimoid-parser.sh` が `RunsSyntax` を拒否することも確認済み）。

## 詳細と再現

検証で生成したスクリプト、バイナリ、および生ログは `/tmp/peg-hs-investigate-2026-12-19/` に保存した。

- 検証 1 のプローブと出力: `diag_parse_rss.c`、`diag_parse_rss`、`verify_fix/`、`src_force.mcore`、`noctx_9acdc6e/`、`noctx_9acdc6e_verify.log`（`1a5382d` 分は `/tmp/mimoid-rebench-1a5382d/noctx_1a5382d_verify.log`）。
- 検証 2 のバイナリと生ログ: `ghc_bench/Main.hs`、`ghc_bench/ghc_bench`、`task2_same_time.log`（`1a5382d` 分は `/tmp/mimoid-rebench-1a5382d/bench_results_nodirect.txt`、`bench_results_direct.txt`、`bench_results_ghc.txt`、`sample_20k_direct.txt`）。
- 検証 3 のスクリプトと結果ログ: `parity_bulk.py`、`parity_probe20.json`、`parity_all_1256.json`、`parity_cbor_and_codes.py`、`parity_cbor_1256.json`、`other_grammars_nodirect.log`、`test_direct_grammars.sh`、`other_grammars_direct.log`（`1a5382d` 分は `/tmp/mimoid-rebench-1a5382d/parity/`）。

再現コマンドは次のとおりである。

```sh
# 検証 1: 既存 libemet_direct.a での heap_in_use 計測
cc -O2 /tmp/peg-hs-investigate-2026-12-19/diag_parse_rss.c \
  /tmp/mimoid-rebench-0132/bench_direct_entry/libemet_direct.a \
  -lm -lpthread -o /tmp/peg-hs-investigate-2026-12-19/diag_parse_rss
/tmp/peg-hs-investigate-2026-12-19/diag_parse_rss parse 3 \
  /Users/tett23/repositories/src/github.com/tett23/emet/tests/fixtures/adr0063/sources/92b581dc8bb18a45.emet

# 検証 2: GHC 9.10.3 -O2 ベンチマークビルド
/Users/tett23/.ghcup/ghc/9.10.3/bin/ghc -O2 \
  -i/tmp/peg-hs-investigate-2026-12-19/ghc_bench/src \
  -i/tmp/mimoid-rebench-0132/bench_direct_entry/src \
  -outputdir /tmp/peg-hs-investigate-2026-12-19/ghc_bench/obj \
  -package base -package bytestring -package text -package containers -package array \
  -o /tmp/peg-hs-investigate-2026-12-19/ghc_bench/ghc_bench \
  /tmp/peg-hs-investigate-2026-12-19/ghc_bench/Main.hs

# 検証 3: emet 全 1,256 フィクスチャおよび既定 %syntax 文法のパリティ試験
python3 /tmp/peg-hs-investigate-2026-12-19/parity_bulk.py \
  --workers 4 --timeout 180 --max-wall 480 \
  --out /tmp/peg-hs-investigate-2026-12-19/parity_all_1256.json
python3 /tmp/peg-hs-investigate-2026-12-19/parity_cbor_and_codes.py
sh /tmp/peg-hs-investigate-2026-12-19/test_direct_grammars.sh
```

## 限界

本調査には以下の限界が残る。

- 検証 2 の時間帯は、`9acdc6e` 時でロードアベレージが 30.70 から 52.36、`1a5382d` 時でも 9.65 から 15.41 であり、`1a5382d` の `20 KB parse`（11,222.693 ms から 29,025.632 ms）のように CPU 競合による揺れが一部に残った。低負荷環境での壁時計時間再比較は未取得である。
- `peg-hs` 本体（[`Internal.hs:626`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L626)、[`2089`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L2089)）への修正適用、および `mimoid` 側（`9acdc6e` の `infer.rs:3306-3307` と `lower.rs:1598-1602`、`1a5382d` の `infer.rs:3563-3564` と `lower.rs:1930-1934`）への `strict_fields` 修正適用は本調査の対象外とした。
- `scripts/test-entry-parity.sh --mimoid` の既定対象外にある `%syntax` 文法（`packages/peg-grammar/grammar/PegSyntax.hpeg`、`conformance/bench/JsonRecover.hpeg`、`conformance/bench/Memo.hpeg`、`conformance/commonmark/Inline.hpeg`、`conformance/lua/Lua.hpeg`、`conformance/toml/Toml.hpeg` など）は未検証である。
- `1a5382d` では `peghs_parse_cbor_cst`（`Direct.hs` 除外）の全 1,256 件一括再実行は行わず、代表 3 入力（`empty.txt`、`4 KB`、`20 KB`）と既定 7 文法で確認した（`peghs_parse_cbor_direct` は全 1,256 件を再実行した）。

## 参考文献

- [P1] `peg-hs` `main` `4ced2f0`: [`packages/peg-runtime/src/Peg/Runtime/Internal.hs`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs)（224-240, 380-399, 533-547, 621-639, 2089-2090 行）、[`packages/peg-runtime/src/Peg/Runtime/Position.hs`](../../packages/peg-runtime/src/Peg/Runtime/Position.hs)（17-22, 54-58 行）、[`packages/peg-runtime/src/Peg/Runtime/Cbor/Direct.hs`](../../packages/peg-runtime/src/Peg/Runtime/Cbor/Direct.hs)（466-475 行）、[`packages/peg-runtime/src/Peg/Runtime/Json.hs`](../../packages/peg-runtime/src/Peg/Runtime/Json.hs)（173-181 行）、2026-12-19 参照。
- [P2] `mimoid` `9acdc6e`（履歴）および `1a5382d`: `crates/mimoid-native/src/aarch64.rs`（2360-2363 行 / 2398-2401 行）、`languages/haskell/src/infer.rs`（2964, 3306-3307 行 / 3206, 3563-3564 行）、`languages/haskell/src/lower.rs`（1598-1615 行 / 1930-1945 行）、[ADR 0131](https://github.com/tett23/mimoid/blob/main/docs/adr/0131-auto-force-ffi-return-and-reclaim-remaining-parser-heap.md)、[ADR 0132](https://github.com/tett23/mimoid/blob/main/docs/adr/0132-support-ghc-io-and-cbor-direct-for-parser-speedup.md)、[ADR 0136](https://github.com/tett23/mimoid/blob/main/docs/adr/0136-haskell-pattern-guards-pattern-synonyms-and-view-patterns.md)、[ADR 0137](https://github.com/tett23/mimoid/blob/main/docs/adr/0137-system-directory-and-io-error-for-peg-grammar.md)、[ADR 0139](https://github.com/tett23/mimoid/blob/main/docs/adr/0139-peg-hs-pure-stdlib-symbols.md)、[ADR 0140](https://github.com/tett23/mimoid/blob/main/docs/adr/0140-standalone-native-host-dispatch-bs-io-and-lib-api.md)、2026-12-19 参照。
- [P3] 既存再計測記録: [2026-12-19-mimoid-0131-0132-rebench.md](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md)、2026-12-19 参照。
- [P4] 既存ボトルネック調査: [2026-12-18-mimoid-parser-bottleneck.md](2026-12-18-mimoid-parser-bottleneck.md) および [ADR 0152](../adr/0152-encode-pure-cbor-directly-from-green-tree.md)、2026-12-19 参照。
- [P5] `9acdc6e` 調査の生ログと検証スクリプト: `/tmp/peg-hs-investigate-2026-12-19/noctx_9acdc6e_verify.log`、`/tmp/peg-hs-investigate-2026-12-19/src_force.mcore`、`/tmp/peg-hs-investigate-2026-12-19/task2_same_time.log`、`/tmp/peg-hs-investigate-2026-12-19/parity_all_1256.json`、`/tmp/peg-hs-investigate-2026-12-19/parity_cbor_1256.json`、`/tmp/peg-hs-investigate-2026-12-19/other_grammars_nodirect.log`、`/tmp/peg-hs-investigate-2026-12-19/other_grammars_direct.log`、2026-12-19 採取。
- [P6] `1a5382d` 再計測の生ログと検証スクリプト: `/tmp/mimoid-rebench-1a5382d/bench_results_nodirect.txt`、`/tmp/mimoid-rebench-1a5382d/bench_results_direct.txt`、`/tmp/mimoid-rebench-1a5382d/bench_results_ghc.txt`、`/tmp/mimoid-rebench-1a5382d/sample_20k_direct.txt`、`/tmp/mimoid-rebench-1a5382d/noctx_1a5382d_verify.log`、`/tmp/mimoid-rebench-1a5382d/parity/recover_nodirect.txt`、`/tmp/mimoid-rebench-1a5382d/parity/parity_emet_3.txt`、`/tmp/mimoid-rebench-1a5382d/parity/parity_direct_1256.json`、`/tmp/mimoid-rebench-1a5382d/parity/other_grammars_nodirect.log`、`/tmp/mimoid-rebench-1a5382d/parity/other_grammars_direct.log`、2026-12-19 採取。
