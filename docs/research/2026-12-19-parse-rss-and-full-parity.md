# `20 KB parse` の RSS 増加原因、同一時刻比較、および `emet` 全件パリティ検証（2026-12-19）

## 概要

本調査は、`peg-hs`（`main` `4ced2f0`）と `mimoid`（`9acdc6e`）の組み合わせについて、先の [mimoid ADR 0131 および ADR 0132 再計測](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md) が限界として残した三つの問いと、初版の本調査に残っていた未検証項目を実測で検証した。
検証項目は、`20 KB parse` 反復計測で `ru_maxrss` が約 2.43 GB に達する原因の特定と修正検証、GHC `-O2` との同一時刻比較、および `emet` 全 1,256 件と `peg-hs` 内のラベル付き `%syntax` 文法群のパリティ確認である。

第一の問いである `20 KB parse` の RSS 増加原因は、`SyntaxError` の遅延フィールド `syntaxErrorPos`（[`Internal.hs:231`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L231)）が `posAt ctx`（[`Internal.hs:626`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L626)、[`637-638`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L637-L638)、[`2089`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L2089)）経由で `ctx` を捕捉して参照循環を作る点であると特定した。
`peghs_phase_parse` は `length errs` しか呼ばず `syntaxErrorPos` を評価しないため、循環回収を持たない `mimoid` の Perceus 参照カウントでは `ctx` が 1 回あたり正確に 183,339,784 B（2 B の構文エラー入力 `081e5307b4da6cd4.emet` でも 483,568 B）残留する。
`Internal.hs:626` および `Internal.hs:2089` のみを一時コピー上で修正して `!inp` と `!ls` のみを捕捉させ、`mimoid` `9acdc6e` で再ビルドしたところ、`20 KB parse` は 1 回、2 回、6 回のいずれでも `final_heap_in_use=0`（入力 `ByteString` も含めて完全解放）、6 回連続の `ru_maxrss` は 440,729,600 B（無変更 `9acdc6e` の 2,429,681,664 B 比 -81.9%、単発比 +0.76%）に収まった。
また、`src_force`（`posLine` のみ評価）が 183,368,568 B/iter 残留し続けた原因も、`mimoid` `9acdc6e` の `infer.rs:3306-3307` と `lower.rs:1598-1602` の二点により `Pos` の `!Int` 注釈が失われ、未評価の `posColumn` サンクが `ctxInput` 経由で `ctx` を保持し続けるためと特定した。

第二の問いである GHC `-O2` との同一時刻比較は、計測時間帯のホスト負荷が 30.70 から 52.36 と高く、低負荷での壁時計時間比較は未達成に終わった。
一方、負荷変動に強い `instructions retired` の単発比は、`4 KB` で除外構成が 42.1 倍（18,351,844,601 対 436,291,547）、`Direct.hs` 有効構成が 50.2 倍（18,276,279,143 対 364,291,914）、`20 KB` で除外構成が 42.8 倍（72,659,828,112 対 1,697,895,142）、`Direct.hs` 有効構成が 62.6 倍（71,618,505,806 対 1,143,658,520）であった。
また、`mimoid` 側の `instructions retired` は前回再計測と -0.09% から +0.85% の範囲で一致した。

第三の問いであるパリティ試験は、`emet` 全 1,256 フィクスチャ（`code=0` が 1,180 件、`code=1` が 76 件、`code=2` が 0 件、合計 CBOR 27,207,240 B）について、`peghs_parse_cbor_direct` と `peghs_parse_cbor_cst` の双方で 1,256 件中 1,256 件すべてが終了コードと出力 CBOR バイト列まで完全一致した。
さらに、`peg-hs` 内の既定 `%syntax` 14 文法に対しても `scripts/test-entry-parity.sh --mimoid`（`Direct.hs` 除外）および `Direct.hs` 有効構成の双方を実行し、ラベル付き 7 文法で各 70 件（合計 140 件）すべてが完全一致し、ラベル無し 7 文法は `parseSyntaxRecover` 未定義のためスキップされた。

## 測定経路

三つの検証では、既存の `mimoid` `9acdc6e` 静的ライブラリ実行バイナリ（`/tmp/mimoid-rebench-0132/`）を再利用しつつ、一時ワークツリーで再ビルドした `mimoid-hs` `9acdc6e` による修正検証、GHC 9.10.3 `-O2` 比較バイナリ、および一括パリティスクリプトを `/tmp/peg-hs-investigate-2026-12-19/` に置いた。

```mermaid
flowchart TD
  Src["emet 入力と peg-hs 既定文法"] --> T1["検証 1: __mimoid_heap_in_use と mcore 診断"]
  Src --> T2["検証 2: 同一時刻比較（N=5, time -l）"]
  Src --> T3["検証 3: 全件パリティ（Direct / 純粋 CBOR / 7 文法）"]
  T1 --> C1["参照循環と mimoid の strict_fields 欠落を特定"]
  C1 -.-> Fix["src_noctx を mimoid 9acdc6e で再ビルド"]
  Fix --> Zero["20 KB parse 1/2/6 回で final_heap_in_use=0"]
  T2 --> M2["GHC -O2 対 mimoid 9acdc6e（除外 / Direct）"]
  T3 --> M3["emet 1,256x2 一致 / 7 文法 70x2 一致"]
```

## 環境と方法

計測対象のリポジトリ版、実行環境、およびツールは次のとおりである。

- `peg-hs`: `main` `4ced2f0`（ソースコードは無変更）。`peg-hs` CLI は GHC 9.10.3 ビルド済みの `dist-newstyle/build/aarch64-osx/ghc-9.10.3/peg-cli-0.1.0.0/x/peg-hs/build/peg-hs/peg-hs` を使用した。なお、`/tmp/mimoid-rebench-0132/bench_direct_entry/src/Peg` と `packages/peg-runtime/src/Peg` に差分が無いことを `diff -rq` で確認した。
- `mimoid`: 既存比較と全件パリティ試験には `9acdc6e` でビルド済みの `/tmp/mimoid-rebench-0132/bench/bench`（`Direct.hs` 除外）と `/tmp/mimoid-rebench-0132/bench_direct_entry/bench_direct`（`Direct.hs` 有効）を再利用した。一時修正 `src_noctx` の再ビルド、最小再現 `Cycle3` から `Cycle5`、および `peg-hs` 既定文法パリティには、一時ワークツリー `/Users/tett23/repositories/src/github.com/tett23/mimoid/.worktrees/rebench-9acdc6e`（`LIBPEGHS_DIR=.../mimoid/languages/.libpeghs/7b924e0`）でビルドした `mimoid-hs` `9acdc6e` を使用し、完了後にその一時ワークツリーだけを削除した。初回の切り分け比較（`src_orig`、`src_force`、`src_noctx` の三者比較および `src_force.mcore`）のみ、手元にあった `mimoid/languages/haskell/target/release/mimoid-hs`（2026-12-18 20:43 ビルド、`mimoid` [ADR 0131](https://github.com/tett23/mimoid/blob/main/docs/adr/0131-auto-force-ffi-return-and-reclaim-remaining-parser-heap.md) と [ADR 0132](https://github.com/tett23/mimoid/blob/main/docs/adr/0132-support-ghc-io-and-cbor-direct-for-parser-speedup.md) 反映前）を使用した。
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

さらに、`mimoid` `9acdc6e` が `Pos` の `!Int` 注釈を落として `LetThunk` にする原因として、フロントエンドの二箇所のバグを確認した。

- `languages/haskell/src/infer.rs:3306-3307` の `FieldDecl` 検査は `fd.has_token("!") || fd.collect_text().trim_start().starts_with('!')` を使っており、レコードフィールド構文（`posLine :: !Int`）の `!` を検出できない。
- `languages/haskell/src/lower.rs:1598-1602` の `build_con` は `name.split_once('.')` で `prog.ctors`（`infer.rs:2964` が `(c.module.clone(), c.name.clone())` をキーに登録）を引いており、`"Peg.Runtime.Position.Pos"` のようなドット入りモジュール名を `("Peg", "Runtime.Position.Pos")` と誤分割して全 `strict_fields` を取りこぼす。

最小再現 `Cycle5.hs`（`mimoid` `9acdc6e` でビルド、要素数 10,000 のリストを `ctx` に保持）で `posLine` のみ、`posColumn` のみ、および双方を評価したところ、`t_line` は `delta=704 B`（`ctxInput` 側が残留）、`t_col` は `delta=640,528 B`（`ctxLines` 側が残留しリストも評価済みで残留）、`t_both` は `delta=0 B` となり、機構を完全に再現した。

続いて、`src_noctx`（`Internal.hs:626` と `Internal.hs:2089` の 2 箇所で `!inp = ctxInput ctx` と `!ls = ctxLines ctx` を束縛して `posIn inp ls ...` を渡す）を `mimoid` `9acdc6e` で再ビルドし、`Direct.hs` 有効構成と除外構成の双方で計測した結果は次のとおりである。

| 構成と計測 | 呼び出し回数 | `ru_maxrss` (B) | `peak memory footprint` (B) | `final_heap_in_use` (B) |
| --- | ---: | ---: | ---: | ---: |
| `diag_noctx_direct parse` `20 KB` | 1 | 437,452,800 | 未採取 | 0 |
| `diag_noctx_direct parse` `20 KB` | 2 | 440,713,216 | 未採取 | 0 |
| `diag_noctx_direct parse` `20 KB` | 6 | 440,713,216 | 未採取 | 0 |
| `diag_noctx_direct parse` `2 B` | 2 | 13,205,504 | 未採取 | 0 |
| `diag_noctx_direct parse` `4 KB` | 2 | 471,252,992 | 未採取 | 0 |
| `diag_noctx_direct direct` `20 KB` | 2 | 442,384,384 | 未採取 | 0 |
| `bench_noctx_direct parse` `20 KB`（`time -l`） | 1 | 437,420,032 | 427,475,664 | 未採取 |
| `bench_noctx_direct parse` `20 KB`（`time -l`） | 2 | 440,696,832 | 430,686,928 | 未採取 |
| `bench_noctx_direct parse` `20 KB`（`time -l`） | 6 | 440,729,600 | 430,719,696 | 未採取 |
| `bench_noctx_excl parse` `20 KB`（`time -l`） | 1 | 437,452,800 | 427,475,664 | 未採取 |
| `bench_noctx_excl parse` `20 KB`（`time -l`） | 2 | 440,713,216 | 430,686,928 | 未採取 |
| `bench_noctx_excl parse` `20 KB`（`time -l`） | 6 | 440,729,600 | 430,703,312 | 未採取 |

`mimoid` `9acdc6e` 上の `src_noctx` では、`mimoid` [ADR 0131](https://github.com/tett23/mimoid/blob/main/docs/adr/0131-auto-force-ffi-return-and-reclaim-remaining-parser-heap.md) 反映前の版に残っていた 1 回あたり 11,896 B（および入力長を合わせた 32,376 B）の残留も完全に消滅し、`20 KB`、`4 KB`、`2 B` のすべてで毎回 `final_heap_in_use=0`（`20 KB` は `h_before=20480` から `h_after=0`）になった。
`20 KB parse` の 6 回連続 `ru_maxrss` は `Direct.hs` 有効構成と除外構成の双方で 440,729,600 B（無変更 `9acdc6e` の 2,429,681,664 B / 2,429,534,208 B 比で -81.9%、単発比 +0.76% / +0.75%）へ縮小した。
さらに `20 KB direct` の 2 回実行 `ru_maxrss` も 503,152,640 B から 442,384,384 B（-12.1%）へ低下した。
パリティ確認では、`bench_noctx_direct` の `empty.txt`（`code=0`, 121 B）、`2 B`（`code=1`, 1,071 B）、`4 KB`（`code=0`, 651,137 B）、`20 KB`（`code=1`, 6,637,137 B）、および `Boundary/*` 全 8 ファイル（`code=0` 2 件、`code=1` 3 件、`code=2` 3 件を `Boundary.tsv` および CLI と照合）のすべてで完全一致した。

### 2. `mimoid` `9acdc6e` と GHC `-O2` の同一時刻比較

本比較の開始時は `2026-12-19T12:08:33Z`（ロードアベレージ `30.70 39.78 34.46`、上位プロセスに `WindowServer` 92.3%、`adr0064-08362b998846fe5a` 78.1%、`OBS` 43.2%、`rustc` 複数本、`VCam` 30.7%、`golem` 29.4%）、終了時は `2026-12-19T12:26:16Z`（ロードアベレージ `52.36 64.66 52.01`、上位プロセスに `WindowServer` 97.6%、`ghc-9.10.3` 5 本以上、`rustc` 複数本）であった。

単発実行（`/usr/bin/time -l`、ウォームアップ無し）における負荷耐性の高い指標の比較は次のとおりである。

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

最初に 20 ファイルでスループットを計測したところ、4 並列で 1.445 秒（20 件すべて一致）であったため、`peghs_parse_cbor_direct` と `peghs_parse_cbor_cst` の双方で全 1,256 ファイルを検証した。

| 対象と経路 | 対象総数 | 実行数 | 一致 | 不一致 | タイムアウト / スキップ | 所要時間 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `emet` 全件 `peghs_parse_cbor_direct` | 1,256 | 1,256 | 1,256 | 0 | 0 / 0 | 171.343 s |
| `emet` 全件 `peghs_parse_cbor_cst` | 1,256 | 1,256 | 1,256 | 0 | 0 / 0 | 180.001 s |

`emet` 全 1,256 件の終了コード内訳は、`code=0` が 1,180 件、`code=1` が 76 件、`code=2` が 0 件であった。
出力 CBOR バイト列の合計は 27,207,240 B（25.95 MiB）、最小は 755 B（`0fcc0755840ecbd5.emet`）、最大は 6,637,137 B（`92b581dc8bb18a45.emet`）であった。

続いて、`peg-hs` 内の既定 `%syntax` 14 文法（`packages/peg-codegen/test/fixtures/*.hpeg` および `packages/peg-clib/test/grammars/*.hpeg`）について、`Direct.hs` 除外構成（`scripts/test-entry-parity.sh --mimoid`）と `Direct.hs` 有効構成（`test_direct_grammars.sh`）を検証した結果は次のとおりである。

| 構成 | 対象文法数 | 検証文法数 | スキップ文法数 | 総パース数 | 一致 / 失敗 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `Direct.hs` 除外（`peghs_parse_cbor_cst`） | 14 | 7 | 7 | 70 | 70 / 0 |
| `Direct.hs` 有効（`peghs_parse_cbor_direct`） | 14 | 7 | 7 | 70 | 70 / 0 |

検証に通過したラベル付き 7 文法は、`DiscardSyntax`、`ExpectSyntax`、`Recover`、`RecoverInsert`、`RecoverLeft`、`RecoverVoidSyntax`、`UnitRepeatsSyntax`（各 10 パース、合計 70 パース）である。
スキップされた 7 文法は、`RunsSyntax`、`Syntax`、`TemplatesSyntax`、`UnicodeSyntax`、`UnitActionsSyntax`、`UnitsSyntax`、`UntypedSyntax` であり、いずれもラベルを持たないため `peg-hs gen` が `parseSyntaxRecover` を生成しない（`build-mimoid-parser.sh` が `RunsSyntax` を拒否することも確認済み）。

## 詳細と再現

検証で生成したスクリプト、バイナリ、および生ログは `/tmp/peg-hs-investigate-2026-12-19/` に保存した。

- 検証 1 のプローブと出力: `diag_parse_rss.c`、`diag_parse_rss`、`verify_fix/`、`src_force.mcore`、`noctx_9acdc6e/`、`noctx_9acdc6e_verify.log`。
- 検証 2 のバイナリと生ログ: `ghc_bench/Main.hs`、`ghc_bench/ghc_bench`、`task2_same_time.log`。
- 検証 3 のスクリプトと結果ログ: `parity_bulk.py`、`parity_probe20.json`、`parity_all_1256.json`、`parity_cbor_and_codes.py`、`parity_cbor_1256.json`、`other_grammars_nodirect.log`、`test_direct_grammars.sh`、`other_grammars_direct.log`。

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

- 検証 2 の時間帯はロードアベレージが 30.70 から 52.36 まで上昇しており、他プロセスの `ghc-9.10.3` と `rustc` による CPU 競合が壁時計時間を大きく悪化させた。低負荷環境での壁時計時間比較は未取得である。
- `peg-hs` 本体（[`Internal.hs:626`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L626)、[`2089`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs#L2089)）への修正適用、および `mimoid` 側（`languages/haskell/src/infer.rs:3306-3307`、`languages/haskell/src/lower.rs:1598-1602`）への `strict_fields` 修正適用は本調査の対象外とした。
- `scripts/test-entry-parity.sh --mimoid` の既定対象外にある `%syntax` 文法（`packages/peg-grammar/grammar/PegSyntax.hpeg`、`conformance/bench/JsonRecover.hpeg`、`conformance/bench/Memo.hpeg`、`conformance/commonmark/Inline.hpeg`、`conformance/lua/Lua.hpeg`、`conformance/toml/Toml.hpeg` など）は未検証である。

## 参考文献

- [P1] `peg-hs` `main` `4ced2f0`: [`packages/peg-runtime/src/Peg/Runtime/Internal.hs`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs)（224-240, 380-399, 533-547, 621-639, 2089-2090 行）、[`packages/peg-runtime/src/Peg/Runtime/Position.hs`](../../packages/peg-runtime/src/Peg/Runtime/Position.hs)（17-22, 54-58 行）、[`packages/peg-runtime/src/Peg/Runtime/Cbor/Direct.hs`](../../packages/peg-runtime/src/Peg/Runtime/Cbor/Direct.hs)（466-475 行）、[`packages/peg-runtime/src/Peg/Runtime/Json.hs`](../../packages/peg-runtime/src/Peg/Runtime/Json.hs)（173-181 行）、2026-12-19 参照。
- [P2] `mimoid` `9acdc6e`: `crates/mimoid-native/src/aarch64.rs`（2360-2363 行）、`languages/haskell/src/infer.rs`（2964, 3306-3307 行）、`languages/haskell/src/lower.rs`（1598-1615 行）、[ADR 0131](https://github.com/tett23/mimoid/blob/main/docs/adr/0131-auto-force-ffi-return-and-reclaim-remaining-parser-heap.md)、[ADR 0132](https://github.com/tett23/mimoid/blob/main/docs/adr/0132-support-ghc-io-and-cbor-direct-for-parser-speedup.md)、2026-12-19 参照。
- [P3] 既存再計測記録: [2026-12-19-mimoid-0131-0132-rebench.md](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md)、2026-12-19 参照。
- [P4] 既存ボトルネック調査: [2026-12-18-mimoid-parser-bottleneck.md](2026-12-18-mimoid-parser-bottleneck.md) および [ADR 0152](../adr/0152-encode-pure-cbor-directly-from-green-tree.md)、2026-12-19 参照。
- [P5] 本調査の生ログと検証スクリプト: `/tmp/peg-hs-investigate-2026-12-19/noctx_9acdc6e_verify.log`、`/tmp/peg-hs-investigate-2026-12-19/src_force.mcore`、`/tmp/peg-hs-investigate-2026-12-19/task2_same_time.log`、`/tmp/peg-hs-investigate-2026-12-19/parity_all_1256.json`、`/tmp/peg-hs-investigate-2026-12-19/parity_cbor_1256.json`、`/tmp/peg-hs-investigate-2026-12-19/other_grammars_nodirect.log`、`/tmp/peg-hs-investigate-2026-12-19/other_grammars_direct.log`、2026-12-19 採取。
