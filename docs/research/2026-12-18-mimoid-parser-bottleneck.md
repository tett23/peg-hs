# mimoid でコンパイルした Emet パーサーのボトルネック調査（2026-12-18）

## 概要

[ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md) に基づき `mimoid`（`6d3f431`）でコンパイルした `Emet` パーサーが GHC `-O2` 比で 38 倍から 53 倍遅い原因を、フェーズ別実測、macOS `sample` によるプロファイリング、および `peg-hs` と `mimoid` のコード読解で特定した [P1]。
結論として、遅さの主因は `ChunkTable` の 32 ビット配列エミュレーション単体ではなく、次の三点の複合である。

1. `mimoid` の Haskell フロントエンドが `INLINE` プラグマを無視し、すべての非アトミックな引数や `let` 束縛をサンク（`LetThunk`）化し、さらに `UnboxedTuples` と `UnboxedSums` をヒープ上のボックス化オブジェクトとして確保するため、パース規則 1 回ごとに膨大な数のアロケーション、参照カウント（RC）更新、サンク強制、クロージャ呼び出しが発生している（プロファイル上のワーカー CPU 時間の約 70% 以上）。
2. `Peg.Runtime.Entry.parseCborCst` が中間 `Json` 木（`parseResultJson`）と `Data.ByteString.Builder` を経由して 651 KB（4 KB 入力時）から 6.64 MB（20 KB 入力時）の CBOR を出力しており、`OverloadedStrings` と `T.pack` が毎回 `[Char]` 経由で 1 バイトずつ `Text` を構築するため、JSON と CBOR の出力段が全体の 44%（4 KB 時）から 59%（20 KB 時）の壁時計時間を占めている。
3. `readWord32Array#` と `writeWord32Array#` のバイト単位ループはリーフ CPU 時間では 1% 未満だが、毎回 `ST` クロージャと `(# State# s, Word32# #)` ボックス化タプルを生成することで第一要因のアロケーション嵐を助長している。

## 測定経路と呼び出し構造

計測では、[ADR 0136](../adr/0136-compile-generated-parsers-with-mimoid.md) の経路を模した一時環境を `/tmp/mimoid-prof/` に構築し、入力バイト列から CBOR 出力までの処理を四つの段階に分離して比較した。

```mermaid
flowchart TD
  In["入力 ByteString（4,273 B / 20,000 B）"] --> Decode["1. decodeInput（UTF-8 検証）"]
  Decode --> Parse["2. parseSyntaxRecover（PEG パース＋CST 構築）"]
  Parse --> Json["3. parseResultJson（中間 Json 木＋位置計算）"]
  Json --> Cbor["4. renderCbor（Builder 2パス＋CBOR 出力）"]
  Parse -.->|"peghs_phase_parse: countGreen で強制"| MeasP["経過時間記録"]
  Json -.->|"peghs_phase_json: countJson で強制"| MeasJ["経過時間記録"]
  Cbor -->|"peghs_parse_cbor_cst: 全体"| MeasC["経過時間記録"]
```

## 環境と方法

計測環境と使用したリポジトリの版は次のとおりである。

- `peg-hs`: `7b924e0cf395b12bd7a2484c07a510199daa4201`（`Gen.hs` 生成には `dist-newstyle` 上の GHC 9.10.3 ビルド済み `peg-hs` を使用）。
- `mimoid`: ビルド済みバイナリは `eb4a510f805b639f2c557831c3b3d688da455ee3`（`languages/haskell/target/release/mimoid-hs`）を使用したが、`git diff 6d3f431..eb4a510` により `languages/haskell/` および `crates/mimoid-native/src/aarch64.rs` の Darwin 向けコード生成に差分が無いことを確認した。
- `emet`: 文法 `grammar/Emet.hpeg`（`563af19`）と入力 `tests/fixtures/adr0063/sources/a275c32349f9fcf0.emet`（4,273 B、構文エラー無し、CBOR 651,137 B）および `92b581dc8bb18a45.emet`（20,000 B、構文エラー有り、CBOR 6,637,137 B）。
- OS とハードウェア: macOS 27.0（arm64）、Apple clang（`-O2`）、GHC 9.10.3（`-O2`）。
- フェーズ別計測方法: `/tmp/mimoid-prof/phases/src/PegHsEntry.hs` に `peghs_phase_decode`、`peghs_phase_parse`（`countGreen` で `GreenNode` 全体を強制）、`peghs_phase_json`（`countJson` で `Json` 木全体を強制）、`peghs_parse_cbor_cst` を定義し、`mimoid-hs --emit staticlib` と `driver_phases.c`（64 MiB スタックの `pthread`、関数呼び出し前後を `clock_gettime(CLOCK_MONOTONIC)` で計測）で独立プロセス実行した。比較対象として同じロジックを GHC `-O2` でコンパイルした `ghc_phases` を計測した。ウォームアップ 1 回、本番は 4 KB 入力で 5 回、20 KB 入力で 3 回実行し、中央値を採用した。
- プロファイリング方法: `peghs_parse_cbor_cst` のみをエクスポートした `entry_orig` を 4 KB 入力で 3 回連続実行し、macOS の `sample <pid> 10 1 -mayDie` で 1 ms 間隔のコールスタックを `/tmp/mimoid-prof/sample_4k.txt` に採取した。

## フェーズ別実測

GHC `-O2` と `mimoid` における各段階のインプロセス経過時間（累積値、中央値）は次のとおりである。

| 入力 | フェーズ | 反復数 | GHC `-O2` 中央値 (ms) | mimoid 中央値 (ms) | 比 (mimoid / GHC) | mimoid 生ログ min..max (ms) |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `4 KB` (`a275c32349f9fcf0.emet`) | `decode` | 5 | 0.020 | 2.439 | 122.0x | 2.395..2.463 |
| `4 KB` (`a275c32349f9fcf0.emet`) | `parse` (`+ countGreen`) | 5 | 56.841 | 3,062.221 | 53.9x | 2,952.075..3,388.803 |
| `4 KB` (`a275c32349f9fcf0.emet`) | `json` (`+ countJson`) | 5 | 75.554 | 3,591.539 | 47.5x | 3,240.122..4,454.427 |
| `4 KB` (`a275c32349f9fcf0.emet`) | `cbor` (`parseCborCst` 全体) | 5 | 92.815 | 5,489.473 | 59.1x | 5,016.566..8,598.720 |
| `20 KB` (`92b581dc8bb18a45.emet`) | `decode` | 3 | 0.024 | 16.036 | 668.2x | 15.919..16.103 |
| `20 KB` (`92b581dc8bb18a45.emet`) | `parse` (`+ countGreen`) | 3 | 140.549 | 10,349.570 | 73.6x | 8,246.756..19,887.132 |
| `20 KB` (`92b581dc8bb18a45.emet`) | `json` (`+ countJson`) | 3 | 285.593 | 20,579.742 | 72.1x | 12,579.211..26,964.572 |
| `20 KB` (`92b581dc8bb18a45.emet`) | `cbor` (`parseCborCst` 全体) | 3 | 488.773 | 25,327.469 | 51.8x | 22,184.523..36,430.573 |

累積値の差分から見ると、`mimoid` では 4 KB 入力全体（5,489.47 ms）のうち `parse` 段が 3,062.22 ms（約 55.8%）、JSON と CBOR の出力段が 2,427.25 ms（約 44.2%）を占める。
20 KB 入力（25,327.47 ms）では構文エラー回復により CST と CBOR が 6,637,137 B まで肥大化するため、`parse` 段が 10,349.57 ms（約 40.9%）、JSON と CBOR の出力段が 14,977.90 ms（約 59.1%）に逆転する。
なお、単一の `peghs_parse_cbor_cst` 呼び出しを `sample` で観測した 4 KB 入力のコールツリーでは、`null errs`（パース部）が 3,800 サンプル（72.9%）、`renderCbor (parseResultJson ...)` が 1,413 サンプル（27.1%）であった。
この差は、`peghs_phase_parse` が `countGreen` で `GreenNode` 全体を強制するのに対し、`peghs_parse_cbor_cst` では `null errs` がエラーリストのみを強制するため、`GreenNode` の子要素の評価が `parseResultJson` と `renderCbor` の側へ遅延されるためである。

## プロファイル上位シンボル

4 KB 入力 3 回連続実行時のワーカースレッド（`Thread_139897179`、総計 7,201 サンプル、プロセスの物理メモリフットプリント 2.0 GiB）における `Sort by top of stack` の上位シンボルは次のとおりである。

| 順位 | シンボル | サンプル数 | 対ワーカー比 (%) | 分類 |
| ---: | --- | ---: | ---: | --- |
| 1 | `__mimoid_drop` | 1,424 | 19.8% | mimoid ランタイム（RC 解放） |
| 2 | `__mimoid_alloc` | 1,332 | 18.5% | mimoid ランタイム（ヒープ確保） |
| 3 | `_mimoid_force` | 682 | 9.5% | mimoid ランタイム（サンク強制） |
| 4 | `_mimoid_free_cell` | 572 | 7.9% | mimoid ランタイム（セル返却） |
| 5 | `__mimoid_dup` | 571 | 7.9% | mimoid ランタイム（RC 増加） |
| 6 | `_mimoid_dispatch` | 308 | 4.3% | mimoid ランタイム（クロージャ適用） |
| 7 | `<deduplicated_symbol>` | 293 | 4.1% | リンカ統合シンボル |
| 8 | `_mimoid_apply1` | 166 | 2.3% | mimoid ランタイム（1 引数適用） |
| 9 | `__mmap` | 54 | 0.7% | OS メモリ確保 |
| 10 | `Peg__Runtime__Internal__chunkLookupRes_` | 34 | 0.5% | パース（メモ表検索） |
| 11 | `Peg__Runtime__Internal__evalBody_` | 34 | 0.5% | パース（規則評価） |
| 12 | `Peg__Runtime__Internal__lam5073` | 33 | 0.5% | パース（規則評価クロージャ） |
| 13 | `_hs_io_readref` | 31 | 0.4% | `STRef` 読み取り |
| 14 | `Data__ByteString__Internal__lam2282` | 30 | 0.4% | バイト列コピー周辺 |
| 15 | `Prelude__foldr` | 26 | 0.4% | リスト畳み込み（`Text.pack` 等） |
| 16 | `GHC__ST__lam1295` | 24 | 0.3% | `ST` モナド束縛 |
| 17 | `Data__ByteString__Builder__writeChunks` | 23 | 0.3% | CBOR チャンク書き出し |
| 18 | `Data__Text__Internal__encodeChar` | 23 | 0.3% | `Text.pack` の UTF-8 符号化 |
| 23 | `GHC__Exts__readWord32Array_` | 22 | 0.3% | 32 ビット配列読み取り |
| 29 | `GHC__Exts__writeWord32Array_` | 17 | 0.2% | 32 ビット配列書き込み |

上位 8 個の `mimoid` ランタイム関数（`__mimoid_drop` から `_mimoid_apply1`、ただし `<deduplicated_symbol>` を除く）だけでワーカーサンプルの 5,055 / 7,201（70.2%）を占めている。
`chunkLookupRes_` や `evalBody_`、`readWord32Array_` などの関数自体のリーフ時間は 0.5% 以下だが、コールスタック上は `evalBody_` の深い再帰鎖が上記の RC、アロケータ、およびサンク強制を大量に呼び出している構造になっている。

## コード根拠

プロファイルで観測した各ボトルネックは、`peg-hs` と `mimoid` の実装と以下の箇所で一致する。

### 1. サンク化、`UnboxedTuples` のヒープ確保、`INLINE` 無視

`Peg.Runtime.Internal` は、`{-# INLINE evalBody# #-}`（`packages/peg-runtime/src/Peg/Runtime/Internal.hs:1347`）、`{-# INLINE chunkLookupRes# #-}`（`Internal.hs:1194`）、`{-# INLINE memo #-}`（`Internal.hs:1467`）に依存し、内部状態を `ST` と `(# State# s, Res# a, Failure, ErrSlice, IntSet #)` などの非ボックス化タプルおよび非ボックス化直和で受け渡す。
GHC `-O2` ではこれらがインライン展開とレジスタ渡しによりゼロアロケーションで実行される。

これに対し、`mimoid` は以下の仕様によりすべての呼び出しでヒープ確保と RC 更新を発生させる。

- `INLINE` プラグマはコメントとして無視される（[mimoid ADR 0120](https://github.com/tett23/mimoid/blob/main/docs/adr/0120-peghs-0136-parser-compilation.md) の「実装しないこと」）。
- `languages/haskell/src/lower.rs:15` および `1025-1033` の `delay` は、アトミックでないすべての関数引数、コンストラクタフィールド、`let` 束縛を `LetThunk` で遅延評価し、参照箇所で `__mimoid_force` を呼ぶ。
- `languages/haskell/src/lower.rs:639-657` の `utuple_ctor` と `usum_ctor` は、`UnboxedTuples` と `UnboxedSums` を標準のヒープコンストラクタ `_UTupleN` と `_USumK_I` として確保する。
- `languages/haskell/lib/GHC/ST.hs:12-26` は `ST s a` をクロージャ `State# s -> (# State# s, a #)` として実装しており、`evalBody#`（`Internal.hs:1352-1391`）が 1 回の規則評価で 6 回から 10 回呼び出す `runST#` のたびにクロージャと `_UTuple2` が確保される。
- `crates/mimoid-native/src/aarch64.rs:939-1050, 1409-1510, 1975-2030` において、`__mimoid_alloc`（フリーリスト取得時のゼロクリアを含む）、`__mimoid_dup`、`__mimoid_drop`、`__mimoid_force` が高頻度で呼ばれる。

### 2. JSON と CBOR 出力段の文字列変換と 2 パス Builder

`Peg.Runtime.Entry.parseCborCst`（`packages/peg-runtime/src/Peg/Runtime/Entry.hs:59-60`）は、`Peg.Runtime.Cbor.Direct` を使わず、`parseResultJson`（`packages/peg-runtime/src/Peg/Runtime/Json.hs:98-104`）で中間 `Json` 木を作ってから `Peg.Runtime.Cbor.renderCbor`（`packages/peg-runtime/src/Peg/Runtime/Cbor.hs:41-42`）を呼ぶ。

- `syntaxJson`（`Json.hs:115-147`）は、CST の全ノードと全トークンで `"type"`、`"rule"`、`"token"`、`"kind"`、`"label"`、`"range"`、`"children"` などの `OverloadedStrings` リテラルと `nameOfSyntaxKind`（`Gen.hs:1230` から `Internal.hs:2007-2008` の `labelText = T.pack`）を実行する。
- `mimoid` の `Data.Text.pack`（`languages/haskell/lib/Data/Text.hs:43-44`）は `fromUtf8Bytes (P.foldr encodeChar [] s)` を実行し、`fromBytes`（`languages/haskell/lib/Data/ByteString/Internal.hs:56-62`）が `[Int]` の長さを測った後に `pokeAll` で 1 バイトずつ `prim'bytesSet` を呼ぶ。
- `renderCbor` が使う `Data.ByteString.Builder`（`languages/haskell/lib/Data/ByteString/Builder.hs:52-109`）は、`BAppend` 木を構築してから `calcLen` と `writeChunks` の 2 パスで走査し、`BBytes` のコピー（`ByteString/Internal.hs:43-54` の `copyBytes`）も 1 バイト単位のループで実行する。

### 3. `GHC.Exts` プリミティブのバイト単位エミュレーション

`mimoid` の `languages/haskell/lib/GHC/Exts.hs:182-208` は、`readWord32Array#` と `writeWord32Array#` を `prim'bytesGet` と `prim'bytesSet` の 4 回呼び出しとビット演算で実装している。
同様に、`copyMutableArray#`（`139-147`）、`setByteArray#`（`163-170`）、`copyMutableByteArray#`（`172-180`）も 1 要素ずつの再帰ループで実装されており、`readArray#` や `readSmallArray#`（`130-131, 152-153`）も呼び出しごとに `(# s, v #)` を割り当てる。

## 改善方針の候補

計測結果とコード根拠から、効果が高いと見込まれる改善方針の候補を影響度順に挙げる（効果の定量値は未検証）。

1. **直接 CBOR 符号化経路の有効化と文字列定数の共有（`peg-hs` 側、`Emet` 4 KB で最大約 44%、20 KB で最大約 59% の出力段を削減候補）**:
   `Peg.Runtime.Entry.parseCborCst` が中間 `Json` 木と `Text.pack` を経由せず、`Peg.Runtime.Cbor.Direct` 相当の直接バイト列生成（および `"type"` や `nameOfSyntaxKind` 等の定数 UTF-8 バイト列の静的共有）を使えるようにする。
2. **コンパイル時定数 `Text` リテラルと `Builder` 最適化（`mimoid` 側）**:
   `Data.Text.pack` の文字列リテラルや `Data.ByteString.Internal.copyBytes` を、1 バイトずつのループではなくネイティブ `memcpy` や静的バイトリテラルへ直接展開する。
3. **`INLINE` 展開、正格化（Strictness）、および `UnboxedTuples` の非ボックス化（`mimoid` 側、全体の 70% 以上を占める RC、アロケータ、およびサンク負荷の根本対策）**:
   `INLINE` プラグマの展開、`UnboxedTuples` / `UnboxedSums` の多値返しまたはスタック割り当て、および `delay` による過剰な `LetThunk` 生成を抑える正格性解析を導入し、パーサー中核ループ（`evalBody#`、`chunkLookupRes#`、`ST`）のヒープ確保と RC 更新を削減する。
4. **配列および 32 ビットワード演算のネイティブ `PrimOp` 化（`mimoid` 側）**:
   [mimoid ADR 0120](https://github.com/tett23/mimoid/blob/main/docs/adr/0120-peghs-0136-parser-compilation.md) が後続課題とした `readWord32Array#`、`writeWord32Array#`、および `copyMutableByteArray#` の単一 `PrimOp` 化を行う。ただし、本調査のプロファイルによれば、上記 1 から 3 の解消が先行しない限り全体時間への寄与は限定的である。

## `mimoid` 側の変更による高速化提案

`mimoid`（`6d3f431`）の一次根拠に基づき、`mimoid` 側の変更によって高速化できる施策を優先度順にまとめる。

| 優先度 | 施策 | 主な変更対象（`file:line`） | 期待効果 | トレードオフ |
| ---: | --- | --- | --- | --- |
| 1 | `INLINE` プラグマ対応とインライン展開の緩和 | `languages/haskell/src/program.rs:280-297`、`languages/haskell/lib/GHC/Exts.hs:226-227`、`crates/mimoid-ir/src/mcore.rs:7759-7830` | モナド合成と `ST` 境界のクロージャ生成を解消し、後続最適化の前提を作る | 生成コードサイズとコンパイル時間が増大する |
| 2 | プリミティブ演算と正格式への `LetThunk` 回避 | `languages/haskell/src/lower.rs:511-520, 1025-1033, 1061-1068` | パース 1 ステップごとのサンク確保（18.5%）と強制（9.5%）の大半を削減 | 正格性判定の誤りによる早期例外や無限ループのリスク（`Int#` や `!` 指定は安全） |
| 3 | `UnboxedTuples` / `UnboxedSums` と `State# s` の非ボックス化 | `languages/haskell/src/lower.rs:639-657`、`languages/haskell/lib/GHC/ST.hs:12-26` | `runST#`、`evalBody#`、および配列読み取りごとの `_UTupleN` 確保と直後の `drop` を消滅 | バックエンドの多値返しまたは幽霊型消去の実装コストが増える |
| 4 | `Data.Text` と `ByteString.Builder` の一括処理 | `languages/haskell/lib/Data/Text.hs:43-44`、`Data/Text/Encoding.hs:19-30`、`Data/ByteString/Internal.hs:43-62`、`Data/ByteString/Builder.hs:52-109` | 出力段（4 KB で 44.2%、20 KB で 59.1%）と `decodeInput`（122x から 668x）を短縮 | 文字列リテラルの静的 UTF-8 化に `OverloadedStrings` 認識の拡張が要る |
| 5 | Perceus RC 削減と未解放メモリ原因の解消 | `crates/mimoid-ir/src/mssa.rs:55, 788-793, 823-830`、`crates/mimoid-native/src/aarch64.rs:1025-1036, 1417-1467, 1623-1693` | `__mimoid_drop`（19.8%）、`__mimoid_dup`（7.9%）、1.48 GiB/回のメモリ消費を削減 | スレッドローカル高速化とゼロクリア省略の安全性検証が要る |
| 6 | 32 ビット配列および一括コピーのネイティブ `PrimOp` 化 | `languages/haskell/lib/GHC/Exts.hs:139-208`、`crates/mimoid-ir/src/mcore.rs` | `ChunkTable` の 4 バイト分解ループとバイト単位コピーを単一命令へ置換 | MCOR 仕様と全 7 バックエンドへの変更が要る（[mimoid ADR 0120](https://github.com/tett23/mimoid/blob/main/docs/adr/0120-peghs-0136-parser-compilation.md) 参照） |

1. **`INLINE` プラグマ対応と `inline_small_funcs` の緩和（優先度 1）**:
   現在の `program.rs:280-297` は `{-# INLINE ... #-}` を展開指示として扱わず、`lib/GHC/Exts.hs:227` の `inline` も恒等関数となっている。さらに `mcore.rs:7759-7830` の `inline_small_funcs` は、ノード数 32 以下（`expr_node_count <= 32`）、非再帰、`Purity::PartialPure` 以下、かつ引数数完全一致に限定されているため、`evalBody#` や `chunkLookupRes#`、`memo` が一切展開されない。`INLINE` 指定関数のサイズ上限を緩和し、部分適用後の展開も許すことで、`ST` 境界やパーサーコンビネータの多段呼び出しを平準化できる。
2. **プリミティブおよび正格式への `LetThunk` 回避（優先度 2）**:
   `lower.rs:511-520` の `is_atomic` が変数とリテラル等に限られるため、`lower.rs:1025-1033` の `delay` がスカラー演算（`+#`、`and#` 等）や正格（`!`）指定のある引数まで `LetThunk` で包んでいる。unboxed 型（`Int#`、`Word#`、`Word32#`）、プリミティブ演算、および正格注釈付き束縛を正格評価（`Let`）へ切り替えることで、サンク生成と `_mimoid_force` 呼び出しを直接減らせる。
3. **`UnboxedTuples` / `UnboxedSums` と `State# s` の非ボックス化（優先度 3）**:
   `lower.rs:639-657` は `(# State# s, a #)` 等をヒープオブジェクト `_UTupleN` として確保し、`GHC/ST.hs:12-26` の `ST` モナドが毎回それを構築および分解している。幽霊型 `State# s` を消去し、小規模な非ボックス化タプルと直和をレジスタまたはスタック上の多値返しにすることで、`runST#` や配列読み取りに伴うヒープ確保を解消できる。
4. **`Data.Text` と `Data.ByteString.Builder` の一括処理（優先度 4）**:
   `Data/Text.hs:43-44` の `pack` は文字列リテラルごとに `foldr encodeChar []` と `fromBytes`（`ByteString/Internal.hs:56-62`）の 1 バイトずつ書き出しを行う。リテラル文字列のコンパイル時 UTF-8 バイト列化、`copyBytes`（`ByteString/Internal.hs:43-54`）の `memcpy` 化、および `Builder`（`ByteString/Builder.hs:52-109`）の単一バッファ直書きにより、出力段と `decodeInput` の時間を大幅に短縮できる。
5. **Perceus RC 削減と未解放メモリ原因の解消（優先度 5）**:
   `mssa.rs:788-793` に `borrowed_params` 推論があるものの、サンクとクロージャのキャプチャ（`aarch64.rs:1955, 1969, 2008`）で毎回 `__mimoid_dup` が走る。優先度 1 から 3 と連動して借用範囲を広げつつ、フリーリスト取得時の全ゼロクリアループ（`aarch64.rs:1025-1036`）の最小化と、実行終了後に約 1.48 GiB 分のセルが解放されず残存する原因の解消を進める。
6. **32 ビット配列および一括コピーのネイティブ `PrimOp` 化（優先度 6）**:
   `GHC/Exts.hs:139-208` の `readWord32Array#` や `writeWord32Array#`、`copyMutableByteArray#` を単一の `PrimOp` へ置き換える。ただし現在のプロファイルではこれら自体のリーフ時間は 1% 未満であるため、優先度 1 から 5 を先行させた後に実施するのが効果的である。

## 追加調査の結果と残る問い

前回の調査で未確認だった限界について追加計測と検証を行い、次の三点を確認した。

- **`countGreen` と `countJson` 走査の分離（4 KB 入力、N=5 中央値）**:
  `countGreen` を 1 回呼ぶ `peghs_phase_parse`（2,640.40 ms、min 2,432.14 / max 3,024.12 ms）と 2 回呼ぶ `peghs_phase_parse2`（2,820.62 ms、min 2,702.28 / max 3,425.49 ms）の差分から、`countGreen` 1 回あたりの純粋な走査コストは約 180.2 ms（`parse` 段の約 6.8%）、純粋な `parseSyntaxRecover` は約 2,460 ms と特定した。`countJson` については 1 回（3,163.88 ms）と 2 回（3,004.21 ms）の差が測定ばらつきの範囲内に収まり、走査自体の負荷は限定的だった。
- **出力段の内訳と 20 KB で出力段比率が 59.1% へ増えた要因**:
  `sample_4k.txt` の出力段（1,413 サンプル）の内訳は、`calcLen` パス（長さ計算および遅延されていた `syntaxJson` と `encodeUtf8` の評価）が 812 サンプル（57.5%）、`writeChunks` パス（`BAppend` 走査、`copyBytes`、`_hs_io_bytesset`）が 601 サンプル（42.5%）であった。また、`peg-hs parse --interpret` で CST 要素数を数えたところ、4 KB 入力（4,273 B）は `rule` 3,700、トークン 2,403、`error` 0 の計 6,103 要素（CBOR 651,137 B）であるのに対し、20 KB 入力（20,000 B）は `rule` 40,002、トークン 20,000、`error` 1 の計 60,003 要素（CBOR 6,637,137 B）であった。入力サイズは 4.68 倍だが CST 要素数は 9.83 倍、CBOR サイズは 10.19 倍に達しており、出力段が要素数と出力長に比例して約 6.2 倍（2,427 ms から 14,978 ms）に増えた結果、`parse` 段（約 3.4 倍）を上回った。
- **メモリフットプリントの増加と時間悪化の検証**:
  `/usr/bin/time -l` で 4 KB 入力を実行したところ、最大 RSS は 1 回実行で 1,583,906,816 B（1.48 GiB、page reclaims 96,399）、2 回連続実行で 3,138,306,048 B（2.92 GiB、page reclaims 192,582）となり、1 回あたり約 1.55 GB ずつ線形増加していることを確認した。単発のフェーズ別最大 RSS は `decode` が 5.0 MB、`parse` が 1,182.2 MB、`json` が 1,478.0 MB、`cbor` が 1,583.9 MB であり、確保されたセルの大部分が `parse` 段で生じている。`aarch64.rs:1623-1693` の `__mimoid_free_cell` は解放セルをフリーリストまたは `_munmap` へ返す実装を持つため、2 回目で page reclaims が約 2 倍に増えた事実は、`parse` 段で確保されたセルが解放されずに残存していることを示す。

なお、次の問いは今後の調査または実装段階に残る。

- 1 回あたり約 1.48 GiB のうち、どのオブジェクト（`ChunkTable` の `MutArray`、未評価サンク、クロージャ循環など）が解放されず残存しているかの具体的な特定。
- 上記 `mimoid` 側の各施策および `peg-hs` 側の直接 CBOR 経路を実装した場合の具体的な高速化倍率の実測。

## 参考文献

- [P1] [ADR 0136: 生成したパーサーを mimoid でコンパイルする経路を置く](../adr/0136-compile-generated-parsers-with-mimoid.md)、および [ADR 0136 三つのパーサーの性能計測](../benchmarks/2026-12-18-adr-0136-mimoid-parser.md)、2026-12-18 参照。
- [P2] [peg-hs `Peg.Runtime.Entry`](../../packages/peg-runtime/src/Peg/Runtime/Entry.hs)（`7b924e0`、39-60 行）、[`Peg.Runtime.Internal`](../../packages/peg-runtime/src/Peg/Runtime/Internal.hs)（1085-1535, 1700-1780, 2007-2008 行）、[`Peg.Runtime.Json`](../../packages/peg-runtime/src/Peg/Runtime/Json.hs)（98-147 行）、[`Peg.Runtime.Cbor`](../../packages/peg-runtime/src/Peg/Runtime/Cbor.hs)（41-80 行）、2026-12-18 参照。
- [P3] [mimoid ADR 0120](https://github.com/tett23/mimoid/blob/main/docs/adr/0120-peghs-0136-parser-compilation.md)（`6d3f431`）、`languages/haskell/src/program.rs`（280-297 行）、`languages/haskell/src/lower.rs`（15, 511-520, 639-657, 1025-1033, 1061-1068 行）、`languages/haskell/lib/GHC/Exts.hs`（125-227 行）、`languages/haskell/lib/GHC/ST.hs`（12-26 行）、`languages/haskell/lib/Data/Text.hs`（43-44 行）、`languages/haskell/lib/Data/Text/Encoding.hs`（19-30 行）、`languages/haskell/lib/Data/ByteString/Internal.hs`（43-62 行）、`languages/haskell/lib/Data/ByteString/Builder.hs`（52-109 行）、`crates/mimoid-ir/src/mcore.rs`（7759-7830 行）、`crates/mimoid-ir/src/mssa.rs`（55, 788-793, 823-830 行）、`crates/mimoid-native/src/aarch64.rs`（939-1050, 1409-1510, 1618-1693, 1955-2030 行）、2026-12-18 参照。
- [P4] 本調査の計測生ログおよびプロファイル出力: `/tmp/mimoid-prof/phase_bench.tsv`、`/tmp/mimoid-prof/sample_4k.txt`、`/tmp/mimoid-prof/phases2/`（2026-12-18 採取）。
