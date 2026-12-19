# ADR 0156: SyntaxError と Ctx の参照循環を断ちランタイムのホットパスを最適化する

Status: proposed

## 文脈

PR #260 の調査記録 [2026-12-19-parse-rss-and-full-parity.md](https://github.com/tett23/peg-hs/blob/0fdbaf89fc8fb4bebab9162c2c347d8614c4bd83/docs/research/2026-12-19-parse-rss-and-full-parity.md) は、`mimoid` 経路の `20 KB parse` 反復計測で `ru_maxrss` が約 2.43 GB に達する原因が `peg-runtime` 側の参照循環にあることを特定した。
`SyntaxError` の遅延フィールド `syntaxErrorPos` が `posAt ctx` 経由で `Ctx` 全体を捕捉し、`Ctx` の `ctxErrors` がその `SyntaxError` を保持するため、循環回収を持たない `mimoid` の Perceus 参照カウントでは `ctx` が解放されない。

同じ `1a5382d` の `20 KB direct` プロファイル（`sample_20k_direct.txt`）では、上位 8 シンボルを `mimoid` ランタイム関数が占めた直後に、`Peg__Runtime__Internal__chunkLookupRes_`（34 サンプル）と `Peg__Runtime__Internal__evalBody_`（31 サンプル）が `peg-hs` 側の最上位ホットシンボルとして現れた。
`chunkLookupRes#` と `evalBody#` はいずれも `packages/peg-runtime/src/Peg/Runtime/Internal.hs` 内にあり、GHC 経路と `mimoid` 経路の双方で実行される。

したがって、本 ADR は `peg-runtime` 本体に対して二つの変更を定める。
第一に、`SyntaxError` 構築箇所で `Ctx` 全体ではなく `!inp = ctxInput ctx` と `!ls = ctxLines ctx` のみを捕捉して参照循環を断つ。
第二に、`chunkLookupRes#`、`evalBody#`、および不要な `T.pack rawName` 束縛に対する局所的で検証可能な高速化を行う。

## 調査した事項

現行コード（`docs/proposal-adrs-0153-0154`、`e8c9fd9`）および PR #260 の調査記録（`0fdbaf89fc8fb4bebab9162c2c347d8614c4bd83`）から確かめた事実は次のとおりである。

### 1. SyntaxError と Ctx の参照循環（実証済み）

`packages/peg-runtime/src/Peg/Runtime/Internal.hs` では、次の構造が参照循環を形成している。

- `SyntaxError`（`Internal.hs:224-240`）の `syntaxErrorPos :: Pos`（`Internal.hs:231`）は正格化注釈（`!`）の無い遅延フィールドであり、行と列の計算を使用時まで遅延する意図がコメント（`Internal.hs:232-233`）に明記されている。
- `SyntaxError` を構築する箇所は `Internal.hs:626`（`wholeError`）と `Internal.hs:2089`（`labeledWith`）の 2 箇所であり、どちらも `posAt ctx from` または `posAt c i` を渡している。
- `posAt`（`Internal.hs:637-638`）は `posIn (ctxInput ctx) (ctxLines ctx)` と定義されているため、遅延サンクが `ctx :: Ctx r s` 全体を捕捉する。
- `Ctx`（`Internal.hs:380-400`）は `ctxInput :: !Text`（`381` 行目）、`ctxErrors :: !(STRef s ErrLog)`（`385` 行目）、および遅延フィールド `ctxLines :: LineIndex`（`397` 行目）を持つ。
- `labeledWith`（`Internal.hs:2090`）が生成した `SyntaxError` を `ctxErrors` に格納するため、`ctx -> ctxErrors (STRef) -> ErrLog -> SyntaxError -> thunk(posAt ctx from) -> ctx` の参照循環が成立する。
- `spanFrom`（`Internal.hs:1043`）と `currentError`（`Internal.hs:552-553`）も `posAt` を呼ぶが、`ctxErrors` へ格納されないため本循環は作らない。

PR #260 の調査記録で、`SyntaxError` の `syntaxErrorPos` を単純に強制するだけでは `mimoid` `1a5382d` 上で循環が切れないことも確認された。
`src_force`（`posLine` のみ評価）が 1 回あたり 183,368,568 B 残留した理由は、`mimoid` のフロントエンドが `Pos`（`packages/peg-runtime/src/Peg/Runtime/Position.hs:17-22`）の `!Int` 注釈を落とすためである。
具体的には、`mimoid` の `languages/haskell/src/infer.rs:3563-3564` がレコードフィールド構文の `!` を検出できず、`languages/haskell/src/lower.rs:1930-1934` が `"Peg.Runtime.Position.Pos"` を `split_once('.')` で誤分割して `strict_fields` を取りこぼす。
そのため、`posLine` だけを評価しても未評価の `posColumn` サンクが `ctxInput` 経由で `ctx` を保持し続ける。

これに対し、`Internal.hs:626` と `Internal.hs:2089` で `!inp = ctxInput ctx` と `!ls = ctxLines ctx` のみを捕捉させた `src_noctx` は、`mimoid` `1a5382d`（および履歴 `9acdc6e`）で参照循環を完全に解消した。

| 構成と計測（`mimoid` `1a5382d`） | 呼び出し回数 | 無変更 `ru_maxrss` (B) | `src_noctx` `ru_maxrss` (B) | 変化率 | `src_noctx` `final_heap_in_use` (B) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `diag_noctx_direct parse` `20 KB` | 1 | 未個別採取 | 437,518,336 | 該当なし | 0 |
| `diag_noctx_direct parse` `20 KB` | 2 | 未個別採取 | 440,778,752 | 該当なし | 0 |
| `diag_noctx_direct parse` `20 KB` | 6 | 未個別採取 | 440,778,752 | 該当なし | 0 |
| `diag_noctx_direct parse` `4 KB` | 2 | 未個別採取 | 471,236,608 | 該当なし | 0 |
| `diag_noctx_direct parse` `2 B` | 2 | 未個別採取 | 13,287,424 | 該当なし | 0 |
| `diag_noctx_direct direct` `20 KB` | 2 | 503,119,872 | 442,417,152 | -12.1% | 0 |
| `bench_noctx_direct parse` `20 KB`（`time -l`） | 6 | 2,429,665,280 | 440,778,752 | -81.9% | 未採取 |
| `bench_noctx_excl parse` `20 KB`（`time -l`） | 6 | 2,429,599,744 | 440,631,296 | -81.9% | 未採取 |

なお、`9acdc6e` 上の `bench_noctx_direct` は `empty.txt`（`code=0`）、`2 B`（`code=1`）、`4 KB`（`code=0`）、`20 KB`（`code=1`）、および `Boundary/*` 全 8 ファイル（`code=0` 2 件、`code=1` 3 件、`code=2` 3 件）で完全一致している。

### 2. ホットパスと Lean 抽出器の制約（コード読解による確認）

`1a5382d` の `20 KB direct` サンプル（`sample_20k_direct.txt`、`__ulock_wait` 3,316 サンプルを除く）における上位ワーカースレッドシンボルは次のとおりである。
上位 8 件は `__mimoid_drop`（887）、`__mimoid_alloc_uninit`（440）、`_mimoid_force`（382）、`_mimoid_free_cell`（364）、`__mimoid_dup`（246）、`<deduplicated_symbol>`（150）、`_mimoid_dispatch`（123）、`_mimoid_apply1`（77）であった。
続く 9 位と 10 位が `Peg__Runtime__Internal__chunkLookupRes_`（34）と `Peg__Runtime__Internal__evalBody_`（31）であった。

`Internal.hs` の `chunkLookupRes#` と `evalBody#` および周辺コードを読み、次の実装上の特徴を確認した。

- `chunkLookupRes#`（`Internal.hs:1194-1218`）は `ci` と `si` をボックス化 `Int` 上の `unsafeShiftR` と `.&.` で計算し（`1205-1206` 行目）、境界判定 `ci >= I# (sizeofMutableArray# arr)`（`1209` 行目）でも `sizeofMutableArray#` を一度 `Int` にボックス化している。また `ChunkTable`（`1152` 行目）は拡張時の差し替え用に `STRef s (TableState s)` を持つため、検索のたびに `runST# (readSTRef ref) s0`（`1207` 行目）を実行している。
- `evalBody#`（`Internal.hs:1347-1405`）は規則呼び出しのたびに `cfgCount` の分岐（`1350` 行目）、`ctxFail` の退避と初期化（`1352, 1354` 行目）、`ctxDepth` の読み込み（`1356` 行目）、`depth > 0` の二重分岐（`1358, 1375` または `1398` 行目）を実行する。さらに `cfgRecover` が真の場合は、エラーが起きない呼び出しでも `ctxErrors` を前後で 2 回読む（`1367, 1385` 行目）。
- `memo`（`Internal.hs:1470`）、`memoArg`（`1501`）、`nomemo`（`1538`）、`memoLR`（`1568`）、`iteration`（`1666`）、および `suffixes`（`1754`）は、いずれも `let name = T.pack rawName` を `cfgCount` の外で束縛している。`rg` で確認したところ、`name` の消費先は計数用の `countEval`（`1326` 行目）と `bumpEntries`（`1332` 行目）のみである（`expecting` の `2122` 行目は `ExpectedName` 用であり対象外）。

さらに、`verification/ExtractRuntimeCore.hs` が `Internal.hs` の該当行を行単位で完全一致照合していることも確認した。

- `verification/ExtractRuntimeCore.hs:926` は `Internal.hs:2089` の `err = SyntaxError (Just l) (i, I# j#) (posAt c i) expected msg` をそのまま照合し、`952` 行目で Lean 側へ翻訳している。
- `verification/ExtractRuntimeCore.hs:720-739` は `evalBody#` の本体を照合している。
- `verification/ExtractRuntimeCore.hs:800, 855, 1070, 1084` は `chunkLookupRes#` の呼び出し箇所を照合している。

したがって、`Internal.hs` の変更には `verification/ExtractRuntimeCore.hs` の更新と `verification/check.sh`（および `verification/check-runtime-core.sh`）の再確認が伴う。

なお、第 2 項に挙げた `chunkLookupRes#`、`evalBody#`、および `T.pack rawName` 遅延化による命令数と時間の削減効果は、本 ADR 作成時点では**未実測**である。

## 実装すること

### 1. SyntaxError 構築箇所での参照循環の解消（必須、実証済み）

`packages/peg-runtime/src/Peg/Runtime/Internal.hs` の 2 箇所（`wholeError` の `626` 行目と `labeledWith` の `2089` 行目）を変更し、`posAt ctx from` および `posAt c i` の代わりに `!inp = ctxInput ctx` と `!ls = ctxLines ctx` のみを捕捉した `posIn inp ls from` および `posIn inp ls i` を渡す。
`SyntaxError` の型定義と `syntaxErrorPos` の遅延性は変更しない。
これにより、エラーが起きた場合にのみ `ctxInput` と `ctxLines` を束縛し、エラーの無いパースでは `lineIndex` を評価しない性質を維持したまま、`ctx` 全体への参照を断つ。

あわせて、`verification/ExtractRuntimeCore.hs:926` および `952` 行目の照合規則を更新し、`verification/check-runtime-core.sh` と `verification/check.sh` が通る状態を保つ。

### 2. chunkLookupRes# の非ボックス化演算（効果は実装後に実測）

`packages/peg-runtime/src/Peg/Runtime/Internal.hs:1194-1218` の `chunkLookupRes#` を非ボックス化 `Int#` 演算へ書き換え、`ci#`、`si#` の計算（`uncheckedIShiftRA#`、`andI#`）および配列境界比較（`>=#`）で中間 `Int` ボックスを生成しないようにする。
`TableState` の差し替え可能性と `chunkInsert` / `pruneChunksBefore` の意味論、ならびに `chunkLookupRes#` の公開インタフェースは変更しない。

### 3. evalBody# と T.pack rawName 束縛の軽量化（効果は実装後に実測）

`memo`（`1470` 行目）、`memoArg`（`1501` 行目）、`nomemo`（`1538` 行目）、`memoLR`（`1568` 行目）、`iteration`（`1666` 行目）、および `suffixes`（`1754` 行目）で、`cfgCount (ctxConfig c)` が真の場合にのみ `T.pack rawName` を評価するよう整理する。
`evalBody#`（`1347-1405` 行目）は、`ctxDepth == 0` の通常経路で `IS.empty` と `IS.union` の余分な分岐と束縛を減らす構成にする（`ctxFail` の退避、初期化、復元は [ADR 0021](0021-error-recovery.md) および `verification/check-runtime-core.sh:61` の要件上維持する）。

第 2 項および第 3 項の変更については、`verification/ExtractRuntimeCore.hs` と関連する Lean 証明を同期したうえで、GHC `-O2` と `mimoid` `1a5382d` の双方で `instructions retired` と `ru_maxrss` を前後比較して `docs/benchmarks/` に記録する。
もし `20 KB direct` の `instructions retired` や経過時間で悪化が生じた変更は、採用せずに切り戻す判断をベンチマーク結果に基づいて行う。

## 実装しないこと

- `SyntaxError`（`Internal.hs:224-240`）の `syntaxErrorPos` を `!Pos` に変更しない（GHC での遅延評価契約に反し、`mimoid` では単独で機能しないため）。
- `spanFrom`（`Internal.hs:1043`）および `currentError`（`Internal.hs:552-553`）の `posAt` 呼び出しは `ctxErrors` と循環しないため本 ADR では変更しない（必要があれば別 ADR で扱う）。
- `ChunkTable` から `STRef` による動的拡張構造を取り除くデータ構造刷新や、`evalBody#` の `ctxFail` 意味論の変更は行わない。
- `expecting`（`Internal.hs:2121-2122`）の `T.pack rawName` は `ExpectedName` の値として使われるため対象外とする。
- `mimoid` リポジトリ側の `strict_fields` バグ修正（`languages/haskell/src/infer.rs:3563-3564`、`languages/haskell/src/lower.rs:1930-1934`）および Perceus RC やサンク評価の高速化は本リポジトリの対象外とする。
- Rust アリーナコード生成バックエンドの実装は [ADR 0154](0154-arena-backed-c-or-rust-codegen.md) で扱う。

## 型とデータ構造

公開型および `SyntaxError`、`Ctx`、`ChunkTable`、`Entry` のデータ型定義は変更しない。
変更後の `SyntaxError` 構築箇所の擬似差分は次のとおりである。

```haskell
-- wholeError (Internal.hs:626)
let !inp = ctxInput ctx
    !ls = ctxLines ctx
 in pure (SyntaxError failLabel (from, ctxLen ctx) (posIn inp ls from) expected msg)

-- labeledWith (Internal.hs:2089)
let !inp = ctxInput c
    !ls = ctxLines c
    expected = case local of
      Failure _ xs -> xs
      NoFailure -> S.empty
    err = SyntaxError (Just l) (i, I# j#) (posIn inp ls i) expected msg
```

`chunkLookupRes#` の非ボックス化版の型は既存のままとし、内部計算を `Int#` 演算へ置き換える。

```haskell
chunkLookupRes#
  :: ChunkTable s v
  -> Int
  -> State# s
  -> (State# s -> (# State# s, Res# a #))
  -> (v -> State# s -> (# State# s, Res# a #))
  -> (# State# s, Res# a #)
```

## 不変条件

- `I1`: 任意の有効な UTF-8 入力と任意の `%syntax` 文法について、`SyntaxError` の `syntaxErrorPos` を評価したときに得られる `Pos`（`posOffset`、`posLine`、`posColumn`）は、変更前の `posAt ctx` と完全に一致し、パース結果の CST、エラー一覧、終了コード、および CBOR 出力は変更前と 1 バイトも違わない。
- `I2`: `mimoid`（`1a5382d5de3ea2524eae9316a2e36bf46745b841`）上で `peghs_phase_parse` を実行したとき、`syntaxErrorPos` を評価しなくても、構文エラーありの入力（`2 B` および `20 KB`）とエラー無しの入力（`4 KB`）の双方で `final_heap_in_use=0` となり、反復実行（1 回、2 回、6 回）でヒープ残留が増加しない。
- `I3`: `cfgCount` が `False` のとき、`memo`、`memoArg`、`nomemo`、`memoLR`、`iteration`、および `suffixes` は規則名の `T.pack` を評価せず、かつ `cfgCount` が `True` のときは変更前と同一の `Stats` を記録する。
- `I4`: `chunkLookupRes#` および `evalBody#` の変更後も、負のオフセット（`i < 0`）、チャンク境界（`31`、`32`）、配列拡張時、および左再帰成長ループ（`ctxDepth > 0`）を含めて、メモ化の検索結果、失敗記録、エラー回復結果、および Lean 抽出器の検証結果が変更前と一致する。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空入力（0 B）と構文エラー無し入力（`4 KB`） | `final_heap_in_use=0`、出力 CBOR と終了コードが変更前と一致 | I1, I2 |
| 最小構文エラー入力（2 B `b':q'`）の 2 回連続 `parse` | `final_heap_in_use=0`、`syntaxErrorPos` の値が変更前と一致 | I1, I2 |
| 大規模構文エラー入力（`20 KB`）の 1、2、6 回連続 `parse` | 全回数で `final_heap_in_use=0`、6 回連続 `ru_maxrss` が単発実行比 +5% 以内 | I1, I2 |
| `emet` 全 1,256 フィクスチャおよび既定 `%syntax` 7 文法 | 全件で終了コードと CBOR バイト列が参照値と一致 | I1, I4 |
| `cfgCount = False` および `cfgCount = True` での規則呼び出し | 無効時は `Stats` 空で `T.pack` 未実行、有効時は変更前と同じ計数 | I3 |
| オフセット `-1`、`0`、`31`、`32`、およびチャンク配列拡張境界 | 検索と挿入が正しく動作し境界外アクセスなし | I4 |
| 左再帰文法とエラー回復が混在する入力 | `ctxDepth > 0` 経路で結果とエラー一覧が変更前と一致 | I1, I4 |

## 受けいれ条件

- `A1`: `cabal test peg-runtime peg-grammar peg-codegen peg-cli` が通り、`I1`、`I3`、`I4` の単体テストおよび境界テストがすべて通る。
- `A2`: `mimoid` `1a5382d5de3ea2524eae9316a2e36bf46745b841`（[ADR 0155](0155-bump-mimoid-pin-to-1a5382d.md)）で `Emet.hpeg` をビルドし、診断ドライバで `2 B`（2 回）、`4 KB`（2 回）、`20 KB`（1 回、2 回、6 回）の `parse` と `20 KB`（2 回）の `direct` の全件で `final_heap_in_use=0` を確認する（`I2`）。
- `A3`: `emet` 全 1,256 フィクスチャ（`peghs_parse_cbor_direct`）および既定 `%syntax` のラベル付き 7 文法（除外構成と有効構成）で、`peg-hs parse --interpret --ignore-predicates --no-ast --format cbor` と 100% 終了コードおよびバイト列が一致する（`I1`, `I4`）。
- `A4`: `mimoid` `1a5382d` および GHC `-O2` で、変更前後の `instructions retired`、`cycles elapsed`、経過時間、および `ru_maxrss` を計測して `docs/benchmarks/` に新しい記録ファイルとして追加する。第 2 項および第 3 項の変更が悪化を招いた場合は、当該変更を切り戻した状態で再計測する。
- `A5`: `verification/ExtractRuntimeCore.hs` を同期し、`verification/check-runtime-core.sh` および `verification/check.sh`（または CI の Lean 検査）が通る。

## テスト設計

- `ADR 0156 I1: SyntaxError position matches posAt after breaking ctx cycle`: `packages/peg-runtime/test/Main.hs` で、空入力、マルチバイト UTF-8 文字と改行、先頭付近、末尾余り（`wholeError`）、および回復済みラベル（`labeledWith`）の各ケースで `syntaxErrorPos` が `posIn input (lineIndex input) from` と一致することを検証する。
- `ADR 0156 I2: mimoid parse releases ctx without heap leak`: `mimoid` `1a5382d` の `libemet_direct.a` に `__mimoid_heap_in_use()` を計測する診断ドライバをリンクし、`2 B`（2 回）、`4 KB`（2 回）、`20 KB`（1 回、2 回、6 回）の `parse` と `20 KB`（2 回）の `direct` で `final_heap_in_use=0` を確認する（自動実行または実装 PR 時の手動検証ログ添付）。
- `ADR 0156 I3: counting-disabled rules skip T.pack and match Stats when enabled`: `packages/peg-runtime/test/Main.hs` で、`cfgCount = False` のときは `rawName = error "packed"` を渡しても例外が出ないこと、`cfgCount = True` のときは変更前と同じ `Stats` が記録されることを、`memo`、`memoArg`、`nomemo`、`memoLR`、`iteration`、`suffixes` について検証する。
- `ADR 0156 I4: chunkLookupRes# and evalBody# preserve memo and LR semantics`: `packages/peg-runtime/test/Main.hs` の既存メモ表テストおよび左再帰テストに加え、オフセット `-1`、`0`、`31`、`32`、`1024` の境界ケースで検索、挿入、削除、および左再帰回復が一致することを検証する。
- `A3` は `emet` 1,256 フィクスチャおよび `scripts/test-entry-parity.sh --mimoid` の通過で確認する。
- `A4` は `docs/benchmarks/` への新規記録追加で確認する。
- `A5` は `verification/check-runtime-core.sh` の通過で確認する。

## トレードオフ

第 1 項（`!inp` と `!ls` のみの捕捉）は、`Internal.hs` の 2 箇所と `ExtractRuntimeCore.hs` の 2 行を変える最小の変更で、GHC と `mimoid` の双方で `SyntaxError` による `ctx` 全体の保持を解消する。
`mimoid` `1a5382d` 上の実測では、`20 KB parse` 6 回連続の `ru_maxrss` が 2,429,665,280 B から 440,778,752 B（-81.9%）へ、`20 KB direct` 2 回実行の `ru_maxrss` が 503,119,872 B から 442,417,152 B（-12.1%）へ低下し、`final_heap_in_use=0` を達成した。
唯一の注意点として、`!ls = ctxLines ctx` は構文エラーが発生したときに `lineIndex input` を強制評価する。
ただし、エラーが 1 件も起きないパースでは評価されず、エラーを報告または CBOR 出力する実用経路ではどのみち `lineIndex` が必要になるため、実質的な負担は小さい。

一方、第 2 項および第 3 項は `peg-hs` 側の上位 2 シンボル（`chunkLookupRes_` 34 サンプル、`evalBody_` 31 サンプル）を狙うものの、全サンプルの大半は `mimoid` ランタイム自身（上位 8 シンボル合計 2,669 サンプル）が占める。
そのため、第 2 項および第 3 項だけで GHC `-O2` との命令数差（42.0 倍から 63.1 倍）が解消することはない。
抜本的な低レイテンシ化と STW GC ゼロ化は、[ADR 0154](0154-arena-backed-c-or-rust-codegen.md) の Rust アリーナバックエンドおよび `mimoid` ランタイム自体の改善で追求する。

## 参考文献

- [ADR 0021: 構文エラー回復](0021-error-recovery.md)
- [ADR 0145: Packrat パーサランタイムの継続渡し化とメモ表構造の改善で解析を高速化する](0145-speed-up-packrat-parser-runtime.md)
- [ADR 0154: STW GC を起こさないアリーナ方式の Rust コード生成バックエンドを追加する](0154-arena-backed-c-or-rust-codegen.md)
- [ADR 0155: mimoid の固定リビジョンを 1a5382d に更新する](0155-bump-mimoid-pin-to-1a5382d.md)
- [2026-12-19 の調査記録（PR #260、`0fdbaf8`）](https://github.com/tett23/peg-hs/blob/0fdbaf89fc8fb4bebab9162c2c347d8614c4bd83/docs/research/2026-12-19-parse-rss-and-full-parity.md)
- `packages/peg-runtime/src/Peg/Runtime/Internal.hs`（224-240, 380-400, 552-553, 621-638, 1043, 1152, 1194-1218, 1326-1405, 1468-1570, 1665-1669, 1752-1755, 2089-2090, 2121-2122 行）
- `packages/peg-runtime/src/Peg/Runtime/Position.hs`（17-22, 31-58 行）
- `verification/ExtractRuntimeCore.hs`（720-739, 800, 855, 926, 952, 1070, 1084 行）
- `mimoid` `1a5382d5de3ea2524eae9316a2e36bf46745b841`（`languages/haskell/src/infer.rs:3563-3564`、`languages/haskell/src/lower.rs:1930-1934`）
