# ADR 0153: Peg.Runtime.Entry を直接 CBOR 符号化へ切り替え mimoid を 9acdc6e に更新する

Status: accepted

## 文脈

`Peg.Runtime.Entry.parseCborCst` は、[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) で導入された `mimoid-hs` 向けのエントリ関数である。
`mimoid-hs` が `Foreign.*` などの低レベルモジュールを扱えなかったため、[ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) は `Peg.Runtime.Cbor.Direct` を分離してビルド対象から除外し、[ADR 0152](0152-encode-pure-cbor-directly-from-green-tree.md) は純粋な `Peg.Runtime.Cbor.renderParseResultCborPure` へ切り替えて出力段を高速化した。

その後、`mimoid` `9acdc6e`（`mimoid` [ADR 0131](https://github.com/tett23/mimoid/blob/main/docs/adr/0131-auto-force-ffi-return-and-reclaim-remaining-parser-heap.md) と [ADR 0132](https://github.com/tett23/mimoid/blob/main/docs/adr/0132-support-ghc-io-and-cbor-direct-for-parser-speedup.md) を含む）で、`Peg.Runtime.Cbor.Direct` を無修正でコンパイルできることが確認された。
[2026-12-19 の再計測記録](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md) では、20 KB 入力で `Direct.hs` 経路が純粋経路より高速かつ省メモリであった。

したがって、本 ADR は `Peg.Runtime.Entry.parseCborCst` を `Peg.Runtime.Cbor.Direct.renderParseResultCbor` へ切り替え、`scripts/build-mimoid-parser.sh` が固定する `mimoid_rev` を `9acdc6e3acffe95de580e4581b06e29488116be8` へ更新する。
あわせて、`scripts/build-mimoid-parser.sh` および `scripts/test-entry-parity.sh` から `Peg/Runtime/Cbor/Direct.hs` の除外を取り除く。

## 調査した事項

現行コードと [2026-12-19 の再計測記録](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md) を確認して得た事実は次のとおりである。

- `Peg.Runtime.Entry`（`packages/peg-runtime/src/Peg/Runtime/Entry.hs:19, 43-47`）は、`Peg.Runtime.Cbor` から `renderInvalidUtf8ErrorCbor` と `renderParseResultCborPure` を `import` し、不正 UTF-8 時（`Left (Utf8Error p)`）に `(2, renderInvalidUtf8ErrorCbor p)` を返し、正常デコード時に `(if null errs then 0 else 1, renderParseResultCborPure name tree errs Nothing)` を返す。
- `Peg.Runtime.Cbor.Direct`（`packages/peg-runtime/src/Peg/Runtime/Cbor/Direct.hs:11-15, 105-116`）は `hPutCbor`、`renderParseResultCbor`、`hPutParseResultCbor` を公開し、`renderInvalidUtf8ErrorCbor` は公開していない。`renderParseResultCbor` の型は `(SyntaxKind -> Text) -> SyntaxNode -> [SyntaxError] -> Maybe Json -> BS.ByteString` であり、`renderParseResultCborPure`（`packages/peg-runtime/src/Peg/Runtime/Cbor.hs:54-63`）と一致する。
- `Peg.Runtime.Cbor.Direct.renderParseResultCbor`（`Direct.hs:77, 115-116, 120-135, 330-349`）は、内部で `unsafeDupablePerformIO` を用いて `renderParseResultCborIO` を実行する。バッファは `allocaBytes 24`、`mallocBytes`、`reallocBytes` で確保し、例外時は `onException cleanup` で解放する。また `kindCache :: Array Int BS.ByteString`（`Direct.hs:245-252, 365`）で `SyntaxKind` 番号 `0` 以上 `255` 以下をキャッシュし、範囲外は都度符号化する。
- `renderParseResultCborIO`（`Direct.hs:332-338`）は、`errs` が空かつ `ast` が `Nothing` の場合、および `errs` が非空の場合に、`ast` フィールドへ CBOR null（`0xf6`）を書き出す。最終長が 0 の場合はバッファを解放して `BS.empty` を返し、それ以外は `reallocBytes` 後に `BSU.unsafePackMallocCStringLen` で `ByteString` を返す（`Direct.hs:343-349`）。
- `Peg.Runtime.Cbor`（`packages/peg-runtime/src/Peg/Runtime/Cbor.hs:11-15, 143-150`）は、`renderCbor`、`renderParseResultCborPure`、`renderInvalidUtf8ErrorCbor` を公開する純粋モジュールである。`renderInvalidUtf8ErrorCbor` は `Entry.hs` が引き続き参照する必要がある。
- `scripts/build-mimoid-parser.sh`（`23, 52` 行目）は、`mimoid_rev` を `6d3f431a37ad653933f78350bdb0db87dba81104` に固定し、ソース収集で `! -path './Peg/Runtime/Cbor/Direct.hs'` により `Direct.hs` を除外している。
- `scripts/test-entry-parity.sh`（`238, 241` 行目）も、`--mimoid` 経路で `rm -f "$dir/src/Peg/Runtime/Cbor/Direct.hs"` および `! -path 'Peg/Runtime/Cbor/Direct.hs'` により `Direct.hs` を除外している。
- `scripts/gen-entry-binding.sh`（`33, 39` 行目）は `Peg.Runtime.Entry.parseCborCst` のみを呼び出し、`Peg.Runtime.Cbor` や `Direct.hs` へ直接依存しない。
- `packages/peg-cli/app/Embedded.hs` は `scripts/embed-runtime.py` が `packages/peg-runtime/src` 配下の全 `.hs` ファイルから自動生成している（`scripts/embed-runtime.py:32-38, 56`）。
- `.github/workflows/ci.yml` の `mimoid-parser` ジョブ（`613-724` 行目）は、`continue-on-error: true`（`616` 行目）で動作し、`scripts/build-mimoid-parser.sh --mimoid-rev`（`627` 行目）で取得した `mimoid` を使って MCOR ビルド、`scripts/test-mimoid-reproducible.sh`（`715` 行目）、および `scripts/test-entry-parity.sh --mimoid`（`721-722` 行目）を実行する。なお同ジョブの `EMET_REV` は `e4d6c7193a8f6be8ef6d54ef4a51199f3929bd59`（`620` 行目）である。
- ローカルの `mimoid` リポジトリで `git -C /Users/tett23/repositories/src/github.com/tett23/mimoid rev-parse 9acdc6e` を実行し、完全なコミットハッシュ `9acdc6e3acffe95de580e4581b06e29488116be8` を得た。

[2026-12-19 の再計測記録](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md) で確認したパリティと性能は次のとおりである（`peg-hs` `671b3a6`、`mimoid` `9acdc6e`、`emet` `8179b42` / 文法 `db8d3ca`、macOS 27.0 arm64、Apple M1 Max、64 GiB RAM、N=5 中央値）。

| 入力 | 指標 | 前回 (`b631478` 除外) | 今回 (`9acdc6e` 除外) | 今回 (`9acdc6e` Direct) | Direct 対 `b631478` |
| --- | --- | ---: | ---: | ---: | ---: |
| `4 KB` (`a275c32349f9fcf0.emet`) | 全体 CBOR 中央値 (ms) | 1,974.822 | 2,202.535 | 2,616.529 | +32.5% |
| `4 KB` (`a275c32349f9fcf0.emet`) | 単発最大 RSS (B) | 508,575,744 | 470,794,240 | 470,990,848 | -7.4% |
| `4 KB` (`a275c32349f9fcf0.emet`) | 6 回連続最大 RSS (B) | 731,136,000 | 472,776,704 | 472,875,008 | -35.3% |
| `20 KB` (`92b581dc8bb18a45.emet`) | 全体 CBOR 中央値 (ms) | 7,010.132 | 7,075.573 | 6,508.421 | -7.2% |
| `20 KB` (`92b581dc8bb18a45.emet`) | 出力段差分 (ms) | 2,802.869 | 2,311.482 | 1,867.843 | -33.4% |
| `20 KB` (`92b581dc8bb18a45.emet`) | 単発最大 RSS (B) | 733,822,976 | 734,543,872 | 502,005,760 | -31.6% |
| `20 KB` (`92b581dc8bb18a45.emet`) | 6 回連続最大 RSS (B) | 738,279,424 | 738,770,944 | 503,169,024 | -31.8% |

なお、同一バイナリ（`bench_direct`）内での比較では、純粋 `cbor` 経路と比べ `direct` 経路が 4 KB で 3,580.984 ms 対 2,616.529 ms（-26.9%）、20 KB で 7,234.965 ms 対 6,508.421 ms（-10.0%）であった。
また、`bench_direct` の全実行（純粋 `cbor`、`direct`、`rss_direct`）で公開 FFI 戻り値のタグ検査が `raw_is_thunk=0` であり、`Recover.hpeg`（10 ケース）と `Emet.hpeg` の代表 3 入力（`empty.txt`、4 KB、20 KB）でパリティが完全一致した。

ただし、同記録には以下の限界が明記されている。
計測時は別プロセスの高負荷によりロードアベレージが 15.41 から 34.37 の範囲で変動しており、実時間ベースの 4 KB 増加（`b631478` 比）は低負荷環境での再計測が未了である。
また、`Emet.hpeg` の全フィクスチャ一括パリティ試験は未実施であり、`20 KB parse` 反復計測（`peghs_phase_parse`）終了時のみ `ru_maxrss` が 2,429,648,896 B に達する挙動も未解消である。

## 実装すること

### 1. Peg.Runtime.Entry の切り替え

`packages/peg-runtime/src/Peg/Runtime/Entry.hs` の 19 行目と 47 行目を変更し、CBOR の符号化を `Peg.Runtime.Cbor.renderParseResultCborPure` から `Peg.Runtime.Cbor.Direct.renderParseResultCbor` へ切り替える。
不正 UTF-8 入力時の `renderInvalidUtf8ErrorCbor` は `Peg.Runtime.Cbor` から引き続き `import` して呼び出す。

`parseCborCst` の公開シグネチャと戻り値コード（0、1、2）の意味は変更しない。
また、`Peg.Runtime.Entry` は `ast` 引数に引き続き `Nothing` を渡す。

### 2. scripts/build-mimoid-parser.sh の更新

`scripts/build-mimoid-parser.sh:23` の `mimoid_rev` を `6d3f431a37ad653933f78350bdb0db87dba81104` から `9acdc6e3acffe95de580e4581b06e29488116be8` へ更新する。
あわせて、`scripts/build-mimoid-parser.sh:52` から `! -path './Peg/Runtime/Cbor/Direct.hs'` の除外を取り除き、`packages/peg-runtime/src` 配下の全 `.hs` ファイルを `mimoid-hs` へ渡すようにする。

### 3. scripts/test-entry-parity.sh と埋め込みソースの更新

`scripts/test-entry-parity.sh` の `--mimoid` 経路（`238, 241` 行目）から、`rm -f "$dir/src/Peg/Runtime/Cbor/Direct.hs"` と `! -path 'Peg/Runtime/Cbor/Direct.hs'` を取り除く。
さらに、`packages/peg-runtime/src/Peg/Runtime/Entry.hs` の変更に合わせて `scripts/embed-runtime.py` を実行し、`packages/peg-cli/app/Embedded.hs` を再生成する。

### 4. 先行 ADR との関係と文書の更新

`Peg.Runtime.Cbor` 自体は純粋モジュールのまま残し、`renderCbor`、`renderParseResultCborPure`、`renderInvalidUtf8ErrorCbor` を維持する。
これにより、[ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) A2 および [ADR 0152](0152-encode-pure-cbor-directly-from-green-tree.md) I2 が課す `Peg.Runtime.Cbor` の禁止モジュール制約は引き続き満たされる。

一方、本 ADR の実装により、[ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) 第 3 節（`Entry` の純粋経路利用）および第 4 節（`Direct.hs` 除外と `mimoid_rev` 固定）、ならびに [ADR 0152](0152-encode-pure-cbor-directly-from-green-tree.md) 第 4 節（`Entry` の `renderParseResultCborPure` 利用）は置き換えられる。
コミット済みの [ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) と [ADR 0152](0152-encode-pure-cbor-directly-from-green-tree.md) の本文は変更しない。
本 ADR の実装時に、`docs/specifications.md` および `docs/roadmap.md` を最新の構成に合わせて更新する（`README.md` への追記が必要な場合はあわせて更新する）。

## 実装しないこと

- `Peg.Runtime.Cbor` から `renderParseResultCborPure`、`renderInvalidUtf8ErrorCbor`、`renderCbor` を削除せず、禁止モジュールも追加しない。
- `Peg.Runtime.Cbor.Direct` への `renderInvalidUtf8ErrorCbor` の移植、および `unsafeDupablePerformIO` の変更は行わない。
- `.github/workflows/ci.yml:616` の `mimoid-parser` ジョブにある `continue-on-error: true` は本 ADR では外さない（[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) のとおり、main で安定した後に別 ADR で判断する）。
- `peghs_phase_parse` 固有の `ru_maxrss`（約 2.43 GB）の原因調査、および STW GC ゼロを目的とした別バックエンド（[ADR 0154](0154-arena-backed-c-or-rust-codegen.md)）の実装は本 ADR に含めない。

## 型とデータ構造

公開インタフェースの変更はない。
`Peg.Runtime.Entry.parseCborCst` は既存どおり次の型を維持し、内部実装で呼ぶ関数だけを `Peg.Runtime.Cbor.Direct.renderParseResultCbor` に変更する。

```haskell
parseCborCst
  :: (Text -> (SyntaxNode, [SyntaxError]))
  -> (SyntaxKind -> Text)
  -> ByteString
  -> (Int, ByteString)
```

## 不変条件

- `I1`: 任意の有効な `SyntaxKind -> Text`、`SyntaxNode`、および `[SyntaxError]` について、`decodeInput validUtf8Bytes` が `Right _` を返すとき、`Peg.Runtime.Entry.parseCborCst (\_ -> (root, errs)) name validUtf8Bytes` の出力バイト列は `Peg.Runtime.Cbor.Direct.renderParseResultCbor name root errs Nothing` および `Peg.Runtime.Cbor.renderParseResultCborPure name root errs Nothing` の双方と 1 バイトも違わず一致し、終了コードは `errs` が空なら `0`、非空なら `1` である。
- `I2`: `decodeInput bytes` が `Left (Utf8Error p)` を返す任意の不正 UTF-8 バイト列について、`Entry.parseCborCst` はパーサおよび `nameOfSyntaxKind` を評価せず、終了コード `2` と `renderInvalidUtf8ErrorCbor p` のバイト列を返す。
- `I3`: `Peg.Runtime.Cbor` は引き続き `Foreign.*`、`Data.ByteString.Unsafe`、`Data.ByteString.Builder.Internal`、`Data.Text.Foreign`、`Data.Array`、`Control.Exception`、`System.IO`、`System.IO.Unsafe` のいずれも `import` しない。
- `I4`: `scripts/build-mimoid-parser.sh` および `scripts/test-entry-parity.sh --mimoid` が `mimoid-hs`（`9acdc6e3acffe95de580e4581b06e29488116be8`）へ渡す `peg-runtime` モジュール一覧には `Peg/Runtime/Cbor/Direct.hs` が含まれる。
- `I5`: `mimoid` `9acdc6e3acffe95de580e4581b06e29488116be8` でコンパイルした `peghs_parse_cbor_cst` の公開 FFI 戻り値は、`Recover.hpeg` および `Emet.hpeg` の検証入力で未強制サンクでない（`raw_is_thunk=0`）。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空入力（0 B）を受理する文法と空のエラー一覧 | 終了コード `0`、出力が `Direct` および `Pure` と完全一致、`raw_is_thunk=0` | I1, I5 |
| マルチバイト UTF-8 文字と改行を含む正常入力 | 終了コード `0`、位置情報を含め `Direct` および `Pure` と完全一致、`raw_is_thunk=0` | I1, I5 |
| 構文エラー回復と幅 0 の回復ノードを含む入力 | 終了コード `1`、`ast = null` とエラー一覧を含め `Direct` および `Pure` と完全一致 | I1, I5 |
| `SyntaxKind` 番号が `256` 以上を含む構文木 | `kindCache` のフォールバック経路で `Direct` および `Pure` と完全一致 | I1 |
| 不正な UTF-8 バイト列（例: `[0x61, 0x0A, 0xFF]`） | パーサを呼ばず終了コード `2` と `renderInvalidUtf8ErrorCbor p` を返す | I2 |
| `Peg/Runtime/Cbor.hs` の `import` 宣言群 | 禁止モジュールのいずれも `import` されていない | I3 |
| `scripts/build-mimoid-parser.sh` のソース収集結果 | `Peg/Runtime/Cbor/Direct.hs` を含み、辞書順に並ぶ | I4 |

## 受けいれ条件

- `A1`: `cabal test peg-runtime peg-cli`（`ADR 0147 I1`、`ADR 0152 I1`、`ADR 0152 I2`、および本 ADR の `I1` テストと `Embedded.hs` 一致テストを含む）がすべて通る。
- `A2`: `scripts/test-entry-parity.sh`（GHC 経路）および `scripts/test-entry-parity.sh --mimoid`（`Recover.hpeg` および `Emet.hpeg`）が `mimoid` `9acdc6e3acffe95de580e4581b06e29488116be8` で通り、`peg-hs parse --interpret --ignore-predicates --no-ast --format cbor` とバイト列および終了コードが一致する。
- `A3`: `scripts/test-mimoid-reproducible.sh` が `Recover.hpeg` と `Emet.hpeg` で通る。
- `A4`: `mimoid` `9acdc6e3acffe95de580e4581b06e29488116be8` でコンパイルした `peghs_parse_cbor_cst` の戻り値タグ検査で `raw_is_thunk=0` を確認し、CI の `mimoid-parser` ジョブ内の全ステップが成功する（`continue-on-error: true` による見かけの成功では不足）。
- `A5`: `docs/specifications.md` および `docs/roadmap.md`（必要に応じ `README.md`）を本 ADR の振る舞いに合わせて更新する。

## テスト設計

- `ADR 0153 I1: Entry.parseCborCst uses Cbor.Direct and matches renderParseResultCborPure`: `packages/peg-runtime/test/Main.hs` で、空入力、マルチバイト UTF-8 文字と改行、エラー回復、および `SyntaxKind` 256 以上のケースで `Entry.parseCborCst` が `Direct.renderParseResultCbor` と `Cbor.renderParseResultCborPure` の双方と一致することを検証する（既存の `ADR 0147 I1` および `ADR 0152 I1` と重複する観点は既存テストの通過で確認しつつ、256 以上の境界を追加する）。
- `ADR 0153 I2: Entry.parseCborCst rejects invalid UTF-8 without parsing`: 既存の `ADR 0144 I3`（`packages/peg-runtime/test/Main.hs:685-694`）および本 ADR の確認として、`error "parsed"` と `error "named"` を渡した不正 UTF-8 入力で終了コード `2` と `renderInvalidUtf8ErrorCbor p` が返ることを確かめる。
- `ADR 0153 I3: Peg.Runtime.Cbor has no forbidden imports`: 既存の `ADR 0152 I2`（`packages/peg-runtime/test/Main.hs:1206`）の通過で確認する。
- `ADR 0153 I4: mimoid build and parity scripts include Direct.hs`: `scripts/build-mimoid-parser.sh` と `scripts/test-entry-parity.sh` に `Direct.hs` の除外が残っていないことを確認し、実際に `mimoid-hs` `9acdc6e` でビルドとパリティ実行を通して確かめる（`A2`, `A3`）。
- `ADR 0153 I5: mimoid peghs_parse_cbor_cst returns raw_is_thunk=0`: [2026-12-19 の再計測記録](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md) と同様の C ハーネスまたは `scripts/test-entry-parity.sh --mimoid` の戻り値タグ検査で `raw_is_thunk=0` を確認する（手動またはスクリプト拡張で実施）。
- `A1` は `cabal test peg-runtime peg-cli` の通過で確かめる。
- `A4` は CI の `mimoid-parser` ジョブのログと結果で確かめる。
- `A5` は実装 PR の差分と `close-reading` で確かめる。

## トレードオフ

`Entry.parseCborCst` を `Peg.Runtime.Cbor.Direct.renderParseResultCbor` に切り替えることで、`mimoid` 経路では 20 KB 入力の最大 RSS が `b631478` 比で単発 -31.6%、6 回連続 -31.8% に縮小し、同一バイナリ内の純粋経路比で経過時間が 4 KB -26.9%、20 KB -10.0% 改善される。
一方で、`Entry.hs` が `unsafeDupablePerformIO` と `Foreign.*` を使う `Direct.hs` に依存するため、`mimoid` 側の `Direct.hs` 互換性（`mimoid` [ADR 0132](https://github.com/tett23/mimoid/blob/main/docs/adr/0132-support-ghc-io-and-cbor-direct-for-parser-speedup.md)）が前提になる。

さらに、`Peg.Runtime.Cbor.renderParseResultCborPure` を残すため、CST の CBOR 構造の実装箇所は `Peg.Runtime.Json`、`Peg.Runtime.Cbor.Direct`、`Peg.Runtime.Cbor` の三箇所に残る。
しかし、`renderParseResultCborPure` は将来の非 `Foreign` バックエンドや検証の参照実装として機能し、出力仕様の乖離は `ADR 0152 I1` と本 ADR の `I1` の 1 バイト一致テストで継続的に検出できる。

## 参考文献

- [ADR 0136: 生成したパーサーを mimoid でコンパイルする経路を置く](0136-compile-generated-parsers-with-mimoid.md)
- [ADR 0144: Green tree からの直接 CBOR 符号化で構文木の出力を高速化する](0144-direct-cbor-encoding-from-green-tree.md)
- [ADR 0147: Peg.Runtime.Cbor の純粋 Builder 経路と Foreign 直接書込経路を分離する](0147-separate-pure-cbor-builder-for-mimoid-entry.md)
- [ADR 0150: Peg.Runtime.Cbor.Direct の -O2 適用、前方コピー排除、および Pos アンボックス化で CBOR 出力を高速化する](0150-optimize-direct-cbor-encoding.md)
- [ADR 0152: 純粋 Builder で Green tree から直接 CBOR を符号化する](0152-encode-pure-cbor-directly-from-green-tree.md)
- [2026-12-19 の Emet パーサー再計測記録](../benchmarks/2026-12-19-mimoid-0131-0132-rebench.md)
- `mimoid` `9acdc6e3acffe95de580e4581b06e29488116be8`（[ADR 0131](https://github.com/tett23/mimoid/blob/main/docs/adr/0131-auto-force-ffi-return-and-reclaim-remaining-parser-heap.md)、[ADR 0132](https://github.com/tett23/mimoid/blob/main/docs/adr/0132-support-ghc-io-and-cbor-direct-for-parser-speedup.md)）
