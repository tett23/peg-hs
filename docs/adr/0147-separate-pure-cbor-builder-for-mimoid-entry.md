# ADR 0147: Peg.Runtime.Cbor の純粋 Builder 経路と Foreign 直接書込経路を分離する

Status: accepted-pending

## 文脈

[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) で導入した `Peg.Runtime.Entry`（`parseCborCst`）は、`mimoid-hs` で生成パーサーと `peg-runtime` をコンパイルする経路のエントリであり、`Peg.Runtime.Cbor` の `renderCbor` と `renderParseResultCbor` を読み込んでいる。

その後、[ADR 0144](0144-direct-cbor-encoding-from-green-tree.md) が `Peg.Runtime.Cbor` に `renderParseResultCbor` と `hPutParseResultCbor` を追加した際、GHC での高速化のために `Foreign.Storable` や `Foreign.Ptr` などの `Foreign.*` モジュール、および `Data.Text.Foreign`、`Data.ByteString.Unsafe`、`Data.ByteString.Builder.Internal` などを同じモジュールへ直接取り込んだ。

しかし、`mimoid-hs` は `Foreign.Storable` をはじめとする低レベルメモリ操作モジュールや `System.IO.Handle`、`Data.ByteString.Builder.hPutBuilder`、`Data.Text.Encoding.encodeUtf8Builder` を持たない。
そのため、`scripts/build-mimoid-parser.sh` で `Emet.hpeg` をコンパイルすると `haskell: unknown module 'Foreign.Storable'` で失敗する。

一方、`Peg.Runtime.Cbor` の `renderCbor` 自体は純粋な `Data.ByteString.Builder` と `Data.Text.Encoding.encodeUtf8` だけで実装でき、`renderParseResultCbor` も仕様上 `renderCbor . Peg.Runtime.Json.parseResultJson` と同一のバイト列を返す。
そのため、純粋な `Builder` 経路と GHC 専用の `Foreign.*` / `Handle` 経路をモジュールとして分離すれば、GHC 側の性能を損なわずに `mimoid-hs` 経路をコンパイルできる。

## 調査した事項

各ファイルを直接確認した結果は次のとおりである。

- `packages/peg-runtime/src/Peg/Runtime/Cbor.hs`（35–56 行目、416–423 行目）は、`Control.Exception`、`Data.Array`、`Data.ByteString.Builder.Internal`、`Data.ByteString.Unsafe`、`Data.Text.Foreign`、`Foreign.Marshal.Alloc`、`Foreign.Marshal.Utils`、`Foreign.Ptr`、`Foreign.Storable`、`System.IO`（`Handle`）、`System.IO.Unsafe` を `import` している。また、純粋に見える `string` ヘルパ内でも `Data.Text.Foreign.lengthWord8` と `Data.Text.Encoding.encodeUtf8Builder` を呼んでいる。
- `packages/peg-runtime/src/Peg/Runtime/Entry.hs`（21、60 行目）は、`Peg.Runtime.Cbor` から `renderCbor` と `renderParseResultCbor` を `import` している。
- `mimoid`（`bd58e5299905920d31942425c2497320c3ed3622`）の `languages/haskell/src/program.rs`（17–144 行目、`BASE_LIBRARY`）は、`Data.ByteString`、`Data.ByteString.Builder`（`byteString`、`word8` 等のみ、`hPutBuilder` なし）、`Data.ByteString.Lazy`、`Data.Bits`、`Data.Text`、`Data.Text.Encoding`（`encodeUtf8` 等のみ、`encodeUtf8Builder` なし）、`Data.Word`、`System.IO`（`Handle` なし）、`Control.Exception`、`System.IO.Unsafe`、`Data.Array.Unboxed` 等を内蔵している。一方、`Foreign.Storable`、`Foreign.Marshal.Alloc`、`Foreign.Marshal.Utils`、`Foreign.Ptr`、`Data.ByteString.Unsafe`、`Data.ByteString.Builder.Internal`、`Data.Text.Foreign`、`Data.Array` は持たない。
- `scripts/build-mimoid-parser.sh`（23、52–59 行目）は、`mimoid_rev` を `b620a21008682af91256ec03840c0c4cfae5c5f0` に固定し、`packages/peg-runtime/src` 配下のすべての `.hs` ファイルを辞書順で `mimoid-hs` へ渡している。同様に、`scripts/test-entry-parity.sh` の `I1`（`--mimoid` 経路、96–99 行目）も `packages/peg-runtime/src` 配下の全 `.hs` ファイルを `mimoid-hs` へ渡している。
- GHC 側の `renderParseResultCbor` と `hPutParseResultCbor` の呼び出し元は `packages/peg-cli/app/Command/Parse.hs`（53、243、405、449 行目）および `packages/peg-runtime/test/Main.hs`（16 行目および 711、713、725、731、746、748、753、764、767、776、794 行目）である。`hPutCbor` の呼び出し元は `packages/peg-runtime/test/CborTests.hs`（14 行目）であり、`packages/peg-clib/src/Peg/CLib.hs`（41 行目）は `renderCbor` のみを使っている。また、`packages/peg-cli/app/Embedded.hs` が `scripts/embed-runtime.py` によって生成された `peg-runtime` のソースを埋め込んでいる。

## 実装すること

### 1. Foreign 直接書込経路と Handle 出力の `Peg.Runtime.Cbor.Direct` への分離

`Foreign.*`、`Ptr`、`IO`、`Handle` を使う `renderParseResultCbor`、`hPutParseResultCbor`、および `hPutCbor` を新設モジュール `Peg.Runtime.Cbor.Direct` へ移す。
あわせて、それら専用の補助関数（`writeBounded`、`poke*` 群、`Data.Array` ベースの `kindCache`、`parseResultCbor`、`syntaxErrorCborWith`、`advance`、`rangeCbor`、`posCbor`、`map2`、`map3`、`map5`、定数ヘッダ群）も `Peg.Runtime.Cbor.Direct` へ移す。

`packages/peg-runtime/peg-runtime.cabal` の `exposed-modules` に `Peg.Runtime.Cbor.Direct` を追加する。

GHC 側の呼び出し元である `packages/peg-cli/app/Command/Parse.hs`（インタプリタ経路および生成 `main` テンプレート）、`packages/peg-runtime/test/Main.hs`、および `packages/peg-runtime/test/CborTests.hs` は `Peg.Runtime.Cbor.Direct` を参照するよう更新し、[ADR 0144](0144-direct-cbor-encoding-from-green-tree.md) の GHC 性能を維持する。
また、`packages/peg-cli/app/Command/Parse.hs` の `mainVersion` を引き上げ、`packages/peg-cli/app/Embedded.hs` は手編集せず `scripts/embed-runtime.py` で再生成する。

### 2. `Peg.Runtime.Cbor` の純粋化

`Peg.Runtime.Cbor` には、`renderCbor` のみを公開 API として残し、内部でも `renderCbor` が使う純粋な `Builder` ヘルパ（`item`、`intCbor`、`headOf`、`string`、`cborNull`）だけを保持する。

`string` 内の `Data.Text.Foreign.lengthWord8` と `Data.Text.Encoding.encodeUtf8Builder` は、`let !bs = TE.encodeUtf8 s in headOf 3 (fromIntegral (BS.length bs)) <> B.byteString bs` に置き換える。
これにより、`Peg.Runtime.Cbor` から `Foreign.*`、`Data.ByteString.Unsafe`、`Data.ByteString.Builder.Internal`、`Data.Text.Foreign`、`Data.Array`、`Control.Exception`、`System.IO`、`System.IO.Unsafe` への依存をすべて取り除く。

### 3. `Peg.Runtime.Entry` の純粋経路への切り替え

`Peg.Runtime.Entry.parseCborCst` は `Peg.Runtime.Cbor.Direct` を呼ばず、`Peg.Runtime.Cbor.renderCbor` と `Peg.Runtime.Json.parseResultJson` を用いた `renderCbor (parseResultJson name tree errs Nothing)` を呼ぶように変更する。

### 4. `scripts/build-mimoid-parser.sh` と `scripts/test-entry-parity.sh` の更新

`scripts/build-mimoid-parser.sh` および `scripts/test-entry-parity.sh`（`I1` の `--mimoid` 経路）で `packages/peg-runtime/src` からソース一覧を集める際、GHC 専用の `Peg/Runtime/Cbor/Direct.hs` だけを除外する。
これにより、[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) が定めた「`peg-runtime` は一つに保つ」原則を維持する。

また、`scripts/build-mimoid-parser.sh` の `mimoid_rev` を `b620a21008682af91256ec03840c0c4cfae5c5f0` から `bd58e5299905920d31942425c2497320c3ed3622` へ更新する。

## 実装しないこと

- [ADR 0144](0144-direct-cbor-encoding-from-green-tree.md) で導入した GHC 向けの `Foreign.*` 直接 CBOR 経路（`peg-cli` が使う経路）を削除したり低速化したりしない。
- `mimoid` 専用の別 `peg-runtime` パッケージやソースの複製を作らない。GHC と `mimoid-hs` は、GHC 専用の `Peg.Runtime.Cbor.Direct` を除き同一の `peg-runtime` モジュール群を共有する。
- 本 ADR では `mimoid-hs` 側に `Foreign.Storable` や `Foreign.Ptr` を実装しない。

## 型とデータ構造

モジュール分離後の公開インタフェースは次のとおりとする。
`Peg.Runtime.Entry.parseCborCst` の型は変更しない。

```haskell
module Peg.Runtime.Cbor
  ( renderCbor
  ) where

renderCbor :: Json -> BS.ByteString
```

```haskell
module Peg.Runtime.Cbor.Direct
  ( hPutCbor
  , renderParseResultCbor
  , hPutParseResultCbor
  ) where

hPutCbor :: Handle -> Json -> IO ()

renderParseResultCbor
  :: (SyntaxKind -> Text)
  -> SyntaxNode
  -> [SyntaxError]
  -> Maybe Json
  -> BS.ByteString

hPutParseResultCbor
  :: Handle
  -> (SyntaxKind -> Text)
  -> SyntaxNode
  -> [SyntaxError]
  -> Maybe Json
  -> IO ()
```

## 不変条件

- `I1`: 任意の有効な `SyntaxKind -> Text`、`SyntaxNode`、および `[SyntaxError]` について、`decodeInput validUtf8Bytes` が `Right _` を返すとき、`Peg.Runtime.Entry.parseCborCst (\_ -> (root, errs)) name validUtf8Bytes` が返す `(code, cbor)` の `cbor` は `Peg.Runtime.Cbor.Direct.renderParseResultCbor name root errs Nothing` と 1 バイトも違わず一致し、`code` は `errs` が空なら `0`、非空なら `1` である。また、不正な UTF-8 バイト列を渡したときはパーサを呼ばず `code = 2` と所定のエラー CBOR オブジェクトを返す。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空入力を受理する文法と空のエラー一覧 | `Entry.parseCborCst` が `code = 0` と `Cbor.Direct.renderParseResultCbor` と同一のバイト列を返す | I1 |
| マルチバイト UTF-8 文字を含む正常入力 | `Entry.parseCborCst` が `code = 0` と `Cbor.Direct.renderParseResultCbor` と同一のバイト列を返す | I1 |
| 構文エラー回復を含む入力 | `Entry.parseCborCst` が `code = 1` と `Cbor.Direct.renderParseResultCbor` と同一のバイト列を返す | I1 |
| 不正な UTF-8 バイト列 | パーサを呼ばず `code = 2` と所定のエラー CBOR オブジェクトを返す | I1 |

## 受けいれ条件

- `A1`: `cabal test peg-runtime peg-cli`（[ADR 0144](0144-direct-cbor-encoding-from-green-tree.md) の直接 CBOR テストおよび本 ADR の `I1` テストを含む）および `scripts/test-peghs.sh` がすべて通る。
- `A2`: `Peg.Runtime.Cbor` が `Foreign.*`、`Data.ByteString.Unsafe`、`Data.ByteString.Builder.Internal`、`Data.Text.Foreign`、`Data.Array`、`Control.Exception`、`System.IO`、`System.IO.Unsafe` のいずれのモジュールも `import` しない。
- `A3`: `scripts/build-mimoid-parser.sh` および `scripts/test-entry-parity.sh`（`I1` の `--mimoid` 経路）が `Peg/Runtime/Cbor/Direct.hs` を除外して `mimoid-hs` へ渡し、リポジトリ内の `%syntax` 文法（`packages/peg-codegen/test/fixtures/Recover.hpeg` 等）および `emet` リポジトリの `grammar/Emet.hpeg`（CI では `$RUNNER_TEMP/emet/grammar/Emet.hpeg`）を `mimoid-hs`（`bd58e5299905920d31942425c2497320c3ed3622`）へ渡した際、`Foreign.Storable` 等の未知モジュールエラーで失敗しない。

## テスト設計

- `ADR 0147 I1: Entry.parseCborCst matches Cbor.Direct.renderParseResultCbor`: `packages/peg-runtime/test/Main.hs` に HUnit および QuickCheck のテストを追加し、空入力、マルチバイト UTF-8 文字、構文エラー回復を含む入力、および不正 UTF-8 入力について `Peg.Runtime.Entry.parseCborCst` の出力が `Peg.Runtime.Cbor.Direct.renderParseResultCbor`（不正 UTF-8 時はエラー CBOR）および終了コードと一致することを検証する。
- `A1` は `cabal test peg-runtime peg-cli` と `scripts/test-peghs.sh` の全件通過で確かめる。
- `A2` は `Peg/Runtime/Cbor.hs` の `import` 宣言に禁止モジュールが含まれないことを検査して確かめる。
- `A3` は `scripts/test-entry-parity.sh --mimoid`（リポジトリ内の `%syntax` 文法 `packages/peg-codegen/test/fixtures/Recover.hpeg` 等）および `scripts/build-mimoid-parser.sh "$RUNNER_TEMP/emet/grammar/Emet.hpeg"` の実行結果で確かめる。

## トレードオフ

`Peg.Runtime.Entry`（`mimoid-hs` 経路）は `Json` 中間表現を経由するため、GHC 向けの `Peg.Runtime.Cbor.Direct` に比べると中間割り当てが増える可能性がある。
しかし、`mimoid-hs` 経路がまずコンパイルして動作することを優先でき、かつ GHC 側の `peg-cli` の性能（[ADR 0144](0144-direct-cbor-encoding-from-green-tree.md)）を一切落とさない利点がある。

したがって、本 ADR では純粋な `Builder` 経路と `Foreign.*` 直接書込経路の分離にとどめる。
将来 `mimoid-hs` 経路で CBOR 符号化がボトルネックになった場合は、`Foreign.*` を使わずに `GreenNode` を直接走査して `Builder` を組み立てる純粋関数へ `Entry` の実装を差し替えられる。

## 参考文献

- [ADR 0136: 生成したパーサーを mimoid でコンパイルする経路を置く](0136-compile-generated-parsers-with-mimoid.md)
- [ADR 0144: Green tree からの直接 CBOR 符号化で構文木の出力を高速化する](0144-direct-cbor-encoding-from-green-tree.md)
- `mimoid` `bd58e5299905920d31942425c2497320c3ed3622`、`languages/haskell/src/program.rs`（`BASE_LIBRARY`）
