# ADR 0152: 純粋 Builder で Green tree から直接 CBOR を符号化する

Status: accepted-pending

## 文脈

`Peg.Runtime.Entry.parseCborCst` は、[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) で導入された `mimoid-hs` 向けのエントリ関数である。
その後、[ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) により、GHC 専用の `Foreign.*` 経路が `Peg.Runtime.Cbor.Direct` へ分離され、`Peg.Runtime.Entry.parseCborCst` は純粋な `Peg.Runtime.Cbor.renderCbor` と `Peg.Runtime.Json.parseResultJson` の組み合わせへ切り替えられた。

しかし、[mimoid でコンパイルした Emet パーサーのボトルネック調査](../research/2026-12-18-mimoid-parser-bottleneck.md) により、この JSON と CBOR の出力段が全体の大きな割合を占めていることが判明した。
具体的には、4 KB 入力（`a275c32349f9fcf0.emet`）で全体の 44.2%（5,489.47 ms 中 2,427.25 ms）、20 KB 入力（`92b581dc8bb18a45.emet`）では全体の 59.1%（25,327.47 ms 中 14,977.90 ms）を出力段が費やしている。

そのため、[ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) が `Peg.Runtime.Cbor` に課した純粋性制約を守ったまま、中間 `Json` 木と位置付きビュー `SyntaxNode` を構築せずに直接 CBOR を符号化する経路を設け、出力段のボトルネックを解消する必要がある。

## 調査した事項

ボトルネック調査および関連ソースから確認した事実は次のとおりである。

- `Peg.Runtime.Entry.parseCborCst`（`packages/peg-runtime/src/Peg/Runtime/Entry.hs:59-60`）は、`parseResultJson name tree errs Nothing` で中間 `Json` 木を組み立ててから `renderCbor` を呼んでいる。
- `parseResultJson` 内の `syntaxJson`（`packages/peg-runtime/src/Peg/Runtime/Json.hs:115-147`）は、`syntaxChildrenWithTokens` を介してノードとトークンごとに位置付きビュー `SyntaxNode` と `SyntaxToken`、さらに `JObject`、`JArray`、`JString`、`JNumber` を毎回ヒープに割り当てている。
- `mimoid` 環境の `Data.Text.pack` は文字列リテラルごとに `[Char]` 経由で 1 バイトずつ `Text` を構築するため、CST の全要素で繰り返される `"type"`、`"rule"`、`"token"`、`"kind"`、`"label"`、`"range"`、`"children"`、`"text"` などの `OverloadedStrings` リテラル変換と `nameOfSyntaxKind` の解決が重い負荷を生んでいる。
- 20 KB 入力（`92b581dc8bb18a45.emet`）では CST 要素数が 60,003（`rule` 40,002、トークン 20,000、`error` 1）に達し、出力 CBOR サイズも 6,637,137 B に膨らむため、出力段の時間がパース時間（10,349.57 ms）を上回っている。
- `Peg.Runtime.Cbor`（`packages/peg-runtime/src/Peg/Runtime/Cbor.hs:31-38`）は、`Data.Bits`、`Data.ByteString`、`Data.ByteString.Builder`、`Data.ByteString.Lazy`、`Data.Text`、`Data.Text.Encoding`、`Data.Word`、`Peg.Runtime.Json` のみを `import` しており、[ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) A2 の禁止モジュールを含まない。
- `Peg.Runtime.Syntax`（`packages/peg-runtime/src/Peg/Runtime/Syntax.hs:211-224, 259-260`）は `syntaxGreen`、`syntaxLabel`、`syntaxRange`、`syntaxPos` を公開している。また、`Json.hs` は `Peg.Runtime.Cbor` を参照していないため、`Cbor.hs` が `Peg.Runtime.Syntax` および `Peg.Runtime.Internal` を `import` してもモジュール循環参照は起きない。
- `Peg.Runtime.Internal`（`packages/peg-runtime/src/Peg/Runtime/Internal.hs:147-148`）は既に `Data.Map.Strict` を使用しており、`mimoid` でコンパイルできる実績がある。一方、`Data.Array` は `mimoid` の標準ライブラリに含まれない。

## 実装すること

### 1. Peg.Runtime.Cbor への純粋な直接 CBOR 符号化関数の追加

`Peg.Runtime.Cbor` に、`GreenNode` と `GreenToken`（`syntaxGreen`）から中間 `Json` 木と位置付きビュー `SyntaxNode` を構築せずワンパスで純粋な `Data.ByteString.Builder` へ直接 CBOR を符号化する関数 `renderParseResultCborPure` を追加する。
あわせて、不正 UTF-8 入力時のエラーオブジェクトを `JObject` なしで直接符号化する関数 `renderInvalidUtf8ErrorCbor` を追加する。

構文木の走査は、ルートの開始位置 `syntaxPos root (fst (syntaxRange root))` を起点に、`greenNodeChildren` をたどって位置 `Pos` を状態として引き回しながら行う。
位置の更新は `Peg.Runtime.Json.advance` と完全に一致する純粋な文字走査（改行文字 `'\n'` で `line + 1` と `column = 1`、それ以外は UTF-8 バイト長を `offset` に加算して `column + 1`）で計算し、ノードごとの `range` をその場で符号化する。

`SyntaxError` および `Expected` の一覧も中間 `Json` を作らず直接 `B.Builder` へ符号化する。
`Maybe Json` で渡される `ast` フィールドは、`errs` が空かつ `Just v` のときのみ既存の `item v` で符号化し、それ以外は `cborNull`（`0xf6`）を書き出す。

### 2. 固定キーと固定値の純粋な事前符号化 CAF

CBOR 出力に繰り返し現れる固定ヘッダと固定文字列は、モジュールトップレベルの純粋な CAF（`B.Builder` または `BS.ByteString` を包んだ `B.byteString`）として事前符号化する。
具体的には、マップヘッダ（`map2` = `0xa2`、`map3` = `0xa3`、`map4` = `0xa4`、`map5` = `0xa5`）、`cborNull`（`0xf6`）、固定キー（`cst`、`ast`、`errors`、`type`、`kind`、`label`、`range`、`children`、`text`、`start`、`end`、`offset`、`line`、`column`、`message`、`expected`、`rendered`、`error`）、および固定値（`rule`、`error`、`token`、`name`、`literal`、`class`、`any`、`end`、`invalid UTF-8`）を定数化する。

これにより、全ノードと全トークンで繰り返されていた `OverloadedStrings` の `T.pack`、`TE.encodeUtf8`、および `headOf` の再計算を排除する。

### 3. SyntaxKind 名の純粋な事前符号化キャッシュ

`nameOfSyntaxKind` が返す `SyntaxKind -> Text` の符号化重複をなくすため、`Data.Array` を使わずに呼び出しごとの純粋なキャッシュを構築する。
`SyntaxKind` の番号 `k` が `0` 以上 `255` 以下の範囲に対しては、純粋な二分探索木（または固定深さの分岐木）で各ノードに `B.Builder` の葉を持たせ、遅延評価により参照された `SyntaxKind` のみを初回アクセス時に `TE.encodeUtf8` と `headOf 3` で 1 回だけ符号化して再利用する。

`Data.Array` ではなく純粋な木構造を用いることで、[ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) A2 の禁止モジュール制約を満たしたまま `nameOfSyntaxKind` の呼び出しと UTF-8 符号化の重複を省ける。
範囲外の `SyntaxKind` 番号（負数または `256` 以上）は、都度符号化にフォールバックする。

### 4. Peg.Runtime.Entry の切り替えと埋め込みソースの更新

`Peg.Runtime.Entry.parseCborCst` は、`renderCbor (parseResultJson name tree errs Nothing)` の代わりに `renderParseResultCborPure name tree errs Nothing` を呼ぶよう切り替える。
不正 UTF-8 入力時（`Left (Utf8Error p)`）も `JObject` を構築せず `renderInvalidUtf8ErrorCbor p` を呼ぶようにし、`Peg.Runtime.Entry` から `Peg.Runtime.Json` への依存を取り除く。

`Peg.Runtime.Cbor` は [ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) A2 が禁止したモジュール（`Foreign.*`、`Data.ByteString.Unsafe`、`Data.ByteString.Builder.Internal`、`Data.Text.Foreign`、`Data.Array`、`Control.Exception`、`System.IO`、`System.IO.Unsafe`）を引き続き `import` しない。
また、`packages/peg-runtime/src` の変更に合わせて `scripts/embed-runtime.py` で `packages/peg-cli/app/Embedded.hs` を再生成する。

## 実装しないこと

- GHC 側の高速経路である `Peg.Runtime.Cbor.Direct`（[ADR 0144](0144-direct-cbor-encoding-from-green-tree.md)、[ADR 0150](0150-optimize-direct-cbor-encoding.md)）および `peg-cli` の `parse` コマンドの符号化経路は変更せず、性能を低下させない。
- `Peg.Runtime.Cbor.renderCbor :: Json -> BS.ByteString` の型と振る舞いは変更しない。
- `mimoid` コンパイラ側の最適化（`INLINE` 展開、`UnboxedTuples` の非ボックス化、`Builder` の一括書き出し等）は本 ADR では行わない。

## 型とデータ構造

`Peg.Runtime.Cbor` に次の公開関数を追加する。
`Peg.Runtime.Entry.parseCborCst` の公開型は変更しない。

```haskell
module Peg.Runtime.Cbor
  ( renderCbor
  , renderParseResultCborPure
  , renderInvalidUtf8ErrorCbor
  ) where

renderParseResultCborPure
  :: (SyntaxKind -> Text)
  -- ^ @nameOfSyntaxKind@ of the generated module or interpreter
  -> SyntaxNode
  -- ^ root CST node
  -> [SyntaxError]
  -- ^ syntax errors from recovery
  -> Maybe Json
  -- ^ optional AST value
  -> BS.ByteString

renderInvalidUtf8ErrorCbor :: Pos -> BS.ByteString
```

## 不変条件

- `I1`: 任意の有効な `SyntaxKind -> Text`、`SyntaxNode`、`[SyntaxError]`、および `Maybe Json` について、`renderParseResultCborPure name root errs ast` の出力バイト列は `Peg.Runtime.Cbor.Direct.renderParseResultCbor name root errs ast` の出力バイト列と 1 バイトも違わず完全に一致する。また、任意の `Pos` について `renderInvalidUtf8ErrorCbor p` の出力バイト列は `renderCbor (JObject [("error", JString "invalid UTF-8"), ("offset", JNumber (posOffset p)), ("line", JNumber (posLine p)), ("column", JNumber (posColumn p))])` と 1 バイトも違わず一致する。
- `I2`: `Peg.Runtime.Cbor` は `Foreign.*`、`Data.ByteString.Unsafe`、`Data.ByteString.Builder.Internal`、`Data.Text.Foreign`、`Data.Array`、`Control.Exception`、`System.IO`、`System.IO.Unsafe` のいずれのモジュールも `import` しない。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空入力を受理する文法と空のエラー一覧 | `Cbor.Direct.renderParseResultCbor` と 1 バイトも違わないバイト列を返す | I1 |
| マルチバイト UTF-8 文字と改行が混在し、深い入れ子を持つ正常入力（`ast = Nothing` および `Just`） | `Pos` の計算結果を含め `Cbor.Direct.renderParseResultCbor` と同一のバイト列を返す | I1 |
| 構文エラー回復と幅 0 の回復ノードを含む入力 | エラー一覧と `ast = null` を含め `Cbor.Direct.renderParseResultCbor` と同一のバイト列を返す | I1 |
| `SyntaxKind` 番号が 256 以上を含む構文木 | フォールバック経路により `Cbor.Direct.renderParseResultCbor` と同一のバイト列を返す | I1 |
| 不正な UTF-8 バイト列（`Utf8Error p`） | `renderInvalidUtf8ErrorCbor p` が従来のエラー CBOR と一致し、`Entry.parseCborCst` がパーサを呼ばず `code = 2` を返す | I1 |
| `Peg/Runtime/Cbor.hs` の `import` 宣言群 | 禁止モジュールのいずれも `import` されていない | I2 |

## 受けいれ条件

- `A1`: `cabal test peg-runtime peg-cli`（本 ADR の `I1` テストおよび [ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) `I1` テストを含む）がすべて通る。
- `A2`: `scripts/test-entry-parity.sh --mimoid` が通り、`mimoid-hs` でコンパイルした生成パーサーの出力が `peg-hs parse` と一致する。
- `A3`: `mimoid` でコンパイルした `Emet` パーサーの 20 KB 入力（`92b581dc8bb18a45.emet`）において、`parseCborCst` の出力段の所要時間とメモリ使用量が実装前（[2026-12-18 の調査](../research/2026-12-18-mimoid-parser-bottleneck.md) の出力段 14,977.90 ms）から削減され、実測の記録が `docs/benchmarks/` に残されている。

## テスト設計

- `ADR 0152 I1: renderParseResultCborPure matches Cbor.Direct.renderParseResultCbor`: `packages/peg-runtime/test/Main.hs` に HUnit および QuickCheck のテストを追加し、空入力、マルチバイト UTF-8 文字と改行の混在、深い入れ子、幅 0 の回復ノードを含む構文エラー、`SyntaxKind` 256 以上のフォールバック、`ast = Just` と `Nothing`、および `renderInvalidUtf8ErrorCbor` について `Peg.Runtime.Cbor.Direct.renderParseResultCbor`（不正 UTF-8 時は従来のエラー CBOR）と 1 バイト完全一致することを確かめる。
- `ADR 0152 I2: Peg.Runtime.Cbor has no forbidden imports`: `packages/peg-runtime/src/Peg/Runtime/Cbor.hs` の `import` 宣言に禁止モジュールが含まれないことを検査して確かめる。
- `A1` は `cabal test peg-runtime peg-cli` の全件通過で確かめる。
- `A2` は `scripts/test-entry-parity.sh --mimoid` の実行結果で確かめる。
- `A3` は `2026-12-18` の調査と同じ環境および入力（`Emet.hpeg`、`92b581dc8bb18a45.emet`）で実装前後の出力段時間と最大 RSS を実測し、`docs/benchmarks/` に記録して確かめる。

## トレードオフ

`Peg.Runtime.Cbor` 内に `GreenNode` の直接走査と `Builder` 組み立てを追加するため、CST の CBOR 構造を記述する箇所が `Peg.Runtime.Json`、`Peg.Runtime.Cbor.Direct`、および `Peg.Runtime.Cbor` の三箇所に分かれる。
しかし、`Peg.Runtime.Cbor` を純粋な `Builder` のみに保つことで `mimoid-hs` でのコンパイル可能性と GHC 側の `Cbor.Direct` の最高速経路を両立しつつ、`mimoid` 環境で最大の割合を占める出力段の中間割り当てと文字列変換を解消できる。

出力仕様の乖離リスクは、`I1` による `Cbor.Direct.renderParseResultCbor` との 1 バイト完全一致テスト（HUnit および QuickCheck）で継続的に防ぐ。

## 参考文献

- [mimoid でコンパイルした Emet パーサーのボトルネック調査（2026-12-18）](../research/2026-12-18-mimoid-parser-bottleneck.md)
- [ADR 0136: 生成したパーサーを mimoid でコンパイルする経路を置く](0136-compile-generated-parsers-with-mimoid.md)
- [ADR 0144: Green tree からの直接 CBOR 符号化で構文木の出力を高速化する](0144-direct-cbor-encoding-from-green-tree.md)
- [ADR 0147: Peg.Runtime.Cbor の純粋 Builder 経路と Foreign 直接書込経路を分離する](0147-separate-pure-cbor-builder-for-mimoid-entry.md)
- [ADR 0150: 直接 CBOR 符号化のメモリ割り当てと走査を最適化する](0150-optimize-direct-cbor-encoding.md)
