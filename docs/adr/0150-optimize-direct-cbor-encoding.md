# ADR 0150: Peg.Runtime.Cbor.Direct の -O2 適用、前方コピー排除、および Pos アンボックス化で CBOR 出力を高速化する

Status: accepted-pending

## 文脈

[ADR 0144](0144-direct-cbor-encoding-from-green-tree.md) により、構文木から `Json` 中間値を経由せず直接 CBOR を出力する経路が導入され、`json large / cbor` の経過時間中央値は 29,964.687 ms から 419.252 ms（`-A64m` 環境）へ短縮した。
さらに、[ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) によって GHC 向けの直接書込経路が `Peg.Runtime.Cbor.Direct` へ分離され、`mimoid-hs` 経路との共存が可能になった。

しかし、[2026-12-18 のボトルネック調査](../benchmarks/2026-12-18-post-adr0145-bottleneck.md) によると、`json large / cbor` では 189,347,663 B（約 189 MB）の CBOR 出力に対して 1,135,423,736 B（約 1.14 GB、出力サイズの約 6 倍）のヒープ割り当てが依然として発生している。

## 調査した事項

[2026-12-18 のボトルネック調査](../benchmarks/2026-12-18-post-adr0145-bottleneck.md) のプロファイル（`json medium cbor 200`）および `packages/peg-runtime/src/Peg/Runtime/Cbor/Direct.hs` のソースコードから、残存する割り当てとコピーの原因を 3 点確認した。

第一に、`Direct.hs:1-2` には `{-# OPTIONS_GHC -O2 #-}` が指定されていない点である。
`Peg.Runtime.Internal` と `Peg.Runtime.Syntax` は `-O2` でコンパイルされる一方、`Direct.hs` はパッケージ既定の `-O1` でコンパイルされるため、`writeWith`（`:101-106`）、`nodeDirect`（`:120-163`）、`tokenDirect`（`:165-185`）、および `pokeRange`（`:492-499`）における `IO` アクションと `Pos` 引数の展開が不十分になっている。

第二に、`nodeDirect`（`Direct.hs:139-163`）が子要素の走査後に `moveBytes` で子要素バイト列を繰り返し前方コピーしている点である。
現在の実装では、`end` 位置と子要素数 `numKids` が子要素の走査後に決まるため、事前に `gapMax = 61`（`47 + 9 + 5`）バイトを予約し、走査後に余剰分 `shift = gapMax - actualGap` を詰める目的で `moveBytes` を呼んでいる。
この方式では、入れ子が深い構文木や多数の要素を含むルート配列で、同じ子要素バイト列が親の階層数だけ繰り返しメモリ移動される。

第三に、`tokenDirect`（`Direct.hs:168`）と `advance`（`:349-354`）が、全トークンについて `Pos` ボックスの割り当てと 1 文字ずつの走査を繰り返している点である。
プロファイルでは `pokeRange` が総割り当ての 8.7%、`tokenDirect` が 3.4%、`nodeDirect` 内の `pokePos` 等が 2.6% を占めており、`T.foldl'` のステップごとに新しい `Pos` コンストラクタがヒープへ割り当てられている。

## 実装すること

### 1. `Peg.Runtime.Cbor.Direct` への `{-# OPTIONS_GHC -O2 #-}` 適用

`packages/peg-runtime/src/Peg/Runtime/Cbor/Direct.hs` の先頭に `{-# OPTIONS_GHC -O2 #-}`（およびアンボックス化に必要な `{-# LANGUAGE MagicHash #-}`、`{-# LANGUAGE UnboxedTuples #-}`）を追加する。
`Direct.hs` は [ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) により `mimoid-hs` のコンパイル対象から除外されているため、GHC 拡張の追加は非 GHC 経路に影響しない。

### 2. `nodeDirect` における `moveBytes` の排除

`nodeDirect` が子要素を出力バッファへ書き出す前に、子要素数 `numKids` の事前カウントおよび `end` 位置の事前確定（軽量な 2 パス走査または `GreenNode` 長と `syntaxPos` を用いた位置確定）により、`actualGap` を子要素書き出し前に算出する。
これにより、予約ギャップ `gapMax` と走査後の `moveBytes` による前方移動を完全に排除し、出力バッファへの書き込みを単調増加の 1 回書き込みにする。

### 3. `Pos#` のアンボックス化と `advance` の ASCII 塊スキップ

内部の位置表現としてアンボックス化タプル `type Pos# = (# Int#, Int#, Int# #)` を導入し、`nodeDirect`、`tokenDirect`、`pokePos#`、`pokeRange#`、および `advance#` を通じて `Pos` ボックスのヒープ割り当てをゼロにする。
また、`advance#` では改行（`0x0a`）を含まない連続 ASCII バイト列（`0x00` から `0x7f`、ただし `0x0a` を除く）を一括で走査してバイトオフセットと列番号をまとめて加算する高速パスを設け、1 文字ごとの `T.foldl'` と分岐を削減する。

## 実装しないこと

[ADR 0144](0144-direct-cbor-encoding-from-green-tree.md) および [ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) が定めた CBOR 出力バイト列の形式（RFC 8949 準拠の最短形式整数、マップキー順、エラー構造）は変更しない。
純粋 `Builder` 経路である `Peg.Runtime.Cbor` および `Peg.Runtime.Entry.parseCborCst` は変更しない。
パーサ側のライブヒープ常駐量削減は [ADR 0149](0149-reduce-parser-live-residency-and-tree-allocations.md) で扱い、本 ADR には含めない。

## 型とデータ構造

公開関数の型シグネチャ（`renderParseResultCbor`、`hPutParseResultCbor`、`hPutCbor`）は変更しない。
モジュール内部で用いるアンボックス化位置型と書込補助関数の構成は次のとおりとする。

```haskell
type Pos# = (# Int#, Int#, Int# #)

advance# :: Pos# -> Text -> Pos#
pokePos# :: Ptr Word8 -> Pos# -> IO (Ptr Word8)
pokeRange# :: Ptr Word8 -> Pos# -> Pos# -> IO (Ptr Word8)
```

## 不変条件

- `I1`: 任意の有効な `SyntaxNode`、`[SyntaxError]`、`SyntaxKind -> Text`、および `Maybe Json` について、本変更後の `renderParseResultCbor name root errs ast` の出力バイト列は、[ADR 0144](0144-direct-cbor-encoding-from-green-tree.md) `I1` が定める `renderCbor (parseResultJson name root errs ast)` の出力バイト列と 1 バイトも違わず完全に一致する。
- `I2`: 空入力、連続 ASCII トークン、マルチバイト UTF-8 文字、改行を含むトークン、幅 0 の回復ノード、および深い入れ子を持つ構文木に対して、`advance#` が計算する `offset`、`line`、および `column` は従来の `advance`（および `Peg.Runtime.Json.advance`）と完全に一致する。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空入力および空のエラー一覧 | 従来の `renderCbor (parseResultJson ...)` と同一のバイト列を返す | I1, I2 |
| 改行を含まない長い ASCII トークンとマルチバイト UTF-8 文字が混在する入力 | ASCII 塊スキップ後も `offset`、`line`、および `column` が一致し、同一のバイト列を返す | I1, I2 |
| 深い入れ子と多数の子要素（24 個以上、256 個以上）を持つ `GreenNode` | `numKids` の CBOR ヘッダ長を含め、従来の出力と同一のバイト列を返す | I1 |
| 回復可能な構文エラーと幅 0 の回復ノードを含む入力 | エラー一覧を含め従来の出力と同一のバイト列を返す | I1, I2 |

## 受けいれ条件

- `A1`: `cabal test peg-runtime peg-cli`（[ADR 0144](0144-direct-cbor-encoding-from-green-tree.md) `I1`〜`I4`、[ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md) `I1`、および本 ADR の `I1`〜`I2` のテストを含む）と `scripts/test-peghs.sh` がすべて通る。
- `A2`: 同一環境（`peg-hs-bench`、`+RTS -T -A64m`）で、`json large / cbor` の累積ヒープ割り当て量が現行値 1,135,423,736 B から出力サイズ近傍（250 MB 以下、78% 以上削減）まで減少し、経過時間中央値が現行値 419.252 ms から 30% 以上短縮（290 ms 以下）される。

## テスト設計

実装前に以下のテストを追加し、出力バイト列の完全一致と位置計算の同値性を確かめる。

- `ADR 0150 I1: optimized Direct CBOR matches pure renderCbor byte-for-byte`: `packages/peg-runtime/test/Main.hs` に、深い入れ子（深さ 32 以上）や 256 要素超の配列を含む構文木について `renderParseResultCbor` と `renderCbor . parseResultJson` のバイト列一致を確かめるテストを追加する。
- `ADR 0150 I2: unboxed advance# with ASCII fast path matches reference advance`: `packages/peg-runtime/test/Main.hs` に、ASCII 連続文字列、先頭と末尾の改行、および 2〜4 バイト UTF-8 文字が混在する入力に対する QuickCheck プロパティを追加し、`advance#` と基準 `advance` の一致を確かめる。

## トレードオフ

`nodeDirect` で `moveBytes` をなくすために事前の子要素数カウントや位置計算を行うと、木ノードごとの前処理コストがわずかに増える。
しかし、深い木で子要素バイト列全体を親の階層数だけ繰り返しコピーするコストに比べると極めて小さく、出力サイズに比例した O(N) の書き込み量を保証できる。

## 参考文献

- [1] [2026-12-18 ボトルネック調査記録](../benchmarks/2026-12-18-post-adr0145-bottleneck.md)、2026-12-18 参照。
- [2] [ADR 0144](0144-direct-cbor-encoding-from-green-tree.md)（Green tree からの直接 CBOR 符号化）、2026-12-18 参照。
- [3] [ADR 0147](0147-separate-pure-cbor-builder-for-mimoid-entry.md)（純粋 Builder 経路と Foreign 直接書込経路の分離）、2026-12-18 参照。
