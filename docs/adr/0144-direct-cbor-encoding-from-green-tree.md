# ADR 0144: Green tree からの直接 CBOR 符号化で構文木の出力を高速化する

Status: accepted-pending

## 文脈

[ADR 0107](0107-cbor-output-of-the-parse-command.md) と [ADR 0128](0128-stream-cbor-output.md) により、`peg-hs parse --format cbor` は解析結果を一つの CBOR データ項目として出力する。
同様に、[ADR 0136](0136-compile-generated-parsers-with-mimoid.md) が導入した外部言語向けエントリ `Peg.Runtime.Entry.parseCborCst` も、構文木と構文エラーの組を CBOR のバイト列へ符号化して返す。

しかし現在の実装は、構文木を一度中間表現である `Json` 値へ変換し、その後に `Peg.Runtime.Cbor` で CBOR へ符号化する二段階の構成になっている。
その結果、大きな入力では CBOR 出力の所要時間とメモリ割り当てがパース自体を大きく上回り、全体のスループットを制限している。

## 調査した事項

### ベンチマークとプロファイルの実測

`/tmp/peg-hs-bench/logs/bench.tsv` の計測では、large JSON（入力 861,683 B、構文木サイズ 2,747,263、CBOR 出力 189,347,663 B）の `parse` フェーズの中央値は 9,194.2 ms（累積割り当て約 2.92 GB）であった。
同じ入力に対する `cbor` フェーズの中央値は 29,964.7 ms（`parse` の 3.26 倍）であり、累積割り当ては約 19.00 GB、GC 時間は 15,256.1 ms に達した。
また、同じ入力の単発実行ログ（`rts-json-large-cbor.log`）では、最大常駐メモリ（maximum residency）が 937,167,232 B（約 937.2 MB）であった。

medium JSON（入力 83,180 B）の GHC プロファイル（`prof-json-medium-cbor.prof`、総時間 2.84 s、総割り当て 3,024,844,688 B）では、処理時間の大部分を CBOR 符号化と中間 JSON 構築が占めていた。
具体的には、`Peg.Runtime.Cbor.item` 内のラムダ群が時間 23.7%（割り当て 25.4%）、`Cbor.string` と `Cbor.string.bytes` が時間 18.3%（割り当て 24.2%）、`Cbor.headOf.initial` が時間 15.6%（割り当て 19.0%）、`Cbor.headOf` 本体が時間 6.2%（割り当て 4.8%）を占めた。
さらに、`Peg.Runtime.Json` の `syntaxJson` 系と `rangeJson` も時間 3.6%（割り当て 7.7%）を費やしていた。

### 現在の符号化経路

`packages/peg-runtime/src/Peg/Runtime/Entry.hs:59-60` の `parseCborCst` は、`parseResultJson name tree errs Nothing` で `Json` 値を組み立ててから `renderCbor` に渡している。
`packages/peg-cli/app/Command/Parse.hs:242-243`（インタプリタ経路）および `:441-444`（コンパイル経路の生成 `main`）も同様に、`parseResultJson` の結果を `hPutCbor stdout` へ渡している。

`packages/peg-runtime/src/Peg/Runtime/Json.hs:98-167` では、`syntaxJson` が `syntaxChildrenWithTokens` を呼ぶため、ノードとトークンごとに位置付きビュー `SyntaxNode` と `SyntaxToken` を生成し、さらに `JObject` の連想リストや `rangeJson` 用の `JObject` を毎回ヒープに割り当てる。
続いて `packages/peg-runtime/src/Peg/Runtime/Cbor.hs:43-78` では、`item` がリストの長さを `length` で数え、キー文字列のたびに `string` 内の `TE.encodeUtf8` で一時 `ByteString` を割り当て、`headOf` で小さな `Builder` を多数連結している。

### 利用可能な基盤

[ADR 0134](0134-expose-the-green-syntax-tree.md) により、`packages/peg-runtime/src/Peg/Runtime/Syntax.hs` は `syntaxGreen :: SyntaxNode -> GreenNode` を公開している。
`GreenNode` と `GreenToken` は親や絶対位置を持たないため、ルートの開始位置 `syntaxPos root (fst (syntaxRange root))` からトークンテキストを `advance` で順にたどれば、`syntaxJson` と同一の `Pos` と `range` を位置付きビューなしで計算できる。

`packages/peg-runtime/peg-runtime.cabal` が依存する `text >=2.0.2 && <2.2` には、`Data.Text.Foreign.lengthWord8` と `Data.Text.Encoding.encodeUtf8Builder` が含まれている。
これらを組み合わせれば、一時的な厳密 `ByteString` を作らずに UTF-8 バイト長を取得し、`Builder` へ直接テキストを書き出せる。

## 実装すること

### Green tree からの直接 CBOR 符号化

`Peg.Runtime.Cbor` に、`Json` 中間値を経由せず `SyntaxNode`、`[SyntaxError]`、`Maybe Json` から直接 CBOR の `Builder` を生成する関数 `renderParseResultCbor` と `hPutParseResultCbor` を追加する。
構文木の走査は `syntaxGreen` で得た `GreenNode` と `GreenToken` に対して直接行い、`SyntaxNode` と `SyntaxToken` の位置付きビュー構築および `JObject` や `JArray` の中間割り当てを排除する。

位置情報の計算は、ルートの開始位置を起点に 1 パスの状態引き回しで行い、各ノードおよびトークンの開始位置と終了位置をその場で CBOR のマップへ書き出す。
`Maybe Json` で渡される `ast` フィールドと、構文エラーの詳細は、既存の構造に合わせて同じ CBOR 出力ストリームへ直列化する。

### 定数ヘッダの事前符号化と一時 ByteString の排除

CBOR 出力に繰り返し現れる固定のマップヘッダ（例として要素数 3、5、2 のマップ開始バイト）、固定キー（`cst`、`ast`、`errors`、`type`、`kind`、`label`、`range`、`children`、`text`、`start`、`end`、`offset`、`line`、`column`、`message`、`expected`、`rendered`）、および固定値（`rule`、`error`、`token`、`name`、`literal`、`class`、`any`、`end`）は、CBOR ヘッダ付きの定数 `Builder`（または厳密 `ByteString` を包んだ `B.byteString`）として事前定義する。
これにより、ノードやトークンごとのマップキーに対する `TE.encodeUtf8` と `headOf` の再計算を省く。

動的な `Text` 値（トークンの `text`、ラベル、`kind` 名、エラーの `rendered` など）は、`Data.Text.Foreign.lengthWord8` で UTF-8 バイト長を求め、`headOf 3` と `TE.encodeUtf8Builder` を直接連結する。
`nameOfSyntaxKind` の結果は呼び出しごとにテーブルまたは配列へキャッシュし、同じ `SyntaxKind` に対する名前解決と UTF-8 符号化の重複をなくす。
また、`headOf` には 0 から 23 までの小さな整数向けのインライン高速パスを設け、`Builder` の生成と結合のオーバーヘッドを下げる。

### 呼び出し元の切り替え

`Peg.Runtime.Entry.parseCborCst`（`Entry.hs:59-60`）は、`renderCbor (parseResultJson ...)` の代わりに `renderParseResultCbor` を呼ぶように変更する。
`packages/peg-cli/app/Command/Parse.hs` のインタプリタ経路（`:242-243`）および生成パーサの `main` テンプレート（`:441-444`）も、`hPutParseResultCbor stdout` を使うように切り替える。
生成 `main` テンプレートの変更に伴い、埋め込みランタイムソースの更新とキャッシュキー `mainVersion` の引き上げを行う。

既存の `renderCbor :: Json -> ByteString` と `hPutCbor :: Handle -> Json -> IO ()` は公開 API として維持し、文字列の直接書き出しや `headOf` の高速パスを共有する。

## 実装しないこと

JSON 出力経路（`Peg.Runtime.Json.renderJson`）を直接符号化に書き換える作業は、本 ADR では行わない。
RFC 8949 に準拠した CBOR 出力形式（マップのメンバー順、最短形式整数、不定長不使用）および既存の JSON スキーマは変更しない。
パーサランタイム自体の解析速度の改善は [ADR 0145](0145-speed-up-packrat-parser-runtime.md) で扱う。

## 型とデータ構造

`Peg.Runtime.Cbor` に次の公開関数を追加する。

```haskell
renderParseResultCbor
  :: (SyntaxKind -> Text)
  -- ^ @nameOfSyntaxKind@ of the generated module or interpreter
  -> SyntaxNode
  -- ^ root CST node
  -> [SyntaxError]
  -- ^ syntax errors from recovery
  -> Maybe Json
  -- ^ optional AST value
  -> BS.ByteString

hPutParseResultCbor
  :: Handle
  -> (SyntaxKind -> Text)
  -> SyntaxNode
  -> [SyntaxError]
  -> Maybe Json
  -> IO ()
```

`SyntaxKind` から事前符号化済み CBOR テキスト文字列へのキャッシュはモジュール内部の実装詳細とし、外部には公開しない。

## 不変条件

- `I1`: 任意の有効な `SyntaxNode`、`[SyntaxError]`、`SyntaxKind -> Text`、および `Maybe Json` について、`renderParseResultCbor name root errs ast` の出力バイト列は、従来の `renderCbor (parseResultJson name root errs ast)` の出力バイト列と 1 バイトも違わず完全に一致する。
- `I2`: `hPutParseResultCbor` がハンドルに書き込むバイト列は `renderParseResultCbor` の戻り値と完全に一致し、書き出し途中でもバッファフラッシュ単位でストリーム出力される（[ADR 0128](0128-stream-cbor-output.md) の契約を保つ）。
- `I3`: `parseCborCst` は不正な UTF-8 バイト列を受け取った場合、パーサを起動せず終了コード 2 と所定のエラー CBOR オブジェクトを返す。
- `I4`: 空入力、マルチバイト UTF-8 文字を含む入力、改行と非改行が混在する入力、幅 0 の回復ノードおよび回復エラーを含む入力でも、`Pos`（`offset`、`line`、`column`）の計算結果が `syntaxJson` と一致する。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空入力を受理する文法と空のエラー一覧 | 従来の `renderCbor (parseResultJson ...)` と同一のバイト列 | I1, I4 |
| ASCII とマルチバイト UTF-8 文字が混在し、深い入れ子を持つ正常入力 | 従来の出力と同一のバイト列で、`offset`、`line`、`column` が一致する | I1, I4 |
| 回復可能な構文エラーと幅 0 の回復ノードを含む入力（`ast = Nothing` および `Just`） | エラー一覧と `ast = null` を含め従来の出力と同一のバイト列 | I1, I4 |
| 不正な UTF-8 バイト列を `parseCborCst` に渡す | パーサを呼ばず終了コード 2 とエラー CBOR を返す | I3 |
| 書き込みバッファより大きい解析結果を `hPutParseResultCbor` でハンドルへ書く | `renderParseResultCbor` と同一のバイト列が書かれ、先行バイトを途中で読める | I2 |

## 受けいれ条件

- `A1`: 既存の `peg-runtime`、`peg-cli`、`peg-clib` の CBOR 関連テストがすべて通る。
- `A2`: 同一環境（`peg-hs-bench`、large JSON 861,683 B）における `cbor` フェーズの中央値時間が現行比 1/3 以下（10,000 ms 未満）かつ累積メモリ割り当てが現行 19.00 GB の 1/4 以下（4.75 GB 未満）になる。
- `A3`: CLI や公開 API の仕様に変更がある場合、英語および日本語の仕様書と README が最新化されている。

## テスト設計

実装前に以下のテストを追加し、現行実装との比較および不変条件を検証する。

- `peg-runtime` に `ADR 0144 I1: direct CBOR matches renderCbor . parseResultJson` を追加し、HUnit の境界入力（空入力、日本語マルチバイト文字、改行混在、深い入れ子、構文エラー回復あり、AST ありとなし）と QuickCheck のランダム生成構文木でバイト列の完全一致を検査する。
- `peg-runtime` に `ADR 0144 I2: hPutParseResultCbor streams identical bytes to renderParseResultCbor` を追加し、無バッファ設定のハンドルへの書き出し結果と `renderParseResultCbor` の一致、および途中評価の例外時に先行バイトが到達することを確かめる。
- `peg-runtime` の既存テスト（`parseCborCst` の不正 UTF-8 入力）を `ADR 0144 I3: parseCborCst rejects invalid UTF-8 without parsing` として維持し、確認する。
- `peg-runtime` に `ADR 0144 I4: green traversal matches syntaxJson positions` を追加し、幅 0 回復ノードとサロゲート外文字を含む入力で `offset`、`line`、`column` が一致することを確かめる。
- `A2` は `peg-hs-bench single json large cbor 5` を実装前後で実行し、中央値時間と累積割り当ての比較記録を `docs/benchmarks/` に残す。

## トレードオフ

`Json` 中間 AST を介さずに直接 CBOR を符号化すると、`SyntaxNode` の位置付きビュー構築とキー文字列の動的符号化がなくなり、時間とメモリ割り当てを大幅に削減できる。
一方で、`Peg.Runtime.Json` の `syntaxJson` と `Peg.Runtime.Cbor` の直接走査の二箇所に CST の JSON 構造定義が重複するため、将来 CST の JSON スキーマを変更する際は両方を同時に更新する必要がある。
このリスクは `I1` の自動比較テストで緩和する。

## 参考文献

- [ADR 0107](0107-cbor-output-of-the-parse-command.md)
- [ADR 0128](0128-stream-cbor-output.md)
- [ADR 0134](0134-expose-the-green-syntax-tree.md)
- [ADR 0136](0136-compile-generated-parsers-with-mimoid.md)
- [ADR 0145](0145-speed-up-packrat-parser-runtime.md)
- [RFC 8949: Concise Binary Object Representation (CBOR)](https://www.rfc-editor.org/rfc/rfc8949)
