# ADR 0128: 解析結果の CBOR をストリームに書く

Status: accepted-pending

## 文脈

[ADR 0107](0107-cbor-output-of-the-parse-command.md) は、`peg-hs parse --format cbor` が解析結果を一つの CBOR データ項目にして標準出力へ書くと定めた。
指示者は CBOR 出力をストリームにも対応させるよう求めた。
この ADR でいうストリーム出力は、ファイルやパイプに、符号化が済んだバイトから順に書くことを指す。

## 調査した事項

`Peg.Runtime.Cbor` は `Builder` で CBOR を符号化し、`renderCbor` が結果全体を厳密な `ByteString` にまとめる。
インタプリタと生成パーサーは、この `ByteString` を標準出力へ書く（`packages/peg-runtime/src/Peg/Runtime/Cbor.hs`、`packages/peg-cli/app/Command/Parse.hs`）。

コンパイル経路では、親の `peg-hs` も生成パーサーの出力をすべて読み、子プロセスの終了を待ってから書く。
そのため、生成パーサーだけを変更しても、親の標準出力に接続したパイプは処理の途中でバイトを受け取れない（`packages/peg-cli/app/ProcessBytes.hs`、`packages/peg-cli/app/Command/Parse.hs`）。

## 実装すること

`Peg.Runtime.Cbor` に `hPutCbor :: Handle -> Json -> IO ()` を公開する。
`renderCbor` と同じ `Builder` を使い、`Data.ByteString.Builder.hPutBuilder` でハンドルへ書く。
ハンドルのバッファリング設定とクローズは呼び出し側が管理する。

`peg-hs parse --format cbor` は、インタプリタ経路とコンパイル経路の両方で `hPutCbor` を使う。
コンパイル経路では生成パーサーに親の標準出力と標準エラーを継承させ、標準入力には EOF を渡す。
親は生成パーサーの終了状態を返す。
生成する `main` を変えるため、埋め込みのランタイムソースを再生成し、キャッシュキーに含まれる `mainVersion` を上げる。

## 実装しないこと

入力の逐次解析、CBOR Sequences（RFC 8742）、長さを後から決める CBOR の符号化は対象外とする。
既存の FFI と Wasm は各 API の契約に従って結果を一括で返す。

## CLI の呼び出しとヘルプ

既存の `--format cbor` でストリーム出力を使う。
次の例では、`tee` が標準入力からバイトを受け取りながらファイルに書く。
`--interpret` を付けた場合も同じようにパイプにつなげられる。
`peg-hs parse --help` のオプションと表示は現行どおりとする。

```sh
peg-hs parse --format cbor Grammar.hpeg input.txt | tee result.cbor >/dev/null
```

## 不変条件

- `I1`: 書き込みに成功した任意の `Json` 値について、`hPutCbor` が書くバイト列は `renderCbor` の結果と等しい。
- `I2`: 解析結果を最後まで書き出したとき、標準出力は [ADR 0107](0107-cbor-output-of-the-parse-command.md) の CBOR データ項目一つで、構文エラーがあれば終了状態は 1、なければ 0 である。
- `I3`: 文法の検査、入力の読み込み、UTF-8 の検査、またはコンパイルの段階で失敗したとき、標準出力は空である。
- `I4`: 生成パーサーが標準出力へ書いてフラッシュしたバイトは、生成パーサーの終了前でも親の標準出力から読める。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空の配列、空の写像、複数バイトの UTF-8 を含む値 | 一括で書く関数と同じバイト列 | I1 |
| 書き込みバッファより大きい解析結果を生む文法と入力 | `renderCbor` と同じバイト列を出力し、既存の復号器で一つの項目として読める | I1, I2 |
| 回復できる構文エラーを含む入力 | 構文エラーを含む項目一つと終了状態 1 | I2 |
| 読めないファイル、不正な UTF-8、誤りを含む文法、コンパイルの失敗 | 標準出力は空 | I3 |
| 先頭のバイトを書き、テストの合図まで終了を待つ生成パーサー | テストが合図を送る前に、親の標準出力から先頭のバイトを読める | I4 |

## 受けいれ条件

- `A1`: 英語と日本語の仕様書と README が、`--format cbor` で一つのデータ項目を順に書き出せることを示す。

## テスト設計

実装前に新しいテストを追加し、現行の実装で失敗することを確かめる。

- peg-runtime の `ADR 0128 I1: …` は、不変条件の表の値とランダムに生成した `Json` をハンドルに書き、`renderCbor` のバイト列と比べる。
  大きな文字列の後に続く値の評価で例外が起きる入力も使い、先行するバイトが出力先に届くことを確かめる。このときは書き込み先をバッファリングしない設定で開く。
- peg-cli の `ADR 0128 I2, I3: …` は、コンパイル経路とインタプリタ経路で、解析結果、終了状態、解析前に失敗した場合の空の出力を確かめる。
  コンパイル段階で失敗するケースはコンパイル経路で確かめる。
- peg-cli の `ADR 0128 I4: …` は、テスト用の生成パーサーに既知のバイト列を書かせ、親の標準出力からそれが読めた後に子プロセスへ終了の合図を出す。
  タイムアウトは失敗したテストの後片付けに使う。
- `A1` は実装のプルリクエストで文書を読んで確かめる。

## トレードオフ

既存の復号器は同じバイト列を読める。
CBOR の配列、写像、文字列はヘッダーを書く時点で長さを求める必要があるため、この変更で省けるのは、符号化済みの出力全体をためる処理である。
解析の処理中や出力先への書き込み中に例外で中断した場合は、CBOR 項目の途中までが出力先に残りうる。

## 参考文献

- [ADR 0107](0107-cbor-output-of-the-parse-command.md)
- [RFC 8949 §3.1](https://www.rfc-editor.org/rfc/rfc8949#section-3.1)
- [Data.ByteString.Builder の hPutBuilder](https://hackage.haskell.org/package/bytestring/docs/Data-ByteString-Builder.html#v:hPutBuilder)
