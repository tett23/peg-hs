# ADR 0107: `peg-hs parse` の CST と AST を CBOR でも出す

Status: superseded [{"part":"実装の置き場所（CLI の CBOR 書き出し）","by":["docs/adr/0128-stream-cbor-output.md"],"kind":"replace"}]

## 文脈

[ADR 0105](0105-json-output-of-the-parse-command.md) は、`peg-hs parse --format json` が CST、AST、構文の誤りを一つの JSON で出すと決めた。
JSON は Haskell 以外の言語から読めるが、テキストなので大きな木では出力が大きく、読み手は文字列から数を読み直す。

指示者は、同じ出力を CBOR（RFC 8949）でも出すことを求めた。
CBOR は JSON のデータの型（数、文字列、真偽値、null、配列、写像）を含み、それを広げたバイナリの形式で、多くの言語にライブラリがある。
この ADR は、`--format cbor` の出力を、[ADR 0105](0105-json-output-of-the-parse-command.md) の JSON と同じ値を CBOR で書いたものと決める。

## 調査した事項

- [ADR 0105](0105-json-output-of-the-parse-command.md) は accepted-pending で、実装はプルリクエスト 168 にある。
  [ADR 0105](0105-json-output-of-the-parse-command.md) は、書き出し専用の JSON の型と `renderJson` を peg-runtime の `Peg.Runtime.Json` に置き、CST と構文の誤りを JSON にする関数も peg-runtime に置くと決めている。
  コンパイルの経路とインタプリタの経路が同じ関数を使う。
- プルリクエスト 168 の `Json` の型（`packages/peg-runtime/src/Peg/Runtime/Json.hs:48-54`）は、`JNull`、`JBool !Bool`、`JNumber !Int`、`JString !Text`、`JArray [Json]`、`JObject [(Text, Json)]` の構築子を持つ。
  [ADR 0105](0105-json-output-of-the-parse-command.md) の出力が作る数は位置の `offset`、`line`、`column` だけで、`JBool` は使わない（`git grep -n 'JBool\|JNumber' pr168 -- packages` は Json.hs の外で一件も返さない）。
- プルリクエスト 168 の生成する `main`（`packages/peg-cli/app/Command/Parse.hs:365-396`）は、引数のモード（`"ast"`、`"cst"`、`"json"`）で出し方を分け、JSON を `TIO.putStrLn (renderJson …)` で UTF-8 の Text として書く。
  コンパイルしたパーサーのキャッシュの鍵は `mainVersion`（同 337-338 行、いまは `"3"`）を含む。
- `git grep -il cbor origin/main` の出力は空で、リポジトリに CBOR の実装も依存もない。
- [ADR 0035](0035-language-server.md) の 84 行と [ADR 0010](0010-json-conformance.md) の 54 行は、aeson などの既存の JSON のライブラリへの依存を退けている。
  全リポジトリ共通の決まりは、ライセンスに問題がなく再実装がたやすいものは依存に入れず再実装するとしている。
- [ADR 0106](0106-english-specification-with-a-japanese-translation.md) は main で accepted で、仕様書は英語版の `docs/specifications.md` と日本語版の `docs/specifications.ja.md` に分かれている。
- RFC 8949 について、次のことを原文で確かめた。
  - 3 節は、初めのバイトの上位 3 ビットを主の型（major type）、下位 5 ビットを追加の情報とし、追加の情報が 24 未満ならそれが引数の値で、24、25、26、27 なら続く 1、2、4、8 バイトが引数の値だと定める。
  - 3.3 節の表は、単純値（simple value）の 20 を false、21 を true、22 を null と定める。
  - 4.1 節（Preferred Serialization）は、引数を最も短い形で書き、長さが分かっているときは長さを前に書く形（definite length）を使うことを勧める。
  - 4.2.1 節（Core Deterministic Encoding Requirements）は、加えて、長さを後から決める形（indefinite length）を禁じ、写像の鍵を符号（encoding）のバイト列の辞書順に並べることを求める。
  - 付録 A は、値とその符号の対の例を挙げている（`0` は `0x00`、`-1000` は `0x3903e7`、`null` は `0xf6` など）。

## 実装すること

### コマンド

- `peg-hs parse` の `--format` に `cbor` を加える。
- `--format cbor` は、同じ文法と入力で `--format json` が書く JSON の値を、下の対応で CBOR の一つのデータ項目にして標準出力に書く。
  末尾に改行を付けない。
- 経路（`--interpret` の有無）、解析のしかた（誤りの回復）、終了状態、標準エラーは、`--format json` と同じとする。
  `--format json` が JSON を書かない場合（文法の誤り、読めないファイル、不正な UTF-8、使い方の誤り、GHC の誤り）は、`--format cbor` も標準出力に何も書かない。

### JSON の値と CBOR の対応

この節では、主の型は RFC 8949 の major type を、単純値は simple value を、符号は encoding を指す。

| `Json` の値 | CBOR |
| --- | --- |
| `JObject` | 長さを前に書く写像（主の型 5）。鍵は文字列（主の型 3）。鍵の並びは `JObject` の並びと同じ |
| `JArray` | 長さを前に書く配列（主の型 4） |
| `JString` | 長さを前に書く UTF-8 の文字列（主の型 3）。長さはバイトで数える |
| `JNumber n`（`n` が 0 以上） | 符号なし整数（主の型 0）、引数は `n` |
| `JNumber n`（`n` が負） | 負の整数（主の型 1）、引数は `-1 - n` |
| `JBool False`、`JBool True` | 単純値 20（`0xf4`）、21（`0xf5`） |
| `JNull` | 単純値 22（`0xf6`） |

- 整数と長さの引数は、RFC 8949 の 4.1 節の Preferred Serialization のとおり最も短い形で書く。
- 写像の鍵の並びは、`JObject` の並び（JSON のメンバの並び）と同じにする。
  RFC 8949 の 4.2.1 節の鍵の並べ方（符号のバイト列の辞書順）には従わない。
  並びは [ADR 0105](0105-json-output-of-the-parse-command.md) が決めているので、同じ値には同じバイト列が出る。
- 長さを後から決める形、タグ、浮動小数点数、バイト列（主の型 2）、20 から 22 のほかの単純値は使わない。
- `JBool` と負の `JNumber` は [ADR 0105](0105-json-output-of-the-parse-command.md) の出力には現れないが、`renderCbor` がどの `Json` の値にも定まるように、対応を決めておく。

### 実装の置き場所

- peg-runtime に `Peg.Runtime.Cbor` を置き、`Json` の値を上の対応で CBOR のバイト列にする関数 `renderCbor :: Json -> ByteString` を公開する。
  CBOR の値の型は別に作らない。
- 依存は足さず、符号の書き出しを再実装する。
- インタプリタの経路は、`--format json` と同じ値を作り、`renderJson` の代わりに `renderCbor` のバイト列を標準出力に書く。
- コンパイルの経路では、生成する `main` にモード `"cbor"` を加える。
  `"cbor"` は `"json"` と同じ値を作り、`renderCbor` のバイト列を `Data.ByteString.hPut stdout` で書く（Text の符号化を通さない）。
  実行ファイルは `--format json` のものを共有し、`mainVersion` を上げる。

### 文書

- 英語版の `docs/specifications.md` と日本語版の `docs/specifications.ja.md` の `peg-hs parse` の項に、`--format cbor` と上の対応を書く（[ADR 0106](0106-english-specification-with-a-japanese-translation.md)）。
- `peg-hs parse --help` の `--format` の値の一覧と例、`--format` の誤りの文言に `cbor` を加える。
- README の英語版と日本語版の `parse` の説明に `--format cbor` を加える。

## 実装しないこと

- CBOR の読み取り（復号）を製品のコードに置くこと。テストのための復号は、テストのコードにだけ置く。
- RFC 8949 の 4.2.1 節の鍵の並べ方。並びは JSON と同じにする。
- CBOR のタグ（日時、大きな数など）、CBOR Sequences（RFC 8742）、CDDL の文書。
- JSON の値の形を変えること。CBOR は同じ値の別の符号である。
- `--format ast`、`--format cst`、`--format all`、`--format json` の出力と終了状態を変えること。

## 不変条件

- `I1`: `--format json` が JSON を書くどの文法と入力についても、`--format cbor` の標準出力をテストの復号器で `Json` の値に読み戻し、`renderJson` で書いて改行を一つ足したバイト列は、同じ文法と入力と経路の `--format json` の標準出力のバイト列と等しい。終了状態も等しい。
- `I2`: どの `Json` の値 `v` についても、`renderCbor v` はちょうど一つの CBOR のデータ項目で、テストの復号器で読むと `v` に戻る。整数と長さの引数は最も短い形で、長さを後から決める形、タグ、浮動小数点数、バイト列、20 から 22 のほかの単純値を含まない。
- `I3`: `%env` のない、インタプリタが解釈できる文法とどの入力についても、`--format cbor` の標準出力のバイト列と終了状態は、`--interpret` の有無によらず同じである。
- `I4`: `--format json` が JSON を書かない文法と入力については、`--format cbor` の標準出力は空で、標準エラーと終了状態は `--format json` と同じである。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 整数 0、23、24、255、256、65535、65536、4294967295、4294967296 | `0x00`、`0x17`、`0x1818`、`0x18ff`、`0x190100`、`0x19ffff`、`0x1a00010000`、`0x1affffffff`、`0x1b0000000100000000` | I2 |
| 整数 -1、-24、-25、-256、-257、-65536、-65537、-4294967296、-4294967297 | `0x20`、`0x37`、`0x3818`、`0x38ff`、`0x390100`、`0x39ffff`、`0x3a00010000`、`0x3affffffff`、`0x3b0000000100000000` | I2 |
| `Int` の最大と最小（9223372036854775807、-9223372036854775808） | `0x1b7fffffffffffffff`、`0x3b7fffffffffffffff` | I2 |
| 文字列（空、`"a"`、23 バイト、24 バイト、255 バイト、256 バイト、`あ` を 8 つ並べた 24 バイト） | 頭のバイトは `0x60`、`0x61`、`0x77`、`0x7818`、`0x78ff`、`0x790100`、`0x7818` で、その後に UTF-8 のバイト列が続く | I2 |
| 配列（長さ 0、23、24） | 頭のバイトは `0x80`、`0x97`、`0x9818` | I2 |
| 写像（長さ 0、23、24） | 頭のバイトは `0xa0`、`0xb7`、`0xb818` | I2 |
| `false`、`true`、`null` | `0xf4`、`0xf5`、`0xf6` | I2 |
| [ADR 0105](0105-json-output-of-the-parse-command.md) の不変条件の表の行のうち JSON を書くもの | 読み戻して書いた JSON は `--format json` の出力と等しく、終了状態も等しい | I1 |
| 上の行のうち `%env` のないものを、`--interpret` の有無だけ変えて | 同じバイト列と終了状態 | I3 |
| 不正な UTF-8 を含む入力、文法の誤りを含む文法 | 標準出力は空、標準エラーと終了状態は `--format json` と同じ | I4 |

## 受けいれ条件

- `A1`: `peg-hs parse --help` が `--format cbor` を示す。
- `A2`: 英語版と日本語版の仕様書と README が `--format cbor` と対応を書いている。

## テスト設計

先に書き、いまの実装で失敗させる。

- `ADR 0107 I2: …` の名前で、peg-runtime のテストに、不変条件の表の I2 の行を表のバイト列と比べるテストを加える。
  加えて、RFC 8949 の付録 A の例のうち、`Json` の値で表せて長さを前に書くものをすべて比べる。
  除くのは、`Int` の範囲を超える整数（`18446744073709551615` など）、浮動小数点数、タグ、バイト列、鍵が文字列でない写像（`{1: 2, 3: 4}`）、20 から 22 のほかの単純値（`undefined`、`simple(16)` など）、長さを後から決める形の例である。
- `ADR 0107 I2: …` の名前で、QuickCheck の性質テストを書く。
  ランダムな `Json` の値を `renderCbor` で符号にし、テストの復号器で読むと残りのバイトなしに元の値に戻ること、どの引数も最も短い形であることを確かめる。
  テストの復号器は、この ADR の対応で使う形だけを読み、ほかの形では失敗する。
- `ADR 0107 I1: …` の名前で、peg-cli のテストに、不変条件の表の I1 の行を `--interpret` の経路で確かめるテストを加える。
- `ADR 0107 I1, I3: …` の名前で、同じ行をコンパイルの経路でも動かし、I1 と、`--interpret` の経路とのバイト列と終了状態の一致を確かめる。
  [ADR 0105](0105-json-output-of-the-parse-command.md) の I1 のテストと同じく GHC を使うので、CI の Haskell のジョブで動かす。
- `ADR 0107 I4: …` の名前で、不変条件の表の I4 の行を `--interpret` の経路で確かめる。
- `A1` は `help-parse.txt` のゴールデンで確かめる。
  `A2` は、実装のプルリクエストで文書を読んで確かめる。

## トレードオフ

- 鍵の並びを RFC 8949 の 4.2.1 節に合わせないので、Deterministically Encoded CBOR を求める読み手には、そのままでは合わない。
  並びは JSON と同じで固定なので、同じ値に同じバイト列が出ることは保つ。
- CBOR の符号を再実装するので、その正しさはテスト（RFC 8949 の付録 A の例、境界の値、読み戻す性質）に頼る。
- この ADR は [ADR 0105](0105-json-output-of-the-parse-command.md) の実装に依る。
  [ADR 0105](0105-json-output-of-the-parse-command.md) の実装が main に入るまで、この ADR の実装に入れない。

## 参考文献

- [ADR 0010](0010-json-conformance.md)：JSON の適合性
- [ADR 0035](0035-language-server.md)：言語サーバー（aeson に依存しない）
- [ADR 0105](0105-json-output-of-the-parse-command.md)：`peg-hs parse` の CST と AST を JSON で出す
- [ADR 0106](0106-english-specification-with-a-japanese-translation.md)：仕様書の英語版と日本語版
- RFC 8949：Concise Binary Object Representation (CBOR)。https://www.rfc-editor.org/rfc/rfc8949
