# ADR 0112: wasm の `parse` に、人の読む CST、JSON、CBOR の出力を足す

Status: accepted-pending

## 文脈

リリースの `peg-hs.wasm` の `parse` ([ADR 0090](0090-grammar-interpreter-without-ghc.md)) は、文法のインタープリターで入力を解析し、`{"diagnostics", "accepted", "parseError", "tree"}` を JSON で返す。
`tree` は CST だけで、AST も、回復した構文エラーも返さない。

一方、`peg-hs parse --interpret` は、同じインタープリターで次の三つを書ける。

- `--format cst`: 人の読む木。
- `--format json`: CST、AST、構文エラーを一つの JSON にしたもの ([ADR 0105](0105-json-output-of-the-parse-command.md))。
- `--format cbor`: その JSON と同じ値の CBOR ([ADR 0107](0107-cbor-output-of-the-parse-command.md))。

wasm の利用者 (ブラウザ、Deno、wasm を読み込む Rust などのプログラム) にも、この三つを同じ形で返したい。
この ADR は、`parse` の要求に `format` を足し、CLI と同じ内容を返せるようにする。
`format` を省いたときの応答は今のまま変えない。

## 調査した事項

`wasm/src/Peg/Wasm.hs` の `parseInputJson` (88 行) は、要求から `grammar`、`input`、`entry`、`imports` をこの順に読み、`interpreted` (98 行) で文法を検査して `interpret ip entry input` を呼ぶ。
成功なら `tree` に `treeValue` の木を、失敗なら `parseError` に `parseErrorValue` を入れる。
応答の JSON は `Peg.Lsp.Json` の `Value` で組み立て、`Peg.Lsp.Json` は修飾せずに読み込んでいる (34 行)。
`grammar` と `imports` の文字列は先頭の BOM を除くが、`input` はそのまま使う (91〜93 行、165〜180 行)。

診断の要素は `diagnostic` (221〜227 行) が作る。
鍵は `severity`、`line`、`column`、`message` の順で、ライブラリの診断だけが最後に `file` を持つ。
`line` と `column` は `int` (`Number . T.pack . show`、`packages/peg-lsp/src/Peg/Lsp/Json.hs` の 133〜134 行) で作る整数である。

`wasm/reactor/Reactor.hs` の `serve` (46〜60 行) は、要求を UTF-8 として読み、`Text -> Text` の関数に渡し、その結果を UTF-8 にして、先頭 4 バイトの長さ (リトルエンディアン) の後に置いたブロックを返す。
要求が UTF-8 でないときは `errorJson "the request is not UTF-8"` を返す。
Haskell の例外は、関数の外側の `try` で捕まえ、`{"error": "internal error: ..."}` の JSON にする。

`packages/peg-cli/app/Command/Parse.hs` の `interpretFile` は、`--interpret` で次のように書く。

- `--format json` と `--format cbor` では、`interpretValueRecover ip entry text` の木、エラー、AST を `parseResultJson (interpreterKindName ip) tree errs ast` に渡し、`renderJson` の結果に改行を付けて書くか、`renderCbor` の結果をそのまま書く。終了コードは、エラーが無ければ 0、あれば 1。
- `--format cst` では、`interpret` が成功すれば `Pretty.readable (T.unpack (debugTree (interpreterKindName ip) tree))` を標準出力に `putStr` で書き (217 行)、失敗すれば `renderParseError err` を標準エラーに一行で書く。

CLI は入力のファイルの先頭の BOM を除いてから解析する (`packages/peg-cli/app/FileIO.hs` の `decodeUtf8File`)。

`Pretty` は peg-cli の実行ファイルの中のモジュール (`packages/peg-cli/app/Pretty.hs`、`peg-cli.cabal` の `other-modules`) で、base だけに依存する。
peg-wasm からは、今は読めない。
`readable` は、`show` の出力の文字列の中の ASCII でない文字のエスケープを、文字に戻す関数である。

cabal の `hs-source-dirs` にパッケージの外のディレクトリ (`../shared`) を書いたパッケージは、`cabal-3.16.1.0 build` で警告 `[relative-path-outside]` (sdist の tarball では動かない) を出すが、ビルドできた。
peg-wasm は Hackage に出さない非公開のパッケージで、CI の `cabal check` (`ci.yml` の 122〜126 行) は `packages/*` だけを、`cabal sdist` (296 行) は `packages/` の下のパッケージだけを対象にする。

peg-wasm のライブラリは、`build-depends` に peg-runtime を持つが、bytestring を持たない (`wasm/peg-wasm.cabal` の 29〜37 行)。
`Peg.Runtime.Json` の `parseResultJson`、`renderJson`、`Json` (`JNumber !Int` を含む)、`Peg.Runtime.Cbor` の `renderCbor` は peg-runtime の公開モジュールにある。
`Peg.Runtime.Json` の `renderJson` は、`Peg.Lsp.Json` の `renderJson` と同じ名前である。
二つの `renderJson` は、どちらも空白を入れず、鍵を与えた順に書き、文字列のエスケープの規則が同じである。
`renderCbor` は長さの決まった形だけを書き、map は頭のバイト (major type 5) の後に鍵と値を与えた順に並べる (`packages/peg-runtime/src/Peg/Runtime/Cbor.hs` の 51 行、63〜68 行)。

`wasm/test/Main.hs` のテストは、`proc "peg-hs"` で peg-hs をその場で動かして比べる (185 行。`peg-wasm.cabal` の `build-tool-depends: peg-cli:peg-hs`)。
`test/golden/parse.jsonl` は、`parseInputJson` の応答を `goldenVsString` で書いたものである (452〜458 行)。
`wasm/test/wasm_test.ts` も、`native` (191〜204 行) で `PEG_HS` の peg-hs をその場で動かす。
その `call` (130〜141 行) は、応答を `TextDecoder("utf-8", { fatal: true })` で文字列にする。

## 実装すること

### 要求の `format`

`parse` の要求に、省略できる `format` を足す。
値は `"tree"`、`"cst"`、`"json"`、`"cbor"` のどれかで、省いたときと `null` のときは `"tree"` とする。
ほかの値や文字列でない値は、今の要求の誤りと同じく、JSON の `{"error": "format is not one of tree, cst, json or cbor"}` を返す。

要求は、`format`、`grammar`、`input`、`entry`、`imports` の順に検査する。
`format` を最初に読むのは、後の要求の誤りをどちらの形で返すかを決めるためである。

`"tree"` の応答は今のまま変えない。

### 診断

三つの新しい形の `diagnostics` は、`"tree"` の `diagnostics` と同じ値である。
JSON の応答では、`"tree"` と同じく `Peg.Lsp.Json` の `renderJson` で書く。
CBOR の応答では、`Peg.Lsp.Json` の `Value` を次の対応で `Peg.Runtime.Json` の `Json` に移し、`renderCbor` で書く。

- `Null`、真偽値、文字列、配列、オブジェクトは、同じ種類の値に移す。オブジェクトの鍵の順は変えない。
- `Number n` は、`n` を整数として読み、`JNumber` にする。診断の数は `int` で作る整数だけなので、整数として読めない `Number` は診断に現れない。移す関数は、読めない `Number` を `JNull` にする。

### `"cst"` の応答

`"cst"` の応答は JSON の object で、鍵を `diagnostics`、`output`、`message` の順に持つ。

- `diagnostics`: 文法、インタープリター、`entry` の誤り。誤りがあれば `output` と `message` は `null`。
- `output`: 入力を受理したとき、`peg-hs parse --interpret --format cst` が標準出力に書く文字列。受理しないときは `null`。
- `message`: 入力を受理しないとき、`peg-hs parse --interpret --format cst` が標準エラーに書く行 (`renderParseError` の結果。改行は含めない)。受理したときは `null`。

peg-wasm のライブラリは、`hs-source-dirs` に `../packages/peg-cli/app` を足し、`other-modules` に `Pretty` を足して、peg-cli と同じ `Pretty.hs` を読む。
写しは置かない。

### `"json"` の応答

`"json"` の応答は、次のバイト列 (UTF-8) である。

```text
{"diagnostics":D,"result":R}
```

- `D`: `diagnostics` の配列を `Peg.Lsp.Json` の `renderJson` で書いたもの。
- `R`: `diagnostics` が空なら、`parseResultJson` を `Peg.Runtime.Json` の `renderJson` で書いたもの (`peg-hs parse --interpret --format json` の標準出力から最後の改行を除いたもの)。空でなければ `null`。

### `"cbor"` の応答

`"cbor"` の応答は、JSON ではなく、一つの CBOR のデータ項目である。
そのバイト列は、次の連結である。

```text
0xA2 ++ cbor("diagnostics") ++ D ++ cbor("result") ++ B
```

- `cbor(s)` は、文字列 `s` を `renderCbor` で書いたもの (`"diagnostics"` は 0x6B と 11 バイト、`"result"` は 0x66 と 6 バイト)。
- `D`: `diagnostics` の配列を、上の対応で `Json` に移し、`renderCbor` で書いたもの。
- `B`: `diagnostics` が空なら、`parseResultJson` を `renderCbor` で書いたもの (`peg-hs parse --interpret --format cbor` の標準出力)。空でなければ 0xF6 (`null`)。

### 誤りの応答

要求が JSON でないとき、UTF-8 でないとき、メモリの外にあるとき、`format` が四つの値のどれでもないときは、`format` が決まらないので、今のまま JSON の `{"error": ...}` を返す。
`format` が `"cbor"` と読めた後の要求の誤り (`grammar` や `input` が無いなど) と Haskell の例外は、CBOR の map `{"error": m}` (先頭は 0xA1) で返す。
`format` が `"tree"`、`"cst"`、`"json"` のときの誤りと例外は、今と同じ JSON の `{"error": ...}` である。

呼び手は、応答の最初のバイトで、JSON (`{`、0x7B) と CBOR の map (0xA1 か 0xA2) を見分けられる。
このことを README に書く。

### 例外の扱いと `serve`

例外を CBOR で返すには、例外を捕まえる場所で `format` が分かっている必要がある。
そのため、`Peg.Wasm` は次の二つを公開する。

- `requestFormat :: Text -> Format`: 要求から `format` だけを読む。`format` が決まらないときは `Tree` を返す (その誤りは JSON で返すため)。
- `parseInput :: Text -> ByteString`: 応答のバイト列。`"tree"` では `TE.encodeUtf8 (parseInputJson q)` と等しい。

`Reactor.hs` の `parse` は、`try` の中で先に `requestFormat` を評価し、次に `parseInput` の結果を評価する。
`parseInput` の評価が例外を投げたとき、`requestFormat` が `Cbor` なら CBOR の `{"error": "internal error: ..."}` を、それ以外なら今と同じ JSON を書く。
`requestFormat` の評価が例外を投げたときは JSON を書く。
`serve` は、`Text -> Text` の関数のほかに、この二つを受け取る形を持つ。
`analyze` と `format` は今の形のまま使う。
応答のブロックの形 (先頭 4 バイトの長さの後に応答) は変えない。

peg-wasm のライブラリの `build-depends` に bytestring を足し、`Peg.Runtime.Json` は修飾して読み込む。

### 文書

- README の「WebAssembly」の「Requests and responses」に、`format`、四つの応答、誤りの応答の形と最初のバイトの規則を書く。同じ節の「Exports」の段落と JS の例のうち、応答が JSON だと書く箇所を、`"cbor"` を除くと書き直す。README.ja.md も同じく変える。
- 仕様書 (`docs/specifications.md` と `docs/specifications.ja.md`) の wasm の節と、構成の行 (peg-wasm を「both as JSON」と書く行) を同じく変える。
- `wasm/peg-wasm.cabal` の description と、`Peg.Wasm` と `Reactor` の Haddock の、応答が JSON だと書く箇所を直す。

## 実装しないこと

- `analyze` と `format` の応答の形を変えること。
- `"tree"` を既定から外すこと、`"tree"` の応答を変えること。
- wasm の `input` の先頭の BOM を除くこと。除くと `"tree"` の応答が変わる。
- コンパイルした解析器 (GHC) の経路を wasm で使うこと。AST は、インタープリターと同じく、型注釈もアクションも無い規則の値で、アクションの値は `null` になる。
- CBOR の要求 (要求を CBOR で渡すこと)。要求は今のまま JSON とする。

## 不変条件

ここで「CLI」は、要求 `q` の `grammar` を文法のファイル `G` に、`input` の UTF-8 を入力のファイル `X` に、`imports` の各組 `(p, t)` を `G` から見たパス `p` のファイルに `t` として置き、`q` の `entry` が `e` なら `--entry e` を付けて、`peg-hs parse --interpret` を動かすことを指す。
「CLI が受け付ける」は、CLI が文法の誤りも、インタープリターが扱えないという誤りも、`%entry` に無い規則の誤りも書かないことを指す。
I2〜I4 の `q` は、`input` が U+FEFF で始まらないものに限る (CLI だけが BOM を除くため)。

- I1: 任意の要求 `q` について、`q` に `format` を足していない応答と、`q` に `"format": null` を足した応答と、`"format": "tree"` を足した応答は、同じバイト列である。
- I2: CLI が受け付ける任意の要求 `q` について、`format` が `"json"` の応答は、`{"diagnostics":[],"result":` と、CLI の `--format json` の標準出力から最後の改行を除いたものと、`}` の連結に等しい。
- I3: CLI が受け付ける任意の要求 `q` について、`format` が `"cbor"` の応答は、0xA2、`cbor("diagnostics")`、0x80、`cbor("result")`、CLI の `--format cbor` の標準出力の連結に等しい。
- I4: CLI が受け付ける任意の要求 `q` について、`format` が `"cst"` の応答は、CLI の `--format cst` が終了コード 0 で終わるとき `{"diagnostics":[],"output":o,"message":null}` で `o` がその標準出力と等しく、終了コード 1 で終わるとき `{"diagnostics":[],"output":null,"message":m}` で `m` がその標準エラーから最後の改行を除いたものと等しい。
- I5: `"tree"` の応答の `diagnostics` が空でない要求 `q` について、`"json"` の応答は `{"diagnostics":D,"result":null}`、`"cst"` の応答は `{"diagnostics":D,"output":null,"message":null}` (`D` は `"tree"` の応答の `diagnostics` の JSON の文字列) で、`"cbor"` の応答は 0xA2、`cbor("diagnostics")`、`"tree"` の `diagnostics` を `Json` に移して `renderCbor` で書いたもの、`cbor("result")`、0xF6 の連結である。
- I6: `format` が四つの値のどれでもない要求の応答は `{"error":"format is not one of tree, cst, json or cbor"}` である。
- I7: `format` が `"cbor"` で、`grammar` か `input` が無いか文字列でない要求の応答は、CBOR の map `{"error": m}` (0xA1、`cbor("error")`、`cbor(m)` の連結) で、`m` は、同じ要求の `format` を `"json"` にしたときの JSON の応答の `error` の文字列と等しい。
- I8: 任意の要求について、`format` が `"cbor"` と読めた応答の最初のバイトは 0xA1 か 0xA2 で、それ以外の応答の最初のバイトは 0x7B である。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `format` なし、受理する入力 | `"format": null` と `"tree"` を足した応答と同じバイト列 | I1 |
| `format` なし、受理しない入力 | 同上 | I1 |
| `format` なし、`grammar` が無い要求 | 同上 | I1 |
| `"json"`、空の入力 | CLI の `--format json` を埋め込んだ応答 | I2, I8 |
| `"json"`、構文エラーが二つある入力 | 同上 (`errors` が二つ) | I2 |
| `"json"`、`entry` を指定した要求 | `--entry` を付けた CLI の出力を埋め込んだ応答 | I2 |
| `"json"`、`imports` を持つ要求 | ファイルに置いた CLI の出力を埋め込んだ応答 | I2 |
| `"cbor"`、受理する入力 | CLI の `--format cbor` の出力を末尾に持つ応答 | I3, I8 |
| `"cbor"`、構文エラーのある入力 | 同上 | I3 |
| `"cst"`、受理する入力 | `output` が CLI の標準出力 | I4 |
| `"cst"`、受理しない入力 | `message` が CLI の標準エラーの行 | I4 |
| `"cst"`、ASCII でない文字を含む入力 | `output` が文字のまま (エスケープでない) | I4 |
| 未定義の規則を呼ぶ文法と `"json"`、`"cst"`、`"cbor"` | `result` などが `null` で、`diagnostics` が `"tree"` と同じ | I5 |
| `%entry` に無い `entry` と `"cbor"` | 同上 | I5 |
| `"format": "yaml"` | JSON の `{"error": ...}` | I6, I8 |
| `"format": 1` | 同上 | I6 |
| `"format": "cbor"`、`input` が無い要求 | CBOR の `{"error": "the request has no input"}` | I7, I8 |
| `"format": "cbor"`、`grammar` が無い要求 | CBOR の `{"error": ...}` | I7 |
| `"format": "yaml"`、`grammar` も無い要求 | `format` の誤りの JSON | I6 |
| JSON でない要求 | 今と同じ JSON の `{"error": ...}` | I8 |

## 受けいれ条件

- A1: `wasm/test` の Deno のテストが、CI の `wasm` のジョブで、四つの形のテストを含めて通る。
- A2: この ADR の実装は、`wasm/test/golden/parse.jsonl` を変えない。プルリクエストの差分にこのファイルが無いことを、レビューで確かめる。

## テスト設計

実装の前に、次のテストを書いて落ちることを確かめる。
テストの名前は `ADR 0112 I1: ` などで始める。

- I1 は、`wasm/test/Main.hs` で、今の `parseCases` の各要求に `"format": null` と `"format": "tree"` を足した応答が、足していない応答と同じバイト列であることを確かめる。
- I2〜I5 は、`wasm/test/Main.hs` で、`parseInput` を直接呼び、同じ文法と入力 (と `entry`、`imports`) をファイルに置いて `peg-hs parse --interpret` をその場で動かした出力から、上の連結の式で期待のバイト列を作って比べる。golden は使わない。
- I6〜I8 は、`wasm/test/Main.hs` で、`parseInput` を直接呼んで確かめる。例外の経路は、`Reactor` の分け方を `Peg.Wasm` の純粋な関数 (例外のメッセージと `Format` から誤りのバイト列を作るもの) にして確かめる。
- A1 のために、`wasm/test/wasm_test.ts` の `call` を、応答のバイト列 (`Uint8Array`) を返す関数と、それを UTF-8 として読む関数に分ける。そのうえで、wasm を読み込んで四つの形で `parse` を呼び、`native` で動かした `peg-hs parse --interpret` の出力から作った期待と比べるテストを足す。CBOR の応答は、最初のバイトが 0xA2 であることも確かめる。

## トレードオフ

`"cbor"` の応答だけ JSON でないので、呼び手は応答を二通りに読む必要がある。
CBOR を base64 にして JSON に入れれば、応答はいつも JSON になるが、CBOR を使う理由 (JSON を経ずに小さく速く読むこと) が薄れる。
`format` が決まらない要求の誤りだけは JSON で返すが、最初のバイトで見分けられる。

peg-wasm は `Pretty.hs` をパッケージの外から読むので、peg-wasm の sdist は作れない。
peg-wasm は Hackage に出さないので、sdist は要らない。
写しを置けば sdist は作れるが、二つの `readable` が食い違うおそれと、それを確かめるテストが増える。

`"cst"` の木の形は、CLI の `--format cst` と同じで、機械で読むための形ではない。
機械で読むときは `"json"` か `"cbor"` を使う。

## 参考文献

- [ADR 0090: GHC を使わずに文法を解釈して入力を解析する](0090-grammar-interpreter-without-ghc.md)
- [ADR 0105: `peg-hs parse` の CST と AST を JSON で出す](0105-json-output-of-the-parse-command.md)
- [ADR 0107: `peg-hs parse` の CST と AST を CBOR でも出す](0107-cbor-output-of-the-parse-command.md)
- [ADR 0078: 文法の解析と生成を wasm にしてリリースに添付する](0078-grammar-analysis-in-wasm.md)
- [RFC 8949: Concise Binary Object Representation (CBOR)](https://www.rfc-editor.org/rfc/rfc8949)
