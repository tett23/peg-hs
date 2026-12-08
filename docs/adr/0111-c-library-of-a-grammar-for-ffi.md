# ADR 0111: 文法から、CST と AST を CBOR で返す C のライブラリを作る

Status: accepted-pending

## 文脈

peg-hs の利用者に、言語の文法を hpeg で書き、解析だけを peg-hs に任せ、その後の段 (意味解析やコード生成) を Rust で書きたいという要望がある。
Rust の側は、解析の結果を、プロセスを起動せずに関数呼び出しで受け取りたい。
受け取る形は、`peg-hs parse --format cbor` が書く CBOR ([ADR 0107](0107-cbor-output-of-the-parse-command.md)) の値、つまり CST、AST、構文エラーである。

今の peg-hs には、この使い方の道が無い。

- `peg-hs parse --format cbor` は同じ値を書くが、実行のたびにプロセスを起動し、入力をファイルで受け取る。
- `peg-hs.wasm` の `parse` ([ADR 0078](0078-grammar-analysis-in-wasm.md)) は CST を JSON で返すが、AST を返さず、wasm の実行環境が要る。
- `peg-hs gen` が書くモジュールは Haskell の関数だけを出し、C の ABI の入口を持たない。

この ADR は、文法から、C の ABI で呼べる関数を持つ Haskell のソース一式を書くコマンドを足す。
利用者は、そのソースを GHC で静的ライブラリにして、Rust (や C) からリンクする。
文法はビルドのときに決まり、実行時には文法を読まない。

## 調査した事項

### `peg-hs parse --format cbor` のコンパイルの経路

`packages/peg-cli/app/Command/Parse.hs` の `build` は、`--format json` と `--format cbor` のために、一つの文法から二つのモジュールを生成する。

- 一つ目は、文法の `%module` の名前で、`grammarSyntax` を必ず立て (`%syntax` を足した文法)、`optRecoverEntries = True` で生成する。`parseSyntaxRecover` と `nameOfSyntaxKind` を持つ。
- 二つ目は、`PegHsParse.Ast` (一つ目と名前がぶつかれば `PegHsParse.Ast2`) の名前で、書かれたままの文法を `optRecoverEntries = True` と `optJsonValues = True` で生成する。`parseRecover` と `peg'jsonValue` を持つ。二つ目は `hasAstModule` が真のとき (文法に `%syntax` が無く、開始規則に型注釈もアクションも無いとき) だけ作る。
- `mainSource` が書く `Main` は、`G.parseSyntaxRecover` で木とエラーを取り、エラーが無いときだけ `A.peg'jsonValue` を `A.parseRecover` の値に当てて AST とし、`parseResultJson G.nameOfSyntaxKind tree errs value` を `renderCbor` で書く。

二つに分ける理由も確かめた。
`%syntax` を足した文法から生成した `parseRecover` の型は `PegRt.Text -> (PegPrelude.Maybe (()), [PegRt.SyntaxError])` で、開始規則の値を持たない。
同じ文法から `%syntax` を除いて生成した `parseRecover` の型は `PegRt.Text -> (PegPrelude.Maybe (Sum), [PegRt.SyntaxError])` で、`peg'jsonValue :: (Sum) -> PegJson.Json` を持つ。
(下の試作の文法 `Sum <- Num ("+" Num)*`、`Num <- $[0-9]+` で、`peg-codegen` の `generateFromSource` を呼んで確かめた。)

`peg-hs` は、生成したモジュールが読む peg-runtime のソースを `packages/peg-cli/app/Embedded.hs` の `runtimeSources` に持つ。
そのパスは `Peg/Runtime.hs` と `Peg/Runtime/` の下のファイルである。
コンパイルの経路は、それを書き出してから `ghc` を動かし、cabal を使わない。
文法の `%{ ... }%` が利用者のモジュールやパッケージを読むときは、`peg-hs parse` に `--ghc-arg` で GHC の引数を渡す (`Parse.hs` の使い方の説明)。

### 試作

2026-12-09 に、macOS (aarch64-apple-darwin)、`ghc-9.10.3`、`cargo 1.97.0-nightly` で、次の試作を作って動かした。
ファイルは作業用のディレクトリに置き、リポジトリには入れていない。

1. 上の二つのモジュールを `generateFromSource` で生成した (`Calc.Parser` に `%syntax`、`Calc.Ast` に `optJsonValues`)。
2. 次の二つを `foreign export ccall` で出すモジュール `Ffi` を手で書いた。`calc_parse_cbor` は、入力のバイト列を `Data.Text.Encoding.decodeUtf8` で読み、`mainSource` と同じ式で CBOR を作り、`mallocBytes` で確保した領域に写して返す。`calc_free` は `free` を呼ぶ。

   ```haskell
   foreign export ccall calc_parse_cbor :: Ptr Word8 -> CSize -> Ptr CSize -> IO (Ptr Word8)
   foreign export ccall calc_free :: Ptr Word8 -> IO ()
   ```

3. `ghc-9.10.3 -O1 -v0 -i<peg-runtime の src> -ihs -outputdir build -staticlib -o libcalc.a hs/Ffi.hs` で静的ライブラリを作った。16.8 秒かかり、`libcalc.a` は 50,935,288 バイトだった。GHC は `build/Ffi_stub.h` に `extern HsPtr calc_parse_cbor(HsPtr a1, HsWord64 a2, HsPtr a3);` と `extern void calc_free(HsPtr a1);` を書いた。
4. Rust の実行ファイルを作り、`build.rs` で `libcalc.a` を `static=calc` でリンクした。`main` は、自分で宣言した `hs_init(NULL, NULL)` を呼んだ後に `calc_parse_cbor` を呼び、結果を標準出力に書き、`calc_free` と `hs_exit` を呼ぶ。
5. macOS では、`build.rs` に `dylib=iconv` と `dylib=ffi` も要った。`dylib=ffi` を除くと、リンクが `Undefined symbols for architecture arm64: "_ffi_call"` などで失敗した。`nm -u libcalc.a` は `_ffi_call`、`_ffi_prep_cif` などを未定義として挙げた。
6. 四つの入力 (`1+2`、`1+x`、空、`12+345+6`) で、Rust の実行ファイルの出力と、`%syntax` を除いた同じ文法への `peg-hs parse --interpret --format cbor` (v0.1.0-rc8 のリリースの実行ファイル) の出力を `cmp` で比べた。四つとも一致した (653、762、263、959 バイト)。

試作で確かめたのは、生成したモジュールを `foreign export` で包んで静的ライブラリにし、Rust から呼んで、CLI と同じ CBOR を受け取れることまでである。
この ADR が決める入口の形 (`decodeInput` で読み、戻り値で結果を分ける形)、UTF-8 でない入力、バイト順マークのある入力、例外は、試作では確かめていない。
Linux での静的ライブラリの作り方と、リンクに要るライブラリも確かめていない。

`ghc-9.10.3 -e` で `decodeInput` を呼ぶと、バイト列 `31 FF` と `EF BB BF 31 FF` のどちらでも `Left (Utf8Error {utf8ErrorPos = Pos {posOffset = 1, posLine = 1, posColumn = 2}})` を返した。
`offset` は 0 から数え、先頭のバイト順マークの後から数える。

## 実装すること

### コマンド `peg-hs ffi`

`peg-hs ffi [options] GRAMMAR.hpeg -o DIR` を足す。
このコマンドは、文法を `peg-hs gen` と同じく検査して生成し、ディレクトリ `DIR` に次のファイルを書く。
ghc は動かさない。

- `DIR/src/<%module のパス>.hs`: `%syntax` を足した文法から `optRecoverEntries = True` で生成したモジュール。`peg-hs parse` のコンパイルの経路の一つ目と同じである。
- `DIR/src/PegHsFfi/Ast.hs` (モジュール名 `PegHsFfi.Ast`): 書かれたままの文法から `optRecoverEntries = True` と `optJsonValues = True` で生成したモジュール。`hasAstModule` が偽のときは書かない。
- `DIR/src/PegHsFfi/Export.hs` (モジュール名 `PegHsFfi.Export`): C の入口を出すモジュール。中身は「C の入口」の節で決める。
- `runtimeSources` のすべてのパスを `DIR/src/` の下に書いたもの (`DIR/src/Peg/Runtime.hs` と `DIR/src/Peg/Runtime/` の下のファイル)。
- `DIR/<prefix>.h`: C の宣言。中身は「C の入口」の節で決める。

書くモジュールの名前は、文法の `%module` と、`PegHsFfi.Ast`、`PegHsFfi.Export`、peg-runtime のモジュール (`Peg.Runtime` と `Peg.Runtime.` で始まる名前) である。
`%module` が `PegHsFfi` か `PegHsFfi.` で始まる名前か、peg-runtime のモジュールの名前のときは、ファイルがぶつかるので、`peg-hs ffi` は何も書かずに終了コード 1 で終わる。
文法の `%{ ... }%` が読む利用者のモジュールは調べない。
利用者のモジュールに `PegHsFfi` で始まる名前を使わないことを、README に書く。

オプションと引数は次のとおりである。

- `--prefix NAME`: C の関数名の頭。`[a-z_][a-z0-9_]*` に合わないときは、使い方のエラー (終了コード 2) で、何も書かない。
- `--prefix` を省いたときは、`%module` の名前を小文字にし、`.` を `_` に変えたもの (`Calc.Parser` なら `calc_parser`) を使う。それが `[a-z_][a-z0-9_]*` に合わないときは、`--prefix` を渡すよう促す診断を書き、終了コード 1 で終わる。
- `-o, --output DIR`: 書く先のディレクトリ。省いたときは使い方のエラー (終了コード 2)。無ければ作る。すでにあるファイルは上書きし、ほかのファイルには触れない。
- 終了コード 1 と 2 で終わるときは、`DIR` を作らず、`DIR` に何も書かない。
- 書き込みが途中で失敗したときは、終了コード 1 で終わる。それまでに書いたファイルは残る。

`%env` を持つ文法は、`peg-hs parse` と同じく、エラー (`peg-hs ffi does not support grammars with %env`) で終わる。

### C の入口

`<prefix>.h` の中身は次のとおりである。
`HsFFI.h` を読み込まないので、C から使うときに GHC の include のディレクトリは要らない。
64 ビットの環境だけを対象とし、`size_t` を GHC の `CSize` (`HsWord64`) と同じ幅とみなす。

```c
#ifndef <PREFIX>_H
#define <PREFIX>_H

#include <stddef.h>
#include <stdint.h>

/* Call hs_init(NULL, NULL) once before the first call, and hs_exit() once after the last. */
void hs_init(int *argc, char ***argv);
void hs_exit(void);

/* Parse input[0..len) and return:
   0: *out is CBOR of *out_len bytes, the same as `peg-hs parse --format cbor`; free it with <prefix>_free.
   1: the input is not UTF-8; *error_offset is the 0-based byte offset of the first invalid byte,
      counted after a leading byte order mark.
   2: an invalid argument (input is NULL with len > 0, or out, out_len or error_offset is NULL).
   3: the parse raised a Haskell exception.
   *out is NULL and *out_len is 0 unless the result is 0. */
int <prefix>_parse_cbor(const uint8_t *input, size_t len,
                        uint8_t **out, size_t *out_len, size_t *error_offset);

/* Free a result of <prefix>_parse_cbor. NULL does nothing. */
void <prefix>_free(uint8_t *p);

#endif
```

`<PREFIX>` は `<prefix>` を大文字にしたものである。

`PegHsFfi.Export` は、次の型で二つを出す。

```haskell
foreign export ccall "<prefix>_parse_cbor"
  parseCbor :: Ptr Word8 -> CSize -> Ptr (Ptr Word8) -> Ptr CSize -> Ptr CSize -> IO CInt
foreign export ccall "<prefix>_free"
  freeResult :: Ptr Word8 -> IO ()
```

`parseCbor` の振る舞いは次のとおりである。

- 引数を見て、戻り値 2 の場合に当たれば、何もせずに 2 を返す (`out` などが NULL なら書かない)。`input` が NULL で `len` が 0 のときは、空の入力とする。
- `input` から `len` バイトを写してから解析する。呼び出しから戻った後、呼び手は `input` を解放してよい。
- 写したバイト列を `Peg.Runtime.decodeInput` ([ADR 0093](0093-utf8-bytestring-input.md)) で読む。`Left` なら 1 を返し、`*error_offset` に位置の `offset` を書く。
- `Right` なら、`peg-hs parse` のコンパイルの経路の `mainSource` と同じ式 (`parseSyntaxRecover`、エラーが無いときだけの `peg'jsonValue`、`parseResultJson`、`renderCbor`) で CBOR を作る。作った CBOR を完全に評価してから `mallocBytes` で確保した領域に写し、0 を返す。構文エラーがあっても 0 を返す (エラーは CBOR の `errors` にある)。
- 解析から写しまでで起きた同期の Haskell の例外 (`SomeException`) を捕まえ、3 を返す。
- 0 以外を返すときは、`*out` に NULL、`*out_len` に 0 を書く (`out` と `out_len` が NULL でないとき)。

`freeResult` は、NULL なら何もせず、そうでなければ `free` を呼ぶ。
`hs_init` の前に呼んだときの振る舞いは決めない。

### 文書

- README に「Using a grammar from C and Rust」の節を足す。次のことを書く。
  - `peg-hs ffi` の使い方。
  - `ghc-9.10.3 -staticlib` で静的ライブラリを作るコマンド。文法が利用者のモジュールを読むときは、その `-i` やパッケージを足すこと。
  - Rust の `build.rs` の例と、OS ごとにリンクするライブラリ (macOS は `iconv` と `ffi`、Linux は実装のときに CI で決めたもの)。
  - `hs_init` と `hs_exit`、一つのスレッドから呼ぶこと。
  - 利用者のモジュールに `PegHsFfi` で始まる名前を使わないこと。
  - 文法を変えて `PegHsFfi/Ast.hs` が要らなくなっても、前の実行で書いたファイルは消えないこと。`src` の下を全部コンパイルするビルドでは、自分で消すこと。
  - `*error_offset` は、`peg-hs parse` の入力の誤りの位置 (1 から数え、バイト順マークを含める) と数え方が違うこと。
- README の Commands の表と、終了コードの段落に `peg-hs ffi` を足す。README.ja.md も同じく変える。
- 仕様書 (`docs/specifications.md` と `docs/specifications.ja.md`) に `peg-hs ffi` を書く。
- `peg-hs help` と `peg-hs help ffi` に、このコマンドを足す。

### 例と CI

`examples/ffi-rust/` に、`peg-hs ffi` で作ったライブラリを Rust からリンクして呼ぶ例を置く。

- 例の `build.rs` は、環境変数 `PEG_HS` で渡された `peg-hs` で `peg-hs ffi` を動かし、`ghc-9.10.3 -staticlib` で静的ライブラリを作り、リンクする。`PEG_HS` が無いときは `PATH` の `peg-hs` を使う。
- 例の実行ファイルは、入力のファイルを受け取り、`<prefix>_parse_cbor` の結果の CBOR を標準出力に書く。0 以外の戻り値では、その値を終了コードにする。
- `examples/ffi-rust/test.sh` は、いくつかの入力で、その出力が `peg-hs parse --format cbor` の出力と同じことを確かめる。

CI (`ci.yml`) にジョブ `ffi` を足す。
hooks のジョブにならい、`needs: changes` と `if: needs.changes.outputs.code == 'true'` を持ち、GHC と cabal を用意して `peg-hs` をビルドし、`PEG_HS` に `cabal list-bin exe:peg-hs` を渡して `examples/ffi-rust/test.sh` を Linux で動かす。
Rust のツールチェーンがランナーに無いときは、ジョブの段で入れる。
`ci` のジョブの `needs` に `ffi` を足す。
Linux でリンクに要るライブラリは、実装のときにこのジョブで決め、README に書く。

## 実装しないこと

- Rust のクレートを crates.io に出すこと、Rust の側の CBOR の読み方 (serde の型) を用意すること。Rust の側は CBOR のバイト列を受け取るまでとする。
- `%entry` の規則を入口にすること。開始規則だけを入口にする。
- 静的ライブラリを `peg-hs ffi` 自身で作ること (ghc を動かすこと)。作り方は README に書く。
- 共有ライブラリ (`.so`、`.dylib`) の作り方を確かめること。
- 一つのプロセスで、二つ以上の文法のライブラリをリンクすること。どれも GHC のランタイム、peg-runtime、`PegHsFfi` のモジュールを含むので、シンボルがぶつかる。
- 複数のスレッドから同時に呼ぶことを保証すること。README では、一つのスレッドから呼ぶとする。
- 非同期の例外 (スタックやヒープが尽きたとき、`hs_exit` の後など) で 3 を返すことを保証すること。
- 文法の `%{ ... }%` が読む利用者のモジュールと、書くモジュールの名前のぶつかりを調べること。
- peg-hooks と WebAssembly に同じ入口を足すこと。
- 32 ビットの環境と Windows で確かめること。

## 不変条件

- I1: `%env` を持たず、`peg-hs parse --format cbor G` が追加の GHC の引数なしにコンパイルできる任意の文法 `G` と、任意の UTF-8 のバイト列 `x` (先頭のバイト順マークを含んでもよい) について、`peg-hs parse --format cbor G` が `x` を内容とするファイルで終了コード 0 か 1 で終わるなら、`peg-hs ffi G` から作ったライブラリの `<prefix>_parse_cbor(x)` は 0 を返し、`*out` の `*out_len` バイトは、その標準出力と等しい。
- I2: UTF-8 でないバイト列 `x` について、`<prefix>_parse_cbor(x)` は 1 を返し、`*out` は NULL、`*out_len` は 0、`*error_offset` は `decodeInput x` が返す位置の `offset` と等しい。
- I3: `input` が NULL で `len` が 0 より大きいとき、または `out`、`out_len`、`error_offset` のどれかが NULL のとき、`<prefix>_parse_cbor` は 2 を返す。`<prefix>_free(NULL)` は何もしない。
- I4: `peg-hs ffi` は、同じ文法と同じオプションでは同じ内容のファイルを書く。書くファイルの一覧は「実装すること」の一覧と等しい。
- I5: `--prefix` か `-o` が誤っているとき、既定の prefix が合わないとき、`%env` を持つ文法、検査か生成で診断が出る文法、`%module` が書くモジュールの名前とぶつかる文法では、`peg-hs ffi` は 0 でない終了コードで終わり、`DIR` を作らず、何も書かない。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空の入力 (`input` が NULL、`len` が 0) | 0。`peg-hs parse --format cbor` と同じ CBOR | I1 |
| 受理する入力 (`1+2`) | 0。CST と AST を持つ CBOR | I1 |
| 構文エラーのある入力 (`1+x`) | 0。`errors` が空でなく、`ast` が `null` の CBOR | I1 |
| 先頭にバイト順マークのある `1+2` | 0。マークの無い `1+2` と同じ CBOR | I1 |
| 開始規則にアクションがある文法と `1+2` | `PegHsFfi/Ast.hs` を書かない。0。`ast` が `null` の CBOR | I1, I4 |
| `31 FF` | 1。`*out` は NULL、`*out_len` は 0、`*error_offset` は 1 | I2 |
| `EF BB BF 31 FF` | 1。`*error_offset` は 1 | I2 |
| `input` が NULL で `len` が 1 | 2 | I3 |
| `out` が NULL | 2 | I3 |
| `<prefix>_free(NULL)` | 何もしない | I3 |
| `--prefix 9calc` | 終了コード 2、`DIR` を作らない | I5 |
| `-o` なし | 終了コード 2 | I5 |
| `%module Calc.Ünit` で `--prefix` なし | 終了コード 1、`--prefix` を促す診断、`DIR` を作らない | I5 |
| `%env` を持つ文法 | 終了コード 1、`DIR` を作らない | I5 |
| 未定義の規則を呼ぶ文法 | 終了コード 1、`peg-hs gen` と同じ診断、`DIR` を作らない | I5 |
| `%module PegHsFfi.Ast` の文法 | 終了コード 1、`DIR` を作らない | I5 |
| `%module Peg.Runtime.Json` の文法 | 終了コード 1、`DIR` を作らない | I5 |

## 受けいれ条件

- A1: CI の `ffi` のジョブが Linux で `examples/ffi-rust/test.sh` を動かし、通る。
- A2: macOS (aarch64) で、README の手順のとおりに `examples/ffi-rust/test.sh` を動かし、通る。手で確かめる。

## テスト設計

実装の前に、次のテストを peg-cli のテストに書いて落ちることを確かめる。
peg-cli のテストは、今の `peg-hs parse` のコンパイルの経路のテストと同じく ghc を前提とし、ghc が無いときに飛ばさない。

- I1 から I3 は、二つの文法 (開始規則にアクションの無い文法と、ある文法) で確かめる。文法ごとに、`peg-hs ffi` で書いたソースと、小さな C のプログラム (`main.c`) を、`ghc-9.10.3 -no-hs-main` で一つの実行ファイルにリンクする (文法ごとに一度だけ作る)。GHC がリンクするので、OS ごとのライブラリをテストで指定しない。C のプログラムは、入力のファイル (または引数の場合の名前) を受け取り、`<prefix>_parse_cbor` を呼び、戻り値、`*out_len`、`*error_offset`、`*out` を書く。テストは、境界の表の行ごとに、その出力を期待と比べる。I1 の行は `peg-hs parse --format cbor` の出力と比べる。テストの名前は `ADR 0111 I1: `、`ADR 0111 I2: `、`ADR 0111 I3: ` で始める。
- I4 は、同じ文法で `peg-hs ffi` を二度動かして書いたファイルの一覧と中身を比べ、一覧を期待の一覧と比べる。`PegHsFfi/Ast.hs` を書かない文法も含める。名前は `ADR 0111 I4: ` で始める。
- I5 は、境界の表の I5 の行ごとに、終了コードと、`DIR` が無いままであることを確かめる。名前は `ADR 0111 I5: ` で始める。

受けいれ条件は、次の手順で確かめる。

- A1: 実装のプルリクエストの CI で、`ffi` のジョブが通ることを `gh pr checks` で確かめる。
- A2: macOS で `PEG_HS=$(cabal-3.16.1.0 list-bin exe:peg-hs) examples/ffi-rust/test.sh` を動かし、終了コードが 0 であることを確かめる。

## トレードオフ

静的ライブラリは大きい。
試作の `libcalc.a` は 50,935,288 バイトで、GHC のランタイムと base を含む。
試作の Rust の実行ファイル (デバッグビルド) は 30,151,616 バイトだった。

ghc を動かして静的ライブラリまで作るコマンドにすれば、利用者の手順は一つ減る。
しかし、ghc の場所、版、オプション (`-threaded` など) を `peg-hs` が決めることになり、利用者のビルドの設定と絡む。
`peg-hs ffi` はソースを書くまでとし、ビルドは利用者の `build.rs` か Makefile に任せる。

失敗の位置を `*out_len` に入れれば引数は一つ減るが、一つの引数が成功のときは長さ、失敗のときは位置になる。
引数を分けて、どの戻り値でも各引数の意味を一つにする。

AST は、`peg-hs parse --format json` と同じく、型注釈もアクションも無い規則の値で、Haskell のアクションが計算する値は `null` になる ([ADR 0105](0105-json-output-of-the-parse-command.md))。
解析の後の段を Rust で書く使い方では、文法にアクションを書かないので、この制限は問題にならない。

## 参考文献

- [ADR 0105: `peg-hs parse` の CST と AST を JSON で出す](0105-json-output-of-the-parse-command.md)
- [ADR 0107: `peg-hs parse` の CST と AST を CBOR でも出す](0107-cbor-output-of-the-parse-command.md)
- [ADR 0093: UTF-8 のバイト列を入力の Text に直す関数を peg-runtime に置く](0093-utf8-bytestring-input.md)
- [ADR 0078: 文法の解析と生成を wasm にしてリリースに添付する](0078-grammar-analysis-in-wasm.md)
- [GHC User's Guide: Foreign function interface](https://downloads.haskell.org/ghc/9.10.3/docs/users_guide/exts/ffi.html)
