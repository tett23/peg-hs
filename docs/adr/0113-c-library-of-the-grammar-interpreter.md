# ADR 0113: 文法のインタプリタを C の ABI のライブラリにし、CST と AST を JSON と CBOR で返す

Status: accepted-pending

## 文脈

peg-hs を使いたい言語は、Emet、Haskell、Scala、Koka、F#、Idris である。
どの言語の利用者も、解析だけを peg-hs に任せ、その後の段 (意味解析やコード生成) を自分の言語で書く。
peg-hs に求めるのは、`.hpeg` の文法と入力から、CST、文法から導いた AST、構文エラーを返すことだけである。
返す形は、`peg-hs parse --format json` ([ADR 0105](0105-json-output-of-the-parse-command.md)、[ADR 0108](0108-corrections-of-the-json-output-of-adr-0105.md)) と `--format cbor` ([ADR 0107](0107-cbor-output-of-the-parse-command.md)) の値で足りる。
その値をどう読むかは、利用者がそれぞれの言語で決める。

言語ごとにパーサーのコードを生成する道は採らない。
六つの言語のそれぞれに生成器とランタイムを持つと、解析の意味論を六つ持つことになるためである。
解析の意味論を別の言語に移す道も採らない。
意味論が二つになり、[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の Lean の証明が移した側に及ばないためである。
六つの言語はどれも C の関数を呼べるので、共通の部品は、今の Haskell のインタプリタ ([ADR 0090](0090-grammar-interpreter-without-ghc.md)) を C の ABI で出すライブラリ一つにする。

今ある C の ABI の道は [ADR 0111](0111-c-library-of-a-grammar-for-ffi.md) の `peg-hs ffi` である。
これは文法ごとに Haskell のソースを生成し、利用者が GHC でビルドする。
そのため、文法を変えるたびに GHC でビルドし直す必要があり、一つのプロセスに一つの文法しか置けず、複数のスレッドから同時に呼べることを保証しない。
`%env` ([ADR 0012](0012-context-sensitive-extensions.md)) を持つ文法も拒む。

この ADR のライブラリ `libpeghs` は、peg-hs の配布物として GHC でビルドしたものを配る。
利用者は GHC を持たなくてよい。
文法は実行時に `.hpeg` のソースとして渡し、ライブラリが検査してインタプリタを作る。
プレイグラウンドは、同じインタプリタを持つ `peg-hs.wasm` を使う。
`peg-hs ffi` は変えずに残す。

## 調査した事項

この節の事実は、2026-12-09 に `origin/main` (c624225) のソースを読み、同じコミットから作った `peg-hs` と試作を動かして確かめた。

### インタプリタが同じ結果を返す範囲

インタプリタ (`packages/peg-grammar/src/Peg/Grammar/Interpret.hs`) は、生成したパーサーと同じ `Peg.Runtime.Internal` の関数を実行時に組み立てて動かす (`Interpret.hs:6-14` の説明)。
左再帰、メモ化、ラベル、回復、期待した記号の集合は、生成したパーサーと同じになる。
アクションと `%{ ... }%` は読まない。
`%syntax` の無い文法は、`%syntax` があるものとして木を作る (`Interpret.hs:16-23`)。

仕様書は、インタプリタで解釈できる `%env` の無い文法について、コンパイルの経路と `--interpret` の経路が同じ標準出力と終了状態を書くと定める。
JSON は `docs/specifications.md:260`、CBOR は `docs/specifications.md:352` である。

`interpretValueRecover` (`Interpret.hs:548-553`) は、木、構文エラー、AST の値を返す。
`peg-hs parse --interpret --format json` は、その三つを `parseResultJson` に渡し、`renderJson` の結果に LF を付けて書く (`packages/peg-cli/app/Command/Parse.hs:212-214`)。
`--format cbor` は同じ値を `renderCbor` で書く。
どちらも、構文エラーがあれば終了コード 1 で終わる (`Parse.hs:215`)。
`--entry` を渡すと、開始規則の代わりに `%entry` のその規則を解析し、`%entry` に無い名前は誤りにする (`Parse.hs:205`)。

### インタプリタが拒む文法

`interpreter` は、次の四つのどれかに当たる文法を拒む (`Interpret.hs:213-233`)。

1. 評価できない意味述語がある (`the interpreter cannot evaluate the predicate ...`)。評価できる述語は、`True`、`False`、`項 比較 項` だけである。比較は `==`、`/=`、`<`、`<=`、`>`、`>=` である。項は、原子、`原子 + 原子`、`原子 - 原子` である。原子は、負でない 10 進の整数、`_col`、左の束縛に隠されていない引数の名前である (`Interpret.hs:380-410`)。
2. 述語が読む引数に、評価できない実引数を渡している (`the interpreter cannot evaluate the argument ...`)。
3. 述語が読む引数の型が `Int` でない (`the interpreter cannot read the parameter n, which is not of type Int`)。
4. 展開していない雛形が残っている。

述語が読む引数 (以下、読む引数) は、`readParams` (`Interpret.hs:345-358`) が、全ての述語と、読む引数への実引数が参照する名前から、不動点として求める。
読まない引数の実引数は評価せず、引数のある規則のメモの鍵は、読む引数の値だけである (`Interpret.hs:286`、`Interpret.hs:475`)。
誤りの診断は、位置と文の組ごとに一つにまとめる (`Interpret.hs:195-199`)。
`_env` は原子でないので、述語か、読む引数への実引数で `_env` を読む文法は、1 か 2 で拒まれる。
`_env` をアクションでだけ読む `%env` の文法は受けいれる (`packages/peg-grammar/test/Interpret.hs:55`)。

リポジトリにある実在の文法を `peg-hs parse --interpret --format json` に掛け、拒まれた診断を数えた。

| 文法 | 評価できない述語 | 評価できない実引数 | `Int` でない引数 |
| --- | --- | --- | --- |
| `conformance/commonmark/Block.hpeg` | 23 | 43 | 36 |
| `conformance/commonmark/Inline.hpeg` (`%env InlineEnv`) | 12 | 1 | 0 |
| `conformance/lua/Lua.hpeg` | 5 | 2 | 0 |
| `conformance/toml/Toml.hpeg` | 6 | 0 | 0 |
| `packages/peg-codegen/test/fixtures/Link.hpeg` (`%env Set Text`) | 1 | 0 | 0 |

`packages/peg-codegen/test/fixtures/Indent.hpeg` (`_col` と `Int` の引数で字下げを読む) と `conformance/bench/JsonLabeled.hpeg` は拒まれず、JSON を書いた。
拒まれた述語と実引数は、束縛した値を調べる Haskell の式である。
例は `&{ M.member n entities }`、`!{ isKeyword n }`、`&{ member l _env }`、述語 `&{ T.length e == n }` が読む引数への実引数 `T.length e` である。

### 述語を成功とみなしたときの結果 (文法を読んだ推測)

PEG の選択は最初に成功した選択肢を採り、繰り返しと省略は読めるだけ読んで戻らない。
そのため、述語を常に成功とみなすと、受けいれる入力が増えるだけでなく、正しい入力を誤りにすることもある。
この節は文法を読んだ推測で、動かしてはいない。

- `conformance/lua/Lua.hpeg:219` の `Name` は `!{ isKeyword n }` で予約語を退ける。これを成功とみなすと、`RetStat <- K<'return'> es:ExpList? ...` (`Lua.hpeg:33`) の `ExpList?` が、`return end` の `end` を名前として読む。その後に `end` が無くなるので、正しい入力が構文エラーになる。
- `Lua.hpeg:251` の長い括弧の終わりは `&{ T.length e == n }` で `=` の数を合わせる。これを成功とみなすと、最初の `]=*]` で閉じる。

### 入力のバイト列

`Peg.Runtime.Input.decodeInput` (`packages/peg-runtime/src/Peg/Runtime/Input.hs:26-41`) は、先頭のバイト順マーク (`EF BB BF`) を除き、残りを UTF-8 として読む。
UTF-8 でないときの誤りの位置は、最初の不正な並びの位置である。
`offset` は 0 から数え、バイト順マークの後から数える (`Input.hs:18-24`)。

CLI は入力を `decodeInput` で読まない。
`packages/peg-cli/app/FileIO.hs` の `decodeUtf8File` (116-122 行) で読み、誤りの位置を 1 から、バイト順マークの 3 バイトも含めて数える。
`peg-hs parse --format json` は、入力 `61 0A FF` に `cannot read <path>: not UTF-8 (at byte 3)` を、`EF BB BF 31 FF` に `(at byte 5)` を書き、どちらも終了コード 1 で終わった。

### peg-hs.wasm の parse

`wasm/src/Peg/Wasm.hs` の `interpreted` (225-236 行) は、文法のソースと、取り込むライブラリのソースの組と、入口の規則から、インタプリタか誤りの診断を返す。
`parseRequest` (201-209 行) は、`parse` の要求から `grammar`、`input`、`entry`、`imports` を読む。
`grammar` と `imports` の文字列は先頭の U+FEFF を除くが、`input` は除かない (`Wasm.hs:287-298`)。
診断は `diagnostic` (343-349 行) が `severity`、`line`、`column`、`message` (と、ライブラリの診断では `file`) のオブジェクトにする。
`format` が `json` か `cbor` の `parse` の応答は、`diagnostics` と `result` を持ち、`result` は `peg-hs parse --interpret` と同じ値である ([ADR 0112](0112-output-formats-of-the-wasm-parse.md))。
診断があれば `result` は `null` である (`Wasm.hs:145-152`)。
要求を JSON として読む型は、`peg-lsp` の `Peg.Lsp.Json` にある (`Wasm.hs:45`)。
要求が UTF-8 でないときの文 `the request is not UTF-8` は、`wasm/reactor/Reactor.hs:69` にある。
Reactor は、応答を評価し切ってから返し、例外を `internal error: ...` の応答にする (`Reactor.hs:70-80`)。

### GHC で C のライブラリを作る試作

ブランチ `proto-hs-clib` の試作で、インタプリタを `foreign export ccall` で出すモジュールを作り、C のプログラムから呼んだ。
モジュール (`proto/Peghs.hs`) は、呼ばれるたびに文法と入力を受け取り、`parseGrammar`、`expandTemplates`、`check`、`interpreter`、`interpretValueRecover`、`parseResultJson`、`renderJson` を順に呼んで JSON を返す。
C のプログラム (`proto/main.c`) は、主スレッドで `hs_init` を二回呼び、主スレッドで一度呼んでから、8 つのスレッドから 200 回ずつ同じ文法と入力で呼び、結果が最初の結果と等しいかを数え、`hs_exit` を二回呼ぶ。
GitHub Actions の run 48217488246 (`ubuntu-latest` と `macos-latest`、GHC 9.10.3) の結果は次のとおりである。

| 作り方 | Linux (x86_64) | macOS (aarch64) |
| --- | --- | --- |
| `-staticlib -threaded` | 133,834,948 バイト。C とリンクして動かし、8 つのスレッドの結果がすべて等しかった | 85,885,576 バイト。同じく、リンクして動かし、等しかった |
| `-staticlib` (`-threaded` なし) | 主スレッドの呼び出しは JSON を返したが、8 つのスレッドから呼ぶと `schedule: re-entered unsafely` で止まった | 同じ |
| `-shared` (RTS と依存を含める) | `libHStext-2.1.3-df3f.a(measure_off.o): relocation R_X86_64_32 against '.text' can not be used when making a shared object` で失敗した。peg-grammar と peg-runtime を `-fPIC` でビルドしても、GHC に付いてくる `text` が PIC でないため失敗した | `fixup error (kind=arm64_adrp_lo12) ... target '_stg_upd_frame_info' does not have address` で失敗した |
| `-shared -dynamic` | 42,608 バイトの `.so` ができた。GHC と依存のパッケージの `libHS*.so` に依存する。C とのリンクと実行はしていない | 94,696 バイトの `.dylib` ができた。`libHS*.dylib` 6 つに依存する。C とのリンクと実行はしていない |

静的ライブラリのリンクに要った C のライブラリは、Linux では `gmp`、`m`、`rt`、`dl`、`pthread`、`ffi` と `-no-pie`、macOS では `iconv` と `ffi` だった。
どちらの OS でも、返した JSON の CST は、文法 `Sum <- Num ('+' Num)*` と入力 `1+22+333` で根の種類が `Sum`、範囲が 0 から 8 だった。
試作は、呼び出し側が `hs_init` を呼び、一つの文法を複数のスレッドで共有していない。
`pthread_once` による初期化と、最初の呼び出しが複数のスレッドで同時に起きる場合は確かめていない。

同じ静的ライブラリを、この開発機 (macOS、Apple clang 21.0.0、ld-27106.1) で C のプログラムにリンクすると、`ld: Assertion failed: (aliasSectionNum == sectionNum ...)` で落ちた。
CI の macOS (Apple clang 21.0.0、clang-2100.1.1.101) では通った。
原因は確かめていない。

## 実装すること

### Haskell の述語の無視

インタプリタに、評価できない意味述語を拒まずに無視する設定を足す。
無視した述語は、`&{ e }` も `!{ e }` も、入力を読まずに成功する。
無視する述語は、文法の全体で一度だけ決め、呼び出しごとには決めない。
決め方は次のとおりである。

1. 全ての述語を、左の束縛に隠されていない全ての引数を原子に含めて、評価できる形かを判定する。評価できる形の述語の集合を E とする。
2. E の述語だけから、`readParams` と同じ不動点で読む引数を求める。
3. E の述語のうち、次のどちらかに当たるものを E から除く。読む引数 (呼び出し元を通して読むものを含む) の型が `Int` でない。読む引数に、評価できない実引数が、どこかの呼び出しで渡される。
4. E が変わらなくなるまで 2 と 3 を繰り返す。
5. E に残らなかった述語を無視する。読む引数は、最後の E から求めたものである。

読まない引数の実引数は評価せず、メモの鍵は読む引数の値だけである。
これは今のインタプリタと同じ決まりである。
`_env` を読む述語は評価できないので無視し、`%env` の文法も拒まない。
展開していない雛形と、文法の誤りは、この設定でも誤りである。

無視した述語の一つずつに、警告の診断を作る。
文は `the predicate &{ e } is ignored` (`!{` の述語では `!{ e }`) で、位置はその述語である。
位置と文の組ごとに一つにまとめ、位置の順に並べる。

この設定で読んだ文法の結果は、Haskell の述語で解析したときの結果と包含の関係に無い。
Haskell の述語が退ける入力を受けいれることも、正しい入力を構文エラーにすることもある (調査した事項の Lua の例)。

同じ設定を、次の二つでも使えるようにする。
どちらも、指定が無いときの振る舞いは変えない。

- `peg-hs parse --interpret --ignore-predicates`。警告は、ほかの診断と同じ形で標準エラーに書き、終了コードを変えない。`--interpret` の無い `--ignore-predicates` は使い方の誤り (終了コード 2) である。
- `peg-hs.wasm` の `parse` の要求の `"predicates"`。値は、省略、`null`、`"ignore"` のどれかで、ほかは `predicates is not "ignore" or null` の誤りである。四つの `format` の全てで使える。警告だけのときは、`diagnostics` に警告を入れ、ほかの要素は警告が無いときと同じ値を持つ。誤りがあるときは、インタプリタを作る段まで進んだときだけ、無視した述語の警告を誤りの前に置き、ほかの要素は今と同じく `null` にする。

### パッケージ

`packages/peg-clib/` に、公開しないパッケージ `peg-clib` を置く。
次の処理を `peg-hs.wasm` と共通にし、`peg-grammar` か `peg-lsp` の公開するモジュールに移す。

- 文法のソースと、取り込むライブラリと、入口からインタプリタを作る処理 (`interpreted`)。
- 要求の `grammar`、`entry`、`imports`、`predicates` の読み手 (`grammarOf`、`importsOf` と、`entry` の読み手)。
- 診断を JSON にする処理 (`diagnostic`)。

`peg-clib` の `build-depends` は、`base`、`bytestring`、`text`、`containers`、`peg-runtime`、`peg-grammar`、`peg-lsp` に限る。

### C の ABI

`packages/peg-clib/include/peghs.h` に、次の宣言を置く。
`HsFFI.h` を読み込まない。

```c
#include <stddef.h>
#include <stdint.h>

typedef struct peghs_grammar peghs_grammar;

enum { PEGHS_JSON = 0, PEGHS_CBOR = 1 };

int peghs_grammar_load(const uint8_t *request, size_t len, peghs_grammar **grammar,
                       uint8_t **diagnostics, size_t *diagnostics_len);
void peghs_grammar_free(peghs_grammar *grammar);
int peghs_parse(const peghs_grammar *grammar, const uint8_t *input, size_t len,
                int format, uint8_t **out, size_t *out_len);
void peghs_free(uint8_t *bytes);
const char *peghs_version(void);
```

`peghs.h` の関数は、`packages/peg-clib/cbits/` の C の関数である。
それぞれ、`pthread_once` で一度だけ GHC の RTS を初期化し、引数を検査してから、`Peg.CLib` が `foreign export ccall` で出す `peghs_hs_*` を呼ぶ。
RTS の初期化は、`RtsConfig` の `rts_opts` に `--install-signal-handlers=no` を入れ、`rts_opts_enabled` を `RtsOptsAll` にして `hs_init_ghc` を呼ぶ。
`argv` は渡さない。
利用者は `hs_init` と `hs_exit` を呼ばない。
RTS を終了する関数は無い。
RTS は `-threaded` のものをリンクする。

`peghs_grammar_load` の `request` は UTF-8 の JSON のオブジェクトで、`grammar` (必須、文字列)、`entry` (省略か `null` か文字列)、`imports` (省略か、パスから文字列へのオブジェクト) を読む。
ほかの要素は読まない。
文法は、上の無視の設定で読む。
`entry` があれば、開始規則の代わりに `%entry` のその規則を解析する。

`peghs_parse` は、入力を `decodeInput` と同じく、先頭のバイト順マークを除いて UTF-8 として読む。
結果は、`peg-hs parse --interpret --ignore-predicates --format json` が同じ入力に書く一行から末尾の LF を除いたもの、または `--format cbor` が書くバイト列である。
`entry` を指定して読んだ文法では、同じ `--entry` を付けたものである。

戻り値と、書くものは次の表のとおりである。
表に無いものは書かない。
書いた領域は、戻り値にかかわらず `peghs_free` で放す。
書いた領域は NUL で終わらない。

| 関数 | 戻り値 | 場合 | 書くもの |
| --- | --- | --- | --- |
| `peghs_grammar_load` | 0 | 文法を読めた | `*grammar`、`*diagnostics` (無視した述語の警告の JSON の配列。空でもよい)、`*diagnostics_len` |
| `peghs_grammar_load` | 1 | 文法に誤りがある。`entry` が `%entry` に無い | `*diagnostics` (誤りの JSON の配列。インタプリタを作る段まで進んだときは、無視した述語の警告を誤りの前に置く)、`*diagnostics_len` |
| `peghs_grammar_load` | 2 | `request` が UTF-8 の JSON のオブジェクトでない。要素が無いか型が違う | `*diagnostics` (`{"error": 理由}` の JSON)、`*diagnostics_len` |
| `peghs_parse` | 0 | 構文エラーが無い | `*out`、`*out_len` |
| `peghs_parse` | 1 | 構文エラーがある | `*out`、`*out_len` |
| `peghs_parse` | 2 | 入力が UTF-8 でない | `*out`、`*out_len`。中身は下のとおり |
| どちらも | -1 | 引数が不正 | なし |
| どちらも | -2 | Haskell の例外 | なし |

- 診断の要素は、`peg-hs.wasm` の `diagnostic` と同じ形である。1 を返すときの `*diagnostics` は、`peg-hs.wasm` の `parse` に同じ文法と `entry` と `imports` と `"predicates": "ignore"` を渡した応答の `diagnostics` と同じである。
- 2 を返すときの理由は、`the request is not UTF-8`、`the request is not JSON`、`the request has no grammar`、`grammar is not a string`、`entry is not a string or null`、`imports is not an object of strings` のどれかである。
- 入力が UTF-8 でないときの `*out` は、`Peg.Runtime.Json` の値 `{"error":"invalid UTF-8","offset":o,"line":l,"column":c}` を、この順で `renderJson` か `renderCbor` で書いたものである。`o`、`l`、`c` は `decodeInput` の誤りの位置である。
- 引数が不正なのは、次のときである。`grammar`、`out`、`out_len`、`diagnostics`、`diagnostics_len` のどれかが `NULL`。`len` が 0 でないのに `request` か `input` が `NULL`。`format` が 0 と 1 のどちらでもない。
- `NULL` で長さ 0 の `request` は空のバイト列として扱い、2 を返す。`NULL` で長さ 0 の `input` は空の入力として扱う。
- `peghs_free(NULL)` と `peghs_grammar_free(NULL)` は何もしない。
- 結果は、評価し切ってから C に返す。メモリーを使い切って RTS がプロセスを止める場合は扱わない。
- `peghs_version` は、`peg-hs --version` と同じ版を、`peghs <版>` の形の NUL で終わる文字列で返す。返した文字列は放さない。
- 一つの `peghs_grammar` を、いくつのスレッドから同時に `peghs_parse` に渡してもよい。一つのプロセスに、いくつの文法を読み込んでもよい。ほかのスレッドが `peghs_parse` に渡している最中の文法を `peghs_grammar_free` に渡したときの振る舞いは決めない。

### 配るもの

リリースのワークフローは、`libpeghs-<版>-x86_64-linux.tar.gz` と `libpeghs-<版>-aarch64-macos.tar.gz` を足す。
最上位のディレクトリは `libpeghs-<版>-<platform>/` で、中身は次のとおりである。

- `include/peghs.h`
- `lib/libpeghs.a`: `-staticlib -threaded` で作った静的ライブラリ。
- `lib/shared/`: `-shared -dynamic -threaded` で作った `libpeghs.so` (macOS では `libpeghs.dylib`) と、それが依存する GHC とパッケージの `libHS*` の共有ライブラリの全て。`libpeghs` と各 `libHS*` の実行時の検索のパスは、自分の置かれたディレクトリ (Linux では `$ORIGIN`、macOS では `@loader_path`) である。
- `LICENSE` と `README.md`、同梱するパッケージのライセンスを置く `licenses/`。

動的ライブラリが依存するパッケージは、`peg-clib` の `build-depends` から辿れるものだけにする (`-hide-all-packages` と `-package` で絞る)。
OS の C のライブラリ (Linux の `libgmp` と `libffi` を含む) は同梱せず、利用者の環境のものを使う。

README には、静的ライブラリのリンクに要る C のライブラリとオプションを OS ごとに書く。
Linux では `gmp`、`ffi`、`m`、`rt`、`dl`、`pthread` と `-no-pie`、macOS では `iconv` と `ffi` である。
動的ライブラリは、`lib/shared/` を丸ごと置いたディレクトリから読み込むと書く。

GHC で作ったプログラムに `libpeghs` をリンクすることと、RTS を含むほかのライブラリ (`peg-hs ffi` の成果物を含む) と一つのプロセスで使うことは、しない。
RTS のシンボルがぶつかるためである。
Haskell の利用者は、`peg-grammar` の `Peg.Grammar.Interpret` を直接使う。

### プレイグラウンド

プレイグラウンドは、`peg-hs.wasm` の `parse` に `"format": "json"` か `"cbor"` と `"predicates": "ignore"` を渡す。

### 仕様書と README

`docs/specifications.md` と `docs/specifications.ja.md` に、`libpeghs` の API、`--ignore-predicates`、`"predicates"` の節を足す。
README.md と README.ja.md に、C、Rust、JVM、.NET からの使い方を足す。
`examples/peghs-c/` に、C から静的ライブラリと動的ライブラリを使う例を置く。

## 実装しないこと

- 言語ごとのパーサーのコードの生成と、言語ごとの結合の部品 (Emet、Scala、Koka、F#、Idris の包み)。どの言語も C の ABI を呼ぶ。
- 解析の意味論の、Haskell のほかの言語への移植。
- RTS を含めた、ほかに依存しない動的ライブラリ。試作で作れなかった。
- GHC で作ったプログラムへのリンク。
- 言語の値の CST と AST。結果は JSON と CBOR のバイト列だけである。
- Haskell の述語の評価と、ホストが述語を評価する仕組み。
- 回復をしない入口。
- インクリメンタルな解析。
- Windows と musl のライブラリ。
- `wasm32` の `libpeghs`。プレイグラウンドは `peg-hs.wasm` を使う。
- 性能の予算。
- `peg-hs ffi` の変更。

## 不変条件

以下で、`G` は文法を、`e` は入口 (無ければ開始規則) を、`b` は入力のバイト列を表す。
`P(G, e, b, f)` は、`peg-hs parse --interpret --ignore-predicates --format f` (`e` があれば `--entry e` も付ける) を `G` と `b` に掛けたときの標準出力を表す。
`L(G, e)` は、`G` と `e` から作った要求を `peghs_grammar_load` で読んだ文法を表す。

- I1: `b` が UTF-8 のとき、`L(G, e)` と `b` の `peghs_parse` が `PEGHS_JSON` で書く `*out` に LF を足したものは、`P(G, e, b, json)` と等しい。
- I2: `b` が UTF-8 のとき、`PEGHS_CBOR` で書く `*out` は、`P(G, e, b, cbor)` と等しい。
- I3: `b` が UTF-8 のとき、`peghs_parse` が 0 を返すことと、`P` の CLI が終了コード 0 で終わることは同値であり、1 を返すことと、終了コード 1 で終わることは同値である。
- I4: `peghs_parse` が 2 を返すことと、`decodeInput b` が `Left` を返すことは同値であり、そのとき `*out` の `offset`、`line`、`column` は `decodeInput` の誤りの位置と等しい。
- I5: インタプリタが拒まない文法では、`--ignore-predicates` の有無で `peg-hs parse --interpret` の標準出力、標準エラー、終了コードは変わらない。
- I6: 評価できない述語を持ち、ほかに誤りの無い文法では、`peghs_grammar_load` は 0 を返し、`*diagnostics` は無視した述語の位置と文の組ごとに一つの警告を持つ。
- I7: 誤りのある文法、または `%entry` に無い `entry` では、`peghs_grammar_load` は 1 を返し、`*diagnostics` は、`peg-hs.wasm` の `parse` に同じ文法と `entry` と `imports` と `"predicates": "ignore"` を渡した応答の `diagnostics` と等しい。
- I8: 引数が不正なとき、`peghs_grammar_load` と `peghs_parse` は -1 を返し、何も書かない。
- I9: 8 つのスレッドが同時に最初の呼び出しをし、二つの文法を読み込んで同時に `peghs_parse` を呼んだ結果は、一つのスレッドで呼んだ結果と等しい。
- I10: 文法 `%module M` と `S <- '(' S ')' / ''` と、`(` を 100,000 個並べた後に `)` を 100,000 個並べた入力の `peghs_parse` は、スタックが 256 KiB の pthread から呼んで 0 を返す。
- I11: 先頭にバイト順マークを持たない UTF-8 の `b` で、`peg-hs.wasm` の `parse` に `"predicates": "ignore"` と `"format": f` を渡した応答の `result` は、`L(G, e)` と `b` の `peghs_parse` が `f` で書く結果と等しい。
- I12: UTF-8 の JSON のオブジェクトでない `request` では、`peghs_grammar_load` は 2 を返し、`*diagnostics` に `error` を一つ持つオブジェクトを書く。
- I13: `--interpret` の無い `--ignore-predicates` では、`peg-hs parse` は終了コード 2 で終わる。`"predicates"` が省略、`null`、`"ignore"` のどれでもない要求には、`peg-hs.wasm` の `parse` は誤りを返す。
- I14: ライブラリの最初の呼び出しの後も、`SIGINT` のハンドラーは呼び出しの前と同じである (`sigaction` で読む)。

境界の入力は次のとおりである。
文法を書いていない行の文法は、`%module M` と `Sum <- Num ('+' Num)*` と `Num <- $[0-9]+` である。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `NULL` で長さ 0 の `input` | `peghs_parse` が 1 (空は `Sum` に合わない)、`P` と同じ値 | I1, I2, I3 |
| `NULL` でない長さ 0 の `input` | 同じ | I1, I2, I3 |
| `EF BB BF` だけ | `peghs_parse` が 1、範囲が 0 から 0 の根 | I1, I2, I3 |
| `1+22+333` | `peghs_parse` が 0 | I1, I2, I3 |
| `1+` | `peghs_parse` が 1 | I1, I2, I3 |
| `31 FF` | `peghs_parse` が 2、`offset` 1、`line` 1、`column` 2 | I4 |
| `EF BB BF 31 FF` | `peghs_parse` が 2、`offset` 1、`line` 1、`column` 2 | I4 |
| 末尾で切れた多バイトの並び (`31 E3 81`) | `peghs_parse` が 2 | I4 |
| `Indent.hpeg` と正しい入力 | 警告なし、`peghs_parse` が 0 | I1, I5 |
| `Link.hpeg` | `peghs_grammar_load` が 0、警告一つ | I6 |
| `%module` の無い文法 | `peghs_grammar_load` が 1 | I7 |
| `%entry` に無い `entry` | `peghs_grammar_load` が 1 | I7 |
| `grammar` の無い `request` | `peghs_grammar_load` が 2、`the request has no grammar` | I12 |
| JSON でない `request` | `peghs_grammar_load` が 2、`the request is not JSON` | I12 |
| `NULL` で長さ 0 の `request` | `peghs_grammar_load` が 2 | I12 |
| `out` が `NULL` | `peghs_parse` が -1 | I8 |
| `format` が 2 | `peghs_parse` が -1 | I8 |
| 8 つのスレッドの同時の最初の呼び出し | 一つのスレッドの結果と等しい | I9 |
| I10 の入れ子の入力 | `peghs_parse` が 0 | I10 |
| `--ignore-predicates` だけ (`--interpret` なし) | 終了コード 2 | I13 |
| `"predicates": "all"` | `peg-hs.wasm` が誤りを返す | I13 |

## 受けいれ条件

- A1: CI の Linux と macOS で、`libpeghs.a` と `lib/shared/` を作り、`examples/peghs-c/` の C のプログラムが、静的ライブラリとも動的ライブラリともリンクして動く。
- A2: `lib/shared/` を別のディレクトリに写し、`LD_LIBRARY_PATH` と `DYLD_LIBRARY_PATH` を空にして、C のプログラムが動的ライブラリを読み込んで動く。そのとき、Linux では、`ldd` に `not found` が無く、`readelf -d` の `RUNPATH` が `$ORIGIN` だけである。
macOS では、`otool -L` の依存が `@rpath`、`@loader_path`、`/usr/lib`、`/System` の下だけで、`otool -l` の `LC_RPATH` が `@loader_path` だけである。
- A3: 差分テスト (テスト設計の T2) が、次の文法と入力で通る。文法は、`packages/peg-codegen/test/fixtures/` の文法と、`packages/peg-codegen/test/random/Differential.txt` の文法の 50 の入口 (開始規則と `%entry` の 49 の規則) である。入力は、`packages/peg-clib/test/inputs/<文法>/` に置いたファイルと、境界の入力の表の入力である。
- A4: `conformance/toml/Toml.hpeg`、`conformance/lua/Lua.hpeg`、`conformance/commonmark/Inline.hpeg`、`conformance/commonmark/Block.hpeg` を `peghs_grammar_load` で読める。各文法の適合性テストの正しい入力の全てで、`peghs_parse` が 0 か 1 を返して終わる。0 を返した数を、文法ごとに `docs/conformance/` の新しいスナップショットに記録する。
- A5: リリースに、「配るもの」の節の二つのアセットがある。これは、この ADR の実装の後の最初のリリースで手で確かめる。

## テスト設計

番号は、不変条件と受けいれ条件の番号を指す。

- T1 (I5、I6、I7、I13): peg-grammar、peg-cli、peg-wasm のテストで、無視の設定を確かめる。インタプリタが拒まない文法で出力が変わらないこと、警告の数と文、誤りの診断、使い方の誤りを確かめる。テストの名前は `ADR 0113 I5: ...` の形にする。
- T2 (I1、I2、I3、A3): C の試験用のプログラムが、文法と入力のファイルと入口を受け取って `peghs_grammar_load` と `peghs_parse` を呼び、結果と戻り値を書く。スクリプト `scripts/test-peghs.sh` は、それを `peg-hs parse --interpret --ignore-predicates` の出力と終了コードと `cmp` で比べる。
- T3 (I4、I8、I9、I10、I12、I14): C の試験用のプログラムで、境界の入力の表の行と、最初の呼び出しの前後の `SIGINT` のハンドラーを確かめる。UTF-8 でない入力の期待は、表の値である。
- T4 (I11): T2 の結果を `packages/peg-clib/test/expected/` に固定し、wasm のテスト (Deno) で、`"predicates": "ignore"` の `parse` の `result` をそれと比べる。期待のファイルが T2 の結果と違えば、T2 が失敗する。
- T5 (A1、A2、A4): CI に `peghs` のジョブを Linux と macOS で足し、ライブラリを作り、T2 と T3 を静的ライブラリと動的ライブラリの両方で動かす。`lib/shared/` を写して A2 を確かめる。A4 は Linux で動かす。

## トレードオフ

- 静的ライブラリは大きい。試作では Linux で 134 MB、macOS で 86 MB だった。利用者の実行ファイルも、それだけ大きくなる。
- 動的ライブラリは、GHC とパッケージの共有ライブラリを同梱するので、`lib/shared/` を丸ごと配る必要がある。
- Linux で静的ライブラリをリンクするには `-no-pie` が要る。
- GHC の RTS を一つのプロセスに一度だけ初期化し、終了しない。シグナルのハンドラーは入れないが、RTS のスレッドが JVM や .NET のプロセスと衝突しないかは確かめていない。
- GHC で作ったプログラムと、RTS を含むほかのライブラリとは、一つのプロセスで使えない。Haskell の利用者は Haskell のパッケージを直接使う。
- Haskell の述語を無視した文法の結果は、Haskell のパーサーの結果と包含の関係に無い。正しい入力を構文エラーにすることもある。どの程度かは A4 で測り、記録する。
- 文法は実行時にソースで渡すので、文法を変えても利用者のビルドはやり直さなくてよい。その代わりに、`peghs_grammar_load` は呼ぶたびに文法を検査する。
- 結果を JSON と CBOR で返すので、利用者は読むときに一度デコードする。その代わりに、ライブラリの公開する面が小さくなり、六つの言語のどれでも既存の JSON と CBOR の読み手で読める。

## 参考文献

- [pest](https://pest.rs/)
- [GHC User's Guide: Making a Haskell library that can be called from foreign code](https://downloads.haskell.org/ghc/9.10.3/docs/users_guide/exts/ffi.html#making-a-haskell-library-that-can-be-called-from-foreign-code)
