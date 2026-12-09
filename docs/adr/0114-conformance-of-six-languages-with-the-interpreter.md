# ADR 0114: 6 つの言語の文法を、公式のコンパイラのテストコードで、インタプリタの経路で検証する

Status: proposed

## 文脈

peg-hs を使いたい言語は、Emet、Haskell、Scala、Koka、F#、Idris である ([ADR 0113](0113-c-library-of-the-grammar-interpreter.md))。
今の適合性テスト (`conformance/`) が扱う言語は、JSON ([ADR 0010](0010-json-conformance.md))、CommonMark ([ADR 0011](0011-commonmark-expressiveness-probe.md))、Lua ([ADR 0022](0022-lua-conformance.md))、TOML ([ADR 0023](0023-toml-conformance.md)) の 4 つである。
利用者の言語と、それに近い型付きの関数型言語やシステム言語の文法は、まだ一つも書いていない。

メンテナーは、次の 6 つの言語の文法を書き、各言語の公式のコンパイラが自分のテストに使うソースを入力にして検証すると決めた。
文法は、各言語の最新の安定版の構文の全体を受けいれるように書く。
ただし、言語ごとの ADR が「実装しないこと」に挙げる構文は除く。
結果は、peg-hs のデモページに載せる。

- Rust
- Scala 3
- F#
- Koka
- Idris 2
- OCaml 5

言語ごとの文法、版、入力の選び方、正解の作り方は、言語ごとの ADR で決める ([ADR 0115](0115-rust-conformance.md)、[ADR 0116](0116-scala-3-conformance.md)、[ADR 0117](0117-fsharp-conformance.md)、[ADR 0118](0118-koka-conformance.md)、[ADR 0119](0119-idris-2-conformance.md)、[ADR 0120](0120-ocaml-5-conformance.md))。
この ADR は、6 つの言語に共通の決まりを決める。

デモページは、`peg-hs.wasm` か `libpeghs` のインタプリタ ([ADR 0090](0090-grammar-interpreter-without-ghc.md)) で文法を動かす。
インタプリタは、評価できない意味述語を、拒むか、`--ignore-predicates` で無視する ([ADR 0113](0113-c-library-of-the-grammar-interpreter.md))。
無視した述語は、正しい入力を誤りにすることがある。
Lua では、それが実際に起きた (調査した事項)。
そのため、デモで使う文法は、インタプリタが評価できる述語だけで書く必要がある。

## 調査した事項

### Lua で述語を無視したときの失敗

`docs/conformance/libpeghs/2026-12-09-ignored-predicates.md` は、Lua の 34 の入力のうち、述語を無視して `peghs_parse` が 0 を返したのは 14、1 を返したのは 20 と記録している。
2026-12-09 に `origin/main` (3be5544) で、`peg-hs parse --interpret --ignore-predicates --format json` を 34 の入力に掛け、原因を調べた。
入力は `scripts/conformance-peghs.sh` と同じく用意した。

`conformance/lua/Lua.hpeg` で無視される述語は、次の 5 つである。

| 行 | 述語 |
| --- | --- |
| 219 | `!{ isKeyword n }` |
| 224 | `&{ validNumeral n }` |
| 244 | `&{ hexValue h < 2 ^ (31 :: Int) }` |
| 245 | `&{ read (T.unpack d) <= (255 :: Int) }` |
| 251 | `&{ T.length e == n }` |

文法の写しで述語を一つずつ書き換えて、失敗の数を数えた。

| 書き換えた述語 | 1 を返した入力の数 |
| --- | --- |
| なし | 20 |
| 219 だけ | 3 (`all.lua`、`literals.lua`、`main.lua`) |
| 251 だけ | 19 |
| 219 と 251 | 0 |
| 224、244、245 のどれか一つだけ | 20 |
| 5 つ全て | 0 |

- 219 を無視すると、`end` や `then` が名前として読まれ、`return end` の `end` が式になる。そのため、`if` などの文が閉じられない。
- 251 を無視すると、長括弧の閉じの `=` の数を比べないので、`[==[` が中の `]]` で閉じる (`literals.lua:167`)。

書き換えは次の形で、どれもインタプリタが評価できる述語だけを使う。

- 219: 予約語の一覧の規則 `LuaKeyword` を、名前の前の否定の先読み `!LuaKeyword` にする。`LuaKeyword` の各語の後には `![a-zA-Z0-9_]` を置く。
- 251: `LongOpen(n)` が開きの `=` を `n + 1` で数え、`LongEq(n)` が閉じの `=` を `n - 1` で数え、`&{ n == 0 }` で終わる。
- 224、244、245: 数の形と、エスケープの値の範囲を、文字の並びの規則で書く。

5 つ全てを書き換えた文法でも、不正な入力 `[==[a]]`、`"\256"`、`"\u{80000000}"`、`"\u{}"`、`1e`、`0x.p1`、`local end = 1` は 1 を返した。
`[[a]=]b]]`、`[=[]]=]`、`3.` と、`elseif_` という名前は 0 を返した。
書き換えた文法を、生成した Haskell のパーサーで動かしてはいない。

### 6 つの言語の公式のテスト

2026-12-09 に各言語のリポジトリを取得し、テストのファイルを数えた。
数は、各言語の ADR の「調査した事項」に書く。
ライセンスは次のとおりである。

| 言語 | リポジトリ | テストのライセンス |
| --- | --- | --- |
| Rust | rust-lang/rust | `REUSE.toml` が `tests/**` を `MIT OR Apache-2.0` とする |
| Scala 3 | scala/scala3 | `LICENSE` が Apache License 2.0。`NOTICE.md` がある |
| F# | dotnet/fsharp | `License.txt` が MIT |
| Koka | koka-lang/koka | `LICENSE` が Apache License 2.0 |
| Idris 2 | idris-lang/Idris2 | `LICENSE` が BSD 3-Clause |
| OCaml 5 | ocaml/ocaml | `LICENSE` が LGPL 2.1 に、リンクの特例を付けたもの |

ライセンスは言語ごとに違い、OCaml の LGPL は、写したファイルを MIT にできない。

ocaml/ocaml の `.gitattributes` は `testsuite/tests` を `export-ignore` にしており、GitHub のアーカイブには `testsuite/tests` が入らない (`conformance/ocaml/README.md`)。
そのため、OCaml だけは、アーカイブではテストのファイルを取得できない。

### 今ある道具

`packages/peg-clib/test/count.c` は、文法を一度だけ `peghs_grammar_load` で読み、引数の入力のそれぞれを `peghs_parse` で解析し、0 と 1 の数を書く ([ADR 0113](0113-c-library-of-the-grammar-interpreter.md) A4)。
入力ごとの結果は書かない。
0 と 1 のほかの戻り値があるときだけ、終了コード 1 で終わる (`count.c:84`)。
そのため、`scripts/conformance-peghs.sh` は、Lua の入力が 1 を返しても失敗しない。

入力が UTF-8 のとき、`peghs_parse` の戻り値は `peg-hs parse --interpret --ignore-predicates` の終了コードと等しい ([ADR 0113](0113-c-library-of-the-grammar-interpreter.md) I3)。
入力が UTF-8 でないとき、`peghs_parse` は 2 を返し、CLI は終了コード 1 で終わる。

CI の `ci-changes.mjs` は、`code` と `proofs` の二つの真偽値を出し、ジョブはそれで動くかを決める (`.github/workflows/ci.yml:41-42`)。

## 実装すること

### 述語の決まり

6 つの言語の文法は、インタプリタが評価できる述語だけで書く。
つまり、`peg-hs parse --interpret` が文法を拒まず、`--ignore-predicates` を付けても警告を一つも出さない。
そのため、次の三つを守る。

- 述語は、`True`、`False`、`項 比較 項` の形である。項は、原子、`原子 + 原子`、`原子 - 原子` である。原子は、負でない 10 進の整数、`_col`、左の束縛に隠されていない引数の名前である。
- 述語が読む引数の型は `Int` である。
- 述語が読む引数に渡す実引数も、上の項の形である。

数を合わせる構文 (生の文字列の `#` の数など) は、`Int` の引数で数える。
字下げで構造が決まる構文は、`_col` と、外側の字下げを表す `Int` の引数を比べて書く。
アクションの Haskell は、構文木と AST の値を作るためにだけ使ってよい。
受けいれるかどうかを、アクションの Haskell で決めない。

### Lua の文法

`conformance/lua/Lua.hpeg` の 5 つの述語を、調査した事項の形に書き換える。
`peg-conformance` の今の Lua のテストは、書き換えた後も全て通る。
`scripts/conformance-peghs.sh` は、Lua の入力が一つでも 0 のほかを返せば、終了コード 1 で終わるようにする。

### 置き場所

言語ごとに `conformance/<言語>/` を作り、次のものを置く。
`<言語>` は、`rust`、`scala3`、`fsharp`、`koka`、`idris2`、`ocaml` である。

- 文法: Rust は `Rust.hpeg`、Scala 3 は `Scala3.hpeg`、F# は `FSharp.hpeg`、Koka は `Koka.hpeg`、Idris 2 は `Idris2.hpeg`、OCaml 5 は `OCaml.hpeg` である。
- `SOURCE`: テストを取得する場所。一行に `キー=値` を一つ書き、`#` で始まる行は注釈とする。キーは次のとおりである。
  - `repository`: リポジトリの URL (`https://github.com/OWNER/REPO`)。
  - `tag`: コミットのタグ。読み手のためのもので、取得には使わない。
  - `commit`: コミットの SHA-1 の全体。
  - `sha256`: `https://codeload.github.com/OWNER/REPO/tar.gz/COMMIT` のアーカイブの SHA-256。
  - `tree-path` と `tree`: `sha256` の代わりに置く、テストのディレクトリと、そのコミットでのその木の SHA-1。アーカイブがテストを含まないリポジトリ (調査した事項の OCaml) で使う。
  - `license`: ファイルのライセンスの SPDX の式。
  - `license-files`: ライセンスのファイル。空白で区切る。
- `manifest.tsv`: 入力のファイルの一覧。一行に次の四つを、タブで区切って書く。パスの順に並べる。
  1. パス。GitHub のアーカイブの最上位のディレクトリを除いた、リポジトリの根からのパスである。
  2. 期待。`accept` か `reject` である。
  3. 入口。`%entry` の規則の名前か、開始規則を表す `-` である。
  4. 群。言語ごとの ADR が決める、記録を分ける名前である。
- `golden/`: `manifest.tsv` を作るスクリプト (`make-manifest.sh`)。言語の参照実装で入力を解析し、期待を決める。
- `cases/`: 言語ごとの ADR の不変条件を確かめる小さな入力。

`cases/` のファイル名は `adr<NNNN>_i<番号>_<内容>.<期待>.<拡張子>` である。
`<期待>` は `accept` か `reject` で、`<内容>` には英小文字と数字と `_` だけを使う。
入口が開始規則でない入力は、`<期待>` の前に `.<入口>` を置く。
CST の形を確かめる入力には、同じ名前で拡張子を `cst.json` に変えたファイルを置く。
6 つの文法は `%syntax` で書くので、JSON の `ast` は `null` であり ([ADR 0105](0105-json-output-of-the-parse-command.md))、形を比べられない。
そのため、`peg-hs parse --interpret --format json` が書く値の `cst` から、次の値を作り、CST の形とする。

- 型が `rule` か `error` のノードを、`{"type": 型, "kind": 種類, "children": [...]}` にする。
- 型が `token` のノード (字句、空白、コメント) を除く。
- 範囲とラベルを除く。

`cst.json` の中身は、この CST の形である。
比べるときは、両方を `jq -S` で整えるので、レイアウトとキーの順は問わない。

### 参照実装による正解

`golden/` のスクリプトは、候補の入力のそれぞれを、言語ごとの ADR が決める参照実装の手段で解析する。
参照実装が構文の誤りを報告しなければ `accept`、報告すれば `reject` とする。
どちらとも決まらない結果 (参照実装の異常な終了、時間切れ、言語ごとの ADR が除くと決めたもの) の候補は、`manifest.tsv` に入れない。
スクリプトは、除いた候補の数を理由ごとに書く。
インタプリタが CI のランナーの資源で解析を終えられない入力も、言語ごとの ADR が理由と一覧のファイルを決めて除いてよい。

参照実装は、GitHub Actions で動かす。
言語ごとのワークフロー `.github/workflows/golden-<言語>.yml` は、ブランチ `golden/<言語>` への push と `workflow_dispatch` でだけ動き、参照実装を入れ、`SOURCE` のコミットのテストを取得し、`golden/make-manifest.sh` で `manifest.tsv` を作って成果物として上げる。
メンテナーかエージェントは、その成果物の `manifest.tsv` をコミットする。
参照実装の入れ方が環境で変わらず、手元の機械に参照実装を入れずに済むためである。
プルリクエストの CI では、参照実装を動かさない。

### テストのファイルの取得

テストのファイルは、リポジトリにコミットしない。
ライセンスが言語ごとに違い、LGPL を含み、ファイルの数も多いためである。

`scripts/fetch-conformance.sh [--all] <言語>` は、`SOURCE` のコミットのアーカイブを GitHub から取得し、SHA-256 を `SOURCE` と比べる。
アーカイブは、キャッシュのディレクトリ (`PEGHS_CONFORMANCE_CACHE`、既定は `$HOME/.cache/peg-hs-conformance`) に `OWNER-REPO-COMMIT.tar.gz` として置く。
一致しなければ、アーカイブを消し、何も展開せずに終了コード 1 で終わる。
一致すれば、`manifest.tsv` に挙げたファイルと `license-files` のファイルだけを、最上位のディレクトリを除いて `conformance/data/<言語>/` に展開する。
`--all` を付けたときは、手元で `golden/` のスクリプトを動かすために、アーカイブの全体を展開する。
`conformance/data/<言語>/` は `.gitignore` に書き、コミットしない。

`SOURCE` が `sha256` の代わりに `tree-path` と `tree` を持つときは、アーカイブではなく git で取得する。
スクリプトは、そのコミットだけを `git fetch --depth 1` でキャッシュの bare リポジトリ `OWNER-REPO-COMMIT.git` に取り、`COMMIT:tree-path` の木の SHA-1 を `tree` と比べる。
コミットが無いか、木が違えば、リポジトリを消し、何も展開せずに終了コード 1 で終わる。
一致すれば、アーカイブのときと同じファイルを、そのコミットから取り出す。
`--all` を付けないとき、`manifest.tsv` のパスが `tree-path` の外にあれば、終了コード 1 で終わる。

### 検証の実行

`packages/peg-clib/test/codes.c` を足す。
`peghs-codes GRAMMAR` は、標準入力の一行ごとに `<入口>\t<パス>` を読み、入口ごとに一度だけ文法を `peghs_grammar_load` で読み、その入力を `peghs_parse` で解析し、`<戻り値>\t<パス>` を一行ずつ書く。
文法を読んだときの `*diagnostics` が空の配列でなければ、それを標準エラーに書いて終了コード 1 で終わる。
文法を読めなかったときも、診断を標準エラーに書いて終了コード 1 で終わる。
形の崩れた入力の行や、読めないファイルがあれば、終了コード 2 で終わる。

`scripts/conformance-languages.sh <言語> <libpeghs のディレクトリ> <peg-hs> [--snapshot | --cases]` は、`conformance/<言語>/` に文法が無いときは、そう書いて終了コード 0 で終わる。
文法があれば、まず `cases/` の入力を `codes.c` で解析し、ファイル名の期待と CST の形を確かめる。
`--cases` を付けたときは、ここで終わる。
続けて、`conformance/data/<言語>/` で `codes.c` に `manifest.tsv` の全ての入力を渡し、期待と比べる。
群ごとと、全体で、次の数を書く。

- `accept` の入力の数と、そのうち 0 を返した数。
- `reject` の入力の数と、そのうち 1 を返した数。
- 期待と違った入力の数 (`accept` で 1 を返したもの、`reject` で 0 を返したもの)。
- 2 を返した入力の数 (UTF-8 でない入力)。
- 0、1、2 のほかを返した入力の数。

期待と違った入力のうち `accept` のものは、`peg-hs parse --interpret --format json` で解析し直す。
その値の構文エラーの最初の要素の、期待した記号の集合を文字列にし、同じ文字列の入力の数を数える。
多い順に 10 個までを、例の入力のパス一つと一緒に書く。
出力は Markdown の表である。`--snapshot` を付けたときは、10 個に限らず全てを書く。

### 記録

文法を足したとき、または文法を変えて数が変わったときは、CI の `scripts/conformance-languages.sh --snapshot` の結果を `docs/conformance/<言語>/<日付>-<言語>-<版>.md` に置く。
`<版>` は `SOURCE` のタグから先頭の `v` を除いたもので、Lua の記録の名前に合わせる。
記録はコミットした後に変えない。

### CI

`ci-changes.mjs` に出力 `languages` を足す。
`languages` は、`conformance/`、`packages/`、`scripts/conformance-languages.sh`、`scripts/fetch-conformance.sh`、`.github/workflows/ci.yml` のどれかが変わったときに真になる。

CI に `conformance-languages` のジョブを足す。
`languages` が真のときに、ubuntu-latest で、6 つの言語の matrix として動かす。
各言語のジョブは、libpeghs と `exe:peg-hs` を作り、テストのファイルを取得し、`scripts/conformance-languages.sh --snapshot` を動かす。
出力は、ジョブの summary に書き、成果物 `conformance-<言語>` として上げる。
取得したアーカイブと bare リポジトリは、`SOURCE` のハッシュ (`hashFiles`) を鍵としてキャッシュする。
`ci` のジョブの `needs` に、このジョブを足す。

`scripts/fetch-conformance.sh` のテスト (`scripts/fetch-conformance.test.mjs`) は、ネットワークを使わずに `PEGHS_CONFORMANCE_ROOT` と `PEGHS_CONFORMANCE_CACHE` で作った場所で動き、`languages` が真のときに `changes` のジョブで動かす。
`scripts/conformance-languages.sh` のテスト (`scripts/conformance-languages.test.mjs`) は libpeghs を使うので、`peghs` のジョブで動かす。

ジョブを失敗にするのは、次のときである。

- 文法を読めない、または警告が一つでもある (`codes.c` の終了コード 1)。
- `cases/` の入力が、ファイル名の期待と違う戻り値を返す。または、CST の形が `cst.json` と違う。
- 取得に失敗した。
- 0、1、2 のほかを返した入力がある。
- `manifest.tsv` の入力のうち 2 を返さない最初の 20 で、`codes.c` の戻り値と `peg-hs parse --interpret --format json` の終了コードが違う (T2)。

`manifest.tsv` の入力が期待と違っても、ジョブは失敗にしない。
数は記録として残し、CI のログにも書く。

### 仕様書と README

`docs/specifications.md` と `docs/specifications.ja.md` の適合性テストの節に、6 つの言語と、述語の決まりと、テストのファイルの取得を書く。
`scripts/conformance-peghs.sh` が 0 か 1 を返すことだけを確かめるという今の文は、Lua の入力が全て 0 を返すことを確かめる文に直す。
README.md と README.ja.md の適合性テストの記述に、6 つの言語を足す。
CONTRIBUTING.md と CONTRIBUTING.ja.md の CI の節に、`conformance-languages` のジョブと、6 つの `golden-<言語>.yml` を足す。

## 実装しないこと

- テストのファイルのコミット。
- 型検査など、構文解析の後の段の検査。
- Haskell の述語を使う文法。生成した Haskell のパーサーでだけ動く文法は書かない。
- `peg-conformance` の Haskell のテストへの 6 つの言語の追加。6 つの言語は、インタプリタの経路でだけ検証する。
- デモページそのもの。
- プルリクエストの CI での参照実装の実行。参照実装は `golden-<言語>.yml` でだけ動かし、`manifest.tsv` はその成果物からコミットする。
- 数の下限を CI の合否にすること。

## 不変条件

- I1: 6 つの言語の文法と `conformance/lua/Lua.hpeg` は、`peghs_grammar_load` が 0 を返し、`*diagnostics` が空の配列である。
- I2: UTF-8 の入力で、`codes.c` が書く戻り値は、同じ文法と入口と入力の `peg-hs parse --interpret --format json` の終了コードと等しい。
- I3: アーカイブの SHA-256 が `SOURCE` の `sha256` と違うとき、または `COMMIT:tree-path` の木の SHA-1 が `SOURCE` の `tree` と違うとき、`scripts/fetch-conformance.sh` は終了コード 1 で終わり、`conformance/data/<言語>/` に何も書かない。
- I4: `scripts/conformance-languages.sh` が全体について書く、`accept` で 0 を返した数、`reject` で 1 を返した数、期待と違った数、2 を返した数、ほかを返した数の和は、`manifest.tsv` の行の数と等しい。
- I5: 同じ参照実装と同じアーカイブから、`golden/` のスクリプトは同じ `manifest.tsv` を作る。
- I6: Lua の文法を書き換えた後も、`peg-conformance` の Lua のテストは全て通り、`scripts/conformance-peghs.sh` で Lua の 34 の入力は全て 0 を返す。
- I8: `ci-changes.mjs --languages` は、変わったパスに、`conformance/` か `packages/` の下のパス、`scripts/conformance-languages.sh`、`scripts/fetch-conformance.sh`、`.github/workflows/ci.yml` のどれかがあるときだけ `true` を書く。
- I9: `conformance/<言語>/` に文法が無いとき、`scripts/conformance-languages.sh` は終了コード 0 で終わる。
- I10: `cases/` の入力の一つでも、戻り値がファイル名の期待と違うか、CST の形が `cst.json` と違えば、`scripts/conformance-languages.sh` は終了コード 1 で終わる。
- I7: 書き換えた Lua の文法は、`local s = [==[a]]`、`local s = "\256"`、`local s = "\u{80000000}"`、`local x = 1e`、`local end = 1` を拒み、`local s = [[a]=]b]]`、`local s = [=[]]=]`、`local x = 3.`、`local elseif_ = 1` を受けいれる。

境界の入力は次のとおりである。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空の `manifest.tsv` | 全ての数が 0 で、終了コード 0 | I4 |
| 入力が一つの `manifest.tsv` | 和が 1 | I4 |
| SHA-256 を一文字変えた `SOURCE` | 終了コード 1、展開なし | I3 |
| `tree` を一文字変えた `SOURCE` | 終了コード 1、展開なし | I3 |
| UTF-8 でない入力を含む `manifest.tsv` | その入力は 2 を返し、2 の数に入る | I4 |
| 空の入力ファイル | `peg-hs parse --interpret` と同じ戻り値 | I2 |
| `local s = [==[a]]` (Lua) | 拒む | I7 |
| `local end = 1` (Lua) | 拒む | I7 |
| `local s = [=[]]=]` (Lua) | 受けいれる | I7 |

## 受けいれ条件

- A1: CI の `conformance-languages` のジョブが、6 つの言語の全てで通る。
- A2: 6 つの言語のそれぞれに、`docs/conformance/<言語>/` の記録が一つ以上ある。
- A3: `scripts/conformance-peghs.sh` で、Lua の 34 の入力が全て 0 を返す。新しい記録を `docs/conformance/libpeghs/` に置く。

## テスト設計

- T1 (I1): `codes.c` が、警告のある文法で終了コード 1 で終わることを、CI の `peghs` のジョブで、述語を無視する文法 (`packages/peg-codegen/test/fixtures/Link.hpeg`) で確かめる。各言語のジョブと Lua は、`codes.c` の終了コードで I1 を確かめる。
- T2 (I2): 各言語のジョブで、`manifest.tsv` の入力のうち 2 を返さない最初の 20 の、`codes.c` の戻り値と、`peg-hs parse --interpret --format json` の終了コードを比べる。
- T3 (I3): `scripts/fetch-conformance.test.mjs` で、SHA-256 を変えた `SOURCE` と、`tree` を変えた `SOURCE` を渡す。git の経路は、テストの中で作った bare リポジトリをキャッシュに置いて確かめる。`git fetch` の段は確かめない。
- T4 (I2、I4): `scripts/conformance-languages.test.mjs` で、空の `manifest.tsv`、入力が一つのもの、UTF-8 でない入力を含むもの、空の入力ファイルを含むものを渡す。空の入力ファイルでは、T2 の確かめが通ることも見る。
- T8 (I8): `scripts/ci-changes.test.mjs` で、各パスと、どれにも当たらないパスを渡す。
- T9 (I9、I10): `scripts/conformance-languages.test.mjs` で、文法の無い言語と、期待と違う `cases/` の入力と、CST の形の違う `cst.json` を渡す。
- T5 (I5): `golden-<言語>.yml` で `golden/make-manifest.sh` を二回動かして `cmp` で比べる。手で確かめ、ランの番号を言語の `README.md` に書く。
- T6 (I6): `peg-conformance` の Lua のテストと、CI の `peghs` のジョブの `scripts/conformance-peghs.sh`。
- T7 (I7): `peg-conformance` の Lua のテスト (`conformance/test/LuaMain.hs`) に足し、生成したパーサーで確かめる。同じ入力を `conformance/lua/cases/` に置き、CI の `peghs` のジョブで `codes.c` によりインタプリタでも確かめる。テストの名前は `ADR 0114 I7: ...` の形にする。生成したパーサーのテストには、I7 の入力のほかに、同じ規則の境界の入力を `ADR 0114 I7:` の名で足してよい。`cases/` には I7 の入力を置く。

T3、T4、T8、T9 のテストの名前も、`ADR 0114 I3: ...` のように、確かめる番号を先頭に置く。

## トレードオフ

- テストのファイルをコミットしないので、CI はネットワークと GitHub のアーカイブに頼る。キャッシュと SHA-256 (OCaml では木のハッシュ) で、同じファイルを読むことは保つ。
- 正解を GitHub Actions で作るので、正解を作り直すには、ブランチ `golden/<言語>` を push するか、ワークフローを手で動かす必要がある。参照実装の版はワークフローで固定する。
- 述語をインタプリタが評価できる形に限るので、Haskell の述語で書けば短い規則 (予約語の判定、文字列の一致) を、文字の並びの規則で長く書く。その代わりに、デモと CLI と libpeghs が同じ結果を返す。
- 文字列の一致は `Int` の引数で書けない。OCaml の `{id|...|id}` は、id の長さだけを合わせる近似になる ([ADR 0120](0120-ocaml-5-conformance.md))。
- 期待と違う入力を CI の失敗にしないので、文法を悪くしても CI は通る。数の変化は、記録を比べて見る。
- インタプリタと生成したパーサーの一致は、[ADR 0090](0090-grammar-interpreter-without-ghc.md) の差分テストが、その対象の文法で確かめている。6 つの言語の文法での一致は確かめない。

## 参考文献

- [ADR 0022](0022-lua-conformance.md)
- [ADR 0113](0113-c-library-of-the-grammar-interpreter.md)
