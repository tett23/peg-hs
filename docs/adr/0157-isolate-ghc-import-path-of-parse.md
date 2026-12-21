# ADR 0157: parse のコンパイルで現在のディレクトリのモジュールを探さない

Status: accepted

## 文脈

`peg-hs parse` は、文法から生成したモジュールとランタイムを作業ディレクトリに書き、`PATH` にある GHC でコンパイルしてから実行する（[ADR 0036](https://github.com/tett23/peg-hs/blob/main/docs/adr/0036-parse-command.md)、[ADR 0077](https://github.com/tett23/peg-hs/blob/main/docs/adr/0077-fixes-of-the-security-audit.md)）。
`peg-hs test` も、インタプリタで扱えない文法を同じ関数でコンパイルする（[ADR 0091](https://github.com/tett23/peg-hs/blob/main/docs/adr/0091-grammar-test-command.md)）。
仕様書（`docs/specifications.md:600`）は作業ディレクトリの作り方と消し方を定めるが、peg-hs を実行した現在のディレクトリのファイルをコンパイルに使うかどうかは定めていない。

Golem suite のバイナリを `~/.local/bin` で確かめたとき、`Sum.hs` がたまたま置かれたディレクトリで `peg-hs parse` を実行すると、GHC が `GHC-76037` で失敗した。
調べると、GHC は現在のディレクトリを既定のモジュールの探索パスに持ち、peg-hs はその既定を消していなかった。
そのため、現在のディレクトリのファイルが生成したモジュールの代わりにコンパイルされる。
さらに、コンパイルしたパーサーのキャッシュの鍵は現在のディレクトリを含まないので、取り違えたままコンパイルに成功したパーサーは、ほかのディレクトリでの実行にも使われ続ける。

この ADR は、コンパイルのモジュールの探索パスから現在のディレクトリを外し、取り違えたパーサーがキャッシュに残らないようにすることを決める。

## 調査した事項

確かめた環境は、`~/.local/bin/peg-hs`（`peg-hs 0.1.0.0`、`758ba17` のビルド）、`PATH` の GHC 9.14.1（`~/.ghcup/bin/ghc`）、コードは `origin/main`（`758ba17`）である。
文法には `examples/peghs-c/Sum.hpeg`（`%module Sum`）を、入力には `1+2` の 3 バイトを使った。
各実行では `XDG_CACHE_HOME` に空のディレクトリを渡し、前の実行のキャッシュを使わないようにした。

### 現在のディレクトリの Sum.hs で失敗する

空のディレクトリで実行すると、解析は成功する。

```console
$ cd empty && XDG_CACHE_HOME=$PWD/../cache1 peg-hs parse ../g/Sum.hpeg ../g/in.txt; echo "exit=$?"
()
exit=0
```

一方、`module Sum where` と `x = 1` だけを書いた `Sum.hs` のあるディレクトリで実行すると、GHC が生成した `Main.hs` のコンパイルで失敗する。

```console
$ cd stray && XDG_CACHE_HOME=$PWD/../cache2 peg-hs parse ../g/Sum.hpeg ../g/in.txt; echo "exit=$?"
/tmp/claude-501/peg-hs-parse-1589a60ea8437bc7/src/Main.hs:28:68: error: [GHC-76037]
    • Not in scope: ‘G.parse’
    • Note: The module ‘Sum’ does not export ‘parse’.
...（G.nameOfSyntaxKind と G.parseSyntax にも同じ誤り）
exit=1
```

取り違えは、文法のモジュール名に限らない。
`module Pretty where` だけの `Pretty.hs` を置いたディレクトリでは、peg-hs が書く表示用のモジュール `Pretty` が取り違えられ、`[GHC-61689] Module ‘Pretty’ does not export ‘pretty’.` で終了状態 1 になった。

### 取り違えたパーサーがキャッシュに残る

取り違えたモジュールがコンパイルできると、peg-hs はそのパーサーをキャッシュに入れ、別のディレクトリでも使う。
確かめるために、`%syntax` を足した同じ文法を `peg-hs gen` で `Sum.hs` に生成し、`parse` だけを `parse _ = PegPrelude.Right "poisoned"` に書き換えてディレクトリに置いた。
同じ `XDG_CACHE_HOME` で、そのディレクトリと空のディレクトリの順に実行すると、どちらも `"poisoned"` を表示した。

```console
$ cd poison && XDG_CACHE_HOME=$PWD/../cache4 peg-hs parse ../g/Sum.hpeg ../g/in.txt; echo "exit=$?"
"poisoned"
exit=0
$ cd ../empty && XDG_CACHE_HOME=$PWD/../cache4 peg-hs parse ../g/Sum.hpeg ../g/in.txt; echo "exit=$?"
"poisoned"
exit=0
```

つまり、現在のディレクトリにある Haskell のコードが、peg-hs の生成したコードの代わりにコンパイルされて実行され、その結果がほかのディレクトリでの実行にも残る。

### 原因のコード

GHC を呼ぶのは、`packages/peg-cli/app/Command/Parse.hs` の `build` である。
366 行目の引数は `["--make", "-O0", "-v0", "-i" <> srcDir, "-outputdir", work </> "build", "-o", work </> "parser", srcDir </> "Main.hs"] ++ ghcArgs` で、作業ディレクトリの `src` を探索パスに足すが、既定の探索パスを消していない。
`--format json` のときは、AST を計算するために、文法を `PegHsParse.Ast`（文法のモジュール名がそれと同じなら `PegHsParse.Ast2`）という名前のモジュールとしても同じ `src` に書く（`Parse.hs:347`）。
GHC を起動する `readProcessBytes`（`packages/peg-cli/app/ProcessBytes.hs:17-19`）は `proc cmd args` に `cwd` を指定しないので、GHC は peg-hs と同じ現在のディレクトリで動く。

`build` を呼ぶ `compiledParser`（`Parse.hs:300-309`）は、`parse` と `test`（`packages/peg-cli/app/Command/Test.hs:115`）の両方から呼ばれる。
キャッシュの鍵を作る `cacheDir`（`Parse.hs:313-315`）は、文法のテキスト、ライブラリ、`--entry`、`--ghc-arg`、peg-hs と GHC のバージョン、`mainVersion` を含み、現在のディレクトリを含まない。
`mainVersion`（`Parse.hs:381-384`）は今 `"8"` で、そのコメントは「古いメインモジュールで作ったパーサーは作り直す」ためにキャッシュの鍵に入れると説明している。

### GHC の探索パスの振る舞い

GHC 9.14.1 で、探索パスの順と `-i` の効果を直接確かめた。
現在のディレクトリと `src` に、`who` の値だけが違う `module Sum` を置き、`src/Main.hs` から `who` を表示した。

| 引数 | 表示 |
| --- | --- |
| `-i<src>`（今の peg-hs と同じ形） | `cwd` |
| `-i -i<src>` | `src` |

`-i` を引数なしで渡すと既定の探索パスが消え、現在のディレクトリのモジュールは使われない。
同じく、現在のディレクトリの `User/Value.hs` を import する `Main.hs` を `-i -i<src>` でコンパイルすると `[GHC-87110] Could not find module ‘User.Value’.` で失敗し、後ろに `-i.` を足すと成功した。

### 現在のディレクトリのモジュールに頼る使い方

今の peg-hs では、文法の Haskell の断片が import する利用者のモジュールを、`--ghc-arg` なしで現在のディレクトリから読める。
`User/Value.hs` を置いたディレクトリで、`import User.Value` を持つ文法（`S :: V`、`S <- 'a' { V 1 }`）を `--ghc-arg` なしで解析すると、`V 1` を表示して終了状態 0 になった。
ただし、この振る舞いは文書にない。
README（`README.md:773`、`README.ja.md:788`）は「利用者のモジュールを import する場合は `--ghc-arg -isrc` のように探索のパスを渡す」と書き、peg-cli のテスト（`packages/peg-cli/test/Main.hs:981-984`）も `--ghc-arg -i<dir>/lib` を明示している。

## 実装すること

### 探索パスを消してから作業ディレクトリを足す

`build` が GHC に渡す引数で、`"-i" <> srcDir` の前に引数なしの `"-i"` を置く。
これで、GHC は作業ディレクトリの `src`、`--ghc-arg` で渡した探索パス、パッケージだけからモジュールを探す。
GHC を動かすディレクトリは変えない。
そのため、`--ghc-arg -isrc` のような相対のパスは、これまでどおり peg-hs を実行したディレクトリから解決する。
`parse` と `test` は同じ `build` を使うので、この一か所の変更で両方に効く。

### 取り違えたパーサーのキャッシュを使わない

`mainVersion` を `"8"` から `"9"` に上げる。
これで、この ADR より前の peg-hs が作ったパーサーはキャッシュの鍵が合わず、次の実行で作り直される。
取り違えたモジュールでコンパイルされたパーサーがすでに利用者のキャッシュにあっても、使われなくなる。

### 文書を直す

- `docs/specifications.md` と `docs/specifications.ja.md` の `peg-hs parse` の項に、コンパイルのモジュールの探索パスは作業ディレクトリ、`--ghc-arg` の探索パス、パッケージだけで、現在のディレクトリを含まないことを、この ADR へのリンクつきで書く。
- `README.md` と `README.ja.md` の `--ghc-arg -isrc` の項に、現在のディレクトリのモジュールを使うときも `--ghc-arg -i.` を渡すことを書く。
- `peg-hs parse --help` の説明に一文を足し、`packages/peg-cli/test/golden/help-parse.txt` を直す（下の「CLI の呼び出しとヘルプ」）。

## 実装しないこと

- GHC を作業ディレクトリで動かすこと。`--ghc-arg -isrc` の相対のパスの意味が変わるので、採らない。
- キャッシュの鍵に現在のディレクトリや `--ghc-arg` の探索パスの中身を入れること。探索パスを消せば、現在のディレクトリは結果に効かなくなる。`--ghc-arg -isrc` で渡したモジュールを変えてもキャッシュが古いまま使われる問題は、この ADR とは別の問題として残す。
- `--ghc-arg -i` のように、利用者が `--ghc-arg` で探索パスを消す使い方への対処。`ghcArgs` は作業ディレクトリの `-i` の後ろに付くので、作業ディレクトリの `src` も消える。これは今と同じ振る舞いで、変えない。
- `--interpret` の経路。GHC を呼ばないので、この問題は起きない。

## CLI の呼び出しとヘルプ

呼び出しの構文とオプションは変えない。
`peg-hs parse --help` の説明の第一段落で、`Run through cabal exec to use the packages of a project.` の後に次の一文を足す（折り返しは実装時に既存の幅に合わせる）。

```text
Modules in the current directory are not used; pass --ghc-arg -i. to use them.
```

`--ghc-arg` の行は変えない。

```text
  --ghc-arg ARG             pass ARG to ghc, such as -isrc (repeatable)
```

実行例は次のとおりである。

```console
$ ls
G.hpeg  in.txt  Sum.hs  User/
$ peg-hs parse --ghc-arg -i. G.hpeg in.txt
```

この例では、`User/Value.hs` は `-i.` で見つかる。
`Sum.hs` は生成したモジュールと名前が重なるが、探索パスでは作業ディレクトリの `src` が `.` より前にあるので、生成したモジュールが使われる（「GHC の探索パスの振る舞い」の表で、前にあるディレクトリのモジュールが使われたことからの推測で、`-i -i<src> -i.` の形では確かめていない）。
`-i.` を付けないと、`User/Value.hs` は見つからず、GHC の `Could not find module` の誤りで終了状態 1 になる。

## 不変条件

- I1: `peg-hs parse`（GHC の経路）の標準出力、標準エラー出力、終了状態は、現在のディレクトリに生成するモジュールと同じ名前の Haskell のファイルがあってもなくても同じである。
- I2: `--ghc-arg` で探索パスを渡さないとき、現在のディレクトリの Haskell のファイルはコンパイルされない。
- I3: `--ghc-arg -i<相対パス>` の相対パスは、peg-hs を実行したディレクトリから解決する。
- I4: この ADR より前の `mainVersion` で作ったキャッシュのパーサーは使われず、コンパイルし直される。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空のディレクトリで `Sum.hpeg` を解析 | `()`、終了状態 0 | I1 |
| `module Sum where` だけの `Sum.hs` があるディレクトリで `Sum.hpeg` を解析 | 空のディレクトリと同じ出力と終了状態 | I1, I2 |
| `module Pretty where` だけの `Pretty.hs` があるディレクトリ | 空のディレクトリと同じ出力と終了状態 | I1, I2 |
| `parse` を書き換えた、コンパイルできる `Sum.hs` があるディレクトリ | `"poisoned"` ではなく `()` | I1, I2 |
| `PegHsParse/Ast.hs` があるディレクトリで `--format json` | 空のディレクトリと同じ JSON | I1, I2 |
| `User/Value.hs` を import する文法を `--ghc-arg` なしで解析 | GHC の `Could not find module`、終了状態 1 | I2 |
| 同じ文法を `--ghc-arg -i.` で解析 | `V 1`、終了状態 0 | I3 |
| 同じ文法を `--ghc-arg -ilib`（`lib/User/Value.hs`）で解析 | `V 1`、終了状態 0 | I3 |
| `mainVersion` が `"8"` のキャッシュがある | コンパイルし直す（GHC の `--make` の呼び出しが 1 回増える） | I4 |

## 受けいれ条件

- A1: `cabal test peg-cli` の既存のテストが、`help-parse.txt` の更新を除いて変更なしで通る。
- A2: 「調査した事項」の三つの再現（`Sum.hs`、`Pretty.hs`、書き換えた `Sum.hs`）を、実装したバイナリで空の `XDG_CACHE_HOME` から実行し、すべて空のディレクトリと同じ `()` と終了状態 0 になる。

## テスト設計

テストは `packages/peg-cli/test/Main.hs` の `parse` のテスト群に足し、既存の `treeWith` と `parseIn` で各テストに専用のディレクトリを作る（[ADR 0039](https://github.com/tett23/peg-hs/blob/main/docs/adr/0039-faster-ci.md) の並列実行の決まり）。

- `ADR 0157 I1, I2: a Sum.hs in the current directory does not replace the generated module`: `Sum.hs`（`module Sum where`）と `Sum.hpeg` を置いたディレクトリで解析し、空のディレクトリと同じ `(ExitSuccess, "()\n", "")` になることを確かめる。
- `ADR 0157 I1, I2: a Pretty.hs in the current directory does not replace the printer`: `Pretty.hs` で同じことを確かめる。
- `ADR 0157 I1, I2: a compilable module in the current directory is not compiled or cached`: `parse` を書き換えた `Sum.hs` を置いたディレクトリで解析した後、同じキャッシュで空のディレクトリでも解析し、どちらも `()` になることを確かめる。
- `ADR 0157 I1, I2: a PegHsParse/Ast.hs in the current directory does not change the JSON`: `--format json` で、空のディレクトリと同じ 1 行になることを確かめる。
- `ADR 0157 I2: a user module in the current directory needs --ghc-arg -i.`: `User/Value.hs` を import する文法が、`--ghc-arg` なしでは終了状態 1 で標準エラー出力に `Could not find module` を含み、`--ghc-arg -i.` では `V 1` になることを確かめる。
- `ADR 0157 I3: a relative --ghc-arg -i path is resolved from the current directory`: 既存の `--ghc-arg -i<dir>/lib` のテストと同じ文法を、`--ghc-arg -ilib` の相対パスで解析して `V 1` になることを確かめる。
- `ADR 0157 I4: a parser cached with mainVersion 8 is built again`: 既存の「a second parse with the same grammar does not compile」と同じく GHC の呼び出しの記録を数え、`mainVersion` を上げた後の初回の解析で `--make` が 1 回呼ばれることを確かめる。古い鍵のディレクトリを作る方法がテストから取れないときは、`cacheDir` に `mainVersion` が入ることを単体で確かめる。
- A2 は、実装したバイナリを `~/.local/bin` に置き、「調査した事項」の三つのコマンドを手で実行して確かめる。

## トレードオフ

この変更は、`--ghc-arg` なしで現在のディレクトリの利用者のモジュールを import していた使い方を壊す。
その使い方は文書になく、README は `--ghc-arg -isrc` を渡す使い方だけを書いている。
壊れた使い方は、`--ghc-arg -i.` を足せば元に戻る。
GHC の誤りは `Could not find module` で、ヘルプの一文と合わせれば直し方が分かる。

現在のディレクトリを探索パスに残したまま、作業ディレクトリを先に探す案（`-i -i<src> -i.`）も考えた。
この案は生成したモジュールの取り違えを防ぎ、利用者のモジュールの暗黙の import も残す。
しかし、キャッシュの鍵は現在のディレクトリを含まないので、結果が最初に実行したディレクトリのファイルで決まり、ほかのディレクトリでも残るという問題は消えない。
現在のディレクトリを鍵に入れると、同じ文法でもディレクトリごとにコンパイルし直すことになり、キャッシュの目的に反する。
そのため、現在のディレクトリを探索パスから外し、使うときは `--ghc-arg` で明示させる。

`mainVersion` を上げると、すべての利用者の、すべての文法のパーサーが一度だけコンパイルし直される。
取り違えたパーサーがキャッシュに残っているかどうかを peg-hs は見分けられないので、この一度の作り直しを受けいれる。

## 参考文献

- GHC 9.14.1 User's Guide, 5.8.3 "The search path"（ghcup が入れた `~/.ghcup/ghc/9.14.1/share/doc/ghc-9.14.1/html/users_guide/separate_compilation.html` で読んだ）。既定の探索パスは "." だけであること、`-i⟨dir⟩` は探索パスの後ろに足すこと、引数なしの `-i` は探索パスを空に戻すことを書いている。Web の版: https://downloads.haskell.org/ghc/9.14.1/docs/users_guide/separate_compilation.html#search-path （Web の版は取得していない）
- [ADR 0036](https://github.com/tett23/peg-hs/blob/main/docs/adr/0036-parse-command.md)、[ADR 0077](https://github.com/tett23/peg-hs/blob/main/docs/adr/0077-fixes-of-the-security-audit.md)、[ADR 0091](https://github.com/tett23/peg-hs/blob/main/docs/adr/0091-grammar-test-command.md)
- `packages/peg-cli/app/Command/Parse.hs`、`packages/peg-cli/app/ProcessBytes.hs`、`packages/peg-cli/app/Command/Test.hs`、`packages/peg-cli/test/Main.hs`
