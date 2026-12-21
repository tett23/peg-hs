# peg-hs

peg-hs は、PEG（Parsing Expression Grammar）で書いた文法から、Haskell のパーサーを生成するツールチェーンである。

[English README](README.md)

## 概要

文法は `.hpeg` ファイルに書く。
各規則には結果の型とセマンティックアクション（規則が成功したときに値を作る Haskell の式）を付ける。
`peg-hs gen` が文法から Haskell のモジュールを生成し、利用者のプログラムはそのモジュールの `parse` を呼んで、自分の AST を直接受け取る。

ほかのパーサー生成器と比べたときの特徴は、次のとおりである。

- **左再帰をそのまま書ける**：`Expr <- Expr '+' Term / Term` のような直接と間接の左再帰を受理する。意味論は bounded left recursion（Medeiros et al. 2014）である（[ADR 0001](docs/adr/0001-bounded-left-recursion.md)）
- **生成したモジュールの依存が小さい**：生成したモジュールが依存するのは実行時のライブラリ peg-runtime だけである。同じ文法からはバイト単位で同じモジュールを生成するので、生成物をリポジトリにコミットできる（[ADR 0002](docs/adr/0002-standalone-code-generator.md)）
- **型の誤りを文法の行で報告する**：アクションの型の誤りは、GHC が `.hpeg` ファイルの行と桁で報告する（[ADR 0014](docs/adr/0014-generated-module-api.md)）
- **文脈に依存する構文を書ける**：意味述語、引数付き規則、読み取り専用の解析環境、桁の参照で、字下げに依存する構文や前方参照を書ける。パックラットのメモ化と左再帰の正しさを保つように設計している（[ADR 0012](docs/adr/0012-context-sensitive-extensions.md)）
- **空白とコメントを失わない構文木**：`%syntax` を書くと、rust-analyzer に倣ったロスレスな構文木も作る。整形や lint のような道具のためである（[ADR 0019](docs/adr/0019-lossless-syntax-tree.md)）
- **構文エラーから回復する**：ラベル付きの失敗（`e ^label` と `%recover`）で、一度の解析で複数の誤りを報告できる。回復するモードは、誤りのノードを含むロスレスな構文木を必ず返す。言語サーバーのためである（[ADR 0021](docs/adr/0021-error-recovery.md)）

実在する言語の文法で、適合性を確かめている。

- **JSON**（[JSONTestSuite](https://github.com/nst/JSONTestSuite)）：受理すべき 95 件と拒否すべき 188 件のすべてに合格する
- **CommonMark 0.31.2**：仕様の例 652 件すべてに適合する
- **Lua 5.5**（Lua 5.5.1 の公式のテストスイート）：マニュアルの構文を間接の左再帰のまま書いた文法で、34 ファイルすべてを受理する。優先順位、結合性、拒否は、参照実装から作った正解と一致する
- **TOML 1.1.0**（[toml-test](https://github.com/toml-lang/toml-test) v2.2.0）：受理すべき 214 件のすべてで期待する JSON と一致し、拒否すべき 467 件をすべて拒否する。回復するモードでは、全件でロスレスな構文木を返す
- **Rust、Scala 3、F#、Koka、Idris 2、OCaml 5**（各言語の公式のコンパイラのテストのソース）：文法のインタプリタが評価できる述語だけで文法を書き、インタプリタで検証する。libpeghs と `peg-hs.wasm` が CLI と同じ結果を返すためである。受理すべき入力と拒否すべき入力は各言語の参照実装で決め、数は `docs/conformance/` に記録する（[ADR 0114](docs/adr/0114-conformance-of-six-languages-with-the-interpreter.md)）

**状態**：リリース候補（最新は v0.1.0-rc9）を、GitHub の [Releases](https://github.com/tett23/peg-hs/releases) で配布している。
Hackage にはまだ上げていない（[ADR 0044](docs/adr/0044-release-v0-1-0.md)）。

## 導入

### 実行ファイル

GitHub の [Releases](https://github.com/tett23/peg-hs/releases) に、Linux（x86-64）と macOS（arm64）の `peg-hs` を置いている。
アーカイブを展開し、`peg-hs` を `PATH` の通ったディレクトリに置く。
アーカイブが壊れていないことは、同じ Release の `SHA256SUMS` で確かめられる。
アーカイブには、エディタの文法も `editors/` に入っている（[エディタ](#エディタ)）。

```sh
tar xzf peg-hs-0.1.0-rc9-x86_64-linux.tar.gz
install peg-hs-0.1.0-rc9-x86_64-linux/peg-hs ~/.local/bin/
peg-hs --version
```

### ソースから

ほかの環境では、ソースからビルドする。
GHC 9.10、9.12、9.14 のどれかと、cabal-install が要る（[ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)）。

```sh
git clone https://github.com/tett23/peg-hs.git
cd peg-hs
cabal install exe:peg-hs --installdir="$HOME/.local/bin" --install-method=copy --overwrite-policy=always
```

peg-hs 自身が使う型付きパーサーと構文木パーサーは、それぞれ
[`Peg.hpeg`](packages/peg-grammar/grammar/Peg.hpeg) と
[`PegSyntax.hpeg`](packages/peg-grammar/grammar/PegSyntax.hpeg) から生成する。
二つの文法は共通の規則を [`PegRules.hpeg`](packages/peg-grammar/grammar/PegRules.hpeg) から取り込む。

## 最初の文法

足し算と掛け算と括弧の式を読む文法を例に、生成して使うまでを示す。
次の文法を `grammar/Calc.hpeg` に置く。

<!-- readme-example: grammar/Calc.hpeg -->
```hpeg
%module Calc.Parser
%{
import qualified Data.Text as T

data Expr = Num Int | Add Expr Expr | Mul Expr Expr
  deriving (Show)
}%

# 足し算は掛け算より弱く、どちらも左に結合する。左再帰でそのまま書ける。
Expr :: Expr
Expr <- l:Expr '+' Sp r:Term { Add l r }
     / Term

Term :: Expr
Term <- l:Term '*' Sp r:Atom { Mul l r }
     / Atom

Atom :: Expr
Atom <- d:$[0-9]+ Sp { Num (read (T.unpack d)) }
     / '(' Sp Expr ')' Sp

Sp <- ' '*
```

`%module` は生成するモジュールの名前である。
`%{` と `}%` の間（verbatim ブロック）には、生成したモジュールにそのまま入る Haskell を書く。
`Expr :: Expr` は規則 `Expr` の結果の型で、`Expr <- ...` が規則の定義である。
`Sp` のように型注釈がなく値を持たない規則の型は `()` である。引数付き規則と雛形には型注釈が要る（[ADR 0066](docs/adr/0066-omit-unit-type-annotations.md)）。
`l:Expr` は結果に名前を付け（束縛）、`{ Add l r }` はアクションである。
規則の引数名と束縛名には、`case` などの Haskell の予約語を使えない。`RecursiveDo` の `mdo` など、言語拡張で予約される名前は `%language` に従って検査する。引数名の `_` はワイルドカードとして使え、メモ化するときはその成分のキーを `()` にする（[ADR 0097](docs/adr/0097-verify-hpeg-and-generated-haskell-in-lean.md)）。

`%nomemo-repeat Rule 1` で、規則内の繰り返しを番号で選んでメモ化の対象から外せる（[ADR 0129](docs/adr/0129-selectively-disable-repetition-memoisation.md)）。
`$[0-9]+` は、読んだ範囲の文字列（`Text`）を値にする。
記法の詳しい解説は [docs/syntax.md](docs/syntax.md) にある。

`peg-hs gen` でモジュールを生成する。

```sh
peg-hs gen grammar/Calc.hpeg -o src/Calc/Parser.hs
```

生成したモジュールは、渡したパスを記録する。
先頭のコメントと、GHC の誤りを文法の行に向ける `LINE` プラグマである。
パスは、モジュールをコンパイルするパッケージのディレクトリからの相対パスで渡す。
cabal はそのディレクトリで GHC を動かすので、エディタが誤りの位置から文法を開ける。
また、どの機械で生成しても同じモジュールになる（[ADR 0046](docs/adr/0046-docs-cli-and-ci-before-v0-1-0.md)）。

文法を確かめるだけなら、生成したモジュールをプロジェクトに組み込む前に `peg-hs parse` で入力を解析できる。

```sh
echo -n '1 + 2 * (3 + 4)' > input.txt
peg-hs parse grammar/Calc.hpeg input.txt
```

```text
Add (Num 1) (Mul (Num 2) (Add (Num 3) (Num 4)))
```

### 型を生成する書き方、構文木を使う書き方、型付きの値を返す書き方

文法の書き方は三つある。
`%syntax` のない文法では、一つめと三つめを規則ごとに混ぜられる。
上の文法は型付きの値を返す書き方で、規則に型注釈とアクションを書く。

型注釈もアクションも書かなければ、peg-hs が文法から値の型を決める（[ADR 0075](docs/adr/0075-generated-types-for-rules-without-actions.md)）。

```hpeg
%module Calc.Generated

Expr <- Expr '+' Sp Term @Add
     / Term

Term <- Term '*' Sp Atom @Mul
     / Atom

Atom <- Num
     / '(' Sp Expr ')' Sp

Num <- $[0-9]+ Sp

Sp <- ' '*
```

`Sp` のように、どの選択肢も `()` 以外の値を持たない規則の型は `()` である。
どの選択肢も値をちょうど一つ持ち、型がすべて同じ規則は、その型を持つ。`Num` は `$[0-9]+` の `Text` を返す。
それ以外の規則には、選択肢ごとに構築子を持つ型を生成する。既定で `deriving (Eq, Show)` を付け、`%deriving` で変えられる。
`Expr` と `Term` は値が二つの選択肢と一つの選択肢を持ち、`Atom` の値は `Text` と `Expr` で型が違う。
`@Add` は選択肢の構築子の名前である。書かなければ、型の名前に選択肢の番号を付けた名前（`Expr2`）になる。
生成モジュールは、次の型を宣言して公開する。

```haskell
data Expr = Add Expr Term | Expr2 Term
  deriving (Eq, Show)

data Term = Mul Term Atom | Term2 Atom
  deriving (Eq, Show)

data Atom = Atom1 Text | Atom2 Expr
  deriving (Eq, Show)
```

二つめは、`%syntax` を付けて型注釈もアクションも書かず、`parseSyntax` が返すロスレスな構文木から結果を読む書き方である（[ADR 0068](docs/adr/0068-untyped-rules-in-syntax-grammars.md)）。

```hpeg
%module Calc.Syntax
%syntax
%token Num

Expr <- Expr '+' Sp Term
     / Term

Term <- Term '*' Sp Atom
     / Atom

Atom <- Num Sp
     / '(' Sp Expr ')' Sp

Num <- $[0-9]+

Sp <- ' '*
```

`%syntax` の文法では、型注釈のない規則の、アクションを省略した選択肢の値は、要素の値（キャプチャ `$[0-9]+` の `Text` など）によらず `()` になる。
型付きの値が要る規則にだけ、型注釈とアクションを書けばよい。

三つの書き方は速さが違う。
80 万文字の JSON の文書では、`%syntax` のない型付きの文法に比べて、型を生成する書き方は、生成した値を別の型に写さない場合で、時間が約 0.97 倍、最大の常駐メモリが約 1.18 倍だった（[docs/benchmarks/2026-11-06-json-generated-types.md](docs/benchmarks/2026-11-06-json-generated-types.md)）。
同じ計測で、構文木を使う書き方は、時間とメモリがどちらも約 1.2 倍だった（[docs/benchmarks/2026-11-06-json-generated-types.md](docs/benchmarks/2026-11-06-json-generated-types.md)）。前の計測では、時間が約 1.6 倍、メモリが約 1.1 倍だった（[docs/benchmarks/2026-11-06-json-untyped-syntax.md](docs/benchmarks/2026-11-06-json-untyped-syntax.md)）。
速さが要るときは、型注釈とアクションを書き、`%syntax` を付けない。
`%syntax` のない文法では、時間のかかる規則だけを書き直せる。

## 生成したモジュールを使う

生成したモジュールは、開始規則の入口 `parse :: Text -> Either ParseError a` を公開する。
`a` は開始規則（最初に定義した規則、または `%start` で指定した規則）の型である。
解析に失敗すると、最も遠くまで読めた位置と、そこで期待した字句の集合を `ParseError` で返す。
`Peg.Runtime` の `renderParseError` は、それを `1:4: expected ' ', '(' or [0-9]` のような一行にする。
文法は、`%expect` で規則に表示名を、`%message` でラベルに文言を付けられる（[docs/syntax.md](docs/syntax.md#規則の表示名とラベルの文言)）。
表示名を持つ規則の始まりで失敗すると、規則の終端の代わりに表示名が並ぶ（`1:3: expected expression`）。
文言を持つラベルで失敗すると、文言が表示され（`1:5: missing ')'`）、文言は `parseErrorMessage` にも入る。
ラベルを含む文法の回復する入口は `SyntaxError` の列を返し、`renderSyntaxError` はそれを同じ形の一行にする。

次のプログラムは、標準入力の一行を解析して、AST か誤りを表示する。

<!-- readme-example: src/Main.hs -->
```haskell
module Main (main) where

import Calc.Parser (parse)
import qualified Data.Text.IO as TIO
import Peg.Runtime (renderParseError)

main :: IO ()
main = do
  input <- TIO.getLine
  case parse input of
    Right expr -> print expr
    Left err -> TIO.putStrLn (renderParseError err)
```

利用者のパッケージの `.cabal` には、peg-runtime と text を `build-depends` に加える。
生成したモジュールの先頭のコメントに、要る peg-runtime の版の範囲が書いてある（`-- It needs peg-runtime >=0.1 && <0.2.`）。

```cabal
executable calc
  main-is:          Main.hs
  hs-source-dirs:   src
  other-modules:    Calc.Parser
  build-depends:
    , base
    , peg-runtime  >=0.1 && <0.2
    , text
  default-language: GHC2021
```

peg-runtime はまだ Hackage にない。
それまでは、`cabal.project` で GitHub のリポジトリを指す。
`tag` には、使う peg-hs のリリースのタグを書く。

```cabal
packages: .

source-repository-package
  type:     git
  location: https://github.com/tett23/peg-hs
  tag:      v0.1.0-rc9
  subdir:   packages/peg-runtime
```

文法を変えたら、`peg-hs gen` で生成し直し、生成したモジュールもコミットする。
生成したモジュールは文法から決まるので、CI で生成し直して差分がないことを確かめると、生成し忘れを防げる。

このほか、生成したモジュールは次のものを公開する。

- `%entry` で指定した規則の入口（`parseExpr` など）
- `%syntax` を書いた文法では、ロスレスな構文木を返す `parseSyntax`（[ADR 0019](docs/adr/0019-lossless-syntax-tree.md)）
- `%recover` を書いた文法では、誤りから回復して複数の誤りを返す `parseRecover`。`%syntax` も書くと、誤りのノードを含む構文木を返す `parseSyntaxRecover` も公開する（[ADR 0021](docs/adr/0021-error-recovery.md)）
- `%env` を書いた文法では、どの入口も最初の引数に解析環境の値を取る（[ADR 0012](docs/adr/0012-context-sensitive-extensions.md)）

構文木の走査で種類、子のラベル、トークンのテキストだけを使う場合は、`Peg.Runtime.Syntax.syntaxGreen` で green tree を取得する。
取得は定数時間で、走査時に位置と親を持つビューの組み立てを省ける。 [ADR 0134](docs/adr/0134-expose-the-green-syntax-tree.md)

詳しい一覧は、Hackage の文書（peg-codegen の `Peg.Codegen` と peg-runtime の `Peg.Runtime`）にある。
入口と `%syntax` の名前は、`gen --export` でプログラムが使うものだけに狭められる（[ADR 0061](docs/adr/0061-select-generated-exports.md)）。

入口は `Text` を受け取る。
ファイルを解析するときは、バイト列で読み、`Peg.Runtime` の `decodeInput` で `Text` に直す（[ADR 0093](docs/adr/0093-utf8-bytestring-input.md)）。
`decodeInput` は先頭のバイト順マークを除き、UTF-8 として正しくないバイトがあれば、その最初の位置を `Utf8Error` で返す。
`renderUtf8Error` は、それを `2:2: invalid UTF-8` のような一行にする。
`Data.Text.IO` と違い、ロケールの文字コードによらない。

```haskell
import Calc.Parser (parse)
import qualified Data.ByteString as BS
import qualified Data.Text.IO as TIO
import Peg.Runtime (decodeInput, renderParseError, renderUtf8Error)

parseFile :: FilePath -> IO ()
parseFile path = do
  bytes <- BS.readFile path
  case decodeInput bytes of
    Left err -> TIO.putStrLn (renderUtf8Error err)
    Right input -> case parse input of
      Right expr -> print expr
      Left err -> TIO.putStrLn (renderParseError err)
```

このときは、bytestring も `build-depends` に加える。

## 文法の間で規則を共有する

文法は、**ライブラリ**の規則を取り込める。
ライブラリは、`%library` を書き、コメントと規則だけを持つ `.hpeg` ファイルである（[ADR 0092](docs/adr/0092-import-rules-from-other-grammars.md)）。

```hpeg
# grammar/lex/Ident.hpeg
%library

Ident :: Text
Ident <- $[a-zA-Z_]+ Sp

Sp <- [ \t]*
```

```hpeg
# grammar/Calc.hpeg
%module Calc.Parser
%import lex/Ident.hpeg

%{
import Data.Text (Text)
}%

Assign :: (Text, Text)
Assign <- n:Ident '=' Sp v:Ident { (n, v) }
```

`%import` のパスは文法のディレクトリからの相対パスで、`..` を含まず、どの部分もシンボリックリンクであってはならない。
文法とライブラリの規則は一つの名前の集まりになり、ライブラリの規則が呼べるのは同じライブラリの規則だけである。
生成するモジュールについての決定は文法だけが下す。
ライブラリは `%library` のほかに指示と verbatim ブロックを持てず、ライブラリの Haskell は文法のモジュールの中で解決される。
取り込みは一段だけで、ライブラリは取り込みを書けない。
`gen`、`parse`、`test`、`lint`、`label`、言語サーバー、peg-hooks、WebAssembly がライブラリを読み、ライブラリの中の誤りは `grammar/lex/Ident.hpeg:行:桁: error: ...` の形でライブラリの位置に報告する。
文言の中で別のファイルの位置を指すときは、そのファイル名も付ける。
決まりは [docs/syntax.md](docs/syntax.md#ほかのファイルの規則を取り込む) にある。

## ビルドの中でモジュールを生成する

`peg-hs gen` で生成してコミットする代わりに、cabal のパッケージのビルドの中でモジュールを生成することもできる（[ADR 0085](docs/adr/0085-generate-modules-in-the-build-with-setup-hooks.md)）。
パッケージ peg-hooks を使う。
ビルドに `peg-hs` コマンドは要らない。
二つの使い方は、リポジトリに何を置くかが違う。

- **生成したモジュールをコミットする**：リポジトリに生成したモジュールを置くので、その差分をレビューできる。どのビルドの道具でもビルドでき、`peg-hs` は生成し直すときにだけ要る。
- **ビルドの中で生成する**：リポジトリには文法だけを置き、文法を変えるとビルドがモジュールを生成し直す。Cabal 3.14 からの `build-type: Hooks` が要る。

パッケージの `.cabal` では、`build-type: Hooks` にして、`custom-setup` に peg-hooks を書く。
生成するモジュールは、`other-modules` か `exposed-modules` に加えて、`autogen-modules` にも書く。

```cabal
cabal-version:      3.14
name:               calc
version:            0.1.0.0
build-type:         Hooks
extra-source-files: grammar/Calc.hpeg

custom-setup
  setup-depends:
    , base
    , Cabal-hooks  >=3.14 && <3.17
    , peg-hooks    >=0.1  && <0.2

executable calc
  main-is:          Main.hs
  hs-source-dirs:   src
  other-modules:    Calc.Parser
  autogen-modules:  Calc.Parser
  build-depends:
    , base
    , peg-runtime  >=0.1 && <0.2
    , text
  default-language: GHC2021
```

`.cabal` と同じディレクトリの `SetupHooks.hs` に、文法とモジュールの名前の組を書く。
モジュールの名前は、文法の `%module` と同じでなければならない。
違うと、`%module` の位置の誤りでビルドが止まる。
ほかのフックも使うときは、`<>` でつなぐ。

```haskell
module SetupHooks (setupHooks) where

import Distribution.Simple.SetupHooks (SetupHooks)
import Peg.Hooks (Grammar (..), pegSetupHooks)

setupHooks :: SetupHooks
setupHooks = pegSetupHooks [Grammar "grammar/Calc.hpeg" "Calc.Parser"]
```

`build-type: Hooks` では cabal が自分の setup スクリプトを作るが、`cabal check` は `Setup.hs` を求める。
cabal が作るのと同じものを置く。

```haskell
module Main (main) where

import Distribution.Simple (defaultMainWithSetupHooks)
import SetupHooks (setupHooks)

main :: IO ()
main = defaultMainWithSetupHooks setupHooks
```

`cabal.project` では、peg-runtime に加えて、peg-hooks と、peg-hooks が依存する peg-codegen と peg-grammar も指す。
peg-hooks は v0.1.0-rc7 以降のリリースに入っている。

```cabal
packages: .

source-repository-package
  type:     git
  location: https://github.com/tett23/peg-hs
  tag:      v0.1.0-rc9
  subdir:   packages/peg-runtime packages/peg-grammar packages/peg-codegen packages/peg-hooks
```

各コンポーネントをビルドする前に、peg-hooks の規則が文法を読み、`peg-hs gen` と同じ検査をして、コンポーネントの autogen のディレクトリにモジュールを書く。
文法に誤りがあると、`grammar/Calc.hpeg:20:28: error: ...` の形で誤りを出してビルドが止まる。
アクションの型の誤りは、GHC が文法の行で報告する。
ラベルの警告は表示するが、ビルドは止めない。
`--Werror` や `--export` に当たるものはない。

文法と、文法が取り込むライブラリは `extra-source-files` に書かなければならない。
書かないと、cabal は文法の変更を見ず、古いモジュールのままビルドする。
最初のビルドは数分長くかかる。
GHC 9.10 に付属する Cabal は 3.12 なので、cabal が setup スクリプトのために Cabal をビルドするからである。
[examples/hooks](examples/hooks) は、この形でパーサーを生成するパッケージで、CI がビルドしている。

## C と Rust から文法を使う

`peg-hs ffi` は、文法の C のライブラリの Haskell のソースを書く（[ADR 0111](docs/adr/0111-c-library-of-a-grammar-for-ffi.md)）。
C や Rust のプログラムは、プロセスを起動せずに、関数呼び出しでその文法の解析を使える。
ライブラリが返すのは、`peg-hs parse --format cbor` が書くバイト列、つまり CST、AST、構文の誤りを一つにした CBOR のデータ項目である。
文法はライブラリを作るときに決まり、ライブラリは実行時に文法を読まない。

```sh
peg-hs ffi --prefix calc grammar/Calc.hpeg -o calc-ffi
```

このコマンドは、文法を `peg-hs gen` と同じく検査して生成し、ディレクトリに次のファイルを書く。`ghc` は動かさない。

- `calc-ffi/src/Calc/Parser.hs`（`%module` のパス）と `calc-ffi/src/PegHsFfi/Ast.hs`：`peg-hs parse` が `--format cbor` のためにコンパイルするモジュール。`PegHsFfi/Ast.hs` は、AST を文法から決められるとき、つまり `%syntax` が無く、開始規則に型注釈もアクションも無いときだけ書く。
- `calc-ffi/src/PegHsFfi/Export.hs`：C の入口を `foreign export` で出すモジュール。
- `calc-ffi/src/Peg/Runtime.hs` と `calc-ffi/src/Peg/Runtime/` の下のファイル：peg-runtime のソース。
- `calc-ffi/calc.h`：C のヘッダー。`HsFFI.h` を読み込まないので、C のプログラムに GHC の include のディレクトリは要らない。

ディレクトリが無ければ作る。すでにあるファイルは上書きし、ほかのファイルには触れない。
誤りのときは、ディレクトリを作らず、何も書かない。
`--prefix` は C の関数とヘッダーの名前の頭で、`[a-z_][a-z0-9_]*` の名前を取る。
省くと、`%module` の名前を小文字にし、`.` を `_` に変えたもの（`Calc.Parser` なら `calc_parser`）を使う。それがこの形に合わないときは、`--prefix` を渡す。
`%env` を持つ文法は扱わない。文法の `%module` は、`PegHsFfi`、`Peg.Runtime`、その下の名前であってはならない。
文法が読む自分のモジュールにも、`PegHsFfi` で始まる名前を付けない。`peg-hs ffi` はそれを調べない。

ヘッダーは、GHC のランタイムの `hs_init` と `hs_exit` のほかに、二つの関数を宣言する。
`calc_parse_cbor(input, len, &out, &out_len, &error_offset)` は、`len` バイトを開始規則で解析し、次の四つのどれかの値を返す。

| 値 | 意味 |
|---|---|
| 0 | `*out` は `*out_len` バイトの CBOR で、`peg-hs parse --format cbor` が書くものと同じである。`calc_free` で解放する。構文の誤りがあっても 0 を返し、誤りは CBOR の `errors` にある。 |
| 1 | 入力が UTF-8 でない。`*error_offset` は、最初の不正なバイトの位置である。 |
| 2 | 引数が誤っている。`input` が NULL で `len` が 0 より大きいか、`out`、`out_len`、`error_offset` のどれかが NULL である。 |
| 3 | 解析で Haskell の例外が起きた。 |

値が 0 でないときは、`*out` は NULL、`*out_len` は 0 である。
`input` は写すので、呼び出しの後に解放してよい。
`*error_offset` は、先頭のバイト順マークの後から 0 で数える。`peg-hs parse` が UTF-8 でない入力の誤りで示す位置は、1 から数え、バイト順マークも数えるので、数え方が違う。
`calc_free(NULL)` は何もしない。

最初の呼び出しの前に `hs_init(NULL, NULL)` を一度、最後の呼び出しの後に `hs_exit()` を一度呼び、ライブラリは一つのスレッドから呼ぶ。
ライブラリは 64 ビットの環境のためのもので、一つのプロセスには一つの文法のライブラリだけをリンクする。どのライブラリも GHC のランタイム、peg-runtime、`PegHsFfi` のモジュールを持ち、シンボルがぶつかるからである。

静的ライブラリは GHC 9.10 で作る。
文法の Haskell が自分のモジュールやパッケージを読むときは、その `-i` とパッケージをコマンドに足す。

```sh
ghc-9.10.3 -staticlib -O1 -icalc-ffi/src -outputdir calc-ffi/build -o libcalc.a calc-ffi/src/PegHsFfi/Export.hs
```

Rust のクレートは、`build.rs` でライブラリを作ってリンクする。
静的ライブラリは GHC のランタイムを含むが、ランタイムが使うライブラリはプログラムの側でリンクする。macOS では `iconv` と `ffi`、Linux では `gmp`、`m`、`rt`、`dl`、`pthread` である。
Linux では、GHC のコードが位置独立でないので、実行ファイルを `-no-pie` でリンクする。

```rust
// build.rs
use std::{env, path::PathBuf, process::Command};

fn main() {
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let lib = out.join("calc-ffi");
    let ok = Command::new("peg-hs")
        .args(["ffi", "--prefix", "calc", "grammar/Calc.hpeg", "-o"]).arg(&lib)
        .status().unwrap().success()
        && Command::new("ghc-9.10.3")
            .args(["-staticlib", "-O1"])
            .arg(format!("-i{}", lib.join("src").display()))
            .arg("-outputdir").arg(out.join("build"))
            .arg("-o").arg(out.join("libcalc.a"))
            .arg(lib.join("src/PegHsFfi/Export.hs"))
            .status().unwrap().success();
    assert!(ok, "building the library of the grammar failed");
    println!("cargo:rerun-if-changed=grammar/Calc.hpeg");
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=calc");
    let libraries: &[&str] = match env::var("CARGO_CFG_TARGET_OS").unwrap().as_str() {
        "macos" => &["iconv", "ffi"],
        _ => {
            println!("cargo:rustc-link-arg=-no-pie");
            &["gmp", "m", "rt", "dl", "pthread"]
        }
    };
    for l in libraries {
        println!("cargo:rustc-link-lib=dylib={l}");
    }
}
```

Rust のプログラムは、ヘッダーの関数を `extern "C"` のブロックで宣言し、CBOR は好きなクレートで読む。
[examples/ffi-rust](examples/ffi-rust) はそのようなクレートである。その `build.rs` は、`peg-hs` を変数 `PEG_HS` から、`ghc` を `GHC` から取ることもできる。`test.sh` は、それが `peg-hs parse --format cbor` と同じ CBOR を書くことを確かめる。

```sh
PEG_HS=$(cabal list-bin exe:peg-hs) examples/ffi-rust/test.sh
```

文法を変えて `PegHsFfi/Ast.hs` を書かなくなっても、前の実行で書いたファイルはディレクトリに残る。
`src` の下のファイルを全部コンパイルするビルドでは、自分で消す。上のコマンドは、`Export.hs` が読むモジュールだけをコンパイルする。

AST は `peg-hs parse --format json` のものと同じで、型注釈とアクションのない規則の値を持ち、Haskell を評価しないと決まらない値は `null` になる。

## ほかの言語から文法のインタプリタを使う

libpeghs は、文法のインタプリタを C のライブラリにしたもので、C の関数を呼べる言語のプログラムから使える（[ADR 0113](docs/adr/0113-c-library-of-the-grammar-interpreter.md)）。
プログラムは、実行時に `.hpeg` の文法のソースを渡し、入力ごとに CST、AST、構文の誤りを受け取る。
受け取る値は、`peg-hs parse --interpret --ignore-predicates --format json` か `cbor` が書く JSON か CBOR である。
文法を変えてもプログラムを作り直さなくてよく、一つのプロセスにいくつでも文法を読み込め、一つの文法で複数のスレッドが同時に解析できる。
プログラムは GHC を要らない。アーカイブは GHC の RTS を同梱し、ライブラリは最初の呼び出しでそれを起動する。

GitHub の Releases に、`libpeghs-<版>-x86_64-linux.tar.gz` と `libpeghs-<版>-aarch64-macos.tar.gz` がある。
中身は、ヘッダー `include/peghs.h`、静的ライブラリ `lib/libpeghs.a`、`lib/shared/` の動的ライブラリとそれが読み込むライブラリ、リンクのしかたを書いた `README.md` である。
チェックアウトからは、`scripts/build-peghs.sh DIR` で同じディレクトリを作れる。

```c
int peghs_grammar_load(const uint8_t *request, size_t len, peghs_grammar **grammar,
                       uint8_t **diagnostics, size_t *diagnostics_len);
void peghs_grammar_free(peghs_grammar *grammar);
int peghs_parse(const peghs_grammar *grammar, const uint8_t *input, size_t len,
                int format, uint8_t **out, size_t *out_len); /* PEGHS_JSON, PEGHS_CBOR, PEGHS_JSON_CST or PEGHS_CBOR_CST */
void peghs_free(uint8_t *bytes);
const char *peghs_version(void);
```

- `peghs_grammar_load` は、`peg-hs.wasm` の `parse` の要求（[WebAssembly](#webassembly)）と同じ形の要求 `{"grammar": "...", "entry": null, "imports": {}}` を受け取る。文法を読めれば 0 と文法と警告の JSON の配列を、文法に誤りがあれば 1 と誤りの JSON の配列を、要求がその形のオブジェクトでなければ 2 と `{"error": "..."}` を返す。
- インタプリタが評価できない意味述語は Haskell の式なので、無視する。無視した述語は成功し、一つずつ警告 `the predicate &{ e } is ignored` を出す。予約語と名前を述語で分ける文法のように、述語に頼る文法では、受けいれる入力が増えることも、正しい入力を拒むこともある。
- `peghs_parse` は、構文の誤りが無ければ 0 を、あれば 1 を返す。入力が UTF-8 でなければ 2 を返し、頼んだ形式で `{"error":"invalid UTF-8","offset":o,"line":l,"column":c}` を書く。
- どちらも、引数が不正なら -1 を、Haskell の例外なら -2 を返し、そのときは何も書かない。書いた領域は `peghs_free` で、文法は `peghs_grammar_free` で放す。
- GHC で作ったプログラムや、`peg-hs ffi` のライブラリのように GHC の RTS を含むほかのライブラリと一緒には使わない。Haskell のプログラムは、peg-grammar の `Peg.Grammar.Interpret` を使う。

### C

[examples/peghs-c](examples/peghs-c) は、文法のファイルを読み、入力の JSON を書く。CI は、Linux と macOS で、これを二つのライブラリのそれぞれとリンクする。

```sh
# 静的ライブラリ。Linux では、GHC のコードが位置独立でない。
cc -I libpeghs/include main.c -no-pie libpeghs/lib/libpeghs.a -lgmp -lffi -lm -lrt -ldl -lpthread   # Linux
cc -I libpeghs/include main.c libpeghs/lib/libpeghs.a -liconv -lffi                                # macOS
# 動的ライブラリ。lib/shared/ を丸ごと置く。ライブラリは互いをそこで探す。
cc -I libpeghs/include main.c -L libpeghs/lib/shared -lpeghs -Wl,-rpath,"$PWD/libpeghs/lib/shared"
```

Linux の `libgmp` と `libffi` は、OS のものを使う。

### Rust（未確認）

関数を宣言し、`build.rs` で動的ライブラリをリンクする。

```rust
// build.rs
fn main() {
    let dir = "/opt/libpeghs/lib/shared";
    println!("cargo:rustc-link-search=native={dir}");
    println!("cargo:rustc-link-lib=dylib=peghs");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{dir}");
}
```

```rust
use std::os::raw::c_int;

const PEGHS_JSON: c_int = 0;

#[repr(C)]
pub struct PeghsGrammar {
    _private: [u8; 0],
}

extern "C" {
    fn peghs_grammar_load(request: *const u8, len: usize, grammar: *mut *mut PeghsGrammar,
                          diagnostics: *mut *mut u8, diagnostics_len: *mut usize) -> c_int;
    fn peghs_parse(grammar: *const PeghsGrammar, input: *const u8, len: usize, format: c_int,
                   out: *mut *mut u8, out_len: *mut usize) -> c_int;
    fn peghs_free(bytes: *mut u8);
    fn peghs_grammar_free(grammar: *mut PeghsGrammar);
}

/// The code and the JSON of an input; the grammar comes from peghs_grammar_load.
unsafe fn parse_json(grammar: *const PeghsGrammar, input: &[u8]) -> (c_int, Vec<u8>) {
    let (mut out, mut len) = (std::ptr::null_mut(), 0);
    let code = peghs_parse(grammar, input.as_ptr(), input.len(), PEGHS_JSON, &mut out, &mut len);
    let bytes = if out.is_null() { Vec::new() } else { std::slice::from_raw_parts(out, len).to_vec() };
    peghs_free(out);
    (code, bytes)
}
```

[examples/ffi-rust](examples/ffi-rust) は、`peg-hs ffi` のライブラリを同じようにリンクする。一つのプロセスに両方は置けない。

### JVM（未確認）

Java 22 からは、Foreign Function and Memory API で動的ライブラリを呼べる。Scala と Kotlin も同じ API を使う。次の文は、例外を投げてよいメソッドからの抜粋である。

```java
import java.lang.foreign.*;
import java.lang.invoke.MethodHandle;
import java.nio.file.Path;
import static java.lang.foreign.ValueLayout.*;

var linker = Linker.nativeLinker();
// libpeghs.dylib on macOS.
var lib = SymbolLookup.libraryLookup(Path.of("/opt/libpeghs/lib/shared/libpeghs.so"), Arena.global());
MethodHandle load = linker.downcallHandle(lib.find("peghs_grammar_load").orElseThrow(),
    FunctionDescriptor.of(JAVA_INT, ADDRESS, JAVA_LONG, ADDRESS, ADDRESS, ADDRESS));
MethodHandle free = linker.downcallHandle(lib.find("peghs_free").orElseThrow(),
    FunctionDescriptor.ofVoid(ADDRESS));

try (var arena = Arena.ofConfined()) {
    byte[] request = "{\"grammar\":\"%module M\\nS <- 'a'\\n\"}".getBytes("UTF-8");
    var req = arena.allocate(request.length);
    req.copyFrom(MemorySegment.ofArray(request));
    var grammar = arena.allocate(ADDRESS);
    var diagnostics = arena.allocate(ADDRESS);
    var length = arena.allocate(JAVA_LONG);
    int code = (int) load.invokeExact(req, (long) request.length, grammar, diagnostics, length);
    if (code < 0) throw new IllegalStateException("peghs_grammar_load: " + code);
    var d = diagnostics.get(ADDRESS, 0).reinterpret(length.get(JAVA_LONG, 0));
    String json = new String(d.toArray(JAVA_BYTE), "UTF-8");
    free.invokeExact(diagnostics.get(ADDRESS, 0));
    // peghs_parse and peghs_grammar_free are called in the same way.
}
```

### .NET（未確認）

P/Invoke で動的ライブラリを呼ぶ。`lib/shared/` のファイルをアプリケーションの隣に置くか、`NativeLibrary.SetDllImportResolver` で `peghs` を解決する。
F# は、同じ関数を `[<DllImport("peghs")>]` で宣言する。

```csharp
using System.Runtime.InteropServices;

static class Peghs
{
    const int PEGHS_JSON = 0;

    [DllImport("peghs")]
    public static extern int peghs_grammar_load(byte[] request, nuint len, out IntPtr grammar,
                                                out IntPtr diagnostics, out nuint diagnosticsLen);
    [DllImport("peghs")]
    public static extern int peghs_parse(IntPtr grammar, byte[] input, nuint len, int format,
                                         out IntPtr output, out nuint outputLen);
    [DllImport("peghs")] public static extern void peghs_free(IntPtr bytes);
    [DllImport("peghs")] public static extern void peghs_grammar_free(IntPtr grammar);

    /// The code and the JSON of an input.
    public static (int, byte[]) ParseJson(IntPtr grammar, byte[] input)
    {
        int code = peghs_parse(grammar, input, (nuint)input.Length, PEGHS_JSON, out var output, out var length);
        var bytes = new byte[(int)length];
        if (output != IntPtr.Zero) Marshal.Copy(output, bytes, 0, bytes.Length);
        peghs_free(output);
        return (code, bytes);
    }
}
```

## コマンド

`peg-hs` は、目的ごとのサブコマンドを持つ（[ADR 0037](docs/adr/0037-cli-subcommands.md)）。
オプションと例は `peg-hs help COMMAND` で表示できる。
値を取るオプションは、`--output FILE` と `--output=FILE` のどちらの形でも書ける。
ファイルは、ロケールによらず UTF-8 で読み書きする（[ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)）。

| コマンド | 目的 |
|---|---|
| `peg-hs gen GRAMMAR.hpeg [-o FILE]` | 文法から Haskell のモジュールを生成する |
| `peg-hs fmt [FILE\|DIR...]` | 文法を一つの流儀で整形する |
| `peg-hs lint [FILE\|DIR...]` | 誤りである書き方を警告し、簡潔にできる書き方を知らせる |
| `peg-hs label GRAMMAR.hpeg [--write]` | 安全と示せる位置にラベルを挿入する |
| `peg-hs parse GRAMMAR.hpeg INPUT` | 入力を解析して、AST か構文木を表示する |
| `peg-hs test [GRAMMAR.hpeg\|DIR...] [--accept]` | 文法の入力の例を解析して、期待と比べる |
| `peg-hs lsp` | 言語サーバーを標準入出力で動かす |
| `peg-hs ffi GRAMMAR.hpeg -o DIR [--prefix NAME]` | 文法の C のライブラリのソースを書く（[C と Rust から文法を使う](#c-と-rust-から文法を使う)） |
| `peg-hs highlight GRAMMAR.hpeg --format FORMAT` | TextMate の文法を生成するか、基準のハイライト範囲を表示する |

終了状態は、成功で 0、コマンドの使い方の誤りで 2 である。`-o` の無い `ffi` や、`[a-z_][a-z0-9_]*` に合わない `--prefix` も、使い方の誤りである。
文法の誤り、読み書きできないファイル、`lint` の警告、`fmt --check` で見つかった整形されていないファイル、`gen --Werror` での警告、`test` で通らない例、`ffi` が扱わない文法（`%env` を持つもの、`%module` が `PegHsFfi` か `Peg.Runtime` のもの、既定の prefix が `[a-z_][a-z0-9_]*` に合わないもの）では 1 になる。

### gen

`gen` は文法を検査し、モジュールを書き出す。
出力のパスを省くと、文法のパスの拡張子を `.hs` にしたものになる。

生成器は、正しい入力を拒否するかもしれないラベルを警告する（[ADR 0028](docs/adr/0028-label-safety-check.md)）。
`--Werror` を付けると、警告があればモジュールを書かずに失敗する。
作者が確かめたラベルは、文法に `%safe label` と書くと警告されない。

`--export NAME` を付けると、モジュールは指定した名前と `%export` の名前だけを公開する（[ADR 0061](docs/adr/0061-select-generated-exports.md)）。
`NAME` には、入口（`parse`、`parseExpr`、`parseSyntaxRecover` など）か `%syntax` の名前（`nameOfSyntaxKind`、種類の定数、`(..)` を除いたラッパーの型、`cast…Syntax`、取り出し関数）を書き、何度でも指定できる。
ほかの名前からしか使われない規則などの宣言は出力しない。
`%{ }%` のブロックは常に出力するので、そこから生成器の名前を参照するなら、その名前も `--export` に加える。
宣言を削ると、削った規則のアクションだけが使っていた `%{ }%` の import や関数が使われなくなる。そのときモジュールは、使われない import とトップレベルの束縛の警告を出さない。文法の断片のそれらの誤りは、`--export` を付けずに生成して確かめる（[ADR 0062](docs/adr/0062-warnings-of-pruned-generated-modules.md)）。
生成器が定義しない名前は文法の誤りとし、1 行 1 桁の誤りとして報告する。

```sh
peg-hs gen grammar/Doc.hpeg --export parseSyntaxRecover --export nameOfSyntaxKind -o src/Doc/Parser.hs
```

文法はコードである。
ブロック、アクション、意味述語に書いた Haskell は、生成したモジュールをコンパイルして使うときに利用者の権限で動く。
文法は、その Haskell を信頼できるときにだけ生成する。
埋め込みのブロックの外の値も、生成したモジュールに入る。
`%module` の値、`%export` の項目、文法のファイルと出力のファイルの名前である。
peg-hs はこれらを検査し、Haskell の宣言として読める値を拒む（[ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)）。
`%module` にはモジュール名（`A.B.C`）を書く。
`%export` にはエクスポートの一覧の項目を書く。
受け付けるのは、修飾してもよい名前（`evalExpr`、`Expr`、`M.f`）、型の名前に `(..)` か括弧で囲んだ名前と演算子を続けたもの（`Expr(..)`、`Expr(Add, Mul)`）、括弧で囲んだ演算子（`(+++)`）、これらの前に `type` か `pattern` を付けたもの（`type (:+)`、`pattern P`）、`module` とモジュール名（`module Data.Text`）である。
`--`、`{-`、`where` を含む項目のように、どの形にも当たらない項目は、その項目の位置の誤りになる。
`--strip-labels` で置き換えるモジュール名にも、`Test.NoLabels` のような Haskell のモジュール名を指定する。
改行のような制御文字（U+0000 から U+001F と U+007F）を含むファイル名は 1 行 1 桁の誤りになり、何も書かない。

### fmt

`fmt` は、文法を一つに固定した流儀で整形して上書きする（[ADR 0032](docs/adr/0032-grammar-formatter.md)）。
流儀を選ぶオプションはない。コメントは残る。
`--check` はファイルを書き換えず、整形されていないファイルの名前を表示し、一つでもあれば失敗する。CI での検査に使う。

引数にディレクトリを渡すと、その下の `.hpeg` ファイルを対象にする。
以前の拡張子 `.peg` は、ほかの PEG の道具と重なるので探さない。ファイルを直接渡せば、拡張子によらず扱う（[ADR 0050](docs/adr/0050-hpeg-extension.md)）。
引数を省くと、現在のディレクトリの下の `.hpeg` ファイルをすべて対象にする。
どちらの場合も、名前が `.` で始まるディレクトリと `dist-newstyle` はたどらない。
探索はシンボリックリンクを、ファイルへのものもディレクトリへのものもたどらない。そのため、探索は始めたディレクトリの中だけを見て、循環するリンクがあっても終わる（[ADR 0077](docs/adr/0077-fixes-of-the-security-audit.md)）。
引数で名指ししたファイルは、リンクでもリンクの先を読み書きする。名指ししたディレクトリは、リンクでもその先を探索するが、その中のリンクはたどらない。
リンクで置いた文法を整形するには、そのファイルを名指しする。

### lint

`lint` は、静的検査を通った文法のうち、誤りである書き方を警告する（[ADR 0033](docs/adr/0033-grammar-linter.md)）。
対象は、試されない選択肢と成功しない選択肢、前の選択肢と同じ選択肢、先読みの中の効果のないラベル、使われない束縛である。
規則は固定で、警告を抑える手段はない。どの警告も文法を直せば消え、警告が一つでもあれば失敗する。
警告とは別に、誤りではないが簡潔にできる書き方を info として知らせる。info は `--verbose` を付けたときだけ `warning:` の代わりに `info:` と書いて表示し、付けても付けなくても `lint` を失敗させない（[ADR 0067](docs/adr/0067-lint-info-with-verbose.md)）。
`omittable-unit-action` は、省略できる `{ () }` を指す。型注釈が `()` の規則では、`()` 以外の値を持つ要素がない選択肢はアクションを省略でき、値は `()` になる（[ADR 0063](docs/adr/0063-omit-unit-actions.md)、[ADR 0064](docs/adr/0064-unit-rules-always-return-unit.md)）。
`omittable-identity-action` は、`'(' e:Expr ')' { e }` のように束縛した値をそのまま返すアクションを指す。束縛とアクションを消しても、選択肢は同じ値を返す。`%syntax` の文法では、束縛が構文木の取り出し関数の名前にもなるので出さない（[ADR 0065](docs/adr/0065-omittable-identity-actions.md)）。
`omittable-unit-annotation` は、型注釈 `A :: ()` を指す。型注釈のない規則の型も `()` なので、行ごと省ける。引数付き規則と雛形の型注釈には出さない（[ADR 0066](docs/adr/0066-omit-unit-type-annotations.md)）。
言語サーバーは info を重大度 Hint で報告する。多くのエディタは Hint を淡く示す。
対象のファイルの選び方は `fmt` と同じで、探索はシンボリックリンクをたどらない（[ADR 0077](docs/adr/0077-fixes-of-the-security-audit.md)）。
ライブラリを取り込む文法は、ライブラリとあわせて検査し、文法の中の警告だけを表示する。
ライブラリは単独で検査するので、その警告はライブラリの位置に一度だけ出る（[ADR 0092](docs/adr/0092-import-rules-from-other-grammars.md)）。

### label

`label` は、正しい入力を拒否しないと検査で示せる位置を探し、そこに付けるラベルを `ファイル:行:桁: ^名前` の形で一行ずつ表示する（[ADR 0054](docs/adr/0054-automatic-label-insertion.md)）。
`--write` を付けると、文法のファイルにも書き込む。コメントや空白はそのまま残る。
挿入したラベルは受理する言語を変えないが、回復はしない。回復させたいラベルには、作者が `%recover` と回復の規則を書く（言語サーバーのコードアクションで雛形を加えられる）。

- 名前は `規則名_対象` であり、対象は参照した規則の名前、識別子の文字だけのリテラルの文字列、記号一文字のリテラルの名前（`rparen` など）である。表は `peg-hs help label` にある
- `--rule RULE` は、その規則の中だけに挿入する。何度でも指定できる
- 回復の規則を持つラベルの内側と、そこから呼ぶ規則には挿入しない
- 同じ規則のほかの選択肢と同じ選択肢には挿入しない。`lint` の警告 `duplicate-alternative` を残すためである（[ADR 0094](docs/adr/0094-fixes-of-recovered-labels-duplicate-alternatives-and-incremental-quotes.md)）
- 挿入したラベルに `peg-hs gen` は警告しない。ラベルを置いた文法を `gen` と同じ検査にかけ、警告されたラベルは挿入しない（[ADR 0086](docs/adr/0086-inserted-labels-pass-the-label-check.md)）
- 意味述語で文字を判定する規則の近くや左再帰の中は、安全でも検査が示せないので挿入しない。たとえば Lua の文法には一つも挿入されない

手元の入力で受理する言語が変わっていないことを確かめるには、入力を文法の例として置き、ラベルを挿入する前後や、ラベルを手で直した後に `peg-hs test` を流す（[test](#test) を参照）。

### parse

`parse` は、入力を解析して、開始規則の値（AST、既定）かロスレスな構文木（CST、`--format cst`）を表示する（[ADR 0036](docs/adr/0036-parse-command.md)）。
生成したパーサーを `PATH` の `ghc` でコンパイルし、実行ファイルを `$XDG_CACHE_HOME/peg-hs/parse` にキャッシュする。
GHC を待つのは、文法ごとに最初の一回だけである。

- AST の表示には、開始規則の型の `Show` のインスタンスが要る。ない場合は `--format cst` を使う
- `--entry RULE` は、`%entry` の規則で解析する
- 文法の Haskell の断片が利用者のモジュールを import する場合は、`--ghc-arg -isrc` のように探索のパスを渡す。cabal のプロジェクトのパッケージを使う場合は、`cabal exec -- peg-hs parse ...` で実行する。`parse` は現在のディレクトリのモジュールを探さないので、現在のディレクトリのモジュールを使う場合も `--ghc-arg -i.` を渡す（[ADR 0157](docs/adr/0157-isolate-ghc-import-path-of-parse.md)）
- 文字列の中の ASCII 以外の文字は、エスケープせずにそのまま表示する

`--interpret` を付けると、`parse` はコンパイルしない（[ADR 0090](docs/adr/0090-grammar-interpreter-without-ghc.md)）。
文法を解釈して入力を解析し、CST を表示する。
標準出力、誤りの文言、終了状態は `--format cst` と同じである。
`ghc` を使わず、キャッシュも作らないので、文法を書きかえるたびにすぐ結果が出る。

```sh
peg-hs parse --interpret grammar/Calc.hpeg input.txt
```

- インタプリタはアクションを実行しないので、AST は表示しない。`--interpret` と `--format ast`、`--format all`、`--ghc-arg` を合わせると、使い方の誤りになる
- 意味述語と規則の引数は Haskell の式である。インタプリタが評価するのは、`True`、`False` と、項の比較（`==`、`/=`、`<`、`<=`、`>`、`>=`）だけである。項は `a`、`a + b`、`a - b` の形で、`a` と `b` はそれぞれ 10 進の整数、型が `Int` の規則の引数、`_col` のどれかである。述語の読まない引数は、アクションでしか使われないので、どんな実引数でもよい
- ほかの形の述語を含む文法と、述語の読む引数にほかの形の実引数を渡す文法は、その述語と実引数ごとに位置つきの誤りになる。`--interpret` を外せば、コンパイルして解析できる。インタプリタは、そうした述語を成功とも失敗ともみなさない
- `%env` の文法は、述語が `_env` を読まなければ `--interpret` で扱える
- `--ignore-predicates`（`--interpret` と合わせてだけ使う）は、インタプリタが評価できない述語で文法を拒まずに、その述語を無視する。無視した述語は入力を読まずに成功し、警告 `the predicate &{ e } is ignored` を出す（[ADR 0113](docs/adr/0113-c-library-of-the-grammar-interpreter.md)）。受けいれる入力が増えることも、正しい入力を拒むこともある。そうした述語の無い文法では、出力は変わらない
- `--no-ast`（`--interpret` と、`--format json` か `cbor` と合わせてだけ使う）は、AST を作る解析を走らせずに、AST を `null` として書く。CST と構文エラーだけを読むツールのためである。CST、構文エラー、終了コードは変わらない（[ADR 0135](docs/adr/0135-parse-without-the-ast-and-widen-the-allocation-area-in-libpeghs.md)）

`--format json` は、Haskell 以外の言語の道具から読めるよう、CST、AST、構文の誤りを一行の JSON にして書き、`--interpret` の有無によらず同じ JSON を書く（[ADR 0105](docs/adr/0105-json-output-of-the-parse-command.md)）。誤りから回復して解析し、構文の誤りがあれば終了状態 1 で終わる。AST は型注釈とアクションのない規則の値を持ち、Haskell を評価しないと決まらない値は `null` になる。

`--format cbor` は、`--format json` と同じ値を、末尾に改行を付けずに一つの CBOR（RFC 8949）のデータ項目にして書く（[ADR 0107](docs/adr/0107-cbor-output-of-the-parse-command.md)）。写像の鍵は JSON のメンバと同じ順に並ぶ。整数と長さは最も短い形で書き、長さを後から決める形、タグ、浮動小数点数は使わない。終了状態と標準エラーは `--format json` と同じで、`--format json` が JSON を書かないときは、`--format cbor` も標準出力に何も書かない。

インタプリタとコンパイルの両経路とも、CBOR のデータ項目を順に書き出す。
`peg-hs parse --format cbor Grammar.hpeg input.txt | tee result.cbor >/dev/null` とすれば、パイプから受け取ったバイトをファイルに保存できる（[ADR 0128](docs/adr/0128-stream-cbor-output.md)）。

### test

`test` は、文法の入力の例を解析して、結果を期待と比べる（[ADR 0091](docs/adr/0091-grammar-test-command.md)）。
`NAME.hpeg` の例は、隣のディレクトリ `NAME.cases` に、一つの例を一つの入力のファイルとして置く。

```text
Expr.hpeg
Expr.cases/
  sum.in        入力
  sum.cst       sum.in を受理し、この構文木になることを期待する
  dangling.in
  dangling.err  dangling.in を拒否し、この誤りになることを期待する
  Term/         %entry の規則 Term で解析する例
    digit.in
    digit.cst
```

- 入力 `X.in` は、エスケープも区切りもなく、中身をそのまま解析する。終わりの改行も入力の一部である。UTF-8 で読み、先頭のバイト順マークは読み飛ばす
- `X.cst` は受理を期待し、`peg-hs parse --format cst` が表示する構文木を書く。`X.err` は拒否を期待し、`1:3: expected [0-9]` のような一行の誤りを書く。空の `X.err` は拒否したことだけを確かめるので、誤りの文言を改善する ADR が入っても落ちない
- `X.cst` と `X.err` の終わりの改行の有無は比べない。ほかの差は、空白も含めてすべて差とする
- `NAME.cases` の直下の例は開始規則で、`NAME.cases/RULE` の例は `%entry` の規則 `RULE` で解析する
- `X.cst` と `X.err` の両方がある入力、入力のない期待、`%entry` にない名前のディレクトリ、規則のディレクトリの中のディレクトリは誤りとする。ほかの拡張子のファイルは無視するので、例の説明を書いた文書を置ける
- 文法の選び方は `fmt` と `lint` と同じである。ディレクトリから見つけた文法のうち、`NAME.cases` のないものは飛ばす。名指しした文法に `NAME.cases` がなければ誤りとする

通った例は表示しない。
通らない例を一つずつ標準出力に書き、最後に例の数を書く。

```text
Expr.cases/new.in: no expectation; run peg-hs test --accept to record the result
Expr.cases/one.err: expected a rejection, but the input was accepted
Expr.cases/sum.cst:4: the syntax tree differs
  expected:     TEXT@1..2 "-"
  actual:       TEXT@1..2 "+"
Expr.cases/three.cst: expected acceptance, but 1:5: expected [0-9]
2 passed, 4 failed
```

構文木の差は、最初に違う行だけを、字下げも含めてそのまま、期待のファイルの行の番号とともに示す。
片方が先に終わったときは、その側を `(end of file)` と書く。
誤りの差は、期待と結果の行を並べる。
通らない例や期待のない例があれば終了状態は 1 になるので、CI ではそのまま流せばよい。

`--accept` は、比べる代わりに、結果で期待のファイルを書く。
受理した例には `X.cst` を、拒否した例には `X.err` を書き、もう一方の期待があれば消す。
拒否した例の空の `X.err` は空のまま残し、結果と一致するファイルは書き直さない。
書いたファイルと消したファイルを一行ずつ表示する。
例を足すときは、`X.in` を置いて `peg-hs test --accept` を流し、書かれた期待を読んで、`git diff` で確かめてからコミットする。
期待が正しいかを判断するのは作者である。

例は、`parse --interpret` と同じインタプリタで、GHC を使わずに解析する。
意味述語のように、インタプリタが扱えない書き方を含む文法は、`parse` と同じくコンパイルしてキャッシュするので、`PATH` に `ghc` が要る。
`--ghc-arg` はそのときに `ghc` へ渡す引数である。
どちらで解析するかは文法だけで決まり、同じ文法と同じ例はどの環境でも同じ道を通る。
例を飛ばすことはない。
`%env` の文法は、インタプリタが扱える場合（述語が `_env` を読まない場合）だけ試し、それ以外は誤りとする。

### lsp

`lsp` は、標準入出力で Language Server Protocol を話す言語サーバーである（[ADR 0035](docs/adr/0035-language-server.md)）。
エディタが起動するもので、手で動かすことはない。設定は次の節にある。
打鍵が検査より速く、変更が続けて届いたときは、最後の版だけを検査して診断を送る（[ADR 0070](docs/adr/0070-faster-checks-in-the-language-server.md)）。
エディタは文書の変わった部分だけを送り、言語サーバーは変わった最上位の要素だけを解析し直す（[ADR 0071](docs/adr/0071-incremental-parsing-in-the-language-server.md)）。
CI は、Memo と Golem の文法で、言語サーバーの編集応答時間を測る。文書の先頭、中ほど、末尾の編集について、診断までと semantic tokens を返すまでを測る 12 件である。
計測に影響する変更を含むプルリクエストは、ヘッドのどれかのケースの中央値が 16 ms を超えると CI で失敗する。16 ms は [docs/budgets.md](docs/budgets.md) に置いた予算である（[ADR 0102](docs/adr/0102-judge-performance-budgets-in-ci.md)）。
そのような変更が main に入った後も CI は測り直し、16 ms を超えたケースを一つの issue に記録する（[ADR 0099](docs/adr/0099-open-an-issue-for-lsp-median-latency.md)）。
配列とオブジェクトの入れ子が 256 段より深い JSON のメッセージには、解析の誤り -32700 で応え、次のメッセージの処理を続ける（[ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)）。

## エディタ

エディタでは、文法のための四つの道具、言語サーバー、lint、整形、シンタックスハイライトがそろう。
下の設定は四つをすべて設定し、既定で保存のたびに文法を整形する。`fmt` の流儀は一つしかないからである（[ADR 0069](docs/adr/0069-richer-highlighting-and-format-on-save.md)）。

文法に [`%highlight`](docs/syntax.md#ディレクティブ) を書くと、規則のハイライトの種類を記録できる。
`peg-hs highlight Language.hpeg --format textmate` で `language.tmLanguage.json` を、`--format tree-sitter` で字句の水準の tree-sitter 文法を生成できる。`--format ranges --input FILE` は、基準のハイライト範囲を UTF-8 のバイト位置で表示する。
その指定を使うエディタ定義の設計は [ADR 0124](docs/adr/0124-generate-highlighting-definitions.md) と [ADR 0143](docs/adr/0143-extend-highlighting-for-self-hosted-grammar.md) にある。

`editors/` に、`packages/peg-grammar/grammar/Peg.hpeg` から生成した TextMate と tree-sitter の文法と、VS Code の拡張機能を置いている（[ADR 0034](docs/adr/0034-syntax-highlighting.md)、[ADR 0124](docs/adr/0124-generate-highlighting-definitions.md)）。
TextMate と tree-sitter の文法は、リリースにも入れている。[Releases](https://github.com/tett23/peg-hs/releases) の `peg-hs-editors-<版>.tar.gz` と、実行ファイルのアーカイブの `editors/` である。そこにある tree-sitter の文法は生成済みのパーサーを含むので、Neovim と Helix は tree-sitter の CLI なしでビルドできる。下の設定の `/path/to/peg-hs/editors/tree-sitter-hpeg` には、展開したアーカイブの `tree-sitter-hpeg/` を指定してもよい（[ADR 0073](docs/adr/0073-editor-grammars-in-releases.md)）。
コメント、ディレクティブ、リテラル、文字クラス、識別子、束縛、演算子、ラベル、構築子、区切り記号、および verbatim ブロックとアクションの Haskell 断片（`embed haskell`）に色を付ける。
Haskell の断片（verbatim ブロックとアクション）は、エディタの Haskell の文法がハイライトする。
tree-sitter の文法は字句の水準であるため、折り畳み、字下げ、locals の問い合わせは持たない。

言語サーバー `peg-hs lsp` は、編集のたびに `gen` と `lint` の誤りと警告を報告し、`fmt` で整形する。
semantic tokens、定義への移動、参照の検索、ホバー、文書の記号も提供する。
semantic tokens は、指示の引数の規則、ラベル、モジュールも区別し、構築子の名前と `%deriving` のクラスも区別する。
ホバーは規則の型を示す。型注釈のない規則には推論した型か生成した型の宣言を示し、構築子の名前にはその構築子の型を示す。
コードアクションとして、`label` と同じラベルを付ける「ラベルを付ける」と、回復の規則を持たないラベルに `%recover` と回復の規則の雛形を加える「`%recover` を加える」がある（[ADR 0054](docs/adr/0054-automatic-label-insertion.md)）。
雛形の値は型の穴 `{ _ }` なので、GHC が示す型を見て作者が書き入れる。
もう一つのコードアクションは、規則の既定の構築子の名前を `@名前` として書き出す。書き出した名前は、選択肢を並べ替えても変わらない（[ADR 0075](docs/adr/0075-generated-types-for-rules-without-actions.md)）。

下の設定は、どれもまだエディタで手で確かめていない（**未確認**）。
確かめた結果は `docs/editors/` に記録し、記録したエディタからこの表示を外す（[ADR 0044](docs/adr/0044-release-v0-1-0.md)）。

### VS Code（未確認）

`editors/vscode` は、TextMate の文法（`editors/textmate/hpeg.tmLanguage.json`）を含み、言語サーバーを起動する拡張機能である。
Marketplace にはまだ公開していないので、リポジトリから入れる。
依存を入れ、拡張機能のディレクトリにリンクを張り、VS Code を再起動する。
`peg-hs` が `PATH` にない場合は、設定 `peg-hs.path` で実行ファイルを指す。
`peg-hs.path` は利用者の設定に書く。
scope が `machine` なので、ワークスペースの設定（`.vscode/settings.json`）では変えられず、リポジトリが VS Code に任意の実行ファイルを動かさせることはできない（[ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)）。
言語サーバーは、文法と、文法のディレクトリとその下から文法が取り込むライブラリを読むだけで、文法の Haskell を動かさない。
そのため拡張機能は、信頼していないワークスペース（制限モード）でも、利用者の設定の `peg-hs.path` で動く。
拡張機能は言語 `hpeg` の `editor.formatOnSave` を有効にするので、保存のたびに文法が整形される。
無効にするには、設定に `"[hpeg]": { "editor.formatOnSave": false }` を書く。

```sh
(cd editors/vscode && npm ci)
ln -s "$PWD/editors/vscode" ~/.vscode/extensions/peg-hs
```

`editors/vscode/package.json` は、vscode-languageclient が依存する minimatch の版を `^11.0.1` に上書きする（`overrides`）。11.0.1 は、DoS の [GHSA-g3hv-75wg-m249](https://github.com/advisories/GHSA-g3hv-75wg-m249) を直した版で、vscode-languageclient 自身はまだ `^10.2.6` を求める（[ADR 0077](docs/adr/0077-fixes-of-the-security-audit.md)）。
minimatch 11 は `makeRe()` を削った。vscode-languageclient がこれを呼ぶのは、言語サーバーが glob のパターンを送ってきたとき（ファイル操作、診断のフィルター、ノートブックの文書）だけである。
`peg-hs lsp` はこれらの機能を宣言しない。宣言するように変えると、peg-lsp のテストが落ちる。
vscode-languageclient が修正版の minimatch を許すようになったら、上書きを外す。

### Neovim（未確認）

先に `peg-hs` を `PATH` に置く（[導入](#導入)）。言語サーバーと lint は、これを実行する。
次に、ファイルの種類を登録する。

```lua
vim.filetype.add({ extension = { hpeg = 'hpeg' } })
```

#### 言語サーバー

言語サーバーは、Neovim 0.11 以降の `vim.lsp.config` で設定する。プラグインは要らない。
自動コマンドは、保存のたびに文法を `fmt` で整形する。

```lua
vim.lsp.config('peg_hs', { cmd = { 'peg-hs', 'lsp' }, filetypes = { 'hpeg' }, root_markers = { '.git' } })
vim.lsp.enable('peg_hs')
vim.api.nvim_create_autocmd('BufWritePre', { pattern = '*.hpeg', callback = function() vim.lsp.buf.format() end })
```

編集のたびに、`gen` の誤りを誤りとして、`lint` の警告を警告として、`lint` の info をヒントとして報告する。ヒントは Neovim が淡く示す。
`vim.lsp.buf.format()` を呼べば、いつでも整形できる。

#### 言語サーバーを使わない lint

言語サーバーを使わずに `peg-hs lint` を動かすには、[nvim-lint](https://github.com/mfussenegger/nvim-lint) に登録する。
`peg-hs lint` はディスクのファイルを読むので、ファイルを開いたとき、保存したとき、挿入モードを抜けたときに動かす。
info も示すために `--verbose` を付けている。誤りと警告だけでよければ外す。

```lua
local lint = require('lint')
lint.linters.peg_hs = {
  cmd = 'peg-hs',
  args = { 'lint', '--verbose' },
  stdin = false,
  append_fname = true,
  stream = 'stderr',
  ignore_exitcode = true,
  parser = require('lint.parser').from_errorformat(
    '%f:%l:%c: %trror: %m,%f:%l:%c: %tarning: %m,%f:%l:%c: %tnfo: %m',
    { source = 'peg-hs' }
  ),
}
lint.linters_by_ft.hpeg = { 'peg_hs' }
vim.api.nvim_create_autocmd('FileType', { pattern = 'hpeg', callback = function() lint.try_lint() end })
vim.api.nvim_create_autocmd({ 'BufWritePost', 'InsertLeave' }, { pattern = '*.hpeg', callback = function() lint.try_lint() end })
```

言語サーバーと nvim-lint は、どちらか一方を使う。両方を使うと、同じ警告が二重に出る。

#### ハイライト

ハイライトには、`editors/tree-sitter-hpeg` の tree-sitter の文法を nvim-treesitter（main ブランチ）に登録する。
`User TSUpdate` の自動コマンドで文法の場所と問い合わせのディレクトリを渡し、Neovim で `:TSInstall hpeg` を実行する。
文法のビルドには tree-sitter の CLI が要る。
nvim-treesitter は、ハイライトを自動では有効にしないので、`FileType` の自動コマンドで `vim.treesitter.start()` を呼ぶ。
同じ自動コマンドで、問い合わせによる Neovim の折り畳みと nvim-treesitter の字下げも設定する。

手元に clone しなくても、GitHub から入れられる（[ADR 0074](docs/adr/0074-neovim-tree-sitter-from-github.md)）。
`revision` に書いたリリースのタグの文法を入れる。
言語サーバー（`peg-hs lsp`）と同じ版のタグを書くと、ハイライトと診断の記法の版がそろう。
`revision` を書くと、`:TSUpdate` は、タグを変えるまで入れ直さない。
`revision` を消すと main の先頭を入れ、`:TSUpdate` のたびに入れ直す。
`url` のときの `queries` は、リポジトリのルートからのパスで書く。`location` からのパスではない。

```lua
vim.api.nvim_create_autocmd('User', { pattern = 'TSUpdate', callback = function()
  require('nvim-treesitter.parsers').hpeg = { install_info = {
    url = 'https://github.com/tett23/peg-hs',
    location = 'editors/tree-sitter-hpeg',
    queries = 'editors/tree-sitter-hpeg/queries',
    revision = 'v0.1.0-rc9',
  } }
end })
vim.api.nvim_create_autocmd('FileType', { pattern = 'hpeg', callback = function()
  vim.treesitter.start()
  vim.wo.foldmethod = 'expr'
  vim.wo.foldexpr = 'v:lua.vim.treesitter.foldexpr()'
  vim.bo.indentexpr = "v:lua.require'nvim-treesitter'.indentexpr()"
end })
```

手元の clone や、リリースのアーカイブ（[導入](#導入)）を展開した場所から入れるときは、上の `TSUpdate` の自動コマンドの中の登録を、`path` を書いた次の形にする。
`path` のときの `queries` は、`path` からのパスで書く。

```lua
require('nvim-treesitter.parsers').hpeg = {
  install_info = { path = '/path/to/peg-hs/editors/tree-sitter-hpeg', queries = 'queries' },
}
```

アクションや verbatim ブロックなどの Haskell の断片に色を付けるには、haskell のパーサーも入れる（`:TSInstall haskell`）。
haskell のパーサーがなければ、Haskell の断片には色が付かない。

nvim-treesitter の旧版（master ブランチ）では、`get_parser_configs()` に登録する。
文法は外部のスキャナー（`src/scanner.c`）を持つので、`files` に二つのファイルを書き、問い合わせをランタイムパスの `queries/hpeg/` に写す。

```lua
require('nvim-treesitter.parsers').get_parser_configs().hpeg = {
  install_info = { url = '/path/to/peg-hs/editors/tree-sitter-hpeg', files = { 'src/parser.c', 'src/scanner.c' } },
  filetype = 'hpeg',
}
```

### Helix（未確認）

`languages.toml` に言語、文法、言語サーバーを加え、`hx --grammar build` を実行する。
問い合わせの `highlights.scm` と `injections.scm` を `runtime/queries/hpeg/` に写す。
`auto-format = true` により、Helix は保存のたびに言語サーバーで文法を整形する。
保存時の整形は、Helix で手で確かめる項目の一つである（[ADR 0044](docs/adr/0044-release-v0-1-0.md)）。

```toml
[[language]]
name = "hpeg"
scope = "source.hpeg"
file-types = ["hpeg"]
comment-token = "#"
language-servers = ["peg-hs"]
auto-format = true

[[grammar]]
name = "hpeg"
source = { path = "/path/to/peg-hs/editors/tree-sitter-hpeg" }

[language-server.peg-hs]
command = "peg-hs"
args = ["lsp"]
```

## WebAssembly

リリースには、`peg-hs.wasm` を添付している（[ADR 0078](docs/adr/0078-grammar-analysis-in-wasm.md)）。
WASI preview1 の reactor で、ブラウザや Deno の中で文法を解析し、生成し、整形する。
名前に版は入れない。版はリリースのタグで区別し、チェックサムは同じ Release の `SHA256SUMS` にある。
テキストで渡した文法に、`peg-hs gen` と `peg-hs fmt` がすることをする。
入力の解析は、GHC を使わない文法のインタプリタで行う（[ADR 0090](docs/adr/0090-grammar-interpreter-without-ghc.md)）。
`scripts/build-wasm.sh` が、コミットを固定した [ghc-wasm-meta](https://gitlab.haskell.org/haskell-wasm/ghc-wasm-meta) のツールチェーンでビルドする。ツールチェーンは `nix shell` で用意する。

```sh
nix shell "gitlab:haskell-wasm/ghc-wasm-meta/8079eb96bbc63823d99ad8acaff0765532625474?host=gitlab.haskell.org#all_9_10" \
  -c scripts/build-wasm.sh peg-hs.wasm
```

### エクスポート

| 名前 | 型 | 働き |
| --- | --- | --- |
| `memory` | メモリ | 線形メモリ |
| `_initialize` | `() -> ()` | reactor の初期化。最初に一度だけ呼ぶ |
| `hs_init` | `(i32, i32) -> ()` | Haskell のランタイムの初期化。`_initialize` の次に `hs_init(0, 0)` を一度だけ呼ぶ |
| `malloc` | `(i32) -> i32` | 線形メモリを確保する |
| `free` | `(i32) -> ()` | `malloc` で確保した領域と、`analyze`、`format`、`parse` の返した領域を解放する |
| `analyze` | `(i32, i32) -> i32` | 文法を解析して生成する |
| `format` | `(i32, i32) -> i32` | 文法を整形する |
| `parse` | `(i32, i32) -> i32` | GHC を使わずに、文法で入力を解析する |

`analyze`、`format`、`parse` は、要求の JSON を UTF-8 で書いた領域の先頭と長さ（バイト）を受け取る。
返すのは、新しく確保した領域の先頭である。
その領域は、先頭の 4 バイトが応答の長さ（バイト、リトルエンディアンの符号なし整数）で、その後に応答の JSON が UTF-8 で続く。
ただし、`format` が `"cbor"` の `parse` の要求には、JSON ではなく CBOR の応答が続く（[ADR 0112](docs/adr/0112-output-formats-of-the-wasm-parse.md)）。
要求の領域は関数が戻る前に写し終えるので、戻った後に解放してよい。応答の領域は、読んだ後に `free` で解放する。
Haskell の例外が起きても wasm は止まらず、`{"error": "internal error: ..."}` を返す。
`format` が `"cbor"` の `parse` の要求では、これを CBOR の map で返す。
長さが負のとき、または先頭から長さだけ進むと線形メモリの終わりを超えるときは、要求を読まずに `{"error": "the request is outside the memory"}` を返す（[ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)）。

```js
const { instance } = await WebAssembly.instantiateStreaming(fetch("peg-hs.wasm"), { wasi_snapshot_preview1: wasi });
const ex = instance.exports;
ex._initialize();
ex.hs_init(0, 0);

// 応答を JSON として読む。"format": "cbor" の parse の応答は、JSON ではなく CBOR である。
const call = (name, request) => {
  const bytes = new TextEncoder().encode(JSON.stringify(request));
  const p = ex.malloc(bytes.length);
  new Uint8Array(ex.memory.buffer, p, bytes.length).set(bytes);
  const r = ex[name](p, bytes.length);
  ex.free(p);
  const n = new DataView(ex.memory.buffer).getUint32(r, true);
  const response = JSON.parse(new TextDecoder().decode(new Uint8Array(ex.memory.buffer, r + 4, n)));
  ex.free(r);
  return response;
};
call("analyze", { grammar: "%module Calc\n..." });
```

### 要求と応答

`analyze` の要求は、次の形である。

```json
{"grammar": "%module Calc\n...", "sourceName": "Calc.hpeg", "outputName": "Calc.hs", "debugEntry": false}
```

- `grammar`（必須）：文法のテキスト。
- `sourceName`（既定は `Grammar.hpeg`）：`LINE` プラグマに書く文法のファイル名。`peg-hs gen` に渡すパスにあたる。診断の文言が根の文法を指すときもこの名前を使う。
- `outputName`（既定は `sourceName` の拡張子を `.hs` にしたもの）：生成するファイルの名前。`gen` の `-o` にあたる。
- `debugEntry`（既定は `false`）：`gen` の `--debug-entry` にあたる。
- `imports`（既定は `{}`）：文法が取り込むライブラリのテキストを、`%import` のパスごとに `{"lex/Ident.hpeg": "%library\n..."}` の形で渡す（[ADR 0092](docs/adr/0092-import-rules-from-other-grammars.md)）。WebAssembly はファイルを読まないので、`imports` にないパスは `cannot import lex/Ident.hpeg: no such file` の誤りになる。

応答は、次の形である。

```json
{
  "diagnostics": [{"severity": "error", "line": 3, "column": 7, "message": "undefined rule Term"}],
  "ast": {"kind": "Grammar", "line": 1, "column": 1, "text": null, "children": []},
  "types": "data Expr = Add Expr Term | Expr2 Term\n  deriving (Eq, Show)",
  "module": null
}
```

- `diagnostics`：誤りと警告。`severity` は `"error"` か `"warning"` である。`line` と `column` は 1 から数え、`column` はコードポイントで数える（タブも 1 桁、`peg-hs` の表示と同じ）。`message` は、`peg-hs gen` の表示から `ファイル名:行:桁: error: ` を除いたものである。警告は `gen` の出すラベルの警告だけで、`peg-hs lint` の警告は含まない。ライブラリの中の誤りと警告は、`"file"` に `%import` のパスも持つ。
- `ast`：書いたとおりの（テンプレートを展開する前の）文法の構文木。文法を読めなければ `null`。
- `types`：生成した型の宣言（[ADR 0075](docs/adr/0075-generated-types-for-rules-without-actions.md)）を規則の順に並べ、空行でつないだもの。生成した型がなければ空の文字列で、テンプレートを展開できなければ `null`。検査で誤りが見つかっても出す。
- `module`：生成したモジュール。同じ要求の `peg-hs gen` が書くファイルと、バイト単位で一致する。誤りがあれば `null`。

`format` の要求は `{"grammar": "..."}` で、応答は `{"text": "...", "diagnostics": [...]}` である。
`text` は `peg-hs fmt` が書くものと同じで、整形できなければ `null` になり、`diagnostics` に誤りが入る。
`parse` の要求は `{"grammar": "...", "input": "...", "entry": null}` である。
`entry` は `%entry` の規則の名前で、省くか `null` にすると開始規則で解析する。
ライブラリは `analyze` と同じく `imports` で渡す。
根の文法を診断の文言で名指すための `sourceName` は省略でき、既定は `Grammar.hpeg` である。
`peg-hs parse --interpret` と同じに入力を解析し、次の応答を返す。

```json
{
  "diagnostics": [],
  "accepted": true,
  "parseError": null,
  "tree": {"kind": "E", "start": 0, "end": 3, "label": null, "text": null, "children": []}
}
```

- `diagnostics`：文法の誤り、インタプリタの誤り（評価できない述語と実引数）、`%entry` にない `entry` の誤り。形は `analyze` の誤りと同じである。
- `accepted`：入力を受理したか。`diagnostics` に誤りがあれば `null`。
- `parseError`：入力を拒否したときの `{"line", "column", "offset", "expected", "label", "message"}`。`line` と `column` は 1 から数え、`column` はコードポイントで数える。`offset` は UTF-8 のバイトの位置である。`expected` は期待したものを `peg-hs parse` の表示と同じ文字列で並べ、`label` は解析を止めたラベルか `null`、`message` は `peg-hs parse` の表示する文言全体である。拒否していなければ `null`。
- `tree`：入力を受理したときの CST。受理していなければ `null`。ノードとトークンは同じ形のオブジェクトである。`kind` は規則の名前か `TEXT` と `ERROR`、`start` と `end` は UTF-8 のバイトの位置、`label` は束縛の名前か `null`、`text` はトークンの文字列でノードでは `null`、`children` はトークンでは空である。

`parse` の要求には、`"tree"`、`"cst"`、`"json"`、`"cbor"` のどれかを `format` に書ける（[ADR 0112](docs/adr/0112-output-formats-of-the-wasm-parse.md)）。
省くか `null` にすると `"tree"` になり、上の応答を返す。
ほかの三つは、同じ文法、入力、`entry`、ライブラリで `peg-hs parse --interpret --format cst`、`json`、`cbor` が書くものを返す。
`diagnostics` は四つとも同じである。

- `"cst"`：`{"diagnostics": [...], "output": "...", "message": null}`。入力を受理したときは、`peg-hs parse --interpret --format cst` が標準出力に書く木を `output` に入れる。拒否したときは、標準エラーに書く行（改行を除く）を `message` に入れる。入れないほうは `null` で、`diagnostics` に誤りがあれば両方とも `null` である。この木は人が読むためのもので、プログラムで読むときは `"json"` か `"cbor"` を使う。
- `"json"`：`{"diagnostics":[...],"result":R}`。`R` は、`peg-hs parse --interpret --format json` が書く CST、AST、構文エラー（[ADR 0105](docs/adr/0105-json-output-of-the-parse-command.md)）から最後の改行を除いたものである。`diagnostics` に誤りがあれば `R` は `null` である。
- `"cbor"`：一つの CBOR のデータ項目で、map の `{"diagnostics": [...], "result": R}` である。`R` は `peg-hs parse --interpret --format cbor` が書くバイト列（[ADR 0107](docs/adr/0107-cbor-output-of-the-parse-command.md)）で、`diagnostics` に誤りがあれば `null` である。バイト列は、`0xA2`、文字列の `"diagnostics"`、診断の配列、文字列の `"result"`、`R` をこの順に並べたものである。

`parse` の要求には `predicates` も書ける。省くか `null` にすると、文法を上のとおりに読む。`"ignore"` にすると、`peg-hs parse --interpret --ignore-predicates` と同じく、インタプリタが評価できない述語を無視し、四つの形式の全てで使える（[ADR 0113](docs/adr/0113-c-library-of-the-grammar-interpreter.md)）。
ほかの値は、誤り `predicates is not "ignore" or null` になる。
`"ignore"` では、無視した述語ごとの警告を `diagnostics` に入れ、ほかの要素はそうした述語の無い文法と同じ値を持つ。誤りがあるときは、警告を誤りの前に置く。

要求が JSON でない、UTF-8 でない、`grammar`（`parse` では `input` も）がない、欄の型が違う、のどれかのときは、`{"error": "..."}` だけを返す。
`format` が四つのどれでもなければ、`{"error": "format is not one of tree, cst, json or cbor"}` を返す。
`parse` は `format` を最初に読む。
`format` が `"cbor"` と読めた後の要求の誤りと例外は、CBOR の map の `{"error": "..."}` で返し、その最初のバイトは `0xA1` である。
`format` が決まる前の誤り（JSON でない要求、UTF-8 でない要求、メモリの外の要求、誤った `format`）は JSON で返す。
そのため、`parse` の応答は最初のバイトで見分けられる。
JSON なら `{`（`0x7B`）で、CBOR なら `0xA1` か `0xA2` である。
配列とオブジェクトの入れ子が 256 段より深い要求は、JSON でないものとして扱う（[ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)）。

### 構文木

木として表示できるように、`ast` のノードはすべて同じ形にしている。

```json
{"kind": "Rule", "line": 5, "column": 1, "text": "Expr", "children": [...]}
```

構文木が位置を持たないノード（式のほとんど）は、`line` と `column` が `null` である。近い祖先の位置で代える。
短い文字列を持たないノードは、`text` が `null` である。

| `kind` | `text` | 位置 | `children` |
| --- | --- | --- | --- |
| `Grammar` | `null` | 1 行 1 桁 | 指示、`Verbatim`、規則を、位置の順に並べたもの |
| `Directive` | `%module` などの指示の名前 | 指示 | `Value`（`%export`、`%language`、`%deriving`、`%recover` は名前ごとに一つ。`%expect` と `%message` は名前と、書いたとおりの引用符付きの文字列の二つ。`%syntax` にはない） |
| `Verbatim` | `%{ ... }%` の中の Haskell のコード | コード | なし |
| `Value` | 指示の値 | 値 | なし |
| `Rule` | 規則の名前 | 定義 | `Parameter`、`TemplateParameter`、`Type`、`Alternative` |
| `Parameter` | `名前 :: 型` | 型 | なし |
| `TemplateParameter` | 名前、型があれば `名前 :: 型` | `null` | なし |
| `Type` | 型注釈の型（型注釈を書いた規則だけ） | 型 | なし |
| `Alternative` | `null` | 選択肢 | `Item`、`Action`、`Constructor` を、位置の順に並べたもの |
| `Action` | Haskell のコード | コード | なし |
| `Constructor` | `@` の後の名前 | 名前 | なし |
| `Item` | 束縛の名前、なければ `null` | 要素 | 式のノード一つ |
| `Literal` | 書いたとおりのリテラル | `null` | なし |
| `Class` | 書いたとおりの文字クラス | `null` | なし |
| `Any` | `.` | `null` | なし |
| `Reference` | 規則の名前 | 参照 | `Argument` |
| `Argument` | 引数の Haskell のコード | 引数 | なし |
| `Group` | `null` | `null` | `Sequence` |
| `Sequence` | `null` | `null` | `Item` |
| `Star`、`Plus`、`Optional`、`And`、`Not`、`Capture`、`Discard` | `null` | `null` | 式のノード一つ |
| `Label` | ラベル | ラベル | 式のノード一つ |
| `AndPredicate`、`NotPredicate` | Haskell のコード | コード | なし |
| `Template` | テンプレートの名前 | 呼び出し | 式の引数のノードの後に `Argument` |

`Discard` は書いた文法には現れない。式の構成子をすべて覆うために、表に入れている。

### import

wasm が import するのは、`wasi_snapshot_preview1` の次の関数だけで、ほかのモジュールからは import しない。
`args_get`、`args_sizes_get`、`environ_get`、`environ_sizes_get`、`clock_time_get`、`clock_res_get`、`random_get`、`fd_write`（標準出力と標準エラーだけ）、`proc_exit` である。
いまのビルドが import するのは、このうちの `environ_get`、`environ_sizes_get`、`clock_time_get`、`fd_write`、`proc_exit` である。

GHC のランタイムと C ライブラリは、ほかにファイルとポーリングの関数を 13 個 import する。
[ADR 0079](docs/adr/0079-stub-wasi-imports-outside-the-contract.md) で測った呼び出しでは、どれも呼ばれなかった。
`scripts/build-wasm.sh` は、これらを wasm の中の関数（`wasm/stubs.wat`）で置きかえる。どの関数も引数を読まず、すぐに誤りの番号を返す。
こうして、上の一覧の関数だけを持つ WASI でも読み込めるようにしている。

| 関数 | 返す値 |
| --- | --- |
| `fd_prestat_get` | `8`（`EBADF`）。前もって開いたディレクトリはない |
| `fd_close`、`fd_fdstat_get`、`fd_fdstat_set_flags`、`fd_filestat_get`、`fd_filestat_set_size`、`fd_prestat_dir_name`、`fd_read`、`fd_seek`、`path_create_directory`、`path_filestat_get`、`path_open`、`poll_oneoff` | `52`（`ENOSYS`） |

## 拡張子 .peg からの移行

文法ファイルの拡張子は、v0.1.0-rc1 までは `.peg` で、いまは `.hpeg` である。エディタの言語の名前も `hpeg` になった（[ADR 0050](docs/adr/0050-hpeg-extension.md)）。

1. 文法の名前を改める（`git mv Grammar.peg Grammar.hpeg`）
2. 新しいパスでモジュールを生成し直す。生成したモジュールは文法のパスを記録するためである
3. エディタの設定を改める。言語とファイルの種類の `peg` は `hpeg` に、tree-sitter の文法は `editors/tree-sitter-hpeg` に、問い合わせの置き場所は `queries/hpeg/` になる

## 既知の制限

- **配布**：実行ファイルは Linux（x86-64）と macOS（arm64）だけである。Windows では、ソースからビルドする。Hackage にはまだない（[ADR 0044](docs/adr/0044-release-v0-1-0.md)）
- **GHC の版**：パッケージと生成したモジュールは GHC 9.10、9.12、9.14 に対応する。CI で確かめるのは ghcup の recommended の版（9.10）だけで、9.12 と 9.14 は v0.1.0-rc2 まで確かめた（[ADR 0057](docs/adr/0057-recommended-ghc-only.md)）。9.8 以前には対応しない（[ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)）
- **文字コード**：文法と入力のファイルは UTF-8 でなければならない。ほかの文字コードは、変換してから渡す（[ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)）。生成したモジュールを使うプログラムは、`Peg.Runtime` の `decodeInput` で UTF-8 のバイト列を入力の `Text` にできる（[ADR 0093](docs/adr/0093-utf8-bytestring-input.md)）
- **`peg-hs parse` と `%env`**：`parse` は `%env`（読み取り専用の解析環境）を使う文法を扱えない。環境の値を与える手段がないためである。`--interpret` を付ければ、述語が `_env` を読まない文法は扱える。そのほかの文法は、生成したモジュールを自分のプログラムから呼んで確かめる（[ADR 0036](docs/adr/0036-parse-command.md)、[ADR 0090](docs/adr/0090-grammar-interpreter-without-ghc.md)）
- **`peg-hs parse` の GHC**：`parse` は `PATH` の `ghc` でパーサーをコンパイルするので、GHC 9.10、9.12、9.14 のどれかが要る（[ADR 0036](docs/adr/0036-parse-command.md)、[ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)）。`--interpret` は GHC を使わないが、AST は表示せず、述語を評価できる文法だけを扱う。このリポジトリの Lua、TOML、CommonMark の文法と記法の文法は、述語で Haskell の関数を呼ぶので扱えない（[ADR 0090](docs/adr/0090-grammar-interpreter-without-ghc.md)）
- **型名の重なる規則**：`%syntax` の文法では規則ごとに型を作るので、`expr` と `Expr` のように同じ型名になる二つの規則は誤りになる。`peg-hs parse` は常に構文木も生成するので、`%syntax` を書いていない文法でも、そうした規則があれば扱えない（[ADR 0053](docs/adr/0053-type-names-of-rules-without-case.md)）
- **ラベルの安全性の検査は保守的である**：検査は、正しい入力を拒否しうるラベルを見逃さない代わりに、実際には安全なラベルも警告することがある。作者が確かめたラベルは `%safe` で警告を止める。記法自身の文法は 23 個の `%safe` を持つ（[ADR 0028](docs/adr/0028-label-safety-check.md)、[ADR 0038](docs/adr/0038-label-check-precision-and-strip-labels-entries.md)）
- **ライブラリ**：取り込みは一段だけで、修飾名、選んだ規則だけの取り込み、パスの `..` は持たない。名前が衝突したら規則名を変える。ライブラリは verbatim ブロックを持てないので、ライブラリのアクションが使う Haskell は取り込む文法が import する。開いていないライブラリのディスクの上の変更を、言語サーバーは文法を開き直すか編集するまで反映しない（[ADR 0092](docs/adr/0092-import-rules-from-other-grammars.md)）
- **規則の雛形**：雛形の引数は呼び出し元の引数を使えるが、呼び出し元の束縛は使えない。束縛の値は値の引数で渡す。雛形は `%entry`、`%start`、`%recover` の規則にできない（[ADR 0031](docs/adr/0031-rule-templates.md)、[ADR 0055](docs/adr/0055-templates-and-parameterized-rules-in-stages.md)）
- **式の入れ子**：式の入れ子は 256 段までである。群、前置と後置の演算子、ラベル、雛形の呼び出しが一段ずつ数える。上限を超えた式は、超えた段の位置で誤りになる。上限は変えられない（[ADR 0080](docs/adr/0080-fixes-of-the-security-audit-of-2026-11-07.md)）
- **tree-sitter の文法**：アクションも要素もない選択肢（`S <- 'a' /`）を誤りにする。この選択肢は値を持たないので、`peg-hs gen` も必ず誤りにする。そのため、正しい文法を誤りと表示することはない（[ADR 0045](docs/adr/0045-fixes-before-v0-1-0.md)）
- **TextMate の文法**：正規表現の規則なので、文脈に依存する区別（`A(x)` の呼び出しと `A (x)` の並び）は近似である。言語サーバーの semantic tokens は正確に区別する（[ADR 0034](docs/adr/0034-syntax-highlighting.md)）
- **エディタの設定**：上の三つのエディタの設定は、まだ手で確かめていない（[ADR 0044](docs/adr/0044-release-v0-1-0.md)）。VS Code の拡張機能は Marketplace にない

## 文書

- [docs/syntax.md](docs/syntax.md)：`.hpeg` 記法の解説とサンプル
- [docs/specifications.ja.md](docs/specifications.ja.md)：製品の仕様
- [docs/adr/](docs/adr/)：設計の決定の記録（ADR）。仕様の各項目がどの決定によるかをたどれる
- [CONTRIBUTING.ja.md](CONTRIBUTING.ja.md)：開発の環境、テスト、生成物の再生成、ADR の書き方、adr-guard v0.14.0 の導入、コミット、リリースの手順
- 各パッケージの `CHANGELOG.md`：版ごとの変更

## ライセンス

[MIT](LICENSE)。
適合性テストの上流のデータはコミットせず、使う前に `scripts/fetch-conformance.sh` で `conformance/data/` に取得する。上流とライセンスは、言語ごとの `conformance/<言語>/SOURCE` に書く（[ADR 0123](docs/adr/0123-fetch-conformance-data-instead-of-committing.md)）。
コミットしてある `conformance/data/whatwg-entities/` の文字参照の表は、そのディレクトリの LICENSE に従う。
