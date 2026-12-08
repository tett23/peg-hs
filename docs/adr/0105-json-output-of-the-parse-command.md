# ADR 0105: `peg-hs parse` の CST と AST を JSON で出す

Status: superseded [{"part":"JSON の形（実装すること）","by":["docs/adr/0108-corrections-of-the-json-output-of-adr-0105.md"],"kind":"supplement"},{"part":"不変条件","by":["docs/adr/0108-corrections-of-the-json-output-of-adr-0105.md"],"kind":"replace"}]

## 文脈

`peg-hs parse`（[ADR 0036](0036-parse-command.md)）は、文法で入力を解析し、CST と AST を人が読むための文字列で表示する。
この表示は、Haskell 以外の言語から読むのに向かない。
CST は字下げと `Kind@start..end` の形の独自の書式で、AST はアクションの値を `show` した Haskell の式である。
文法を Haskell 以外の言語の道具（エディタの拡張、別の言語で書いた検査器など）から使うには、構造を持つ機械可読の形が要る。

AST には、文法だけから決まる部分と、Haskell を評価しないと決まらない部分がある。
[ADR 0075](0075-generated-types-for-rules-without-actions.md) は、`%syntax` のない文法の、型注釈とアクションのない規則に、文法から型を生成すると決めた。
この規則の値の形（構築子の名前と引数の並び）は、文法だけから決まる。
一方、アクションの値は Haskell の式で組み立てるので、Haskell を評価しなければ得られない。
[ADR 0090](0090-grammar-interpreter-without-ghc.md) のインタプリタは、この理由で AST を返さない。

指示者は次のことを求めた。

- CST、AST、構文の誤りを、一つの JSON で出す。コマンドは `peg-hs parse --format json` とする。
- AST は文法から作る。Haskell を評価しないと決まらない値は未定義（`null`）でよい。
- 位置は UTF-8 のバイトに、行と列を添えて表す。
- 構文の誤りがあれば、誤りの回復で解析を続け、木と誤りの一覧を出す。
- GHC でコンパイルする経路とインタプリタの経路（`--interpret`）のどちらでも、同じ JSON を出す。実装の費用がかかっても、開発者の体験のよいほうを選ぶ。

## 調査した事項

- `peg-hs parse` の `--format` は `cst`、`ast`、`all` をとる（`packages/peg-cli/app/Command/Parse.hs:76,99,102`）。生成する実行ファイルの `main` は、`ast` で `G.parse<入口>` の値を `show` し、`cst` で `G.parseSyntax<入口>` の木を `debugTree G.nameOfSyntaxKind` で印字する。誤りは `renderParseError` を標準エラーに出して終了状態 1 で終わる。
- コンパイルの経路は、文法に `%syntax` を加えて生成する（`Parse.hs:253` の `syntaxGrammar = g {grammarSyntax = Just …}`、[ADR 0036](0036-parse-command.md) の 49 行）。`%syntax` の文法の規則は [ADR 0075](0075-generated-types-for-rules-without-actions.md) の分類の対象外である（`packages/peg-grammar/src/Peg/Grammar/Types.hs:206-208` の `isClassified g r = isNothing (grammarSyntax g) && …`）。そのため、いまのコンパイルの経路では、生成した型の値は得られない。
- 回復する入口 `parseRecover` と `parseSyntaxRecover` は、文法に失敗ラベルがあるときだけ生成される（`packages/peg-codegen/src/Peg/Codegen.hs:612-613` の `isRecovering = not . null . grammarLabels`、621-622）。インタプリタの `interpretRecover`（`packages/peg-grammar/src/Peg/Grammar/Interpret.hs:481`）は、ラベルによらず使える。peg-codegen の `test/Agreement.hs:276-281` は、ラベルのある fixture で `interpretRecover` と `parseSyntaxRecover` の木と誤りが一致することを確かめている。
- インタプリタは、文法を `%syntax` の文法として走らせ、値を捨てる（`Interpret.hs:190-192`、444-456）。公開する入口は `Either ParseError SyntaxNode` と `(SyntaxNode, [SyntaxError])` を返し、値を返す入口はない（`Interpret.hs:476,481`）。[ADR 0090](0090-grammar-interpreter-without-ghc.md) の 61 行は「アクションの値（AST）は返さない」と決めている。`--interpret` は `--format ast` と `--format all` を使い方の誤りにする（`Parse.hs:98`、[ADR 0090](0090-grammar-interpreter-without-ghc.md) の 178 行）。
- CST の型は peg-runtime の `packages/peg-runtime/src/Peg/Runtime/Syntax.hs` にある。種類は `SyntaxKind Int` で、`textKind`（0、`TEXT`）と `errorKind`（1、`ERROR`）を予約する（`Syntax.hs:99-105`）。子は `(Maybe Text, 要素)` の組で、`Maybe Text` が束縛のラベルである。開始規則が全体で失敗すると、根は入力全体を持つ `ERROR` のノードになる（`packages/peg-runtime/src/Peg/Runtime/Internal.hs:499-505`、`Syntax.hs:341-346`）。
- 位置の型 `Pos`（`packages/peg-runtime/src/Peg/Runtime/Position.hs:18-22`）は、`posOffset`（UTF-8 のバイト、0 から）、`posLine`（1 から）、`posColumn`（1 から、コードポイントで数える）を持つ。CST の範囲はバイトの範囲で、終わりを含まない。回復した誤り `SyntaxError` は、範囲をバイトの組で持ち、位置は開始の `Pos` だけを持つ（`Internal.hs:204-208`）。終わりの位置は、根の木から `syntaxPos`（`Syntax.hs:239-242`）で求められる。
- 期待した字句の型 `Expected` は、`ExpectedName`、`ExpectedLiteral`（引用符を含め、文法に書いたとおり）、`ExpectedClass`、`ExpectedAny`、`ExpectedEnd` の五つの構築子を持つ（`Internal.hs:152-163`）。`renderParseError` は `Set Expected` を `toAscList` の順に並べる（`Internal.hs:258`）。
- 生成する実行ファイルの `main` は、先頭のバイト順マークを取り除き、`decodeUtf8` で読む（`Parse.hs` の `mainSource`）。peg-runtime には、不正な UTF-8 を位置つきで報告する `decodeInput` と `renderUtf8Error`（`packages/peg-runtime/src/Peg/Runtime/Input.hs:36,51`、[ADR 0093](0093-utf8-bytestring-input.md)）がある。
- JSON の書き出しは peg-lsp の `Peg.Lsp.Json` の `renderJson`（`packages/peg-lsp/src/Peg/Lsp/Json.hs:69`）にある。文字列は `"`、`\`、制御文字だけを逃がし、`\n`、`\r`、`\t` を短い形で、ほかの制御文字を `\u00XX` で書き、それ以外の文字はそのまま書く（`Json.hs:82-96`）。値の型 `Value` は peg-lsp の中で生成した JSON のパーサーの型である。`peg-hs parse` が生成する実行ファイルは peg-runtime とだけ組み合わせてビルドする。`parseJson` は深さ 256 を超える JSON を拒否する（[ADR 0080](0080-fixes-of-the-security-audit-of-2026-11-07.md)、`Json.hs:38-46`）。aeson への依存は [ADR 0035](0035-language-server.md) の 84 行と [ADR 0010](0010-json-conformance.md) の 54 行が退けている。
- 失敗ラベルのない文法として、`packages/peg-cli/test/Main.hs:96-` の `exprGrammar`（`parse-cst.txt` のゴールデンの文法）がある。この文法は型注釈とアクションを持つ。型注釈とアクションのない規則の型を確かめる fixture として、`packages/peg-codegen/test/fixtures/Generated.hpeg`、`GeneratedNames.hpeg`、`GeneratedPlain.hpeg` がある。

## 実装すること

### コマンド

- `peg-hs parse` の `--format` に `json` を加える。CST、AST、構文の誤りを、一つの JSON のオブジェクトにして標準出力に書く。
- `--format json` は、`--interpret` を付けても付けなくても使える。付けない場合は生成したパーサーをコンパイルして解析し、付けた場合はインタプリタで解析する。どちらでも、同じ文法と入力に同じ JSON と終了状態を出す。
- 解析は、ラベルの有無によらず誤りの回復で行う。
- JSON を書いた実行は、構文の誤りが一つもなければ終了状態 0、一つでもあれば終了状態 1 で終わる。どちらの場合も標準エラーには何も書かない。
- 文法の誤り、ファイルの読めない誤り、入力の不正な UTF-8、使い方の誤り、GHC の誤りは、これまでどおり標準エラーと終了状態で知らせ、JSON を書かない。
- どちらの経路でも、peg-cli が解析の前に入力を `readUtf8` で読む。不正な UTF-8 は、`--interpret` の経路のいまの文言（`reportFileError` の `not UTF-8 (at byte n)`）で知らせ、終了状態 1 で終わる。コンパイルの経路は、読めた入力だけを実行ファイルに渡す。
- 入力の先頭のバイト順マークは読み飛ばす。位置は、読み飛ばした後の入力について数える。
- JSON は、末尾に改行を一つ付けた一行で書く。

### JSON の形

最上位は、次の三つのメンバをこの順に持つオブジェクトとする。

| メンバ | 値 |
| --- | --- |
| `cst` | 根の要素。ふつうは開始規則のノードで、開始規則が全体で失敗したときは入力全体を持つ `ERROR` のノード |
| `ast` | 開始規則の値。構文の誤りがあれば `null` |
| `errors` | 構文の誤りの配列。誤りがなければ空の配列 |

CST の要素（ノードとトークン）は、次のメンバをこの順に持つオブジェクトとする。

| メンバ | 値 |
| --- | --- |
| `type` | 要素の種別。規則のノードは `"rule"`、回復のノードは `"error"`、トークンは `"token"` |
| `kind` | 種類の名前の文字列。`--format cst` が表示する名前と同じ。規則のノードは規則の名前、回復のノードは `"ERROR"` である。トークンは、`%token` 規則が作ったものはその規則の名前、`%token` 規則の外の終端が読んだものは `"TEXT"` である |
| `label` | 束縛のラベルの文字列。束縛のない要素では `null` |
| `range` | 範囲 |
| `children` | ノード（`rule` と `error`）だけが持つ。子の配列で、子がなければ空の配列 |
| `text` | トークンだけが持つ。トークンのテキストの文字列 |

`type` があるので、`TEXT` や `ERROR` という名前の規則のノードも、トークンと回復のノードから区別できる。

範囲は、`start` と `end` の二つの位置をこの順に持つオブジェクトとする。
位置は、`offset`、`line`、`column` をこの順に持つオブジェクトとする。

- `offset` は UTF-8 のバイトで、0 から数える。
- `line` は 1 から数え、LF だけで改行する。
- `column` は 1 から数え、コードポイントを一つずつ数える。タブも一つと数え、`%tabstop` の影響を受けない。
- `end` は、その範囲を含まない最初の位置である。

AST の値は、値の型ごとに次の形にする。
値の型は `docs/syntax.md` の「値を持つ式」の表と [ADR 0075](0075-generated-types-for-rules-without-actions.md) の分類で決まる。

| 値の型 | JSON |
| --- | --- |
| [ADR 0075](0075-generated-types-for-rules-without-actions.md) で生成した型（型が決まらず生成する側に倒した規則を含む） | `type`（型の名前）、`constructor`（構築子の名前）、`fields`（引数の配列）をこの順に持つオブジェクト |
| 型を推論する規則の型 | 推論した型の値の形（構築子で包まない） |
| `Text`（`$e`） | 文字列 |
| リスト（`e*`、`e+`） | 配列。要素の数を保ち、各要素はこの表の形 |
| `Maybe`（`e?`） | `Nothing` は `null`、`Just v` は `v` の形 |
| `e ^label`、値をちょうど一つ持つグループ | 内側の値の形 |
| `()` | `null` |
| ほかの型（型注釈を書いた規則、アクションを持つ規則、`%syntax` の文法の規則、雛形の呼び出し） | `null` |

最後の行が、Haskell を評価しないと決まらない値である。
`fields` や配列の中に現れても、その位置を `null` にするだけで、ほかの値は出す。
型注釈の規則のリスト `Foo*` は、要素の数だけ `null` を並べた配列になる。
AST の値の `type` は Haskell の型の名前で、CST の要素の `type`（要素の種別）とは別のものである。
同じく、`expected` の要素の `kind` は期待の種別で、CST の要素の `kind`（種類の名前）とは別のものである。

構文の誤りは、次のメンバをこの順に持つオブジェクトとする。
配列の並びは、回復した範囲の開始の順とする。

| メンバ | 値 |
| --- | --- |
| `range` | 回復した範囲 |
| `label` | 失敗ラベルの名前の文字列。ラベルのない誤りでは `null` |
| `message` | `%message` の文字列。なければ `null` |
| `expected` | 期待した字句の配列。各要素は `kind` と `text` をこの順に持つオブジェクト。並びは `Expected` の順序の昇順（`renderParseError` と同じ） |
| `rendered` | `renderSyntaxError` が出す一行の文字列 |

`expected` の要素の `kind` と `text` は、`Expected` の構築子ごとに次のとおりとする。

| 構築子 | `kind` | `text` |
| --- | --- | --- |
| `ExpectedName` | `"name"` | 表示名（規則の名前か `%expect` の名前） |
| `ExpectedLiteral` | `"literal"` | 文法に書いたとおりのリテラル（引用符を含む） |
| `ExpectedClass` | `"class"` | 文法に書いたとおりの文字クラス |
| `ExpectedAny` | `"any"` | `null` |
| `ExpectedEnd` | `"end"` | `null` |

文字列は、`"`、`\`、制御文字（U+0000 から U+001F）だけを逃がす。
`\n`、`\r`、`\t` は短い形で、ほかの制御文字は `\u00XX` で書く。
ほかの文字は、逃がさずに UTF-8 で書く。
JSON の入れ子の深さは制限しない。
深い木は、読み手の JSON のパーサーの深さの制限にかかることがある。

### コンパイルの経路

- `--format json` のビルドは、二つのモジュールを生成する。
  - CST と誤り用に、いまと同じく `%syntax` を加えた文法から生成したモジュール。
  - AST 用に、書かれたとおりの文法（`%syntax` を加えない）から生成したモジュール。文法がもともと `%syntax` を持つ場合と、開始規則が型注釈かアクションを持つ場合は作らず、`ast` を `null` にする。
  - 二つのモジュールの名前が重ならないよう、AST 用のモジュールの `%module` を、`peg-hs parse` のビルドが決めた名前に置き換えて生成する。
- `peg-hs parse` のビルドだけで使う生成の選択肢を `Options` に二つ加える。`peg-hs gen` の出力は変えない。
  - 失敗ラベルがなくても、回復する入口（`parseRecover`、`parseSyntaxRecover`、`%entry` の入口ごとのもの）を生成する選択肢。ラベルのない文法の回復は、開始規則の失敗と入力の残りを `ERROR` のノードにする（[ADR 0021](0021-error-recovery.md) の回復の規則のない場合と同じ）。
  - [ADR 0075](0075-generated-types-for-rules-without-actions.md) で生成した型ごとに、上の表の形の JSON に変える関数を生成する選択肢。`Show` のインスタンスは要らない。
- 実行ファイルは、CST 用のモジュールの `parseSyntaxRecover<入口>` で木と誤りを得る。誤りがなければ、AST 用のモジュールの `parseRecover<入口>` の値を、開始規則の型に応じて JSON にする。型が生成した型か推論した型ならその関数で、ほかの型なら `null` にする。
- コンパイルしたパーサーのキャッシュに、JSON の実行ファイルの種類を加え、`mainVersion` を上げる（`Parse.hs:230,235-236`）。

### インタプリタの経路

- インタプリタに、値を計算して返す新しい公開の入口 `interpretValueRecover :: Interpreter -> Maybe Text -> Text -> (SyntaxNode, [SyntaxError], Maybe Json)` を加える。`Json` は下の peg-runtime の `Peg.Runtime.Json` の型で、誤りがなく値を計算できたときに `Just` を返す。既存の `interpret` と `interpretRecover` は変えない。
- 値は、書かれたとおりの文法（`%syntax` を加えない）の [ADR 0075](0075-generated-types-for-rules-without-actions.md) の分類で計算する。木と誤りは、いまと同じく `%syntax` の文法として計算する。
- 型注釈かアクションを持つ規則の値と、`%syntax` の文法の規則の値は `null` とする。アクションは、これまでどおり読まずに捨てる。
- この ADR を採択したら、[ADR 0090](0090-grammar-interpreter-without-ghc.md) のステータスを、`part` を「インタプリタ」（「実装すること」の節）とした変更が付く `superseded` にする。変えるのは「アクションの値（AST）は返さない」の項で、型注釈とアクションのない規則の値を返すように改める。`--interpret` で `--format ast` と `--format all` を使い方の誤りにする決まりは変えない。

### 共通の部分

- 書き出し専用の JSON の型と `renderJson` を peg-runtime に置く（`Peg.Runtime.Json`）。文字列の逃がし方は、上の決まり（peg-lsp の `renderJson` と同じ）とする。peg-lsp の `Peg.Lsp.Json` は変えない。
- CST と構文の誤りを JSON にする関数を peg-runtime に置く。誤りの範囲の終わりの位置は、根の木から `syntaxPos` で求める。コンパイルの経路の実行ファイルとインタプリタの経路が、同じ関数を使う。

### 文書

- `docs/specifications.md` の `peg-hs parse` の項に、`--format json`、JSON の形、二つの経路が同じ JSON を出すことを書く。
- `peg-hs parse --help` の `--format` の値の一覧（`ast|cst|all`）と例に `json` を加え、`--format` の誤りの文言（`--format takes ast, cst or all`）を改める。
- README の `parse` の説明に一行加える。

## 実装しないこと

- アクションの値を JSON にすること。値の型は利用者の Haskell の型で、文法から形が決まらない。`show` の文字列を載せることも、指示者の判断で採らない。
- `--format ast`、`--format cst`、`--format all` の出力と終了状態を変えること。
- `peg-hs gen` の出力を変えること。回復する入口と JSON の関数は、`peg-hs parse` のビルドでだけ生成する。
- UTF-16 の符号単位の位置を出すこと。必要な言語は、`offset` と入力から計算できる。
- JSON Schema の文書を置くこと。形は仕様書の表で決める。
- 回復しない解析で JSON を出す形を選べるようにすること。
- `TEXT` や `ERROR` という名前の規則を禁じること。`type` で区別できる。
- `peg-hs test` の期待のファイルを JSON にすること。
- peg-lsp の `Peg.Lsp.Json` を peg-runtime の型に置き換えること。

## 不変条件

- `I1`: `%env` のない、インタプリタが解釈できる文法とどの入力についても、`--format json` の標準出力と終了状態は、`--interpret` の有無によらず同じである。
- `I2`: 構文の誤りのない入力では、JSON の `cst` を `debugTree` と同じ書式に戻した文字列は、`--format cst` の出力と同じである。
- `I3`: どのノードについても、`range.start.offset` は `range.end.offset` 以下である。子のあるノードでは、先頭の子の開始がノードの開始に、隣どうしの前の子の終わりが次の子の開始に、最後の子の終わりがノードの終わりに一致する。子のないノードでは、開始と終わりが等しい。トークンの `text` を UTF-8 にしたバイト数は、範囲のバイト数に等しい。
- `I4`: `%syntax` のない文法で、`ast` は、型注釈とアクションのない規則の値について、[ADR 0075](0075-generated-types-for-rules-without-actions.md) の型の構築子の名前と引数の並びに一致する。型注釈かアクションを持つ規則の値は `null` である。`%syntax` の文法では、`ast` は `null` である。
- `I5`: JSON を書いた実行について、終了状態が 0 であることと、`errors` が空であることは同値である。`errors` が空でなければ、`ast` は `null` である。
- `I6`: JSON を書いた実行の標準出力は、改行を一つ付けた一つの JSON の値であり、RFC 8259 の JSON として読める。
- `I7`: 構文の誤りのない入力では、コンパイルの経路の `ast` は、`parseRecover` の値から作っても `parse` の値から作っても同じである。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空の入力を受理する文法と空の入力 | 子のない開始規則のノード、範囲は 0..0、`errors` は空、終了状態 0 | I3, I5, I6 |
| `exprGrammar`（`parse-cst.txt` の文法、ラベルなし）と入力 `1 + 22 + 333` | `cst` を戻すと `parse-cst.txt` と同じ。`ast` は `null`（開始規則が型注釈を持つ） | I2, I4 |
| `Generated.hpeg` と、受理する入力 | `ast` は生成した型の形 | I4, I7 |
| `exprGrammar` で、途中に解釈できない文字を一つ足した入力 | 根は入力全体を持つ `ERROR` のノード、`errors` は一つ、`ast` は `null`、終了状態 1 | I3, I5 |
| 回復の規則を持つ文法で、ラベルの位置が失敗する入力 | 開始規則のノードの中に `ERROR` のノード、`errors` は一つ以上、終了状態 1 | I3, I5 |
| アクションを持つ規則が開始規則の文法 | `ast` は `null`、`cst` は出す | I4 |
| 生成した型の引数に型注釈の規則の値と、そのリストが現れる文法 | その引数は `null`、リストは要素の数だけ `null` を並べた配列、ほかの引数は出す | I4 |
| `?` と `*` の値を持つ型を生成する規則 | `Maybe` は `null` か値、リストは配列 | I4 |
| `%syntax` の文法 | `ast` は `null`、`cst` は出す | I4 |
| 多バイト文字（`あ`）、タブ、改行を含む入力を、`%tabstop 4` を書いた文法で | `offset` はバイト、`column` はコードポイントで数え、タブも一つと数える | I3 |
| `%token` 規則を持つ文法 | その規則のトークンの `type` は `"token"`、`kind` は規則の名前 | I2, I3 |
| バイト順マークで始まる入力 | 位置はバイト順マークの後から数える | I3 |
| 不正な UTF-8 を含む入力 | JSON を書かず、`not UTF-8 (at byte n)` の文言を標準エラーに出し、終了状態 1 | I6 |
| `--interpret` の有無だけを変えた同じ文法と入力（上の各行のうち `%env` のないもの） | 同じ標準出力と終了状態 | I1 |

## 受けいれ条件

- `A1`: `peg-hs parse --help` が `--format json` を示す。
- `A2`: 仕様書と README が `--format json` と JSON の形を書いている。
- `A3`: [ADR 0090](0090-grammar-interpreter-without-ghc.md) のステータスが上の `part` の付く `superseded` になり、`adr-guard check-status` が通る。

## テスト設計

先に書き、いまの実装で失敗させる。

- `ADR 0105 I2, I4: …` の名前で、`peg-cli` のゴールデンのテストに `--format json` の出力を加える。`exprGrammar` の出力を `parse-json.txt` に、`Generated.hpeg` の出力を `parse-json-generated.txt` に置く。I2 は、JSON を `debugTree` の書式に戻すテスト用の関数で `parse-cst.txt` と比べる。
- `ADR 0105 I1: …` の名前で、`--interpret` の有無で標準出力と終了状態が同じことを、不変条件の表の各行の文法と入力で確かめる。コンパイルに GHC を使うので、[ADR 0090](0090-grammar-interpreter-without-ghc.md) の GHC の要るテストと同じく CI の Haskell のジョブで動かす。対象は固定した文法の組とし、ランダムな文法はコンパイルしない。
- `ADR 0105 I1, I4: …` の名前で、peg-codegen の `Agreement.hs` に、インタプリタの新しい入口の値と、生成したモジュールの `parseRecover` の値を JSON にしたものが一致することを、`Generated`、`GeneratedNames`、`GeneratedPlain` とラベルのある fixture で確かめる。コミットしている fixture のモジュールは `peg-hs gen` の出力で JSON の関数を持たないので、`scripts/regen-fixtures.sh` に、回復する入口と JSON の関数の選択肢を付けて生成したテスト用のモジュールを加える。I7 のテストも、このモジュールを使う。
- `ADR 0105 I3, I5, I6: …` の名前で、不変条件の表の各行について、出力を peg-lsp の `parseJson` で読み、範囲の並びと終了状態を確かめる。入力は、JSON の深さが 256 を超えない大きさにする。
- `ADR 0105 I3, I5, I6: …` の名前で、インタプリタの経路について QuickCheck の性質テストを書く。既存の CST の一致の性質テストの生成器で文法の変異と入力を作る。
- `ADR 0105 I7: …` の名前で、`Generated.hpeg` の生成したモジュールについて、誤りのない入力で `parseRecover` と `parse` の値を JSON にしたものが同じことを確かめる。
- `A1` は `help-parse.txt` のゴールデンで、`A3` は実装のプルリクエストで `adr-guard check-status` と `adr-guard trace` を動かして確かめる。`A2` は、実装のプルリクエストで文書を読んで確かめる。

## トレードオフ

- 型注釈やアクションを持つ規則の値は `null` になるので、手で型を書いた文法では `ast` からほとんど情報が得られない。そうした文法の利用者は `cst` を使う。
- `null` は、`()`、`Nothing`、Haskell を評価しないと決まらない値を区別しない。`Maybe` の中身が評価できない値なら、`Just` も `null` になる。区別が要る利用者は、文法を見て値の型を知る必要がある。
- コンパイルの経路は、`--format json` で二つのモジュールを生成してコンパイルするので、`--format cst` より初回のビルドが遅い。開始規則が型注釈かアクションを持つ文法では AST 用のモジュールを作らない。ビルドの結果はキャッシュする。
- 生成器が出す JSON の関数と、インタプリタが計算する値の、二つの実装を保つ。食い違いは I1 の一致のテストで見つける。
- JSON の書き出しが peg-runtime と peg-lsp の二か所にある。peg-lsp の型は読み取り側のパーサーが生成する型なので、まとめるには peg-lsp のパーサーの組み直しが要る。

## 参考文献

- [ADR 0010](0010-json-conformance.md)：JSON の適合性
- [ADR 0021](0021-error-recovery.md)：誤りの回復
- [ADR 0035](0035-language-server.md)：言語サーバー（aeson に依存しない）
- [ADR 0036](0036-parse-command.md)：`peg-hs parse`
- [ADR 0075](0075-generated-types-for-rules-without-actions.md)：アクションのない規則に型を生成する
- [ADR 0080](0080-fixes-of-the-security-audit-of-2026-11-07.md)：JSON の深さの制限
- [ADR 0090](0090-grammar-interpreter-without-ghc.md)：GHC を使わない文法のインタプリタ
- [ADR 0093](0093-utf8-bytestring-input.md)：UTF-8 のバイト列の入力
- RFC 8259：The JavaScript Object Notation (JSON) Data Interchange Format
