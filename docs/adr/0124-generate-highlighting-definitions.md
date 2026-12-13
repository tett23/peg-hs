# ADR 0124: hpeg から TextMate と tree-sitter のハイライトの定義を生成する

Status: superseded-pending [{"part":"TextMate の変換可否とラベル付き失敗、I1・I7 および対応するテスト設計","by":["docs/adr/0130-limit-textmate-equivalence-to-supported-inputs.md"],"kind":"replace"}]

## 文脈

peg-hs は、`.hpeg` の文法から Haskell のパーサー、C のライブラリ、wasm のパーサーを作る。
しかし、その文法で書かれた言語をエディタで色分けする定義は、手で書いている。
手で書いた定義は文法と別に保守することになり、文法を変えると色分けがずれる。
`.hpeg` の記法自身の定義 (`editors/`) も、自己記述の文法とは別に手で書いている ([ADR 0034](0034-syntax-highlighting.md))。

この ADR は、`.hpeg` の文法から、TextMate の文法と tree-sitter の文法とクエリを生成する機能と、サブコマンド `peg-hs highlight` を足す。
色分けの対象は字句 (キーワード、文字列、コメントなど) と、別の言語の埋め込みに限り、構文の木の構造には立ち入らない。

最初の利用者は `.hpeg` の記法自身である。
自己記述の文法から `.hpeg` の定義を生成し、`editors/` の手書きの色分けを置き換える。
自身で試して足りないものが見つかれば、ほかの文法に勧める前に、新しい ADR で直す。

この ADR は、[ADR 0034](0034-syntax-highlighting.md) の次の決定を置き換える。

- 字句の分類の表 (手書きの定義が、どの字句をどのスコープで塗るか)
- 三つの文法のずれを、自己記述の文法の構文木との一致で確かめること
- tree-sitter の畳み込み、字下げ、locals のクエリを置くこと

## 調査した事項

調べたのは origin/main の 48c538d である。

### CLI

- サブコマンドの一覧は `commands = [genCommand, fmtCommand, lintCommand, labelCommand, lspCommand, parseCommand, testCommand, ffiCommand]` である (packages/peg-cli/app/Main.hs:23)。
- 一覧の表示は、名前を `replicate (8 - length (cmdName c)) ' '` で 8 桁にそろえる (Main.hs:29)。
- サブコマンドは `data Command = Command` の値で定める (packages/peg-cli/app/Options.hs:20)。
- 書き出しの形は二つある。`gen` は `-o FILE` に一つのファイルを書き、`ffi` は `-o DIR` に複数のファイルを書く。

### 記法の字句の分類

- ディレクティブは 19 個ある (docs/syntax.en.md:95-113)。ハイライトの種類やスコープを指すものは無い。
- 字句に近い分類は `%token` と `%trivia` だけである (syntax.en.md:104-105)。
- [ADR 0019](0019-lossless-syntax-tree.md) は、`%token` を「識別子、数、空白、コメントのような字句の規則に付ける」と書く (0019:33)。

### 今あるハイライト

- LSP の意味のトークンは、`.hpeg` の記法自身の字句にだけ付く。種類は `Peg.Grammar.Highlight` の `data HighlightKind` の固定の分類から決まる (packages/peg-grammar/src/Peg/Grammar/Highlight.hs:33)。
- `editors/` には、`.hpeg` の記法自身の定義が手書きである。
  - TextMate: `editors/textmate/hpeg.tmLanguage.json` と、その写しの `editors/vscode/syntaxes/hpeg.tmLanguage.json`
  - tree-sitter: `editors/tree-sitter-hpeg/` の `grammar.js`、`src/scanner.c` (手書き)、`src/parser.c` (生成してコミット)、`queries/` の `highlights.scm`、`injections.scm`、`folds.scm`、`indents.scm`、`locals.scm`、`test/corpus/notation.txt`、`test/highlight/`
- CI は、`editors/` で `npm test` を動かし、`git diff --exit-code -- tree-sitter-hpeg/src` で `parser.c` が最新かを確かめる (.github/workflows/ci.yml:719-720)。
- `scripts/pack-editors.sh` は、配布物に入れるファイルを列挙している。
- 利用者の文法から TextMate や tree-sitter の定義を作る案は、どの ADR、仕様書、README にも無い。

### 自己記述の文法

`.hpeg` の記法自身の文法は `packages/peg-grammar/grammar/Peg.hpeg` である。
`scripts/regen-fixtures.sh` は、ここから既定の記法のパーサー `SelfHosted.hs` を生成する (regen-fixtures.sh:16)。
構文木の変種 `grammar/PegSyntax.hpeg` は手で直さない。
`regen-fixtures.sh` が、`Peg.hpeg` に sed をかけ、`grammar/SyntaxVariant.txt` を足して作り直す (regen-fixtures.sh:19-21)。
`SyntaxVariant.txt` は、`%syntax`、`%token`、`%trivia`、`%recover` などのディレクティブを持つ。
変種を分けるのは、構文木の入口が型付きの値の入口より約 65% 遅く、既定のパーサーには使わないためである ([ADR 0032](0032-grammar-formatter.md):30-31)。
`Peg.hpeg` には `%token` が無い。

[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の検査は、`Peg.hpeg` のファイルそのものも読む。
`git grep -l 'Peg.hpeg\|PegSyntax.hpeg' origin/main -- verification` は 24 ファイルを返す (`ConcreteFileCertificates.lean`、`FileTops.lean`、`CheckItemSources.lean`、`check-file-items.sh` など)。

規則の形は次のとおりである (行は Peg.hpeg。PegSyntax.hpeg でも同じ行にある)。

- 字句の規則の多くは、一文字を読んで意味の述語で確かめる形である。
  - `SpaceChar <- c:$. &{ isSpace (firstChar c) } { () }` (:166)
  - `IdentStart` と `IdentChar` (:175、:177)。述語の関数は `isIdentStart c = isAlpha c || c == '_'` と `isIdentChar c = isAlphaNum c || c == '_' || c == '\''` で (packages/peg-grammar/src/Peg/Grammar/Assemble.hs:48-53)、Unicode の文字を含む。
- `Comment <- '#' (!'\n' .)*` (:168) は、述語を含まない。
- `Verbatim <- '%{' l:Here b:$(!'}%' .)* ('}%' ^verbatim) ...` (:181)
- `Action <- '{' l:Here c:$ActionCode ('}' ^action) ...` (:314)。`ActionCode <- HsPart*` (:327) で、`HsPart` は `HsNested / HsString / HsChar / HsIdent / ![()\[\]{}"'] .` である (:332-336)。`HsNested` は三種の括弧の入れ子である (:340-342)。
- 述語の Haskell (`PredCode`、:317)、引数 (`ArgChunk`、:324)、型 (`TypeText <- ty:$(!'\n' .)* ...`、:201) も Haskell の断片である。

`Peg.hpeg` を変えると、生成した自己記述のパーサー (`SelfHosted.hs`、`SelfHostedNoLabels.hs`) も変わる。

### Lua と JSON の文法の `%token`

- `conformance/json/Json.hpeg` には `%token` が無い (`grep -c '^%token'` が 0)。
- `conformance/lua/Lua.hpeg` の `%token` は `Name`、`Numeral`、`LiteralString`、`Ws`、`Comment` である (:8-12)。`LiteralString` と `Comment` は `LongBracket <- '[' LongOpen(0)` (:263) を通り、引数を持つ規則に達する。

### 文法の式

`Expr` の構成子は次のとおりである (packages/peg-grammar/src/Peg/Grammar.hs:207-236)。

- 文字列と文字クラスと任意の一文字: `ELit`、`EClass`、`EAny`
- 規則の参照 (引数を持てる): `ERef`
- 括弧つきの選択: `EGroup`
- 繰り返しと省略: `EStar`、`EPlus`、`EOpt`
- 先読み: `EAnd`、`ENot`
- 取り込みとラベル: `ECapture`、`ELabel`。`ELabel` は、中の式が失敗するとラベルを throw する (Grammar.hs:225)。
- 意味の述語 (`_col` と `_env` を含む): `EPred`
- 雛形の呼び出し: `ETemplate`
- 値の捨て (記法には出ない): `EDiscard`

式を正規表現や別の文法の形に変えるコードは、今は無い (peg-codegen と peg-grammar の `regex` の検索で、LSP のトークンの型の名前 "regexp" だけが当たる)。

### 確かめていない事柄

次の事柄は、私の知識にもとづく前提であり、実装の前に確かめる (テスト設計の T6、T7)。
以下の節でこれらに頼る文には、(未確認 U1) のように番号を添える。

- U1: TextMate の文法の `match` は、一行の中でだけ照合される。行をまたぐ字句は `begin` と `end` で書き、その中に `patterns` を入れ子にできる。
- U2: vscode-textmate が使う Oniguruma は、強欲な繰り返し (`*+`)、後戻りしない括弧 (`(?>...)`)、先読み (`(?=...)`、`(?!...)`) を持つ。これらで、PEG の順序つきの選択と後戻りしない繰り返しと同じ意味になる。
- U3: Oniguruma で改行を含む任意の一文字は `[\s\S]` で書ける。
- U4: `begin` と `end` の規則では、各位置で `end` が `patterns` より先に試される。
- U5: `begin` と `end` の規則は、`contentName` と別の文法の `include` (`source.haskell` など) で、中身を別の言語として色分けできる。
- U6: tree-sitter の `grammar.js` の正規表現は先読みを持たない。外部のスキャナー (`src/scanner.c` と `externals`) で、C の関数として字句を照合できる。
- U7: tree-sitter の `injections.scm` で、ノードの中身を別の言語として色分けできる。

## 実装すること

### ハイライトの種類

ハイライトの種類は、次の 10 個と `embed` に固定する。
TextMate のスコープの末尾には、言語の名前 (後述の `--name`) を付ける。

| 種類 | TextMate のスコープ | tree-sitter の捕捉 |
| --- | --- | --- |
| `keyword` | `keyword.control` | `@keyword` |
| `string` | `string.quoted` | `@string` |
| `comment` | `comment` | `@comment` |
| `number` | `constant.numeric` | `@number` |
| `constant` | `constant.language` | `@constant` |
| `operator` | `keyword.operator` | `@operator` |
| `punctuation` | `punctuation` | `@punctuation` |
| `type` | `entity.name.type` | `@type` |
| `function` | `entity.name.function` | `@function` |
| `variable` | `variable` | `@variable` |

`embed 言語` は、規則の中身を別の言語として色分けする (後述の「囲みの規則」)。
`言語` は英小文字、数字、`_` で書く。

### `%highlight` のディレクティブ

`%highlight 規則 種類` か `%highlight 規則 embed 言語` で、規則に種類を付ける。

- 次のときは、文法のエラーとする。種類が上の表に無い。規則が無い。同じ規則に二度付けた。`embed` を囲みの規則でない規則に付けた。
- `%highlight` は、ハイライトの定義の生成のほかの振る舞い (生成する Haskell、インタープリター、LSP) を変えない。
- `peg-hs fmt` と LSP の記法のハイライトは、`%highlight` をほかのディレクティブと同じく扱う。

### 名前からの推測

`%highlight` を持たない `%token` の規則には、規則の名前から種類を推測する。
名前を大文字の位置と `_` で語に分け、各語を小文字にする (`LineComment` は `line` と `comment`)。
次の表を上から照らし、語のどれかと一致する最初の行で種類を決める。
どれにも一致しなければ、色を付けない。

| 語 | 種類 |
| --- | --- |
| `comment` | `comment` |
| `string` | `string` |
| `keyword`、`reserved` | `keyword` |
| `number`、`numeral`、`integer`、`float`、`decimal` | `number` |
| `operator` | `operator` |
| `punctuation` | `punctuation` |

`%token` でない規則の名前からは推測しない。
推測の表は字句の規則の名前の慣習に合わせたもので、構文の規則 (`Type`、`Function` など) に当てると、構文の木の単位を一つの色で塗ってしまうためである。
推測では `embed` は付かない。

### 対象の規則の順

ハイライトの対象の規則は、`%highlight` を付けたものと、推測で種類が決まったものである。
対象の規則は、文法のファイルで規則を定義した位置の順に並べる。
`%import` したライブラリの規則は、文法のファイルの規則の後に、`%import` の行の順に並べる。

### 近似の式

対象の規則は、元の式を次のとおりに変えた近似の式として照合する。

- 引数を持たない `ERef` は、参照の先の規則の近似の式に置き換える。この節と次の節の条件は、置き換えた後の式で判定する。
- 意味の述語 `EPred` は、否定 (`ENot`) の中に偶数回 (0 回を含む) 入っているところでは常に失敗し、奇数回入っているところでは常に成功するものとする。
- `ELabel` の中の式が失敗したときは、ラベルを throw する代わりに、その位置での対象の規則の照合を失敗にする。
- `ECapture`、`EDiscard`、束縛、アクションは、照合に影響しないので、中の式だけを見る。

述語を含まない規則では、近似の式は元の規則と同じ入力で成功し、同じ長さを消費する。
述語を含む規則では、近似の式と元の規則の結果は違うことがある。
変換のときに、述語を落とした対象の規則を警告で一覧にする。

近似の式で次のどれかに当たる規則は変換できない。
`%highlight` を付けたものはエラーとし、推測で選んだものは警告を出して対象から外す。

- 引数を持つ `ERef` か、`ETemplate` を含む。
- 囲みの規則 (次の節) を通らずに、規則が自分に戻る再帰を持つ。
- 一文字以上を消費して成功する入力が無い。

### 囲みの規則

近似の式から、一文字も消費しない部分 (`Here` のように空にだけ当たる規則への参照) を除いて、次の形になる規則を、囲みの規則と呼ぶ。

- `開き (P1 / P2 / ... / Pn)* 閉じ`
- `開き` と `閉じ` は、改行を含まない文字列である。ラベルで包まれていてもよい。
- 各 `Pi` は、変換できる式か、囲みの規則への参照か、囲みの規則への参照の選択である。

囲みの規則は、再帰を持ってよい (括弧の入れ子など)。
たとえば、`Action` (Peg.hpeg:314) は、`ActionCode` と `HsPart` を置き換えると `'{' (HsNested / HsString / HsChar / HsIdent / ![()\[\]{}"'] .)* '}'` になり、この形である。
`HsNested` の三つの選択肢も、それぞれこの形である。

### 字句の照合の意味

文書の色分けは、次の手順で決める。

1. 位置 0 から始める。
2. その位置で、対象の規則を並べた順に近似の式として照合し、最初に一文字以上を消費して成功した規則の種類で、消費した範囲を塗る。位置をその範囲の終わりに進める。
3. どの規則も成功しなければ、その一文字を塗らずに、位置を一文字進める。
4. 文書の終わりまで繰り返す。

囲みの規則が成功したときは、範囲の中に、各 `Pi` が対象の規則として当たった範囲を入れ子にして書く。
`embed` の規則が成功したときは、`開き` と `閉じ` を `punctuation` で塗り、その間を `embed:<言語>` の範囲とする。
`embed` の規則の中では、`Pi` の範囲を書かない。
この手順を、生成する定義の正解とする。

一文字ずつ進めるので、識別子の規則が対象に無い文法では、語の途中のキーワードの綴りも塗られる (`diff` の中の `if`)。
識別子の規則を対象に入れ、キーワードより先に並べれば、識別子として先に消費されるので避けられる。

### TextMate の文法

近似の式を、Oniguruma の正規表現に次のとおり写す (未確認 U2、U3)。

| 式 | 正規表現 |
| --- | --- |
| 文字列 | 正規表現の記号を逃がした文字列 |
| 文字クラス | `[...]` |
| `.` | `[\s\S]` |
| 並び | 並べたもの |
| 選択 `a / b` | `(?>a\|b)` |
| `e*`、`e+`、`e?` | `(?:e)*+`、`(?:e)++`、`(?:e)?+` |
| `&e`、`!e` | `(?=e)`、`(?!e)` |
| 常に失敗、常に成功 | `(?!)`、空 |

ラベルの throw を照合の失敗とする意味は、そのまま正規表現の失敗になる。

囲みの規則は、`begin` に `開き`、`end` に `閉じ`、`patterns` に各 `Pi` を写す (未確認 U1、U4)。
`embed` の規則は、`patterns` に `Pi` を置かず、`contentName` と `source.<言語>` の `include` を置く (未確認 U5)。

`match` は一行の中で照合されるので (未確認 U1)、囲みの規則でなく、改行にかかりうる規則は TextMate に変換できない。
改行にかかりうる規則とは、近似の式が改行を消費しうるもの (改行を含む文字列、改行に当たる文字クラス、`.` など) である。
TextMate に変換できる規則とは、変換できる規則のうち、囲みの規則か、改行にかかりえない規則である。
TextMate に変換できない対象の規則は、`%highlight` を付けたものならエラーとし、推測で選んだものなら警告を出して TextMate の文法から外す。
tree-sitter の出力には含める。

出力は `<名前>.tmLanguage.json` の一つのファイルである。
`scopeName` は `source.<名前>`、`patterns` は対象の規則を並べた順に置く。

### tree-sitter の文法

tree-sitter の出力は、字句の水準の文法である。
構文の木は作らず、文書を字句の並びとして読む。

- `grammar.js`: 根の規則を、対象の規則の字句と、どれにも当たらない一文字の字句の繰り返しにする。対象の規則の字句は `externals` で宣言する。囲みの規則は、開き、中身、閉じの字句にする。
- `src/scanner.c`: 外部のスキャナー。近似の式を、並べた順に照合する C の関数を生成する (未確認 U6)。
- `queries/highlights.scm`: 字句の種類を捕捉の名前に写す。
- `queries/injections.scm`: `embed` の中身の字句を、`injection.language` に `言語` を置いて埋め込む (未確認 U7)。

`src/parser.c` は peg-hs が作らない。
利用者は、出力したディレクトリで `tree-sitter generate` を動かして作る。

### サブコマンド

`peg-hs highlight GRAMMAR` を足す。

- `--format textmate|tree-sitter|ranges`: 出力の形。既定は無く、必ず指定する。
- `--name NAME`: 言語の名前。既定は、文法のファイルの名前から拡張子を除き、小文字にしたもの。英小文字、数字、`_` 以外を含めばエラーとする。
- `-o, --output PATH`: `textmate` はファイル、`tree-sitter` はディレクトリ。既定は、`textmate` が `<名前>.tmLanguage.json`、`tree-sitter` が `tree-sitter-<名前>/` である。
- `--input FILE`: `ranges` でだけ使い、必ず指定する。「字句の照合の意味」の手順で、`FILE` の色分けを `開始 終了 種類` の行で標準出力に書く。範囲は UTF-8 のバイトの位置で数え、開始の順に、同じ開始なら長い順に並べる。生成した定義を確かめる正解として使う。
- `ranges` に `-o` を与えたとき、`textmate` か `tree-sitter` に `--input` を与えたとき、`ranges` に `--input` が無いときは、使い方の誤りとして終了コード 2 で終わる。

対象の規則が一つも無ければ、`textmate` と `tree-sitter` はエラーとする。

一覧の表示の幅を、最も長いサブコマンドの名前に合わせて広げる。
`highlight` は 9 文字で、今の 8 桁の幅に収まらないためである。

### `.hpeg` 自身への適用

実装は、次の順で進める。

1. `peg-hs highlight` を `Peg.hpeg` に当て、変換できない規則と、述語を落とした規則を一覧にする。一覧をプルリクエストに書く。
2. `grammar/Peg.hpeg` の規則を、パーサーの振る舞いを変えずに書き直す。一文字の述語の規則は、ASCII の文字クラスの選択肢を先に置く (`IdentStart <- [A-Za-z_] / c:$. &{ isIdentStart (firstChar c) } { () }` の形)。PEG の選択は前から試し、ASCII の文字は述語でも受けいれられるので、受けいれる入力と消費する長さは変わらない。
3. `grammar/Peg.hpeg` に `%highlight` を足す。名前からの推測は `%token` に頼り、`Peg.hpeg` には `%token` が無いので、色を付ける規則は全て `%highlight` で明示する。I7 により、`%highlight` は `SelfHosted.hs` を変えない。sed で作る `PegSyntax.hpeg` にも同じ行が写るが、これも生成物を変えない。`Action` と `Verbatim` には `embed haskell` を付ける。
4. 書き直しで振る舞いが変わらないことを、今あるテスト (自己記述のパーサーと生成物の比較を含む) で確かめる。
5. `peg-hs highlight --name hpeg` で生成した TextMate の文法で、`editors/textmate/hpeg.tmLanguage.json` と `editors/vscode/syntaxes/hpeg.tmLanguage.json` を置き換える。
6. `peg-hs highlight --name hpeg` で生成した tree-sitter の文法で、`editors/tree-sitter-hpeg/` の `grammar.js`、`src/scanner.c`、`queries/highlights.scm`、`queries/injections.scm` を置き換える。`src/parser.c` は、今までどおり `tree-sitter generate` で作ってコミットする。
7. `queries/folds.scm`、`queries/indents.scm`、`queries/locals.scm`、`test/corpus/notation.txt` を消す。字句の水準の文法には、これらが指す構文のノードが無いためである。`test/highlight/` は、生成した捕捉に合わせて直す。
8. `scripts/pack-editors.sh` と `editors/test/pack.txt` から、消したファイルを除く。
9. `scripts/regen-fixtures.sh` に、5 と 6 の生成を足す。`parser.c` の生成は、今までどおり `editors/` の `npm test` に任せる。
10. `editors/test/` を直す。`consistency.test.js` と `queries.test.js` のうち、構文のノードを前提にするものは、I1 と I2 のテストに置き換える。
11. `editors/README.md` に、定義を生成していることと、生成し直す手順を書く。

1 の一覧で、2 と 3 では足りない字句が見つかれば、5 より先に進まず、新しい ADR で直す。

### 文書

仕様書の二つの版と、記法の解説の二つの版 (`docs/syntax.md`、`docs/syntax.en.md`) に、`%highlight`、推測の表、近似の式、囲みの規則、`peg-hs highlight` を書く。
README の二つの版の CLI の一覧に `highlight` を足し、エディタの節に、`.hpeg` の定義を生成していることを書く。
採択のときに、[ADR 0034](0034-syntax-highlighting.md) のステータスに、「文脈」の節で挙げた部分をこの ADR が置き換えたことを記録する。

## 実装しないこと

- 構文の木の構造の色分け (規則の入れ子や、構文の位置で色を変えること)。PEG の順序つきの選択、先読み、意味の述語は、tree-sitter の LR の文法にそのまま写せない (推測)。
- `.hpeg` の tree-sitter の畳み込み、字下げ、locals のクエリ。
- 述語、引数、型の Haskell の断片の埋め込み。`PredCode` の開きの `&{` は別の規則にあり、型は行の終わりまでで、どちらも囲みの規則でない。
- 種類の表に無い、利用者の定めるスコープや捕捉の名前。
- 意味の述語の変換。近似の式で落とす。
- 引数を持つ規則と雛形の変換。
- LSP が、利用者の文法で書かれた文書に意味のトークンを返すこと。
- `tree-sitter generate` を peg-hs から動かすこと。

## 不変条件

- I1: TextMate に変換できる対象の規則と、囲みの規則の外の範囲が改行をまたがない文書について、生成した TextMate の文法で vscode-textmate が付けたスコープの範囲と種類は、`--format ranges` の出力と一致する。
- I2: 変換できる対象の規則と、任意の文書について、生成した tree-sitter の文法で `tree-sitter highlight` が付けた範囲と種類は、`--format ranges` の出力と一致する。埋め込みの範囲は、`injections.scm` が捕捉する範囲と一致する。
- I3: `--format ranges` の二つの範囲は、重ならないか、一方が他方を含む。範囲は開始の順に、同じ開始なら長い順に並び、各範囲は一文字以上である。
- I4: 同じ文法と同じオプションからは、同じバイト列の出力を作る。
- I5: 引数を持つ `ERef`、`ETemplate`、囲みの規則を通らない再帰のどれかを含む `%highlight` の規則は、エラーになる。
- I6: `%highlight` を持たない `%token` の規則の種類は、名前の語のどれかと一致する推測の表の最初の行で決まる。`%token` でない規則には、推測で種類が付かない。
- I7: `%highlight` を足しても消しても、`peg-hs gen` の出力と、`peg-hs parse --interpret` の結果は変わらない。
- I8: 述語を含まない対象の規則では、近似の式と元の規則は、同じ入力で成功し、同じ長さを消費する。
- I9: `editors/` の peg-hs が生成したファイルは、`Peg.hpeg` から `peg-hs highlight --name hpeg` で生成し直したものと、バイト列で同じである。
- I10: 次の入力は、終了コード 1 で終わり、標準エラーに理由と規則の名前を書く。`%highlight` の種類が表に無い。規則が無い。同じ規則に二度付けた。`embed` を囲みの規則でない規則に付けた。TextMate に変換できない規則に `%highlight` を付けて `--format textmate` を動かした。対象の規則が無い。`--name` が英小文字、数字、`_` 以外を含む。
- I11: 推測で選んで対象から外した規則と、述語を落とした規則は、標準エラーに警告として名前を書き、出力は作る。

境界の入力は次のとおりである。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空の文書 | 範囲は無い | I1, I2, I3 |
| 対象の規則に一文字も当たらない文書 | 範囲は無い | I1, I2, I3 |
| 一文字の文書で、一文字の規則に当たる | 範囲が一つ | I1, I2, I3 |
| 二つの規則が同じ位置で成功する | 先に並んだ規則の種類 | I1, I2 |
| `"if"` と `"iff"` の選択で、文書が `iff` | `if` で確定し、`f` は塗らない | I1, I2, I8 |
| `[a-z]*` の後に `"a"` が続く規則と文書 `aa` | 成功しない (繰り返しが後戻りしない) | I1, I2, I8 |
| `"/*" (!"*/" .)* "*/"` で、改行をまたぐコメント | 一つの範囲 | I1, I2 |
| 入れ子の括弧 `{ a { b } c }` を囲みの規則で読む | 外側の範囲の中に、内側の囲みの範囲 | I1, I2, I3 |
| `embed haskell` の規則で、改行を含む `{ x\n+ 1 }` | `{` と `}` が `punctuation`、間が `embed:haskell` | I1, I2, I3 |
| 改行を含む文字列の規則に `%highlight` で `--format textmate` | エラー | I10 |
| 同じ規則で `--format tree-sitter` | 出力する | I2 |
| 囲みの規則でない自分への参照に `%highlight` | エラー | I5, I10 |
| `!(c:$. &{ p })` を含む規則 | 否定の中の述語は成功とみなし、`!` は失敗 | I11 |
| ラベルつきの `('}' ^action)` で、`}` が無い | その位置の照合が失敗 | I1, I2 |
| 述語だけの規則 `c:$. &{ p }` に `%highlight` | 一文字以上を消費する入力が無いのでエラー | I10 |
| `%highlight` の種類が `keywords` | エラー | I10 |
| `%token LineComment`、`%highlight` なし | `comment` | I6 |
| `%token StringOrKeyword` | `string` (表の上が先) | I6 |
| `%token SpaceChar` | 色を付けない | I6 |
| `%token` でない `Comment` の規則 | 色を付けない | I6 |
| `--format ranges` で `--input` が無い | 終了コード 2 | なし (使い方の誤り) |
| 多バイトの文字を含む文書 | 範囲はバイトの位置 | I3 |

## 受けいれ条件

- A1: 「`.hpeg` 自身への適用」の 1 の一覧を、プルリクエストに書く。
- A2: `Peg.hpeg` を直した後も、今あるテストが全て通る。
- A3: 生成した `.hpeg` の TextMate の文法を VS Code に入れ、リポジトリの `.hpeg` のファイルが色分けされ、アクションと verbatim が Haskell として色分けされることを手で確かめる。置き換える前と後のスクリーンショットをプルリクエストに添える。
- A4: 生成した `.hpeg` の tree-sitter の文法で、`tree-sitter generate` と、リポジトリの全ての `.hpeg` のファイルへの `tree-sitter highlight` が、終了コード 0 で終わる。
- A5: `conformance/json/Json.hpeg` と `conformance/lua/Lua.hpeg` に、`%highlight` を足さずに両方の形で `peg-hs highlight` を動かし、終了コード、対象の規則、外した規則とその理由をプルリクエストに書く。

## テスト設計

- T1 (I3、I5、I6、I8、I10、I11): peg-grammar のテストで、`--format ranges` の手順の関数、推測の関数、近似の式、変換できるかの判定、診断に、境界の表の入力を渡す。I8 は QuickCheck で、述語を含まない小さな文法と入力でも確かめる。名前は `ADR 0124 I3: ...` の形にする。
- T2 (I1): `editors/test/` に、生成した TextMate の文法を vscode-textmate で読み、境界の表の文法と文書と、リポジトリの `.hpeg` のファイルについて、`--format ranges` の出力と比べるテストを足す。生成は CI で `peg-hs highlight` を動かして作る。
- T3 (I2): T2 と同じ文法と文書で、tree-sitter の CLI で `tree-sitter generate` と `tree-sitter highlight` を動かして比べる。
- T4 (I4): 同じ文法で二回生成し、バイト列を比べる。
- T5 (I7): `%highlight` を足した `Peg.hpeg` と、除いたものとで、`peg-hs gen` の出力 (`SelfHosted.hs` と `PegSyntax.hpeg` から作るもの) と、`peg-hs parse --interpret` の結果を比べる。
- T6: 未確認 U1 から U5 を、T2 の境界の入力 (改行をまたぐコメント、`"if"` と `"iff"`、`[a-z]*` の後の `"a"`、入れ子の括弧、`embed`) で確かめる。
- T7: 未確認 U6 と U7 を、T3 の境界の入力で確かめる。
- T8 (I9): CI で `scripts/regen-fixtures.sh` を動かし、`editors/` に差分が無いことを確かめる。
- T9: peg-cli の help の golden (`packages/peg-cli/test/golden/help.txt`) を直し、`help-highlight.txt` を足す。

テストを先に書き、実装の前に失敗することを確かめる。

## トレードオフ

- 字句の水準の色分けなので、同じ綴りの語を構文の位置で塗り分けられない。`.hpeg` では、今の手書きの定義が分けている規則の定義と参照、ディレクティブの引数の種類などを、同じ色で塗ることになる。
- 近似の式は意味の述語を落とすので、述語に頼る字句 (`.hpeg` では ASCII でない識別子) は色が付かない。
- 囲みの規則では、元の規則が拒む入力 (`Action` の中の対応しない `)` など) でも、TextMate は閉じまでを一つの範囲として塗ることがある (未確認 U4 による)。
- `.hpeg` の tree-sitter の畳み込み、字下げ、locals のクエリと、述語、引数、型の Haskell の色分けを失う。
- `Peg.hpeg` の規則の書き直しは、生成した自己記述のパーサーを変える。`%highlight` の行を足すことも、生成物は変えないが、`Peg.hpeg` の行と文字の位置を変える。[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の検査は、生成物の字面と `Peg.hpeg` のファイルそのものを読むので、どちらの変更にも合わせて直す必要が出ることがある。
- 推測は名前の慣習に頼るので、意図しない種類が付くことがある。`%highlight` で上書きできる。
- TextMate と tree-sitter で色分けが違う文法がある。違いは、変換のときに警告かエラーで知らせる。
- tree-sitter の出力は、利用者が `tree-sitter generate` を動かす手間を残す。代わりに、peg-hs は tree-sitter の CLI に依存しない。

## 参考文献

- [ADR 0019](0019-lossless-syntax-tree.md)、[ADR 0032](0032-grammar-formatter.md)、[ADR 0034](0034-syntax-highlighting.md)、[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md)
- [TextMate Language Grammars](https://macromates.com/manual/en/language_grammars)
- [Oniguruma syntax](https://github.com/kkos/oniguruma/blob/master/doc/RE)
- [tree-sitter: Creating parsers, external scanners](https://tree-sitter.github.io/tree-sitter/creating-parsers/4-external-scanners.html)
- [tree-sitter: Syntax highlighting](https://tree-sitter.github.io/tree-sitter/3-syntax-highlighting.html)
