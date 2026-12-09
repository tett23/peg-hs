# ADR 0119: Idris 2 の文法を、Idris 2 のコンパイラのテストで検証する

Status: proposed

## 文脈

[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) は、6 つの言語の文法を、公式のコンパイラのテストコードで、インタプリタの経路で検証すると決めた。
この ADR は、そのうち Idris 2 の文法、版、入力、正解を決める。

Idris は peg-hs の利用者の言語である。
Idris 2 のパーサーは、字下げを構文解析の中で、字句の列の番号を比べて読む。
この形は、peg-hs の `_col` と `Int` の引数の述語と同じ形である。

## 調査した事項

2026-12-09 に調べた。

- 最新のタグは `v0.8.0` (15a3e4e7、2025-10-31) である。
- 字句は `src/Parser/Lexer/Source.idr`、構文は `src/Idris/Parser.idr` にある。字下げの基本の部品は `src/Parser/Rule/Source.idr:497-505` の `ValidIndent` (`AnyIndent`、`AtPos`、`AfterPos`、`EndOfBlock`) である。
- `where`、`do`、`let`、`case`、`with` の塊は、`blockAfter` と `atEnd` で字句の列の番号を比べて読む (`Parser.idr:154`、`681` など)。
- 利用者が宣言する演算子の結合性 (`infixl`、`infixr`、`infix`、`Parser.idr:1570-1572`) は、構文解析の後 (`src/Idris/Desugar.idr`) で使う。構文解析は、演算子の式を平らな並びとして読む。
- 複数行の文字列 `#"""..."""#` の閉じの `#` の数は、開きと等しい (`Source.idr:166-171`)。
- テストは `tests/<群>/<テスト>/` にあり、`run` と `expected` とソースを持つ。`tests/` に `.idr` が 1,252 ファイル (40,684 行) ある。この数は、無視の設定のファイルも含む。
- `tests/idris2/error/perror001` から `perror036` は、構文の誤りのテストである。`Couldn't parse` か `Parse error` を含む `expected` は 9 ファイルである。
- コンパイラに、構文解析だけを行うオプションは無い。`--check` は型検査も行う (`src/Idris/CommandLine.idr:234`)。
- ライセンスは BSD 3-Clause である。

## 実装すること

### 文法

- `conformance/idris2/Idris2.hpeg` に、`src/Idris/Parser.idr` の規則を、できるだけ同じ名前で書く。
- 字下げは、`ValidIndent` と同じく、塊の字下げを `Int` の引数で渡して書く。
  - 塊の最初の要素の `_col` を、塊の字下げとする。
  - 塊の次の要素は、`_col` が塊の字下げと等しい行から始まる。
  - 塊の字下げより右に始まる行は、前の要素の続きとして読む。
  - 塊の字下げより左に始まる行は、塊を閉じる。
- 演算子の式は、演算子と項の平らな並びとして読む。結合性は読まない。
- 複数行の文字列と生の文字列は、開きの `#` を `Int` の引数で数え、閉じの `#` の数を `n == 0` まで減らして合わせる。
- 穴 (`?name`)、`%` で始まる指示、入れ子のブロックコメント `{- -}` を読む。
- `let` の束縛と宣言は、一つの平らな塊として読む (`LetBlock`)。パーサーの入れ子の `letDecl` の塊をそのまま書くと、引数のある規則を通る左再帰の輪になり、peg-hs が拒むためである。
- `with` の引数の数は、`Int` の引数に `100 * (外側の数 + 1) + 数` の形で載せる。インタプリタは掛け算を評価できないので、数は 0 から 4 までを並べて書き、それより深い `with` の入れ子は正確には数えない。
- パーサーの `commit` と `mustWork` は、PEG の後戻りで近似する。失敗が別の構文として読まれてしまう位置だけを、否定の先読みで書く。
- 名前空間つきの名前の最後の部分では、予約語の検査を省く。
- 文法は `%syntax` を付けて書く。

### 入力と正解

- `SOURCE` のコミットは、タグ `v0.8.0` のコミットとする。
- 入力の候補は、`tests/` の全ての `.idr` である。文芸的な `.lidr` は含めない。
- `golden/` のスクリプトは、各候補のテストのディレクトリ (候補の上で `run` のファイルを持つ最も近いディレクトリ) の `build/` を消してから、`idris2 --no-banner --console-width 0 --no-color --timing 2 -p contrib -p network -p test -p linear --check <ファイル>` を動かす。
- 判定は、誤りの文ではなく、時間の計測の行で決める。`ProcessIdr.processMod` は `runParser` の前後で `Parsing FILE` を書き、`runParser` が成功したときだけ `Reading imports` を書く。
  - `Parsing FILE` の後に `Reading imports` があるか、モジュールの名前とファイルの名前が合わないという誤りがあれば、ファイル全体を解析できたので `accept` とする。名前の検査は、解析の後に行われるためである。
  - `Parsing FILE` があり、上のどちらも無ければ `reject` とする。
  - `Parsing FILE` が無い候補 (読み込むモジュールが無いか、読み込んだモジュールが失敗した) は、出力に `Couldn't parse` か `Parse error` を含めば `reject` とし、含まなければ、解析まで届かなかったものとして除く。
- 時間切れの候補は除く。
- `tests/idris2/error/perror001` から `perror036` の候補のうち `accept` に分けたものは、スクリプトが一覧にし、`manifest.tsv` を作る人が出力の文を確かめる。構文の誤りの別の文が見つかれば、照合する文に足す。
- `manifest.tsv` の入口は全て `-` で、群は、`tests/` の下の群の名前である。`tests/Main.idr` の群は `root` とする。

## 実装しないこと

- 利用者が宣言する演算子の結合性の適用。
- 文芸的な `.lidr` のソース。
- 型検査と、エラボレーターのスクリプト (`%runElab`) の実行。

## 不変条件

- I1: `cases/` の `accept` の入力は全て 0 を返し、`reject` の入力は全て 1 を返す。
- I2: `where` の塊の定義を同じ列に揃えた入力を受けいれ、二つ目の定義を一つ目より左で `where` の行の字下げより右から始めた入力を拒む。
- I3: `do` の塊で、塊の字下げより右に始まる行を、前の文の続きとして読む。CST の形で確かめる。
- I4: 宣言していない演算子 `<+>` を含む式を受けいれる。
- I5: `#` が 0 個、1 個、2 個の複数行の文字列を受けいれ、閉じの `#` が足りないものを拒む。
- I6: 三重に入れ子の `{- {- {- -} -} -}` を受けいれる。

境界の入力は次のとおりである。
どれも `cases/` に置く。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空のファイル | accept | I1 |
| `module Main` と `main : IO ()` と `main = pure ()` | accept | I1 |
| `where` の後の二つの定義が同じ列 | accept | I2 |
| `where` の後の二つ目の定義が一つ目より左で、`where` の行の字下げより右 | reject | I2 |
| `do` の中で、次の行に字下げした引数 | accept | I3 |
| `x = a <+> b <+> c` | accept | I4 |
| `"""` で囲んだ文字列、`#"""` と `"""#`、`##"""` と `"""##` | accept | I5 |
| `##"""` の次の行に本文を置き、別の行の `"""#` で閉じたもの | reject | I5 |
| `##"""a"""#` (閉じが開きと同じ行) | reject | I5 |
| `{- {- {- -} -} -}` | accept | I6 |

## 受けいれ条件

- A1: [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) A1 と A2 を、Idris 2 で満たす。
- A2: 記録に、`accept` の数と 0 を返した数、`reject` の数と 1 を返した数を書く。期待と違った `accept` の入力を、最初の構文エラーの期待した記号の集合ごとに数えて挙げる。

## テスト設計

- T1 (I1 から I6): CI の Idris 2 のジョブで、`cases/` の入力を `codes.c` で解析し、ファイル名の期待と比べる。入力の名前は、[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) の `cases/` の形にする。I3 の入力には `cst.json` を置く。
- T2 (A1、A2): [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) T1 から T5。

## 実装の結果

CI のラン 48281463868 (プルリクエスト tett23/peg-hs#191) で、`manifest.tsv` の 1,217 の入力を解析した。

- `golden-idris2.yml` は、候補 1,252 のうち、解析まで届かなかった 35 を除いた。二回の実行 (48256583238 と 48259464063) は、判定を直す前の 1 回目がモジュールの名前の 15 のファイルを `reject` に数えたことのほかは、同じ判定だった。
- `accept` の 1,155 は全て 0 を返し、`reject` の 62 は全て 1 を返した。
- `cases/` の入力は全て期待どおりだった。I5 には、短い閉じが同じ行にある `reject` の入力も置いた。

## トレードオフ

- 演算子の結合性を読まないので、AST の演算子の式は平らな並びになる。利用者が結合性を適用する。
- 正解は `--check` の時間の計測の行と出力の文で決める。読み込むモジュールが見つからない候補は、構文の誤りの文を含まなければ除くので、そうした入力は適合率に数えない。

## 参考文献

- [Idris 2 documentation](https://idris2.readthedocs.io/)
- [idris-lang/Idris2 v0.8.0](https://github.com/idris-lang/Idris2/tree/v0.8.0)
