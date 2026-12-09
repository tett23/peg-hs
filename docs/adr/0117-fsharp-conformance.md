# ADR 0117: F# の文法を、F# のコンパイラのテストで検証する

Status: accepted

## 文脈

[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) は、6 つの言語の文法を、公式のコンパイラのテストコードで、インタプリタの経路で検証すると決めた。
この ADR は、そのうち F# の文法、版、入力、正解を決める。

F# は peg-hs の利用者の言語である。
F# の既定の構文は、字下げで構造を決める (オフサイドの規則)。
コンパイラは、この規則を字句と構文のあいだの段 (`LexFilter.fs`) で、多くの種類の文脈のスタックとして実装している。

## 調査した事項

2026-12-09 に調べた。

- dotnet/fsharp のタグのうち、日付が最も新しいものは `v15.2.405` (4c88e1089d、2026-10-21) である。その `eng/Versions.props` の `FSMajorVersion` は 10、`FSMinorVersion` は 0 で、言語の版は 10.0 である。
- 文法は `src/Compiler/pars.fsy` で、オフサイドの規則は `src/Compiler/SyntaxTree/LexFilter.fs` にある。言語の仕様は fsharp/fslang-spec リポジトリにある。
- 次の数は、2026-12-04 の `main` (775aac5) で数えた。
  - `tests/` に `.fs` が 5,038 ファイル (520,748 行)、`.fsi` が 140 ファイル、`.fsx` が 761 ファイルある。
  - `tests/service/data/SyntaxTree` に `.fs` が 1,027 ファイルあり、それぞれに期待の出力の `.bsl` がある。そこには、わざと不正な入力も含まれる。
  - `<Expects status="error"` を含むファイルは 421、`#light "off"` か `#indent "off"` を含むファイルは 6、`#if` を含むファイルは 253 である。
- 構文解析だけを行う手段として、コンパイラのオプションに `ParseOnly` がある (`src/Compiler/Driver/CompilerOptions.fs`)。FSharp.Compiler.Service には `FSharpChecker.ParseFile` がある。どちらも動かしていない。
- この開発機に `dotnet` は無い。`mise ls-remote dotnet` は 11.0.100 と 11.0.101 を挙げた。
- ライセンスは MIT である (`License.txt:1-4`)。

## 実装すること

### 文法

- `conformance/fsharp/FSharp.hpeg` に、`pars.fsy` の規則を、できるだけ同じ名前で書く。
- オフサイドの規則は、文脈の字下げを `Int` の引数で渡して書く。
  - `let`、`match`、`if`、`fun`、`function`、`try`、`type`、`module`、`namespace`、`do`、`while`、`for`、括弧、計算式の後の最初の字句の `_col` を、新しい文脈の字下げとする。
  - 文脈の中の次の要素は、`_col` が文脈の字下げと等しい行から始まる。
  - `_col` が文脈の字下げより小さい字句は、文脈を閉じる。
  - `LexFilter.fs` が許す字下げの例外 (中置の演算子の左寄せ、`|` の左寄せ、`then` と `else` と `with` の位置など) は、`LexFilter.fs` の規則ごとに書く。
- `#light "off"` の冗長な構文は書かない。
- `#if`、`#else`、`#endif` の行は空白として読み、全ての枝を続けて解析する。
- 型の引数の `<` は、前に空白の無い `<` で始まり、対応する `>` で閉じる型の並びとして先に試し、合わなければ比較の演算子として読む。
- 入れ子のブロックコメント `(* *)` は、再帰の規則で読む。三重引用符の文字列と、`$"..."` の補間の文字列も読む。
- 文法は `%syntax` を付けて書く。

### 入力と正解

- `SOURCE` のコミットは、タグ `v15.2.405` のコミットとする。
- 入力の候補は、`tests/` の全ての `.fs`、`.fsi`、`.fsx` から、`#light "off"` か `#indent "off"` を含むものを除いたものである。
- `golden/` のスクリプトは、FSharp.Compiler.Service の `FSharpChecker.ParseFile` で各候補を解析する。`ParseHadErrors` が偽なら `accept`、真なら `reject` とする。
- FSharp.Compiler.Service の版は 43.13.405 とし、.NET 10 で動かす。タグ `v15.2.405` の `eng/Versions.props` は 43.13.403 を挙げるが、その版は NuGet に無く、43.13.405 が同じリリースの系列でタグと版の合うパッケージである。
- 各候補は、実行ファイルの唯一で最後のファイルとして解析する (`SourceFiles = [| path |]`、`IsExe = true`、`.fsx` では `IsInteractive` も)。`IsExe` が無いと、`namespace` も `module` も宣言しない `.fs` が全て誤り (FS0222) になる。この誤りは、プロジェクトの中のファイルの位置についてのもので、構文についてのものではない。
- 解析が例外で終わった候補と、60 秒を超えた候補は除く。
- インタプリタが 3 GB のメモリで解析を終えられない 6 の候補は、`golden/too-large.txt` に挙げ、理由 `too-large` で除く ([ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) の正解の決まり)。CI の `conformance-fsharp` のランナーが、これらの解析で止まったためである。
- `manifest.tsv` の入口は、`.fsi` では `SignatureFile`、`.fs` と `.fsx` では `-` (開始規則の `ImplementationFile`) である。群は、拡張子 (`fs`、`fsi`、`fsx`) である。
- `FSharp.hpeg` は、`pars.fsy` の二つの入口に合わせ、開始規則 `ImplementationFile` と `%entry` の `SignatureFile` を持つ。

## 実装しないこと

- `#light "off"` の冗長な構文。
- `#if` の条件の評価。
- 型の推論と、名前の解決。
- 型の提供者 (type provider) の静的な引数の評価。

## 不変条件

- I1: `cases/` の `accept` の入力は全て 0 を返し、`reject` の入力は全て 1 を返す。
- I2: `let` の本体を次の行に字下げして書いた入力を受けいれ、本体を `let` と同じ列から始めた入力を拒む。
- I3: `match` の `|` を `match` と同じ列に置いた入力を受けいれる。
- I4: `f<int> x` を型の引数として、`a < b && c > d` を比較として読む。CST の形で確かめる。
- I5: 三重に入れ子の `(* (* (* *) *) *)` を受けいれる。
- I6: `#if X` と `#else` と `#endif` で囲んだ二つの枝の両方が正しい入力を受けいれる。

境界の入力は次のとおりである。
どれも `cases/` に置く。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 空のファイル | accept | I1 |
| `let x = 1` | accept | I1 |
| `let f x =` の次の行に字下げした `x + 1` | accept | I2 |
| `let f x =` の次の行に字下げしない `x + 1` | reject | I2 |
| `match x with` の次の行に同じ列の `\| 1 -> 2` | accept | I3 |
| `let y = f<int> x` | accept | I4 |
| `let b = a < b && c > d` | accept | I4 |
| `(* (* (* *) *) *)` | accept | I5 |
| `(* (* *)` | reject | I5 |
| `#if X` の枝と `#else` の枝に別の `let` | accept | I6 |

## 受けいれ条件

- A1: [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) A1 と A2 を、F# で満たす。
- A2: 記録に、`accept` の数と 0 を返した数、`reject` の数と 1 を返した数を、拡張子ごとに書く。期待と違った `accept` の入力を、最初の構文エラーの期待した記号の集合ごとに数えて挙げる。

## テスト設計

- T1 (I1 から I6): CI の F# のジョブで、`cases/` の入力を `codes.c` で解析し、ファイル名の期待と比べる。入力の名前は、[ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) の `cases/` の形にする。I4 の入力には `cst.json` を置く。
- T2 (A1、A2): [ADR 0114](0114-conformance-of-six-languages-with-the-interpreter.md) T1 から T5。

## 実装の結果

CI のラン 48281463868 (プルリクエスト tett23/peg-hs#191) で、`manifest.tsv` の 5,804 の入力を解析した。

- `accept` の 5,090 のうち 4,898 が 0 を返し、`reject` の 714 のうち 567 が 1 を返した。11 の入力は UTF-8 でなく、2 を返した。そのうち 10 は `accept`、1 は `reject` である。
- 0 を返さなかった `accept` の入力の主な原因は、閉じの括弧などを文脈の字下げより左に置く書き方 (undentation)、UTF-8 でない入力、スライスの `^1` の添字である。
- 0 を返した `reject` の入力 146 のうち 74 は `tests/service/data/SyntaxTree` のもので、回復のための意図した誤りを含む。
- `cases/` の入力は全て期待どおりだった。

## トレードオフ

- `LexFilter.fs` の文脈のスタックを、`Int` の引数と `_col` で書く。文脈の種類ごとの例外の全てを書けるかは確かめていない。書けなかった例外は、記録の期待と違った入力に表れる。
- `#if` の全ての枝を続けて解析するので、枝を合わせて初めて正しくなる入力 (枝の中で括弧を開いて外で閉じるものなど) は拒む。
- peg-hs は UTF-8 だけを読むが、FSharp.Compiler.Service は UTF-16 と Latin-1 のファイルも読む。UTF-8 でない `accept` の入力は 2 を返し、受けいれられない。
- `too-large` の 6 の入力は、インタプリタの資源の都合で除くので、記録の割合に入らない。

## 参考文献

- [The F# Language Specification](https://fsharp.github.io/fslang-spec/)
- [F# code formatting guidelines: offside rule](https://learn.microsoft.com/dotnet/fsharp/language-reference/code-formatting-guidelines)
- [dotnet/fsharp v15.2.405](https://github.com/dotnet/fsharp/tree/v15.2.405)
