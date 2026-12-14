# ADR 0140: 検査と生成のモデルで、繰り返しのメモ化とハイライトの参照を扱う

Status: accepted-pending

## 文脈

[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の検査 (`verification/check.sh`) は、Haskell のソースを契約の写しと比べ、Lean のモデルがその写しを表すことを証明する。
[ADR 0122](0122-memoise-repetitions.md)、[ADR 0124](0124-generate-highlighting-definitions.md)、[ADR 0129](0129-selectively-disable-repetition-memoisation.md) の実装は、文法の検査、テンプレートの展開、import の解決、式の生成のソースを変えたが、契約とモデルを追従させなかった。
そのため、[ADR 0138](0138-keep-message-parts-in-the-lean-models.md) と [ADR 0139](0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md) を実装しても、次の七つの段が通らない。
`check-template-expansion-whole.sh`、`check-import-resolution.sh`、`check-render-expression.sh`、`check-render-printing.sh`、`check-check-groups.sh`、`check-rule-rejection.sh`、`check-translate-import.sh` である。
差分の一部は結果が同じ書き換えで、契約の写しを直せば済む。
残りはモデルに無い振る舞いで、定理の命題を変えるので、ここで決める。

## 調査した事項

調べたのは worktree の `feat/adr-0138-message-parts` (f65ceba) である。
各段の契約と今のソースを `diff -u` か `git hash-object` で比べ、変えたコミットを `git log -S` と `git blame` で求めた。

### 契約の写しを直せば済む差分

次の差分は、結果か描画した文言が変わらない。

- `Templates.hs` の `templateNotes` の `note` は、文字列の連結を部品の列 (`Words` と `Place`) に変えた (ee2c637)。`note` は `TemplateExpansionWhole.lean` のモデルに現れず、プローブは `expandTemplates` の結果だけを比べる。
- `Import.hs:165` の `inFile` は、`relocateDiagnostic` を使う形になった (ee2c637)。`ImportResolution.lean` では `inFile` は前提の関数で、本体を述べない。
- `Check.hs:18` の注釈の変更 (ee2c637) と、`Check.hs:241` の `Right analysis` (束縛を `where` に移しただけ、7f923be)。
- `check-rule-rejection.sh` の heredoc の `errors` と `undefinedErrors` の差分 (`nomemoRepeatErrors` の群と `%highlight` の規則名の追加)。`RuleRejection.lean:17-24` の `checkRoot undefined repetition before after` は、ほかの群を抽象の `before` と `after` で受けるので、群が増えても命題は変わらない。

### テンプレートの展開: `%nomemo-repeat`

`Templates.hs` の `directiveErrors` は、テンプレートの名を書いてはならない指令の表に `("nomemo-repeat", map fst (grammarNoMemoRepeats g))` を足した (7f923be)。
テンプレートの名を `%nomemo-repeat` に書くと、`the template X cannot be named in %nomemo-repeat` を返す。
`TemplateExpansionWhole.lean` の `Grammar` (:70-80) はこの欄を持たず、`directiveErrors` の表 (:419) にもこの行が無い。
プローブ `TemplateExpansionWholeProbe.hs:225` も、この欄を書き出さない。

### import の解決: ハイライトの参照

`Import.hs` の `resolveImports` は `resolveImportsWith (const [])` になり、`resolveHighlightImports` が `resolveImportsWith (map (unLoc . fst) . grammarHighlights)` として足された (1180432)。
`resolveImportsWith` は、到達の根に `retained root` を足し、`merge` の誤りを `duplicates rules ++ missingHighlights rules` とし、`sortOn diagLoc` で並べる。
`missingHighlights` は、`%highlight` に書いた規則名が、取り込んだ後の規則に無いときの `undefined rule X in %highlight` である。
`ImportResolution.lean` の `kept` と `merge` (:236-247) は、根の名前を引数 `directiveNames` で受けるので、`retained root` はこの引数に連結すれば表せる。
足りないのは `missingHighlights` と並べ替えの二つである。
`invariant2_merge_ok_iff` (:410) と `invariant2_resolve_ok_iff` (:420) は、重複が無いことを成功の条件とする。

### 式の生成: 繰り返しのメモ化

`Codegen.hs` の `exprCodeU` は、`EStar` と `EPlus` を `wrap` ではなく `repetition` (:1091-1092,1111-1119) で生成する (8f0276c)。
繰り返しをメモ化するときは `PegRt.manyMemo <slot> "<name>" (e)` の形、しないときは `PegRt.many (PegRt.iteration "<name>" (e))` の形になる (`many1`、`skipMany`、`skipMany1` も同じ)。
`<name>` は `hsString` (:295-296) が `show` で書く文字列リテラルで、ASCII でない文字はエスケープになる。
`<slot>` は `slotOf` (:892-894) が書く `(PegRt.repSlot PegPrelude.. peg'rep'<rule>'<k>)` か `(PegRt.repArgSlot peg'key PegPrelude.. peg'rep'<rule>'<k>)` で、中置の関数合成を含む。
`RenderExpression.lean` の `VariableSyntax` (:7-23) はこれらの変数を持たず、`ExpressionSyntax` (:25-41) は文字列リテラルと中置の演算子を持たない。
`invariant3_many` (:92-96) は `renderWrap "PegRt.many" inner` だけを述べる。
`check-render-expression.sh:30-36` の heredoc は `EStar x -> wrap (...) used x` を写している。
`check-render-printing.sh:26,30` は、`exprCodeU` と `fresh` の範囲の `git hash-object` を固定している。
`fresh` の範囲は、生成の状態が `GenState` (:923) になったため変わった (8f0276c)。

構文木を返す生成 (`exprCodeSU`、:1350-1351,1369-1377) は、`manyS`、`manyMemoS`、`many1S`、`many1MemoS` を使い、メモ化しない形にも `PegPrelude..` を書く。
`check-render-expression.sh` は `exprCodeSU` を写していない。

### 文法の検査: 繰り返しの誤りとハイライトの参照

`Check.hs` の `checkRules` は、二つの誤りを足した。

- `nomemoRepeatErrors` (:385-399, 7f923be): `%nomemo-repeat` の規則が無い、その番号の繰り返しが無い、その繰り返しがもともとメモ化されない、の三つを誤りとする。番号は `Repetition` (:136-150) と `ruleRepetitions` (:161-197, 8f0276c) が数える。`errors` では `nomemoErrors` と `syntaxErrors` の間に入る (:276)。
- `undefinedErrors` (:293, 1180432): import の無い文法で、`%highlight` の規則名が定義されていなければ誤りとする。

`CheckGroupsModel.lean` の `Grammar` (:77-93) は `imports`、`highlights`、`noMemoRepeats` の欄を持たず、`groups` (:1005-1030) はこの二つの誤りを持たない。
`Repetition` と `ruleRepetitions` も持たない。
`CheckTranslatedProof.lean` の埋め込み `G g ty` (:129) は、二つの欄を空にしている。
`:198-200` は `grammarHighlights = []` を、`:564-565` は `nomemoRepeatErrors_e = []` を `rfl` で示す。
`ruleRepetitions` の翻訳は、`translate-check.hints:345-354` で通っている (8a56385)。

### import の翻訳: `relocateDiagnostic`

`check-translate-import.sh` が生成する `ImportTranslated.lean` は、`AssembleTranslated.relocateDiagnostic` が無いので失敗する。
`relocateDiagnostic` は `Grammar.hs:303-307` にあり、構築子 `DiagnosticWith`、`Place`、`Words` で照合する関数である。
翻訳器は、根として与えた名前を、翻訳するファイル (`Assemble.hs`) の最上位の関数からだけ探す。
`check-translate-assemble.sh` の根に `relocateDiagnostic` を足して翻訳器を動かすと、`no top-level function relocateDiagnostic` で止まった。

## 実装すること

### 契約の写しを直す

調査した事項の「契約の写しを直せば済む差分」は、契約の写し (`template-expansion-whole.source`、`check-import-resolution.sh` の heredoc、`check-groups.source`、`check-rule-rejection.sh` の heredoc) を今のソースに合わせる。
`RuleRejection*.lean` の定理は変えない。
式の生成の契約 (`check-render-expression.sh` の heredoc と `check-render-printing.sh` の hash) は、次の節のモデルの変更と同じ変更で直す。

### 三つのモデルに新しい誤りを足す

テンプレートの展開のモデルは、`Grammar` に `nomemoRepeats` の欄を足し、`directiveErrors` の表の `("nomemo", g.nomemo)` の次に `("nomemo-repeat", g.nomemoRepeats)` を足す。
プローブは、この欄を書き出す。

import の解決のモデルは、`resolve` と `merge` に `%highlight` の規則名の列 `highlights` を引数として足す。
`merge` は、重複と `missingHighlights` の誤りを連結して位置の順に並べる。
`resolveHighlightImports` に当たるのは、`highlights` の規則名を `directiveNames` にも連結して `resolve` を呼ぶことである。
`invariant2_merge_ok_iff` と `invariant2_resolve_ok_iff` は、成功の条件に「`highlights` の規則名がすべて取り込んだ後の規則にある」を足して述べ直す。
`highlights` が空の文法では、今の命題と同じになる。

文法の検査のモデル (`CheckGroupsModel.lean`) は、`Grammar` に `imports`、`highlights`、`noMemoRepeats` の欄を足し、`Repetition` と `ruleRepetitions` を Haskell と同じ定義で置く。
`groups` には、`nomemoErrors` の次に `nomemoRepeatErrors` の群を足し、`undefinedErrors` には import の無い文法の `%highlight` の規則名を足す。
群の数や `errors` の連結を述べる定理は、群が一つ増えた形で述べ直す。
`CheckTranslatedProof.lean` の埋め込み `G g ty` は、二つの欄をモデルの文法から写す。
これにより、翻訳した `checkRules` とモデルの対応が、二つの指令を含む文法でも成り立つことを示す。
モデルの `ruleRepetitions` が翻訳の `ruleRepetitions` と等しいことは、この対応の補題として示す。
プローブ `CheckGroupsProbe.hs` は、三つの欄を書き出す。

### 式の生成のモデルに繰り返しの形を足す

`VariableSyntax` に、`PegRt.manyMemo`、`PegRt.skipManyMemo`、`PegRt.many1Memo`、`PegRt.skipMany1Memo`、`PegRt.iteration`、`PegRt.repSlot`、`PegRt.repArgSlot`、`peg'key`、`peg'rep'<rule>'<k>` を足す。
`ExpressionSyntax` に、`hsString` が書く文字列リテラル (`show` が書くエスケープを含む) と、`PegPrelude..` の中置の適用を足す。
`invariant3_many` などの繰り返しの定理は、メモ化する形としない形の二つを、それぞれ `ExpressionSyntax` を満たすと述べる定理に置き換える。
`RenderPrinting.lean`、`RenderExpressionLexer.lean`、`RenderExpressionGHC.lean` のうち、`EStar` の出力を `renderWrap` の形と仮定する箇所は、同じ二つの形に合わせる。
`RenderPrinting.lean` の生成の状態は、`GenState` の二つの数に合わせる。
`renderWrap` の形を仮定する箇所の数は、実装の前に数え、骨組みのレビューで示す。
モデルが述べる範囲は、今と同じく `exprCodeU` とする。

### `relocateDiagnostic` を翻訳する

翻訳器は、根の名前に、翻訳するファイルが import するモジュールの修飾名 (`Peg.Grammar.relocateDiagnostic`) を受けつける。
その関数は、ほかの根と同じ規則で訳す。
`check-translate-assemble.sh` の根に `Peg.Grammar.relocateDiagnostic` を足し、`AssembleTranslated.relocateDiagnostic` を定義する。
`relocateDiagnostic` は本物の構築子で照合するので、[ADR 0138](0138-keep-message-parts-in-the-lean-models.md) の pattern synonym の扱いは広げない。
`inFile_agrees` の命題と証明は [ADR 0139](0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md) が受け持つ。
[ADR 0139](0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md) の受けいれ条件の `PublicImportProof` の段は、この翻訳を前提とするので、この節の変更を [ADR 0139](0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md) の段の証明より先に入れる。

### 承認の手順

[ADR 0126](0126-staged-parser-proofs.md) の手順にならい、Lean の骨組み (定義と、証明を `by sorry` で仮置きした定理) と `docs/lean-dependencies.md` を先にレビューに出す。
指示者の承認の後に証明を書き、完成時には `sorry` を残さない。

## 実装しないこと

`%nomemo-repeat` が生成するコードの速さや、メモ化する繰り返しの選び方の正しさは、モデルで述べない。
式の生成のモデルは、今と同じく生成した式が GHC の構文を満たすことだけを述べ、構文木を返す生成 (`exprCodeSU`) は扱わない。
`%highlight` の種類が生成するハイライトの定義は、モデルに入れない。
`resolveHighlightImports` を呼ぶ側 (ハイライトの生成) の振る舞いは、import の解決のモデルの外に置く。

## 型とデータ構造

```lean
-- TemplateExpansionWhole
structure Grammar where
  -- 今の欄に加えて
  nomemoRepeats : List (Location × String)

-- ImportResolution
def merge ... (highlights : List (L × String)) (directiveNames : List String) (rules : List R) :
    Except (List D) (List R)

-- CheckGroupsModel
structure Grammar where
  -- 今の欄に加えて
  imports : List (Loc × String)
  highlights : List (Loc × String)
  noMemoRepeats : List (Loc × String × Nat)

structure Repetition where
  name : String
  memoised : Bool

def ruleRepetitions (g : Grammar) (an : Analysis) (r : Rule) : List Repetition
def nomemoRepeatErrors (g : Grammar) (an : Analysis) : List Diagnostic
```

`highlights` と `noMemoRepeats` の欄の値の型は、Haskell の `grammarHighlights` と `grammarNoMemoRepeats` のうち、検査が読む部分 (位置と規則名と番号) に限る。

## 不変条件

- I1: テンプレートの名を `%nomemo-repeat` に書いた文法では、モデルの `directiveErrors` がその名の誤りを返す。
- I2: import の解決のモデルが成功することは、重複が無く、`highlights` の規則名がすべて取り込んだ後の規則にあることと同値である。
- I3: どの規則と繰り返しでも、`exprCodeU` が生成した繰り返しの式は、メモ化するかどうかにかかわらず `ExpressionSyntax` を満たす。
- I4: 二つの指令を含むどのモデルの文法でも、翻訳した `checkRules` の誤りとモデルの `errors` が対応する。
- I5: モデルの `nomemoRepeatErrors` は、規則が無い、番号の繰り返しが無い、もともとメモ化されない、のどれかのときに限り、その指令の誤りを返す。
- I6: import の無い文法で、定義されていない規則名を `%highlight` に書くと、モデルの `undefinedErrors` がその名の誤りを返す。
- I7: `ImportTranslated.inFile i` は、位置のファイルを `i` にし、部品の列の `Place` のファイルも `i` にする。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| テンプレート `T<x>` と `%nomemo-repeat T 1` | テンプレートの名の誤り | I1 |
| 規則 `Foo` を持たない根で `%highlight Foo keyword`、`Foo` は取り込む文法にあり、根から到達しない。`directiveNames` に `Foo` を足さない | 成功し、`Foo` を残さない | I2 |
| 同じ入力で、`directiveNames` に `Foo` を足す (`resolveHighlightImports`) | 成功し、`Foo` を残す | I2 |
| 根にも取り込む文法にも `Foo` が無い `%highlight Foo keyword` | `undefined rule Foo in %highlight` | I2 |
| 重複とハイライトの誤りが両方ある | 二つの誤りを位置の順に返す | I2 |
| メモ化する `EStar` と、しない `EStar` | どちらも `ExpressionSyntax` を満たす | I3 |
| 引数を持つ規則のメモ化する `EPlus` | `repArgSlot` の形で `ExpressionSyntax` を満たす | I3 |
| ASCII でない文字を含む規則名の繰り返し | エスケープした文字列リテラルで `ExpressionSyntax` を満たす | I3 |
| `%nomemo-repeat Foo 1` と `%highlight Foo keyword` を含む文法 | 翻訳とモデルの誤りが対応する | I4 |
| `%nomemo-repeat Bar 1`、`Bar` が無い | `undefined rule Bar in %nomemo-repeat` | I5 |
| `%nomemo-repeat Foo 3`、`Foo` の繰り返しが二つ | `rule Foo has no repetition 3` | I5 |
| `%nomemo-repeat Foo 1`、その繰り返しがもともとメモ化されない | `repetition ... is already not memoised` | I5 |
| import の無い文法で `%highlight Bar keyword`、`Bar` が無い | `undefinedErrors` に `Bar` | I6 |
| import のある文法で同じ指令 | `undefinedErrors` には出ない (import の解決が扱う) | I2, I6 |
| `Place` を含む診断に `inFile 2` | 位置と `Place` のファイルが 2 になる | I7 |

## 受けいれ条件

- A1: `verification/check.sh` の、文脈に挙げた七つの段が終了コード 0 で終わる。
- A2: 追加と変更をした定理の公理の閉包に、`sorryAx` と未承認の公理が無い (`Audit.lean`)。

## テスト設計

I1 から I7 は、定理 `adr0140_i1_template_nomemo_repeat` から `adr0140_i7_in_file_relocates` をカーネルで検査する。
I1 は `TemplateExpansionWhole.lean` に、I2 は `ImportResolution.lean` に、I3 は `RenderExpression.lean` に置く。
I4 は `CheckTranslatedProof.lean` に、I5 と I6 は `CheckGroupsTheorems.lean` に、I7 は `PublicImportProof.lean` に置く。
境界の表の行は、各ファイルに具体例の定理 (`adr0140_i2_highlight_from_library` など) として置き、`decide` か `rfl` で確かめる。
モデルと Haskell の結果を比べるプローブ (`TemplateExpansionWholeProbe.hs`、`CheckGroupsProbe.hs`、`ImportResolutionProbe.hs`) には、表の文法を足す。
A1 と A2 は、実装の後に `verification/check.sh` と、夜間に動く `.github/workflows/nightly-proofs.yml` で確かめる。

## トレードオフ

モデルを、`%nomemo-repeat` と `%highlight` が空の文法に限る方法もある。
契約の写しを直し、各モデルの前提に「この二つの指令が空」を足せば、新しい定義も定理も要らない。
しかしその前提の下では、二つの指令を使う文法を検査が覆わない。
リポジトリの文法では、`editors/tree-sitter-hpeg/test/highlight/notation.hpeg` が `%nomemo-repeat` を使い、`%highlight` を使う文法はまだ無い。
二つの指令は文法を書く人が使うために足したものなので、モデルに入れて証明する。

式の生成のモデルに中置の演算子を足すと、`ExpressionSyntax` の構文が広がり、字句と GHC の構文との対応の証明 (`RenderExpressionLexer.lean`、`RenderExpressionGHC.lean`) にも手が入る。
`slotOf` を前置の適用 (`((PegPrelude..) PegRt.repSlot peg'rep'...)` など) に書き換えれば構文を広げずに済むが、生成するコードの読みやすさを落とすので採らない。

`relocateDiagnostic` を翻訳せず、Lean に手で定義する方法もある。
手で書いた定義は Haskell と食い違っても検査で見つからないので、翻訳器を広げる。

## 参考文献

- [ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md)
- [ADR 0122](0122-memoise-repetitions.md)
- [ADR 0124](0124-generate-highlighting-definitions.md)
- [ADR 0126](0126-staged-parser-proofs.md)
- [ADR 0129](0129-selectively-disable-repetition-memoisation.md)
- [ADR 0138](0138-keep-message-parts-in-the-lean-models.md)
- [ADR 0139](0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md)
