# ADR 0139: 段の証明で、描画した診断の文言と新しい指令の検査を扱う

Status: accepted-pending

## 文脈

[ADR 0138](0138-keep-message-parts-in-the-lean-models.md) は、ラベルの検査のモデルと翻訳器で、診断の文言を部品の列のまま扱うと決めた。
その実装で、[ADR 0138](0138-keep-message-parts-in-the-lean-models.md) が扱わない二つの箇所が残り、[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の検査 (`verification/check.sh`) がまだ通らない。
一つは、診断を文字列として扱う段の証明である。
もう一つは、`%highlight` ([ADR 0124](0124-generate-highlighting-definitions.md)) と `%nomemo-repeat` ([ADR 0129](0129-selectively-disable-repetition-memoisation.md)) の検査を持たない、組み立てのモデルである。
どちらも定理の命題を変えるので、[ADR 0126](0126-staged-parser-proofs.md) に従い、ここで決める。

## 調査した事項

### 診断を文字列として扱う段の証明

`verification/DiagnosticText.lean` は、パイプラインのモデルが `[Diagnostic]` を文字列の列として扱うための変換を置く。
`text` (:127-128) は診断を `file:line:column:message` と書き、`read_text` (:144) と `message_text` (:157) は位置と文言を読み戻せることを、`text_injective` (:160) は文字列から診断が一つに決まることを述べる。
これらは `diagMessage` を `String` として使う。
[ADR 0138](0138-keep-message-parts-in-the-lean-models.md) の I3 により、翻訳器は `diagMessage` を翻訳しないので、この書き方は使えない。
同じ形の定理が、`PublicGeneration.lean` の `checkDiag_loc`、`checkDiag_message`、`checkDiag_injective` (:1187-1204)、`PublicImportProof.lean:205-210` の `inFile_agrees` にあり、`Boundary.lean:64` は文言を表示する。

部品の列にすると、`text_injective` と `checkDiag_injective` は今の形では成り立たない。
位置が同じでも、`[Words "a", Words "b"]` と `[Words "ab"]`、`[Place ⟨f, 1, 2⟩]` と `[Words "1:2"]`、ファイルだけが違う二つの `Place` は、描画すると同じ文字列になる。
Haskell の `lineColumn` (`packages/peg-grammar/src/Peg/Grammar.hs:299-300`) は行と桁だけを描画し、ファイルを描画しないからである。
同じ理由で、`relocateDiagnostic` (`Grammar.hs:303-304`) にファイルだけを変える写像を渡しても、描画した文言は変わらない。
`inFile` が渡す写像は、ファイルだけを変える。

### 組み立てのモデル

`verification/AssembleValidation.lean` のモデルは、組み立てが受理するかどうかと、診断が空でないかどうかだけを述べる。
`assemble` (:185) は `Except (List String) Unit` を返し、違反は `Violation` (`Kind` と `subject` の組、:69-83) の列 `violations` (:175) で表す。
重複の数は消している (:60-62)。

翻訳との対応は崩れている。
`AssembleTranslatedProof.lean:619` の `known_eq : assemble.known_297 = AssembleValidation.known := rfl` は成り立たず、619 行目以降の証明が通らない。
Haskell の `known` (`packages/peg-grammar/src/Peg/Grammar/Assemble.hs:297`) は `"nomemo-repeat"` と `"highlight"` を含むが、モデルの `known` (`AssembleValidation.lean:42-44`) は含まない。
モデルの `known` は `unknownDirective`、`missingArgument`、`libraryDirective` の判定 (:139-148) にも使われる。
Haskell も、引数の無い既知の指令と、ライブラリの中の既知の指令を、同じ `known` で検査する (`Assemble.hs:306-308,352-353`)。

Haskell の `assemble` は、二つの指令の空でない引数を、次のように検査する。

- `%highlight` (`Assemble.hs:195-219,314`): 引数を空白で区切った語が、`[name, kind]` で `name` が識別子かつ `kind` が 10 個の種類 (`keyword`、`string`、`comment`、`number`、`constant`、`operator`、`punctuation`、`type`、`function`、`variable`) の一つなら受理する。`[name, "embed", language]` で `name` が識別子かつ `language` が `a-z`、`0-9`、`_` だけなら受理する。`[name, kind]` で種類が未知なら種類の誤り (`%highlight Foo embed` もこれに当たる)、`language` に他の文字があれば言語名の誤り、それ以外は形の誤りである。
- `%nomemo-repeat` (`Assemble.hs:316-322`): 語が `[name, number]` で、`name` が識別子、`number` が 10 進の数字だけで、その値が正なら受理する。それ以外は形の誤りである。
- 重複 (`Assemble.hs:401-408`): 受理した `%highlight` の規則名が、それより前に受理した `%highlight` の規則名と同じなら重複である (種類や言語は比べない)。受理した `%nomemo-repeat` の組 (規則名と数値) が、前に受理した組と同じなら重複である (`01` と `1` は同じ数値になる)。

## 実装すること

### 描画した文言で扱う段の証明

段の証明は、診断を描画した文字列として扱う。
描画には、`AssembleTranslated` の翻訳が持つ `Peg.Grammar` の `renderMessage` と `lineColumn` に当たる Lean の関数 (ここでは `T.renderMessage`、`T.lineColumn` と書く) を使う。
翻訳に無ければ、`DiagnosticText` に Haskell と同じ定義を置く。
`DiagnosticText.text` は、`DiagnosticWith l ps` を `locChars l ++ ':' :: (T.renderMessage T.lineColumn ps).toList` と書く。
`read_text` と `message_text` は、読み戻す文言を `T.renderMessage T.lineColumn (diagParts d)` と述べ直す。
`PublicGeneration.lean` の `checkDiag` と `checkDiag_message` は、モデルの文言を `LabelCheck.renderMessage LabelCheck.lineColumn d.msg` に描画して述べ直す。
`ofCheckDiag` と `ofLabelsDiag` は、部品の列を一つずつ写す。
`inFile_agrees` は型を変えず、ファイルだけを変える写像では描画が変わらないという補題を足して証明する。
この証明は、[ADR 0140](0140-follow-repetition-memoisation-and-highlights-in-the-models.md) が決める `relocateDiagnostic` の翻訳を前提とするので、その翻訳を先に入れる。
`Boundary.lean:64` は描画した文言を表示する。

### 単射の定理を同値に置き換える

`text_injective` と `checkDiag_injective` は、テキストが等しいことと、位置と描画した文言が等しいことの同値に置き換える。

```lean
theorem text_eq_iff {d e : Diagnostic} :
    text d = text e ↔ diagLoc d = diagLoc e ∧
      T.renderMessage T.lineColumn (diagParts d) = T.renderMessage T.lineColumn (diagParts e)

theorem checkDiag_eq_iff {d e : LabelCheck.Diagnostic} :
    checkDiag d = checkDiag e ↔ d.loc = e.loc ∧
      LabelCheck.renderMessage LabelCheck.lineColumn d.msg =
      LabelCheck.renderMessage LabelCheck.lineColumn e.msg
```

文字列から部品の列を復元できることは、もう述べない。
パイプラインのモデルは診断を文字列で比べるので、比べる対象の情報は失われない。

### 組み立てのモデルに二つの指令を足す

`AssembleValidation` の `known` に `"nomemo-repeat"` と `"highlight"` を、Haskell と同じ順に足す。
これにより、引数の無い二つの指令は既存の `missingArgument` の違反に、ライブラリの中の二つの指令は既存の `libraryDirective` の違反になる。
新しい検査は、Haskell と同じく空の引数を飛ばす。

`Kind` に五つの構築子を足し、`otherViolations` が、調査した事項の条件で違反を出す。
`invalidHighlight` は `%highlight` の形と種類と言語名の誤り、`duplicateHighlight` は受理した規則名の重複である。
`invalidNoMemoRepeat` は `%nomemo-repeat` の形と番号の誤り、`duplicateNoMemoRepeat` は受理した組の重複である。
`subject` は、誤りでは引数の文字列、重複では規則名 (`%nomemo-repeat` では規則名と数値を `*` でつないだもの) とする。
受理するかどうかだけを述べるモデルなので、`%highlight` の三種類の誤りは一つの種類にまとめる。

`errors_nonempty_iff_violation` や `assemble_ok_iff` などの定理は、`violations` が広がった後も同じ形で成り立つことを示す。
`AssembleTranslatedProof.lean` の対応の定理は、翻訳した `assemble` とモデルが、二つの指令を含めて同じ入力を受理することを述べる。

### 承認の手順

[ADR 0126](0126-staged-parser-proofs.md) に従い、Lean の骨組み (定義と、証明を `by sorry` で仮置きした定理) と `docs/lean-dependencies.md` を先にレビューに出す。
指示者の承認の後に証明を書き、完成時には `sorry` を残さない。

## 実装しないこと

診断の部品の列そのものを段の証明に持ち込むことはしない。
パイプラインのモデル (`Pipeline.lean`) が診断を文字列の列として扱う設計は変えない。
組み立てのモデルは、`Grammar` の欄 (`grammarHighlights`、`grammarNoMemoRepeats`) に入る値を述べない。
受理と診断の有無を述べる今の範囲を保つ。
`%highlight` の種類がハイライトの生成でどう使われるか、`%nomemo-repeat` が生成するコードをどう変えるかも、組み立てのモデルに入れない。

## 型とデータ構造

```lean
-- AssembleValidation
def known : List String :=
  ["module", "start", "entry", "export", "env", "tabstop", "nomemo", "nomemo-repeat",
   "language", "syntax", "token", "trivia", "inline", "recover", "safe",
   "deriving", "expect", "message", "import", "library", "highlight"]

inductive Kind where
  -- 今の構築子に加えて
  | invalidHighlight | duplicateHighlight
  | invalidNoMemoRepeat | duplicateNoMemoRepeat
```

## 不変条件

- I1: どの診断 `d` でも、`read (text d) = some (diagLoc d, T.renderMessage T.lineColumn (diagParts d))` である。
- I2: どの診断 `d`、`e` でも、`text d = text e` は、位置が等しく描画した文言が等しいことと同値である。
- I3: どのモデルの診断 `d`、`e` でも、`checkDiag d = checkDiag e` は、位置が等しく描画した文言が等しいことと同値である。
- I4: ファイルだけを変える写像 `move` (行と桁を保つもの) では、`relocateDiagnostic move` は描画した文言を変えない。
- I5: モデルの `known` は、翻訳した `assemble` の `known` と等しい。
- I6: どの最上位の項目の列でも、モデルの `assemble` が受理することと、翻訳した `assemble` が受理することは同値である。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| 文言が空の部品の列 | 描画は空文字列で、読み戻せる | I1 |
| 位置が同じ `[Words "ab"]` と `[Words "a", Words "b"]` | テキストが等しい | I2 |
| 位置が同じで、ファイルだけが違う `Place` を一つずつ含む二つの診断 | テキストが等しい | I2, I4 |
| 文言が同じで、位置が違う二つの診断 | テキストが違う | I2 |
| モデルの診断で、位置が同じ `[.words "ab"]` と `[.words "a", .words "b"]` | `checkDiag` が等しい | I3 |
| 行を変える写像 | I4 の前提を満たさない (文言は変わりうる) | I4 |
| `%highlight Foo keyword`、`%highlight Foo embed haskell` | 受理する | I6 |
| `%highlight Foo bogus`、`%highlight Foo embed`、`%highlight Foo embed Has-kell`、`%highlight 1x keyword` | `invalidHighlight` | I6 |
| 同じ規則への `%highlight` が二つ (種類が違っても) | 二つ目が `duplicateHighlight` | I6 |
| `%nomemo-repeat Foo 1` | 受理する | I6 |
| `%nomemo-repeat Foo 0`、`%nomemo-repeat Foo x`、`%nomemo-repeat Foo` | `invalidNoMemoRepeat` | I6 |
| `%nomemo-repeat Foo 1` と `%nomemo-repeat Foo 01` | 二つ目が `duplicateNoMemoRepeat` | I6 |
| 引数の無い `%highlight` | `missingArgument` | I5, I6 |
| `%library` と `%highlight Foo keyword` の同居 | `libraryDirective` | I5, I6 |

## 受けいれ条件

- A1: `verification/check.sh` の `check-translate-assemble.sh` と、`DiagnosticText`、`PublicGeneration`、`PublicImportProof`、`Boundary` を含む段が終了コード 0 で終わる。
- A2: 追加と変更をした定理の公理の閉包に、`sorryAx` と未承認の公理が無い (`Audit.lean`)。

## テスト設計

I1 から I4 は、定理 `adr0139_i1_read_text`、`adr0139_i2_text_eq_iff`、`adr0139_i3_check_diag_eq_iff`、`adr0139_i4_relocate_file_keeps_text` をカーネルで検査する。
I1、I2、I4 の定理は `DiagnosticText.lean` に、I3 の定理は `PublicGeneration.lean` に置く。
I5 は `AssembleTranslatedProof.lean` の `adr0139_i5_known_eq` を `rfl` で示す。
I6 は `AssembleTranslatedProof.lean` の対応の定理 `adr0139_i6_assemble_accepts_iff` で示す。
境界の表の I2 と I3 の行は、`DiagnosticText.lean` と `PublicGeneration.lean` に具体例の定理 (`adr0139_i2_split_words_same_text` など) として置く。
I6 の行は `AssembleValidation.lean` に、`adr0139_i6_highlight_keyword_accepted` のような名前で、各行の違反の種類を `decide` で確かめる定理として置く。
A1 と A2 は、実装の後に `verification/check.sh` と、夜間に動く `.github/workflows/nightly-proofs.yml` で確かめる。

## トレードオフ

単射の定理を残すには、段の証明にも部品の列を持ち込む必要がある。
そうするとパイプラインのモデルの診断の型を変えることになり、`DiagnosticText` を使う段の証明に広く手が入る見込みである (件数は数えていない)。
パイプラインのモデルは診断を表示する文字列で比べるので、比べる情報を失わない同値の定理で足りると判断した。

組み立てのモデルに二つの指令を入れない方法もある。
翻訳した `assemble` から二つの指令の検査を切り出して仮定に置けば、モデルは変えずに済む。
しかし仮定が増えると、[ADR 0126](0126-staged-parser-proofs.md) が求める「証明が残る補題を公理に置き換えない」に反する。
検査の条件は単純なので、モデルに入れて証明する。

## 参考文献

- [ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md)
- [ADR 0124](0124-generate-highlighting-definitions.md)
- [ADR 0126](0126-staged-parser-proofs.md)
- [ADR 0129](0129-selectively-disable-repetition-memoisation.md)
- [ADR 0138](0138-keep-message-parts-in-the-lean-models.md)
- [ADR 0140](0140-follow-repetition-memoisation-and-highlights-in-the-models.md)
