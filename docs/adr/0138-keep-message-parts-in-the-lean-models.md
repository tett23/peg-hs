# ADR 0138: Lean のモデルと翻訳で診断の文言を部品の列のまま扱う

Status: accepted-pending

## 文脈

[ADR 0096](0096-file-names-of-positions-in-messages.md) の実装 (ee2c637、PR 207) で、`Peg.Grammar` の診断の表し方が変わった。
型 `Diagnostic` の構築子は `DiagnosticWith Loc [MessagePart]` になり、文言の中の位置は `Place Loc` として、表示する側が描画するまで残る。
以前の構築子 `Diagnostic loc text` は、同じ名前の pattern synonym として残った。
この pattern synonym は、構築では `[Words text]` を作り、照合では文言を `行:桁` に描画して返す。

この変更の後、[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の Lean 検査が通らなくなった。
Lean のモデルは診断の文言を `String` として持ち、Haskell からの翻訳器は pattern synonym を翻訳できないためである。
[ADR 0109](0109-run-the-lean-proofs-nightly.md) の夜間検査は失敗が続いており (issue #201)、PR 209 と PR 211 の証明の検査も、PR の変更と無関係に落ちる。
どちらの直し方を選ぶかで、ラベルの検査の定理が述べる命題が変わる。
[ADR 0126](0126-staged-parser-proofs.md) は命題を変える前にレビューを求めるので、ここで決める。

## 調査した事項

翻訳器は、pattern synonym `Diagnostic` を使う式で止まる。
`packages/peg-grammar/src/Peg/Grammar/` の `Check.hs:811`、`Assemble.hs:322`、`Templates.hs:219` の翻訳で、`unsupported: the name Peg.Grammar.Diagnostic` を出す。
式の名前の解決 (`verification/TranslateHaskell.hs:924-944`) は、データ構築子、`gFields` に載るレコードの欄と既知のライブラリの名前を扱い、pattern synonym を扱わない。
パターンの位置では、構築子の解決 (`TranslateHaskell.hs:837-838`) が `the constructor Peg.Grammar.Diagnostic` を出して止まる。
このため `verification/check.sh` の `check-translate-templates.sh` (:38)、`check-translate-assemble.sh` (:41)、`check-translate-check.sh` (:44) が、翻訳の段階で失敗する。

翻訳したモジュールが使う照合側の名前は、`diagLoc` だけである。
`sortOn diagLoc` の形で `Check.hs:240`、`Import.hs:84,100`、`Assemble.hs:273` にある。
`diagLoc` は `DiagnosticWith` の欄の名前ではなく、pattern synonym のレコードセレクタ (`Grammar.hs:276`) なので、`gFields` には載らない。
`diagMessage` を使うのは `Interpret.hs:213` と `LabelInsertion.hs:438` で、どちらも verification/ の `check-*.sh` と `*.hints` が翻訳の対象にしていない (`rg -l "LabelInsertion.hs|Interpret.hs" check-*.sh *.hints` が 0 件)。

ラベルの検査は、文言の中に位置を `Place` で入れる。
`Labels.hs:545,600,611,612,619` の `Unsafe` は、`[Words "the alternative at ", Place al, Words " can match"]` のような列を持つ。
これに対して `verification/LabelCheckModel.lean` の `Verdict` は理由を `String` で持ち、`showLoc` (:1147) で `行:桁` を連結する (:1205、:1229、:1247、:1256、:1257 の 5 か所)。
`Diagnostic` も `msg : String` (:105-108) である。
そのため `verification/LabelsBridge.lean` の `eVerdict` (:138-139)、`eDiag` (:150)、`showLoc_e` (:168)、`verdictMessage_e` (:172) が型検査を通らない。
この失敗は `check.sh` の `check-translate-labels.sh` (:33) で起きる。

ラベルの警告の文言は、定理が直接述べている。
`LabelCheckTheorems.lean` の `verdictMessage_spec` と `mem_labelWarnings` (:404-444) は、警告の文言が `"the label " ++ name ++ " may reject valid input: where it fails, " ++ why` に等しいことを述べ、`why` は `String` である。
翻訳と一致することは `LabelsBridgeCheck.lean:1009` の `labelWarnings_translated` が述べ、検査器の翻訳との一致は `CheckTranslatedProof.lean:609` の `check_translated` と `:625` の `checkLibrary_translated` が述べる。
`eDiag` は verification/ の Lean で 145 行に現れる (`rg -n eDiag verification/*.lean | wc -l`)。
`docs/lean-dependencies.md` は main に無く、draft の PR 211 が新しく作る。

## 実装すること

### 翻訳器

翻訳器は、構築の位置の pattern synonym `Peg.Grammar.Diagnostic` を、`DiagnosticWith loc [Words message]` に展開して翻訳する。
`Peg.Grammar.diagLoc` は、式の名前の解決に特例を置き、`DiagnosticWith` の第一の欄を取り出す Lean の射影に写す。
照合の位置の `Diagnostic` と `diagMessage` は翻訳せず、これまでどおり `unsupported` で止める。
`MessagePart` の `Words` と `Place` は、ほかのデータ構築子と同じく翻訳する。

### ラベルの検査のモデル

Lean のモデルは、診断と判定の理由を、Haskell と同じ部品の列で持つ。
`LabelCheckModel` に `MessagePart` を置き、`Verdict.mayReject` と `Verdict.unchecked` の理由と `Diagnostic.msg` を `List MessagePart` にする。
理由を組み立てる 5 か所は、`showLoc` で連結する代わりに `place` を置く。
`verdictMessage_spec` と `mem_labelWarnings` は、文言を `.words ("the label " ++ name ++ " may reject valid input: where it fails, ") :: why` の形で述べ直す。
Haskell の `renderMessage lineColumn` に当たる関数を Lean に置き、描画した文字列についての命題が要る箇所だけで使う。

### ブリッジと証明

`eVerdict`、`eDiag` と、`Diagnostic` を直接書いた証明 (`CheckBridgeGroups.lean:172,1097,1301`、`CheckTranslatedProof.lean:411,481` など) を、部品の列の対応に直す。
`check_translated`、`checkLibrary_translated`、`labelWarnings_translated` の主張は、文言の型が変わるほかは変えない。
[ADR 0131](0131-separate-caught-and-uncaught-label-proof-obligations.md) の証明義務 (捕捉する場合と入口まで届く場合の分け方) は、文言を扱わないので変えない。
Lean の変更を含むので、同じ PR で `docs/lean-dependencies.md` を更新する。
PR 211 より先にこの ADR を実装するときは、そのファイルを作る。

### テストの置き場所

翻訳器の不変条件を確かめるスクリプト `verification/check-translate-diagnostic.sh` を足し、`check.sh` から呼ぶ。
このスクリプトは小さな Haskell のモジュールを翻訳させ、出力の Lean と終了コードを比べる。

## 実装しないこと

照合の位置の `Diagnostic` と `diagMessage` の翻訳は足さない。
pattern synonym の照合側は view pattern で `renderMessage lineColumn` を呼ぶが、`Peg.Grammar` 自体は翻訳の対象でないので、翻訳先に `renderMessage` が無い。
今の翻訳の対象には照合の使い道も無い。
翻訳器の pattern synonym への対応は `Peg.Grammar.Diagnostic` と `diagLoc` に限り、一般の pattern synonym には広げない。

ラベルの検査の判定そのもの (どの位置で `safe` とするか) の命題は変えない。
ファイル名の描画 (`messageText`) は表示する側の処理なので、モデルに入れない。

## 型とデータ構造

```lean
inductive MessagePart where
  | words : String → MessagePart
  | place : Loc → MessagePart
  deriving DecidableEq, Repr

inductive Verdict where
  | safe
  | mayReject : List MessagePart → Verdict
  | unchecked : List MessagePart → Verdict

structure Diagnostic where
  loc : Loc
  msg : List MessagePart
  deriving DecidableEq, Repr

-- Haskell の lineColumn に当たる。今の showLoc と同じ。
def lineColumn (l : Loc) : String := toString l.line ++ ":" ++ toString l.col

-- Haskell の renderMessage に当たる。
def renderMessage (display : Loc → String) (parts : List MessagePart) : String :=
  String.join (parts.map fun
    | .words t => t
    | .place l => display l)
```

## 不変条件

- I1: `Peg.Grammar.Diagnostic l m` を構築する Haskell の式の翻訳は、`DiagnosticWith l [Words m]` の翻訳と同じ Lean の項になる。
- I2: `diagLoc d` の翻訳は、`DiagnosticWith` の第一の欄の射影になる。
- I3: 照合の位置の `Diagnostic` か `diagMessage` を含むモジュールの翻訳は、終了コード 0 以外で止まり、診断に `unsupported` とその名前 (`Peg.Grammar.Diagnostic` か `diagMessage`) を含む。
- I4: ラベルの警告のモデルの文言は、翻訳した `labelWarnings` の文言と部品の列として等しい。
- I5: 理由を組み立てる 5 か所のそれぞれで、`renderMessage lineColumn` で描画した文字列は、`showLoc` で連結していた今の文字列 (例: `"the alternative at " ++ showLoc al ++ " can match"`) と等しい。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `Diagnostic (Loc 0 1 1) "missing %module directive"` | `DiagnosticWith` と一つの `Words` に翻訳される | I1 |
| `sortOn diagLoc es` | 第一の欄で並べる式に翻訳される | I2 |
| `case d of Diagnostic l m -> m` | 翻訳器が止まり、`Peg.Grammar.Diagnostic` を含む診断を出す | I3 |
| `diagMessage d` | 翻訳器が止まり、`diagMessage` を含む診断を出す | I3 |
| ラベルが無い文法 | 警告は空 | I4 |
| `Place` を含まない理由 (`unchecked`) | 一つの `Words` で一致する | I4 |
| `Place` を一つ含む理由 (`the alternative at 6:6 can match`) | 部品の列が一致し、描画すると今の文字列になる | I4, I5 |
| 警告の前置きと `Place` を一つ含む理由をつないだ文言 (`Words`、`Words`、`Place`、`Words`) | 部品の列が一致し、描画すると今の文字列になる | I4, I5 |

## 受けいれ条件

- A1: `verification/check.sh` の `check-translate-labels.sh`、`check-translate-templates.sh`、`check-translate-assemble.sh`、`check-translate-check.sh` と、新しい `check-translate-diagnostic.sh` が終了コード 0 で終わる。
- A2: 追加と変更をした定理の公理の閉包に、`sorryAx` と未承認の公理が無い (`Audit.lean`)。

## テスト設計

I1 から I3 は、`check-translate-diagnostic.sh` の中の検査 `adr0138_i1_construct_diagnostic`、`adr0138_i2_diag_loc_projection`、`adr0138_i3_match_diagnostic_unsupported` で確かめる。
I1 と I2 は翻訳した Lean の文字列を期待と比べ、I3 は終了コードと診断の文字列を確かめる。
I4 は定理 `adr0138_i4_label_warnings_parts_match` を足して `labelWarnings_translated` から導き、カーネルで検査する。
I5 は定理 `adr0138_i5_render_matches_legacy` で、5 か所それぞれの等式を述べる。
A1 と A2 は、実装の後に `verification/check.sh` と夜間の検査を動かして確かめる。

## トレードオフ

ブリッジの側で部品の列を文字列に描画する方法もある。
この方法はモデルと定理を変えずに済むが、描画の向きを翻訳からモデルへ逆にする必要がある。
`LabelsBridgeSim.lean` と `LabelsBridgeCheck.lean` の `eDiag` と `eVerdict` の 26 行 (`rg -c 'eDiag|eVerdict'` で 8 と 18) と、`LabelsBridgeCheck.lean:30,50-63` に写した翻訳の本体を作り直すことになる。
さらに、描画した文字列からは位置が `Place` だったかどうかが消えるので、[ADR 0096](0096-file-names-of-positions-in-messages.md) が守る「文言の中の位置に後からファイル名を付けられる」ことを、定理で述べられなくなる。
モデルを部品の列にする方が変更は大きいが、Haskell と同じ形を保つので、以後の文言の変更でブリッジが壊れにくい。

翻訳器に一般の pattern synonym の対応を足すことも考えた。
双方向の pattern synonym の構築側は展開で済むが、照合側は view pattern を含み、翻訳器が扱えない式に広がる。
今の翻訳の対象が要るのは構築と `diagLoc` だけなので、この二つに限る。

## 参考文献

- [ADR 0096](0096-file-names-of-positions-in-messages.md)
- [ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md)
- [ADR 0109](0109-run-the-lean-proofs-nightly.md)
- [ADR 0126](0126-staged-parser-proofs.md)
- [ADR 0131](0131-separate-caught-and-uncaught-label-proof-obligations.md)
- issue #201 Nightly Lean proofs fail on main
