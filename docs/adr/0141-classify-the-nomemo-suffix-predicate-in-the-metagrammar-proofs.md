# ADR 0141: メタ文法の証明で、`%nomemo-repeat` の接尾辞の意味述語を扱う

Status: accepted-pending

## 文脈

[ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md) の検査は、メタ文法 (`Peg.hpeg` と `PegSyntax.hpeg`) の意味述語を Lean のモデルで分類し、どの述語も評価でき、参照する名前が束縛されていることを証明する。
988ac27 (2026-12-13) は、[ADR 0129](0129-selectively-disable-repetition-memoisation.md) の `%nomemo-repeat` の書式と診断の位置を保つために、メタ文法の `Directive` に新しい意味述語を足した。
モデルはこの述語を分類できず、`verification/check.sh` の二つの定理が偽になった。
[ADR 0139](0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md) と [ADR 0140](0140-follow-repetition-memoisation-and-highlights-in-the-models.md) は、この二つの定理のモジュールを扱わない。
分類できる述語の種類を一つ足し、束縛の数え方を変える変更なので、ここで決める。

## 調査した事項

### 新しい述語

`packages/peg-grammar/grammar/Peg.hpeg:184` と `PegSyntax.hpeg:184` の `Directive` は、988ac27 で次のように変わった。

- 前: `n:(($('nomemo-repeat' !IdentChar) / Ident) ^ident)`
- 後: `n:(Ident ^ident) suffix:(&{ n == T.pack "nomemo" } $('-repeat' !IdentChar))?`

新しい述語 `n == T.pack "nomemo"` は、直前に束縛した指令の名が `nomemo` のときだけ、接尾辞 `-repeat` を読ませる。
`Ident` は `Ident <- $(IdentStart IdentChar*)` (`Peg.hpeg:172-173`) で、型は `Text` である。
メタ文法で本体が `$(...)` から始まる規則は、`Ident` だけである (`rg -n '^[A-Za-z]+ <- \$' Peg.hpeg PegSyntax.hpeg` の結果は 173 行だけ)。

### 述語の分類

`verification/MetagrammarPredicates.lean:14-15` の `invariant1_all_sites` は、生成した表のすべての述語が `classifySite` (:10) で分類できることを `decide +kernel` で示す。
`classifySite` は、表の述語の式 (前後の空白を含む生のテキスト) を、`" " ++ spelling k ++ " "` と比べる。
`SemanticPredicates.lean` の `spelling` と `kinds` は 11 種で、新しい述語はどれとも一致しない。
`#eval (classifySite ("Directive", true, " n == T.pack \"nomemo\" ")).isSome` に当たる式は `false`、既存の述語 `" isSpace (firstChar c) "` では `true` だった。
したがって `invariant1_all_sites` は偽である。

### 束縛の数え方

`verification/PredicateBindings.lean:48-51` の `invariant1_local_captures` は、各述語が参照する名前 (`captureName`) が、その位置で束縛されていることを示す。
`scope` (:19-43) は、`.bind _ name (.capture _)`、つまり `$(...)` の束縛だけを名前に数える (コメント :17-18「Only explicit text captures qualify」)。
生成器 `ExtractConcreteTerminals.hs` は、`n:(Ident ^ident)` を `.bind k "n" (.label "ident" msg (.call s r))` にする。
直下が `.capture _` でないので、`n` は数えられない。

評価のモデル `EnvironmentEval.lean:192-199` は、束縛で `hooks.bindValue` を呼び、何を入れるかは hooks が決める。
メタ文法の実行 (`MetaExecution.lean:20`) の hooks は `EnvironmentDepth.hooks` で、その `bindShape` (`EnvironmentDepth.lean:51-61`) は、形の表を引かないとき (`shapeAt` が常に `none`) 読んだテキストを名前に入れる。
したがってメタ文法の実行では、述語を評価するときの `n` は `Ident` が読んだテキストである。

### 後続のモジュール

`MetagrammarPredicates` と `PredicateBindings` を import するモジュール (`ScopedEnv`、`LoopBindings`、`MetaExecution`、`PublicGeneration`、`Boundary`、`TotalFile` など) は、この二つが通らないので通らない。
`ScopedEnv.lean:63-64,238-252` は `Kind` と `captureName` で場合を分けるので、種類を足すと場合が一つ増える。

## 実装すること

### 述語の種類を足す

`SemanticPredicates.Kind` に、束縛した名前が `nomemo` であることを表す種類 `nameIs` を足す。
`spelling` は前後の空白を除いた `n == T.pack "nomemo"` とし、`kinds` の末尾に足す。
`eval` は `env.captured == "nomemo".toList`、`Holds` は `env.captured = "nomemo".toList` とする。
`invariant1_eval_iff` と、`Kind` で場合を分ける後続の定理 (`ScopedEnv` など) に、この種類の場合を足す。
`invariant1_site_result` と `invariant1_defined` の命題の形は変えない。

### テキストを値にする規則への束縛を数える

`PredicateBindings.captureName` は、`nameIs` に `some "n"` を返す。
`scope` は、束縛の直下の `.label` を剥いで `.call _ r` に達し、`r` がテキストを値にする規則の一覧にあれば、その束縛も名前に数える。
テキストを値にする規則とは、選択肢が一つで、動作が無く、本体が `$(...)` だけの規則である。
`environmentBodyTable` は深さの規則のほかの動作を捨てるので、本体の形からはこの条件を判定できない。
そこで生成器 `ExtractConcreteTerminals.hs` が、文法から一覧を求めて表 (`textRules`) に書き出し、`scope` はそれを引数に受ける。
コメント「Only explicit text captures qualify」は、「テキストの捕捉と、テキストを値にする規則の呼び出しが束縛を作る」に書き直す。

### 束縛したテキストを示す

メタ文法の実行の hooks では、束縛した名前の値が読んだテキストであることを、`MetaExecution` の後に置く定理で示す。
Haskell の `n` がその規則の読んだテキストであることは、`$(...)` だけの規則が捕捉したテキストを返すという生成器の約束による。
この約束は今の検査でも前提にしており (`.bind _ name (.capture _)` の扱い)、ここでは新しく証明しない。

### 承認の手順

[ADR 0126](0126-staged-parser-proofs.md) の手順にならい、Lean の骨組み (定義と、証明を `by sorry` で仮置きした定理) と `docs/lean-dependencies.md` を先にレビューに出す。
指示者の承認の後に証明を書き、完成時には `sorry` を残さない。

## 実装しないこと

`nameIs` は、`nomemo` のほかの文字列に一般化しない。
メタ文法にほかの名前と比べる述語が足されたときは、そのときに種類を足す。
`Directive` の書き方 (988ac27 の変更) は変えない。
文法の述語の書式 (空白の入れ方) を変えると分類が外れるが、そのときは表の比較で検査が止まるので、書式の正規化はしない。

## 型とデータ構造

```lean
-- SemanticPredicates
inductive Kind where
  -- 今の 11 種に加えて
  | nameIs

-- PredicateBindings
def scope (sites : Array Site) (textRules : List Nat) (bound : List String) :
    Body → Option (List String)
```

## 不変条件

- I1: メタ文法の二つの表のすべての述語は、`classifySite` で分類できる (`invariant1_all_sites`)。
- I2: どの環境でも、`eval cls .nameIs env = true` は `env.captured = "nomemo".toList` と同値である。
- I3: メタ文法の二つの表のすべての規則で、述語が参照する名前はその位置で束縛されている (`invariant1_local_captures`)。
- I4: メタ文法の実行の hooks では、束縛が成功すると、環境のその名前の値は、束縛した式が読んだテキストと等しい。
- I5: 生成した `textRules` は、選択肢が一つで動作が無く本体が `$(...)` だけの規則の番号の一覧である。

| 入力 | 期待 | 不変条件 |
| --- | --- | --- |
| `%nomemo-repeat Foo 1` | `n` は `nomemo`、述語は真、接尾辞を読む | I2, I4 |
| `%nomemo Foo` | 述語は真、接尾辞が無いので読まない | I2 |
| `%token-repeat Foo` | `n` は `token`、述語は偽、接尾辞を読まない | I2 |
| `n == T.pack "nomemo"` の述語の位置 | `classifySite` が `nameIs` を返す | I1 |
| `n:(Ident ^ident)` の後の述語 | `n` が束縛されている | I3 |
| `n:(Other ^x)` で `Other` の本体が捕捉でない規則 | 束縛に数えない | I3, I5 |
| `R <- $(x) { f }` のように、捕捉に動作が付いた規則 | `textRules` に入らない | I5 |

## 受けいれ条件

- A1: `verification/check.sh` で、`MetagrammarPredicates` に依存するすべてのモジュールが、I1 と I3 の定理を理由には止まらない。
- A2: 追加と変更をした定理の公理の閉包に、`sorryAx` と未承認の公理が無い (`Audit.lean`)。

## テスト設計

I1 と I3 は、今の `invariant1_all_sites` と `invariant1_local_captures` を `decide +kernel` でカーネルに検査させる。
I2 は `invariant1_eval_iff` の `nameIs` の場合と、定理 `adr0141_i2_name_is_iff` で示す。
I4 は、`MetaExecution` の後に置く定理 `adr0141_i4_meta_binding_text` で示す。
I5 は、`ExtractConcreteTerminals.hs` の一覧を、動作の付いた規則を含む小さな文法で確かめる検査を、`check-concrete-terminals.sh` に足す。
境界の表の行は、`runFuel` と `scope` を具体的な本体に当てる例の定理 (`adr0141_i2_token_repeat_rejected` など) として置く。
A1 と A2 は、実装の後に `verification/check.sh` と、[ADR 0109](0109-run-the-lean-proofs-nightly.md) の夜間の `.github/workflows/nightly-proofs.yml` で確かめる。

## トレードオフ

文法の述語を消す方法もある。
`Directive` を 988ac27 の前の形に戻せば、モデルも定理も変えずに済む。
しかし 988ac27 は、指令の名の書式と診断の位置を保つために述語を入れたので、戻すとその直しを失う。
証明の都合で製品の振る舞いを変えるより、モデルを広げる。

`scope` の束縛を、すべての規則の呼び出しに広げる方法もある。
メタ文法の実行の hooks はどの束縛にも読んだテキストを入れるので、それでも定理は通る。
しかし、値がテキストでない規則 (`Expr` など) の束縛を述語が参照しても通ってしまい、Haskell では値とテキストが違うものを見逃す。
テキストを値にする規則に限れば、Haskell の値と環境のテキストが一致する場合だけを数えられる。

## 参考文献

- [ADR 0097](0097-verify-hpeg-and-generated-haskell-in-lean.md)
- [ADR 0109](0109-run-the-lean-proofs-nightly.md)
- [ADR 0126](0126-staged-parser-proofs.md)
- [ADR 0129](0129-selectively-disable-repetition-memoisation.md)
- [ADR 0139](0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md)
- [ADR 0140](0140-follow-repetition-memoisation-and-highlights-in-the-models.md)
