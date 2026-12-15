# Lean の公理と定理の依存関係

- 調べたコミット: `c4cff14`（Lean のコードを最後に変えたコミット）
- Lean のバージョン: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
- 範囲: root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) の変更で触った verification/ のモジュールのうち、今のソースでビルドできたもの（LabelCheckModel、CheckGroupsModel、LabelCheckTheorems、LabelsBridge、LabelsBridgeSim、LabelsBridgeCheck、TemplateSubstitutionBridge、TemplateIdentifiersProof、CodeLexerProof、TemplateBindingsProof、TemplateGuardProof、TemplateSizeProof、TemplatesTranslatedProof）。ビルドできなかったモジュールは「未確認の範囲」に書く。
- 更新した日付: 2026-12-15（「root [ADR 0139](adr/0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md) の定理」の節（コミット 38eee44）、「root [ADR 0140](adr/0140-follow-repetition-memoisation-and-highlights-in-the-models.md) の定理」の節、「root [ADR 0142](adr/0142-model-repetition-tables-in-the-runtime-core.md) の定理」の節（コミット 4ea70cc）を足した。ほかの節は 2026-12-14 のまま）

この文書は lean-dependencies スキルの手順で、ビルドした `.olean` から宣言、定理間の参照、公理への依存を取り出して作った。
範囲の外のモジュールの定理への参照は、図と表に載せない。

## root [ADR 0142](adr/0142-model-repetition-tables-in-the-runtime-core.md) の定理

この節は、root [ADR 0142](adr/0142-model-repetition-tables-in-the-runtime-core.md) で足した定義と定理を書く。
骨組みは承認を受け、すべての `sorry` を証明に置き換えた。
`exec` と `execM` の形は、骨組みの後に指示者の判断で変えた（「厳密なファイルのパーサの `exec`」を見よ）。
図の実線は、証明が使う定理を表す。
ほかの節は、この節の定理を含まない。

### 公理

この節の定理は、リポジトリの公理を足さない。
仮置きの `sorry` を置き換えた後の公理の閉包は、ほかの節と同じく Lean の標準の公理（`propext`、`Quot.sound`、`Classical.choice`）の部分集合であり、`sorryAx` を含まない。

### 定義

`RuntimeCore.lean` に、値の型を引数に持つ繰り返しの表を手で置く。
Haskell の `RepTable s` と `RepArgTable s k` は `Entry Any` を持ち、一つの表を一つの繰り返しだけが使うことを `unsafeCoerce` で信じる。
モデルは、その一つの繰り返しを型で表す。
引数の数がソースと違うので、ExtractRuntimeCore.hs はこの二つをソースの宣言と照らさない。

```lean
abbrev RepTable (σ α : Type) := Ref σ (IntMap (Entry α))
abbrev RepArgTable (σ κ α : Type) := Ref σ (IntMap (Map κ (Entry α)))
```

ExtractRuntimeCore.hs は、`RepSlot`、`repSlot`、`repArgSlot`、`iteration`、`suffixes`、`manyMemo`、`skipManyMemo` を `Internal.hs` から訳す。
`suffixes` の局所の `suffix` と `step` は、互いを呼ぶので、`partial_fixpoint` の相互定義 `suffixesSuffix` と `suffixesStep` に持ち上げる。
`toAny` と `fromAny` は、型つきの項目では恒等写像なので消える。

```lean
structure RepSlot (σ α : Type) where
  slotLookup : Nat → ST σ (Option (Entry α))
  slotInsert : Nat → Entry α → ST σ Unit
  slotDelete : Nat → ST σ Unit

mutual
def suffixesSuffix ... (c : Ctx ρ) (i : Nat) : ST σ (Res β) :=
  if not (cfgMemo (ctxConfig c)) then unP unmemoised c i
  else do
    let slot := sel (ctxStore c)
    slotLookup slot i >>= fun
      | some e => replay c e
      | none => do
        let (r, f, errs, d) ← evalBody c (T.pack rawName) i (suffixesStep cons nil unmemoised sel rawName p)
        slotInsert slot i (Entry.Entry r f errs d)
        ...
partial_fixpoint
def suffixesStep ... (c : Ctx ρ) (j : Nat) : ST σ (Res β) := do
  let saved ← saveErrors c
  unP p c j >>= fun
    | Ok k x => if k > j then unP (fmapP (cons x) (suffixesSuffix cons nil unmemoised sel rawName p)) c k else ...
    ...
partial_fixpoint
end
def manyMemo (sel : ρ → RepSlot σ (List α)) (name : String) (p : P ρ σ α) : P ρ σ (List α) :=
  suffixes (fun x xs => x :: xs) [] (many (iteration name p)) sel name p
def skipManyMemo (sel : ρ → RepSlot σ Unit) (name : String) (p : P ρ σ α) : P ρ σ Unit :=
  suffixes (fun _ _ => ()) () (skipMany (iteration name p)) sel name p
```

#### `partial_fixpoint` の単調性

`suffixesSuffix` の再帰の呼び出しは `evalBody` の引数の中にあり、`suffixesStep` の再帰の呼び出しは `unP (fmapP (cons x) ·) c k` の中にある。
Lean の `partial_fixpoint` は、`bind` や `match` の中の呼び出しは扱えるが、ほかの定義の引数の中の呼び出しは扱えない。
そこで、次の三つの補題を `@[partial_fixpoint_monotone]` で登録する。
三つとも ExtractRuntimeCore.hs が `evalBody` と `fmapP` の後に書き出す（骨組みでは `by sorry` で仮置きし、証明で置き換えた）。
三つが無いと、`suffixesSuffix` と `suffixesStep` の定義そのものが通らないことを確かめた。
`unP_monotone` は、適用された形 `unP (p g) c i` で述べないと、単調性の戦術が使わない。

```lean
theorem unP_monotone {ρ σ α γ : Type} [PartialOrder γ] (p : γ → P ρ σ α) (h : monotone p)
    (c : Ctx ρ) (i : Nat) : monotone (fun g => unP (p g) c i)
theorem fmapP_monotone {ρ σ α β γ : Type} [PartialOrder γ] (f : α → β) (p : γ → P ρ σ α)
    (h : monotone p) : monotone (fun g => fmapP f (p g))
theorem evalBody_monotone {ρ σ α γ : Type} [PartialOrder γ] (c : Ctx ρ) (name : Text) (i : Nat)
    (body : γ → P ρ σ α) (h : monotone body) : monotone (fun g => evalBody c name i (body g))
```

三つとも証明した。`evalBody_monotone` は `evalBody` を展開して `monotonicity` と `monotone_apply` で、`fmapP_monotone` は `monotone_bind` で示す。

#### 厳密なファイルのパーサの `exec` と `execM`

ADR は `exec` の繰り返しを `suffixes` で動かすと書くが、`SelfHostedRuntime.exec` の `.star` はモデルのループ（`manyGo` の形）のままにした。
モデルの `.starLoop` は反復ごとに燃料を一つ使うが、`suffixes` の反復はどれも同じ燃料で走るので、燃料ごとの一致を述べる `invariant1_exec_agrees`（I5）が成り立たなくなるからである。
生成コードと同じく `suffixes` で繰り返しを走らせるのは `SelfHostedMemo.execM` で、モデルが応答を返すときの一致を `invariant1_memo_runs` が示す。

```lean
abbrev RepValue := Option Nat × Nat
def repCons (r : Nat × Env) (rest : RepValue) : RepValue := (some (rest.1.getD r.1), max r.2.resultDepth rest.2)
def repNil : RepValue := (none, 0)
noncomputable def remAt (input : List Char) (i : Nat) : Nat  -- off の逆
noncomputable def repP (sel : ρ → RepSlot σ RepValue) (p : P ρ σ (Nat × Env)) : P ρ σ RepValue :=
  suffixes repCons repNil (fmapP (List.foldr repCons repNil) (many (iteration "rep" p))) sel "rep" p

-- execM
| .star a =>
  fmapP (fun v => (v.1.getD rem, { env with resultDepth := v.2 }))
    (repP (fun _ => repArgSlot { env with resultDepth := 0 } (repRef a))
      (fun c i => execM I fuel a (remAt I.input i) { env with resultDepth := 0 } c i))
```

`execM` の繰り返しの表は `Tables.rep : Body → IntMap (Map Env (Entry RepValue))` で、繰り返す本体ごとに一つ、位置と繰り返しの始めの環境をキーにする。
生成コードは繰り返しごとに一つの表を持ち、位置（`repSlot`）か位置と引数（`repArgSlot`）をキーにする。この違いは前提 R7 に書いた。
各反復は、繰り返しの始めの環境から結果の深さを 0 にして走る。
モデルは前の反復までの結果の深さを渡すので、反復の応答が渡された結果の深さに依らないことが要る。
`plainCalls` は、繰り返しの本体に `starChecked`（`ScopedEnv.check` を `kStar` から走らせ、結果の深さが分かって終わること）を求める。
厳密なメタ文法の 27 の繰り返しの本体はどれもこれを満たし、`rules_plainCalls` が `decide +kernel` で確かめる。

### 結論の定理

| 定理 | 示すこと |
| --- | --- |
| `RuntimeCoreProof.adr0142_i1_memo_off` (RuntimeCoreProof.lean:242) | I1。`cfgMemo` が切れていれば、`manyMemo` は `many (iteration name p)` に、`skipManyMemo` は `skipMany (iteration name p)` に等しい |
| `RuntimeCoreProof.adr0142_i2_suffixes_outcome` (:249) | I2。`suffixes_outcome` と同じ命題 |
| `RuntimeCoreProof.adr0142_i3_suffixes_stores` (:261) | I3。`suffixes_miss_stores` と同じ命題 |
| `RuntimeCoreProof.adr0142_i1_off_runs_many`、`adr0142_i2_empty_slot_evaluates`、`adr0142_i2_second_call_replays`、`adr0142_i3_empty_match_stores`、`adr0142_i2_label_passes` (:850-878) | 境界の表の行。`List Unit` の表が一つのストア、`defaultConfig` の文脈、空の世界で `manyMemo` を走らせる |
| `SelfHostedTranslatedProof.invariant1_translated_file_value` (SelfHostedTranslatedProof.lean:77) | I4。命題を述べ直した。`File` は `Ws`、表 `peg'rep'File'1` のスロットでの `HsPegRt.manyMemo` による `TopItem` の繰り返し、ラベル `top` の終端の検査の順に走り、`manyMemo` のリストを返す |
| `SelfHostedRuntime.invariant1_exec_agrees` (SelfHostedRuntime.lean:636) | I5。命題も証明も変えない |
| `SelfHostedMemo.invariant1_memo_runs` (SelfHostedMemo.lean:1086) | 命題は変えない。`.star` の場合を `star_suffix` で示す |

I6 は定理ではなく、check-translate-selfhosted.sh の変異（`Comment` の繰り返しが `peg'rep'Ws'1` を使う）で確かめる。

### 補題

| 補題 | 命題の要旨 | 使われる先 |
| --- | --- | --- |
| `unP_monotone`、`fmapP_monotone`、`evalBody_monotone` (TranslatedRuntimeCore、生成) | 上の「`partial_fixpoint` の単調性」 | `suffixesSuffix`、`suffixesStep` の定義 |
| `RuntimeCoreProof.SlotStoreOnly` (:190、構造体) | スロットの前提 R1。引くことは世界を変えず、入れることはストアだけを変える | `suffixes_outcome` |
| `RuntimeCoreProof.repSlot_storeOnly`、`repArgSlot_storeOnly` (:194、:198) | `StoreOnly` な表のスロットは `SlotStoreOnly` である | `suffixes_outcome` を `repSlot` と `repArgSlot` に使うとき |
| `RuntimeCoreProof.suffixes_outcome` (:205) | `Strict`、`cfgMemo` が入っていること、`suffixesStep` の `BodySpec`、`SlotStoreOnly`、`w.logs = []` の下で、スロットが項目を持たないか、エラーの切片が空で評価と同じ項目を持つとき、`suffixes` は `Outcome` を満たす | I2、`invariant1_memo_runs` の `.star` |
| `RuntimeCoreProof.suffixes_miss_stores` (:218) | 表のスロットで項目が無い位置を評価すると、その項目を入れる | I3、`invariant1_memo_runs` の `.star` |
| `RuntimeCoreProof.manyMemo_off`、`skipManyMemo_off` (:231、:236) | I1 の二つの半分 | I1 |
| `RuntimeCoreProof.invariant1_translated_manyMemo_step` (:511) | `invariant1_translated_many_step` に当たる `manyMemo` の一歩。`suffixesStep` は、ラベルの送出をそのまま返し、入力を読んだ成功では値を残りの `manyMemo` の前に置き、ほかは空の列を返す | I4 の値（FileTops の値との対応） |
| `SelfHostedRuntime.remAt_off` (SelfHostedRuntime.lean:524) | `rem ≤ input.length` なら `remAt input (off input rem) = rem` | `star_step`、`star_many` |
| `SelfHostedMemo.star_iter_rel` (SelfHostedMemo.lean:704) | `starChecked` な本体は、結果の深さだけが違う二つの環境から、結果の深さの等しい関係した応答を返す（`ScopedEnv.invariant1_scope_sound`） | `star_shift` |
| `SelfHostedMemo.star_shift` (:735) | 結果の深さ `M` から始めたモデルのループは、0 から始めたときの応答の結果の深さを `M` 以上に上げたものを返す | `star_step`、`star_many` |
| `SelfHostedMemo.star_step`、`star_many`、`star_unmemo`、`star_suffix` (:816-998) | `execM` の接尾辞の一歩、メモ化を切ったときの `many`、表を使う接尾辞が、モデルのループの応答と `RepRes` で合い、表の整合を保つ | `invariant1_memo_runs` の `.star` |
| `SelfHostedMemo.evalBody_runsSome` (:332) | `evalBody_runsM` の、結果を述語で述べる形 | `star_suffix` |

### 依存図

実線は、矢印の先の定理が元の定理を使うことを表す。
点線は公理への依存である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    propext["propext"]
    choice["Classical.choice"]
    quot["Quot.sound"]
  end
  mono["unP_monotone / fmapP_monotone / evalBody_monotone"]
  defs["suffixesSuffix / suffixesStep / manyMemo / skipManyMemo（定義）"]
  slot["repSlot_storeOnly / repArgSlot_storeOnly"]
  outcome["suffixes_outcome"]
  stores["suffixes_miss_stores"]
  off["manyMemo_off / skipManyMemo_off"]
  step["invariant1_translated_manyMemo_step"]
  i1["adr0142_i1_memo_off"]
  i2["adr0142_i2_suffixes_outcome"]
  i3["adr0142_i3_suffixes_stores"]
  rows["境界の表の五つの行"]
  filev["invariant1_translated_file_value"]
  remat["remAt_off"]
  shift["star_iter_rel / star_shift"]
  suffix["star_step / star_many / star_unmemo / star_suffix"]
  scope["ScopedEnv.invariant1_scope_sound"]
  memo["invariant1_memo_runs"]
  propext -.-> outcome
  choice -.-> outcome
  quot -.-> outcome
  propext -.-> remat
  mono --> defs
  defs --> outcome
  defs --> stores
  defs --> off
  defs --> step
  defs --> filev
  slot --> outcome
  off --> i1
  outcome --> i2
  stores --> i3
  outcome --> rows
  stores --> rows
  off --> rows
  step --> filev
  defs --> suffix
  scope --> shift
  shift --> suffix
  remat --> suffix
  suffix --> memo
```

### ビルドの範囲

コミット 4ea70cc で、Lean 4.36.0 と `-DwarningAsError=true` で RuntimeCore、TranslatedRuntimeCore（生成）、RuntimeCoreProof、SelfHostedTranslatedProof、SelfHostedRuntime、SelfHostedMemo を警告もエラーも無くコンパイルした。
`#print axioms` の閉包に `sorryAx` は無い。
厳密なファイルのパーサでは、`Directive` の `%nomemo-repeat` の接尾辞（root [ADR 0141](adr/0141-classify-the-nomemo-suffix-predicate-in-the-metagrammar-proofs.md)）を ExtractSelfHostedFile.hs が読み、TranslatedStrictFile と SelfHostedFileProof は通った。
その後の StrictComment、StrictParameterGuards、DirectiveSuccess、DirectiveAssembly、DirectiveSequence、DirectiveSourceDiagnostic は、命題に書いた場所の番号が接尾辞で一つずつずれたので通らない。これらは命題を変える必要があり、指示者の判断を待つ。

## root [ADR 0141](adr/0141-classify-the-nomemo-suffix-predicate-in-the-metagrammar-proofs.md) の定理

この節は、root [ADR 0141](adr/0141-classify-the-nomemo-suffix-predicate-in-the-metagrammar-proofs.md) で足した定理と、場合を足した定理の依存関係を書く。
骨組み (ccdb7a2) をレビューに出し、承認の後に `sorry` を証明に置き換えた。
この節は、証明を書いたコミット e8af03c で調べた。
ほかの節は、この節の定理を含まない。

### 公理

この節の定理は、リポジトリの公理を新しく置かない。
`#print axioms` で調べた公理の閉包は、どの定理でも Lean の標準の公理 (`propext`、`Quot.sound`、`Classical.choice`) の部分集合で、`sorryAx` を含まない。

### 定義

述語の種類 `nameIs` は、束縛した指令の名が `nomemo` であることを表す。
`eval` は Bool の比較で、`Holds` は同じ比較の命題である。
`PredicateBindings.captureName` は `nameIs` に `some "n"` を返すので、述語は環境の `n` のテキストを読む。

```lean
-- SemanticPredicates.lean
inductive Kind where
  | space | identStart | identChar | hsIdent | typeText | argument
  | paramForm | paramType | depth | unicodeEscape | classItem
  | nameIs
-- eval:     | .nameIs => env.captured == "nomemo".toList
-- spelling: | .nameIs => "n == T.pack \"nomemo\""
-- Holds:    | .nameIs => env.captured = "nomemo".toList
```

`scope` は、束縛の直下の `.label` を剥いで `.call _ r` に達し、`r` が `textRules` にあれば、その束縛も名前に数える。
`textRules` は、生成器 `ExtractConcreteTerminals.hs` が各表に書き出す、テキストを値にする規則の番号の一覧である。
今の二つのメタ文法では、どちらも `[8]` (`Ident`) になる。

```lean
-- PredicateBindings.lean
def callsTextRule (textRules : List Nat) : Body → Bool
  | .label _ _ a => callsTextRule textRules a
  | .call _ rule => textRules.contains rule
  | _ => false

def bindsText (textRules : List Nat) : Body → Bool
  | .capture _ => true
  | a => callsTextRule textRules a

def scope (sites : Array Site) (textRules : List Nat) (bound : List String) :
    Body → Option (List String)
  -- .bind _ name a: bindsText textRules a なら name を足し、そうでなければ name を外す
```

境界の表の I2 の行は、`Directive` (どちらの表でも 12 番) を行の始めから走らせる `runDirective` で述べる。

```lean
-- NomemoSuffix.lean
def nomemoSite : Site := ("Directive", true, " n == T.pack \"nomemo\" ")
def directiveRule : Nat := 12
def bound (env : Env) (name : String) : Bool := env.captures.any fun pair => pair.1 == name
def runDirective (mode : Bool) (line : String) (fuel : Nat) : Option Reply :=
  runFuel (context mode line.toList) fuel ((context mode line.toList).rules directiveRule)
    line.length {}
```

### 結論の定理

| 定理 | 示すこと | 証明 |
| --- | --- | --- |
| `MetagrammarPredicates.invariant1_all_sites` (MetagrammarPredicates.lean:14) | I1。二つの表のすべての述語を `classifySite` で分類できる。命題も証明も変えない | `decide +kernel` |
| `PredicateBindings.invariant1_local_captures` (PredicateBindings.lean:62) | I3。二つの表のすべての規則で、述語が読む名前が束縛されている。`allScoped` に `textRules` を渡す形に述べ直した。証明は変えない | `decide +kernel` |
| `SemanticPredicates.adr0141_i2_name_is_iff` (SemanticPredicates.lean:129) | I2。`eval cls .nameIs e = true ↔ e.captured = "nomemo".toList` | `invariant1_eval_iff` の `nameIs` の場合 |
| `NomemoSuffix.adr0141_i4_meta_binding_text` (NomemoSuffix.lean:32) | I4。メタ文法の実行で `.bind site name body` が成功すると、`out.lookup name = matchedText input remaining rest` | `runFuel` の `.bind` の場合を開き、hooks の `bindShape` が形の表を引かないことから示す |
| `NomemoSuffix.adr0141_i1_nameIs_site` (:57) | 境界の表の I1 の行。`classifySite nomemoSite = some .nameIs` で、二つの表がこの位置を含む | `decide +kernel` |
| `NomemoSuffix.adr0141_i2_nomemo_repeat_accepted` (:91) | 境界の表の I2、I4 の行。`%nomemo-repeat Foo 1` で `n` は `nomemo`、`suffix` は `-repeat`、`raw` は `Foo 1` | `decide +kernel` で走らせた結果から取り出す |
| `NomemoSuffix.adr0141_i2_nomemo_accepted` (:105) | 境界の表の I2 の行。`%nomemo Foo` で `n` は `nomemo`、`suffix` は束縛されない | `decide +kernel` で走らせた結果から取り出す |
| `NomemoSuffix.adr0141_i2_token_repeat_rejected` (:119) | 境界の表の I2 の行。`%token-repeat Foo` で `n` は `token`、`suffix` は束縛されず、`raw` は `-repeat Foo` | `decide +kernel` で走らせた結果から取り出す |
| `NomemoSuffix.adr0141_i3_text_rule_binds` (:133) | 境界の表の I3 の行。`textRules` にある規則を `.label` の下で呼ぶ束縛の後で、述語の `n` が束縛されている | `simp` で `scope` を計算する |
| `NomemoSuffix.adr0141_i3_other_rule_unbound` (:142) | 境界の表の I3、I5 の行。`textRules` にない規則の束縛では、`scope` が `none` を返す | `simp` で `scope` を計算する |

I2 から I4 の行の三つは、`mode` が `false` (Peg.hpeg) と `true` (PegSyntax.hpeg) のどちらでも述べる。
I2 の行の三つは、fuel を 2000 とし、`mode` で場合を分けて `decide +kernel` で走らせる。
I5 は Lean の定理でなく、`check-concrete-terminals.sh` の検査で確かめる。
動作の付いた規則 `B <- $('b') { () }` を含む小さな文法で、`textRules` が `[1]` になることを確かめる。

### 補題

| 補題 | 命題の要旨 | 使われる先 |
| --- | --- | --- |
| `SemanticPredicates.invariant1_eval_iff` (SemanticPredicates.lean:98) | `eval cls k e = true ↔ Holds cls e k`。`nameIs` の場合を足し (:110)、`simp [eval, Holds]` で示した | `adr0141_i2_name_is_iff`、`MetagrammarPredicates.invariant1_site_result` |

`ScopedEnv.predicate_same` と `EnvProjection.actual_predicate_only_reads` は、`Kind` の場合を `_` と `cases kind <;> simp` で扱うので、証明を変えずに `nameIs` の場合も通った。

### 依存図

実線は、矢印の先の定理が元の定理を使うことを表す。
点線は公理への依存である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    propext["propext"]
    choice["Classical.choice"]
    quot["Quot.sound"]
  end
  evaliff["SemanticPredicates.invariant1_eval_iff"]
  i2["adr0141_i2_name_is_iff"]
  siteresult["MetagrammarPredicates.invariant1_site_result"]
  i4["adr0141_i4_meta_binding_text"]
  i1row["adr0141_i1_nameIs_site"]
  i2rows["adr0141_i2_nomemo_repeat_accepted / nomemo_accepted / token_repeat_rejected"]
  i3rows["adr0141_i3_text_rule_binds / other_rule_unbound"]
  propext -.-> evaliff
  quot -.-> evaliff
  choice -.-> evaliff
  propext -.-> i4
  choice -.-> i4
  quot -.-> i4
  evaliff --> i2
  evaliff --> siteresult
  propext -.-> i1row
  choice -.-> i1row
  quot -.-> i1row
  propext -.-> i2rows
  choice -.-> i2rows
  quot -.-> i2rows
  propext -.-> i3rows
  choice -.-> i3rows
  quot -.-> i3rows
```

I4 と境界の表の六つの定理は、定義を計算して示すので、範囲のほかの定理を使わない。
I2 の行の三つは、同じモジュールの private な補題 `of_rowCheck` (計算の結果から環境を取り出す) だけを使う。
`invariant1_all_sites` と `invariant1_local_captures` は `decide +kernel` で示し、ほかの定理を使わないので、図に載せない。

### ビルドの範囲

作業用のディレクトリで、check.sh と同じ順に次のモジュールを `-DwarningAsError=true` でコンパイルし、どれも終了コード 0 で、警告もエラーも無かった。

- SemanticPredicates、EnvironmentEval、ConcreteTables (生成)、GhcPredicates (生成)、MetagrammarPredicates、PredicateBindings
- EnvironmentDepth、EnvironmentActual、MetaExecution、NomemoSuffix
- EnvProjection、EnvProjectionPredicate、ScopedEnv、LoopBindings

`check-semantic-predicates.sh` と `check-concrete-terminals.sh` (I5 の検査を含む) も、終了コード 0 で終わった。
ScopedEnv の `metaRulesChecked_eq` と LoopBindings の `metaLoopsBindNothing_eq` は、`decide +kernel` のまま通った。
A1 と A2 の残り (check.sh の全体と Audit.lean) は、ほかの ADR の作業を合わせた後に確かめる。

### `sorry` の位置と感染

この節の範囲のファイル (SemanticPredicates.lean、MetagrammarPredicates.lean、PredicateBindings.lean、NomemoSuffix.lean) を `rg -n 'sorry'` で探した結果は 0 件だった。
`invariant1_eval_iff`、`adr0141_i2_name_is_iff`、`invariant1_all_sites`、`invariant1_site_result`、`invariant1_local_captures` と NomemoSuffix の七つの定理の公理の閉包は、どれも `propext`、`Classical.choice`、`Quot.sound` で、`sorryAx` を含まない。

## root [ADR 0139](adr/0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md) の定理

この節は、root [ADR 0139](adr/0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md) で足した定理と、命題を述べ直した定理の依存関係を書く。
骨組み (12b4a1e) をレビューに出した後、`sorry` を証明に置き換えた。
図の実線は、証明が実際に使う定理を表す。
ほかの節は root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) の範囲のままで、この節の定理を含まない。

### 公理

この節の定理は、リポジトリの公理を使わない。
`#print axioms` で調べた公理の閉包は、どの定理でも Lean の標準の公理（`propext`、`Quot.sound`、`Classical.choice`）の部分集合で、`sorryAx` を含まない。
`adr0139_i5_known_eq` は公理に依存しない。

### 定義

`DiagnosticText.lean` は、`Peg.Grammar` の `renderMessage`、`lineColumn`、`diagParts` を Haskell と同じ式で置く。
Assemble.hs の翻訳 (AssembleTranslated) は、この三つを持たないからである。
`relocateDiagnostic` は、root [ADR 0140](adr/0140-follow-repetition-memoisation-and-highlights-in-the-models.md) が翻訳に足した `AssembleTranslated.relocateDiagnostic` を使う。

```lean
def lineColumn : Loc → String
  | .Loc _ l c => String.ofList (intChars l ++ ':' :: intChars c)

def renderMessage (display : Loc → String) (parts : List MessagePart) : String :=
  String.join (parts.map fun
    | .Words t => t
    | .Place p => display p)

def diagParts : Diagnostic → List MessagePart
  | .DiagnosticWith _ ps => ps

def text : Diagnostic → String
  | .DiagnosticWith l ps => String.ofList (locChars l ++ ':' :: (renderMessage lineColumn ps).toList)
```

`PublicGeneration.lean` の `checkDiag` は、モデルの診断の文言を `LabelCheck.renderMessage LabelCheck.lineColumn d.msg` に描画してから、`Words` 一つの診断として `text` で書く。
`ofCheckDiag` と `ofLabelsDiag` は、位置と部品の列を一つずつ AssembleTranslated の型に写す。
`ofAssemble` は `grammarNoMemoRepeats` と `grammarHighlights` を読まず、`toTranslated` はこの二つの欄を空の列にする（[ADR 0139](adr/0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md) の「実装しないこと」により、モデルはこの二つの欄の値を述べない）。

`AssembleValidation.lean` は、`known` に `"nomemo-repeat"` と `"highlight"` を Haskell と同じ順に足し、`Kind` に `invalidHighlight`、`duplicateHighlight`、`invalidNoMemoRepeat`、`duplicateNoMemoRepeat` を足す。
`otherViolations` は、空でない引数について、`highlightName`（`highlightArg` が受理する規則名）と `noMemoRepeatPair`（`noMemoRepeatArg` が受理する規則名と数値）が無いものを形の誤りに、受理した規則名と組の重複を重複にする。
言語名と数値は `String.toList` の上で読む。カーネルが `decide` で境界の行を簡約できるようにするためである。

### 結論の定理

| 定理 | 示すこと |
| --- | --- |
| `DiagnosticText.adr0139_i1_read_text` (DiagnosticText.lean:275) | I1。`read (text d)` は位置と描画した文言を返す |
| `DiagnosticText.adr0139_i2_text_eq_iff` (:280) | I2。テキストが等しいことは、位置と描画した文言が等しいことと同値である |
| `DiagnosticText.adr0139_i4_relocate_file_keeps_text` (:286) | I4。行と桁を保つ写像では、`relocateDiagnostic` は描画した文言を変えない |
| `DiagnosticText.adr0139_i1_empty_message`、`adr0139_i2_split_words_same_text`、`adr0139_i2_place_file_same_text`、`adr0139_i2_other_loc_other_text`、`adr0139_i4_line_move_changes_text` (:295-330) | 境界の表の I1、I2、I4 の行 |
| `PublicGeneration.adr0139_i3_check_diag_eq_iff` (PublicGeneration.lean:1277) | I3。`checkDiag` が等しいことは、位置と描画した文言が等しいことと同値である |
| `PublicGeneration.adr0139_i3_split_words_same_check_diag` (:1285) | 境界の表の I3 の行 |
| `PublicGeneration.checkStage_translated`、`checkLibrary_text`、`warnings_text` | 命題は変えない。部品の列を写す `checkDiag_check`、`checkDiag_labels` の上で証明し直した |
| `ImportProof.inFile_agrees` (PublicImportProof.lean:208) | 命題は変えない。翻訳した `inFile` は `relocateDiagnostic` で描画した文言を保つ |
| `AssembleTranslatedProof.adr0139_i5_known_eq` (AssembleTranslatedProof.lean:2033) | I5。`rfl` で示す |
| `AssembleTranslatedProof.adr0139_i6_assemble_accepts_iff` (:2037) | I6。翻訳した `assemble` とモデルが、二つの指令を含めて同じ入力を受理する |
| `AssembleValidation.adr0139_i6_*` の九つ (AssembleValidation.lean:508-547) | 境界の表の I6 の行。`decide +kernel` で示す |

### 補題

| 補題 | 命題の要旨 | 使われる先 |
| --- | --- | --- |
| `DiagnosticText.read_text` (:199) | `read (text d) = some (diagLoc d, renderMessage lineColumn (diagParts d))` | `loc_text`、`message_text`、`text_eq_iff`、I1 |
| `DiagnosticText.text_eq_iff` (:220) | I2 と同じ | I2、境界の行、`checkDiag_check`、`checkDiag_eq_iff`、`inFile_agrees` |
| `DiagnosticText.renderMessage_relocate_file` (:260) | I4 と同じ | I4、`inFile_agrees` |
| `DiagnosticText.lineColumn_of_keeps`、`lineColumn_injective_line` (:236、:248) | `lineColumn` は行と桁だけを読み、行を保つ | `renderMessage_relocate_file`、`adr0139_i4_line_move_changes_text` |
| `DiagnosticText.natChars_eq_toDigits`、`ofList_intChars_ofNat` (:141 ほか) | `intChars` で書いた自然数は `toString` に等しい | `PublicGeneration.lineColumn_hLoc` |
| `PublicGeneration.render_words`、`lineColumn_hLoc`、`render_check`、`render_labels` (:1148-1182) | 二つの描画が、モデルの位置と部品の列の上で一致する | `checkDiag_check`、`checkDiag_labels`、`checkDiag_message`、`checkDiag_eq_iff` |
| `PublicGeneration.checkDiag_eq_iff` (:1264) | I3 と同じ | I3、境界の行 |
| `AssembleTranslatedProof.highlightArg_name`、`noMemoRepeatArg_pair` (:1100、:1167) | 翻訳した `highlightArg` と `noMemoRepeatArg` が受理する名前と組は、モデルの `highlightName` と `noMemoRepeatPair` のものである | `highlightArgs_map`、`noMemoRepeatArgs_map` |
| `AssembleTranslatedProof.highlight_ok_iff`、`noMemoRepeat_ok_iff`、`highlight_dup_iff`、`noMemoRepeat_dup_iff` (:1229-1298) | 二つの指令の誤りと重複が、翻訳とモデルで一致する | `errors_nil_iff` |
| `AssembleTranslatedProof.errors_nil_iff` (:1300) | 命題は変えない。翻訳の誤りの列が空であることは、モデルの違反が無いことと同値である | `assemble_ok_iff`、I6 |

### 依存図

実線は、矢印の先の定理が元の定理を使うことを表す。
点線は公理への依存である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    propext["propext"]
    choice["Classical.choice"]
    quot["Quot.sound"]
  end
  read_text["DiagnosticText.read_text"]
  loc_text["DiagnosticText.loc_text"]
  message_text["DiagnosticText.message_text"]
  text_eq_iff["DiagnosticText.text_eq_iff"]
  relocate["DiagnosticText.renderMessage_relocate_file"]
  i1["adr0139_i1_read_text"]
  i2["adr0139_i2_text_eq_iff"]
  i4["adr0139_i4_relocate_file_keeps_text"]
  ofnat["DiagnosticText.ofList_intChars_ofNat"]
  render["render_check / render_labels / lineColumn_hLoc"]
  check["checkDiag_check / checkDiag_labels"]
  ceq["PublicGeneration.checkDiag_eq_iff"]
  i3["adr0139_i3_check_diag_eq_iff"]
  stage["checkStage_translated / checkLibrary_text / warnings_text"]
  infile["ImportProof.inFile_agrees"]
  args["highlightArg_name / noMemoRepeatArg_pair"]
  okdup["highlight_ok_iff / noMemoRepeat_ok_iff / highlight_dup_iff / noMemoRepeat_dup_iff"]
  enil["AssembleTranslatedProof.errors_nil_iff"]
  okiff["AssembleTranslatedProof.assemble_ok_iff"]
  i5["adr0139_i5_known_eq"]
  i6["adr0139_i6_assemble_accepts_iff"]
  propext -.-> read_text
  choice -.-> read_text
  quot -.-> read_text
  propext -.-> relocate
  quot -.-> relocate
  propext -.-> enil
  choice -.-> enil
  quot -.-> enil
  read_text --> loc_text
  read_text --> message_text
  read_text --> i1
  read_text --> text_eq_iff
  text_eq_iff --> i2
  relocate --> i4
  ofnat --> render
  render --> check
  text_eq_iff --> check
  check --> stage
  text_eq_iff --> ceq
  ceq --> i3
  loc_text --> infile
  message_text --> infile
  text_eq_iff --> infile
  relocate --> infile
  args --> okdup
  okdup --> enil
  i5 --> enil
  enil --> okiff
  okiff --> i6
```

### ビルドの範囲

DiagnosticText、AssembleValidation、AssembleTextProof、AssembleExportProof、AssembleStringProof、AssembleDirectiveProof、AssembleTranslatedProof は `-DwarningAsError=true` で警告もエラーも無くコンパイルできた（`check-translate-assemble.sh` は終了コード 0 で、三つの変異を退けた）。
PublicGeneration と Boundary もエラー無くコンパイルできたが、その依存のうち MetagrammarPredicates、PredicateBindings と、その後のいくつかのモジュールは、今のソースでは `decide +kernel` が通らない（[ADR 0139](adr/0139-follow-message-parts-and-new-directives-in-the-stage-proofs.md) の範囲の外）ので、作業用の写しでその証明を `sorry` にしてコンパイルした。
PublicImportProof の `inFile_agrees` は、`ImportTranslated` と `PublicGeneration` だけを読む作業用のファイルで `-DwarningAsError=true` でコンパイルし、公理の閉包を確かめた。
同じファイルのほかの定理は、翻訳の関数名の番号が変わったこと（`exprRefs_124` が `exprRefs_140` になった）と `directiveRules` が `grammarNoMemoRepeats` を読むようになったことで失敗し、これは root [ADR 0140](adr/0140-follow-repetition-memoisation-and-highlights-in-the-models.md) の範囲である。

## 公理の一覧

範囲の中に、リポジトリが宣言した公理は無い。
範囲の定理が依存する公理は、Lean の標準の公理だけである。

| 公理 | 概要 | なぜ必要か | 由来 | 依存する定理の数 |
| --- | --- | --- | --- | --- |
| `Classical.choice` | 選択公理。空でない型から元を一つ選ぶ。 | Lean の標準の公理。`Decidable` を古典的に得るとき（`Classical.propDecidable`、`by_cases` の一部、`noncomputable` な定義）に入る。 | Lean の組み込み | 279 |
| `Quot.sound` | 商の健全性。関係で結ばれた元の商は等しい。 | Lean の標準の公理。関数の外延性（`funext`）を通して入る。 | Lean の組み込み | 437 |
| `propext` | 命題の外延性。等しい真理値の命題は等しい。 | Lean の標準の公理。`simp`、`rw` などが命題を書き換えるときに入る。 | Lean の組み込み | 469 |

## モジュールの依存図

実線は、矢印の先のモジュールの定理が、元のモジュールの定理を使うことを表す。
`sorry` に感染した定理を含むモジュールは無い。

```mermaid
flowchart TB
  LabelCheckModel["LabelCheckModel"]
  CheckGroupsModel["CheckGroupsModel"]
  LabelCheckTheorems["LabelCheckTheorems"]
  LabelsBridge["LabelsBridge"]
  LabelsBridgeSim["LabelsBridgeSim"]
  LabelsBridgeCheck["LabelsBridgeCheck"]
  TemplateSubstitutionBridge["TemplateSubstitutionBridge"]
  TemplateIdentifiersProof["TemplateIdentifiersProof"]
  CodeLexerProof["CodeLexerProof"]
  TemplateBindingsProof["TemplateBindingsProof"]
  TemplateGuardProof["TemplateGuardProof"]
  TemplateSizeProof["TemplateSizeProof"]
  TemplatesTranslatedProof["TemplatesTranslatedProof"]
  LabelCheckModel --> CheckGroupsModel
  LabelCheckModel --> LabelsBridge
  LabelCheckModel --> LabelsBridgeCheck
  LabelsBridge --> LabelsBridgeCheck
  LabelsBridge --> LabelsBridgeSim
  LabelsBridgeSim --> LabelsBridgeCheck
  TemplateSubstitutionBridge --> TemplateBindingsProof
  TemplateSubstitutionBridge --> TemplateGuardProof
  TemplateSubstitutionBridge --> TemplateSizeProof
```

## モジュールごとの節

### `LabelCheckModel`

- ファイル: `verification/LabelCheckModel.lean`
- 定理: 11 個（結論 4 個、補題 7 個）

目的: `Peg.Grammar.Labels` の `labelWarnings`、`stripLabels`、`stripLabelsAs` と、それらが呼ぶ関数を関数ごとに写したモデル（ファイルの頭の注釈）。診断の文言と判定の理由は、root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) により `List MessagePart` で持つ。定理は、燃料つきの再帰が止まることを示す補助である。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.LabelCheck.item_expr_lt` | 未確認。命題: `∀ {l : PegHs.LabelCheck.Loc} {b : Option String} {e : PegHs.LabelCheck.Expr} {is : List PegHs.LabelCheck.Item}, sizeOf e < sizeOf ((l, b, e) :: is)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 136 |
| `PegHs.LabelCheck.dropWhile_lt` | 未確認。命題: `∀ {p : Char → Bool} {c : Char} {cs : List Char}, p c = true → (List.dropWhile p (c :: cs)).length < (c :: cs).length` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 588 |
| `PegHs.LabelCheck.nullableExpr_mono` | 未確認。命題: `∀ {k k' : List String}, PegHs.LabelCheck.Sub k k' → ∀ (e : PegHs.LabelCheck.Expr), PegHs.LabelCheck.nullableExpr k e = true → PegHs.LabelCheck.nullableExpr k' e = true` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 711 |
| `PegHs.LabelCheck.nullableAlts_mono` | 未確認。命題: `∀ {k k' : List String}, PegHs.LabelCheck.Sub k k' → ∀ (as : List (List PegHs.LabelCheck.Item)), PegHs.LabelCheck.nullableAlts k as = true → PegHs.LabelCheck.nullableAlts k' as = true` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 739 |

#### 補題

| 補題 | 命題 | 使われる先 | 行 |
| --- | --- | --- | --- |
| `PegHs.LabelCheck.length_dropWhile_le'` | `∀ (p : Char → Bool) (l : List Char), (List.dropWhile p l).length ≤ l.length` | `dropWhile_lt` | 580 |
| `PegHs.LabelCheck.nullableItems_mono` | `∀ {k k' : List String}, PegHs.LabelCheck.Sub k k' → ∀ (is : List PegHs.LabelCheck.Item), PegHs.LabelCheck.nullableItems k is = true → PegHs.LabelCheck.nullableItems k' is = true` | `nullStep_mono` | 731 |
| `PegHs.LabelCheck.nullStep_mono` | `∀ {rules : List PegHs.LabelCheck.Rule} {k k' : List String}, PegHs.LabelCheck.Sub k k' → PegHs.LabelCheck.Sub (PegHs.LabelCheck.nullStep rules k) (PegHs.LabelCheck.nullStep rules k')` | `nullableGo_e`、`nullableGo_stable` | 750 |
| `PegHs.LabelCheck.nullStep_names` | `∀ (rules : List PegHs.LabelCheck.Rule) (k : List String), PegHs.LabelCheck.Sub (PegHs.LabelCheck.nullStep rules k) (List.map (fun x => x.name) rules)` | `nullableGo_e`、`nullableGo_stable` | 759 |
| `PegHs.LabelCheck.filter_length_le` | `∀ {α : Type} (l : List α) (p q : α → Bool), (∀ (y : α), p y = true → q y = true) → (List.filter p l).length ≤ (List.filter q l).length` | `unseen_append_le`、`filter_length_lt` | 766 |
| `PegHs.LabelCheck.filter_length_lt` | `∀ {α : Type} (l : List α) (p q : α → Bool), (∀ (y : α), p y = true → q y = true) → ∀ (x : α), x ∈ l → q x = true → p x = false → (List.filter p l).length < (List.filter q l).length` | `unseen_append_lt`、`missing_lt` | 778 |
| `PegHs.LabelCheck.missing_lt` | `∀ {names a b : List String}, PegHs.LabelCheck.Sub a b → PegHs.LabelCheck.Sub b names → PegHs.LabelCheck.setEq b a = false → (List.filter (fun x => !b.contains x) names).length < (List.filter (fun x => !a.contains x) names).length` | `nullableGo_e`、`nullableGo_stable` | 794 |

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_LabelCheck_item_expr_lt["item_expr_lt"]
  n_PegHs_LabelCheck_length_dropWhile_le_["length_dropWhile_le'"]
  n_PegHs_LabelCheck_dropWhile_lt["dropWhile_lt"]
  n_PegHs_LabelCheck_nullableExpr_mono["nullableExpr_mono"]
  n_PegHs_LabelCheck_nullableItems_mono["nullableItems_mono"]
  n_PegHs_LabelCheck_nullableAlts_mono["nullableAlts_mono"]
  n_PegHs_LabelCheck_nullStep_mono["nullStep_mono"]
  n_PegHs_LabelCheck_nullStep_names["nullStep_names"]
  n_PegHs_LabelCheck_filter_length_le["filter_length_le"]
  n_PegHs_LabelCheck_filter_length_lt["filter_length_lt"]
  n_PegHs_LabelCheck_missing_lt["missing_lt"]
  n_PegHs_LabelCheck_length_dropWhile_le_ --> n_PegHs_LabelCheck_dropWhile_lt
  n_PegHs_LabelCheck_nullableItems_mono --> n_PegHs_LabelCheck_nullStep_mono
  n_PegHs_LabelCheck_filter_length_le --> n_PegHs_LabelCheck_filter_length_lt
  n_PegHs_LabelCheck_filter_length_lt --> n_PegHs_LabelCheck_missing_lt
  n_propext -.-> n_PegHs_LabelCheck_item_expr_lt
  n_Quot_sound -.-> n_PegHs_LabelCheck_item_expr_lt
  n_propext -.-> n_PegHs_LabelCheck_length_dropWhile_le_
  n_Quot_sound -.-> n_PegHs_LabelCheck_length_dropWhile_le_
  n_propext -.-> n_PegHs_LabelCheck_nullableExpr_mono
  n_Classical_choice -.-> n_PegHs_LabelCheck_nullableExpr_mono
  n_Quot_sound -.-> n_PegHs_LabelCheck_nullableExpr_mono
  n_propext -.-> n_PegHs_LabelCheck_nullableItems_mono
  n_Classical_choice -.-> n_PegHs_LabelCheck_nullableItems_mono
  n_Quot_sound -.-> n_PegHs_LabelCheck_nullableItems_mono
  n_propext -.-> n_PegHs_LabelCheck_nullableAlts_mono
  n_Classical_choice -.-> n_PegHs_LabelCheck_nullableAlts_mono
  n_Quot_sound -.-> n_PegHs_LabelCheck_nullableAlts_mono
  n_propext -.-> n_PegHs_LabelCheck_nullStep_names
  n_Classical_choice -.-> n_PegHs_LabelCheck_nullStep_names
  n_Quot_sound -.-> n_PegHs_LabelCheck_nullStep_names
  n_propext -.-> n_PegHs_LabelCheck_filter_length_le
  n_Quot_sound -.-> n_PegHs_LabelCheck_filter_length_le
  n_Classical_choice -.-> n_PegHs_LabelCheck_missing_lt
```

### `CheckGroupsModel`

- ファイル: `verification/CheckGroupsModel.lean`
- 定理: 7 個（結論 6 個、補題 1 個）

目的: `Peg.Grammar.Check` の `check` と、それが呼ぶ関数を関数ごとに写したモデル（ファイルの頭の注釈）。診断は LabelCheckModel の `Diagnostic` を使い、`diag l m` は `[.words m]` を作る（root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md)）。定理は、再帰が止まることを示す補助である。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.CheckGroups.exprNullableWith_mono` | 未確認。命題: `∀ {rec : PegHs.CheckGroups.Recovery} {k k' : List String}, PegHs.LabelCheck.Sub k k' → ∀ (e : PegHs.LabelCheck.Expr), PegHs.CheckGroups.exprNullableWith rec k e = true → PegHs.CheckGroups.exprNullableWith rec k' e = true` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 347 |
| `PegHs.CheckGroups.altsNullableWith_mono` | 未確認。命題: `∀ {rec : PegHs.CheckGroups.Recovery} {k k' : List String}, PegHs.LabelCheck.Sub k k' → ∀ (as : List (List PegHs.LabelCheck.Item)), PegHs.CheckGroups.altsNullableWith rec k as = true → PegHs.CheckGroups.altsNullableWith rec k' as = true` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 382 |
| `PegHs.CheckGroups.nullStepWith_mono` | 未確認。命題: `∀ {rec : PegHs.CheckGroups.Recovery} {rules : List PegHs.CheckGroups.Rule} {k k' : List String}, PegHs.LabelCheck.Sub k k' → PegHs.LabelCheck.Sub (PegHs.CheckGroups.nullStepWith rec rules k) (PegHs.CheckGroups.nullStepWith rec rules k')` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 393 |
| `PegHs.CheckGroups.nullStepWith_names` | 未確認。命題: `∀ (rec : PegHs.CheckGroups.Recovery) (rules : List PegHs.CheckGroups.Rule) (k : List String), PegHs.LabelCheck.Sub (PegHs.CheckGroups.nullStepWith rec rules k) (List.map (fun x => x.name) rules)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 400 |
| `PegHs.CheckGroups.unseen_append_le` | 未確認。命題: `∀ (univ seen next : List String), PegHs.CheckGroups.unseen univ (seen ++ next) ≤ PegHs.CheckGroups.unseen univ seen` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 484 |
| `PegHs.CheckGroups.unseen_append_lt` | 未確認。命題: `∀ (univ seen next : List String) (x : String), x ∈ univ → x ∈ next → ¬x ∈ seen → PegHs.CheckGroups.unseen univ (seen ++ next) < PegHs.CheckGroups.unseen univ seen` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 492 |

#### 補題

| 補題 | 命題 | 使われる先 | 行 |
| --- | --- | --- | --- |
| `PegHs.CheckGroups.seqNullableWith_mono` | `∀ {rec : PegHs.CheckGroups.Recovery} {k k' : List String}, PegHs.LabelCheck.Sub k k' → ∀ (is : List PegHs.LabelCheck.Item), PegHs.CheckGroups.seqNullableWith rec k is = true → PegHs.CheckGroups.seqNullableWith rec k' is = true` | `nullStepWith_mono` | 374 |

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_CheckGroups_exprNullableWith_mono["exprNullableWith_mono"]
  n_PegHs_CheckGroups_seqNullableWith_mono["seqNullableWith_mono"]
  n_PegHs_CheckGroups_altsNullableWith_mono["altsNullableWith_mono"]
  n_PegHs_CheckGroups_nullStepWith_mono["nullStepWith_mono"]
  n_PegHs_CheckGroups_nullStepWith_names["nullStepWith_names"]
  n_PegHs_CheckGroups_unseen_append_le["unseen_append_le"]
  n_PegHs_CheckGroups_unseen_append_lt["unseen_append_lt"]
  n_PegHs_CheckGroups_seqNullableWith_mono --> n_PegHs_CheckGroups_nullStepWith_mono
  n_propext -.-> n_PegHs_CheckGroups_exprNullableWith_mono
  n_Classical_choice -.-> n_PegHs_CheckGroups_exprNullableWith_mono
  n_Quot_sound -.-> n_PegHs_CheckGroups_exprNullableWith_mono
  n_propext -.-> n_PegHs_CheckGroups_seqNullableWith_mono
  n_Classical_choice -.-> n_PegHs_CheckGroups_seqNullableWith_mono
  n_Quot_sound -.-> n_PegHs_CheckGroups_seqNullableWith_mono
  n_propext -.-> n_PegHs_CheckGroups_altsNullableWith_mono
  n_Classical_choice -.-> n_PegHs_CheckGroups_altsNullableWith_mono
  n_Quot_sound -.-> n_PegHs_CheckGroups_altsNullableWith_mono
  n_propext -.-> n_PegHs_CheckGroups_nullStepWith_names
  n_Classical_choice -.-> n_PegHs_CheckGroups_nullStepWith_names
  n_Quot_sound -.-> n_PegHs_CheckGroups_nullStepWith_names
  n_propext -.-> n_PegHs_CheckGroups_unseen_append_le
  n_Classical_choice -.-> n_PegHs_CheckGroups_unseen_append_le
  n_Quot_sound -.-> n_PegHs_CheckGroups_unseen_append_le
  n_propext -.-> n_PegHs_CheckGroups_unseen_append_lt
  n_Classical_choice -.-> n_PegHs_CheckGroups_unseen_append_lt
  n_Quot_sound -.-> n_PegHs_CheckGroups_unseen_append_lt
```

### `LabelCheckTheorems`

- ファイル: `verification/LabelCheckTheorems.lean`
- 定理: 52 個（結論 37 個、補題 15 個）

目的: ラベルの除去と警告の性質を、LabelCheckModel の上で示す（ファイルの頭の注釈、verification/README.md の「ラベルの検査」）。root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) の I5 と、描画した文言の補題を含む。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.LabelCheck.itemsHasLabel_unlabelItems` | 未確認。命題: `∀ (is : List PegHs.LabelCheck.Item), PegHs.LabelCheck.itemsHasLabel (PegHs.LabelCheck.unlabelItems is) = false` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 123 |
| `PegHs.LabelCheck.altsHasLabel_unlabelAlts` | 未確認。命題: `∀ (as : List (List PegHs.LabelCheck.Item)), PegHs.LabelCheck.altsHasLabel (PegHs.LabelCheck.unlabelAlts as) = false` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 129 |
| `PegHs.LabelCheck.listHasLabel_unlabelList` | 未確認。命題: `∀ (es : List PegHs.LabelCheck.Expr), PegHs.LabelCheck.listHasLabel (PegHs.LabelCheck.unlabelList es) = false` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 135 |
| `PegHs.LabelCheck.unlabelItems_of_noLabel` | 未確認。命題: `∀ (is : List PegHs.LabelCheck.Item), PegHs.LabelCheck.itemsHasLabel is = false → PegHs.LabelCheck.unlabelItems is = is` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 154 |
| `PegHs.LabelCheck.unlabelAlts_of_noLabel` | 未確認。命題: `∀ (as : List (List PegHs.LabelCheck.Item)), PegHs.LabelCheck.altsHasLabel as = false → PegHs.LabelCheck.unlabelAlts as = as` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 161 |
| `PegHs.LabelCheck.unlabelList_of_noLabel` | 未確認。命題: `∀ (es : List PegHs.LabelCheck.Expr), PegHs.LabelCheck.listHasLabel es = false → PegHs.LabelCheck.unlabelList es = es` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 168 |
| `PegHs.LabelCheck.unlabelExpr_idem` | Erasing labels twice is erasing them once.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 177 |
| `PegHs.LabelCheck.unlabelExpr_stripExpr` | After erasing every label, the stripped expression is the expression.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 182 |
| `PegHs.LabelCheck.unlabelAlts_stripAlts` | 未確認。命題: `∀ (as : List (List PegHs.LabelCheck.Item)), PegHs.LabelCheck.unlabelAlts (PegHs.LabelCheck.stripAlts as) = PegHs.LabelCheck.unlabelAlts as` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 198 |
| `PegHs.LabelCheck.stripItems_eq_unlabelItems` | 未確認。命題: `∀ (is : List PegHs.LabelCheck.Item), PegHs.LabelCheck.itemsHasTemplate is = false → PegHs.LabelCheck.stripItems is = PegHs.LabelCheck.unlabelItems is` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 218 |
| `PegHs.LabelCheck.stripAlts_eq_unlabelAlts` | 未確認。命題: `∀ (as : List (List PegHs.LabelCheck.Item)), PegHs.LabelCheck.altsHasTemplate as = false → PegHs.LabelCheck.stripAlts as = PegHs.LabelCheck.unlabelAlts as` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 226 |
| `PegHs.LabelCheck.hasLabel_stripExpr` | Without template calls, no label is left.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 236 |
| `PegHs.LabelCheck.stripExpr_of_noLabel` | An expression without labels is not changed.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 241 |
| `PegHs.LabelCheck.stripLabels_rules` | The rules of the stripped grammar: the same rules, alternatives and items, in the same order, with the same names, parameters, locations, bindings and other fields; each item's expression is stripped.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 259 |
| `PegHs.LabelCheck.stripLabels_unlabel_rules` | After erasing the labels, the stripped rules are the rules.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 265 |
| `PegHs.LabelCheck.stripLabels_fields` | The fields of the stripped grammar other than the rules.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 270 |
| `PegHs.LabelCheck.stripLabelsAs_fields` | `stripLabelsAs` is `stripLabels` with the module name replaced, at the same location.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 278 |
| `PegHs.LabelCheck.recoveryEntries_spec` | The entries that stripLabels adds ([ADR 0038](adr/0038-label-check-precision-and-strip-labels-entries.md)): recovery rules, each once, none already the start rule or an entry, and every recovery rule is then the start rule or an entry.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 325 |
| `PegHs.LabelCheck.exprSites_labels` | 未確認。命題: `∀ (rn : String) (fs : List PegHs.LabelCheck.Frame) (l : PegHs.LabelCheck.Loc) (e : PegHs.LabelCheck.Expr), List.filterMap PegHs.LabelCheck.siteLabel (PegHs.LabelCheck.exprSites rn fs l e) = PegHs.LabelCheck.exprLabels e` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 367 |
| `PegHs.LabelCheck.itemSites_labels` | 未確認。命題: `∀ (rn : String) (outer : List PegHs.LabelCheck.Frame) (galts : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)) (body : Bool) (k : Nat) (is : List PegHs.LabelCheck.Item) (j : Nat) (items : List PegHs.LabelCheck.Item), List.filterMap PegHs.LabelCheck.siteLabel (PegHs.LabelCheck.itemSites rn outer galts body k is j items) = PegHs.LabelCheck.itemsLabels items` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 392 |
| `PegHs.LabelCheck.sites_labels` | The check judges every label of a rule once, in the order of the grammar (labels inside template arguments, which an expanded grammar does not have, excepted).（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 404 |
| `PegHs.LabelCheck.labelWarnings_eq_nil_iff` | No warning exactly when every label not named in %safe is safe.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 459 |
| `PegHs.LabelCheck.unlabelGrammar_noLabel` | 未確認。命題: `∀ (g : PegHs.LabelCheck.Grammar) (r : PegHs.LabelCheck.Rule), r ∈ (PegHs.LabelCheck.unlabelGrammar g).rules → ∀ (a : PegHs.LabelCheck.Alt), a ∈ r.alts → ∀ (i : PegHs.LabelCheck.Item), i ∈ a.items → PegHs.LabelCheck.hasLabel i.snd.snd = false` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 484 |
| `PegHs.LabelCheck.unlabelGrammar_fields` | The grammar the check analyses keeps %recover, the entries, the start rule, %safe and the other fields; unlike `stripLabels` it adds no entry ([ADR 0087](adr/0087-other-labels-do-not-change-the-label-check.md)).（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 497 |
| `PegHs.LabelCheck.unlabelFrames_noLabel` | The frames of a label lose the frames of the labels around it, and the items they hold lose their labels.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 506 |
| `PegHs.LabelCheck.verdict_ignores_other_labels` | Two grammars that are the same after erasing labels, and labels whose frames and bodies are the same after erasing labels, get the same verdict: the other labels do not change it.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 534 |
| `PegHs.LabelCheck.unlabelExpr_label` | Putting a label on an expression does not change the grammar the check analyses.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 542 |
| `PegHs.LabelCheck.verdict_in_lookahead` | A label in a lookahead is safe: a throw there is a failure of the lookahead's body, as without the label ([ADR 0021](adr/0021-error-recovery.md), [ADR 0028](adr/0028-label-safety-check.md)).（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 554 |
| `PegHs.LabelCheck.verdict_unchecked_growing` | A label in a growing alternative of a rule in indirect or hidden left recursion cannot be checked ([ADR 0028](adr/0028-label-safety-check.md)).（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 562 |
| `PegHs.LabelCheck.ruleFailed_recovery` | The failure of a recovery rule's body stops there.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 573 |
| `PegHs.LabelCheck.ruleSucceeded_recovery` | The success of a recovery rule stops there.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 579 |
| `PegHs.LabelCheck.ruleSucceeded_entry` | After an entry rule, the input may end: a label whose failure lets an entry succeed with the end of the input next may reject valid input ([ADR 0028](adr/0028-label-safety-check.md), [ADR 0038](adr/0038-label-check-precision-and-strip-labels-entries.md)).（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 585 |
| `PegHs.LabelCheck.renderMessage_nil` | 未確認。命題: `∀ (display : PegHs.LabelCheck.Loc → String), PegHs.LabelCheck.renderMessage display [] = ""` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 603 |
| `PegHs.LabelCheck.renderMessage_words` | A message of words alone renders to its words.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 623 |
| `PegHs.LabelCheck.renderMessage_verdictMessage` | The message of a warning renders to its preamble followed by the rendered reason.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 628 |
| `PegHs.LabelCheck.adr0138_i5_render_matches_legacy` | **root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) I5.** At each of the five places where the check writes a position in a reason (`compareWith` of `failed`, `again` of `succeeded`, the next item of `succeeded`, and the `&` and `!` lookaheads of `succeeded`), the reason rendered with `lineColumn` is the text that the check wrote with `showLoc` before the reasons kept their positions.（出どころ: 定理の直前の docstring） | root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) の不変条件 I5 を示す。 | 642 |
| `PegHs.LabelCheck.labels_reject_with_diagnostic` | Labels make the generation fail only with `--Werror`, and then with at least one diagnostic; with `--strip-labels` there is no warning and no such failure.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 676 |

#### 補題

| 補題 | 命題 | 使われる先 | 行 |
| --- | --- | --- | --- |
| `PegHs.LabelCheck.hasLabel_unlabelExpr` | `∀ (e : PegHs.LabelCheck.Expr), PegHs.LabelCheck.hasLabel (PegHs.LabelCheck.unlabelExpr e) = false` | `hasLabel_stripExpr`、`unlabelExpr_idem`、`unlabelFrames_noLabel`、`unlabelGrammar_noLabel` | 114 |
| `PegHs.LabelCheck.unlabelExpr_of_noLabel` | `∀ (e : PegHs.LabelCheck.Expr), PegHs.LabelCheck.hasLabel e = false → PegHs.LabelCheck.unlabelExpr e = e` | `stripExpr_of_noLabel`、`unlabelExpr_idem` | 143 |
| `PegHs.LabelCheck.unlabelItems_stripItems` | `∀ (is : List PegHs.LabelCheck.Item), PegHs.LabelCheck.unlabelItems (PegHs.LabelCheck.stripItems is) = PegHs.LabelCheck.unlabelItems is` | `stripLabels_unlabel_rules` | 192 |
| `PegHs.LabelCheck.stripExpr_eq_unlabelExpr` | `∀ (e : PegHs.LabelCheck.Expr), PegHs.LabelCheck.hasTemplate e = false → PegHs.LabelCheck.stripExpr e = PegHs.LabelCheck.unlabelExpr e` | `hasLabel_stripExpr`、`stripExpr_of_noLabel` | 207 |
| `PegHs.LabelCheck.stripItems_eq_map` | `∀ (is : List PegHs.LabelCheck.Item), PegHs.LabelCheck.stripItems is = List.map (fun i => (i.fst, i.snd.fst, PegHs.LabelCheck.stripExpr i.snd.snd)) is` | `stripLabels_rules` | 245 |
| `PegHs.LabelCheck.unlabelItems_eq_map` | `∀ (is : List PegHs.LabelCheck.Item), PegHs.LabelCheck.unlabelItems is = List.map (fun i => (i.fst, i.snd.fst, PegHs.LabelCheck.unlabelExpr i.snd.snd)) is` | `unlabelFrames_noLabel`、`unlabelGrammar_noLabel` | 249 |
| `PegHs.LabelCheck.recoveryGo_spec` | `∀ (seen : List String) (rs : List (PegHs.LabelCheck.Loc × String)), (∀ (r : PegHs.LabelCheck.Loc × String), r ∈ PegHs.LabelCheck.recoveryGo seen rs → r ∈ rs ∧ ¬r.snd ∈ seen) ∧ (List.map (fun x => x.snd) (PegHs.LabelCheck.recoveryGo seen rs)).Nodup ∧ ∀ (r : PegHs.LabelCheck.Loc × String), r ∈ rs → r.snd ∈ seen ∨ r.snd ∈ List.map (fun x => x.snd) (PegHs.LabelCheck.recoveryGo seen rs)` | `recoveryEntries_spec` | 281 |
| `PegHs.LabelCheck.altSites_labels` | `∀ (rn : String) (outer : List PegHs.LabelCheck.Frame) (galts : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)) (body : Bool) (k : Nat) (gs : List (List PegHs.LabelCheck.Item)), List.filterMap PegHs.LabelCheck.siteLabel (PegHs.LabelCheck.altSites rn outer galts body k gs) = PegHs.LabelCheck.altsLabels gs` | `sites_labels` | 384 |
| `PegHs.LabelCheck.verdictMessage_spec` | `∀ (name : String) (v : PegHs.LabelCheck.Verdict) (msg : List PegHs.LabelCheck.MessagePart), PegHs.LabelCheck.verdictMessage name v = some msg ↔ (∃ why, v = PegHs.LabelCheck.Verdict.mayReject why ∧ msg = PegHs.LabelCheck.MessagePart.words ("the label " ++ name ++ " may reject valid input: where it fails, ") :: why) ∨ ∃ why, v = PegHs.LabelCheck.Verdict.unchecked why ∧ msg = PegHs.LabelCheck.MessagePart.words ("the label " ++ name ++ " cannot be checked: ") :: why` | `mem_labelWarnings`、`renderMessage_verdictMessage` | 415 |
| `PegHs.LabelCheck.mem_labelWarnings` | `∀ (keyOf : Nat → List PegHs.LabelCheck.Item → String) (g : PegHs.LabelCheck.Grammar) (d : PegHs.LabelCheck.Diagnostic), d ∈ PegHs.LabelCheck.labelWarningsBy keyOf g ↔ ∃ s, s ∈ List.flatMap PegHs.LabelCheck.sites g.rules ∧ ∃ l x name, s.expr = PegHs.LabelCheck.Expr.label l x name ∧ ¬name ∈ List.map (fun x => x.snd) g.safe ∧ d.loc = s.loc ∧ ((∃ why, PegHs.LabelCheck.siteVerdict keyOf g s x = PegHs.LabelCheck.Verdict.mayReject why ∧ d.msg = PegHs.LabelCheck.MessagePart.words ("the label " ++ name ++ " may reject valid input: where it fails, ") :: why) ∨ ∃ why, PegHs.LabelCheck.siteVerdict keyOf g s x = PegHs.LabelCheck.Verdict.unchecked why ∧ d.msg = PegHs.LabelCheck.MessagePart.words ("the label " ++ name ++ " cannot be checked: ") :: why)` | `labelWarnings_eq_nil_iff` | 424 |
| `PegHs.LabelCheck.run_one_failed` | `∀ (ctx : PegHs.LabelCheck.Ctx) (rule : String) (fs : List PegHs.LabelCheck.Frame) (k : PegHs.LabelCheck.CharSet), (PegHs.LabelCheck.run ctx 1).failed rule fs ([], 0) k [] = PegHs.LabelCheck.failedBody ctx (PegHs.LabelCheck.run ctx 0) rule fs [] 0 k [PegHs.LabelCheck.failedKey ctx rule fs [] 0 k]` | `verdict_in_lookahead`、`verdict_unchecked_growing` | 547 |
| `PegHs.LabelCheck.succeeded_in_lookahead` | `∀ (ctx : PegHs.LabelCheck.Ctx) (R : PegHs.LabelCheck.Rec) (rule : String) (l : PegHs.LabelCheck.Loc) (rest : List PegHs.LabelCheck.Frame) (k : PegHs.LabelCheck.CharSet) (V : PegHs.LabelCheck.Visited), PegHs.LabelCheck.succeededBody ctx R rule (PegHs.LabelCheck.Frame.and l :: rest) k V = some (PegHs.LabelCheck.Verdict.mayReject [PegHs.LabelCheck.MessagePart.words "the lookahead at ", PegHs.LabelCheck.MessagePart.place l, PegHs.LabelCheck.MessagePart.words " can match"], V) ∧ PegHs.LabelCheck.succeededBody ctx R rule (PegHs.LabelCheck.Frame.not l :: rest) k V = some (PegHs.LabelCheck.Verdict.mayReject [PegHs.LabelCheck.MessagePart.words "the lookahead at ", PegHs.LabelCheck.MessagePart.place l, PegHs.LabelCheck.MessagePart.words " can match"], V)` | `adr0138_i5_render_matches_legacy` | 593 |
| `PegHs.LabelCheck.foldl_append_string` | `∀ (a : String) (l : List String), List.foldl (fun x1 x2 => x1 ++ x2) a l = a ++ List.foldl (fun x1 x2 => x1 ++ x2) "" l` | `renderMessage_cons` | 605 |
| `PegHs.LabelCheck.renderMessage_cons` | `∀ (display : PegHs.LabelCheck.Loc → String) (p : PegHs.LabelCheck.MessagePart) (ps : List PegHs.LabelCheck.MessagePart), PegHs.LabelCheck.renderMessage display (p :: ps) = (match p with \| PegHs.LabelCheck.MessagePart.words t => t \| PegHs.LabelCheck.MessagePart.place l => display l) ++ PegHs.LabelCheck.renderMessage display ps` | `adr0138_i5_render_matches_legacy`、`renderMessage_verdictMessage`、`renderMessage_words` | 614 |
| `PegHs.LabelCheck.werror_rejects_iff` | `∀ (werror : Bool) (warnings : List PegHs.LabelCheck.Diagnostic), PegHs.LabelCheck.werrorRejects werror warnings = true ↔ werror = true ∧ 1 ≤ warnings.length` | `labels_reject_with_diagnostic` | 670 |

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。
定理が 40 個を超えるので、結論の定理と公理だけを描く。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_LabelCheck_itemsHasLabel_unlabelItems["itemsHasLabel_unlabelItems"]
  n_PegHs_LabelCheck_altsHasLabel_unlabelAlts["altsHasLabel_unlabelAlts"]
  n_PegHs_LabelCheck_listHasLabel_unlabelList["listHasLabel_unlabelList"]
  n_PegHs_LabelCheck_unlabelItems_of_noLabel["unlabelItems_of_noLabel"]
  n_PegHs_LabelCheck_unlabelAlts_of_noLabel["unlabelAlts_of_noLabel"]
  n_PegHs_LabelCheck_unlabelList_of_noLabel["unlabelList_of_noLabel"]
  n_PegHs_LabelCheck_unlabelExpr_idem["unlabelExpr_idem"]
  n_PegHs_LabelCheck_unlabelExpr_stripExpr["unlabelExpr_stripExpr"]
  n_PegHs_LabelCheck_unlabelAlts_stripAlts["unlabelAlts_stripAlts"]
  n_PegHs_LabelCheck_stripItems_eq_unlabelItems["stripItems_eq_unlabelItems"]
  n_PegHs_LabelCheck_stripAlts_eq_unlabelAlts["stripAlts_eq_unlabelAlts"]
  n_PegHs_LabelCheck_hasLabel_stripExpr["hasLabel_stripExpr"]
  n_PegHs_LabelCheck_stripExpr_of_noLabel["stripExpr_of_noLabel"]
  n_PegHs_LabelCheck_stripLabels_rules["stripLabels_rules"]
  n_PegHs_LabelCheck_stripLabels_unlabel_rules["stripLabels_unlabel_rules"]
  n_PegHs_LabelCheck_stripLabels_fields["stripLabels_fields"]
  n_PegHs_LabelCheck_stripLabelsAs_fields["stripLabelsAs_fields"]
  n_PegHs_LabelCheck_recoveryEntries_spec["recoveryEntries_spec"]
  n_PegHs_LabelCheck_exprSites_labels["exprSites_labels"]
  n_PegHs_LabelCheck_itemSites_labels["itemSites_labels"]
  n_PegHs_LabelCheck_sites_labels["sites_labels"]
  n_PegHs_LabelCheck_labelWarnings_eq_nil_iff["labelWarnings_eq_nil_iff"]
  n_PegHs_LabelCheck_unlabelGrammar_noLabel["unlabelGrammar_noLabel"]
  n_PegHs_LabelCheck_unlabelGrammar_fields["unlabelGrammar_fields"]
  n_PegHs_LabelCheck_unlabelFrames_noLabel["unlabelFrames_noLabel"]
  n_PegHs_LabelCheck_verdict_ignores_other_labels["verdict_ignores_other_labels"]
  n_PegHs_LabelCheck_unlabelExpr_label["unlabelExpr_label"]
  n_PegHs_LabelCheck_verdict_in_lookahead["verdict_in_lookahead"]
  n_PegHs_LabelCheck_verdict_unchecked_growing["verdict_unchecked_growing"]
  n_PegHs_LabelCheck_ruleFailed_recovery["ruleFailed_recovery"]
  n_PegHs_LabelCheck_ruleSucceeded_recovery["ruleSucceeded_recovery"]
  n_PegHs_LabelCheck_ruleSucceeded_entry["ruleSucceeded_entry"]
  n_PegHs_LabelCheck_renderMessage_nil["renderMessage_nil"]
  n_PegHs_LabelCheck_renderMessage_words["renderMessage_words"]
  n_PegHs_LabelCheck_renderMessage_verdictMessage["renderMessage_verdictMessage"]
  n_PegHs_LabelCheck_adr0138_i5_render_matches_legacy["adr0138_i5_render_matches_legacy"]
  n_PegHs_LabelCheck_labels_reject_with_diagnostic["labels_reject_with_diagnostic"]
  n_propext -.-> n_PegHs_LabelCheck_itemsHasLabel_unlabelItems
  n_Quot_sound -.-> n_PegHs_LabelCheck_itemsHasLabel_unlabelItems
  n_propext -.-> n_PegHs_LabelCheck_altsHasLabel_unlabelAlts
  n_Quot_sound -.-> n_PegHs_LabelCheck_altsHasLabel_unlabelAlts
  n_propext -.-> n_PegHs_LabelCheck_listHasLabel_unlabelList
  n_Quot_sound -.-> n_PegHs_LabelCheck_listHasLabel_unlabelList
  n_propext -.-> n_PegHs_LabelCheck_unlabelItems_of_noLabel
  n_Quot_sound -.-> n_PegHs_LabelCheck_unlabelItems_of_noLabel
  n_propext -.-> n_PegHs_LabelCheck_unlabelAlts_of_noLabel
  n_Quot_sound -.-> n_PegHs_LabelCheck_unlabelAlts_of_noLabel
  n_propext -.-> n_PegHs_LabelCheck_unlabelList_of_noLabel
  n_Quot_sound -.-> n_PegHs_LabelCheck_unlabelList_of_noLabel
  n_propext -.-> n_PegHs_LabelCheck_unlabelExpr_idem
  n_Quot_sound -.-> n_PegHs_LabelCheck_unlabelExpr_idem
  n_propext -.-> n_PegHs_LabelCheck_unlabelExpr_stripExpr
  n_Quot_sound -.-> n_PegHs_LabelCheck_unlabelExpr_stripExpr
  n_propext -.-> n_PegHs_LabelCheck_unlabelAlts_stripAlts
  n_Quot_sound -.-> n_PegHs_LabelCheck_unlabelAlts_stripAlts
  n_propext -.-> n_PegHs_LabelCheck_stripItems_eq_unlabelItems
  n_Quot_sound -.-> n_PegHs_LabelCheck_stripItems_eq_unlabelItems
  n_propext -.-> n_PegHs_LabelCheck_stripAlts_eq_unlabelAlts
  n_Quot_sound -.-> n_PegHs_LabelCheck_stripAlts_eq_unlabelAlts
  n_propext -.-> n_PegHs_LabelCheck_hasLabel_stripExpr
  n_Quot_sound -.-> n_PegHs_LabelCheck_hasLabel_stripExpr
  n_propext -.-> n_PegHs_LabelCheck_stripExpr_of_noLabel
  n_Quot_sound -.-> n_PegHs_LabelCheck_stripExpr_of_noLabel
  n_propext -.-> n_PegHs_LabelCheck_stripLabels_rules
  n_Classical_choice -.-> n_PegHs_LabelCheck_stripLabels_rules
  n_Quot_sound -.-> n_PegHs_LabelCheck_stripLabels_rules
  n_propext -.-> n_PegHs_LabelCheck_stripLabels_unlabel_rules
  n_Classical_choice -.-> n_PegHs_LabelCheck_stripLabels_unlabel_rules
  n_Quot_sound -.-> n_PegHs_LabelCheck_stripLabels_unlabel_rules
  n_propext -.-> n_PegHs_LabelCheck_stripLabels_fields
  n_Classical_choice -.-> n_PegHs_LabelCheck_stripLabels_fields
  n_Quot_sound -.-> n_PegHs_LabelCheck_stripLabels_fields
  n_propext -.-> n_PegHs_LabelCheck_stripLabelsAs_fields
  n_Classical_choice -.-> n_PegHs_LabelCheck_stripLabelsAs_fields
  n_Quot_sound -.-> n_PegHs_LabelCheck_stripLabelsAs_fields
  n_propext -.-> n_PegHs_LabelCheck_recoveryEntries_spec
  n_Classical_choice -.-> n_PegHs_LabelCheck_recoveryEntries_spec
  n_Quot_sound -.-> n_PegHs_LabelCheck_recoveryEntries_spec
  n_propext -.-> n_PegHs_LabelCheck_exprSites_labels
  n_Quot_sound -.-> n_PegHs_LabelCheck_exprSites_labels
  n_propext -.-> n_PegHs_LabelCheck_itemSites_labels
  n_Quot_sound -.-> n_PegHs_LabelCheck_itemSites_labels
  n_propext -.-> n_PegHs_LabelCheck_sites_labels
  n_Quot_sound -.-> n_PegHs_LabelCheck_sites_labels
  n_propext -.-> n_PegHs_LabelCheck_labelWarnings_eq_nil_iff
  n_Classical_choice -.-> n_PegHs_LabelCheck_labelWarnings_eq_nil_iff
  n_Quot_sound -.-> n_PegHs_LabelCheck_labelWarnings_eq_nil_iff
  n_propext -.-> n_PegHs_LabelCheck_unlabelGrammar_noLabel
  n_Quot_sound -.-> n_PegHs_LabelCheck_unlabelGrammar_noLabel
  n_propext -.-> n_PegHs_LabelCheck_unlabelGrammar_fields
  n_Quot_sound -.-> n_PegHs_LabelCheck_unlabelGrammar_fields
  n_propext -.-> n_PegHs_LabelCheck_unlabelFrames_noLabel
  n_Quot_sound -.-> n_PegHs_LabelCheck_unlabelFrames_noLabel
  n_propext -.-> n_PegHs_LabelCheck_verdict_ignores_other_labels
  n_Classical_choice -.-> n_PegHs_LabelCheck_verdict_ignores_other_labels
  n_Quot_sound -.-> n_PegHs_LabelCheck_verdict_ignores_other_labels
  n_propext -.-> n_PegHs_LabelCheck_unlabelExpr_label
  n_Quot_sound -.-> n_PegHs_LabelCheck_unlabelExpr_label
  n_propext -.-> n_PegHs_LabelCheck_verdict_in_lookahead
  n_Classical_choice -.-> n_PegHs_LabelCheck_verdict_in_lookahead
  n_Quot_sound -.-> n_PegHs_LabelCheck_verdict_in_lookahead
  n_propext -.-> n_PegHs_LabelCheck_verdict_unchecked_growing
  n_Classical_choice -.-> n_PegHs_LabelCheck_verdict_unchecked_growing
  n_Quot_sound -.-> n_PegHs_LabelCheck_verdict_unchecked_growing
  n_propext -.-> n_PegHs_LabelCheck_ruleFailed_recovery
  n_Classical_choice -.-> n_PegHs_LabelCheck_ruleFailed_recovery
  n_Quot_sound -.-> n_PegHs_LabelCheck_ruleFailed_recovery
  n_propext -.-> n_PegHs_LabelCheck_ruleSucceeded_recovery
  n_Classical_choice -.-> n_PegHs_LabelCheck_ruleSucceeded_recovery
  n_Quot_sound -.-> n_PegHs_LabelCheck_ruleSucceeded_recovery
  n_propext -.-> n_PegHs_LabelCheck_ruleSucceeded_entry
  n_Classical_choice -.-> n_PegHs_LabelCheck_ruleSucceeded_entry
  n_Quot_sound -.-> n_PegHs_LabelCheck_ruleSucceeded_entry
  n_propext -.-> n_PegHs_LabelCheck_renderMessage_nil
  n_propext -.-> n_PegHs_LabelCheck_renderMessage_words
  n_Quot_sound -.-> n_PegHs_LabelCheck_renderMessage_words
  n_propext -.-> n_PegHs_LabelCheck_renderMessage_verdictMessage
  n_Quot_sound -.-> n_PegHs_LabelCheck_renderMessage_verdictMessage
  n_propext -.-> n_PegHs_LabelCheck_adr0138_i5_render_matches_legacy
  n_Classical_choice -.-> n_PegHs_LabelCheck_adr0138_i5_render_matches_legacy
  n_Quot_sound -.-> n_PegHs_LabelCheck_adr0138_i5_render_matches_legacy
  n_propext -.-> n_PegHs_LabelCheck_labels_reject_with_diagnostic
  n_Classical_choice -.-> n_PegHs_LabelCheck_labels_reject_with_diagnostic
  n_Quot_sound -.-> n_PegHs_LabelCheck_labels_reject_with_diagnostic
```

### `LabelsBridge`

- ファイル: `verification/LabelsBridge.lean`
- 定理: 275 個（結論 51 個、補題 224 個）

目的: 翻訳した `Peg.Grammar.Labels`（LabelsTranslated）と LabelCheckModel の対応のうち、訪問済みの集合を通らない関数の一致を示す（ファイルの頭の注釈）。モデルの値を翻訳の型へ埋め込む `eLoc`、`eParts`、`eVerdict`、`eDiag` などを定める。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.LabelsBridge.Eventually.and` | 未確認。命題: `∀ {P Q : Nat → Prop}, PegHs.LabelsBridge.Eventually P → PegHs.LabelsBridge.Eventually Q → PegHs.LabelsBridge.Eventually fun n => P n ∧ Q n` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 34 |
| `PegHs.LabelsBridge.Eventually.pred` | A fuel one less: `P` from some bound on gives `P (n - 1)` from one more on.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 45 |
| `PegHs.LabelsBridge.eList_map` | 未確認。命題: `∀ (es : List PegHs.LabelCheck.Expr), PegHs.LabelsBridge.eList es = List.map PegHs.LabelsBridge.eExpr es` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 111 |
| `PegHs.LabelsBridge.show_nat` | 未確認。命題: `∀ (n : Nat), HsText.pack (HsInt.show ↑n) = toString n` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 170 |
| `PegHs.LabelsBridge.cp_inj` | 未確認。命題: `∀ {p q : Nat × Nat}, PegHs.LabelsBridge.cp p = PegHs.LabelsBridge.cp q → p = q` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 253 |
| `PegHs.LabelsBridge.insertOn_e` | 未確認。命題: `∀ (x : Nat × Nat) (l : List (Nat × Nat)), HsList.insertOn Prod.fst (PegHs.LabelsBridge.cp x) (List.map PegHs.LabelsBridge.cp l) = List.map PegHs.LabelsBridge.cp (PegHs.LabelCheck.insertFst x l)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 267 |
| `PegHs.LabelsBridge.eCS_rs` | 未確認。命題: `∀ (c : PegHs.LabelCheck.CharSet), PegHs.LabelsBridge.eCS c = LabelsTranslated.CharSet.CharSet (List.map PegHs.LabelsBridge.cp c.rs) c.eof` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 316 |
| `PegHs.LabelsBridge.none_e` | 未確認。命題: `LabelsTranslated.none_ = PegHs.LabelsBridge.eCS PegHs.LabelCheck.CharSet.none` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 419 |
| `PegHs.LabelsBridge.bottom_e` | 未確認。命題: `LabelsTranslated.bottom = PegHs.LabelsBridge.eAbs PegHs.LabelCheck.bottom` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 468 |
| `PegHs.LabelsBridge.uncons_toList` | 未確認。命題: `∀ (t : String), HsText.uncons t = match t.toList with \| [] => none \| c :: cs => some (HsChar.ofChar c, String.ofList cs)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 494 |
| `PegHs.LabelsBridge.plainExpr_e` | 未確認。命題: `∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.plainExpr (PegHs.LabelsBridge.eExpr e) = PegHs.LabelsBridge.eExpr (PegHs.LabelCheck.plainExpr e)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 606 |
| `PegHs.LabelsBridge.plainAlts_e` | 未確認。命題: `∀ (as : List (List PegHs.LabelCheck.Item)), List.map (fun a => List.map (fun i => LabelsTranslated.Item.Item (LabelsTranslated.Loc.Loc 0 0 0) none (LabelsTranslated.plainExpr i.itemExpr)) a) (PegHs.LabelsBridge.eAlts as) = PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.plainAlts as)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 635 |
| `PegHs.LabelsBridge.plainItems_e` | 未確認。命題: `∀ (is : List PegHs.LabelCheck.Item), List.map (fun i => LabelsTranslated.Item.Item (LabelsTranslated.Loc.Loc 0 0 0) none (LabelsTranslated.plainExpr i.itemExpr)) (PegHs.LabelsBridge.eItems is) = PegHs.LabelsBridge.eItems (PegHs.LabelCheck.plainItems is)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 643 |
| `PegHs.LabelsBridge.plainList_e` | 未確認。命題: `∀ (es : List PegHs.LabelCheck.Expr), List.map (fun e => LabelsTranslated.plainExpr e) (PegHs.LabelsBridge.eList es) = PegHs.LabelsBridge.eList (PegHs.LabelCheck.plainList es)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 652 |
| `PegHs.LabelsBridge.eLoc_inj` | 未確認。命題: `∀ {l l' : PegHs.LabelCheck.Loc}, PegHs.LabelsBridge.eLoc l = PegHs.LabelsBridge.eLoc l' → l = l'` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 674 |
| `PegHs.LabelsBridge.structEq_e` | 未確認。命題: `∀ (x y : PegHs.LabelCheck.Expr), (PegHs.LabelsBridge.eExpr x).structEq (PegHs.LabelsBridge.eExpr y) = PegHs.LabelCheck.exprEq x y` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 712 |
| `PegHs.LabelsBridge.itemsEq_e` | 未確認。命題: `∀ (a a' : List PegHs.LabelCheck.Item), LabelsTranslated.Expr.itemsEq (PegHs.LabelsBridge.eItems a) (PegHs.LabelsBridge.eItems a') = PegHs.LabelCheck.itemsEq a a'` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 739 |
| `PegHs.LabelsBridge.altsEq_e` | 未確認。命題: `∀ (a a' : List (List PegHs.LabelCheck.Item)), LabelsTranslated.Expr.altsEq (PegHs.LabelsBridge.eAlts a) (PegHs.LabelsBridge.eAlts a') = PegHs.LabelCheck.altsEq a a'` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 748 |
| `PegHs.LabelsBridge.listEq_e` | 未確認。命題: `∀ (a a' : List PegHs.LabelCheck.Expr), LabelsTranslated.Expr.listEq (PegHs.LabelsBridge.eList a) (PegHs.LabelsBridge.eList a') = PegHs.LabelCheck.listEq a a'` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 756 |
| `PegHs.LabelsBridge.concatMap_eq_flatMap` | 未確認。命題: `∀ {α β : Type} (f : α → List β) (l : List α), HsList.concatMap f l = List.flatMap f l` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 780 |
| `PegHs.LabelsBridge.itemsCodes_e` | 未確認。命題: `∀ (is : List PegHs.LabelCheck.Item), HsList.concatMap (fun x => LabelsTranslated.exprCodes x) (List.map LabelsTranslated.Item.itemExpr (PegHs.LabelsBridge.eItems is)) = PegHs.LabelCheck.itemsCodes is` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 809 |
| `PegHs.LabelsBridge.altsCodes_e` | 未確認。命題: `∀ (as : List (List PegHs.LabelCheck.Item)), HsList.concatMap (fun x => LabelsTranslated.exprCodes x) (List.map LabelsTranslated.Item.itemExpr (HsList.concat (PegHs.LabelsBridge.eAlts as))) = PegHs.LabelCheck.altsCodes as` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 819 |
| `PegHs.LabelsBridge.listCodes_e` | 未確認。命題: `∀ (es : List PegHs.LabelCheck.Expr), HsList.concatMap (fun x => LabelsTranslated.exprCodes x) (PegHs.LabelsBridge.eList es) = PegHs.LabelCheck.listCodes es` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 830 |
| `PegHs.LabelsBridge.mentions_e` | 未確認。命題: `∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.exprMentions (fun x => LabelsTranslated.context.isTemplateOrEnv_504 x) (PegHs.LabelsBridge.eExpr e) = PegHs.LabelCheck.mentionsTemplateOrEnv e` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 860 |
| `PegHs.LabelsBridge.altsMention_e` | 未確認。命題: `∀ (as : List (List PegHs.LabelCheck.Item)), HsList.any (fun x => LabelsTranslated.exprMentions (fun x => LabelsTranslated.context.isTemplateOrEnv_504 x) x) (List.map LabelsTranslated.Item.itemExpr (HsList.concat (PegHs.LabelsBridge.eAlts as))) = PegHs.LabelCheck.altsMention as` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 894 |
| `PegHs.LabelsBridge.listMention_e` | 未確認。命題: `∀ (es : List PegHs.LabelCheck.Expr), HsList.any (fun x => LabelsTranslated.exprMentions (fun x => LabelsTranslated.context.isTemplateOrEnv_504 x) x) (PegHs.LabelsBridge.eList es) = PegHs.LabelCheck.listMention es` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 905 |
| `PegHs.LabelsBridge.unlabelAlts_e` | 未確認。命題: `∀ (as : List (List PegHs.LabelCheck.Item)), List.map (fun a => LabelsTranslated.unlabelItems a) (PegHs.LabelsBridge.eAlts as) = PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.unlabelAlts as)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 954 |
| `PegHs.LabelsBridge.unlabelList_e` | 未確認。命題: `∀ (es : List PegHs.LabelCheck.Expr), List.map (fun e => LabelsTranslated.unlabelExpr e) (PegHs.LabelsBridge.eList es) = PegHs.LabelsBridge.eList (PegHs.LabelCheck.unlabelList es)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 960 |
| `PegHs.LabelsBridge.nullableItems_e` | 未確認。命題: `∀ {s : HsSet String} {k : List String}, PegHs.LabelsBridge.SetCorr s k → ∀ (is : List PegHs.LabelCheck.Item), HsList.all (fun i => LabelsTranslated.nullableExpr s i.itemExpr) (PegHs.LabelsBridge.eItems is) = PegHs.LabelCheck.nullableItems k is` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 991 |
| `PegHs.LabelsBridge.leftCallsCalls_e` | 未確認。命題: `∀ {s : HsSet String} {k : List String}, PegHs.LabelsBridge.SetCorr s k → ∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.leftCalls.calls_967 s (PegHs.LabelsBridge.eExpr e) = PegHs.LabelCheck.leftCallsCalls k e` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1017 |
| `PegHs.LabelsBridge.leftCallsAlts_e` | 未確認。命題: `∀ {s : HsSet String} {k : List String}, PegHs.LabelsBridge.SetCorr s k → ∀ (as : List (List PegHs.LabelCheck.Item)), HsList.concatMap (fun a => LabelsTranslated.leftCalls.go_965 s a) (PegHs.LabelsBridge.eAlts as) = PegHs.LabelCheck.leftCallsCalls.leftCallsAlts k as` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1038 |
| `PegHs.LabelsBridge.itemSites_part` | The sites of the items `rest` of a sequence, from the j-th on.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1082 |
| `PegHs.LabelsBridge.exprSites_ev` | 未確認。命題: `∀ (tr : LabelsTranslated.Rule) (rn : String), tr.ruleName = rn → ∀ (e : PegHs.LabelCheck.Expr), PegHs.LabelsBridge.Eventually fun n => ∀ (fs : List PegHs.LabelCheck.Frame) (l : PegHs.LabelCheck.Loc), LabelsTranslated.sites.exprSites_265 n tr (List.map PegHs.LabelsBridge.eFrame fs) (PegHs.LabelsBridge.eLoc l) (PegHs.LabelsBridge.eExpr e) = List.map PegHs.LabelsBridge.eSite (PegHs.LabelCheck.exprSites rn fs l e)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1149 |
| `PegHs.LabelsBridge.itemsSites_ev` | 未確認。命題: `∀ (tr : LabelsTranslated.Rule) (rn : String), tr.ruleName = rn → ∀ (is : List PegHs.LabelCheck.Item), PegHs.LabelsBridge.Eventually fun n => ∀ (i : PegHs.LabelCheck.Item), i ∈ is → ∀ (fs : List PegHs.LabelCheck.Frame) (l : PegHs.LabelCheck.Loc), LabelsTranslated.sites.exprSites_265 n tr (List.map PegHs.LabelsBridge.eFrame fs) (PegHs.LabelsBridge.eLoc l) (PegHs.LabelsBridge.eExpr i.snd.snd) = List.map PegHs.LabelsBridge.eSite (PegHs.LabelCheck.exprSites rn fs l i.snd.snd)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1272 |
| `PegHs.LabelsBridge.hsSet_member_eq` | 未確認。命題: `∀ {α : Type} [inst : BEq α] [LawfulBEq α] (x : α) (s : HsSet α), HsSet.member x s = s.elems.contains x` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1297 |
| `PegHs.LabelsBridge.hsSet_member_singleton` | 未確認。命題: `∀ {α : Type} [inst : BEq α] (x y : α), HsSet.member x (HsSet.singleton y) = (y == x)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1347 |
| `PegHs.LabelsBridge.lk_nil` | 未確認。命題: `∀ {β : Type} (k : String), PegHs.LabelsBridge.lk k [] = none` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1367 |
| `PegHs.LabelsBridge.lk_cons` | 未確認。命題: `∀ {β : Type} (k a : String) (b : β) (ps : List (String × β)), PegHs.LabelsBridge.lk k ((a, b) :: ps) = if a = k then some b else PegHs.LabelsBridge.lk k ps` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1369 |
| `PegHs.LabelsBridge.RulesCorr.names` | 未確認。命題: `∀ {trs : List LabelsTranslated.Rule} {mrs : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr trs mrs → List.map LabelsTranslated.Rule.ruleName trs = List.map (fun x => x.name) mrs` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1598 |
| `PegHs.LabelsBridge.eAbs_inj` | 未確認。命題: `∀ {a b : PegHs.LabelCheck.Abs}, PegHs.LabelsBridge.eAbs a = PegHs.LabelsBridge.eAbs b → a = b` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1626 |
| `PegHs.LabelsBridge.insertOnKey_map` | 未確認。命題: `∀ {α β : Type} (f : α → β) (x : α × String × List String) (l : List (α × String × List String)), HsGraph.insertOnKey (f x.fst, x.snd) (List.map (fun e => (f e.fst, e.snd)) l) = List.map (fun e => (f e.fst, e.snd)) (HsGraph.insertOnKey x l)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1914 |
| `PegHs.LabelsBridge.decForest_map` | 未確認。命題: `∀ {α β : Type} (f : α → β) (vf : Nat → α) (ts : List HsGraph.Tree) (vs : List α), HsGraph.decForest (fun v => f (vf v)) ts (List.map f vs) = List.map f (HsGraph.decForest vf ts vs)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1936 |
| `PegHs.LabelsBridge.drop_match` | 未確認。命題: `∀ {α β : Type} (l : List α) (i : Nat) (f : α → β) (d : β), (match List.drop i l with \| a :: tail => f a \| x => d) = match l[i]? with \| some a => f a \| none => d` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 2011 |
| `PegHs.LabelsBridge.directItems_e` | 未確認。命題: `∀ (name : String) (items : List PegHs.LabelCheck.Item), PegHs.LabelsBridge.tDirectItems name (PegHs.LabelsBridge.eItems items) = PegHs.LabelsBridge.mDirectItems name items` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 2149 |
| `PegHs.LabelsBridge.callerPairs_e` | 未確認。命題: `∀ (s : PegHs.LabelCheck.Site), PegHs.LabelsBridge.tCallerPairs (PegHs.LabelsBridge.eSite s) = if PegHs.LabelCheck.isRef s.expr = true then [(PegHs.LabelCheck.refName s.expr, [PegHs.LabelsBridge.eSite s])] else []` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 2413 |
| `PegHs.LabelsBridge.readsAny_e` | 未確認。命題: `∀ (names : List String) (code : String), LabelsTranslated.commonPrefix.readsAny_666 names code = PegHs.LabelCheck.readsAny names code` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 2612 |
| `PegHs.LabelsBridge.findWithDefault_fromList` | 未確認。命題: `∀ (pm : List (String × String)) (w : String), HsMap.findWithDefault w w (HsMap.fromList pm) = (PegHs.LabelCheck.findLast pm w).getD w` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 2685 |
| `PegHs.LabelsBridge.takeWhile_ne` | 未確認。命題: `∀ {p : Char → Bool} {c : Char} {cs : List Char}, p c = true → List.dropWhile p (c :: cs) = List.dropWhile p cs` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 2694 |
| `PegHs.LabelsBridge.substExpr_ev` | 未確認。命題: `∀ (e : PegHs.LabelCheck.Expr), PegHs.LabelsBridge.Eventually fun n => ∀ (pm : List (String × String)), LabelsTranslated.substItems.expr_743 n (HsMap.fromList pm) (PegHs.LabelsBridge.eExpr e) = Option.map PegHs.LabelsBridge.eExpr (PegHs.LabelCheck.substExpr pm e)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 2763 |
| `PegHs.LabelsBridge.substAlts_ev` | 未確認。命題: `∀ (as : List (List PegHs.LabelCheck.Item)), PegHs.LabelsBridge.Eventually fun n => ∀ (pm : List (String × String)), HsMaybe.mapM (fun is => HsMaybe.mapM (fun i => LabelsTranslated.substItems.item_740 n (HsMap.fromList pm) i) is) (PegHs.LabelsBridge.eAlts as) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.substAlts pm as)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 2846 |
| `PegHs.LabelsBridge.substList_ev` | 未確認。命題: `∀ (es : List PegHs.LabelCheck.Expr), PegHs.LabelsBridge.Eventually fun n => ∀ (pm : List (String × String)), HsMaybe.mapM (fun e => LabelsTranslated.substItems.expr_743 n (HsMap.fromList pm) e) (PegHs.LabelsBridge.eList es) = Option.map PegHs.LabelsBridge.eList (PegHs.LabelCheck.substList pm es)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 2859 |

#### 補題

| 補題 | 命題 | 使われる先 | 行 |
| --- | --- | --- | --- |
| `PegHs.LabelsBridge.Eventually.of` | `∀ {P : Nat → Prop}, (∀ (n : Nat), P n) → PegHs.LabelsBridge.Eventually P` | `altsSites_ev`、`choice_ev`、`exprSites_ev`、`itemsSites_ev`、`labelWarnings_translated`、`mcorr_allOf`、`mcorr_ret`、`mcorr_visit`、`rulesSites_ev`、`simExpr_ev`、`simSeq_ev`、`star_ev`、`substAlts_ev`、`substExpr_ev`、`substItemsL_ev`、`substList_ev` | 32 |
| `PegHs.LabelsBridge.Eventually.mono` | `∀ {P Q : Nat → Prop}, PegHs.LabelsBridge.Eventually P → (∀ (n : Nat), P n → Q n) → PegHs.LabelsBridge.Eventually Q` | `adr0138_i4_label_warnings_parts_match`、`choice_ev`、`codes_ev`、`compareWith_ev`、`expandCall_ev`、`knownFails_ev`、`labelWarnings_translated`、`lift_ev`、`simExpr_ev`、`simSeq_ev`、`star_ev`、`substItems_ev` | 40 |
| `PegHs.LabelsBridge.Eventually.forall_mem` | `∀ {α : Type} {P : α → Nat → Prop} (l : List α), (∀ (x : α), x ∈ l → PegHs.LabelsBridge.Eventually (P x)) → PegHs.LabelsBridge.Eventually fun n => ∀ (x : α), x ∈ l → P x n` | `choice_ev`、`codes_ev`、`expandCall_ev`、`failedBody_corr`、`knownFails_ev`、`labelWarnings_translated`、`laterCheck_ev`、`simExpr_ev`、`simSeq_ev`、`star_ev` | 49 |
| `PegHs.LabelsBridge.hchar_lt` | `∀ (c : PegHs.LabelCheck.HChar), c.val < 1114112` | `eCharPair_inj` | 67 |
| `PegHs.LabelsBridge.eItems_map` | `∀ (is : List PegHs.LabelCheck.Item), PegHs.LabelsBridge.eItems is = List.map PegHs.LabelsBridge.eItem is` | `eItems_append`、`eItems_drop`、`eItems_length`、`eItems_take`、`expansions_e`、`itemsExprCodes_e`、`sequenceLiterals_e` | 103 |
| `PegHs.LabelsBridge.eAlts_map` | `∀ (as : List (List PegHs.LabelCheck.Item)), PegHs.LabelsBridge.eAlts as = List.map PegHs.LabelsBridge.eItems as` | `altCalls_e`、`expandCall_ev`、`expandable_e`、`expansions_e` | 107 |
| `PegHs.LabelsBridge.toChar_ofChar` | `∀ (c : Char), HsText.toChar (HsChar.ofChar c) = c` | `pack_map_ofChar` | 160 |
| `PegHs.LabelsBridge.pack_map_ofChar` | `∀ (l : List Char), HsText.pack (List.map HsChar.ofChar l) = String.ofList l` | `show_nat` | 167 |
| `PegHs.LabelsBridge.verdictMessage_e` | `∀ (name : String) (v : PegHs.LabelCheck.Verdict), LabelsTranslated.verdictMessage name (PegHs.LabelsBridge.eVerdict v) = Option.map PegHs.LabelsBridge.eParts (PegHs.LabelCheck.verdictMessage name v)` | `labelWarnings_translated` | 174 |
| `PegHs.LabelsBridge.inRanges_nat` | `∀ (rs : List (Nat × Nat)) (c : Char), inRangesNat rs c.toNat = PegHs.AssembleChars.inRanges rs c` | `identChar_e`、`identStart_e`、`isSpaceChar_eq` | 179 |
| `PegHs.LabelsBridge.isSpaceChar_eq` | `∀ (c : Char), isSpaceChar c = PegHs.LabelCheck.isSpace c` | `strip_eq` | 183 |
| `PegHs.LabelsBridge.strip_eq` | `∀ (s : String), HsText.strip s = PegHs.LabelCheck.strip s` | `constantPred_e`、`paren_e` | 187 |
| `PegHs.LabelsBridge.constantPred_e` | `∀ (b : Bool) (c : PegHs.LabelCheck.Loc × String), LabelsTranslated.constantPred b (PegHs.LabelsBridge.eLocated c) = PegHs.LabelCheck.constantPred b c` | `altsAbs_e`、`choice_ev`、`exprAbs_e`、`seqAbs_e`、`simExpr_ev`、`simSeq_ev`、`star_ev` | 192 |
| `PegHs.LabelsBridge.hsChar_eq_ofNat` | `∀ (c : Char) (n : Nat), n < 1114112 → n.isValidChar → (HsChar.ofChar c == HsChar.ofNat n) = (c == Char.ofNat n)` | `identChar_e`、`identStart_e` | 196 |
| `PegHs.LabelsBridge.identChar_e` | `∀ (c : Char), LabelsTranslated.identChar (HsChar.ofChar c) = PegHs.LabelCheck.identChar c` | `hsAll_e`、`identifiers_e` | 210 |
| `PegHs.LabelsBridge.identStart_e` | `∀ (c : Char), LabelsTranslated.identifiers.identStart_715 (HsChar.ofChar c) = PegHs.LabelCheck.identStart c` | `identifiers_e` | 215 |
| `PegHs.LabelsBridge.splitList_eq` | `∀ (p : Char → Bool) (l : List Char), HsText.splitList p l = PegHs.LabelCheck.splitOn p l` | `identifiers_e` | 221 |
| `PegHs.LabelsBridge.identifiers_e` | `∀ (s : String), LabelsTranslated.identifiers s = PegHs.LabelCheck.identifiers s` | `code_e`、`isTemplateOrEnv_e`、`readsAny_e` | 229 |
| `PegHs.LabelsBridge.isInfixList_eq` | `∀ (a b : List Char), HsText.isInfixList a b = PegHs.LabelCheck.isInfix a b` | `isInfixOf_eq` | 241 |
| `PegHs.LabelsBridge.isInfixOf_eq` | `∀ (a b : String), HsText.isInfixOf a b = PegHs.LabelCheck.isInfix a.toList b.toList` | `code_e` | 245 |
| `PegHs.LabelsBridge.map_cp_inj` | `∀ {l m : List (Nat × Nat)}, List.map PegHs.LabelsBridge.cp l = List.map PegHs.LabelsBridge.cp m → l = m` | `charSet_beq_e`、`eAbs_inj`、`key_beq_e` | 259 |
| `PegHs.LabelsBridge.sortOn_e` | `∀ (l : List (Nat × Nat)), HsList.sortOn Prod.fst (List.map PegHs.LabelsBridge.cp l) = List.map PegHs.LabelsBridge.cp (PegHs.LabelCheck.sortFst l)` | `normalise_e` | 279 |
| `PegHs.LabelsBridge.merge_e` | `∀ (n : Nat) (l : List (Nat × Nat)), l.length ≤ n → LabelsTranslated.normalise.merge_79 (List.map PegHs.LabelsBridge.cp l) = List.map PegHs.LabelsBridge.cp (PegHs.LabelCheck.mergeR l)` | `normalise_e` | 283 |
| `PegHs.LabelsBridge.normalise_e` | `∀ (l : List (Nat × Nat)), LabelsTranslated.normalise (List.map PegHs.LabelsBridge.cp l) = List.map PegHs.LabelsBridge.cp (PegHs.LabelCheck.normalise l)` | `ranges_e`、`single_e`、`union_e` | 311 |
| `PegHs.LabelsBridge.union_e` | `∀ (a b : PegHs.LabelCheck.CharSet), LabelsTranslated.union (PegHs.LabelsBridge.eCS a) (PegHs.LabelsBridge.eCS b) = PegHs.LabelsBridge.eCS (a.union b)` | `andThen_e`、`beforeItems_e`、`orElse_e`、`possible_e` | 318 |
| `PegHs.LabelsBridge.interGo_e` | `∀ (n : Nat) (xs ys : List (Nat × Nat)), xs.length + ys.length ≤ n → LabelsTranslated.intersect.go_90 (List.map PegHs.LabelsBridge.cp xs) (List.map PegHs.LabelsBridge.cp ys) = List.map PegHs.LabelsBridge.cp (PegHs.LabelCheck.interGo xs ys)` | `intersect_e` | 322 |
| `PegHs.LabelsBridge.intersect_e` | `∀ (a b : PegHs.LabelCheck.CharSet), LabelsTranslated.intersect (PegHs.LabelsBridge.eCS a) (PegHs.LabelsBridge.eCS b) = PegHs.LabelsBridge.eCS (a.intersect b)` | `andThen_e`、`beforeItems_e`、`meets_e`、`succeededBody_corr` | 365 |
| `PegHs.LabelsBridge.minusGo_e` | `∀ (n : Nat) (xs ys : List (Nat × Nat)), xs.length + ys.length ≤ n → LabelsTranslated.minus.go_100 (List.map PegHs.LabelsBridge.cp xs) (List.map PegHs.LabelsBridge.cp ys) = List.map PegHs.LabelsBridge.cp (PegHs.LabelCheck.minusGo xs ys)` | `minus_e` | 369 |
| `PegHs.LabelsBridge.minus_e` | `∀ (a b : PegHs.LabelCheck.CharSet), LabelsTranslated.minus (PegHs.LabelsBridge.eCS a) (PegHs.LabelsBridge.eCS b) = PegHs.LabelsBridge.eCS (a.minus b)` | `pass2_e`、`pass3_e`、`startSet_e` | 409 |
| `PegHs.LabelsBridge.isEmpty_e` | `∀ (a : PegHs.LabelCheck.CharSet), LabelsTranslated.isEmpty (PegHs.LabelsBridge.eCS a) = a.isEmpty` | `meets_e` | 413 |
| `PegHs.LabelsBridge.meets_e` | `∀ (a b : PegHs.LabelCheck.CharSet), LabelsTranslated.meets (PegHs.LabelsBridge.eCS a) (PegHs.LabelsBridge.eCS b) = a.meets b` | `again_corr`、`compareWith_ev`、`ruleSucceeded_corr`、`succeededBody_corr` | 416 |
| `PegHs.LabelsBridge.everything_e` | `LabelsTranslated.everything = PegHs.LabelsBridge.eCS PegHs.LabelCheck.everything` | `altsAbs_e`、`andThen_e`、`epsilon_e`、`exprAbs_e`、`pass1_e`、`pass2_e`、`pass3_e`、`seqAbs_e`、`startSet_e`、`succeededBody_corr` | 420 |
| `PegHs.LabelsBridge.anyChar_e` | `LabelsTranslated.anyChar = PegHs.LabelsBridge.eCS PegHs.LabelCheck.anyChar` | `altsAbs_e`、`exprAbs_e`、`seqAbs_e` | 422 |
| `PegHs.LabelsBridge.endOfInput_e` | `LabelsTranslated.endOfInput = PegHs.LabelsBridge.eCS PegHs.LabelCheck.endOfInput` | `ruleSucceeded_corr` | 424 |
| `PegHs.LabelsBridge.ranges_pairs` | `∀ (rs : List (PegHs.LabelCheck.HChar × PegHs.LabelCheck.HChar)), HsList.concatMap (fun p => match p with \| (a, b) => if a.le b = true then [(a.fromEnum, b.fromEnum)] else []) (List.map PegHs.LabelsBridge.eCharPair rs) = List.map PegHs.LabelsBridge.cp (List.map (fun p => (p.fst.val, p.snd.val)) (List.filter (fun p => decide (p.fst.val ≤ p.snd.val)) rs))` | `ranges_e` | 426 |
| `PegHs.LabelsBridge.ranges_e` | `∀ (rs : List (PegHs.LabelCheck.HChar × PegHs.LabelCheck.HChar)), LabelsTranslated.ranges (List.map PegHs.LabelsBridge.eCharPair rs) = PegHs.LabelsBridge.eCS (PegHs.LabelCheck.ranges rs)` | `altsAbs_e`、`exprAbs_e`、`seqAbs_e` | 444 |
| `PegHs.LabelsBridge.single_e` | `∀ (c : Char), LabelsTranslated.single (HsChar.ofChar c) = PegHs.LabelsBridge.eCS (PegHs.LabelCheck.single c)` | `altsAbs_e`、`exprAbs_e`、`seqAbs_e` | 448 |
| `PegHs.LabelsBridge.charSet_beq_e` | `∀ (a b : PegHs.LabelCheck.CharSet), (PegHs.LabelsBridge.eCS a == PegHs.LabelsBridge.eCS b) = decide (a = b)` | `abs_beq_e`、`andThen_e`、`key_beq_e` | 452 |
| `PegHs.LabelsBridge.epsilon_e` | `LabelsTranslated.epsilon = PegHs.LabelsBridge.eAbs PegHs.LabelCheck.epsilon` | `altsAbs_e`、`exprAbs_e`、`seqAbs_e` | 470 |
| `PegHs.LabelsBridge.possible_e` | `∀ (a : PegHs.LabelCheck.Abs), LabelsTranslated.possible (PegHs.LabelsBridge.eAbs a) = PegHs.LabelsBridge.eCS (PegHs.LabelCheck.possible a)` | `again_corr`、`altsAbs_e`、`compareWith_ev`、`exprAbs_e`、`possible1_e`、`seqAbs_e` | 473 |
| `PegHs.LabelsBridge.andThen_e` | `∀ (x y : PegHs.LabelCheck.Abs), LabelsTranslated.andThen (PegHs.LabelsBridge.eAbs x) (PegHs.LabelsBridge.eAbs y) = PegHs.LabelsBridge.eAbs (PegHs.LabelCheck.andThen x y)` | `altsAbs_e`、`exprAbs_e`、`seqAbs_e` | 477 |
| `PegHs.LabelsBridge.orElse_e` | `∀ (x y : PegHs.LabelCheck.Abs), LabelsTranslated.orElse (PegHs.LabelsBridge.eAbs x) (PegHs.LabelsBridge.eAbs y) = PegHs.LabelsBridge.eAbs (PegHs.LabelCheck.orElse x y)` | `altsAbs_e`、`exprAbs_e`、`seqAbs_e` | 484 |
| `PegHs.LabelsBridge.PassCorr.env` | `∀ {tp : LabelsTranslated.Pass} {mp : PegHs.LabelCheck.Pass}, PegHs.LabelsBridge.PassCorr tp mp → ∀ (n : String), HsMap.findWithDefault LabelsTranslated.bottom n tp.passEnv = PegHs.LabelsBridge.eAbs ((PegHs.LabelCheck.findLast mp.env n).getD PegHs.LabelCheck.bottom)` | `altsAbs_e`、`exprAbs_e`、`seqAbs_e` | 494 |
| `PegHs.LabelsBridge.PassCorr.notEmpty` | `∀ {tp : LabelsTranslated.Pass} {mp : PegHs.LabelCheck.Pass}, PegHs.LabelsBridge.PassCorr tp mp → ∀ (e : PegHs.LabelCheck.Expr), tp.passNotEmpty (PegHs.LabelsBridge.eExpr e) = PegHs.LabelsBridge.eCS (mp.notEmpty e)` | `altsAbs_e`、`exprAbs_e`、`seqAbs_e` | 494 |
| `PegHs.LabelsBridge.PassCorr.notSure` | `∀ {tp : LabelsTranslated.Pass} {mp : PegHs.LabelCheck.Pass}, PegHs.LabelsBridge.PassCorr tp mp → ∀ (e : PegHs.LabelCheck.Expr), tp.passNotSure (PegHs.LabelsBridge.eExpr e) = PegHs.LabelsBridge.eCS (mp.notSure e)` | `altsAbs_e`、`exprAbs_e`、`seqAbs_e` | 494 |
| `PegHs.LabelsBridge.exprAbs_e` | `∀ {tp : LabelsTranslated.Pass} {mp : PegHs.LabelCheck.Pass}, PegHs.LabelsBridge.PassCorr tp mp → ∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.exprAbs tp (PegHs.LabelsBridge.eExpr e) = PegHs.LabelsBridge.eAbs (PegHs.LabelCheck.exprAbs mp e)` | `again_corr`、`possible1_e`、`startSet_e`、`sure2_e` | 500 |
| `PegHs.LabelsBridge.seqAbs_e` | `∀ {tp : LabelsTranslated.Pass} {mp : PegHs.LabelCheck.Pass}, PegHs.LabelsBridge.PassCorr tp mp → ∀ (is : List PegHs.LabelCheck.Item), LabelsTranslated.seqAbs tp (PegHs.LabelsBridge.eItems is) = PegHs.LabelsBridge.eAbs (PegHs.LabelCheck.seqAbs mp is)` | `beforeItems_e`、`compareWith_ev`、`succeededBody_corr` | 559 |
| `PegHs.LabelsBridge.altsAbs_e` | `∀ {tp : LabelsTranslated.Pass} {mp : PegHs.LabelCheck.Pass}, PegHs.LabelsBridge.PassCorr tp mp → ∀ (as : List (List PegHs.LabelCheck.Item)), HsList.foldr (fun a b => LabelsTranslated.orElse a b) LabelsTranslated.bottom (List.map (fun a => LabelsTranslated.seqAbs tp a) (PegHs.LabelsBridge.eAlts as)) = PegHs.LabelsBridge.eAbs (PegHs.LabelCheck.altsAbs mp as)` | `ruleAbs_e` | 572 |
| `PegHs.LabelsBridge.eLoc_noLoc` | `PegHs.LabelsBridge.eLoc PegHs.LabelCheck.noLoc = LabelsTranslated.Loc.Loc 0 0 0` | `plainAlts_e`、`plainExpr_e`、`plainItems_e`、`plainList_e` | 590 |
| `PegHs.LabelsBridge.flatMap_single` | `∀ {α β : Type} (f : α → β) (l : List α), List.flatMap (fun x => [f x]) l = List.map f l` | `comps_e`、`context_e`、`expansions_e`、`fixpointGo_e`、`fixpoint_e`、`galts_unlabel`、`laterCheck_ev`、`leftRecursion_e`、`paramMap_e`、`plainAlts_e`、`plainExpr_e`、`plainItems_e`、`plainList_e`、`recovery_e`、`ruleAbs_e`、`ruleFailed_corr`、`ruleSucceeded_corr`、`sccs_e`、`sites_ev`、`succeededBody_corr`、`unlabelRule_e` | 592 |
| `PegHs.LabelsBridge.map_inj_of` | `∀ {α β : Type} {f : α → β}, (∀ (a b : α), f a = f b → a = b) → ∀ {l m : List α}, List.map f l = List.map f m → l = m` | `charPairs_beq_e` | 596 |
| `PegHs.LabelsBridge.instLawfulBEqLoc_labelsBridge` | `LawfulBEq PegHs.LabelCheck.Loc` | `altsEq_e`、`itemsEq_e`、`listEq_e`、`locStructEq_e`、`structEq_e` | 674 |
| `PegHs.LabelsBridge.instLawfulBEqHChar_labelsBridge` | `LawfulBEq PegHs.LabelCheck.HChar` | `charPairs_beq_e` | 674 |
| `PegHs.LabelsBridge.locStructEq_e` | `∀ (l l' : PegHs.LabelCheck.Loc), (PegHs.LabelsBridge.eLoc l).structEq (PegHs.LabelsBridge.eLoc l') = (l == l')` | `altsEq_e`、`itemsEq_e`、`listEq_e`、`structEq_e` | 679 |
| `PegHs.LabelsBridge.locatedListEq_e` | `∀ (as as' : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.Located.listEq (List.map PegHs.LabelsBridge.eLocated as) (List.map PegHs.LabelsBridge.eLocated as') = (as == as')` | `altsEq_e`、`itemsEq_e`、`listEq_e`、`structEq_e` | 684 |
| `PegHs.LabelsBridge.eCharPair_inj` | `∀ {p q : PegHs.LabelCheck.HChar × PegHs.LabelCheck.HChar}, PegHs.LabelsBridge.eCharPair p = PegHs.LabelsBridge.eCharPair q → p = q` | `charPairs_beq_e` | 695 |
| `PegHs.LabelsBridge.charPairs_beq_e` | `∀ (rs rs' : List (PegHs.LabelCheck.HChar × PegHs.LabelCheck.HChar)), (List.map PegHs.LabelsBridge.eCharPair rs == List.map PegHs.LabelsBridge.eCharPair rs') = (rs == rs')` | `altsEq_e`、`itemsEq_e`、`listEq_e`、`structEq_e` | 702 |
| `PegHs.LabelsBridge.elem_contains` | `∀ {α : Type} [inst : BEq α] [LawfulBEq α] (x : α) (xs : List α), HsList.elem x xs = xs.contains x` | `code_e`、`comps_e`、`isTemplateOrEnv_e`、`notElem_e`、`readsAny_e` | 768 |
| `PegHs.LabelsBridge.exprCodes_e` | `∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.exprCodes (PegHs.LabelsBridge.eExpr e) = PegHs.LabelCheck.exprCodes e` | `isTemplateOrEnv_e`、`itemsExprCodes_e` | 783 |
| `PegHs.LabelsBridge.isTemplateOrEnv_504_eq` | `∀ (e : LabelsTranslated.Expr), LabelsTranslated.context.isTemplateOrEnv_504 e = ((match e with \| LabelsTranslated.Expr.ETemplate a a_1 a_2 a_3 => true \| x => false) \|\| (LabelsTranslated.exprCodes e).any fun c => HsList.elem "_env" (LabelsTranslated.identifiers c))` | `isTemplateOrEnv_e` | 840 |
| `PegHs.LabelsBridge.isTemplateOrEnv_eq` | `∀ (e : PegHs.LabelCheck.Expr), PegHs.LabelCheck.isTemplateOrEnv e = ((match e with \| PegHs.LabelCheck.Expr.template l n as vs => true \| x => false) \|\| (PegHs.LabelCheck.exprCodes e).any fun c => (PegHs.LabelCheck.identifiers c).contains "_env")` | `isTemplateOrEnv_e` | 846 |
| `PegHs.LabelsBridge.isTemplateOrEnv_e` | `∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.context.isTemplateOrEnv_504 (PegHs.LabelsBridge.eExpr e) = PegHs.LabelCheck.isTemplateOrEnv e` | `altsMention_e`、`itemsMention_e`、`listMention_e`、`mentions_e` | 852 |
| `PegHs.LabelsBridge.itemsMention_e` | `∀ (is : List PegHs.LabelCheck.Item), ((List.map LabelsTranslated.Item.itemExpr (PegHs.LabelsBridge.eItems is)).any fun x => LabelsTranslated.exprMentions (fun x => LabelsTranslated.context.isTemplateOrEnv_504 x) x) = PegHs.LabelCheck.itemsMention is` | `itemsMention_any` | 885 |
| `PegHs.LabelsBridge.itemsMention_any` | `∀ (is : List PegHs.LabelCheck.Item), HsList.any (fun i => LabelsTranslated.exprMentions (fun x => LabelsTranslated.context.isTemplateOrEnv_504 x) i.itemExpr) (PegHs.LabelsBridge.eItems is) = PegHs.LabelCheck.itemsMention is` | `expandable_e` | 916 |
| `PegHs.LabelsBridge.unlabelExpr_e` | `∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.unlabelExpr (PegHs.LabelsBridge.eExpr e) = PegHs.LabelsBridge.eExpr (PegHs.LabelCheck.unlabelExpr e)` | `labelWarnings_translated`、`unlabelFrames_e` | 923 |
| `PegHs.LabelsBridge.unlabelItems_e` | `∀ (is : List PegHs.LabelCheck.Item), LabelsTranslated.unlabelItems (PegHs.LabelsBridge.eItems is) = PegHs.LabelsBridge.eItems (PegHs.LabelCheck.unlabelItems is)` | `galts_unlabel`、`unlabelFrames_e`、`unlabelRule_e` | 944 |
| `PegHs.LabelsBridge.nullableExpr_e` | `∀ {s : HsSet String} {k : List String}, PegHs.LabelsBridge.SetCorr s k → ∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.nullableExpr s (PegHs.LabelsBridge.eExpr e) = PegHs.LabelCheck.nullableExpr k e` | `leftCallsAlts_e`、`leftCallsCalls_e`、`leftCallsGo_e`、`matchesEmpty_translated` | 971 |
| `PegHs.LabelsBridge.nullableAlts_e` | `∀ {s : HsSet String} {k : List String}, PegHs.LabelsBridge.SetCorr s k → ∀ (as : List (List PegHs.LabelCheck.Item)), HsList.any (fun a => HsList.all (fun i => LabelsTranslated.nullableExpr s i.itemExpr) a) (PegHs.LabelsBridge.eAlts as) = PegHs.LabelCheck.nullableAlts k as` | `nullStep_e` | 1003 |
| `PegHs.LabelsBridge.leftCallsGo_e` | `∀ {s : HsSet String} {k : List String}, PegHs.LabelsBridge.SetCorr s k → ∀ (is : List PegHs.LabelCheck.Item), LabelsTranslated.leftCalls.go_965 s (PegHs.LabelsBridge.eItems is) = PegHs.LabelCheck.leftCallsCalls.leftCallsGo k is` | `leftCalls_e` | 1029 |
| `PegHs.LabelsBridge.leftCalls_e` | `∀ {s : HsSet String} {k : List String}, PegHs.LabelsBridge.SetCorr s k → ∀ (is : List PegHs.LabelCheck.Item), LabelsTranslated.leftCalls s (PegHs.LabelsBridge.eItems is) = PegHs.LabelCheck.leftCalls k is` | `altCalls_e` | 1050 |
| `PegHs.LabelsBridge.frameKey_e` | `∀ (f : PegHs.LabelCheck.Frame), LabelsTranslated.frameKey (PegHs.LabelsBridge.eFrame f) = (↑(PegHs.LabelCheck.frameKey f).fst, ↑(PegHs.LabelCheck.frameKey f).snd)` | `mcorr_visit` | 1057 |
| `PegHs.LabelsBridge.galts_unlabel` | `∀ (as : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)), List.flatMap (fun p => [(p.fst, LabelsTranslated.unlabelItems p.snd)]) (PegHs.LabelsBridge.eGalts as) = PegHs.LabelsBridge.eGalts (List.map (fun p => (p.fst, PegHs.LabelCheck.unlabelItems p.snd)) as)` | `unlabelFrames_e` | 1061 |
| `PegHs.LabelsBridge.unlabelFrames_e` | `∀ (fs : List PegHs.LabelCheck.Frame), LabelsTranslated.unlabelFrames (List.map PegHs.LabelsBridge.eFrame fs) = List.map PegHs.LabelsBridge.eFrame (PegHs.LabelCheck.unlabelFrames fs)` | `labelWarnings_translated` | 1067 |
| `PegHs.LabelsBridge.zipFrom_cons` | `∀ {α : Type} (n : Int) (x : α) (xs : List α), HsList.zipFrom n (x :: xs) = (n, x) :: HsList.zipFrom (n + 1) xs` | `laterList_e` | 1078 |
| `PegHs.LabelsBridge.galts_e` | `∀ (l : PegHs.LabelCheck.Loc) (gs : List (List PegHs.LabelCheck.Item)), HsList.concatMap (fun ν91 => have is := ν91; [(HsBase.maybe (PegHs.LabelsBridge.eLoc l) LabelsTranslated.Item.itemLoc (LabelsTranslated.sites.headMay_288 is), is)]) (PegHs.LabelsBridge.eAlts gs) = PegHs.LabelsBridge.eGalts (PegHs.LabelCheck.groupAlts l gs)` | `altsSites_ev`、`exprSites_ev`、`itemsSites_ev` | 1102 |
| `PegHs.LabelsBridge.eGalts_snd` | `∀ (G : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)), List.map Prod.snd (PegHs.LabelsBridge.eGalts G) = PegHs.LabelsBridge.eAlts (List.map Prod.snd G)` | `RuleCorr.items` | 1119 |
| `PegHs.LabelsBridge.altSites_part` | `∀ (rn : String) (outer : List PegHs.LabelCheck.Frame) (galts : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)) (body : Bool) (S : Int → Int → List LabelsTranslated.Item → LabelsTranslated.Item → List LabelsTranslated.Site), (∀ (k j : Nat) (is : List PegHs.LabelCheck.Item) (i : PegHs.LabelCheck.Item), (∃ l, (l, is) ∈ galts) → i ∈ is → S (↑k) (↑j) (PegHs.LabelsBridge.eItems is) (PegHs.LabelsBridge.eItem i) = List.map PegHs.LabelsBridge.eSite (PegHs.LabelCheck.exprSites rn (PegHs.LabelCheck.Frame.seq is j :: PegHs.LabelCheck.Frame.alts galts k body :: outer) i.fst i.snd.snd)) → ∀ (restM : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)) (k : Nat), (∀ (p : PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item), p ∈ restM → p ∈ galts) → HsList.concat (HsList.concatMap (fun ν93 => match ν93 with \| (k, fst, is) => HsList.concatMap (fun ν92 => match ν92 with \| (j, item) => [S k j is item]) (HsList.zipFrom 0 is)) (HsList.zipFrom (↑k) (PegHs.LabelsBridge.eGalts restM))) = List.map PegHs.LabelsBridge.eSite (PegHs.LabelCheck.altSites rn outer galts body k (List.map Prod.snd restM))` | `altsSites_ev`、`exprSites_ev`、`itemsSites_ev`、`sites_ev` | 1125 |
| `PegHs.LabelsBridge.altsSites_ev` | `∀ (tr : LabelsTranslated.Rule) (rn : String), tr.ruleName = rn → ∀ (gs : List (List PegHs.LabelCheck.Item)), PegHs.LabelsBridge.Eventually fun n => ∀ (i : PegHs.LabelCheck.Item), i ∈ gs.flatten → ∀ (fs : List PegHs.LabelCheck.Frame) (l : PegHs.LabelCheck.Loc), LabelsTranslated.sites.exprSites_265 n tr (List.map PegHs.LabelsBridge.eFrame fs) (PegHs.LabelsBridge.eLoc l) (PegHs.LabelsBridge.eExpr i.snd.snd) = List.map PegHs.LabelsBridge.eSite (PegHs.LabelCheck.exprSites rn fs l i.snd.snd)` | `sites_ev` | 1257 |
| `PegHs.LabelsBridge.hsSet_member_iff` | `∀ {α : Type} [inst : BEq α] [LawfulBEq α] (x : α) (s : HsSet α), HsSet.member x s = true ↔ x ∈ s.elems` | `hsSet_beq_iff`、`hsSet_insert_mem`、`hsSet_member_difference`、`hsSet_member_eq`、`hsSet_member_fromList`、`hsSet_member_union`、`setCorr_mem` | 1294 |
| `PegHs.LabelsBridge.hsSet_insert_mem` | `∀ {α : Type} [inst : BEq α] [LawfulBEq α] (x y : α) (s : HsSet α), x ∈ (HsSet.insert y s).elems ↔ x = y ∨ x ∈ s.elems` | `hsSet_foldl_mem` | 1301 |
| `PegHs.LabelsBridge.hsSet_foldl_mem` | `∀ {α : Type} [inst : BEq α] [LawfulBEq α] (l : List α) (s : HsSet α) (x : α), x ∈ (List.foldl (fun s y => HsSet.insert y s) s l).elems ↔ x ∈ l ∨ x ∈ s.elems` | `hsSet_fromList_mem`、`hsSet_member_union` | 1311 |
| `PegHs.LabelsBridge.hsSet_fromList_mem` | `∀ {α : Type} [inst : BEq α] [LawfulBEq α] (l : List α) (x : α), x ∈ (HsSet.fromList l).elems ↔ x ∈ l` | `hsSet_member_fromList` | 1328 |
| `PegHs.LabelsBridge.hsSet_member_fromList` | `∀ {α : Type} [inst : BEq α] [LawfulBEq α] (l : List α) (x : α), HsSet.member x (HsSet.fromList l) = l.contains x` | `context_e`、`growing_e`、`leftRecursion_e`、`setCorr_fromList` | 1331 |
| `PegHs.LabelsBridge.hsSet_member_union` | `∀ {α : Type} [inst : BEq α] [LawfulBEq α] (x : α) (a b : HsSet α), HsSet.member x (a.union b) = (HsSet.member x a \|\| HsSet.member x b)` | `context_e` | 1335 |
| `PegHs.LabelsBridge.hsSet_member_difference` | `∀ {α : Type} [inst : BEq α] [LawfulBEq α] (x : α) (a b : HsSet α), HsSet.member x (a.difference b) = (HsSet.member x a && !HsSet.member x b)` | `context_e`、`leftRecursion_e` | 1341 |
| `PegHs.LabelsBridge.hsSet_beq_iff` | `∀ {α : Type} [inst : BEq α] [LawfulBEq α] (a b : HsSet α), (a == b) = true ↔ ∀ (x : α), x ∈ a.elems ↔ x ∈ b.elems` | `setCorr_beq` | 1350 |
| `PegHs.LabelsBridge.lk_map` | `∀ {β : Type} (f : β → β → β) (k k' : String) (v : β) (ps : List (String × β)), PegHs.LabelsBridge.lk k (List.map (fun p => if (p.fst == k') = true then (k', f v p.snd) else p) ps) = if k' = k then Option.map (f v) (PegHs.LabelsBridge.lk k ps) else PegHs.LabelsBridge.lk k ps` | `lookup_insertWith` | 1373 |
| `PegHs.LabelsBridge.lk_append` | `∀ {β : Type} (k k' : String) (v : β) (ps : List (String × β)), PegHs.LabelsBridge.lk k (ps ++ [(k', v)]) = match PegHs.LabelsBridge.lk k ps with \| some x => some x \| none => if k' = k then some v else none` | `lookup_insertWith` | 1396 |
| `PegHs.LabelsBridge.lookup_lk` | `∀ {β : Type} (k : String) (m : HsMap String β), HsMap.lookup k m = PegHs.LabelsBridge.lk k m.pairs` | `lookup_insertWith` | 1405 |
| `PegHs.LabelsBridge.lookup_insertWith` | `∀ {β : Type} (f : β → β → β) (k k' : String) (v : β) (m : HsMap String β), HsMap.lookup k (HsMap.insertWith f k' v m) = if k' = k then some (match HsMap.lookup k m with \| some old => f v old \| none => v) else HsMap.lookup k m` | `lookup_insert` | 1407 |
| `PegHs.LabelsBridge.lookup_insert` | `∀ {β : Type} (k k' : String) (v : β) (m : HsMap String β), HsMap.lookup k (HsMap.insert k' v m) = if k' = k then some v else HsMap.lookup k m` | `pairsFound_insert` | 1443 |
| `PegHs.LabelsBridge.lookup_foldl_insert` | `∀ {β : Type} (k : String) (xs : List (String × β)) (m : HsMap String β), HsMap.lookup k (List.foldl (fun m p => HsMap.insert p.fst p.snd m) m xs) = List.foldl (fun acc p => if (p.fst == k) = true then some p.snd else acc) (HsMap.lookup k m) xs` | `lookup_fromList` | 1450 |
| `PegHs.LabelsBridge.lookup_fromList` | `∀ {β : Type} (k : String) (xs : List (String × β)), HsMap.lookup k (HsMap.fromList xs) = PegHs.LabelCheck.findLast xs k` | `context_e`、`envCorr_fromList`、`findWithDefault_fromList`、`leftRecursion_e`、`member_fromList`、`member_fromList_pm` | 1459 |
| `PegHs.LabelsBridge.lookup_foldl_append` | `∀ (k : String) {γ : Type} (xs : List (String × List γ)) (m : HsMap String (List γ)), (HsMap.lookup k (List.foldl (fun m p => HsMap.insertWith (HsBase.flip HsList.append) p.fst p.snd m) m xs)).getD [] = (HsMap.lookup k m).getD [] ++ List.flatMap (fun x => x.snd) (List.filter (fun p => p.fst == k) xs)` | `findWithDefault_fromListWith` | 1464 |
| `PegHs.LabelsBridge.findWithDefault_fromListWith` | `∀ (k : String) {γ : Type} (xs : List (String × List γ)), HsMap.findWithDefault [] k (HsMap.fromListWith (HsBase.flip HsList.append) xs) = List.flatMap (fun x => x.snd) (List.filter (fun p => p.fst == k) xs)` | `context_e` | 1476 |
| `PegHs.LabelsBridge.member_lookup` | `∀ {β : Type} (k : String) (m : HsMap String β), HsMap.member k m = (HsMap.lookup k m).isSome` | `direct_e`、`envBeq_e`、`leftRecursion_e`、`member_fromList`、`member_fromList_pm` | 1483 |
| `PegHs.LabelsBridge.member_keysSet` | `∀ {β : Type} (k : String) (m : HsMap String β), HsSet.member k m.keysSet = HsMap.member k m` | `direct_e`、`leftRecursion_e` | 1487 |
| `PegHs.LabelsBridge.pairsFound_insert` | `∀ {β : Type} (k : String) (v : β) (m : HsMap String β), PegHs.LabelsBridge.PairsFound m → PegHs.LabelsBridge.PairsFound (HsMap.insert k v m)` | `pairsFound_foldl` | 1501 |
| `PegHs.LabelsBridge.pairsFound_foldl` | `∀ {β : Type} (xs : List (String × β)) (m : HsMap String β), PegHs.LabelsBridge.PairsFound m → PegHs.LabelsBridge.PairsFound (List.foldl (fun m p => HsMap.insert p.fst p.snd m) m xs)` | `pairsFound_fromList` | 1528 |
| `PegHs.LabelsBridge.pairsFound_fromList` | `∀ {β : Type} (xs : List (String × β)), PegHs.LabelsBridge.PairsFound (HsMap.fromList xs)` | `keysAre_fromList` | 1534 |
| `PegHs.LabelsBridge.foldl_findLast_isSome` | `∀ {β : Type} (k : String) (xs : List (String × β)) (acc : Option β), (List.foldl (fun acc p => if (p.fst == k) = true then some p.snd else acc) acc xs).isSome = (acc.isSome \|\| (List.map (fun x => x.fst) xs).contains k)` | `findLast_isSome` | 1537 |
| `PegHs.LabelsBridge.findLast_isSome` | `∀ {β : Type} (xs : List (String × β)) (k : String), (PegHs.LabelCheck.findLast xs k).isSome = (List.map (fun x => x.fst) xs).contains k` | `direct_e`、`leftRecursion_e`、`member_fromList` | 1549 |
| `PegHs.LabelsBridge.member_fromList` | `∀ {β : Type} (xs : List (String × β)) (k : String), HsMap.member k (HsMap.fromList xs) = (List.map (fun x => x.fst) xs).contains k` | `keysAre_fromList` | 1555 |
| `PegHs.LabelsBridge.foldl_findLast_map` | `∀ {β β' : Type} (g : β → β') (k : String) (xs : List (String × β)) (acc : Option β), List.foldl (fun acc p => if (p.fst == k) = true then some p.snd else acc) (Option.map g acc) (List.map (fun p => (p.fst, g p.snd)) xs) = Option.map g (List.foldl (fun acc p => if (p.fst == k) = true then some p.snd else acc) acc xs)` | `findLast_map` | 1559 |
| `PegHs.LabelsBridge.findLast_map` | `∀ {β β' : Type} (g : β → β') (xs : List (String × β)) (k : String), PegHs.LabelCheck.findLast (List.map (fun p => (p.fst, g p.snd)) xs) k = Option.map g (PegHs.LabelCheck.findLast xs k)` | `envCorr_fromList`、`findLast_rules`、`leftRecursion_e` | 1571 |
| `PegHs.LabelsBridge.RuleCorr.alts` | `∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → List.map (fun a => (a.altLoc, a.altItems)) tr.ruleAlts = PegHs.LabelsBridge.eGalts (List.map (fun a => (a.loc, a.items)) mr.alts)` | `RuleCorr.items`、`sites_ev`、`unlabelRule_e` | 1592 |
| `PegHs.LabelsBridge.RuleCorr.name` | `∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → tr.ruleName = mr.name` | `RulesCorr.names`、`context_e`、`direct_e`、`findLast_rules`、`fixpointGo_e`、`fixpoint_e`、`isDirect_e`、`nullStep_e`、`ruleOpt_foldl`、`sccs_e`、`sites_ev`、`start_e`、`unlabelRule_e` | 1592 |
| `PegHs.LabelsBridge.RuleCorr.params` | `∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → List.map LabelsTranslated.Param.paramName tr.ruleParams = mr.params` | `paramMap_e`、`unlabelRule_e` | 1592 |
| `PegHs.LabelsBridge.RuleCorr.items` | `∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → List.map LabelsTranslated.Alt.altItems tr.ruleAlts = PegHs.LabelsBridge.eAlts (List.map (fun x => x.items) mr.alts)` | `altCalls_e`、`expandCall_ev`、`expandable_e`、`isDirect_e`、`nullStep_e`、`ruleAbs_e` | 1592 |
| `PegHs.LabelsBridge.RulesCorr.map` | `∀ {β : Type} {f : LabelsTranslated.Rule → β} {g : PegHs.LabelCheck.Rule → β}, (∀ (tr : LabelsTranslated.Rule) (mr : PegHs.LabelCheck.Rule), PegHs.LabelsBridge.RuleCorr tr mr → f tr = g mr) → ∀ {trs : List LabelsTranslated.Rule} {mrs : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr trs mrs → List.map f trs = List.map g mrs` | `findLast_rules`、`fixpointGo_e`、`fixpoint_e`、`sccs_e` | 1603 |
| `PegHs.LabelsBridge.ruleAbs_e` | `∀ {tp : LabelsTranslated.Pass} {mp : PegHs.LabelCheck.Pass}, PegHs.LabelsBridge.PassCorr tp mp → ∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → LabelsTranslated.ruleAbs tp tr = PegHs.LabelsBridge.eAbs (PegHs.LabelCheck.ruleAbs mp mr)` | `fixpointGo_e` | 1609 |
| `PegHs.LabelsBridge.KeysAre.member` | `∀ {te : HsMap String LabelsTranslated.Abs} {names : List String}, PegHs.LabelsBridge.KeysAre te names → ∀ (k : String), HsMap.member k te = names.contains k` | `envBeq_e` | 1626 |
| `PegHs.LabelsBridge.KeysAre.found` | `∀ {te : HsMap String LabelsTranslated.Abs} {names : List String}, PegHs.LabelsBridge.KeysAre te names → PegHs.LabelsBridge.PairsFound te` | `envBeq_e` | 1626 |
| `PegHs.LabelsBridge.abs_beq_e` | `∀ (a b : PegHs.LabelCheck.Abs), (PegHs.LabelsBridge.eAbs a == PegHs.LabelsBridge.eAbs b) = decide (a = b)` | `optAbs_beq_e` | 1635 |
| `PegHs.LabelsBridge.optAbs_beq_e` | `∀ (a b : Option PegHs.LabelCheck.Abs), (Option.map PegHs.LabelsBridge.eAbs a == Option.map PegHs.LabelsBridge.eAbs b) = decide (a = b)` | `envBeq_e` | 1644 |
| `PegHs.LabelsBridge.envBeq_e` | `∀ {a b : HsMap String LabelsTranslated.Abs} {ma mb : PegHs.LabelCheck.Env} {names : List String}, PegHs.LabelsBridge.KeysAre a names → PegHs.LabelsBridge.KeysAre b names → PegHs.LabelsBridge.EnvCorr a ma → PegHs.LabelsBridge.EnvCorr b mb → HsBase.eq a b = names.all fun n => PegHs.LabelCheck.findLast ma n == PegHs.LabelCheck.findLast mb n` | `fixpointGo_e` | 1647 |
| `PegHs.LabelsBridge.keysAre_fromList` | `∀ (xs : List (String × LabelsTranslated.Abs)), PegHs.LabelsBridge.KeysAre (HsMap.fromList xs) (List.map (fun x => x.fst) xs)` | `keysAre_rules` | 1683 |
| `PegHs.LabelsBridge.keysAre_rules` | `∀ (rulesM : List PegHs.LabelCheck.Rule) (f : PegHs.LabelCheck.Rule → PegHs.LabelCheck.Abs), PegHs.LabelsBridge.KeysAre (HsMap.fromList (List.map (fun p => (p.fst, PegHs.LabelsBridge.eAbs p.snd)) (List.map (fun r => (r.name, f r)) rulesM))) (List.map (fun x => x.name) rulesM)` | `fixpointGo_e`、`fixpoint_e` | 1687 |
| `PegHs.LabelsBridge.envCorr_fromList` | `∀ (xs : List (String × PegHs.LabelCheck.Abs)), PegHs.LabelsBridge.EnvCorr (HsMap.fromList (List.map (fun p => (p.fst, PegHs.LabelsBridge.eAbs p.snd)) xs)) xs` | `fixpointGo_e`、`fixpoint_e` | 1694 |
| `PegHs.LabelsBridge.passEnv_e` | `∀ {te : HsMap String LabelsTranslated.Abs} {me : PegHs.LabelCheck.Env}, PegHs.LabelsBridge.EnvCorr te me → ∀ (n : String), HsMap.findWithDefault LabelsTranslated.bottom n te = PegHs.LabelsBridge.eAbs ((PegHs.LabelCheck.findLast me n).getD PegHs.LabelCheck.bottom)` | `pass1_e`、`pass2_e`、`pass3_e` | 1699 |
| `PegHs.LabelsBridge.fixpointGo_e` | `∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → ∀ {mkT : HsMap String LabelsTranslated.Abs → LabelsTranslated.Pass} {mkM : PegHs.LabelCheck.Env → PegHs.LabelCheck.Pass}, (∀ (te : HsMap String LabelsTranslated.Abs) (me : PegHs.LabelCheck.Env), PegHs.LabelsBridge.EnvCorr te me → PegHs.LabelsBridge.PassCorr (mkT te) (mkM me)) → ∀ (b n : Nat) (te : HsMap String LabelsTranslated.Abs) (me : PegHs.LabelCheck.Env), 1001 - n ≤ b → PegHs.LabelsBridge.KeysAre te (List.map (fun x => x.name) rulesM) → PegHs.LabelsBridge.EnvCorr te me → ∀ (fuel : Nat), b + 1 ≤ fuel → PegHs.LabelsBridge.KeysAre (LabelsTranslated.fixpoint.go_197 fuel rulesT mkT te ↑n) (List.map (fun x => x.name) rulesM) ∧ PegHs.LabelsBridge.EnvCorr (LabelsTranslated.fixpoint.go_197 fuel rulesT mkT te ↑n) (PegHs.LabelCheck.fixpointGo rulesM mkM me n)` | `fixpoint_e` | 1704 |
| `PegHs.LabelsBridge.fixpoint_e` | `∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → ∀ {mkT : HsMap String LabelsTranslated.Abs → LabelsTranslated.Pass} {mkM : PegHs.LabelCheck.Env → PegHs.LabelCheck.Pass}, (∀ (te : HsMap String LabelsTranslated.Abs) (me : PegHs.LabelCheck.Env), PegHs.LabelsBridge.EnvCorr te me → PegHs.LabelsBridge.PassCorr (mkT te) (mkM me)) → ∀ (fuel : Nat), 1002 ≤ fuel → PegHs.LabelsBridge.EnvCorr (LabelsTranslated.fixpoint fuel rulesT mkT) (PegHs.LabelCheck.fixpoint rulesM mkM)` | `abstractions_e` | 1756 |
| `PegHs.LabelsBridge.pass1_e` | `∀ {te : HsMap String LabelsTranslated.Abs} {me : PegHs.LabelCheck.Env}, PegHs.LabelsBridge.EnvCorr te me → PegHs.LabelsBridge.PassCorr (LabelsTranslated.abstractions.pass1_206 te) (PegHs.LabelCheck.pass1 me)` | `abstractions_e`、`possible1_e` | 1770 |
| `PegHs.LabelsBridge.possible1_e` | `∀ {te : HsMap String LabelsTranslated.Abs} {me : PegHs.LabelCheck.Env}, PegHs.LabelsBridge.EnvCorr te me → ∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.abstractions.possible1_208 te (PegHs.LabelsBridge.eExpr e) = PegHs.LabelsBridge.eCS (PegHs.LabelCheck.possible1 me e)` | `pass2_e`、`pass3_e` | 1779 |
| `PegHs.LabelsBridge.pass2_e` | `∀ {te1 te : HsMap String LabelsTranslated.Abs} {me1 me : PegHs.LabelCheck.Env}, PegHs.LabelsBridge.EnvCorr te1 me1 → PegHs.LabelsBridge.EnvCorr te me → PegHs.LabelsBridge.PassCorr (LabelsTranslated.abstractions.pass2_209 te1 te) (PegHs.LabelCheck.pass2 me1 me)` | `abstractions_e`、`sure2_e` | 1783 |
| `PegHs.LabelsBridge.sure2_e` | `∀ {te1 te2 : HsMap String LabelsTranslated.Abs} {me1 me2 : PegHs.LabelCheck.Env}, PegHs.LabelsBridge.EnvCorr te1 me1 → PegHs.LabelsBridge.EnvCorr te2 me2 → ∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.abstractions.sure2_211 te2 te1 (PegHs.LabelsBridge.eExpr e) = PegHs.LabelsBridge.eCS (PegHs.LabelCheck.sure2 me1 me2 e)` | `pass3_e` | 1793 |
| `PegHs.LabelsBridge.pass3_e` | `∀ {te1 te2 te : HsMap String LabelsTranslated.Abs} {me1 me2 me : PegHs.LabelCheck.Env}, PegHs.LabelsBridge.EnvCorr te1 me1 → PegHs.LabelsBridge.EnvCorr te2 me2 → PegHs.LabelsBridge.EnvCorr te me → PegHs.LabelsBridge.PassCorr (LabelsTranslated.abstractions.pass3_212 te1 te2 te) (PegHs.LabelCheck.pass3 me1 me2 me)` | `abstractions_e` | 1799 |
| `PegHs.LabelsBridge.abstractions_e` | `∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → ∀ (fuel : Nat), 1002 ≤ fuel → PegHs.LabelsBridge.PassCorr (LabelsTranslated.abstractions fuel rulesT).snd (PegHs.LabelCheck.abstractions rulesM).snd` | `context_e` | 1810 |
| `PegHs.LabelsBridge.setCorr_fromList` | `∀ (l : List String), PegHs.LabelsBridge.SetCorr (HsSet.fromList l) l` | `isDirect_e`、`leftRecursion_e`、`nullableGo_e`、`nullableGo_stable` | 1822 |
| `PegHs.LabelsBridge.setCorr_mem` | `∀ {s : HsSet String} {l : List String}, PegHs.LabelsBridge.SetCorr s l → ∀ (x : String), x ∈ s.elems ↔ x ∈ l` | `setCorr_beq` | 1824 |
| `PegHs.LabelsBridge.setCorr_beq` | `∀ {a b : HsSet String} {la lb : List String}, PegHs.LabelsBridge.SetCorr a la → PegHs.LabelsBridge.SetCorr b lb → HsBase.eq a b = PegHs.LabelCheck.setEq la lb` | `isDirect_e`、`nullableGo_e`、`nullableGo_stable` | 1829 |
| `PegHs.LabelsBridge.nullableAlts_any` | `∀ (k : List String) (as : List PegHs.LabelCheck.Alt), PegHs.LabelCheck.nullableAlts k (List.map (fun x => x.items) as) = as.any fun a => PegHs.LabelCheck.nullableItems k a.items` | `nullStep_e` | 1841 |
| `PegHs.LabelsBridge.nullStep_e` | `∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → ∀ {s : HsSet String} {k : List String}, PegHs.LabelsBridge.SetCorr s k → HsList.concatMap (fun r => if HsList.any (fun a => HsList.all (fun i => LabelsTranslated.nullableExpr s i.itemExpr) a.altItems) r.ruleAlts = true then [r.ruleName] else []) rulesT = PegHs.LabelCheck.nullStep rulesM k` | `nullableGo_e`、`nullableGo_stable` | 1846 |
| `PegHs.LabelsBridge.nullableGo_e` | `∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → ∀ (b : Nat) (k : List String) (hk : PegHs.LabelCheck.Sub k (PegHs.LabelCheck.nullStep rulesM k)) (s : HsSet String), (List.filter (fun x => !k.contains x) (List.map (fun x => x.name) rulesM)).length ≤ b → PegHs.LabelsBridge.SetCorr s k → ∀ (fuel : Nat), b + 1 ≤ fuel → PegHs.LabelsBridge.SetCorr (LabelsTranslated.nullableRules.go_945 fuel rulesT s) (PegHs.LabelCheck.nullableGo rulesM k hk)` | `nullableRules_e` | 1869 |
| `PegHs.LabelsBridge.nullableRules_e` | `∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → ∀ (fuel : Nat), rulesM.length + 1 ≤ fuel → PegHs.LabelsBridge.SetCorr (LabelsTranslated.nullableRules fuel rulesT) (PegHs.LabelCheck.nullableRules rulesM)` | `leftRecursion_e`、`matchesEmpty_translated` | 1900 |
| `PegHs.LabelsBridge.nodes_map` | `∀ {α β : Type} (f : α → β) (xs : List (α × String × List String)), List.foldr HsGraph.insertOnKey [] (List.map (fun e => (f e.fst, e.snd)) xs) = List.map (fun e => (f e.fst, e.snd)) (List.foldr HsGraph.insertOnKey [] xs)` | `scc_map` | 1922 |
| `PegHs.LabelsBridge.decTree_map` | `∀ {α β : Type} (f : α → β) (vf : Nat → α) (t : HsGraph.Tree) (vs : List α), HsGraph.decTree (fun v => f (vf v)) t (List.map f vs) = List.map f (HsGraph.decTree vf t vs)` | `scc_map` | 1931 |
| `PegHs.LabelsBridge.scc_map` | `∀ {α β : Type} [inst : Inhabited α] [inst_1 : Inhabited β] (f : α → β), f default = default → ∀ (xs : List (α × String × List String)), HsGraph.stronglyConnComp (List.map (fun e => (f e.fst, e.snd.fst, e.snd.snd)) xs) = List.map (PegHs.LabelsBridge.sccMap f) (HsGraph.stronglyConnComp xs)` | `sccs_e` | 1945 |
| `PegHs.LabelsBridge.altCalls_e` | `∀ {s : HsSet String} {k : List String}, PegHs.LabelsBridge.SetCorr s k → ∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → List.map (LabelsTranslated.leftRecursion.altCalls_919 s) tr.ruleAlts = List.map (fun a => PegHs.LabelCheck.leftCalls k a.items) mr.alts` | `edges_e`、`leftRecursion_e` | 1978 |
| `PegHs.LabelsBridge.edges_e` | `∀ {s : HsSet String} {k : List String}, PegHs.LabelsBridge.SetCorr s k → ∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → LabelsTranslated.leftRecursion.edges_920 s tr = PegHs.LabelCheck.lrEdges k mr` | `sccs_e` | 1989 |
| `PegHs.LabelsBridge.defaultRule_edges` | `∀ (s : HsSet String), (default.ruleName, LabelsTranslated.leftRecursion.edges_920 s default) = default` | `sccs_e` | 1996 |
| `PegHs.LabelsBridge.singleton_fromList` | `∀ (x : String), HsSet.singleton x = HsSet.fromList [x]` | `isDirect_e` | 2000 |
| `PegHs.LabelsBridge.findLast_rules` | `∀ {β : Type} {g : LabelsTranslated.Rule → β} {h : PegHs.LabelCheck.Rule → β}, (∀ (tr : LabelsTranslated.Rule) (mr : PegHs.LabelCheck.Rule), PegHs.LabelsBridge.RuleCorr tr mr → g tr = h mr) → ∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → ∀ (n : String), Option.map g (PegHs.LabelCheck.findLast (List.map (fun r => (r.ruleName, r)) rulesT) n) = PegHs.LabelCheck.findLast (List.map (fun r => (r.name, h r)) rulesM) n` | `leftRecursion_e` | 2002 |
| `PegHs.LabelsBridge.sccs_e` | `∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → ∀ {s : HsSet String} {k : List String}, PegHs.LabelsBridge.SetCorr s k → List.map (PegHs.LabelsBridge.sccMap fun r => (r.ruleName, LabelsTranslated.leftRecursion.edges_920 s r)) (HsGraph.stronglyConnComp (HsList.concatMap (fun r => [(r, r.ruleName, LabelsTranslated.leftRecursion.edges_920 s r)]) rulesT)) = PegHs.LabelCheck.lrSccs k rulesM` | `leftRecursion_e` | 2024 |
| `PegHs.LabelsBridge.LrCorr.growing` | `∀ {t : HsSet String × HsSet String × (String → Int → Bool)} {m : List String × List String × (String → Nat → Bool)}, PegHs.LabelsBridge.LrCorr t m → ∀ (n : String) (i : Nat), t.snd.snd n ↑i = m.snd.snd n i` | `context_e` | 2024 |
| `PegHs.LabelsBridge.LrCorr.other` | `∀ {t : HsSet String × HsSet String × (String → Int → Bool)} {m : List String × List String × (String → Nat → Bool)}, PegHs.LabelsBridge.LrCorr t m → PegHs.LabelsBridge.SetCorr t.snd.fst m.snd.fst` | `context_e` | 2024 |
| `PegHs.LabelsBridge.LrCorr.direct` | `∀ {t : HsSet String × HsSet String × (String → Int → Bool)} {m : List String × List String × (String → Nat → Bool)}, PegHs.LabelsBridge.LrCorr t m → PegHs.LabelsBridge.SetCorr t.fst m.fst` | `context_e` | 2024 |
| `PegHs.LabelsBridge.tLeftRecursion_eq` | `∀ (fuel : Nat) (rules : List LabelsTranslated.Rule), LabelsTranslated.leftRecursion fuel rules = PegHs.LabelsBridge.tLeftRecursion fuel rules` | `context_stable`、`leftRecursion_e` | 2063 |
| `PegHs.LabelsBridge.comps_e` | `∀ (sccs : List (HsSCC LabelsTranslated.Rule)) (s : HsSet String), PegHs.LabelsBridge.tComps s sccs = List.map (fun p => (p.fst, HsSet.fromList p.snd)) (PegHs.LabelCheck.lrComps (List.map (PegHs.LabelsBridge.sccMap fun r => (r.ruleName, LabelsTranslated.leftRecursion.edges_920 s r)) sccs))` | `leftRecursion_e` | 2066 |
| `PegHs.LabelsBridge.growing_e` | `∀ {compT : HsMap String (HsSet String)} {rmT : HsMap String LabelsTranslated.Rule} {nT : HsSet String} {comps : List (String × List String)} {calls : List (String × List (List String))}, (∀ (n : String), HsMap.lookup n compT = Option.map HsSet.fromList (PegHs.LabelCheck.findLast comps n)) → (∀ (n : String), Option.map (fun r => List.map (LabelsTranslated.leftRecursion.altCalls_919 nT) r.ruleAlts) (HsMap.lookup n rmT) = PegHs.LabelCheck.findLast calls n) → ∀ (n : String) (i : Nat), LabelsTranslated.leftRecursion.growing_924 compT rmT nT n ↑i = PegHs.LabelCheck.growingIn { calls := calls, comps := comps } n i` | `isDirect_e`、`leftRecursion_e` | 2091 |
| `PegHs.LabelsBridge.isDirect_unfold` | `∀ (compT : HsMap String (HsSet String)) (rmT : HsMap String LabelsTranslated.Rule) (nT : HsSet String) (r : LabelsTranslated.Rule), LabelsTranslated.leftRecursion.isDirect_927 compT rmT nT r = match HsMap.lookup r.ruleName compT with \| some comp => HsBase.and (HsBase.eq comp (HsSet.singleton r.ruleName)) (HsList.and (HsList.concatMap (PegHs.LabelsBridge.tDirectAlt (LabelsTranslated.leftRecursion.growing_924 compT rmT nT) r.ruleName) (HsList.zipFrom 0 r.ruleAlts))) \| none => false` | `isDirect_e` | 2134 |
| `PegHs.LabelsBridge.isDirectIn_unfold` | `∀ (t : PegHs.LabelCheck.LrTables) (r : PegHs.LabelCheck.Rule), PegHs.LabelCheck.isDirectIn t r = match PegHs.LabelCheck.componentIn t r.name with \| some comp => (comp.all fun x => x == r.name) && comp.contains r.name && (PegHs.LabelCheck.indexed 0 r.alts).all (PegHs.LabelsBridge.mDirectAlt (PegHs.LabelCheck.growingIn t) r.name) \| none => false` | `isDirect_e` | 2143 |
| `PegHs.LabelsBridge.directAlts_e` | `∀ (g : String → Int → Bool) (gm : String → Nat → Bool), (∀ (n : String) (i : Nat), g n ↑i = gm n i) → ∀ (name : String) (tas : List LabelsTranslated.Alt) (mas : List PegHs.LabelCheck.Alt) (k : Nat), List.map LabelsTranslated.Alt.altItems tas = PegHs.LabelsBridge.eAlts (List.map (fun x => x.items) mas) → HsList.and (HsList.concatMap (PegHs.LabelsBridge.tDirectAlt g name) (HsList.zipFrom (↑k) tas)) = (PegHs.LabelCheck.indexed k mas).all (PegHs.LabelsBridge.mDirectAlt gm name)` | `isDirect_e` | 2158 |
| `PegHs.LabelsBridge.setEq_single` | `∀ (comp : List String) (name : String), PegHs.LabelCheck.setEq comp [name] = ((comp.all fun x => x == name) && comp.contains name)` | `isDirect_e` | 2176 |
| `PegHs.LabelsBridge.isDirect_e` | `∀ {compT : HsMap String (HsSet String)} {rmT : HsMap String LabelsTranslated.Rule} {nT : HsSet String} {comps : List (String × List String)} {calls : List (String × List (List String))}, (∀ (n : String), HsMap.lookup n compT = Option.map HsSet.fromList (PegHs.LabelCheck.findLast comps n)) → (∀ (n : String), Option.map (fun r => List.map (LabelsTranslated.leftRecursion.altCalls_919 nT) r.ruleAlts) (HsMap.lookup n rmT) = PegHs.LabelCheck.findLast calls n) → ∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → LabelsTranslated.leftRecursion.isDirect_927 compT rmT nT tr = PegHs.LabelCheck.isDirectIn { calls := calls, comps := comps } mr` | `direct_e` | 2181 |
| `PegHs.LabelsBridge.direct_e` | `∀ {compT : HsMap String (HsSet String)} {rmT : HsMap String LabelsTranslated.Rule} {nT : HsSet String} {comps : List (String × List String)} {calls : List (String × List (List String))}, (∀ (n : String), HsMap.lookup n compT = Option.map HsSet.fromList (PegHs.LabelCheck.findLast comps n)) → (∀ (n : String), Option.map (fun r => List.map (LabelsTranslated.leftRecursion.altCalls_919 nT) r.ruleAlts) (HsMap.lookup n rmT) = PegHs.LabelCheck.findLast calls n) → ∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → HsList.concatMap (fun r => if HsSet.member r.ruleName compT.keysSet = true then if LabelsTranslated.leftRecursion.isDirect_927 compT rmT nT r = true then [r.ruleName] else [] else []) rulesT = List.map (fun x => x.name) (List.filter (fun r => (List.map (fun x => x.fst) comps).contains r.name && PegHs.LabelCheck.isDirectIn { calls := calls, comps := comps } r) rulesM)` | `leftRecursion_e` | 2199 |
| `PegHs.LabelsBridge.leftRecursion_e` | `∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → ∀ (fuel : Nat), rulesM.length + 1 ≤ fuel → PegHs.LabelsBridge.LrCorr (LabelsTranslated.leftRecursion fuel rulesT) (PegHs.LabelCheck.leftRecursion rulesM)` | `context_e` | 2220 |
| `PegHs.LabelsBridge.sites_ev` | `∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → PegHs.LabelsBridge.Eventually fun n => LabelsTranslated.sites n tr = List.map PegHs.LabelsBridge.eSite (PegHs.LabelCheck.sites mr)` | `rulesSites_ev` | 2256 |
| `PegHs.LabelsBridge.rulesSites_ev` | `∀ {trs : List LabelsTranslated.Rule} {mrs : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr trs mrs → PegHs.LabelsBridge.Eventually fun n => HsList.concatMap (fun r => LabelsTranslated.sites n r) trs = List.map PegHs.LabelsBridge.eSite (List.flatMap PegHs.LabelCheck.sites mrs)` | `context_e`、`context_stable`、`labelWarnings_translated` | 2289 |
| `PegHs.LabelsBridge.GrammarCorr.start` | `∀ {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → tg.grammarStart = Option.map PegHs.LabelsBridge.eLocated mg.start` | `start_e`、`unlabelGrammar_e` | 2308 |
| `PegHs.LabelsBridge.GrammarCorr.rules` | `∀ {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → PegHs.LabelsBridge.RulesCorr tg.grammarRules mg.rules` | `context_e`、`context_stable`、`labelWarnings_translated`、`matchesEmpty_translated`、`start_e`、`unlabelGrammar_e` | 2308 |
| `PegHs.LabelsBridge.unlabelRule_e` | `∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → PegHs.LabelsBridge.RuleCorr (LabelsTranslated.Rule.Rule tr.ruleName tr.ruleLoc tr.ruleParams tr.ruleTemplateParams tr.ruleType tr.ruleAnnotation (HsList.concatMap (fun a => [LabelsTranslated.Alt.Alt a.altLoc (LabelsTranslated.unlabelItems a.altItems) a.altAction a.altConstructor]) tr.ruleAlts)) { name := mr.name, params := mr.params, alts := List.map (fun a => { loc := a.loc, items := PegHs.LabelCheck.unlabelItems a.items, other := a.other }) mr.alts, other := mr.other }` | `unlabelRules_e` | 2308 |
| `PegHs.LabelsBridge.GrammarCorr.entries` | `∀ {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → tg.grammarEntries = List.map PegHs.LabelsBridge.eLocated mg.entries` | `context_e`、`unlabelGrammar_e` | 2308 |
| `PegHs.LabelsBridge.GrammarCorr.safe` | `∀ {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → tg.grammarSafe = List.map PegHs.LabelsBridge.eLocated mg.safe` | `safe_e`、`unlabelGrammar_e` | 2308 |
| `PegHs.LabelsBridge.GrammarCorr.recovers` | `∀ {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → tg.grammarRecovers = List.map (fun p => (PegHs.LabelsBridge.eLocated p.fst, PegHs.LabelsBridge.eLocated p.snd)) mg.recovers` | `recovery_e`、`unlabelGrammar_e` | 2308 |
| `PegHs.LabelsBridge.unlabelRules_e` | `∀ {trs : List LabelsTranslated.Rule} {mrs : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr trs mrs → PegHs.LabelsBridge.RulesCorr (HsList.concatMap (fun r => [LabelsTranslated.Rule.Rule r.ruleName r.ruleLoc r.ruleParams r.ruleTemplateParams r.ruleType r.ruleAnnotation (HsList.concatMap (fun a => [LabelsTranslated.Alt.Alt a.altLoc (LabelsTranslated.unlabelItems a.altItems) a.altAction a.altConstructor]) r.ruleAlts)]) trs) (List.map (fun r => { name := r.name, params := r.params, alts := List.map (fun a => { loc := a.loc, items := PegHs.LabelCheck.unlabelItems a.items, other := a.other }) r.alts, other := r.other }) mrs)` | `unlabelGrammar_e` | 2326 |
| `PegHs.LabelsBridge.unlabelGrammar_e` | `∀ {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → PegHs.LabelsBridge.GrammarCorr (LabelsTranslated.unlabelGrammar tg) (PegHs.LabelCheck.unlabelGrammar mg)` | `labelWarnings_translated` | 2336 |
| `PegHs.LabelsBridge.ruleOpt_foldl` | `∀ (n : String) {trs : List LabelsTranslated.Rule} {mrs : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr trs mrs → ∀ (accT : Option LabelsTranslated.Rule) (accM : Option PegHs.LabelCheck.Rule), PegHs.LabelsBridge.RuleOpt accT accM → PegHs.LabelsBridge.RuleOpt (List.foldl (fun acc p => if (p.fst == n) = true then some p.snd else acc) accT (List.map (fun r => (r.ruleName, r)) trs)) (List.foldl (fun acc p => if (p.fst == n) = true then some p.snd else acc) accM (List.map (fun r => (r.name, r)) mrs))` | `ruleOpt_findLast` | 2350 |
| `PegHs.LabelsBridge.ruleOpt_findLast` | `∀ {trs : List LabelsTranslated.Rule} {mrs : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr trs mrs → ∀ (n : String), PegHs.LabelsBridge.RuleOpt (PegHs.LabelCheck.findLast (List.map (fun r => (r.ruleName, r)) trs) n) (PegHs.LabelCheck.findLast (List.map (fun r => (r.name, r)) mrs) n)` | `context_e` | 2363 |
| `PegHs.LabelsBridge.tContext_eq` | `∀ (fuel : Nat) (g : LabelsTranslated.Grammar), LabelsTranslated.context fuel g = PegHs.LabelsBridge.tContext fuel g` | `context_e`、`context_stable` | 2410 |
| `PegHs.LabelsBridge.CtxCorr.callers` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (n : String), HsMap.findWithDefault [] n tc.ctxCallers = List.map PegHs.LabelsBridge.eSite (PegHs.LabelCheck.callers mc n)` | `callersOf_e` | 2410 |
| `PegHs.LabelsBridge.CtxCorr.entries` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → PegHs.LabelsBridge.SetCorr tc.ctxEntries mc.entries` | `ruleSucceeded_corr` | 2410 |
| `PegHs.LabelsBridge.CtxCorr.otherLr` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → PegHs.LabelsBridge.SetCorr tc.ctxOtherLr mc.otherLr` | `failedBody_corr`、`succeededBody_corr` | 2410 |
| `PegHs.LabelsBridge.CtxCorr.growing` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (n : String) (i : Nat), tc.ctxGrowing n ↑i = mc.growing n i` | `ended_corr`、`failedBody_corr`、`isSeed_e`、`succeededBody_corr` | 2410 |
| `PegHs.LabelsBridge.CtxCorr.expandable` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → PegHs.LabelsBridge.SetCorr tc.ctxExpandable mc.expandable` | `expandCall_ev` | 2410 |
| `PegHs.LabelsBridge.CtxCorr.rules` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (n : String), PegHs.LabelsBridge.RuleOpt (HsMap.lookup n tc.ctxRules) (PegHs.LabelCheck.findLast mc.rules n)` | `expandCall_ev`、`lift_ev` | 2410 |
| `PegHs.LabelsBridge.CtxCorr.recovery` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → PegHs.LabelsBridge.SetCorr tc.ctxRecovery mc.recovery` | `ruleFailed_corr`、`ruleSucceeded_corr` | 2410 |
| `PegHs.LabelsBridge.CtxCorr.directLr` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → PegHs.LabelsBridge.SetCorr tc.ctxDirectLr mc.directLr` | `ended_corr`、`failedBody_corr`、`isSeed_e` | 2410 |
| `PegHs.LabelsBridge.CtxCorr.pass` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → PegHs.LabelsBridge.PassCorr tc.ctxPass mc.pass` | `again_corr`、`beforeItems_e`、`compareWith_ev`、`startSet_e`、`succeededBody_corr` | 2410 |
| `PegHs.LabelsBridge.callers_list` | `∀ (n : String) (ss : List PegHs.LabelCheck.Site), List.flatMap (fun x => x.snd) (List.filter (fun p => p.fst == n) (List.flatMap PegHs.LabelsBridge.tCallerPairs (List.map PegHs.LabelsBridge.eSite ss))) = List.map PegHs.LabelsBridge.eSite (List.filter (fun s => PegHs.LabelCheck.refName s.expr == n) (List.filter (fun s => PegHs.LabelCheck.isRef s.expr) ss))` | `context_e` | 2418 |
| `PegHs.LabelsBridge.start_e` | `∀ {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → PegHs.LabelsBridge.tStart tg tg.grammarRules = PegHs.LabelCheck.startName mg` | `context_e` | 2431 |
| `PegHs.LabelsBridge.recovery_e` | `∀ {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → PegHs.LabelsBridge.tRecoveryNames tg = List.map (fun x => x.snd.snd) mg.recovers` | `context_e` | 2445 |
| `PegHs.LabelsBridge.expandable_e` | `∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → LabelsTranslated.context.expandable_503 tr = !mr.alts.any fun a => PegHs.LabelCheck.itemsMention a.items` | `context_e` | 2451 |
| `PegHs.LabelsBridge.contextWith_pass` | `∀ (k : Nat → List PegHs.LabelCheck.Item → String) (g : PegHs.LabelCheck.Grammar), (PegHs.LabelCheck.contextWith k g).pass = (PegHs.LabelCheck.abstractions g.rules).snd` | `context_e` | 2465 |
| `PegHs.LabelsBridge.contextWith_entries` | `∀ (k : Nat → List PegHs.LabelCheck.Item → String) (g : PegHs.LabelCheck.Grammar), (PegHs.LabelCheck.contextWith k g).entries = PegHs.LabelCheck.startName g :: List.map (fun x => x.snd) g.entries` | `context_e` | 2467 |
| `PegHs.LabelsBridge.contextWith_recovery` | `∀ (k : Nat → List PegHs.LabelCheck.Item → String) (g : PegHs.LabelCheck.Grammar), (PegHs.LabelCheck.contextWith k g).recovery = List.map (fun x => x.snd.snd) g.recovers` | `context_e` | 2469 |
| `PegHs.LabelsBridge.contextWith_rules` | `∀ (k : Nat → List PegHs.LabelCheck.Item → String) (g : PegHs.LabelCheck.Grammar), (PegHs.LabelCheck.contextWith k g).rules = List.map (fun r => (r.name, r)) g.rules` | `context_e` | 2471 |
| `PegHs.LabelsBridge.contextWith_refSites` | `∀ (k : Nat → List PegHs.LabelCheck.Item → String) (g : PegHs.LabelCheck.Grammar), (PegHs.LabelCheck.contextWith k g).refSites = List.filter (fun s => PegHs.LabelCheck.isRef s.expr) (List.flatMap PegHs.LabelCheck.sites g.rules)` | `context_e` | 2473 |
| `PegHs.LabelsBridge.contextWith_directLr` | `∀ (k : Nat → List PegHs.LabelCheck.Item → String) (g : PegHs.LabelCheck.Grammar), (PegHs.LabelCheck.contextWith k g).directLr = (PegHs.LabelCheck.leftRecursion g.rules).fst` | `context_e` | 2475 |
| `PegHs.LabelsBridge.contextWith_otherLr` | `∀ (k : Nat → List PegHs.LabelCheck.Item → String) (g : PegHs.LabelCheck.Grammar), (PegHs.LabelCheck.contextWith k g).otherLr = (PegHs.LabelCheck.leftRecursion g.rules).snd.fst` | `context_e` | 2477 |
| `PegHs.LabelsBridge.contextWith_growing` | `∀ (k : Nat → List PegHs.LabelCheck.Item → String) (g : PegHs.LabelCheck.Grammar), (PegHs.LabelCheck.contextWith k g).growing = (PegHs.LabelCheck.leftRecursion g.rules).snd.snd` | `context_e` | 2479 |
| `PegHs.LabelsBridge.contextWith_expandable` | `∀ (k : Nat → List PegHs.LabelCheck.Item → String) (g : PegHs.LabelCheck.Grammar), (PegHs.LabelCheck.contextWith k g).expandable = List.filter (fun n => !(PegHs.LabelCheck.leftRecursion g.rules).fst.contains n && !(PegHs.LabelCheck.leftRecursion g.rules).snd.fst.contains n) (List.map (fun x => x.name) (List.filter (fun r => !r.alts.any fun a => PegHs.LabelCheck.itemsMention a.items) g.rules))` | `context_e` | 2481 |
| `PegHs.LabelsBridge.contextWith_keyOf` | `∀ (k : Nat → List PegHs.LabelCheck.Item → String) (g : PegHs.LabelCheck.Grammar), (PegHs.LabelCheck.contextWith k g).keyOf = k` | `labelWarnings_translated` | 2485 |
| `PegHs.LabelsBridge.context_e` | `∀ (keyOf : Nat → List PegHs.LabelCheck.Item → String) {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → PegHs.LabelsBridge.Eventually fun n => PegHs.LabelsBridge.CtxCorr (LabelsTranslated.context n tg) (PegHs.LabelCheck.contextWith keyOf mg)` | `labelWarnings_translated` | 2487 |
| `PegHs.LabelsBridge.beforeItems_e` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (pre : List PegHs.LabelCheck.Item) (k : PegHs.LabelCheck.CharSet), LabelsTranslated.beforeItems tc (PegHs.LabelsBridge.eItems pre) (PegHs.LabelsBridge.eCS k) = PegHs.LabelsBridge.eCS (PegHs.LabelCheck.beforeItems mc pre k)` | `failedBody_corr`、`kAt_e`、`lift_ev`、`truncate_e` | 2549 |
| `PegHs.LabelsBridge.eItems_drop` | `∀ (m : Nat) (xs : List PegHs.LabelCheck.Item), HsList.drop (↑m) (PegHs.LabelsBridge.eItems xs) = PegHs.LabelsBridge.eItems (List.drop m xs)` | `compareWith_ev`、`expansions_e`、`kAt_e`、`succeededBody_corr` | 2554 |
| `PegHs.LabelsBridge.eItems_take` | `∀ (m : Nat) (xs : List PegHs.LabelCheck.Item), HsList.take (↑m) (PegHs.LabelsBridge.eItems xs) = PegHs.LabelsBridge.eItems (List.take m xs)` | `expansions_e`、`failedBody_corr` | 2557 |
| `PegHs.LabelsBridge.eItems_append` | `∀ (xs ys : List PegHs.LabelCheck.Item), PegHs.LabelsBridge.eItems (xs ++ ys) = PegHs.LabelsBridge.eItems xs ++ PegHs.LabelsBridge.eItems ys` | `expansions_e`、`failedBody_corr` | 2560 |
| `PegHs.LabelsBridge.eItems_length` | `∀ (xs : List PegHs.LabelCheck.Item), HsList.length (PegHs.LabelsBridge.eItems xs) = ↑xs.length` | `succeededBody_corr`、`truncate_e` | 2563 |
| `PegHs.LabelsBridge.kAt_e` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (k : PegHs.LabelCheck.CharSet) (matched : List PegHs.LabelCheck.Item) (m : Nat), LabelsTranslated.failed.kAt_531 tc (PegHs.LabelsBridge.eCS k) (PegHs.LabelsBridge.eItems matched) ↑m = PegHs.LabelsBridge.eCS (PegHs.LabelCheck.beforeItems mc (List.drop m matched) k)` | `compareWith_ev`、`failedBody_corr` | 2566 |
| `PegHs.LabelsBridge.callersOf_unfold` | `∀ (ctx : PegHs.LabelCheck.Ctx) (rule : String), PegHs.LabelCheck.callersOf ctx rule = List.filter (fun s => !PegHs.LabelsBridge.mIsSeed ctx rule s) (PegHs.LabelCheck.callers ctx rule)` | `callersOf_e` | 2576 |
| `PegHs.LabelsBridge.isSeed_e` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (rule : String) (s : PegHs.LabelCheck.Site), LabelsTranslated.callersOf.isSeed_651 tc rule (PegHs.LabelsBridge.eSite s) = PegHs.LabelsBridge.mIsSeed mc rule s` | `callersOf_e` | 2579 |
| `PegHs.LabelsBridge.callersOf_e` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (rule : String), LabelsTranslated.callersOf tc rule = List.map PegHs.LabelsBridge.eSite (PegHs.LabelCheck.callersOf mc rule)` | `ruleFailed_corr`、`ruleSucceeded_corr` | 2602 |
| `PegHs.LabelsBridge.commonPrefixGo_e` | `∀ (n : Nat) (bx by' : List (Option String)) (xs ys : List PegHs.LabelCheck.Item), LabelsTranslated.commonPrefix.go_661 (↑n) bx by' (PegHs.LabelsBridge.eItems xs) (PegHs.LabelsBridge.eItems ys) = ↑(PegHs.LabelCheck.commonPrefixGo n bx by' xs ys)` | `commonPrefix_e` | 2616 |
| `PegHs.LabelsBridge.commonPrefix_e` | `∀ (xs ys : List PegHs.LabelCheck.Item), LabelsTranslated.commonPrefix (PegHs.LabelsBridge.eItems xs) (PegHs.LabelsBridge.eItems ys) = ↑(PegHs.LabelCheck.commonPrefix xs ys)` | `compareWith_ev`、`expansions_e`、`laterCheck_ev` | 2643 |
| `PegHs.LabelsBridge.hsAll_e` | `∀ (s : String), HsText.all (fun c => LabelsTranslated.identChar c) s = s.toList.all PegHs.LabelCheck.identChar` | `paren_e` | 2651 |
| `PegHs.LabelsBridge.paren_e` | `∀ (a : String), LabelsTranslated.paramMap.paren_730 a = PegHs.LabelCheck.paren a` | `paramMap_e` | 2655 |
| `PegHs.LabelsBridge.paramMap_e` | `∀ {tr : LabelsTranslated.Rule} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RuleCorr tr mr → ∀ (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.paramMap tr (List.map PegHs.LabelsBridge.eLocated args) = Option.map HsMap.fromList (PegHs.LabelCheck.paramMap mr args)` | `expandCall_ev`、`lift_ev` | 2669 |
| `PegHs.LabelsBridge.member_fromList_pm` | `∀ (pm : List (String × String)) (w : String), HsMap.member w (HsMap.fromList pm) = PegHs.LabelCheck.pmMember pm w` | `code_e`、`substAlts_ev`、`substExpr_ev`、`substItemsL_ev`、`substList_ev` | 2689 |
| `PegHs.LabelsBridge.rewrite_e` | `∀ (fuel : Nat) (pm : List (String × String)) (t : String), t.toList.length < fuel → LabelsTranslated.substItems.rewrite_763 fuel (HsMap.fromList pm) t = String.ofList (PegHs.LabelCheck.rewrite pm t.toList)` | `code_e` | 2697 |
| `PegHs.LabelsBridge.code_e` | `∀ (fuel : Nat) (pm : List (String × String)) (c : PegHs.LabelCheck.Loc × String), c.snd.toList.length < fuel → LabelsTranslated.substItems.code_757 fuel (HsMap.fromList pm) (PegHs.LabelsBridge.eLocated c) = Option.map PegHs.LabelsBridge.eLocated (PegHs.LabelCheck.substCode pm c)` | `code1_ev`、`codes_ev` | 2728 |
| `PegHs.LabelsBridge.mapM_e` | `∀ {α β α' β' : Type} (f : α' → Option β') (g : α → Option β) (ea : α → α') (eb : β → β') (l : List α), (∀ (x : α), x ∈ l → f (ea x) = Option.map eb (g x)) → HsMaybe.mapM f (List.map ea l) = Option.map (fun x => List.map eb x) (List.mapM g l)` | `codes_ev`、`expandCall_ev`、`sequenceLiterals_e` | 2740 |
| `PegHs.LabelsBridge.codes_ev` | `∀ (cs : List (PegHs.LabelCheck.Loc × String)), PegHs.LabelsBridge.Eventually fun n => ∀ (pm : List (String × String)), HsMaybe.mapM (fun a => LabelsTranslated.substItems.code_757 n (HsMap.fromList pm) a) (List.map PegHs.LabelsBridge.eLocated cs) = Option.map (fun x => List.map PegHs.LabelsBridge.eLocated x) (List.mapM (PegHs.LabelCheck.substCode pm) cs)` | `substAlts_ev`、`substExpr_ev`、`substItemsL_ev`、`substList_ev` | 2749 |
| `PegHs.LabelsBridge.code1_ev` | `∀ (c : PegHs.LabelCheck.Loc × String), PegHs.LabelsBridge.Eventually fun n => ∀ (pm : List (String × String)), LabelsTranslated.substItems.code_757 n (HsMap.fromList pm) (PegHs.LabelsBridge.eLocated c) = Option.map PegHs.LabelsBridge.eLocated (PegHs.LabelCheck.substCode pm c)` | `substAlts_ev`、`substExpr_ev`、`substItemsL_ev`、`substList_ev` | 2757 |
| `PegHs.LabelsBridge.substItemsL_ev` | `∀ (is : List PegHs.LabelCheck.Item), PegHs.LabelsBridge.Eventually fun n => ∀ (pm : List (String × String)), HsMaybe.mapM (fun i => LabelsTranslated.substItems.item_740 n (HsMap.fromList pm) i) (PegHs.LabelsBridge.eItems is) = Option.map PegHs.LabelsBridge.eItems (PegHs.LabelCheck.substItemsL pm is)` | `substItems_ev` | 2820 |
| `PegHs.LabelsBridge.substItems_ev` | `∀ (is : List PegHs.LabelCheck.Item), PegHs.LabelsBridge.Eventually fun n => ∀ (pm : List (String × String)), LabelsTranslated.substItems n (HsMap.fromList pm) (PegHs.LabelsBridge.eItems is) = Option.map PegHs.LabelsBridge.eItems (PegHs.LabelCheck.substItems pm is)` | `expandCall_ev`、`lift_ev` | 2873 |
| `PegHs.LabelsBridge.itemsExprCodes_e` | `∀ (is : List PegHs.LabelCheck.Item), HsList.concatMap (fun i => LabelsTranslated.exprCodes i.itemExpr) (PegHs.LabelsBridge.eItems is) = List.flatMap (fun i => PegHs.LabelCheck.exprCodes (PegHs.LabelCheck.itemExpr i)) is` | `lift_ev` | 2880 |
| `PegHs.LabelsBridge.codesShort_e` | `∀ (cs : List String), HsList.all (fun c => (fun n => HsInt.le n LabelsTranslated.maxCode') (HsText.length c)) cs = cs.all fun c => decide (c.length ≤ PegHs.LabelCheck.maxCode')` | `lift_ev` | 2889 |
| `PegHs.LabelsBridge.lift_ev` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (pre : List PegHs.LabelCheck.Item), PegHs.LabelsBridge.Eventually fun n => ∀ (rule : String) (lifts : Nat) (k : PegHs.LabelCheck.CharSet) (s : PegHs.LabelCheck.Site), LabelsTranslated.ruleFailed.lift_629 n tc rule (PegHs.LabelsBridge.eItems pre) (↑lifts) (PegHs.LabelsBridge.eCS k) (PegHs.LabelsBridge.eSite s) = ((PegHs.LabelsBridge.eItems (PegHs.LabelCheck.lift mc rule pre lifts k s).fst.fst, ↑(PegHs.LabelCheck.lift mc rule pre lifts k s).fst.snd), PegHs.LabelsBridge.eCS (PegHs.LabelCheck.lift mc rule pre lifts k s).snd)` | `ruleFailed_corr` | 2906 |
| `PegHs.LabelsBridge.mapM_map` | `∀ {α β γ : Type} (f : β → Option γ) (g : α → β) (l : List α), HsMaybe.mapM (fun a => f (g a)) l = HsMaybe.mapM f (List.map g l)` | `expandCall_ev` | 2951 |
| `PegHs.LabelsBridge.ruleOf_mem` | `∀ {mc : PegHs.LabelCheck.Ctx} {n : String} {mr : PegHs.LabelCheck.Rule}, PegHs.LabelCheck.findLast mc.rules n = some mr → (n, mr) ∈ mc.rules` | `expandCall_ev` | 2956 |
| `PegHs.LabelsBridge.expandCall_ev` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → PegHs.LabelsBridge.Eventually fun f => ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)` | `labelWarnings_translated` | 2959 |
| `PegHs.LabelsBridge.unfold_e` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {f : Nat}, (∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ (l : PegHs.LabelCheck.Loc) (e : PegHs.LabelCheck.Expr), LabelsTranslated.expansions.unfold_795 f tc (PegHs.LabelsBridge.eLoc l) (PegHs.LabelsBridge.eExpr e) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.unfold mc l e)` | `expansions_e` | 2990 |
| `PegHs.LabelsBridge.expansions_e` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {f : Nat}, (∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ (depth : Nat) (matched a : List PegHs.LabelCheck.Item), LabelsTranslated.expansions f tc (↑depth) (PegHs.LabelsBridge.eItems matched) (PegHs.LabelsBridge.eItems a) = List.map PegHs.LabelsBridge.eItems (PegHs.LabelCheck.expansions mc depth matched a)` | `laterCheck_ev` | 2997 |

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。
定理が 40 個を超えるので、結論の定理と公理だけを描く。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_LabelsBridge_Eventually_and["Eventually.and"]
  n_PegHs_LabelsBridge_Eventually_pred["Eventually.pred"]
  n_PegHs_LabelsBridge_eList_map["eList_map"]
  n_PegHs_LabelsBridge_show_nat["show_nat"]
  n_PegHs_LabelsBridge_cp_inj["cp_inj"]
  n_PegHs_LabelsBridge_insertOn_e["insertOn_e"]
  n_PegHs_LabelsBridge_eCS_rs["eCS_rs"]
  n_PegHs_LabelsBridge_none_e["none_e"]
  n_PegHs_LabelsBridge_bottom_e["bottom_e"]
  n_PegHs_LabelsBridge_uncons_toList["uncons_toList"]
  n_PegHs_LabelsBridge_plainExpr_e["plainExpr_e"]
  n_PegHs_LabelsBridge_plainAlts_e["plainAlts_e"]
  n_PegHs_LabelsBridge_plainItems_e["plainItems_e"]
  n_PegHs_LabelsBridge_plainList_e["plainList_e"]
  n_PegHs_LabelsBridge_eLoc_inj["eLoc_inj"]
  n_PegHs_LabelsBridge_structEq_e["structEq_e"]
  n_PegHs_LabelsBridge_itemsEq_e["itemsEq_e"]
  n_PegHs_LabelsBridge_altsEq_e["altsEq_e"]
  n_PegHs_LabelsBridge_listEq_e["listEq_e"]
  n_PegHs_LabelsBridge_concatMap_eq_flatMap["concatMap_eq_flatMap"]
  n_PegHs_LabelsBridge_itemsCodes_e["itemsCodes_e"]
  n_PegHs_LabelsBridge_altsCodes_e["altsCodes_e"]
  n_PegHs_LabelsBridge_listCodes_e["listCodes_e"]
  n_PegHs_LabelsBridge_mentions_e["mentions_e"]
  n_PegHs_LabelsBridge_altsMention_e["altsMention_e"]
  n_PegHs_LabelsBridge_listMention_e["listMention_e"]
  n_PegHs_LabelsBridge_unlabelAlts_e["unlabelAlts_e"]
  n_PegHs_LabelsBridge_unlabelList_e["unlabelList_e"]
  n_PegHs_LabelsBridge_nullableItems_e["nullableItems_e"]
  n_PegHs_LabelsBridge_leftCallsCalls_e["leftCallsCalls_e"]
  n_PegHs_LabelsBridge_leftCallsAlts_e["leftCallsAlts_e"]
  n_PegHs_LabelsBridge_itemSites_part["itemSites_part"]
  n_PegHs_LabelsBridge_exprSites_ev["exprSites_ev"]
  n_PegHs_LabelsBridge_itemsSites_ev["itemsSites_ev"]
  n_PegHs_LabelsBridge_hsSet_member_eq["hsSet_member_eq"]
  n_PegHs_LabelsBridge_hsSet_member_singleton["hsSet_member_singleton"]
  n_PegHs_LabelsBridge_lk_nil["lk_nil"]
  n_PegHs_LabelsBridge_lk_cons["lk_cons"]
  n_PegHs_LabelsBridge_RulesCorr_names["RulesCorr.names"]
  n_PegHs_LabelsBridge_eAbs_inj["eAbs_inj"]
  n_PegHs_LabelsBridge_insertOnKey_map["insertOnKey_map"]
  n_PegHs_LabelsBridge_decForest_map["decForest_map"]
  n_PegHs_LabelsBridge_drop_match["drop_match"]
  n_PegHs_LabelsBridge_directItems_e["directItems_e"]
  n_PegHs_LabelsBridge_callerPairs_e["callerPairs_e"]
  n_PegHs_LabelsBridge_readsAny_e["readsAny_e"]
  n_PegHs_LabelsBridge_findWithDefault_fromList["findWithDefault_fromList"]
  n_PegHs_LabelsBridge_takeWhile_ne["takeWhile_ne"]
  n_PegHs_LabelsBridge_substExpr_ev["substExpr_ev"]
  n_PegHs_LabelsBridge_substAlts_ev["substAlts_ev"]
  n_PegHs_LabelsBridge_substList_ev["substList_ev"]
  n_propext -.-> n_PegHs_LabelsBridge_Eventually_and
  n_Quot_sound -.-> n_PegHs_LabelsBridge_Eventually_and
  n_propext -.-> n_PegHs_LabelsBridge_Eventually_pred
  n_Quot_sound -.-> n_PegHs_LabelsBridge_Eventually_pred
  n_propext -.-> n_PegHs_LabelsBridge_eList_map
  n_Quot_sound -.-> n_PegHs_LabelsBridge_eList_map
  n_propext -.-> n_PegHs_LabelsBridge_show_nat
  n_Classical_choice -.-> n_PegHs_LabelsBridge_show_nat
  n_Quot_sound -.-> n_PegHs_LabelsBridge_show_nat
  n_propext -.-> n_PegHs_LabelsBridge_cp_inj
  n_propext -.-> n_PegHs_LabelsBridge_insertOn_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_insertOn_e
  n_propext -.-> n_PegHs_LabelsBridge_uncons_toList
  n_Classical_choice -.-> n_PegHs_LabelsBridge_uncons_toList
  n_Quot_sound -.-> n_PegHs_LabelsBridge_uncons_toList
  n_propext -.-> n_PegHs_LabelsBridge_plainExpr_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_plainExpr_e
  n_propext -.-> n_PegHs_LabelsBridge_plainAlts_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_plainAlts_e
  n_propext -.-> n_PegHs_LabelsBridge_plainItems_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_plainItems_e
  n_propext -.-> n_PegHs_LabelsBridge_plainList_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_plainList_e
  n_propext -.-> n_PegHs_LabelsBridge_eLoc_inj
  n_propext -.-> n_PegHs_LabelsBridge_structEq_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_structEq_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_structEq_e
  n_propext -.-> n_PegHs_LabelsBridge_itemsEq_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_itemsEq_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_itemsEq_e
  n_propext -.-> n_PegHs_LabelsBridge_altsEq_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_altsEq_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_altsEq_e
  n_propext -.-> n_PegHs_LabelsBridge_listEq_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_listEq_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_listEq_e
  n_propext -.-> n_PegHs_LabelsBridge_itemsCodes_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_itemsCodes_e
  n_propext -.-> n_PegHs_LabelsBridge_altsCodes_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_altsCodes_e
  n_propext -.-> n_PegHs_LabelsBridge_listCodes_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_listCodes_e
  n_propext -.-> n_PegHs_LabelsBridge_mentions_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_mentions_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_mentions_e
  n_propext -.-> n_PegHs_LabelsBridge_altsMention_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_altsMention_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_altsMention_e
  n_propext -.-> n_PegHs_LabelsBridge_listMention_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_listMention_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_listMention_e
  n_propext -.-> n_PegHs_LabelsBridge_unlabelAlts_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_unlabelAlts_e
  n_propext -.-> n_PegHs_LabelsBridge_unlabelList_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_unlabelList_e
  n_propext -.-> n_PegHs_LabelsBridge_nullableItems_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_nullableItems_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_nullableItems_e
  n_propext -.-> n_PegHs_LabelsBridge_leftCallsCalls_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_leftCallsCalls_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_leftCallsCalls_e
  n_propext -.-> n_PegHs_LabelsBridge_leftCallsAlts_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_leftCallsAlts_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_leftCallsAlts_e
  n_propext -.-> n_PegHs_LabelsBridge_itemSites_part
  n_Quot_sound -.-> n_PegHs_LabelsBridge_itemSites_part
  n_propext -.-> n_PegHs_LabelsBridge_exprSites_ev
  n_Quot_sound -.-> n_PegHs_LabelsBridge_exprSites_ev
  n_propext -.-> n_PegHs_LabelsBridge_itemsSites_ev
  n_Quot_sound -.-> n_PegHs_LabelsBridge_itemsSites_ev
  n_propext -.-> n_PegHs_LabelsBridge_hsSet_member_eq
  n_Quot_sound -.-> n_PegHs_LabelsBridge_hsSet_member_eq
  n_propext -.-> n_PegHs_LabelsBridge_hsSet_member_singleton
  n_propext -.-> n_PegHs_LabelsBridge_lk_nil
  n_Classical_choice -.-> n_PegHs_LabelsBridge_lk_nil
  n_Quot_sound -.-> n_PegHs_LabelsBridge_lk_nil
  n_propext -.-> n_PegHs_LabelsBridge_lk_cons
  n_Classical_choice -.-> n_PegHs_LabelsBridge_lk_cons
  n_Quot_sound -.-> n_PegHs_LabelsBridge_lk_cons
  n_propext -.-> n_PegHs_LabelsBridge_RulesCorr_names
  n_Quot_sound -.-> n_PegHs_LabelsBridge_RulesCorr_names
  n_propext -.-> n_PegHs_LabelsBridge_eAbs_inj
  n_propext -.-> n_PegHs_LabelsBridge_insertOnKey_map
  n_Quot_sound -.-> n_PegHs_LabelsBridge_insertOnKey_map
  n_propext -.-> n_PegHs_LabelsBridge_decForest_map
  n_propext -.-> n_PegHs_LabelsBridge_drop_match
  n_propext -.-> n_PegHs_LabelsBridge_directItems_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_directItems_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_directItems_e
  n_propext -.-> n_PegHs_LabelsBridge_callerPairs_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_callerPairs_e
  n_propext -.-> n_PegHs_LabelsBridge_readsAny_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_readsAny_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_readsAny_e
  n_propext -.-> n_PegHs_LabelsBridge_findWithDefault_fromList
  n_Classical_choice -.-> n_PegHs_LabelsBridge_findWithDefault_fromList
  n_Quot_sound -.-> n_PegHs_LabelsBridge_findWithDefault_fromList
  n_propext -.-> n_PegHs_LabelsBridge_takeWhile_ne
  n_propext -.-> n_PegHs_LabelsBridge_substExpr_ev
  n_Classical_choice -.-> n_PegHs_LabelsBridge_substExpr_ev
  n_Quot_sound -.-> n_PegHs_LabelsBridge_substExpr_ev
  n_propext -.-> n_PegHs_LabelsBridge_substAlts_ev
  n_Classical_choice -.-> n_PegHs_LabelsBridge_substAlts_ev
  n_Quot_sound -.-> n_PegHs_LabelsBridge_substAlts_ev
  n_propext -.-> n_PegHs_LabelsBridge_substList_ev
  n_Classical_choice -.-> n_PegHs_LabelsBridge_substList_ev
  n_Quot_sound -.-> n_PegHs_LabelsBridge_substList_ev
```

### `LabelsBridgeSim`

- ファイル: `verification/LabelsBridgeSim.lean`
- 定理: 33 個（結論 6 個、補題 27 個）

目的: ラベルの検査の模擬（`knownStrings`、`simExpr` など）と後の選択肢の比較（`compareWith`、`laterCheck`）について、翻訳とモデルの一致を示す（ファイルの頭の注釈）。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.LabelsBridge.sequenceLiterals_e` | 未確認。命題: `∀ (is : List PegHs.LabelCheck.Item), LabelsTranslated.knownStrings.sequenceLiterals_827 (PegHs.LabelsBridge.eItems is) = PegHs.LabelCheck.sequenceLiterals is` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 26 |
| `PegHs.LabelsBridge.literals_e` | 未確認。命題: `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.knownStrings.literals_820 tc (PegHs.LabelsBridge.eExpr e) = PegHs.LabelCheck.literals mc e` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 39 |
| `PegHs.LabelsBridge.eSim_inj` | 未確認。命題: `∀ {a b : PegHs.LabelCheck.Sim}, PegHs.LabelsBridge.eSim a = PegHs.LabelsBridge.eSim b → a = b` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 120 |
| `PegHs.LabelsBridge.simExpr_ev` | 未確認。命題: `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {E : Nat}, PegHs.LabelsBridge.CtxCorr tc mc → (∀ (f : Nat), E ≤ f → ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ (d : Nat) (t : List Char) (e : PegHs.LabelCheck.Expr), PegHs.LabelsBridge.Eventually fun f => LabelsTranslated.simExpr f tc (↑d) (String.ofList t) (PegHs.LabelsBridge.eExpr e) = List.map PegHs.LabelsBridge.eSim (PegHs.LabelCheck.simExpr mc d t e)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 273 |
| `PegHs.LabelsBridge.choice_ev` | 未確認。命題: `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {E : Nat}, PegHs.LabelsBridge.CtxCorr tc mc → (∀ (f : Nat), E ≤ f → ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ (d : Nat) (t : List Char) (alts : List (List PegHs.LabelCheck.Item)), PegHs.LabelsBridge.Eventually fun f => LabelsTranslated.simExpr.choice_895 f tc (String.ofList t) (↑d) (PegHs.LabelsBridge.eAlts alts) = List.map PegHs.LabelsBridge.eSim (PegHs.LabelCheck.choice mc d t alts)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 447 |
| `PegHs.LabelsBridge.star_ev` | 未確認。命題: `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {E : Nat}, PegHs.LabelsBridge.CtxCorr tc mc → (∀ (f : Nat), E ≤ f → ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ (d : Nat) (x : PegHs.LabelCheck.Expr) (t : List Char), PegHs.LabelsBridge.Eventually fun f => LabelsTranslated.simExpr.star_902 f tc (↑d) (PegHs.LabelsBridge.eExpr x) (String.ofList t) = List.map PegHs.LabelsBridge.eSim (PegHs.LabelCheck.star mc d x t)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 471 |

#### 補題

| 補題 | 命題 | 使われる先 | 行 |
| --- | --- | --- | --- |
| `PegHs.LabelsBridge.literalsOnly_e` | `∀ (e : PegHs.LabelCheck.Expr), LabelsTranslated.knownStrings.literalsOnly_828 (PegHs.LabelsBridge.eExpr e) = PegHs.LabelCheck.literalsOnly e` | `sequenceLiterals_e` | 19 |
| `PegHs.LabelsBridge.sequence_eq` | `∀ (xs : List (List String)), HsList.sequence xs = PegHs.LabelCheck.sequenceL xs` | `sequenceLiterals_e` | 22 |
| `PegHs.LabelsBridge.knownGo_e` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (items : List PegHs.LabelCheck.Item), LabelsTranslated.knownStrings.go_816 tc (PegHs.LabelsBridge.eItems items) = List.map String.ofList (PegHs.LabelCheck.knownGo mc items)` | `knownStrings_e` | 85 |
| `PegHs.LabelsBridge.knownStrings_e` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (items : List PegHs.LabelCheck.Item), LabelsTranslated.knownStrings tc (PegHs.LabelsBridge.eItems items) = List.map String.ofList (PegHs.LabelCheck.knownStrings mc items)` | `knownFails_ev` | 108 |
| `PegHs.LabelsBridge.sim_beq_e` | `∀ (a b : PegHs.LabelCheck.Sim), (PegHs.LabelsBridge.eSim a == PegHs.LabelsBridge.eSim b) = decide (a = b)` | `notElemFail_e`、`simElem_e`、`sim_eq_fail` | 124 |
| `PegHs.LabelsBridge.simElem_e` | `∀ (r : PegHs.LabelCheck.Sim) (acc : List PegHs.LabelCheck.Sim), HsList.elem (PegHs.LabelsBridge.eSim r) (List.map PegHs.LabelsBridge.eSim acc) = acc.contains r` | `simFoldr_e` | 131 |
| `PegHs.LabelsBridge.simFoldr_e` | `∀ (rs : List PegHs.LabelCheck.Sim), HsList.foldr (fun r acc => if HsList.elem r acc = true then acc else r :: acc) [] (List.map PegHs.LabelsBridge.eSim rs) = List.map PegHs.LabelsBridge.eSim (List.foldr (fun r acc => if acc.contains r = true then acc else r :: acc) [] rs)` | `capSim_e` | 142 |
| `PegHs.LabelsBridge.capSim_e` | `∀ (rs : List PegHs.LabelCheck.Sim), LabelsTranslated.capSim (List.map PegHs.LabelsBridge.eSim rs) = List.map PegHs.LabelsBridge.eSim (PegHs.LabelCheck.capSim rs)` | `choice_ev`、`simExpr_ev`、`simSeq_ev`、`star_ev` | 152 |
| `PegHs.LabelsBridge.flatMap_congr_mem` | `∀ {α β : Type} {f g : α → List β} {l : List α}, (∀ (x : α), x ∈ l → f x = g x) → List.flatMap f l = List.flatMap g l` | `choice_ev`、`labelWarnings_translated`、`simExpr_ev`、`simSeq_ev`、`star_ev` | 163 |
| `PegHs.LabelsBridge.isOk_e` | `∀ (r : PegHs.LabelCheck.Sim), LabelsTranslated.simExpr.isOk_892 (PegHs.LabelsBridge.eSim r) = PegHs.LabelCheck.isOk r` | `allOk_e` | 169 |
| `PegHs.LabelsBridge.sim_eq_fail` | `∀ (r : PegHs.LabelCheck.Sim), HsBase.eq (PegHs.LabelsBridge.eSim r) LabelsTranslated.Sim.SFail = (r == PegHs.LabelCheck.Sim.fail)` | `allFail_e`、`sim_ne_fail` | 172 |
| `PegHs.LabelsBridge.sim_ne_fail` | `∀ (r : PegHs.LabelCheck.Sim), HsBase.ne (PegHs.LabelsBridge.eSim r) LabelsTranslated.Sim.SFail = (r != PegHs.LabelCheck.Sim.fail)` | `filterFail_e` | 177 |
| `PegHs.LabelsBridge.one_e` | `∀ (p : HsChar → Bool) (q : Char → Bool), (∀ (c : Char), p (HsChar.ofChar c) = q c) → ∀ (t : List Char), LabelsTranslated.simExpr.one_889 (String.ofList t) p = List.map PegHs.LabelsBridge.eSim (PegHs.LabelCheck.one q t)` | `choice_ev`、`simExpr_ev`、`simSeq_ev`、`star_ev` | 183 |
| `PegHs.LabelsBridge.allFail_e` | `∀ (rs : List PegHs.LabelCheck.Sim), HsList.all (fun r => HsBase.eq r LabelsTranslated.Sim.SFail) (List.map PegHs.LabelsBridge.eSim rs) = rs.all fun x => x == PegHs.LabelCheck.Sim.fail` | `choice_ev`、`knownFails_ev`、`simExpr_ev`、`simSeq_ev`、`star_ev` | 192 |
| `PegHs.LabelsBridge.allOk_e` | `∀ (rs : List PegHs.LabelCheck.Sim), HsList.all (fun r => LabelsTranslated.simExpr.isOk_892 r) (List.map PegHs.LabelsBridge.eSim rs) = rs.all PegHs.LabelCheck.isOk` | `choice_ev`、`simExpr_ev`、`simSeq_ev`、`star_ev` | 196 |
| `PegHs.LabelsBridge.notElemFail_e` | `∀ (rs : List PegHs.LabelCheck.Sim), HsList.notElem LabelsTranslated.Sim.SFail (List.map PegHs.LabelsBridge.eSim rs) = !rs.contains PegHs.LabelCheck.Sim.fail` | `choice_ev`、`simExpr_ev`、`simSeq_ev`、`star_ev` | 200 |
| `PegHs.LabelsBridge.filterFail_e` | `∀ (rs : List PegHs.LabelCheck.Sim), List.filter (fun r => HsBase.ne r LabelsTranslated.Sim.SFail) (List.map PegHs.LabelsBridge.eSim rs) = List.map PegHs.LabelsBridge.eSim (List.filter (fun x => x != PegHs.LabelCheck.Sim.fail) rs)` | `choice_ev`、`simExpr_ev`、`simSeq_ev`、`star_ev` | 211 |
| `PegHs.LabelsBridge.inClass_e` | `∀ (rs : List (PegHs.LabelCheck.HChar × PegHs.LabelCheck.HChar)) (c : Char), HsList.any (fun p => match p with \| (a, b) => HsBase.and (a.le (HsChar.ofChar c)) ((HsChar.ofChar c).le b)) (List.map PegHs.LabelsBridge.eCharPair rs) = PegHs.LabelCheck.inClass rs c` | `choice_ev`、`simExpr_ev`、`simSeq_ev`、`star_ev` | 219 |
| `PegHs.LabelsBridge.simLit_e` | `∀ (l : String) (t : List Char), (have n := HsInt.min (HsText.length l) (HsText.length (String.ofList t)); if HsText.null l = true then [LabelsTranslated.Sim.SOk (String.ofList t)] else if HsBase.ne (HsText.take n l) (HsText.take n (String.ofList t)) = true then [LabelsTranslated.Sim.SFail] else if HsInt.le (HsText.length l) (HsText.length (String.ofList t)) = true then [LabelsTranslated.Sim.SOk (HsText.drop (HsText.length l) (String.ofList t))] else [LabelsTranslated.Sim.SUnknown]) = List.map PegHs.LabelsBridge.eSim (have l' := l.toList; have n := min l'.length t.length; if l'.isEmpty = true then [PegHs.LabelCheck.Sim.ok t] else if (List.take n l' != List.take n t) = true then [PegHs.LabelCheck.Sim.fail] else if l'.length ≤ t.length then [PegHs.LabelCheck.Sim.ok (List.drop l'.length t)] else [PegHs.LabelCheck.Sim.unknown])` | `choice_ev`、`simExpr_ev`、`simSeq_ev`、`star_ev` | 226 |
| `PegHs.LabelsBridge.simSeq_ev` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {E : Nat}, PegHs.LabelsBridge.CtxCorr tc mc → (∀ (f : Nat), E ≤ f → ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ (d : Nat) (t : List Char) (is : List PegHs.LabelCheck.Item), PegHs.LabelsBridge.Eventually fun f => LabelsTranslated.simSeq f tc (↑d) (String.ofList t) (List.map LabelsTranslated.Item.itemExpr (PegHs.LabelsBridge.eItems is)) = List.map PegHs.LabelsBridge.eSim (PegHs.LabelCheck.simSeq mc d t is)` | `knownFails_ev` | 409 |
| `PegHs.LabelsBridge.all_congr_mem` | `∀ {α : Type} {f g : α → Bool} {l : List α}, (∀ (x : α), x ∈ l → f x = g x) → l.all f = l.all g` | `knownFails_ev` | 512 |
| `PegHs.LabelsBridge.expandDepth_e` | `LabelsTranslated.expandDepth = ↑PegHs.LabelCheck.expandDepth` | `knownFails_ev`、`laterCheck_ev` | 517 |
| `PegHs.LabelsBridge.knownFails_ev` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {E : Nat}, PegHs.LabelsBridge.CtxCorr tc mc → (∀ (f : Nat), E ≤ f → ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ (matched rest : List PegHs.LabelCheck.Item), PegHs.LabelsBridge.Eventually fun f => LabelsTranslated.knownFails f tc (PegHs.LabelsBridge.eItems matched) (PegHs.LabelsBridge.eItems rest) = PegHs.LabelCheck.knownFails mc matched rest` | `compareWith_ev` | 519 |
| `PegHs.LabelsBridge.andAlso_e` | `∀ (a b : PegHs.LabelCheck.Verdict), LabelsTranslated.andAlso (PegHs.LabelsBridge.eVerdict a) (PegHs.LabelsBridge.eVerdict b) = PegHs.LabelsBridge.eVerdict (PegHs.LabelCheck.andAlso a b)` | `foldrAndAlso_e` | 561 |
| `PegHs.LabelsBridge.foldrAndAlso_e` | `∀ (vs : List PegHs.LabelCheck.Verdict), HsList.foldr (fun a b => LabelsTranslated.andAlso a b) LabelsTranslated.Verdict.Safe (List.map PegHs.LabelsBridge.eVerdict vs) = PegHs.LabelsBridge.eVerdict (List.foldr PegHs.LabelCheck.andAlso PegHs.LabelCheck.Verdict.safe vs)` | `failedBody_corr`、`laterCheck_ev` | 564 |
| `PegHs.LabelsBridge.compareWith_ev` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {E : Nat}, PegHs.LabelsBridge.CtxCorr tc mc → (∀ (f : Nat), E ≤ f → ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ (matched : List PegHs.LabelCheck.Item) (k : PegHs.LabelCheck.CharSet) (a' : List PegHs.LabelCheck.Item), PegHs.LabelsBridge.Eventually fun f => ∀ (al : PegHs.LabelCheck.Loc), LabelsTranslated.failed.compareWith_541 f tc (PegHs.LabelsBridge.eItems matched) (PegHs.LabelsBridge.eCS k) (PegHs.LabelsBridge.eLoc al) (PegHs.LabelsBridge.eItems a') = PegHs.LabelsBridge.eVerdict (PegHs.LabelsBridge.mCompareWith mc matched k al a')` | `laterCheck_ev` | 573 |
| `PegHs.LabelsBridge.laterCheck_ev` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {E : Nat}, PegHs.LabelsBridge.CtxCorr tc mc → (∀ (f : Nat), E ≤ f → ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ (items : List PegHs.LabelCheck.Item) (j : Nat) (matched : List PegHs.LabelCheck.Item) (k : PegHs.LabelCheck.CharSet) (p : Nat × PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item), PegHs.LabelsBridge.Eventually fun f => LabelsTranslated.failed.laterCheck_538 f tc (PegHs.LabelsBridge.eItems items) (↑j) (PegHs.LabelsBridge.eItems matched) (PegHs.LabelsBridge.eCS k) (PegHs.LabelsBridge.eLoc p.snd.fst, PegHs.LabelsBridge.eItems p.snd.snd) = PegHs.LabelsBridge.eVerdict (PegHs.LabelsBridge.mLaterCheck mc items j matched k p)` | `failedBody_corr` | 585 |

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_LabelsBridge_literalsOnly_e["literalsOnly_e"]
  n_PegHs_LabelsBridge_sequence_eq["sequence_eq"]
  n_PegHs_LabelsBridge_sequenceLiterals_e["sequenceLiterals_e"]
  n_PegHs_LabelsBridge_literals_e["literals_e"]
  n_PegHs_LabelsBridge_knownGo_e["knownGo_e"]
  n_PegHs_LabelsBridge_knownStrings_e["knownStrings_e"]
  n_PegHs_LabelsBridge_eSim_inj["eSim_inj"]
  n_PegHs_LabelsBridge_sim_beq_e["sim_beq_e"]
  n_PegHs_LabelsBridge_simElem_e["simElem_e"]
  n_PegHs_LabelsBridge_simFoldr_e["simFoldr_e"]
  n_PegHs_LabelsBridge_capSim_e["capSim_e"]
  n_PegHs_LabelsBridge_flatMap_congr_mem["flatMap_congr_mem"]
  n_PegHs_LabelsBridge_isOk_e["isOk_e"]
  n_PegHs_LabelsBridge_sim_eq_fail["sim_eq_fail"]
  n_PegHs_LabelsBridge_sim_ne_fail["sim_ne_fail"]
  n_PegHs_LabelsBridge_one_e["one_e"]
  n_PegHs_LabelsBridge_allFail_e["allFail_e"]
  n_PegHs_LabelsBridge_allOk_e["allOk_e"]
  n_PegHs_LabelsBridge_notElemFail_e["notElemFail_e"]
  n_PegHs_LabelsBridge_filterFail_e["filterFail_e"]
  n_PegHs_LabelsBridge_inClass_e["inClass_e"]
  n_PegHs_LabelsBridge_simLit_e["simLit_e"]
  n_PegHs_LabelsBridge_simExpr_ev["simExpr_ev"]
  n_PegHs_LabelsBridge_simSeq_ev["simSeq_ev"]
  n_PegHs_LabelsBridge_choice_ev["choice_ev"]
  n_PegHs_LabelsBridge_star_ev["star_ev"]
  n_PegHs_LabelsBridge_all_congr_mem["all_congr_mem"]
  n_PegHs_LabelsBridge_expandDepth_e["expandDepth_e"]
  n_PegHs_LabelsBridge_knownFails_ev["knownFails_ev"]
  n_PegHs_LabelsBridge_andAlso_e["andAlso_e"]
  n_PegHs_LabelsBridge_foldrAndAlso_e["foldrAndAlso_e"]
  n_PegHs_LabelsBridge_compareWith_ev["compareWith_ev"]
  n_PegHs_LabelsBridge_laterCheck_ev["laterCheck_ev"]
  n_PegHs_LabelsBridge_literalsOnly_e --> n_PegHs_LabelsBridge_sequenceLiterals_e
  n_PegHs_LabelsBridge_sequence_eq --> n_PegHs_LabelsBridge_sequenceLiterals_e
  n_PegHs_LabelsBridge_knownGo_e --> n_PegHs_LabelsBridge_knownStrings_e
  n_PegHs_LabelsBridge_sim_beq_e --> n_PegHs_LabelsBridge_simElem_e
  n_PegHs_LabelsBridge_simElem_e --> n_PegHs_LabelsBridge_simFoldr_e
  n_PegHs_LabelsBridge_simFoldr_e --> n_PegHs_LabelsBridge_capSim_e
  n_PegHs_LabelsBridge_sim_beq_e --> n_PegHs_LabelsBridge_sim_eq_fail
  n_PegHs_LabelsBridge_sim_eq_fail --> n_PegHs_LabelsBridge_sim_ne_fail
  n_PegHs_LabelsBridge_sim_eq_fail --> n_PegHs_LabelsBridge_allFail_e
  n_PegHs_LabelsBridge_isOk_e --> n_PegHs_LabelsBridge_allOk_e
  n_PegHs_LabelsBridge_sim_beq_e --> n_PegHs_LabelsBridge_notElemFail_e
  n_PegHs_LabelsBridge_sim_ne_fail --> n_PegHs_LabelsBridge_filterFail_e
  n_PegHs_LabelsBridge_simLit_e --> n_PegHs_LabelsBridge_simExpr_ev
  n_PegHs_LabelsBridge_one_e --> n_PegHs_LabelsBridge_simExpr_ev
  n_PegHs_LabelsBridge_inClass_e --> n_PegHs_LabelsBridge_simExpr_ev
  n_PegHs_LabelsBridge_capSim_e --> n_PegHs_LabelsBridge_simExpr_ev
  n_PegHs_LabelsBridge_flatMap_congr_mem --> n_PegHs_LabelsBridge_simExpr_ev
  n_PegHs_LabelsBridge_allFail_e --> n_PegHs_LabelsBridge_simExpr_ev
  n_PegHs_LabelsBridge_allOk_e --> n_PegHs_LabelsBridge_simExpr_ev
  n_PegHs_LabelsBridge_notElemFail_e --> n_PegHs_LabelsBridge_simExpr_ev
  n_PegHs_LabelsBridge_filterFail_e --> n_PegHs_LabelsBridge_simExpr_ev
  n_PegHs_LabelsBridge_simLit_e --> n_PegHs_LabelsBridge_simSeq_ev
  n_PegHs_LabelsBridge_one_e --> n_PegHs_LabelsBridge_simSeq_ev
  n_PegHs_LabelsBridge_inClass_e --> n_PegHs_LabelsBridge_simSeq_ev
  n_PegHs_LabelsBridge_capSim_e --> n_PegHs_LabelsBridge_simSeq_ev
  n_PegHs_LabelsBridge_flatMap_congr_mem --> n_PegHs_LabelsBridge_simSeq_ev
  n_PegHs_LabelsBridge_allFail_e --> n_PegHs_LabelsBridge_simSeq_ev
  n_PegHs_LabelsBridge_allOk_e --> n_PegHs_LabelsBridge_simSeq_ev
  n_PegHs_LabelsBridge_notElemFail_e --> n_PegHs_LabelsBridge_simSeq_ev
  n_PegHs_LabelsBridge_filterFail_e --> n_PegHs_LabelsBridge_simSeq_ev
  n_PegHs_LabelsBridge_simLit_e --> n_PegHs_LabelsBridge_choice_ev
  n_PegHs_LabelsBridge_one_e --> n_PegHs_LabelsBridge_choice_ev
  n_PegHs_LabelsBridge_inClass_e --> n_PegHs_LabelsBridge_choice_ev
  n_PegHs_LabelsBridge_capSim_e --> n_PegHs_LabelsBridge_choice_ev
  n_PegHs_LabelsBridge_flatMap_congr_mem --> n_PegHs_LabelsBridge_choice_ev
  n_PegHs_LabelsBridge_allFail_e --> n_PegHs_LabelsBridge_choice_ev
  n_PegHs_LabelsBridge_allOk_e --> n_PegHs_LabelsBridge_choice_ev
  n_PegHs_LabelsBridge_notElemFail_e --> n_PegHs_LabelsBridge_choice_ev
  n_PegHs_LabelsBridge_filterFail_e --> n_PegHs_LabelsBridge_choice_ev
  n_PegHs_LabelsBridge_simLit_e --> n_PegHs_LabelsBridge_star_ev
  n_PegHs_LabelsBridge_one_e --> n_PegHs_LabelsBridge_star_ev
  n_PegHs_LabelsBridge_inClass_e --> n_PegHs_LabelsBridge_star_ev
  n_PegHs_LabelsBridge_capSim_e --> n_PegHs_LabelsBridge_star_ev
  n_PegHs_LabelsBridge_flatMap_congr_mem --> n_PegHs_LabelsBridge_star_ev
  n_PegHs_LabelsBridge_allFail_e --> n_PegHs_LabelsBridge_star_ev
  n_PegHs_LabelsBridge_allOk_e --> n_PegHs_LabelsBridge_star_ev
  n_PegHs_LabelsBridge_notElemFail_e --> n_PegHs_LabelsBridge_star_ev
  n_PegHs_LabelsBridge_filterFail_e --> n_PegHs_LabelsBridge_star_ev
  n_PegHs_LabelsBridge_simSeq_ev --> n_PegHs_LabelsBridge_knownFails_ev
  n_PegHs_LabelsBridge_all_congr_mem --> n_PegHs_LabelsBridge_knownFails_ev
  n_PegHs_LabelsBridge_expandDepth_e --> n_PegHs_LabelsBridge_knownFails_ev
  n_PegHs_LabelsBridge_allFail_e --> n_PegHs_LabelsBridge_knownFails_ev
  n_PegHs_LabelsBridge_knownStrings_e --> n_PegHs_LabelsBridge_knownFails_ev
  n_PegHs_LabelsBridge_andAlso_e --> n_PegHs_LabelsBridge_foldrAndAlso_e
  n_PegHs_LabelsBridge_knownFails_ev --> n_PegHs_LabelsBridge_compareWith_ev
  n_PegHs_LabelsBridge_compareWith_ev --> n_PegHs_LabelsBridge_laterCheck_ev
  n_PegHs_LabelsBridge_expandDepth_e --> n_PegHs_LabelsBridge_laterCheck_ev
  n_PegHs_LabelsBridge_foldrAndAlso_e --> n_PegHs_LabelsBridge_laterCheck_ev
  n_propext -.-> n_PegHs_LabelsBridge_literalsOnly_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_literalsOnly_e
  n_propext -.-> n_PegHs_LabelsBridge_sequence_eq
  n_Quot_sound -.-> n_PegHs_LabelsBridge_sequence_eq
  n_propext -.-> n_PegHs_LabelsBridge_literals_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_literals_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_literals_e
  n_propext -.-> n_PegHs_LabelsBridge_knownGo_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_knownGo_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_knownGo_e
  n_propext -.-> n_PegHs_LabelsBridge_eSim_inj
  n_Classical_choice -.-> n_PegHs_LabelsBridge_eSim_inj
  n_Quot_sound -.-> n_PegHs_LabelsBridge_eSim_inj
  n_propext -.-> n_PegHs_LabelsBridge_sim_beq_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_sim_beq_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_sim_beq_e
  n_propext -.-> n_PegHs_LabelsBridge_flatMap_congr_mem
  n_propext -.-> n_PegHs_LabelsBridge_isOk_e
  n_propext -.-> n_PegHs_LabelsBridge_one_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_one_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_one_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_allOk_e
  n_propext -.-> n_PegHs_LabelsBridge_inClass_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_inClass_e
  n_propext -.-> n_PegHs_LabelsBridge_simLit_e
  n_Classical_choice -.-> n_PegHs_LabelsBridge_simLit_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_simLit_e
  n_propext -.-> n_PegHs_LabelsBridge_all_congr_mem
  n_propext -.-> n_PegHs_LabelsBridge_andAlso_e
```

### `LabelsBridgeCheck`

- ファイル: `verification/LabelsBridgeCheck.lean`
- 定理: 53 個（結論 7 個、補題 46 個）

目的: 訪問済みの集合を通る再帰（`failed`、`succeeded` など）と、翻訳した `labelWarnings` がモデルの警告を埋め込んだものに等しいこと（`labelWarnings_translated`）を示す（ファイルの頭の注釈）。root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) の I4 を含む。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.LabelsBridge.run_pure` | 未確認。命題: `∀ {σ α : Type} [inst : Inhabited σ] [inst_1 : Inhabited α] (v : α) (s : σ), (LabelsTranslated.instApplicative_pure_State v).runState s = (v, s)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 138 |
| `PegHs.LabelsBridge.run_allOf_nil` | 未確認。命題: `∀ (s : HsSet PegHs.LabelsBridge.TKey), (LabelsTranslated.allOf []).runState s = (LabelsTranslated.Verdict.Safe, s)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 175 |
| `PegHs.LabelsBridge.siteRule_e` | 未確認。命題: `∀ (s : PegHs.LabelCheck.Site), LabelsTranslated.siteRule (PegHs.LabelsBridge.eSite s) = s.rule` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 295 |
| `PegHs.LabelsBridge.siteFrames_e` | 未確認。命題: `∀ (s : PegHs.LabelCheck.Site), LabelsTranslated.siteFrames (PegHs.LabelsBridge.eSite s) = List.map PegHs.LabelsBridge.eFrame s.frames` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 296 |
| `PegHs.LabelsBridge.step_corr` | 未確認。命題: `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {E : Nat}, mc.keyOf = PegHs.LabelsBridge.tKeyOf → PegHs.LabelsBridge.CtxCorr tc mc → (∀ (f : Nat), E ≤ f → ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ {R : PegHs.LabelCheck.Rec}, PegHs.LabelsBridge.RecCorr tc mc R → PegHs.LabelsBridge.RecCorr tc mc (PegHs.LabelCheck.step mc R)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 816 |
| `PegHs.LabelsBridge.adr0138_i4_label_warnings_parts_match` | **root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) I4.** The message of each warning of the model is, part by part, the message of the translated `labelWarnings`: a `words` is a `Words` with the same text and a `place` is a `Place` at the same position, at every fuel from some bound on.（出どころ: 定理の直前の docstring） | root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) の不変条件 I4 を示す。 | 1066 |
| `PegHs.LabelsBridge.matchesEmpty_translated` | The translated `matchesEmpty` is `nullableExpr` of the model with the model's nullable rules.（出どころ: 定理の直前の docstring） | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 1075 |

#### 補題

| 補題 | 命題 | 使われる先 | 行 |
| --- | --- | --- | --- |
| `LabelsTranslated.failed_succ` | `∀ (fuel : Nat) (ctx : LabelsTranslated.Ctx) (rule : String) (fs : List LabelsTranslated.Frame) (pre0 : List LabelsTranslated.Item) (lifts : Int) (k0 : LabelsTranslated.CharSet), LabelsTranslated.failed (fuel + 1) ctx rule fs (pre0, lifts) k0 = match if HsInt.gt (HsList.length pre0) LabelsTranslated.maxPrefix = true then ([], LabelsTranslated.beforeItems ctx pre0 k0) else (pre0, k0) with \| (pre, k) => LabelsTranslated.visit rule fs LabelsTranslated.Mode.Failed (pre, lifts) k (LabelsTranslated.tFailedBody fuel ctx rule fs pre lifts k)` | `step_corr` | 65 |
| `LabelsTranslated.succeeded_succ` | `∀ (fuel : Nat) (ctx : LabelsTranslated.Ctx) (rule : String) (fs : List LabelsTranslated.Frame) (k : LabelsTranslated.CharSet), LabelsTranslated.succeeded (fuel + 1) ctx rule fs k = LabelsTranslated.visit rule fs LabelsTranslated.Mode.Succeeded ([], 0) k (LabelsTranslated.tSucceededBody fuel ctx rule fs k)` | `step_corr` | 73 |
| `PegHs.LabelsBridge.mode_beq_e` | `∀ (a b : PegHs.LabelCheck.Mode), (PegHs.LabelsBridge.eMode a == PegHs.LabelsBridge.eMode b) = decide (a = b)` | `key_beq_e` | 94 |
| `PegHs.LabelsBridge.key_beq_e` | `∀ (a b : PegHs.LabelCheck.Key), (PegHs.LabelsBridge.eKey a == PegHs.LabelsBridge.eKey b) = decide (a = b)` | `vrel_insert` | 97 |
| `PegHs.LabelsBridge.member_e` | `∀ {VT : HsSet PegHs.LabelsBridge.TKey} {V : PegHs.LabelCheck.Visited}, PegHs.LabelsBridge.VRel VT V → ∀ (key : PegHs.LabelCheck.Key), HsSet.member (PegHs.LabelsBridge.eKey key) VT = List.contains V key` | `mcorr_visit` | 114 |
| `PegHs.LabelsBridge.vrel_insert` | `∀ {VT : HsSet PegHs.LabelsBridge.TKey} {V : PegHs.LabelCheck.Visited}, PegHs.LabelsBridge.VRel VT V → ∀ (key : PegHs.LabelCheck.Key), PegHs.LabelsBridge.VRel (HsSet.insert (PegHs.LabelsBridge.eKey key) VT) (key :: V)` | `mcorr_visit` | 117 |
| `PegHs.LabelsBridge.run_bind` | `∀ {σ α β : Type} [inst : Inhabited σ] [inst_1 : Inhabited α] [inst_2 : Inhabited β] (m : LabelsTranslated.State σ α) (k : α → LabelsTranslated.State σ β) (s : σ), (LabelsTranslated.instMonad_gtgteq_State m k).runState s = (k (m.runState s).fst).runState (m.runState s).snd` | `run_allOf_cons`、`run_visit` | 141 |
| `PegHs.LabelsBridge.run_visit` | `∀ (rule : String) (fs : List LabelsTranslated.Frame) (mode : LabelsTranslated.Mode) (pre : List LabelsTranslated.Item) (lifts : Int) (k : LabelsTranslated.CharSet) (act : PegHs.LabelsBridge.TSt) (s : HsSet PegHs.LabelsBridge.TKey), (LabelsTranslated.visit rule fs mode (pre, lifts) k act).runState s = if HsSet.member (PegHs.LabelsBridge.tVisitKey rule fs mode pre lifts k) s = true then (LabelsTranslated.Verdict.Safe, s) else LabelsTranslated.State.runState act (HsSet.insert (PegHs.LabelsBridge.tVisitKey rule fs mode pre lifts k) s)` | `mcorr_visit` | 151 |
| `PegHs.LabelsBridge.run_allOf_cons` | `∀ (a : PegHs.LabelsBridge.TSt) (as : List PegHs.LabelsBridge.TSt) (s : HsSet PegHs.LabelsBridge.TKey), (LabelsTranslated.allOf (a :: as)).runState s = if HsBase.eq (LabelsTranslated.State.runState a s).fst LabelsTranslated.Verdict.Safe = true then (LabelsTranslated.allOf as).runState (LabelsTranslated.State.runState a s).snd else ((LabelsTranslated.State.runState a s).fst, (LabelsTranslated.State.runState a s).snd)` | `mcorr_allOf` | 168 |
| `PegHs.LabelsBridge.verdict_eq_safe` | `∀ (v : PegHs.LabelCheck.Verdict), HsBase.eq (PegHs.LabelsBridge.eVerdict v) LabelsTranslated.Verdict.Safe = decide (v = PegHs.LabelCheck.Verdict.safe)` | `mcorr_allOf` | 177 |
| `PegHs.LabelsBridge.mcorr_ret` | `∀ (v : PegHs.LabelCheck.Verdict), PegHs.LabelsBridge.MCorr (PegHs.LabelCheck.ret v) fun x => LabelsTranslated.instApplicative_pure_State (PegHs.LabelsBridge.eVerdict v)` | `again_corr`、`failedBody_corr`、`ruleFailed_corr`、`ruleSucceeded_corr`、`succeededBody_corr` | 187 |
| `PegHs.LabelsBridge.mcorr_congr` | `∀ {c : PegHs.LabelCheck.M} {t t' : Nat → PegHs.LabelsBridge.TSt}, PegHs.LabelsBridge.MCorr c t → ∀ (N : Nat), (∀ (n : Nat), N ≤ n → t' n = t n) → PegHs.LabelsBridge.MCorr c t'` | `again_corr`、`ended_corr`、`failedBody_corr`、`mcorr_of_eq`、`ruleFailed_corr`、`ruleSucceeded_corr`、`step_corr` | 193 |
| `PegHs.LabelsBridge.mcorr_pred` | `∀ {c : PegHs.LabelCheck.M} {t : Nat → PegHs.LabelsBridge.TSt}, PegHs.LabelsBridge.MCorr c t → PegHs.LabelsBridge.MCorr c fun n => t (n - 1)` | `again_corr`、`ended_corr`、`ruleFailed_corr`、`ruleSucceeded_corr`、`step_corr` | 201 |
| `PegHs.LabelsBridge.mcorr_allOf` | `∀ {cs : List PegHs.LabelCheck.M} {ts : List (Nat → PegHs.LabelsBridge.TSt)}, PegHs.LabelsBridge.MCorrList cs ts → PegHs.LabelsBridge.MCorr (PegHs.LabelCheck.allOf cs) fun n => LabelsTranslated.allOf (List.map (fun t => t n) ts)` | `ended_corr`、`failedBody_corr`、`ruleFailed_corr`、`ruleSucceeded_corr`、`succeededBody_corr` | 210 |
| `PegHs.LabelsBridge.mcorr_visit` | `∀ {ctx : PegHs.LabelCheck.Ctx}, ctx.keyOf = PegHs.LabelsBridge.tKeyOf → ∀ {c : PegHs.LabelCheck.M} {t : Nat → PegHs.LabelsBridge.TSt}, PegHs.LabelsBridge.MCorr c t → ∀ (rule : String) (fs : List PegHs.LabelCheck.Frame) (mode : PegHs.LabelCheck.Mode) (pre : List PegHs.LabelCheck.Item) (lifts : Nat) (k : PegHs.LabelCheck.CharSet), PegHs.LabelsBridge.MCorr (PegHs.LabelCheck.visit (rule, List.map PegHs.LabelCheck.frameKey fs, mode, k, ctx.keyOf lifts pre) c) fun n => LabelsTranslated.visit rule (List.map PegHs.LabelsBridge.eFrame fs) (PegHs.LabelsBridge.eMode mode) (PegHs.LabelsBridge.eItems pre, ↑lifts) (PegHs.LabelsBridge.eCS k) (t n)` | `step_corr` | 249 |
| `PegHs.LabelsBridge.mcorrList_map` | `∀ {α : Type} {f : α → PegHs.LabelCheck.M} {g : α → Nat → PegHs.LabelsBridge.TSt} (l : List α), (∀ (x : α), x ∈ l → PegHs.LabelsBridge.MCorr (f x) (g x)) → PegHs.LabelsBridge.MCorrList (List.map f l) (List.map g l)` | `ended_corr`、`ruleFailed_corr`、`ruleSucceeded_corr`、`succeededBody_corr` | 277 |
| `PegHs.LabelsBridge.mcorrList_append` | `∀ {cs : List PegHs.LabelCheck.M} {ts : List (Nat → PegHs.LabelsBridge.TSt)} {cs' : List PegHs.LabelCheck.M} {ts' : List (Nat → PegHs.LabelsBridge.TSt)}, PegHs.LabelsBridge.MCorrList cs ts → PegHs.LabelsBridge.MCorrList cs' ts' → PegHs.LabelsBridge.MCorrList (cs ++ cs') (ts ++ ts')` | `succeededBody_corr` | 282 |
| `PegHs.LabelsBridge.RecCorr.succeeded` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {R : PegHs.LabelCheck.Rec}, PegHs.LabelsBridge.RecCorr tc mc R → ∀ (rule : String) (fs : List PegHs.LabelCheck.Frame) (k : PegHs.LabelCheck.CharSet), PegHs.LabelsBridge.MCorr (R.succeeded rule fs k) fun n => LabelsTranslated.succeeded n tc rule (List.map PegHs.LabelsBridge.eFrame fs) (PegHs.LabelsBridge.eCS k)` | `again_corr`、`ended_corr`、`failedBody_corr`、`ruleSucceeded_corr`、`succeededBody_corr` | 295 |
| `PegHs.LabelsBridge.RecCorr.failed` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {R : PegHs.LabelCheck.Rec}, PegHs.LabelsBridge.RecCorr tc mc R → ∀ (rule : String) (fs : List PegHs.LabelCheck.Frame) (pre : List PegHs.LabelCheck.Item) (lifts : Nat) (k : PegHs.LabelCheck.CharSet), PegHs.LabelsBridge.MCorr (R.failed rule fs (pre, lifts) k) fun n => LabelsTranslated.failed n tc rule (List.map PegHs.LabelsBridge.eFrame fs) (PegHs.LabelsBridge.eItems pre, ↑lifts) (PegHs.LabelsBridge.eCS k)` | `failedBody_corr`、`ruleFailed_corr`、`succeededBody_corr`、`verdictOf_ev` | 295 |
| `PegHs.LabelsBridge.ruleFailed_corr` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ {R : PegHs.LabelCheck.Rec}, PegHs.LabelsBridge.RecCorr tc mc R → ∀ (rule : String) (pre : List PegHs.LabelCheck.Item) (lifts : Nat) (k : PegHs.LabelCheck.CharSet), PegHs.LabelsBridge.MCorr (PegHs.LabelCheck.ruleFailed mc R rule pre lifts k) fun n => LabelsTranslated.ruleFailed n tc rule (PegHs.LabelsBridge.eItems pre, ↑lifts) (PegHs.LabelsBridge.eCS k)` | `failedBody_corr` | 298 |
| `PegHs.LabelsBridge.ruleSucceeded_corr` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ {R : PegHs.LabelCheck.Rec}, PegHs.LabelsBridge.RecCorr tc mc R → ∀ (rule : String) (k : PegHs.LabelCheck.CharSet), PegHs.LabelsBridge.MCorr (PegHs.LabelCheck.ruleSucceeded mc R rule k) fun n => LabelsTranslated.ruleSucceeded n tc rule (PegHs.LabelsBridge.eCS k)` | `succeededBody_corr` | 335 |
| `PegHs.LabelsBridge.again_corr` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ {R : PegHs.LabelCheck.Rec}, PegHs.LabelsBridge.RecCorr tc mc R → ∀ (rule : String) (k : PegHs.LabelCheck.CharSet) (x : PegHs.LabelCheck.Expr) (l : PegHs.LabelCheck.Loc) (rest : List PegHs.LabelCheck.Frame), PegHs.LabelsBridge.MCorr (if (PegHs.LabelCheck.possible (PegHs.LabelCheck.exprAbs mc.pass x)).meets k = true then PegHs.LabelCheck.ret (PegHs.LabelCheck.Verdict.mayReject [PegHs.LabelCheck.MessagePart.words "the repetition at ", PegHs.LabelCheck.MessagePart.place l, PegHs.LabelCheck.MessagePart.words " can continue"]) else R.succeeded rule rest k) fun n => LabelsTranslated.succeeded.again_618 n tc rule (PegHs.LabelsBridge.eCS k) (PegHs.LabelsBridge.eExpr x) (PegHs.LabelsBridge.eLoc l) (List.map PegHs.LabelsBridge.eFrame rest)` | `succeededBody_corr` | 381 |
| `PegHs.LabelsBridge.growingSeeds_e` | `∀ (g : String → Int → Bool) (gm : String → Nat → Bool), (∀ (n : String) (i : Nat), g n ↑i = gm n i) → ∀ (rule : String) (as' : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)) (f : List LabelsTranslated.Frame → PegHs.LabelsBridge.TSt) (k0 : Nat) (rest : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)), HsList.concatMap (fun p => if g rule p.fst = true then [f [LabelsTranslated.Frame.FSeq p.snd.snd 0, LabelsTranslated.Frame.FAlts (PegHs.LabelsBridge.eGalts as') p.fst true]] else []) (HsList.zipFrom (↑k0) (PegHs.LabelsBridge.eGalts rest)) = List.map (fun p => f (List.map PegHs.LabelsBridge.eFrame [PegHs.LabelCheck.Frame.seq p.snd.snd 0, PegHs.LabelCheck.Frame.alts as' p.fst true])) (List.filter (fun p => gm rule p.fst) (PegHs.LabelCheck.indexed k0 rest))` | `ended_corr` | 405 |
| `PegHs.LabelsBridge.ended_corr` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ {R : PegHs.LabelCheck.Rec}, PegHs.LabelsBridge.RecCorr tc mc R → ∀ (rule : String) (as' : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)) (i : Nat) (body : Bool) (rest : List PegHs.LabelCheck.Frame) (k' : PegHs.LabelCheck.CharSet), PegHs.LabelsBridge.MCorr (if (body && mc.directLr.contains rule && mc.growing rule i) = true then PegHs.LabelCheck.allOf (R.succeeded rule [] k' :: List.map (fun p => R.succeeded rule [PegHs.LabelCheck.Frame.seq p.snd.snd 0, PegHs.LabelCheck.Frame.alts as' p.fst true] k') (List.filter (fun p => mc.growing rule p.fst) (PegHs.LabelCheck.indexed 0 as'))) else R.succeeded rule rest k') fun n => LabelsTranslated.succeeded.ended_593 n tc rule (PegHs.LabelsBridge.eFrame (PegHs.LabelCheck.Frame.alts as' i body)) (List.map PegHs.LabelsBridge.eFrame rest) (HsBase.and body (HsBase.and (HsSet.member rule tc.ctxDirectLr) (tc.ctxGrowing rule ↑i))) (PegHs.LabelsBridge.eCS k')` | `succeededBody_corr` | 421 |
| `PegHs.LabelsBridge.mcorr_of_eq` | `∀ {c : PegHs.LabelCheck.M} {t t' : Nat → PegHs.LabelsBridge.TSt}, PegHs.LabelsBridge.MCorr c t → (∀ (n : Nat), t' n = t n) → PegHs.LabelsBridge.MCorr c t'` | `failedBody_corr`、`succeededBody_corr` | 462 |
| `PegHs.LabelsBridge.laterList_e` | `∀ (g : String → Int → Bool) (gm : String → Nat → Bool), (∀ (n : String) (i : Nat), g n ↑i = gm n i) → ∀ (rule : String) (ga : Bool) (alts : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)) (i : Nat), HsList.concatMap (fun p => if HsBase.or (HsBase.not ga) (g rule p.fst) = true then [(p.snd.fst, p.snd.snd)] else []) (HsList.drop (HsInt.add (↑i) 1) (HsList.zipFrom 0 (PegHs.LabelsBridge.eGalts alts))) = List.map (fun p => (PegHs.LabelsBridge.eLoc p.snd.fst, PegHs.LabelsBridge.eItems p.snd.snd)) (List.filter (fun p => !ga \|\| gm rule p.fst) (List.drop (i + 1) (PegHs.LabelCheck.indexed 0 alts)))` | `failedBody_corr` | 465 |
| `PegHs.LabelsBridge.failedBody_seqAlts` | `∀ (ctx : PegHs.LabelCheck.Ctx) (R : PegHs.LabelCheck.Rec) (rule : String) (items : List PegHs.LabelCheck.Item) (j : Nat) (alts : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)) (i : Nat) (body : Bool) (rest : List PegHs.LabelCheck.Frame) (pre : List PegHs.LabelCheck.Item) (lifts : Nat) (k : PegHs.LabelCheck.CharSet), PegHs.LabelCheck.failedBody ctx R rule (PegHs.LabelCheck.Frame.seq items j :: PegHs.LabelCheck.Frame.alts alts i body :: rest) pre lifts k = if (body && ctx.otherLr.contains rule && ctx.growing rule i) = true then PegHs.LabelCheck.ret (PegHs.LabelCheck.Verdict.unchecked [PegHs.LabelCheck.MessagePart.words ("it is in a growing alternative of " ++ rule ++ ", which takes part in indirect or hidden left recursion")]) else match List.foldr PegHs.LabelCheck.andAlso PegHs.LabelCheck.Verdict.safe (List.map (PegHs.LabelsBridge.mLaterCheck ctx items j (List.take j items ++ pre) k) (List.filter (fun p => !(body && ctx.directLr.contains rule && ctx.growing rule i) \|\| ctx.growing rule p.fst) (List.drop (i + 1) (PegHs.LabelCheck.indexed 0 alts)))) with \| PegHs.LabelCheck.Verdict.safe => if (body && ctx.directLr.contains rule && ctx.growing rule i) = true then R.succeeded rule [] (PegHs.LabelCheck.beforeItems ctx (List.drop 1 (List.take j items ++ pre)) k) else R.failed rule rest (List.take j items ++ pre, lifts) k \| v => PegHs.LabelCheck.ret v` | `failedBody_corr` | 492 |
| `PegHs.LabelsBridge.failedBody_corr` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ {E : Nat}, (∀ (f : Nat), E ≤ f → ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ {R : PegHs.LabelCheck.Rec}, PegHs.LabelsBridge.RecCorr tc mc R → ∀ (rule : String) (fs : List PegHs.LabelCheck.Frame) (pre : List PegHs.LabelCheck.Item) (lifts : Nat) (k : PegHs.LabelCheck.CharSet), PegHs.LabelsBridge.MCorr (PegHs.LabelCheck.failedBody mc R rule fs pre lifts k) fun n => LabelsTranslated.tFailedBody n tc rule (List.map PegHs.LabelsBridge.eFrame fs) (PegHs.LabelsBridge.eItems pre) (↑lifts) (PegHs.LabelsBridge.eCS k)` | `step_corr` | 507 |
| `PegHs.LabelsBridge.succeededBody_seqAlts` | `∀ (ctx : PegHs.LabelCheck.Ctx) (R : PegHs.LabelCheck.Rec) (rule : String) (items : List PegHs.LabelCheck.Item) (j : Nat) (as' : List (PegHs.LabelCheck.Loc × List PegHs.LabelCheck.Item)) (i : Nat) (body : Bool) (rest : List PegHs.LabelCheck.Frame) (k : PegHs.LabelCheck.CharSet), PegHs.LabelCheck.succeededBody ctx R rule (PegHs.LabelCheck.Frame.seq items j :: PegHs.LabelCheck.Frame.alts as' i body :: rest) k = if (body && ctx.otherLr.contains rule && ctx.growing rule i) = true then PegHs.LabelCheck.ret (PegHs.LabelCheck.Verdict.unchecked [PegHs.LabelCheck.MessagePart.words ("it reaches a growing alternative of " ++ rule ++ ", which takes part in indirect or hidden left recursion")]) else match List.drop (j + 1) items with \| next :: tail => if (PegHs.LabelCheck.seqAbs ctx.pass (List.drop (j + 1) items)).consume.meets k = true then PegHs.LabelCheck.ret (PegHs.LabelCheck.Verdict.mayReject [PegHs.LabelCheck.MessagePart.words "the parse can continue at ", PegHs.LabelCheck.MessagePart.place (PegHs.LabelCheck.itemLoc next)]) else PegHs.LabelCheck.allOf ([R.failed rule (PegHs.LabelCheck.Frame.seq items (j + 1) :: PegHs.LabelCheck.Frame.alts as' i body :: rest) ([], 0) k] ++ List.map (fun m => R.failed rule (PegHs.LabelCheck.Frame.seq items m :: PegHs.LabelCheck.Frame.alts as' i body :: rest) ([], 0) PegHs.LabelCheck.everything) (List.range' (j + 2) (items.length - (j + 2))) ++ if (PegHs.LabelCheck.seqAbs ctx.pass (List.drop (j + 1) items)).empty.meets k = true then [PegHs.LabelsBridge.mEnded ctx R rule as' i body rest ((PegHs.LabelCheck.seqAbs ctx.pass (List.drop (j + 1) items)).empty.intersect k)] else []) \| [] => PegHs.LabelCheck.allOf (if (PegHs.LabelCheck.seqAbs ctx.pass (List.drop (j + 1) items)).empty.meets k = true then [PegHs.LabelsBridge.mEnded ctx R rule as' i body rest ((PegHs.LabelCheck.seqAbs ctx.pass (List.drop (j + 1) items)).empty.intersect k)] else [])` | `succeededBody_corr` | 637 |
| `PegHs.LabelsBridge.enumFromTo_e` | `∀ (a len : Nat), HsList.enumFromTo (↑a) (HsInt.sub (↑len) 1) = List.map (fun m => ↑m) (List.range' a (len - a))` | `succeededBody_corr` | 656 |
| `PegHs.LabelsBridge.succeededBody_corr` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ {R : PegHs.LabelCheck.Rec}, PegHs.LabelsBridge.RecCorr tc mc R → ∀ (rule : String) (fs : List PegHs.LabelCheck.Frame) (k : PegHs.LabelCheck.CharSet), PegHs.LabelsBridge.MCorr (PegHs.LabelCheck.succeededBody mc R rule fs k) fun n => LabelsTranslated.tSucceededBody n tc rule (List.map PegHs.LabelsBridge.eFrame fs) (PegHs.LabelsBridge.eCS k)` | `step_corr` | 665 |
| `PegHs.LabelsBridge.truncate_e` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (pre0 : List PegHs.LabelCheck.Item) (k0 : PegHs.LabelCheck.CharSet), (if HsInt.gt (HsList.length (PegHs.LabelsBridge.eItems pre0)) LabelsTranslated.maxPrefix = true then ([], LabelsTranslated.beforeItems tc (PegHs.LabelsBridge.eItems pre0) (PegHs.LabelsBridge.eCS k0)) else (PegHs.LabelsBridge.eItems pre0, PegHs.LabelsBridge.eCS k0)) = (PegHs.LabelsBridge.eItems (PegHs.LabelCheck.truncate mc pre0 k0).fst, PegHs.LabelsBridge.eCS (PegHs.LabelCheck.truncate mc pre0 k0).snd)` | `step_corr` | 805 |
| `PegHs.LabelsBridge.run_corr` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {E : Nat}, mc.keyOf = PegHs.LabelsBridge.tKeyOf → PegHs.LabelsBridge.CtxCorr tc mc → (∀ (f : Nat), E ≤ f → ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ (m : Nat), PegHs.LabelsBridge.RecCorr tc mc (PegHs.LabelCheck.run mc m)` | `verdictOf_ev` | 837 |
| `PegHs.LabelsBridge.startSet_e` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx}, PegHs.LabelsBridge.CtxCorr tc mc → ∀ (x : PegHs.LabelCheck.Expr), LabelsTranslated.minus LabelsTranslated.everything (LabelsTranslated.exprAbs tc.ctxPass (PegHs.LabelsBridge.eExpr x)).absSure = PegHs.LabelsBridge.eCS (PegHs.LabelCheck.startSet mc x)` | `verdictOf_ev` | 844 |
| `PegHs.LabelsBridge.vrel_empty` | `PegHs.LabelsBridge.VRel HsSet.empty []` | `verdictOf_ev` | 849 |
| `PegHs.LabelsBridge.verdictOf_ev` | `∀ {tc : LabelsTranslated.Ctx} {mc : PegHs.LabelCheck.Ctx} {E : Nat}, mc.keyOf = PegHs.LabelsBridge.tKeyOf → PegHs.LabelsBridge.CtxCorr tc mc → PegHs.LabelCheck.PassWF mc.pass → (∀ (f : Nat), E ≤ f → ∀ (name : String) (args : List (PegHs.LabelCheck.Loc × String)), LabelsTranslated.expandCall f tc name (List.map PegHs.LabelsBridge.eLocated args) = Option.map PegHs.LabelsBridge.eAlts (PegHs.LabelCheck.expandCall mc name args)) → ∀ (rule : String) (fs : List PegHs.LabelCheck.Frame) (x : PegHs.LabelCheck.Expr), PegHs.LabelsBridge.Eventually fun n => LabelsTranslated.verdictOf n tc rule (List.map PegHs.LabelsBridge.eFrame fs) (PegHs.LabelsBridge.eExpr x) = PegHs.LabelsBridge.eVerdict (PegHs.LabelCheck.verdictOf mc rule fs x)` | `labelWarnings_translated` | 852 |
| `PegHs.LabelsBridge.fixpointGo_stable` | `∀ (rules : List LabelsTranslated.Rule) (mk : HsMap String LabelsTranslated.Abs → LabelsTranslated.Pass) (b c : Nat) (env : HsMap String LabelsTranslated.Abs), 1001 - c ≤ b → ∀ (n m : Nat), b + 1 ≤ n → b + 1 ≤ m → LabelsTranslated.fixpoint.go_197 n rules mk env ↑c = LabelsTranslated.fixpoint.go_197 m rules mk env ↑c` | `fixpoint_stable` | 871 |
| `PegHs.LabelsBridge.fixpoint_stable` | `∀ (rules : List LabelsTranslated.Rule) (mk : HsMap String LabelsTranslated.Abs → LabelsTranslated.Pass) (n m : Nat), 1002 ≤ n → 1002 ≤ m → LabelsTranslated.fixpoint n rules mk = LabelsTranslated.fixpoint m rules mk` | `abstractions_stable` | 898 |
| `PegHs.LabelsBridge.abstractions_stable` | `∀ (rules : List LabelsTranslated.Rule) (n m : Nat), 1002 ≤ n → 1002 ≤ m → LabelsTranslated.abstractions n rules = LabelsTranslated.abstractions m rules` | `context_stable` | 904 |
| `PegHs.LabelsBridge.nullableGo_stable` | `∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → ∀ (b : Nat) (k : List String), PegHs.LabelCheck.Sub k (PegHs.LabelCheck.nullStep rulesM k) → ∀ (s : HsSet String), (List.filter (fun x => !k.contains x) (List.map (fun x => x.name) rulesM)).length ≤ b → PegHs.LabelsBridge.SetCorr s k → ∀ (n m : Nat), b + 1 ≤ n → b + 1 ≤ m → LabelsTranslated.nullableRules.go_945 n rulesT s = LabelsTranslated.nullableRules.go_945 m rulesT s` | `nullableRules_stable` | 918 |
| `PegHs.LabelsBridge.nullableRules_stable` | `∀ {rulesT : List LabelsTranslated.Rule} {rulesM : List PegHs.LabelCheck.Rule}, PegHs.LabelsBridge.RulesCorr rulesT rulesM → ∀ (n m : Nat), rulesM.length + 1 ≤ n → rulesM.length + 1 ≤ m → LabelsTranslated.nullableRules n rulesT = LabelsTranslated.nullableRules m rulesT` | `context_stable` | 951 |
| `PegHs.LabelsBridge.context_stable` | `∀ {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → ∃ N, ∀ (n m : Nat), N ≤ n → N ≤ m → LabelsTranslated.context n tg = LabelsTranslated.context m tg` | `labelWarnings_translated` | 960 |
| `PegHs.LabelsBridge.flatMap_toList` | `∀ {α β : Type} (o : α → Option β) (l : List α), List.flatMap (fun x => (o x).toList) l = List.filterMap o l` | `labelWarnings_translated` | 984 |
| `PegHs.LabelsBridge.notElem_e` | `∀ (name : String) (safe : List (PegHs.LabelCheck.Loc × String)), HsList.notElem name (List.map (fun x => x.snd) safe) = !(List.map (fun x => x.snd) safe).contains name` | `labelWarnings_translated` | 991 |
| `PegHs.LabelsBridge.safe_e` | `∀ {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → List.map LabelsTranslated.Located.unLoc tg.grammarSafe = List.map (fun x => x.snd) mg.safe` | `labelWarnings_translated` | 998 |
| `PegHs.LabelsBridge.labelWarnings_translated` | `∀ {tg : LabelsTranslated.Grammar} {mg : PegHs.LabelCheck.Grammar}, PegHs.LabelsBridge.GrammarCorr tg mg → PegHs.LabelsBridge.Eventually fun n => LabelsTranslated.labelWarnings n tg = List.map PegHs.LabelsBridge.eDiag (PegHs.LabelCheck.labelWarningsBy PegHs.LabelsBridge.tKeyOf mg)` | `adr0138_i4_label_warnings_parts_match` | 1009 |

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。
定理が 40 個を超えるので、結論の定理と公理だけを描く。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_LabelsBridge_run_pure["run_pure"]
  n_PegHs_LabelsBridge_run_allOf_nil["run_allOf_nil"]
  n_PegHs_LabelsBridge_siteRule_e["siteRule_e"]
  n_PegHs_LabelsBridge_siteFrames_e["siteFrames_e"]
  n_PegHs_LabelsBridge_step_corr["step_corr"]
  n_PegHs_LabelsBridge_adr0138_i4_label_warnings_parts_match["adr0138_i4_label_warnings_parts_match"]
  n_PegHs_LabelsBridge_matchesEmpty_translated["matchesEmpty_translated"]
  n_propext -.-> n_PegHs_LabelsBridge_run_allOf_nil
  n_Classical_choice -.-> n_PegHs_LabelsBridge_run_allOf_nil
  n_Quot_sound -.-> n_PegHs_LabelsBridge_run_allOf_nil
  n_propext -.-> n_PegHs_LabelsBridge_siteRule_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_siteRule_e
  n_propext -.-> n_PegHs_LabelsBridge_siteFrames_e
  n_Quot_sound -.-> n_PegHs_LabelsBridge_siteFrames_e
  n_propext -.-> n_PegHs_LabelsBridge_step_corr
  n_Classical_choice -.-> n_PegHs_LabelsBridge_step_corr
  n_Quot_sound -.-> n_PegHs_LabelsBridge_step_corr
  n_propext -.-> n_PegHs_LabelsBridge_adr0138_i4_label_warnings_parts_match
  n_Classical_choice -.-> n_PegHs_LabelsBridge_adr0138_i4_label_warnings_parts_match
  n_Quot_sound -.-> n_PegHs_LabelsBridge_adr0138_i4_label_warnings_parts_match
  n_propext -.-> n_PegHs_LabelsBridge_matchesEmpty_translated
  n_Classical_choice -.-> n_PegHs_LabelsBridge_matchesEmpty_translated
  n_Quot_sound -.-> n_PegHs_LabelsBridge_matchesEmpty_translated
```

### `TemplateSubstitutionBridge`

- ファイル: `verification/TemplateSubstitutionBridge.lean`
- 定理: 7 個（結論 3 個、補題 4 個）

目的: GHC の構文木から翻訳した実際の `substituteAlt` と、モデルの置換を結ぶ（verification/README.md）。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.TemplateSubstitutionBridge.root_adr0097_i2_alt_items_refine` | 未確認。命題: `∀ (sub : HsMap String (TemplatesTranslated.TemplateParam × TemplatesTranslated.Expr)) (a : TemplatesTranslated.Alt), PegHs.TemplateSubstitutionBridge.pItems (TemplatesTranslated.substituteAlt sub a).altItems = PegHs.TemplateSubstitution.substituteAlt (PegHs.TemplateSubstitutionBridge.pSub sub) (PegHs.TemplateSubstitutionBridge.pItems a.altItems)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 134 |
| `PegHs.TemplateSubstitutionBridge.root_adr0097_i2_item_fields_preserved` | 未確認。命題: `∀ (sub : HsMap String (TemplatesTranslated.TemplateParam × TemplatesTranslated.Expr)) (i : TemplatesTranslated.Item), (TemplatesTranslated.substituteAlt.item_303 sub i).itemLoc = i.itemLoc ∧ (TemplatesTranslated.substituteAlt.item_303 sub i).itemBind = i.itemBind` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 146 |
| `PegHs.TemplateSubstitutionBridge.root_adr0097_i2_alt_fields_preserved` | 未確認。命題: `∀ (sub : HsMap String (TemplatesTranslated.TemplateParam × TemplatesTranslated.Expr)) (a : TemplatesTranslated.Alt), (TemplatesTranslated.substituteAlt sub a).altLoc = a.altLoc ∧ (TemplatesTranslated.substituteAlt sub a).altAction = a.altAction ∧ (TemplatesTranslated.substituteAlt sub a).altConstructor = a.altConstructor` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 153 |

#### 補題

| 補題 | 命題 | 使われる先 | 行 |
| --- | --- | --- | --- |
| `PegHs.TemplateSubstitutionBridge.pItems_map` | `∀ (items : List TemplatesTranslated.Item), PegHs.TemplateSubstitutionBridge.pItems items = List.map (fun i => (i.itemBind, PegHs.TemplateSubstitutionBridge.pExpr i.itemExpr)) items` | `PegHs.TemplateBindingsProof.root_adr0097_i2_alt_code_refines`、`PegHs.TemplateBindingsProof.root_adr0097_i2_body_names_refine`、`PegHs.TemplateBindingsProof.root_adr0097_i2_expr_bindings_refine`、`PegHs.TemplateBindingsProof.root_adr0097_i2_expr_code_refines`、`PegHs.TemplateGuardProof.root_adr0097_i2_template_call_expr_refines`、`PegHs.TemplateGuardProof.root_adr0097_i2_template_call_rule_refines`、`PegHs.TemplateSizeProof.root_adr0097_i2_expr_size_refines`、`PegHs.TemplateSubstitutionBridge.root_adr0097_i2_alt_items_refine`、`PegHs.TemplateSubstitutionBridge.root_adr0097_i2_substitution_refines` | 50 |
| `PegHs.TemplateSubstitutionBridge.pAlts_map` | `∀ (alts : List (List TemplatesTranslated.Item)), PegHs.TemplateSubstitutionBridge.pAlts alts = List.map PegHs.TemplateSubstitutionBridge.pItems alts` | `PegHs.TemplateBindingsProof.root_adr0097_i2_expr_bindings_refine`、`PegHs.TemplateBindingsProof.root_adr0097_i2_expr_code_refines`、`PegHs.TemplateGuardProof.root_adr0097_i2_template_call_expr_refines`、`PegHs.TemplateSizeProof.root_adr0097_i2_expr_size_refines`、`PegHs.TemplateSubstitutionBridge.root_adr0097_i2_substitution_refines` | 56 |
| `PegHs.TemplateSubstitutionBridge.pArgs_map` | `∀ (args : List TemplatesTranslated.Expr), PegHs.TemplateSubstitutionBridge.pArgs args = List.map PegHs.TemplateSubstitutionBridge.pExpr args` | `PegHs.TemplateBindingsProof.root_adr0097_i2_expr_bindings_refine`、`PegHs.TemplateBindingsProof.root_adr0097_i2_expr_code_refines`、`PegHs.TemplateSizeProof.root_adr0097_i2_argument_size_refines`、`PegHs.TemplateSizeProof.root_adr0097_i2_expr_size_refines`、`PegHs.TemplateSubstitutionBridge.root_adr0097_i2_substitution_refines` | 61 |
| `PegHs.TemplateSubstitutionBridge.root_adr0097_i2_substitution_refines` | `∀ (e : TemplatesTranslated.Expr) (sub : HsMap String (TemplatesTranslated.TemplateParam × TemplatesTranslated.Expr)), PegHs.TemplateSubstitutionBridge.pExpr (TemplatesTranslated.substituteAlt.expr_304 sub e) = PegHs.TemplateSubstitution.substitute (PegHs.TemplateSubstitutionBridge.pSub sub) false (PegHs.TemplateSubstitutionBridge.pExpr e) ∧ PegHs.TemplateSubstitutionBridge.pExpr (TemplatesTranslated.substituteAlt.passed_319 sub e) = PegHs.TemplateSubstitution.substitute (PegHs.TemplateSubstitutionBridge.pSub sub) true (PegHs.TemplateSubstitutionBridge.pExpr e)` | `PegHs.TemplateSubstitutionBridge.root_adr0097_i2_alt_items_refine` | 66 |

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_TemplateSubstitutionBridge_pItems_map["PegHs.TemplateSubstitutionBridge.pItems_map"]
  n_PegHs_TemplateSubstitutionBridge_pAlts_map["PegHs.TemplateSubstitutionBridge.pAlts_map"]
  n_PegHs_TemplateSubstitutionBridge_pArgs_map["PegHs.TemplateSubstitutionBridge.pArgs_map"]
  n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_substitution_refines["PegHs.TemplateSubstitutionBridge.root_adr0097_i2_substitution_refines"]
  n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_alt_items_refine["PegHs.TemplateSubstitutionBridge.root_adr0097_i2_alt_items_refine"]
  n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_item_fields_preserved["PegHs.TemplateSubstitutionBridge.root_adr0097_i2_item_fields_preserved"]
  n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_alt_fields_preserved["PegHs.TemplateSubstitutionBridge.root_adr0097_i2_alt_fields_preserved"]
  n_PegHs_TemplateSubstitutionBridge_pAlts_map --> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_substitution_refines
  n_PegHs_TemplateSubstitutionBridge_pItems_map --> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_substitution_refines
  n_PegHs_TemplateSubstitutionBridge_pArgs_map --> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_substitution_refines
  n_PegHs_TemplateSubstitutionBridge_pItems_map --> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_alt_items_refine
  n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_substitution_refines --> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_alt_items_refine
  n_propext -.-> n_PegHs_TemplateSubstitutionBridge_pItems_map
  n_Quot_sound -.-> n_PegHs_TemplateSubstitutionBridge_pItems_map
  n_propext -.-> n_PegHs_TemplateSubstitutionBridge_pAlts_map
  n_Quot_sound -.-> n_PegHs_TemplateSubstitutionBridge_pAlts_map
  n_propext -.-> n_PegHs_TemplateSubstitutionBridge_pArgs_map
  n_Quot_sound -.-> n_PegHs_TemplateSubstitutionBridge_pArgs_map
  n_Classical_choice -.-> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_substitution_refines
  n_propext -.-> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_item_fields_preserved
  n_Classical_choice -.-> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_item_fields_preserved
  n_Quot_sound -.-> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_item_fields_preserved
  n_propext -.-> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_alt_fields_preserved
  n_Classical_choice -.-> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_alt_fields_preserved
  n_Quot_sound -.-> n_PegHs_TemplateSubstitutionBridge_root_adr0097_i2_alt_fields_preserved
```

### `TemplateIdentifiersProof`

- ファイル: `verification/TemplateIdentifiersProof.lean`
- 定理: 2 個（結論 2 個、補題 0 個）

目的: 型の識別子とその間の文字を分ける実際の `identifierSplit` の翻訳について、結果を連結すると元のテキストに戻ることを示す（verification/README.md）。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.TemplateIdentifiersProof.root_adr0097_i2_identifier_split_preserves_text` | 未確認。命題: `∀ (t : String), HsText.concat (TemplatesTranslated.identifierSplit t) = t` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 6 |
| `PegHs.TemplateIdentifiersProof.root_adr0097_i2_instance_type_fields` | 未確認。命題: `∀ (a b : TemplatesTranslated.Rule) (tys : List (Option String)), a.ruleType.unLoc = b.ruleType.unLoc → a.ruleTemplateParams = b.ruleTemplateParams → TemplatesTranslated.instanceType a tys = TemplatesTranslated.instanceType b tys` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 44 |

#### 補題

該当なし。

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_TemplateIdentifiersProof_root_adr0097_i2_identifier_split_preserves_text["PegHs.TemplateIdentifiersProof.root_adr0097_i2_identifier_split_preserves_text"]
  n_PegHs_TemplateIdentifiersProof_root_adr0097_i2_instance_type_fields["PegHs.TemplateIdentifiersProof.root_adr0097_i2_instance_type_fields"]
  n_propext -.-> n_PegHs_TemplateIdentifiersProof_root_adr0097_i2_identifier_split_preserves_text
  n_Classical_choice -.-> n_PegHs_TemplateIdentifiersProof_root_adr0097_i2_identifier_split_preserves_text
  n_Quot_sound -.-> n_PegHs_TemplateIdentifiersProof_root_adr0097_i2_identifier_split_preserves_text
  n_propext -.-> n_PegHs_TemplateIdentifiersProof_root_adr0097_i2_instance_type_fields
  n_Classical_choice -.-> n_PegHs_TemplateIdentifiersProof_root_adr0097_i2_instance_type_fields
  n_Quot_sound -.-> n_PegHs_TemplateIdentifiersProof_root_adr0097_i2_instance_type_fields
```

### `CodeLexerProof`

- ファイル: `verification/CodeLexerProof.lean`
- 定理: 6 個（結論 6 個、補題 0 個）

目的: 意味アクション中の変数名を拾う実際の `codeVariables` の補助関数について、返す残りのリストが元のリストより長くならないことを示す（verification/README.md）。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.CodeLexerProof.root_adr0097_i2_string_remainder` | 未確認。命題: `∀ {α : Type} [inst : Inhabited α] (s : List (α × HsChar)), (TemplatesTranslated.Peg_Grammar_codeVariables.string_420 s).length ≤ s.length` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 6 |
| `PegHs.CodeLexerProof.root_adr0097_i2_comment_remainder` | 未確認。命題: `∀ (depth : Int) (s : List (TemplatesTranslated.Loc × HsChar)), (TemplatesTranslated.Peg_Grammar_codeVariables.blockComment_433 depth s).length ≤ s.length` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 11 |
| `PegHs.CodeLexerProof.root_adr0097_i2_qualified_remainder` | 未確認。命題: `∀ {α : Type} [inst : Inhabited α] (s : List (α × HsChar)), (TemplatesTranslated.Peg_Grammar_codeVariables.qualified_440 s).length ≤ s.length` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 15 |
| `PegHs.CodeLexerProof.root_adr0097_i2_fields_remainder` | 未確認。命題: `∀ {α : Type} [inst : Inhabited α] (s : List (α × HsChar)), (TemplatesTranslated.Peg_Grammar_codeVariables.fields_449 s).length ≤ s.length` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 20 |
| `PegHs.CodeLexerProof.root_adr0097_i2_character_remainder` | 未確認。命題: `∀ {α : Type} [inst : Inhabited α] (s out : List (α × HsChar)), TemplatesTranslated.Peg_Grammar_codeVariables.charLiteral_428 s = some out → out.length ≤ s.length` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 25 |
| `PegHs.CodeLexerProof.root_adr0097_i2_identifier_consumes` | 未確認。命題: `∀ {α : Type} [inst : Inhabited α] (l : α) (c : HsChar) (rest : List (α × HsChar)), TemplatesTranslated.Peg_Grammar_codeVariables.isIdentStart_413 c = true → (TemplatesTranslated.Peg_Grammar_codeVariables.identifier_409 ((l, c) :: rest)).snd.length ≤ rest.length` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 30 |

#### 補題

該当なし。

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_CodeLexerProof_root_adr0097_i2_string_remainder["PegHs.CodeLexerProof.root_adr0097_i2_string_remainder"]
  n_PegHs_CodeLexerProof_root_adr0097_i2_comment_remainder["PegHs.CodeLexerProof.root_adr0097_i2_comment_remainder"]
  n_PegHs_CodeLexerProof_root_adr0097_i2_qualified_remainder["PegHs.CodeLexerProof.root_adr0097_i2_qualified_remainder"]
  n_PegHs_CodeLexerProof_root_adr0097_i2_fields_remainder["PegHs.CodeLexerProof.root_adr0097_i2_fields_remainder"]
  n_PegHs_CodeLexerProof_root_adr0097_i2_character_remainder["PegHs.CodeLexerProof.root_adr0097_i2_character_remainder"]
  n_PegHs_CodeLexerProof_root_adr0097_i2_identifier_consumes["PegHs.CodeLexerProof.root_adr0097_i2_identifier_consumes"]
  n_propext -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_string_remainder
  n_Quot_sound -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_string_remainder
  n_propext -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_comment_remainder
  n_Classical_choice -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_comment_remainder
  n_Quot_sound -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_comment_remainder
  n_propext -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_qualified_remainder
  n_Quot_sound -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_qualified_remainder
  n_propext -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_fields_remainder
  n_Quot_sound -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_fields_remainder
  n_propext -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_character_remainder
  n_Quot_sound -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_character_remainder
  n_propext -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_identifier_consumes
  n_Quot_sound -.-> n_PegHs_CodeLexerProof_root_adr0097_i2_identifier_consumes
```

### `TemplateBindingsProof`

- ファイル: `verification/TemplateBindingsProof.lean`
- 定理: 6 個（結論 1 個、補題 5 個）

目的: 実際の `itemBinds` と `exprBinds` が集める束縛名、および `exprCode` と `altCode` が集めるコードが、射影したモデルと一致することを示す（verification/README.md）。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.TemplateBindingsProof.root_adr0097_i2_body_names_refine` | 未確認。命題: `∀ (env : PegHs.TemplateExpansionWhole.Env), (∀ (code : String), env.idents code = TemplatesTranslated.haskellIdents code) → ∀ (r : TemplatesTranslated.Rule), List.map TemplatesTranslated.Param.paramName r.ruleParams ++ List.flatMap TemplatesTranslated.expandOnce.altNames_203 r.ruleAlts = PegHs.TemplateExpansionWhole.bodyNames env (PegHs.TemplateBindingsProof.pRule r)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 126 |

#### 補題

| 補題 | 命題 | 使われる先 | 行 |
| --- | --- | --- | --- |
| `PegHs.TemplateBindingsProof.flatMap_congr_mem` | `∀ {α β : Type} (xs : List α) (f g : α → List β), (∀ (x : α), x ∈ xs → f x = g x) → List.flatMap f xs = List.flatMap g xs` | `PegHs.TemplateBindingsProof.root_adr0097_i2_alt_code_refines`、`PegHs.TemplateBindingsProof.root_adr0097_i2_body_names_refine`、`PegHs.TemplateBindingsProof.root_adr0097_i2_expr_bindings_refine`、`PegHs.TemplateBindingsProof.root_adr0097_i2_expr_code_refines` | 7 |
| `PegHs.TemplateBindingsProof.root_adr0097_i2_expr_bindings_refine` | `∀ (e : TemplatesTranslated.Expr), TemplatesTranslated.expandOnce.exprBinds_205 e = PegHs.TemplateExpansionWhole.exprBinds (PegHs.TemplateSubstitutionBridge.pExpr e)` | `PegHs.TemplateBindingsProof.root_adr0097_i2_item_bindings_refine` | 17 |
| `PegHs.TemplateBindingsProof.root_adr0097_i2_item_bindings_refine` | `∀ (i : TemplatesTranslated.Item), TemplatesTranslated.expandOnce.itemBinds_204 i = i.itemBind.toList ++ PegHs.TemplateExpansionWhole.exprBinds (PegHs.TemplateSubstitutionBridge.pExpr i.itemExpr)` | `PegHs.TemplateBindingsProof.root_adr0097_i2_body_names_refine` | 57 |
| `PegHs.TemplateBindingsProof.root_adr0097_i2_expr_code_refines` | `∀ (e : TemplatesTranslated.Expr), TemplatesTranslated.exprCode e = PegHs.TemplateExpansionWhole.exprCode (PegHs.TemplateSubstitutionBridge.pExpr e)` | `PegHs.TemplateBindingsProof.root_adr0097_i2_alt_code_refines` | 63 |
| `PegHs.TemplateBindingsProof.root_adr0097_i2_alt_code_refines` | `∀ (a : TemplatesTranslated.Alt), TemplatesTranslated.altCode a = PegHs.TemplateExpansionWhole.altCode (PegHs.TemplateBindingsProof.pAlt a)` | `PegHs.TemplateBindingsProof.root_adr0097_i2_body_names_refine` | 116 |

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_TemplateBindingsProof_flatMap_congr_mem["PegHs.TemplateBindingsProof.flatMap_congr_mem"]
  n_PegHs_TemplateBindingsProof_root_adr0097_i2_expr_bindings_refine["PegHs.TemplateBindingsProof.root_adr0097_i2_expr_bindings_refine"]
  n_PegHs_TemplateBindingsProof_root_adr0097_i2_item_bindings_refine["PegHs.TemplateBindingsProof.root_adr0097_i2_item_bindings_refine"]
  n_PegHs_TemplateBindingsProof_root_adr0097_i2_expr_code_refines["PegHs.TemplateBindingsProof.root_adr0097_i2_expr_code_refines"]
  n_PegHs_TemplateBindingsProof_root_adr0097_i2_alt_code_refines["PegHs.TemplateBindingsProof.root_adr0097_i2_alt_code_refines"]
  n_PegHs_TemplateBindingsProof_root_adr0097_i2_body_names_refine["PegHs.TemplateBindingsProof.root_adr0097_i2_body_names_refine"]
  n_PegHs_TemplateBindingsProof_flatMap_congr_mem --> n_PegHs_TemplateBindingsProof_root_adr0097_i2_expr_bindings_refine
  n_PegHs_TemplateBindingsProof_root_adr0097_i2_expr_bindings_refine --> n_PegHs_TemplateBindingsProof_root_adr0097_i2_item_bindings_refine
  n_PegHs_TemplateBindingsProof_flatMap_congr_mem --> n_PegHs_TemplateBindingsProof_root_adr0097_i2_expr_code_refines
  n_PegHs_TemplateBindingsProof_flatMap_congr_mem --> n_PegHs_TemplateBindingsProof_root_adr0097_i2_alt_code_refines
  n_PegHs_TemplateBindingsProof_root_adr0097_i2_expr_code_refines --> n_PegHs_TemplateBindingsProof_root_adr0097_i2_alt_code_refines
  n_PegHs_TemplateBindingsProof_flatMap_congr_mem --> n_PegHs_TemplateBindingsProof_root_adr0097_i2_body_names_refine
  n_PegHs_TemplateBindingsProof_root_adr0097_i2_alt_code_refines --> n_PegHs_TemplateBindingsProof_root_adr0097_i2_body_names_refine
  n_PegHs_TemplateBindingsProof_root_adr0097_i2_item_bindings_refine --> n_PegHs_TemplateBindingsProof_root_adr0097_i2_body_names_refine
  n_propext -.-> n_PegHs_TemplateBindingsProof_flatMap_congr_mem
  n_Quot_sound -.-> n_PegHs_TemplateBindingsProof_root_adr0097_i2_expr_bindings_refine
  n_Quot_sound -.-> n_PegHs_TemplateBindingsProof_root_adr0097_i2_expr_code_refines
  n_Classical_choice -.-> n_PegHs_TemplateBindingsProof_root_adr0097_i2_body_names_refine
```

### `TemplateGuardProof`

- ファイル: `verification/TemplateGuardProof.lean`
- 定理: 8 個（結論 1 個、補題 7 個）

目的: 実際の `callsTemplate` の翻訳が、モデルのテンプレート呼び出しの判定と一致することを示す（verification/README.md）。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.TemplateGuardProof.root_adr0097_i2_plain_refines` | 未確認。命題: `∀ (fuel : Nat) (g : TemplatesTranslated.Grammar) (env : PegHs.TemplateExpansionWhole.Env) (classify : PegHs.TemplateExpansionWhole.Grammar → PegHs.TemplateExpansionWhole.Known), PegHs.TemplateExpansionWhole.plainGrammar (PegHs.TemplateGuardProof.pGrammar g) = true → TemplatesTranslated.expandTemplates fuel g = Except.ok g ∧ PegHs.TemplateExpansionWhole.ExpandTemplates env classify (PegHs.TemplateGuardProof.pGrammar g) (Except.ok (PegHs.TemplateGuardProof.pGrammar g))` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 99 |

#### 補題

| 補題 | 命題 | 使われる先 | 行 |
| --- | --- | --- | --- |
| `PegHs.TemplateGuardProof.any_congr_mem` | `∀ {α : Type} (xs : List α) (f g : α → Bool), (∀ (x : α), x ∈ xs → f x = g x) → xs.any f = xs.any g` | `PegHs.TemplateGuardProof.root_adr0097_i2_plain_guard_refines`、`PegHs.TemplateGuardProof.root_adr0097_i2_template_call_expr_refines`、`PegHs.TemplateGuardProof.root_adr0097_i2_template_call_rule_refines` | 20 |
| `PegHs.TemplateGuardProof.callsItems_any` | `∀ (items : List PegHs.TemplateExpansionWhole.Item), PegHs.TemplateExpansionWhole.callsTemplateItems items = items.any fun item => PegHs.TemplateExpansionWhole.callsTemplateExpr item.snd` | `PegHs.TemplateGuardProof.callsAlts_any`、`PegHs.TemplateGuardProof.root_adr0097_i2_template_call_rule_refines` | 30 |
| `PegHs.TemplateGuardProof.callsAlts_any` | `∀ (alts : List (List PegHs.TemplateExpansionWhole.Item)), PegHs.TemplateExpansionWhole.callsTemplateAlts alts = alts.any fun items => items.any fun item => PegHs.TemplateExpansionWhole.callsTemplateExpr item.snd` | `PegHs.TemplateGuardProof.root_adr0097_i2_template_call_expr_refines` | 36 |
| `PegHs.TemplateGuardProof.root_adr0097_i2_template_call_expr_refines` | `∀ (e : TemplatesTranslated.Expr), TemplatesTranslated.callsTemplate.expr_479 e = PegHs.TemplateExpansionWhole.callsTemplateExpr (PegHs.TemplateSubstitutionBridge.pExpr e)` | `PegHs.TemplateGuardProof.root_adr0097_i2_template_call_rule_refines` | 42 |
| `PegHs.TemplateGuardProof.root_adr0097_i2_template_call_rule_refines` | `∀ (r : TemplatesTranslated.Rule), TemplatesTranslated.callsTemplate r = PegHs.TemplateExpansionWhole.callsTemplate (PegHs.TemplateBindingsProof.pRule r)` | `PegHs.TemplateGuardProof.root_adr0097_i2_plain_guard_refines` | 67 |
| `PegHs.TemplateGuardProof.root_adr0097_i2_plain_guard_refines` | `∀ (g : TemplatesTranslated.Grammar), PegHs.TemplateGuardProof.sourcePlain g = PegHs.TemplateExpansionWhole.plainGrammar (PegHs.TemplateGuardProof.pGrammar g)` | `PegHs.TemplateGuardProof.root_adr0097_i2_plain_expansion` | 81 |
| `PegHs.TemplateGuardProof.root_adr0097_i2_plain_expansion` | `∀ (fuel : Nat) (g : TemplatesTranslated.Grammar), PegHs.TemplateExpansionWhole.plainGrammar (PegHs.TemplateGuardProof.pGrammar g) = true → TemplatesTranslated.expandTemplates fuel g = Except.ok g` | `PegHs.TemplateGuardProof.root_adr0097_i2_plain_refines` | 92 |

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_TemplateGuardProof_any_congr_mem["PegHs.TemplateGuardProof.any_congr_mem"]
  n_PegHs_TemplateGuardProof_callsItems_any["PegHs.TemplateGuardProof.callsItems_any"]
  n_PegHs_TemplateGuardProof_callsAlts_any["PegHs.TemplateGuardProof.callsAlts_any"]
  n_PegHs_TemplateGuardProof_root_adr0097_i2_template_call_expr_refines["PegHs.TemplateGuardProof.root_adr0097_i2_template_call_expr_refines"]
  n_PegHs_TemplateGuardProof_root_adr0097_i2_template_call_rule_refines["PegHs.TemplateGuardProof.root_adr0097_i2_template_call_rule_refines"]
  n_PegHs_TemplateGuardProof_root_adr0097_i2_plain_guard_refines["PegHs.TemplateGuardProof.root_adr0097_i2_plain_guard_refines"]
  n_PegHs_TemplateGuardProof_root_adr0097_i2_plain_expansion["PegHs.TemplateGuardProof.root_adr0097_i2_plain_expansion"]
  n_PegHs_TemplateGuardProof_root_adr0097_i2_plain_refines["PegHs.TemplateGuardProof.root_adr0097_i2_plain_refines"]
  n_PegHs_TemplateGuardProof_callsItems_any --> n_PegHs_TemplateGuardProof_callsAlts_any
  n_PegHs_TemplateGuardProof_callsAlts_any --> n_PegHs_TemplateGuardProof_root_adr0097_i2_template_call_expr_refines
  n_PegHs_TemplateGuardProof_any_congr_mem --> n_PegHs_TemplateGuardProof_root_adr0097_i2_template_call_expr_refines
  n_PegHs_TemplateGuardProof_callsItems_any --> n_PegHs_TemplateGuardProof_root_adr0097_i2_template_call_rule_refines
  n_PegHs_TemplateGuardProof_any_congr_mem --> n_PegHs_TemplateGuardProof_root_adr0097_i2_template_call_rule_refines
  n_PegHs_TemplateGuardProof_root_adr0097_i2_template_call_expr_refines --> n_PegHs_TemplateGuardProof_root_adr0097_i2_template_call_rule_refines
  n_PegHs_TemplateGuardProof_any_congr_mem --> n_PegHs_TemplateGuardProof_root_adr0097_i2_plain_guard_refines
  n_PegHs_TemplateGuardProof_root_adr0097_i2_template_call_rule_refines --> n_PegHs_TemplateGuardProof_root_adr0097_i2_plain_guard_refines
  n_PegHs_TemplateGuardProof_root_adr0097_i2_plain_guard_refines --> n_PegHs_TemplateGuardProof_root_adr0097_i2_plain_expansion
  n_PegHs_TemplateGuardProof_root_adr0097_i2_plain_expansion --> n_PegHs_TemplateGuardProof_root_adr0097_i2_plain_refines
  n_propext -.-> n_PegHs_TemplateGuardProof_any_congr_mem
  n_propext -.-> n_PegHs_TemplateGuardProof_callsItems_any
  n_Quot_sound -.-> n_PegHs_TemplateGuardProof_root_adr0097_i2_template_call_expr_refines
  n_Classical_choice -.-> n_PegHs_TemplateGuardProof_root_adr0097_i2_plain_expansion
```

### `TemplateSizeProof`

- ファイル: `verification/TemplateSizeProof.lean`
- 定理: 7 個（結論 2 個、補題 5 個）

目的: 実際の `exprSize` と引数列のサイズの合計が、射影したモデルのノード数と一致することを示す（verification/README.md）。展開の深さの診断は、root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) により `DiagnosticWith l [Words m]` で書く。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.TemplateSizeProof.root_adr0097_i2_rejected_step` | 未確認。命題: `∀ (fuel : Nat) (st : TemplatesTranslated.St) (pending : List PegHs.TemplateSizeProof.SourceJob) (templates : HsMap String TemplatesTranslated.Rule) (bodyNames : HsMap String (HsSet String)) (ruleTypes : HsMap String String) (usedNames : HsSet String) (name : String) (t : TemplatesTranslated.Rule) (args : List TemplatesTranslated.Expr) (captured : List (String × TemplatesTranslated.Located String)) (depth : Int) (l : TemplatesTranslated.Loc), 0 ≤ depth → PegHs.TemplateQueue.allowed depth.toNat (PegHs.TemplateSizeProof.sizeOfArguments args) = false → (TemplatesTranslated.expandOnce.drain_246 (fuel + 1) 64 10000 templates bodyNames ruleTypes usedNames).runExpandFn (PegHs.TemplateSizeProof.withPending st ((name, t, args, captured, depth, l) :: pending)) = (TemplatesTranslated.expandOnce.drain_246 fuel 64 10000 templates bodyNames ruleTypes usedNames).runExpandFn (PegHs.TemplateSizeProof.withPending (PegHs.TemplateSizeProof.rejectedState st t l) pending)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 87 |
| `PegHs.TemplateSizeProof.root_adr0097_i2_rejected_singleton_diagnostic` | 未確認。命題: `∀ (fuel : Nat) (st : TemplatesTranslated.St) (templates : HsMap String TemplatesTranslated.Rule) (bodyNames : HsMap String (HsSet String)) (ruleTypes : HsMap String String) (usedNames : HsSet String) (name : String) (t : TemplatesTranslated.Rule) (args : List TemplatesTranslated.Expr) (captured : List (String × TemplatesTranslated.Located String)) (depth : Int) (l : TemplatesTranslated.Loc), 0 ≤ depth → PegHs.TemplateQueue.allowed depth.toNat (PegHs.TemplateSizeProof.sizeOfArguments args) = false → have result := (TemplatesTranslated.expandOnce.drain_246 (fuel + 2) 64 10000 templates bodyNames ruleTypes usedNames).runExpandFn (PegHs.TemplateSizeProof.withPending st [(name, t, args, captured, depth, l)]); result.fst = [] ∧ result.snd.stErrors ≠ [] ∧ result.snd.stPending = []` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 131 |

#### 補題

| 補題 | 命題 | 使われる先 | 行 |
| --- | --- | --- | --- |
| `PegHs.TemplateSizeProof.sumInteger_map_nat` | `∀ {α : Type} (xs : List α) (f : α → Int) (g : α → Nat), (∀ (x : α), x ∈ xs → f x = ↑(g x)) → HsList.sumInteger (List.map f xs) = ↑(List.map g xs).sum` | `PegHs.TemplateSizeProof.root_adr0097_i2_argument_size_refines`、`PegHs.TemplateSizeProof.root_adr0097_i2_expr_size_refines` | 6 |
| `PegHs.TemplateSizeProof.root_adr0097_i2_expr_size_refines` | `∀ (e : TemplatesTranslated.Expr), TemplatesTranslated.exprSize e = ↑(PegHs.TemplateExpansionWhole.exprSize (PegHs.TemplateSubstitutionBridge.pExpr e))` | `PegHs.TemplateSizeProof.root_adr0097_i2_argument_size_refines` | 16 |
| `PegHs.TemplateSizeProof.root_adr0097_i2_argument_size_refines` | `∀ (args : List TemplatesTranslated.Expr), HsList.sumInteger (List.map TemplatesTranslated.exprSize args) = ↑(List.map PegHs.TemplateExpansionWhole.exprSize (PegHs.TemplateSubstitutionBridge.pArgs args)).sum` | `PegHs.TemplateSizeProof.root_adr0097_i2_limits_refine` | 53 |
| `PegHs.TemplateSizeProof.root_adr0097_i2_limits_refine` | `∀ (depth : Int), 0 ≤ depth → ∀ (args : List TemplatesTranslated.Expr), PegHs.TemplateSizeProof.rejected depth args = !PegHs.TemplateQueue.allowed depth.toNat (PegHs.TemplateSizeProof.sizeOfArguments args)` | `PegHs.TemplateSizeProof.root_adr0097_i2_rejected_singleton`、`PegHs.TemplateSizeProof.root_adr0097_i2_rejected_step` | 67 |
| `PegHs.TemplateSizeProof.root_adr0097_i2_rejected_singleton` | `∀ (fuel : Nat) (st : TemplatesTranslated.St) (templates : HsMap String TemplatesTranslated.Rule) (bodyNames : HsMap String (HsSet String)) (ruleTypes : HsMap String String) (usedNames : HsSet String) (name : String) (t : TemplatesTranslated.Rule) (args : List TemplatesTranslated.Expr) (captured : List (String × TemplatesTranslated.Located String)) (depth : Int) (l : TemplatesTranslated.Loc), 0 ≤ depth → PegHs.TemplateQueue.allowed depth.toNat (PegHs.TemplateSizeProof.sizeOfArguments args) = false → (TemplatesTranslated.expandOnce.drain_246 (fuel + 2) 64 10000 templates bodyNames ruleTypes usedNames).runExpandFn (PegHs.TemplateSizeProof.withPending st [(name, t, args, captured, depth, l)]) = ([], PegHs.TemplateSizeProof.rejectedState st t l)` | `PegHs.TemplateSizeProof.root_adr0097_i2_rejected_singleton_diagnostic` | 111 |

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_TemplateSizeProof_sumInteger_map_nat["PegHs.TemplateSizeProof.sumInteger_map_nat"]
  n_PegHs_TemplateSizeProof_root_adr0097_i2_expr_size_refines["PegHs.TemplateSizeProof.root_adr0097_i2_expr_size_refines"]
  n_PegHs_TemplateSizeProof_root_adr0097_i2_argument_size_refines["PegHs.TemplateSizeProof.root_adr0097_i2_argument_size_refines"]
  n_PegHs_TemplateSizeProof_root_adr0097_i2_limits_refine["PegHs.TemplateSizeProof.root_adr0097_i2_limits_refine"]
  n_PegHs_TemplateSizeProof_root_adr0097_i2_rejected_step["PegHs.TemplateSizeProof.root_adr0097_i2_rejected_step"]
  n_PegHs_TemplateSizeProof_root_adr0097_i2_rejected_singleton["PegHs.TemplateSizeProof.root_adr0097_i2_rejected_singleton"]
  n_PegHs_TemplateSizeProof_root_adr0097_i2_rejected_singleton_diagnostic["PegHs.TemplateSizeProof.root_adr0097_i2_rejected_singleton_diagnostic"]
  n_PegHs_TemplateSizeProof_sumInteger_map_nat --> n_PegHs_TemplateSizeProof_root_adr0097_i2_expr_size_refines
  n_PegHs_TemplateSizeProof_sumInteger_map_nat --> n_PegHs_TemplateSizeProof_root_adr0097_i2_argument_size_refines
  n_PegHs_TemplateSizeProof_root_adr0097_i2_expr_size_refines --> n_PegHs_TemplateSizeProof_root_adr0097_i2_argument_size_refines
  n_PegHs_TemplateSizeProof_root_adr0097_i2_argument_size_refines --> n_PegHs_TemplateSizeProof_root_adr0097_i2_limits_refine
  n_PegHs_TemplateSizeProof_root_adr0097_i2_limits_refine --> n_PegHs_TemplateSizeProof_root_adr0097_i2_rejected_step
  n_PegHs_TemplateSizeProof_root_adr0097_i2_limits_refine --> n_PegHs_TemplateSizeProof_root_adr0097_i2_rejected_singleton
  n_PegHs_TemplateSizeProof_root_adr0097_i2_rejected_singleton --> n_PegHs_TemplateSizeProof_root_adr0097_i2_rejected_singleton_diagnostic
  n_propext -.-> n_PegHs_TemplateSizeProof_sumInteger_map_nat
  n_Quot_sound -.-> n_PegHs_TemplateSizeProof_root_adr0097_i2_expr_size_refines
  n_Classical_choice -.-> n_PegHs_TemplateSizeProof_root_adr0097_i2_limits_refine
```

### `TemplatesTranslatedProof`

- ファイル: `verification/TemplatesTranslatedProof.lean`
- 定理: 28 個（結論 5 個、補題 23 個）

目的: テンプレートの展開の翻訳で、式と要素の展開と `drain` がカウンターの非負性を保つことを示す（verification/README.md）。

#### 結論の定理

| 定理 | 概要 | なぜ必要か | 行 |
| --- | --- | --- | --- |
| `PegHs.TemplatesTranslatedProof.option_safe` | 未確認。命題: `∀ {α β : Type} (value : Option α) (empty : TemplatesTranslated.Expand β) (present : α → TemplatesTranslated.Expand β), PegHs.TemplatesTranslatedProof.CountSafe empty → (∀ (x : α), PegHs.TemplatesTranslatedProof.CountSafe (present x)) → PegHs.TemplatesTranslatedProof.CountSafe (match value with \| none => empty \| some x => present x)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 94 |
| `PegHs.TemplatesTranslatedProof.expr_safe` | 未確認。命題: `∀ (fuel : Nat), PegHs.TemplatesTranslatedProof.ExprCountSafe fuel` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 216 |
| `PegHs.TemplatesTranslatedProof.rule_safe` | 未確認。命題: `∀ (fuel : Nat) (templates : HsMap String TemplatesTranslated.Rule) (bodyNames : HsMap String (HsSet String)) (ruleTypes : HsMap String String) (usedNames : HsSet String) (r : TemplatesTranslated.Rule), PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.expandOnce.expandRule_127 fuel templates bodyNames ruleTypes usedNames r)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 232 |
| `PegHs.TemplatesTranslatedProof.root_adr0097_i2_drain_count_nonnegative` | 未確認。命題: `∀ (fuel : Nat) (maxDepth maxSize : Int) (templates : HsMap String TemplatesTranslated.Rule) (bodyNames : HsMap String (HsSet String)) (ruleTypes : HsMap String String) (usedNames : HsSet String), PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.expandOnce.drain_246 fuel maxDepth maxSize templates bodyNames ruleTypes usedNames)` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 245 |
| `PegHs.TemplatesTranslatedProof.root_adr0097_i2_expand_templates_error_nonempty` | 未確認。命題: `∀ (fuel : Nat), 9 ≤ fuel → ∀ (g : TemplatesTranslated.Grammar) (diags : List TemplatesTranslated.Diagnostic), TemplatesTranslated.expandTemplates fuel g = Except.error diags → diags ≠ []` | このモジュールが示す結論である。範囲の中のほかの定理からは使われない。 | 360 |

#### 補題

| 補題 | 命題 | 使われる先 | 行 |
| --- | --- | --- | --- |
| `PegHs.TemplatesTranslatedProof.pure_safe` | `∀ {α : Type} [inst : Inhabited α] (value : α), PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.instApplicative_pure_Expand value)` | `PegHs.TemplatesTranslatedProof.alt_safe`、`PegHs.TemplatesTranslatedProof.argType_safe`、`PegHs.TemplatesTranslatedProof.captures_safe`、`PegHs.TemplatesTranslatedProof.root_adr0097_i2_drain_count_nonnegative`、`PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative`、`PegHs.TemplatesTranslatedProof.rule_safe`、`PegHs.TemplatesTranslatedProof.traverse_safe`、`PegHs.TemplatesTranslatedProof.traverse_unit_safe` | 10 |
| `PegHs.TemplatesTranslatedProof.gets_safe` | `∀ {α : Type} [inst : Inhabited α] (f : TemplatesTranslated.St → α), PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.gets' f)` | `PegHs.TemplatesTranslatedProof.argType_safe`、`PegHs.TemplatesTranslatedProof.root_adr0097_i2_drain_count_nonnegative` | 15 |
| `PegHs.TemplatesTranslatedProof.modify_safe` | `∀ (f : TemplatesTranslated.St → TemplatesTranslated.St), (∀ (st : TemplatesTranslated.St), 0 ≤ st.stCount → 0 ≤ (f st).stCount) → PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.modify' f)` | `PegHs.TemplatesTranslatedProof.root_adr0097_i2_drain_count_nonnegative` | 19 |
| `PegHs.TemplatesTranslatedProof.default_safe` | `∀ {α : Type} [inst : Inhabited α], PegHs.TemplatesTranslatedProof.CountSafe hsUndefined` | `PegHs.TemplatesTranslatedProof.root_adr0097_i2_drain_count_nonnegative`、`PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative` | 23 |
| `PegHs.TemplatesTranslatedProof.bind_safe` | `∀ {α β : Type} [inst : Inhabited α] [inst_1 : Inhabited β] (action : TemplatesTranslated.Expand α) (next : α → TemplatesTranslated.Expand β), PegHs.TemplatesTranslatedProof.CountSafe action → (∀ (value : α), PegHs.TemplatesTranslatedProof.CountSafe (next value)) → PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.instMonad_gtgteq_Expand action next)` | `PegHs.TemplatesTranslatedProof.alt_safe`、`PegHs.TemplatesTranslatedProof.argType_safe`、`PegHs.TemplatesTranslatedProof.captures_safe`、`PegHs.TemplatesTranslatedProof.root_adr0097_i2_drain_count_nonnegative`、`PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative`、`PegHs.TemplatesTranslatedProof.rule_safe`、`PegHs.TemplatesTranslatedProof.traverse_unit_safe` | 28 |
| `PegHs.TemplatesTranslatedProof.fmap_safe` | `∀ {α β : Type} [inst : Inhabited α] [inst_1 : Inhabited β] (f : α → β) (action : TemplatesTranslated.Expand α), PegHs.TemplatesTranslatedProof.CountSafe action → PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.instFunctor_fmap_Expand f action)` | `PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative`、`PegHs.TemplatesTranslatedProof.traverse_safe` | 38 |
| `PegHs.TemplatesTranslatedProof.ap_safe` | `∀ {α β : Type} [inst : Inhabited α] [inst_1 : Inhabited β] (functions : TemplatesTranslated.Expand (α → β)) (arguments : TemplatesTranslated.Expand α), PegHs.TemplatesTranslatedProof.CountSafe functions → PegHs.TemplatesTranslatedProof.CountSafe arguments → PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.instApplicative_ltstargt_Expand functions arguments)` | `PegHs.TemplatesTranslatedProof.traverse_safe` | 47 |
| `PegHs.TemplatesTranslatedProof.foldr_safe` | `∀ {α β : Type} (step : α → TemplatesTranslated.Expand β → TemplatesTranslated.Expand β) (last : TemplatesTranslated.Expand β), PegHs.TemplatesTranslatedProof.CountSafe last → (∀ (x : α) (rest : TemplatesTranslated.Expand β), PegHs.TemplatesTranslatedProof.CountSafe rest → PegHs.TemplatesTranslatedProof.CountSafe (step x rest)) → ∀ (xs : List α), PegHs.TemplatesTranslatedProof.CountSafe (List.foldr step last xs)` | `PegHs.TemplatesTranslatedProof.traverse_safe`、`PegHs.TemplatesTranslatedProof.traverse_unit_safe` | 59 |
| `PegHs.TemplatesTranslatedProof.addError_safe` | `∀ (d : TemplatesTranslated.Diagnostic), PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.addError d)` | `PegHs.TemplatesTranslatedProof.argType_safe`、`PegHs.TemplatesTranslatedProof.captures_safe`、`PegHs.TemplatesTranslatedProof.root_adr0097_i2_drain_count_nonnegative`、`PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative` | 66 |
| `PegHs.TemplatesTranslatedProof.traverse_safe` | `∀ {α β : Type} [inst : Inhabited β] (f : α → TemplatesTranslated.Expand β), (∀ (x : α), PegHs.TemplatesTranslatedProof.CountSafe (f x)) → ∀ (xs : List α), PegHs.TemplatesTranslatedProof.CountSafe (List.foldr (fun x rest => TemplatesTranslated.instApplicative_ltstargt_Expand (TemplatesTranslated.instFunctor_fmap_Expand List.cons (f x)) rest) (TemplatesTranslated.instApplicative_pure_Expand []) xs)` | `PegHs.TemplatesTranslatedProof.root_adr0097_i2_drain_count_nonnegative`、`PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative`、`PegHs.TemplatesTranslatedProof.rule_safe` | 70 |
| `PegHs.TemplatesTranslatedProof.traverse_unit_safe` | `∀ {α : Type} (f : α → TemplatesTranslated.Expand Unit), (∀ (x : α), PegHs.TemplatesTranslatedProof.CountSafe (f x)) → ∀ (xs : List α), PegHs.TemplatesTranslatedProof.CountSafe (List.foldr (fun x rest => TemplatesTranslated.instMonad_gtgteq_Expand (f x) fun x => rest) (TemplatesTranslated.instApplicative_pure_Expand ()) xs)` | `PegHs.TemplatesTranslatedProof.captures_safe` | 79 |
| `PegHs.TemplatesTranslatedProof.ite_safe` | `∀ {α : Type} (condition : Prop) [inst : Decidable condition] (yes no : TemplatesTranslated.Expand α), PegHs.TemplatesTranslatedProof.CountSafe yes → PegHs.TemplatesTranslatedProof.CountSafe no → PegHs.TemplatesTranslatedProof.CountSafe (if condition then yes else no)` | `PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative` | 87 |
| `PegHs.TemplatesTranslatedProof.root_adr0097_i2_instance_count_delta` | `∀ (fuel : Nat) (usedNames : HsSet String) (l : TemplatesTranslated.Loc) (depth : Int) (t : TemplatesTranslated.Rule) (args : List TemplatesTranslated.Expr) (tys : List (Option String)) (captured : List (String × TemplatesTranslated.Located String)) (st : TemplatesTranslated.St), have after := ((TemplatesTranslated.expandOnce.instanceOf_222 fuel usedNames l depth t args tys captured).runExpandFn st).snd; after.stCount = st.stCount ∨ after.stCount = st.stCount + 1` | `PegHs.TemplatesTranslatedProof.instanceOf_safe` | 102 |
| `PegHs.TemplatesTranslatedProof.instanceOf_safe` | `∀ (fuel : Nat) (usedNames : HsSet String) (l : TemplatesTranslated.Loc) (depth : Int) (t : TemplatesTranslated.Rule) (args : List TemplatesTranslated.Expr) (tys : List (Option String)) (captured : List (String × TemplatesTranslated.Located String)), PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.expandOnce.instanceOf_222 fuel usedNames l depth t args tys captured)` | `PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative` | 112 |
| `PegHs.TemplatesTranslatedProof.argType_safe` | `∀ (ruleTypes : HsMap String String) (l : TemplatesTranslated.Loc) (argument : TemplatesTranslated.TemplateParam × TemplatesTranslated.Expr), PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.expandOnce.argType_211 ruleTypes l argument)` | `PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative` | 126 |
| `PegHs.TemplatesTranslatedProof.captures_safe` | `∀ (bodyNames : HsMap String (HsSet String)) (l : TemplatesTranslated.Loc) (caller : TemplatesTranslated.Caller) (scope : HsSet String) (t : TemplatesTranslated.Rule) (args : List TemplatesTranslated.Expr), PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.expandOnce.captures_189 bodyNames l caller scope t args)` | `PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative` | 135 |
| `PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative` | `∀ (fuel : Nat), PegHs.TemplatesTranslatedProof.ExprCountSafe fuel ∧ PegHs.TemplatesTranslatedProof.ItemsCountSafe fuel` | `PegHs.TemplatesTranslatedProof.expr_safe`、`PegHs.TemplatesTranslatedProof.items_safe` | 164 |
| `PegHs.TemplatesTranslatedProof.items_safe` | `∀ (fuel : Nat), PegHs.TemplatesTranslatedProof.ItemsCountSafe fuel` | `PegHs.TemplatesTranslatedProof.alt_safe` | 219 |
| `PegHs.TemplatesTranslatedProof.alt_safe` | `∀ (fuel : Nat) (templates : HsMap String TemplatesTranslated.Rule) (bodyNames : HsMap String (HsSet String)) (ruleTypes : HsMap String String) (usedNames : HsSet String) (caller : TemplatesTranslated.Caller) (depth : Int) (scope : HsSet String) (a : TemplatesTranslated.Alt), PegHs.TemplatesTranslatedProof.CountSafe (TemplatesTranslated.expandOnce.expandAlt_134 fuel templates bodyNames ruleTypes usedNames caller depth scope a)` | `PegHs.TemplatesTranslatedProof.root_adr0097_i2_drain_count_nonnegative`、`PegHs.TemplatesTranslatedProof.rule_safe` | 222 |
| `_private.TemplatesTranslatedProof.0.PegHs.TemplatesTranslatedProof.eraseDups_nonempty` | `∀ {α : Type} [inst : BEq α] (xs : List α), xs ≠ [] → xs.eraseDups ≠ []` | `_private.TemplatesTranslatedProof.0.PegHs.TemplatesTranslatedProof.eraseDups_reverse_cons_ne_nil` | 286 |
| `_private.TemplatesTranslatedProof.0.PegHs.TemplatesTranslatedProof.eraseDups_reverse_cons_ne_nil` | `∀ {α : Type} [inst : BEq α] (head : α) (tail : List α), (head :: tail).reverse.eraseDups ≠ []` | `PegHs.TemplatesTranslatedProof.root_adr0097_i2_expand_once_error_nonempty` | 295 |
| `PegHs.TemplatesTranslatedProof.root_adr0097_i2_expand_once_error_nonempty` | `∀ (fuel : Nat) (known : HsMap String String) (g : TemplatesTranslated.Grammar) (diags : List TemplatesTranslated.Diagnostic), TemplatesTranslated.expandOnce fuel known g = Except.error diags → diags ≠ []` | `_private.TemplatesTranslatedProof.0.PegHs.TemplatesTranslatedProof.go_error_nonempty` | 302 |
| `_private.TemplatesTranslatedProof.0.PegHs.TemplatesTranslatedProof.go_error_nonempty` | `∀ (k fuel : Nat), k < fuel → ∀ (g : TemplatesTranslated.Grammar) (known : HsMap String String) (diags : List TemplatesTranslated.Diagnostic), TemplatesTranslated.expandTemplates.go_69 fuel g (↑k) known = Except.error diags → diags ≠ []` | `PegHs.TemplatesTranslatedProof.root_adr0097_i2_expand_templates_error_nonempty` | 320 |

#### 定理の図

点線は公理依存、実線は定理間の直接の参照である。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    n_Classical_choice["Classical.choice"]
    n_Quot_sound["Quot.sound"]
    n_propext["propext"]
  end
  n_PegHs_TemplatesTranslatedProof_pure_safe["PegHs.TemplatesTranslatedProof.pure_safe"]
  n_PegHs_TemplatesTranslatedProof_gets_safe["PegHs.TemplatesTranslatedProof.gets_safe"]
  n_PegHs_TemplatesTranslatedProof_modify_safe["PegHs.TemplatesTranslatedProof.modify_safe"]
  n_PegHs_TemplatesTranslatedProof_default_safe["PegHs.TemplatesTranslatedProof.default_safe"]
  n_PegHs_TemplatesTranslatedProof_bind_safe["PegHs.TemplatesTranslatedProof.bind_safe"]
  n_PegHs_TemplatesTranslatedProof_fmap_safe["PegHs.TemplatesTranslatedProof.fmap_safe"]
  n_PegHs_TemplatesTranslatedProof_ap_safe["PegHs.TemplatesTranslatedProof.ap_safe"]
  n_PegHs_TemplatesTranslatedProof_foldr_safe["PegHs.TemplatesTranslatedProof.foldr_safe"]
  n_PegHs_TemplatesTranslatedProof_addError_safe["PegHs.TemplatesTranslatedProof.addError_safe"]
  n_PegHs_TemplatesTranslatedProof_traverse_safe["PegHs.TemplatesTranslatedProof.traverse_safe"]
  n_PegHs_TemplatesTranslatedProof_traverse_unit_safe["PegHs.TemplatesTranslatedProof.traverse_unit_safe"]
  n_PegHs_TemplatesTranslatedProof_ite_safe["PegHs.TemplatesTranslatedProof.ite_safe"]
  n_PegHs_TemplatesTranslatedProof_option_safe["PegHs.TemplatesTranslatedProof.option_safe"]
  n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_instance_count_delta["PegHs.TemplatesTranslatedProof.root_adr0097_i2_instance_count_delta"]
  n_PegHs_TemplatesTranslatedProof_instanceOf_safe["PegHs.TemplatesTranslatedProof.instanceOf_safe"]
  n_PegHs_TemplatesTranslatedProof_argType_safe["PegHs.TemplatesTranslatedProof.argType_safe"]
  n_PegHs_TemplatesTranslatedProof_captures_safe["PegHs.TemplatesTranslatedProof.captures_safe"]
  n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative["PegHs.TemplatesTranslatedProof.root_adr0097_i2_expansion_count_nonnegative"]
  n_PegHs_TemplatesTranslatedProof_expr_safe["PegHs.TemplatesTranslatedProof.expr_safe"]
  n_PegHs_TemplatesTranslatedProof_items_safe["PegHs.TemplatesTranslatedProof.items_safe"]
  n_PegHs_TemplatesTranslatedProof_alt_safe["PegHs.TemplatesTranslatedProof.alt_safe"]
  n_PegHs_TemplatesTranslatedProof_rule_safe["PegHs.TemplatesTranslatedProof.rule_safe"]
  n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_drain_count_nonnegative["PegHs.TemplatesTranslatedProof.root_adr0097_i2_drain_count_nonnegative"]
  n__private_TemplatesTranslatedProof_0_PegHs_TemplatesTranslatedProof_eraseDups_nonempty["_private.TemplatesTranslatedProof.0.PegHs.TemplatesTranslatedProof.eraseDups_nonempty"]
  n__private_TemplatesTranslatedProof_0_PegHs_TemplatesTranslatedProof_eraseDups_reverse_cons_ne_nil["_private.TemplatesTranslatedProof.0.PegHs.TemplatesTranslatedProof.eraseDups_reverse_cons_ne_nil"]
  n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expand_once_error_nonempty["PegHs.TemplatesTranslatedProof.root_adr0097_i2_expand_once_error_nonempty"]
  n__private_TemplatesTranslatedProof_0_PegHs_TemplatesTranslatedProof_go_error_nonempty["_private.TemplatesTranslatedProof.0.PegHs.TemplatesTranslatedProof.go_error_nonempty"]
  n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expand_templates_error_nonempty["PegHs.TemplatesTranslatedProof.root_adr0097_i2_expand_templates_error_nonempty"]
  n_PegHs_TemplatesTranslatedProof_foldr_safe --> n_PegHs_TemplatesTranslatedProof_traverse_safe
  n_PegHs_TemplatesTranslatedProof_pure_safe --> n_PegHs_TemplatesTranslatedProof_traverse_safe
  n_PegHs_TemplatesTranslatedProof_ap_safe --> n_PegHs_TemplatesTranslatedProof_traverse_safe
  n_PegHs_TemplatesTranslatedProof_fmap_safe --> n_PegHs_TemplatesTranslatedProof_traverse_safe
  n_PegHs_TemplatesTranslatedProof_foldr_safe --> n_PegHs_TemplatesTranslatedProof_traverse_unit_safe
  n_PegHs_TemplatesTranslatedProof_pure_safe --> n_PegHs_TemplatesTranslatedProof_traverse_unit_safe
  n_PegHs_TemplatesTranslatedProof_bind_safe --> n_PegHs_TemplatesTranslatedProof_traverse_unit_safe
  n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_instance_count_delta --> n_PegHs_TemplatesTranslatedProof_instanceOf_safe
  n_PegHs_TemplatesTranslatedProof_pure_safe --> n_PegHs_TemplatesTranslatedProof_argType_safe
  n_PegHs_TemplatesTranslatedProof_bind_safe --> n_PegHs_TemplatesTranslatedProof_argType_safe
  n_PegHs_TemplatesTranslatedProof_addError_safe --> n_PegHs_TemplatesTranslatedProof_argType_safe
  n_PegHs_TemplatesTranslatedProof_gets_safe --> n_PegHs_TemplatesTranslatedProof_argType_safe
  n_PegHs_TemplatesTranslatedProof_bind_safe --> n_PegHs_TemplatesTranslatedProof_captures_safe
  n_PegHs_TemplatesTranslatedProof_traverse_unit_safe --> n_PegHs_TemplatesTranslatedProof_captures_safe
  n_PegHs_TemplatesTranslatedProof_addError_safe --> n_PegHs_TemplatesTranslatedProof_captures_safe
  n_PegHs_TemplatesTranslatedProof_pure_safe --> n_PegHs_TemplatesTranslatedProof_captures_safe
  n_PegHs_TemplatesTranslatedProof_default_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_pure_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_ite_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_bind_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_addError_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_fmap_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_traverse_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_captures_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_argType_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_instanceOf_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative --> n_PegHs_TemplatesTranslatedProof_expr_safe
  n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expansion_count_nonnegative --> n_PegHs_TemplatesTranslatedProof_items_safe
  n_PegHs_TemplatesTranslatedProof_bind_safe --> n_PegHs_TemplatesTranslatedProof_alt_safe
  n_PegHs_TemplatesTranslatedProof_items_safe --> n_PegHs_TemplatesTranslatedProof_alt_safe
  n_PegHs_TemplatesTranslatedProof_pure_safe --> n_PegHs_TemplatesTranslatedProof_alt_safe
  n_PegHs_TemplatesTranslatedProof_bind_safe --> n_PegHs_TemplatesTranslatedProof_rule_safe
  n_PegHs_TemplatesTranslatedProof_traverse_safe --> n_PegHs_TemplatesTranslatedProof_rule_safe
  n_PegHs_TemplatesTranslatedProof_alt_safe --> n_PegHs_TemplatesTranslatedProof_rule_safe
  n_PegHs_TemplatesTranslatedProof_pure_safe --> n_PegHs_TemplatesTranslatedProof_rule_safe
  n_PegHs_TemplatesTranslatedProof_default_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_drain_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_bind_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_drain_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_gets_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_drain_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_pure_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_drain_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_modify_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_drain_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_addError_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_drain_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_traverse_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_drain_count_nonnegative
  n_PegHs_TemplatesTranslatedProof_alt_safe --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_drain_count_nonnegative
  n__private_TemplatesTranslatedProof_0_PegHs_TemplatesTranslatedProof_eraseDups_nonempty --> n__private_TemplatesTranslatedProof_0_PegHs_TemplatesTranslatedProof_eraseDups_reverse_cons_ne_nil
  n__private_TemplatesTranslatedProof_0_PegHs_TemplatesTranslatedProof_eraseDups_reverse_cons_ne_nil --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expand_once_error_nonempty
  n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expand_once_error_nonempty --> n__private_TemplatesTranslatedProof_0_PegHs_TemplatesTranslatedProof_go_error_nonempty
  n__private_TemplatesTranslatedProof_0_PegHs_TemplatesTranslatedProof_go_error_nonempty --> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expand_templates_error_nonempty
  n_propext -.-> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_instance_count_delta
  n_Classical_choice -.-> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_instance_count_delta
  n_Quot_sound -.-> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_instance_count_delta
  n_propext -.-> n_PegHs_TemplatesTranslatedProof_argType_safe
  n_Classical_choice -.-> n_PegHs_TemplatesTranslatedProof_argType_safe
  n_Quot_sound -.-> n_PegHs_TemplatesTranslatedProof_argType_safe
  n_propext -.-> n_PegHs_TemplatesTranslatedProof_captures_safe
  n_Classical_choice -.-> n_PegHs_TemplatesTranslatedProof_captures_safe
  n_Quot_sound -.-> n_PegHs_TemplatesTranslatedProof_captures_safe
  n_propext -.-> n__private_TemplatesTranslatedProof_0_PegHs_TemplatesTranslatedProof_eraseDups_nonempty
  n_Quot_sound -.-> n__private_TemplatesTranslatedProof_0_PegHs_TemplatesTranslatedProof_eraseDups_nonempty
  n_Classical_choice -.-> n_PegHs_TemplatesTranslatedProof_root_adr0097_i2_expand_once_error_nonempty
```

## `sorry` の位置と感染

範囲の定理の公理の閉包に `sorryAx` は無い。
`rg -n '\b(sorry|admit|sorryAx)\b'` で範囲のファイルを探した結果は、下の「確かめたこと」に書く。

### 確かめたこと

- `rg -n '\b(sorry|admit|sorryAx)\b'` で範囲のファイルと、この変更で触ったほかの Lean のファイル（CheckBridge.lean、CheckBridgeGroups.lean、CheckTranslatedProof.lean）を探し、該当は 0 件だった。
- 範囲の宣言の公理の閉包を `Lean.collectAxioms` で取り出し、`propext`、`Quot.sound`、`Classical.choice` のほかの公理が無いことを確かめた。
- root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) の I4 と I5 の定理の公理の閉包は、どちらも `propext`、`Classical.choice`、`Quot.sound` である。

## 未確認の範囲

次のモジュールは、この変更で触ったもの（CheckBridge、CheckBridgeGroups、CheckTranslatedProof）とその間にあるもの（CheckBridgeValues、CheckBridgeFix）で、今のソースからは root [ADR 0138](adr/0138-keep-message-parts-in-the-lean-models.md) の範囲の外の理由でビルドできないので、この文書に載せていない。

| モジュール | ビルドできない理由 |
| --- | --- |
| CheckBridge、CheckBridgeValues、CheckBridgeFix、CheckBridgeGroups、CheckTranslatedProof | 今の `Check.hs` の翻訳が `ruleRepetitions`（root [ADR 0122](adr/0122-memoise-repetitions.md)）の `Data.Set.Internal.unions` と `[1 :: Int ..]` で止まる。`eGrammar` は root [ADR 0124](adr/0124-generate-highlighting-definitions.md) と [ADR 0129](adr/0129-selectively-disable-repetition-memoisation.md) で増えた `Grammar` の欄（`grammarNoMemoRepeats`、`grammarHighlights`）を持たない。`Check.hs` を d5bf7b4 の版に、`eGrammar` の二つの欄を空にした作業用の構成では、五つとも `sorry` なしでコンパイルできた。 |

## root [ADR 0140](adr/0140-follow-repetition-memoisation-and-highlights-in-the-models.md) の定理

この節は、root [ADR 0140](adr/0140-follow-repetition-memoisation-and-highlights-in-the-models.md) で足した定理と、命題か証明を変えた定理を載せる。
骨組みはメンテナーの承認を受け、そのあと `sorry` をすべて証明に置き換えた。
図の辺は、証明が使う定理と定義である。

- 範囲: TemplateExpansionWhole、ImportResolution、CheckGroupsModel、CheckGroupsTheorems、CheckBridge、CheckTranslatedProof、RenderExpression、PublicImportProof のうち、root [ADR 0140](adr/0140-follow-repetition-memoisation-and-highlights-in-the-models.md) で足した定義と定理と、命題か証明を変えた定理
- Lean のバージョン: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
- 更新した日付: 2026-12-15（証明を書いた後）

### 公理

新しい公理は置かない。
各モジュールを `lean` で検査し、定理の公理の閉包に `sorryAx` が無いことを確かめた。閉包は `propext`、`Quot.sound`、`Classical.choice` の部分集合である。

### 図

実線は、矢印の先の定理が元の定理か定義を使うことを表す。
点線は公理への依存を表す。
`sorry` に感染した定理は無い。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    propext["propext"]
    quot["Quot.sound"]
    choice["Classical.choice"]
  end

  subgraph TEW["TemplateExpansionWhole"]
    directiveErrors["def directiveErrors"]
    i1["adr0140_i1_template_nomemo_repeat"]
    i1row["adr0140_i1_template_row"]
  end
  directiveErrors --> i1
  directiveErrors --> i1row

  subgraph IR["ImportResolution"]
    missingHighlights["def missingHighlights"]
    merge["def merge"]
    resolve["def resolve"]
    resolveHighlight["def resolveHighlight"]
    scan["invariant2_duplicate_scan"]
    mergeOk["invariant2_merge_ok_iff"]
    resolveOk["invariant2_resolve_ok_iff"]
    errNonempty["invariant2_resolve_error_nonempty"]
    i2["adr0140_i2_resolve_highlight_ok_iff"]
    i2rows["adr0140_i2_highlight_from_library, _retained, _missing, adr0140_i2_errors_sorted"]
  end
  missingHighlights --> merge --> resolve --> resolveHighlight
    missNil["missingHighlights_nil"]
  missingHighlights --> missNil
  scan --> mergeOk
  missNil --> mergeOk
  scan --> resolveOk
  missNil --> resolveOk
  resolveOk --> i2
  resolveHighlight --> i2
  merge --> i2rows
  merge --> errNonempty
  propext -.-> scan

  subgraph CGM["CheckGroupsModel / CheckGroupsTheorems"]
    ruleRepetitions["def ruleRepetitions"]
    nomemoRepeatErrors["def nomemoRepeatErrors"]
    undefinedErrors["def undefinedErrors"]
    groupsLength["groups_length (16)"]
    nrNil["nomemoRepeatErrors_nil"]
    i5["adr0140_i5_nomemo_repeat_error_iff"]
    i5rep["adr0140_i5_reported"]
    i6["adr0140_i6_highlight_undefined"]
    i6imp["adr0140_i6_highlight_with_imports"]
    i56rows["adr0140_i5_undefined_rule, _no_repetition, _already_not_memoised, _accepted, adr0140_i6_undefined_highlight, _highlight_imported"]
  end
  ruleRepetitions --> nomemoRepeatErrors
  nomemoRepeatErrors --> nrNil
  lookupIdx["lookup_indexed_none, lookup_indexed_mem"]
  lookupIdx --> i5
  nomemoRepeatErrors --> i5
  nomemoRepeatErrors --> i5rep
  undefinedErrors --> i6
  undefinedErrors --> i6imp
  nomemoRepeatErrors --> i56rows
  undefinedErrors --> i56rows
  nomemoRepeatErrors --> groupsLength

  subgraph CTP["CheckBridge / CheckTranslatedProof"]
    eGrammar["def eGrammar (imports, noMemoRepeats, highlights)"]
    undefE["undefinedErrors_e"]
    repE["ruleRepetitions_e"]
    nrE["nomemoRepeatErrors_e"]
    errorsE["errors_e"]
    checkT["check_translated"]
    i4["adr0140_i4_check_with_directives"]
    i4row["adr0140_i4_row"]
  end
  eGrammar --> undefE
  repHelpers["names_e, codeNames_e, inExpr_e, scan_e, pre_e, alternative_e, memoised_e, excluded_e"]
  eGrammar --> repHelpers --> repE
  ruleRepetitions --> repE
  repE --> nrE
  nrErr["noMemoRepeatError_e, lookup_zipFrom_e"]
  repE --> nrErr --> nrE
  nomemoRepeatErrors --> nrE
  undefinedErrors --> undefE
  undefE --> errorsE
  nrE --> errorsE
  errorsE --> checkT --> i4
  checkT --> i4row

  subgraph RE["RenderExpression"]
    hsString["def hsString (showLitString)"]
    renderRepetition["def renderRepetition, renderSlot"]
    slot["invariant3_slot"]
    memo["invariant3_repetition_memoised"]
    counted["invariant3_repetition_counted"]
    i3["adr0140_i3_repetition"]
    i3rows["adr0140_i3_star_memoised, _star_counted, _plus_arguments, _escaped_name"]
  end
  hsString --> renderRepetition
  renderRepetition --> slot --> memo
  renderRepetition --> counted
  memo --> i3
  counted --> i3
  i3 --> i3rows

  subgraph PIP["PublicImportProof"]
    relocate["AssembleTranslated.relocateDiagnostic（翻訳）"]
    i7["adr0140_i7_in_file_relocates"]
    i7row["adr0140_i7_row"]
  end
  relocate --> i7 --> i7row
```

### 定理と命題

| 定理 | 場所 | 命題の要旨 | 役割 |
| --- | --- | --- | --- |
| `adr0140_i1_template_nomemo_repeat` | `verification/TemplateExpansionWhole.lean` | `%nomemo-repeat` に書いたテンプレートの名は、`directiveErrors` が `the template X cannot be named in %nomemo-repeat` を返す | I1 |
| `adr0140_i1_template_row` | 同上 | `T<x>` と `%nomemo-repeat T 1` の行 | 境界の表 |
| `invariant2_merge_ok_iff` | `verification/ImportResolution.lean` | `merge` の成功は、重複が無く、`highlights` の名がすべて規則にあることと同値 | I2 の補題（述べ直し） |
| `invariant2_resolve_ok_iff` | 同上 | `resolve` の成功の条件に、`highlights` の名がすべて取り込んだ後の規則にあることを足す | I2（述べ直し） |
| `adr0140_i2_resolve_highlight_ok_iff` | 同上 | `resolveHighlight` も同じ条件で成功し、`highlights` の名から届く規則を残す | I2 |
| `adr0140_i2_highlight_from_library` ほか 3 件 | 同上 | 境界の表の 4 行 | 境界の表 |
| `nomemoRepeatErrors_nil` | `verification/CheckGroupsTheorems.lean` | 群が空であることと、どの指令も `noMemoRepeatError` が `none` であることの同値 | 群の `*_nil` |
| `adr0140_i5_nomemo_repeat_error_iff` | 同上 | 指令が誤りになるのは、規則が無い、番号の繰り返しが無い、その繰り返しがもともとメモ化されない、のときに限る | I5 |
| `adr0140_i5_reported` | 同上 | 指令の誤りは、その位置で `nomemoRepeatErrors` に入る | I5 |
| `adr0140_i6_highlight_undefined` | 同上 | import の無い文法で、定義されていない `%highlight` の名は `undefinedErrors` に入る | I6 |
| `adr0140_i6_highlight_with_imports` | 同上 | import のある文法の `undefinedErrors` は `highlights` を読まない | I6 |
| `adr0140_i5_undefined_rule` ほか 5 件 | 同上 | 境界の表の 6 行 | 境界の表 |
| `undefinedErrors_e` | `verification/CheckTranslatedProof.lean` | 命題は変えない。埋め込みが `%highlight` を持つので、`%highlight` の名の列を足して証明し直した | I4 の補題 |
| `ruleRepetitions_e` | 同上 | 翻訳の `ruleRepetitions` はモデルの `ruleRepetitions` を埋め込んだもの | I4 の補題 |
| `nomemoRepeatErrors_e` | 同上 | 翻訳の `nomemoRepeatErrors` の群はモデルの群を埋め込んだもの。骨組みの前提（規則名が重ならないこと、燃料の下限）は証明に要らないので外した | I4 の補題（述べ直し） |
| `adr0140_i4_check_with_directives` | 同上 | `check_translated` を二つの指令を持つ文法について述べたもの。証明は `check_translated` | I4 |
| `adr0140_i4_row` | 同上 | `%nomemo-repeat Foo 1` と `%highlight Foo keyword` の行 | 境界の表 |
| `invariant3_slot` | `verification/RenderExpression.lean` | `slotOf` の二つの形が `ExpressionSyntax` を満たす | I3 の補題 |
| `invariant3_repetition_memoised` | 同上 | メモ化する形が `ExpressionSyntax` を満たす。`invariant3_many` を置き換える | I3 |
| `invariant3_repetition_counted` | 同上 | メモ化しない形が `ExpressionSyntax` を満たす。`invariant3_many` を置き換える | I3 |
| `adr0140_i3_repetition` | 同上 | メモ化するかどうかにかかわらず `ExpressionSyntax` を満たす | I3 |
| `adr0140_i3_star_memoised` ほか 3 件 | 同上 | 境界の表の 4 行 | 境界の表 |
| `adr0140_i7_in_file_relocates` | `verification/PublicImportProof.lean` | 翻訳の `inFile i` は位置と `Place` のファイルを `i` にし、`Words` を変えない | I7 |
| `adr0140_i7_row` | 同上 | `Place` を含む診断に `inFile 2` の行 | 境界の表 |

### 命題を読むのに要る定義

```lean
-- CheckGroupsModel
structure Repetition where
  name : String
  memoised : Bool

def ruleRepetitions (vars : Loc → String → List (Loc × String)) (g : Grammar) (_an : Analysis)
    (r : Rule) : List Repetition

def noMemoRepeatError (vars : Loc → String → List (Loc × String)) (g : Grammar) (an : Analysis)
    (name : String) (n : Nat) : Option String

def nomemoRepeatErrors (vars : Loc → String → List (Loc × String)) (g : Grammar) (an : Analysis) :
    List Diagnostic

-- ImportResolution
def merge (name : R → String) (file : R → Nat) (refs : R → List String) (duplicate : R → D)
    (missing : L → String → D) (locationLE : D → D → Bool) (highlights : List (L × String))
    (rootRules : List R) (directiveNames : List String) (rules : List R) : Except (List D) (List R)

-- RenderExpression
def hsString (s : String) : String
def renderSlot (rule : String) (k : Nat) (withArguments : Bool) : String
def renderRepetition (f : Loop) (memoised : Bool) (slot name inner : String) : String
```

`ruleRepetitions` は、Haskell の `ruleRepetitions` の `codeVariables` をオラクルの `vars` として受ける。
`ruleMemoisation g an r /= NotMemoised` は規則が `%nomemo` に無いことと同じなので、モデルは `an` を読まない。
`hsString` は GHC の `showLitString` と `showLitChar` を写したもので、ASCII でない文字は `\196` のような十進のエスケープになる。

### `renderWrap` の形を仮定する箇所

root [ADR 0140](adr/0140-follow-repetition-memoisation-and-highlights-in-the-models.md) は、`EStar` と `EPlus` の出力を `renderWrap` の形と仮定する箇所を、実装の前に数えることを求める。
数えた結果は次の 11 箇所で、証明を書いた後にすべて新しい二つの形に合わせた。
`Wrapper` から四つの繰り返しを除き、`PExpr` に繰り返しの節 `rep`（ループ、メモ化するときの slot、名前、繰り返す式）を足した。
`render_closed` と `expr_derives` には `rep` の場合を足し、`render_rep_memo` と `render_rep_counted` が印字を `RenderExpression.renderSlot` に結ぶ。
プローブは、規則ごとの `envRepetitions` と、式の前にある繰り返しの数を `GenState` の二つめの数にして `exprCodeU` を動かす。
`check-render-printing.sh` の hash は、`exprCodeU` から `repetition` の終わりまでの範囲、`fresh`、`nextRepetition` と `repetitionAt` に合わせた。

| ファイル | 行 | 中身 |
| --- | --- | --- |
| `verification/RenderPrinting.lean` | 442 | `Wrapper` の構築子 `many`、`skipMany`、`many1`、`skipMany1` |
| 同上 | 447-450 | `Wrapper.name` の四つの名 |
| 同上 | 513 | `render` の `.wrap` の場合 |
| 同上 | 553 | `tokens` の `.wrap` の場合 |
| 同上 | 585 | `valid` の `.wrap` の場合 |
| 同上 | 627 | `wrapper_closed` |
| 同上 | 699 | `render_closed` の `.wrap` の場合 |
| 同上 | 917 | `expr_derives` の `.wrap` の場合 |
| 同上 | 1042 | `render_wrap` |
| `verification/RenderPrintingProbe.hs` | 86-87 | `EStar` と `EPlus` を `wrapP` で印字の木にする |
| 同上 | 197-198 | `runGen` の初めの状態 `0`（`GenState` の二つの数に変える） |

`RenderExpressionLexer.lean` の `fixed_many_lexeme`、`fixed_many_qualified`、`fixed_skipMany_qualified`（40-45 行）は `PegRt.many` と `PegRt.skipMany` の字句だけを述べ、式の形を仮定しない。
`RenderExpressionGHC.lean` の `bridge_wrap`（354 行）は、どの `renderWrap` にも使える一般の定理で、`EStar` の形を仮定しない。
`lexModel` には、修飾された演算子 `PegPrelude..` を QVARSYM（終端記号 123）として足した。文字列リテラルは `lexModel` がすでに読む。GHC の構文では、slot の中の `f PegPrelude.. g` を `compose_texp`（Parser.y の 524、523、525、528、520 と 749、756、783、786）で導く。

## root [ADR 0131](adr/0131-separate-caught-and-uncaught-label-proof-obligations.md) の strict 認識におけるラベルの観測

- 基点のコミット `2dcc7bed552e22446c1db88c6d424b741dd58719`
- Lean 4.36.0
- 範囲 [root ADR 0131](adr/0131-separate-caught-and-uncaught-label-proof-obligations.md) の strict 認識におけるラベルの観測
- 更新日 2026-12-13

### 定義と公理

[StrictLabelObservation.lean](../verification/StrictLabelObservation.lean) の `Observation` は、
評価結果の `Reply` と、先読みが捕捉した送出の列 `caught` を持つ。
`Reply` は一致の終了位置、通常の失敗、呼び出し元に届いた送出のいずれかである。
`Catch` は送出の位置とサイトに加え、捕捉した先読みの種類と開始位置を保持する。

```lean
structure Observation where
  reply : Reply
  caught : List Catch
```

`compare` は同じ入力、開始位置、規則呼び出しの上限で、ラベルを残した文法と消した文法を評価する。
呼び出しの上限に達すると `none` を返す。
`acceptsAll` は終了位置が入力の末尾と一致する成功を表す。

### 確認した依存関係

次の実線は定義を参照する証明を示す。
三つの定理の推移的な公理依存は空であり、未証明の補題に依存する定理もない。

```mermaid
flowchart TB
  subgraph axioms["公理"]
    none["なし"]
  end
  look["lookahead"]
  look --> escape["lookahead_does_not_throw"]
  look --> record["lookahead_records_catch"]
  look --> reply["lookahead_reply_of_throw_eq_failure"]
```

| 定理 | 確認した命題 |
| --- | --- |
| `lookahead_does_not_throw` | 先読みが外へ返す結果はラベルの送出にならない。 |
| `lookahead_records_catch` | 内部の送出を、捕捉した先読みの種類と開始位置とともに列の末尾へ加える。 |
| `lookahead_reply_of_throw_eq_failure` | 同じ先読みの内部で一方が送出し、もう一方が通常失敗する場合、先読みの外へ返る結果は一致する。 |

[局所検査](../verification/check-strict-label-observation.sh) は、境界例と三つの定理の公理依存を検査する。
[ランタイムの比較](../verification/StrictLabelObservationProbe.hs) は、同じ入力で公開の結果と停止させたラベルを確かめる。
先読みの内部で捕捉した位置とサイトは Lean の境界例で確かめる。
既存の [Audit.lean](../verification/Audit.lean) に新しいモジュールを登録した。

### 残る証明条件

対応の条件は三つの命題として宣言してある。
条件を満たすかは、ラベルを消去した版についても同じ文脈で評価して判断する。

| 命題 | 証明が要る条件 |
| --- | --- |
| `UncaughtErasesToFailure` | 指定したサイトの送出が入口まで届いたとき、消去版の入口も通常失敗する。捕捉履歴があっても、入口を停止させたサイトを使う。 |
| `CaughtLookaheadPreservesReply` | 指定したサイトの送出を先読みが捕捉したとき、消去版でも先読みが同じ結果を返す。消去した内部が通常失敗することを示せる場合は `lookahead_reply_of_throw_eq_failure` を使える。 |
| `CaughtEntryPreservesAcceptance` | 途中で捕捉があり、送出が入口まで届かないとき、消去後も入口全体の受理が一致する。先読みの外側にある選択や連接の評価との対応が要る。 |

[現行のラベル検査モデル](../verification/LabelCheckTheorems.lean) の `verdict_in_lookahead` は、
通常失敗が選択を抜けて先読みに到達する場合の検査結果を示す。
実装の比較では、直接の否定先読みでは警告がなく、先読み内部の別の選択肢で受理が変わる例と、送出が入口まで届いて受理が変わる例には警告が出る。
`%safe` は警告を抑えるため、警告がないことだけから証明条件は得られない。

A2 には、静的検査が扱う構文の評価文脈をこの観測へ写し、サイトごとの判定から上の条件を導く対応が残る。
繰り返し、文字クラス、意味述語、引数付き規則、左再帰を含む実装との対応は未確認である。
写像と証明の依存関係は [root ADR 0126](adr/0126-staged-parser-proofs.md) のレビュー対象である。
