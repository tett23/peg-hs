import CheckBridgeValues
import CheckBridgeFix
import CheckBridgeGroups
import CheckGroupsTheorems

/-!
The translation of Peg.Grammar.Check (CheckTranslated) equals its model
(CheckGroupsModel) with the oracle of the translation (`oracleE`), for rules
with distinct names, at every fuel from some bound on.

- Each of the sixteen groups of `errors` (and the six of `libraryErrors`) is
  the model's group embedded by `eDiag` (`undefinedErrors_e`, ...,
  `recoverErrors_e`), and so are their concatenations (`errors_e`,
  `libraryErrors_e`).
- The translation sorts with the stable insertion sort `HsList.sortOnOrd`
  by the derived `Ord` of `Loc`, the model with `List.mergeSort` by `locLe`.
  On embedded locations the two orders agree (`compare_eLoc`), and a stable
  insertion sort by a total preorder equals `List.mergeSort` by it
  (`isortBy_eq_mergeSort`), so the sorted lists agree (`sortOnOrd_eDiag`).
- `check_translated` and `checkLibrary_translated`: the results agree;
  `check_ok_iff_translated` and `check_error_ne_nil_translated` follow.
-/

namespace PegHs.CheckTranslatedProof

open PegHs.LabelCheck (Loc Expr Item Diagnostic)
open PegHs.CheckBridge

/-- Sets with the same members (the `SetEq` of the bridge modules). -/
def SetEq (s : HsSet String) (l : List String) : Prop := ∀ x, HsSet.member x s = l.contains x

/-! ## Sorting -/

section Sorting
variable {α : Type}

/-- Insertion before the first element that is not below. -/
def insBy (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insBy le x ys

/-- The insertion sort from the right, stable. -/
def isortBy (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insBy le x (isortBy le xs)

theorem insBy_append (le : α → α → Bool) (a : α) :
    ∀ (l₁ l₂ : List α), (∀ b ∈ l₁, le a b = false) → (∀ b ∈ l₂, le a b = true) →
      insBy le a (l₁ ++ l₂) = l₁ ++ a :: l₂
  | [], [], _, _ => rfl
  | [], b :: l₂, _, h₂ => by simp [insBy, h₂ b (by simp)]
  | b :: l₁, l₂, h₁, h₂ => by
    simp only [List.cons_append, insBy, h₁ b (by simp)]
    rw [insBy_append le a l₁ l₂ (fun c hc => h₁ c (by simp [hc])) h₂]
    rfl

/-- A stable insertion sort by a total preorder is `List.mergeSort`. -/
theorem isortBy_eq_mergeSort (le : α → α → Bool)
    (trans : ∀ a b c : α, le a b → le b c → le a c) (total : ∀ a b : α, le a b || le b a) :
    ∀ l : List α, isortBy le l = l.mergeSort le
  | [] => by simp [isortBy]
  | a :: l => by
    obtain ⟨l₁, l₂, h, h', hlt⟩ := List.mergeSort_cons trans total a l
    have hs := List.pairwise_mergeSort trans total (a :: l)
    rw [h, List.pairwise_append, List.pairwise_cons] at hs
    simp only [isortBy, isortBy_eq_mergeSort le trans total l, h', h]
    apply insBy_append le a l₁ l₂
    · intro b hb; simpa using hlt b hb
    · exact hs.2.1.1

end Sorting

theorem cmpInt (a b : Int) : compare a b = if a < b then .lt else if a = b then .eq else .gt := by
  simp only [compare, compareOfLessAndEq]

/-- The derived order of the translated `Loc` on embedded locations is `locLe`. -/
theorem compare_eLoc (a b : Loc) : (compare (eLoc a) (eLoc b) != .gt) = CheckGroups.locLe a b := by
  obtain ⟨f, l, c⟩ := a
  obtain ⟨f', l', c'⟩ := b
  simp only [eLoc, compare]
  simp only [CheckTranslated.instOrdLoc.ord]
  simp only [CheckGroups.locLe, cmpInt, Int.ofNat_lt, Int.natCast_inj]
  by_cases h1 : f < f' <;> by_cases h2 : f = f' <;> by_cases h3 : l < l' <;> by_cases h4 : l = l' <;>
    by_cases h5 : c < c' <;> by_cases h6 : c = c' <;>
    simp [h1, h2, h3, h4, h5, h6, Ordering.then, Nat.le_iff_lt_or_eq]

theorem locLe_trans (a b c : Loc) : CheckGroups.locLe a b → CheckGroups.locLe b c → CheckGroups.locLe a c := by
  simp only [CheckGroups.locLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem locLe_total (a b : Loc) : CheckGroups.locLe a b || CheckGroups.locLe b a := by
  have : CheckGroups.locLe a b = true ∨ CheckGroups.locLe b a = true := by
    simp only [CheckGroups.locLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  rcases this with h | h <;> simp [h]

abbrev diagLe (a b : Diagnostic) : Bool := CheckGroups.locLe a.loc b.loc

theorem insertOnOrd_eDiag (x : Diagnostic) : ∀ ys : List Diagnostic,
    HsList.insertOnOrd CheckTranslated.Diagnostic.diagLoc (eDiag x) (ys.map eDiag) =
      (insBy diagLe x ys).map eDiag
  | [] => rfl
  | y :: ys => by
    have h : (compare (CheckTranslated.Diagnostic.diagLoc (eDiag x))
        (CheckTranslated.Diagnostic.diagLoc (eDiag y)) != .gt) = diagLe x y := compare_eLoc x.loc y.loc
    simp only [List.map_cons, HsList.insertOnOrd, h, insBy]
    cases diagLe x y
    · simp [insertOnOrd_eDiag x ys]
    · simp

theorem sortOnOrd_isort : ∀ L : List Diagnostic,
    HsList.sortOnOrd CheckTranslated.Diagnostic.diagLoc (L.map eDiag) = (isortBy diagLe L).map eDiag
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, HsList.sortOnOrd, isortBy, sortOnOrd_isort xs, insertOnOrd_eDiag]

/-- The translation's sort of embedded diagnostics is the model's, embedded. -/
theorem sortOnOrd_eDiag (L : List Diagnostic) :
    HsList.sortOnOrd CheckTranslated.Diagnostic.diagLoc (L.map eDiag) = (CheckGroups.sortOnLoc L).map eDiag := by
  rw [sortOnOrd_isort, CheckGroups.sortOnLoc,
    isortBy_eq_mergeSort diagLe (fun a b c => locLe_trans a.loc b.loc c.loc) (fun a b => locLe_total a.loc b.loc)]

/-! ## Helpers -/

section Groups
variable (g : CheckGroups.Grammar) (ty : String → String)

/-- The embedded grammar. -/
abbrev G := eGrammar g ty

theorem flatMap_map_map {α β γ δ : Type} (xs : List α) (h : α → β) (f : β → List γ) (k : δ → γ)
    (j : α → List δ) (e : ∀ x ∈ xs, f (h x) = (j x).map k) :
    (xs.map h).flatMap f = (xs.flatMap j).map k :=
  CheckBridgeGroups.flatMap_map_map xs h f k j e

theorem concatMap_map_map {α β γ δ : Type} (xs : List α) (h : α → β) (f : β → List γ) (k : δ → γ)
    (j : α → List δ) (e : ∀ x ∈ xs, f (h x) = (j x).map k) :
    HsList.concatMap f (xs.map h) = (xs.flatMap j).map k :=
  flatMap_map_map xs h f k j e

theorem member_ruleMap (n : String) :
    HsMap.member n (CheckTranslated.checkRules.ruleMap_252 (G g ty)) = (CheckGroups.ruleNames g).contains n := by
  have h1 : ∀ (m : HsMap String CheckTranslated.Rule), HsMap.member n m = (HsMap.lookup n m).isSome := by
    intro m
    simp only [HsMap.member, HsMap.lookup, Option.isSome_map]
    induction m.pairs with
    | nil => rfl
    | cons p ps ih => cases hp : p.1 == n <;> simp_all
  rw [h1, CheckBridgeFix.lookup_ruleMap, Option.isSome_map, CheckGroups.lookupRule,
    CheckBridgeFix.findLast_isSome, List.map_map]
  rfl

def eRefI : Loc × String × Nat → TLoc × String × Int
  | (l, n, k) => (eLoc l, n, Int.ofNat k)

theorem refsShape_int : ∀ L : List (TLoc × String × List CheckBridgeValues.TLocated),
    L.flatMap (fun ν => match ν with | (l, n, args) => [(l, n, HsList.length args)]) =
      (L.map CheckBridgeValues.refShape).map (fun t => (t.1, t.2.1, Int.ofNat t.2.2))
  | [] => rfl
  | (l, n, args) :: L => by
    simp only [List.flatMap_cons, List.map_cons, refsShape_int L]
    rfl

theorem maybe_start :
    HsBase.maybe List.nil HsList.pure (G g ty).grammarStart = g.start.toList.map eLocated := by
  show HsBase.maybe List.nil HsList.pure (g.start.map eLocated) = _
  cases g.start <;> rfl

theorem refs_e : CheckTranslated.checkRules.refs_280 (G g ty) = (CheckGroups.refs g).map eRefI := by
  simp only [CheckTranslated.checkRules.refs_280, CheckBridgeFix.rules_e, HsList.concatMap, CheckGroups.refs,
    List.flatMap_map, List.map_flatMap]
  congr 1; funext r
  simp only [CheckBridgeValues.ruleAlts_eRule, List.flatMap_map]
  congr 1; funext a
  have h := CheckBridgeValues.itemsRefs_top a.items
  simp only [CheckBridgeValues.altItems_eAlt]
  generalize CheckTranslated.itemsRefs (eItems a.items) = L at h
  rw [refsShape_int, h, List.map_map]
  congr 1

/-! ## The groups -/

theorem undefinedErrors_e :
    CheckTranslated.checkRules.undefinedErrors_282 (G g ty) = (CheckGroups.undefinedErrors g).map eDiag := by
  have hh : HsList.append (List.map Prod.fst (G g ty).grammarExpects)
      (if HsList.null (G g ty).grammarImports = true then
        HsList.concatMap (fun h => [h.fst]) (G g ty).grammarHighlights else []) =
      HsList.append (List.map Prod.fst (G g ty).grammarExpects)
        ((if g.imports.isEmpty then g.highlights else []).map eLocated) := by
    show HsList.append _ (if HsList.null (g.imports.map eImport) = true then
        HsList.concatMap (fun h => [h.fst]) (g.highlights.map eHighlight) else []) = _
    congr 1
    cases g.imports
    · simp only [HsList.null, HsList.concatMap, List.map_nil, List.isEmpty_nil, ite_true, List.flatMap_map,
        eHighlight]
      induction g.highlights <;> simp_all
    · simp [HsList.null]
  have hd : HsList.append (HsBase.maybe List.nil HsList.pure ((G g ty).grammarStart))
      (HsList.append (G g ty).grammarEntries (HsList.append (G g ty).grammarNoMemo
      (HsList.append (G g ty).grammarTokens (HsList.append (G g ty).grammarTrivia
      (HsList.append (G g ty).grammarInline (HsList.append (List.map Prod.fst (G g ty).grammarExpects)
        ((if g.imports.isEmpty then g.highlights else []).map eLocated))))))) =
      (CheckGroups.directiveNames g).map eLocated := by
    have he : List.map Prod.fst (G g ty).grammarExpects = (g.expects.map Prod.fst).map eLocated := by
      show List.map Prod.fst (g.expects.map ePair) = _
      rw [List.map_map, List.map_map]; rfl
    rw [maybe_start, he]
    simp only [CheckGroups.directiveNames, HsList.append, List.map_append, List.map_map, List.append_assoc]
    rfl
  simp only [CheckTranslated.checkRules.undefinedErrors_282]
  rw [hh, hd, refs_e]
  simp only [HsList.append, HsList.concatMap, CheckGroups.undefinedErrors, List.map_append]
  congr 1
  · apply flatMap_map_map
    rintro ⟨l, n, k⟩ _
    simp only [eRefI, member_ruleMap, HsBase.not]
    cases (CheckGroups.ruleNames g).contains n <;> rfl
  · apply flatMap_map_map
    rintro ⟨l, n⟩ _
    simp only [eLocated, member_ruleMap, HsBase.not]
    cases (CheckGroups.ruleNames g).contains n <;> rfl

theorem arityErrors_e :
    CheckTranslated.checkRules.arityErrors_297 (G g ty) = (CheckGroups.arityErrors g).map eDiag := by
  simp only [CheckTranslated.checkRules.arityErrors_297]
  rw [refs_e]
  simp only [HsList.concatMap, CheckGroups.arityErrors]
  apply flatMap_map_map
  rintro ⟨l, n, k⟩ _
  simp only [eRefI, CheckBridgeFix.lookup_ruleMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  cases CheckGroups.lookupRule g.rules n with
  | none => rfl
  | some r =>
    have hx : CheckTranslated.checkRules.expected_301 (eRule ty r) = Int.ofNat r.params.length := by
      simp [CheckTranslated.checkRules.expected_301, eRule, HsList.length, CheckTranslated.Rule.ruleParams]
    simp only [Option.map_some, CheckTranslated.checkRules.msg_303, hx, HsBase.ne,
      CheckBridgeValues.eq_ofNat_zero, CheckBridgeValues.showT_eq]
    have hb : (Int.ofNat k == Int.ofNat r.params.length) = (k == r.params.length) := by
      simpa [HsBase.eq] using CheckBridgeValues.eq_ofNat k r.params.length
    rw [hb]
    by_cases h : k = r.params.length <;> simp [h, CheckGroups.arityMessage, eDiag, CheckGroups.diag,
      HsText.append, String.append_assoc, bne]

theorem startLoc_e (fr : CheckGroups.Rule) :
    CheckTranslated.checkRules.startLoc_319 (G g ty) (eRule ty fr) = eLoc (CheckGroups.startLoc g fr) := by
  show HsBase.maybe (eLoc fr.loc) CheckTranslated.Located.locOf (g.start.map eLocated) = _
  unfold CheckGroups.startLoc
  cases g.start <;> rfl

theorem entryErrors_e (fr : CheckGroups.Rule) :
    CheckTranslated.checkRules.entryErrors_308 (G g ty) (eRule ty fr) =
      (CheckGroups.entryErrors g fr).map eDiag := by
  have hl : CheckTranslated.Located.Located (CheckTranslated.checkRules.startLoc_319 (G g ty) (eRule ty fr))
      (CheckTranslated.checkRules.start_253 (G g ty) (eRule ty fr)) :: (G g ty).grammarEntries =
      ((CheckGroups.startLoc g fr, CheckGroups.startName g fr) :: g.entries).map eLocated := by
    rw [startLoc_e, CheckBridgeFix.start_e]; rfl
  have hz : HsList.zipFrom (0 : Int) (G g ty).grammarEntries =
      (PegHs.LabelCheck.indexed 0 g.entries).map (fun p => ((p.1 : Int), eLocated p.2)) := by
    have := CheckBridgeGroups.zipFrom_eq 0 (g.entries.map eLocated)
    rw [CheckBridgeGroups.indexed_map, List.map_map] at this
    exact this
  simp only [CheckTranslated.checkRules.entryErrors_308]
  rw [hl, hz]
  simp only [HsList.append, HsList.concatMap, CheckGroups.entryErrors, List.map_append]
  congr 1
  · apply flatMap_map_map
    rintro ⟨l, n⟩ _
    simp only [eLocated, CheckBridgeFix.lookup_ruleMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases CheckGroups.lookupRule g.rules n with
    | none => rfl
    | some r =>
      simp only [Option.map_some, eRule, CheckTranslated.Rule.ruleParams, HsList.null, List.isEmpty_map,
        HsBase.not]
      cases r.params.isEmpty <;> rfl
  · apply flatMap_map_map
    rintro ⟨k, l, n⟩ _
    have ht : List.map CheckTranslated.Located.unLoc (HsList.take (k : Int) (G g ty).grammarEntries) =
        (g.entries.take k).map Prod.snd := by
      show List.map _ (List.take (k : Int).toNat (g.entries.map eLocated)) = _
      rw [Int.toNat_natCast, ← List.map_take, List.map_map]; rfl
    simp only [eLocated, ht, CheckBridgeGroups.elem_eq]
    cases ((g.entries.take k).map Prod.snd).contains n <;> rfl

theorem reachabilityErrors_e (fr : CheckGroups.Rule) (n : Nat) (hn : CheckBridgeFix.reachBound g fr ≤ n) :
    CheckTranslated.checkRules.reachabilityErrors_334 n (G g ty) (eRule ty fr) =
      (CheckGroups.reachabilityErrors g fr).map eDiag := by
  have hr := CheckBridgeFix.reachable_e g ty fr n hn
  simp only [CheckTranslated.checkRules.reachabilityErrors_334, CheckBridgeFix.rules_e, HsList.concatMap,
    CheckGroups.reachabilityErrors]
  apply flatMap_map_map
  intro r _
  have hf : HsBase.eq (CheckTranslated.Loc.locFile (CheckTranslated.Rule.ruleLoc (eRule ty r))) 0 =
      (r.loc.file == 0) := CheckBridgeValues.eq_ofNat_zero r.loc.file
  simp only [hf, hr r.name, HsBase.not, CheckBridgeValues.ruleName_eRule]
  cases r.loc.file == 0 <;> cases (CheckGroups.reachable g fr).contains r.name <;> rfl

theorem repetitionErrors_e (n : Nat) (hn : g.rules.length + 2 ≤ n) :
    HsList.concatMap (fun r => CheckTranslated.repetitionErrors (CheckTranslated.checkRules.nullable_254 n (G g ty)) r)
      (CheckTranslated.checkRules.rules_251 (G g ty)) =
      (g.rules.flatMap (CheckGroups.repetitionErrors (CheckGroups.nullableRules g.rules))).map eDiag := by
  have hk := CheckBridgeFix.nullableRules_e ty g.rules n hn
  simp only [CheckTranslated.checkRules.nullable_254, CheckBridgeFix.rules_e]
  apply concatMap_map_map
  intro r _
  exact CheckBridgeFix.repetitionErrors_e ty hk r

/-! ### The sets of `altErrors` -/

/-- The classification of the embedded grammar. -/
abbrev C := CheckTranslated.Peg_Grammar_Types_classify (G g ty)

theorem setEq_elems (s : HsSet String) : SetEq s s.elems := fun x => CheckBridgeGroups.member_eq x s

theorem isClassified_e (r : CheckGroups.Rule) :
    CheckTranslated.Peg_Grammar_Types_isClassified (G g ty) (eRule ty r) = CheckGroups.isClassified g r := by
  show HsBase.and (HsMaybe.isNothing (g.syntaxLoc.map eLoc)) _ = _
  simp [CheckGroups.isClassified, HsBase.and, HsMaybe.isNothing,
    HsList.null, HsList.all, eRule, CheckTranslated.Rule.ruleAnnotation, CheckTranslated.Rule.ruleTemplateParams,
    CheckTranslated.Rule.ruleAlts, CheckTranslated.Alt.altAction, Bool.and_assoc, Function.comp_def]
  cases r.templateParams <;> simp [eAlt]

theorem valuedRules_e :
    SetEq (CheckTranslated.valuedRules (G g ty) (C g ty)) (CheckGroups.valuedRules g (classesOf (C g ty))) := by
  intro x
  have hl : HsList.concatMap (fun r => if CheckTranslated.Peg_Grammar_Types_isClassified (G g ty) r then
        (if HsBase.not (HsSet.member (CheckTranslated.Rule.ruleName r) (C g ty).classUnits) then
          [CheckTranslated.Rule.ruleName r] else []) else []) (G g ty).grammarRules =
      CheckGroups.valuedRules g (classesOf (C g ty)) := by
    show List.flatMap _ (g.rules.map (eRule ty)) = _
    simp only [CheckGroups.valuedRules, List.flatMap_map]
    induction g.rules with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      simp only [isClassified_e, CheckBridgeValues.ruleName_eRule, CheckBridgeGroups.member_eq, HsBase.not,
        classesOf]
      cases CheckGroups.isClassified g r <;>
        rcases Bool.eq_false_or_eq_true ((C g ty).classUnits.elems.contains r.name) with h | h <;>
        simp only [h, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.singleton_append, List.nil_append]
  rw [← hl]
  exact CheckBridgeFix.member_fromList _ x

theorem discardingRules_e :
    SetEq (CheckTranslated.discardingRules (G g ty)) (CheckGroups.discardingRules g) := by
  intro x
  show HsSet.member x (match g.syntaxLoc.map eLoc with
    | none => HsSet.empty
    | some _ => HsSet.fromList (HsList.concatMap (fun r =>
        if HsBase.eq (CheckTranslated.Rule.ruleAnnotation r) none then [CheckTranslated.Rule.ruleName r] else [])
        (g.rules.map (eRule ty)))) = _
  unfold CheckGroups.discardingRules
  cases g.syntaxLoc with
  | none => exact CheckBridgeFix.member_empty x
  | some _ =>
    simp only [Option.map_some]
    rw [CheckBridgeFix.member_fromList]
    congr 1
    simp only [HsList.concatMap, List.flatMap_map]
    induction g.rules with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons, ih, List.filter_cons]
      cases h : r.annotation <;>
        simp [h, eRule, HsBase.eq, CheckTranslated.Rule.ruleAnnotation, CheckTranslated.Rule.ruleName]

theorem altErrors_e (w : Bool) :
    HsList.concatMap (fun r => CheckTranslated.altErrors w (CheckTranslated.checkRules.units_260 (G g ty))
        (CheckTranslated.discardingRules (G g ty))
        (CheckTranslated.valuedRules (G g ty) (CheckTranslated.checkRules.classes_259 (G g ty)))
        (CheckTranslated.Classification.classUnknown (CheckTranslated.checkRules.classes_259 (G g ty))) r)
      (CheckTranslated.checkRules.rules_251 (G g ty)) =
      (g.rules.flatMap (CheckGroups.altErrors w (oracleE g ty).classes.units (CheckGroups.discardingRules g)
        (CheckGroups.valuedRules g (oracleE g ty).classes) (oracleE g ty).classes.unknown)).map eDiag := by
  simp only [CheckBridgeFix.rules_e]
  apply concatMap_map_map
  intro r _
  exact CheckBridgeValues.altErrors_eq (setEq_elems _) (discardingRules_e g ty) (valuedRules_e g ty)
    (setEq_elems _) w ty r

/-! ### The other groups -/

theorem constructorErrors_e :
    CheckTranslated.constructorErrors (G g ty) (CheckTranslated.checkRules.classes_259 (G g ty)) =
      (CheckGroups.constructorErrors g (oracleE g ty).classes (oracleE g ty).isUpper).map eDiag :=
  CheckBridgeGroups.constructorErrors_classify g ty

theorem hygieneErrors_e :
    HsList.concatMap (fun v => CheckTranslated.hygieneErrors v) (G g ty).grammarVerbatim =
      (g.verbatim.flatMap CheckGroups.hygieneErrors).map eDiag :=
  concatMap_map_map g.verbatim eLocated _ eDiag _ (fun v _ => CheckBridgeGroups.hygieneErrors_e v)

theorem paramLrErrors_e (hnodup : (g.rules.map (·.name)).Nodup) (n : Nat) (hn : g.rules.length + 2 ≤ n) :
    CheckTranslated.checkRules.paramLrErrors_424 n (G g ty) = (CheckGroups.paramLrErrors g).map eDiag := by
  have hl := CheckBridgeFix.lr_e g ty hnodup n hn
  simp only [CheckTranslated.checkRules.paramLrErrors_424, CheckBridgeFix.rules_e, HsList.concatMap,
    CheckGroups.paramLrErrors]
  refine flatMap_map_map g.rules (eRule ty) _ eDiag _ ?_
  intro r _
  have hp : HsList.null (CheckTranslated.Rule.ruleParams (eRule ty r)) = r.params.isEmpty := by
    simp [HsList.null, eRule, CheckTranslated.Rule.ruleParams]
  simp only [CheckBridgeValues.ruleName_eRule, hp, HsBase.not]
  simp only [hl r.name]
  cases r.params.isEmpty <;> cases (CheckGroups.lrOf g).contains r.name <;>
    simp [eDiag, CheckGroups.diag, HsText.append, String.append_assoc, eRule, CheckTranslated.Rule.ruleLoc]

theorem nomemoErrors_e (hnodup : (g.rules.map (·.name)).Nodup) (n : Nat) (hn : g.rules.length + 2 ≤ n) :
    CheckTranslated.checkRules.nomemoErrors_379 n (G g ty) = (CheckGroups.nomemoErrors g).map eDiag := by
  have hl := CheckBridgeFix.lr_e g ty hnodup n hn
  simp only [CheckTranslated.checkRules.nomemoErrors_379, HsList.concatMap, CheckGroups.nomemoErrors]
  apply flatMap_map_map
  rintro ⟨l, x⟩ _
  simp only [eLocated, hl x]
  cases (CheckGroups.lrOf g).contains x <;> rfl

theorem tokenNames_e (x : String) :
    HsSet.member x (CheckTranslated.checkRules.tokenNames_402 (G g ty)) = (g.tokens.map Prod.snd).contains x := by
  show HsSet.member x (HsSet.fromList ((g.tokens.map eLocated).map CheckTranslated.Located.unLoc)) = _
  rw [CheckBridgeFix.member_fromList, List.map_map]
  rfl

theorem directiveDiags_e (d : String) (xs : List (Loc × String)) :
    HsList.concatMap (fun ν => match ν with
      | CheckTranslated.Located.Located l _ =>
        [CheckTranslated.Diagnostic.DiagnosticWith l [CheckTranslated.MessagePart.Words (HsText.append "%" (HsText.append d " requires %syntax"))]])
      (xs.map eLocated) =
      (xs.map fun (l, _) => CheckGroups.diag l ("%" ++ d ++ " requires %syntax")).map eDiag := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [HsList.concatMap] at ih ⊢
    simp only [List.map_cons, List.flatMap_cons, ih]
    simp [eLocated, eDiag, CheckGroups.diag, HsText.append, String.append_assoc]

theorem syntaxErrors_e (fr : CheckGroups.Rule) :
    CheckTranslated.checkRules.syntaxErrors_403 (G g ty) (eRule ty fr) =
      (CheckGroups.syntaxErrors g fr).map eDiag := by
  have hs : (G g ty).grammarSyntax = g.syntaxLoc.map eLoc := rfl
  have ht : (G g ty).grammarTokens = g.tokens.map eLocated := rfl
  have htr : (G g ty).grammarTrivia = g.trivia.map eLocated := rfl
  have hi : (G g ty).grammarInline = g.inline.map eLocated := rfl
  have he : List.map CheckTranslated.Located.unLoc (G g ty).grammarEntries = g.entries.map Prod.snd := by
    show List.map _ (g.entries.map eLocated) = _
    rw [List.map_map]; rfl
  simp only [CheckTranslated.checkRules.syntaxErrors_403, hs, CheckGroups.syntaxErrors]
  cases g.syntaxLoc with
  | none =>
    simp only [Option.map_none, HsList.concatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, ht, htr, hi]
    rw [← HsList.concatMap, ← HsList.concatMap, ← HsList.concatMap, directiveDiags_e, directiveDiags_e,
      directiveDiags_e]
  | some _ =>
    simp only [Option.map_some, HsList.append, HsList.concatMap, List.map_append, htr, hi, he,
      CheckBridgeFix.start_e, CheckBridgeGroups.elem_eq, tokenNames_e, List.append_assoc]
    congr 1
    · apply flatMap_map_map
      rintro ⟨l, x⟩ _
      by_cases h : x ∈ g.tokens.map Prod.snd <;>
        simp [h, eLocated, HsBase.not, eDiag, CheckGroups.diag, HsText.append, String.append_assoc]
    congr 1
    · apply flatMap_map_map
      rintro ⟨l, x⟩ _
      by_cases h : x ∈ g.tokens.map Prod.snd <;>
        simp [h, eLocated, eDiag, CheckGroups.diag, HsText.append, String.append_assoc]
    · apply flatMap_map_map
      rintro ⟨l, x⟩ _
      by_cases h : x ∈ CheckGroups.startName g fr :: g.entries.map Prod.snd <;>
        simp [h, eLocated, eDiag, CheckGroups.diag, HsText.append, String.append_assoc]

theorem flatMap_single {β : Type} : ∀ L : List β, L.flatMap (fun n => [n]) = L
  | [] => rfl
  | x :: L => by simp [flatMap_single L]

theorem usedLabels_e (x : String) :
    HsSet.member x (CheckTranslated.checkRules.usedLabels_349 (G g ty)) = (CheckGroups.usedLabels g).contains x := by
  simp only [CheckTranslated.checkRules.usedLabels_349, CheckBridgeFix.rules_e, HsList.concatMap]
  rw [CheckBridgeFix.member_fromList]
  congr 1
  simp only [CheckGroups.usedLabels, List.flatMap_map, CheckBridgeValues.ruleAlts_eRule,
    CheckBridgeValues.altItems_eAlt, flatMap_single, CheckBridgeValues.itemsLabels_eq]

theorem recoverInput_e : ∀ rs : List ((Loc × String) × (Loc × String)),
    HsList.concatMap (fun ν : CheckTranslated.Located String × CheckTranslated.Located String => match ν with
      | (CheckTranslated.Located.Located l n, _) => [(n, [l])]) (rs.map ePair) =
      (rs.map fun p => (p.1.2, p.1.1)).map fun p => (p.1, [eLoc p.2])
  | [] => rfl
  | p :: rs => by
    have ih := recoverInput_e rs
    simp only [HsList.concatMap] at ih ⊢
    rw [List.map_cons, List.flatMap_cons, ih]
    rfl

theorem recoverSecond_e :
    HsList.concatMap (fun ν : String × List TLoc => match ν with
      | (n, _ :: l :: _) => [CheckTranslated.Diagnostic.DiagnosticWith l
          [CheckTranslated.MessagePart.Words (HsText.append "the label " (HsText.append n " has more than one recovery rule"))]]
      | _ => [])
      (HsMap.toList (HsMap.fromListWith (HsBase.flip HsList.append)
        (HsList.concatMap (fun ν : CheckTranslated.Located String × CheckTranslated.Located String => match ν with
          | (CheckTranslated.Located.Located l n, _) => [(n, [l])]) (g.recovers.map ePair)))) =
      ((CheckGroups.secondOccurrences (g.recovers.map fun p => (p.1.2, p.1.1))).map (fun (n, l) =>
        CheckGroups.diag l ("the label " ++ n ++ " has more than one recovery rule"))).map eDiag := by
  rw [recoverInput_e]
  generalize g.recovers.map (fun p => (p.1.2, p.1.1)) = xs
  rw [CheckBridgeValues.toList_fromListWith, List.map_map]
  simp only [CheckGroups.secondOccurrences, HsList.concatMap, List.flatMap_map, List.map_flatMap]
  have hk : ((fun x : String × List TLoc => x.1) ∘ fun p : String × Loc => (p.1, [eLoc p.2])) = (·.1) := rfl
  rw [hk]
  congr 1
  funext n
  rw [CheckBridgeValues.valuesOf_map]
  generalize List.map Prod.snd (List.filter (fun x => x.fst == n) xs) = L
  match L with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => simp [CheckGroups.secondOf, eDiag, CheckGroups.diag, HsText.append, String.append_assoc]

theorem recoverErrors_e :
    CheckTranslated.checkRules.recoverErrors_350 (G g ty) = (CheckGroups.recoverErrors g).map eDiag := by
  have hr : (G g ty).grammarRecovers = g.recovers.map ePair := rfl
  unfold CheckTranslated.checkRules.recoverErrors_350
  rw [hr]
  erw [recoverSecond_e]
  simp only [HsList.append, CheckGroups.recoverErrors, List.map_append, List.append_assoc]
  congr 1
  · apply concatMap_map_map
    rintro ⟨⟨l', m⟩, ⟨l, x⟩⟩ _
    simp only [ePair, eLocated, member_ruleMap, HsBase.not]
    by_cases h : x ∈ CheckGroups.ruleNames g <;>
      simp [h, eDiag, CheckGroups.diag, HsText.append]
  congr 1
  · apply concatMap_map_map
    rintro ⟨⟨l', m⟩, ⟨l, x⟩⟩ _
    simp only [ePair, eLocated, CheckBridgeFix.lookup_ruleMap, HsList.concatMap, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    cases CheckGroups.lookupRule g.rules x with
    | none => rfl
    | some r =>
      by_cases h : r.params = [] <;>
        simp [h, eRule, CheckTranslated.Rule.ruleParams, HsList.null, HsBase.not, eDiag, CheckGroups.diag,
          HsText.append, String.append_assoc]
  congr 1
  congr 1
  · apply concatMap_map_map
    rintro ⟨⟨l, x⟩, ⟨l', m⟩⟩ _
    simp only [ePair, eLocated, usedLabels_e, HsBase.not]
    by_cases h : x ∈ CheckGroups.usedLabels g <;>
      simp [h, eDiag, CheckGroups.diag, HsText.append, String.append_assoc]
  congr 1
  · apply concatMap_map_map
    rintro ⟨l, x⟩ _
    simp only [eLocated, usedLabels_e, HsBase.not]
    by_cases h : x ∈ CheckGroups.usedLabels g <;>
      simp [h, eDiag, CheckGroups.diag, HsText.append, String.append_assoc]
  · apply concatMap_map_map
    rintro ⟨⟨l, x⟩, ⟨l', m⟩⟩ _
    simp only [ePair, eLocated, usedLabels_e, HsBase.not]
    by_cases h : x ∈ CheckGroups.usedLabels g <;>
      simp [h, eDiag, CheckGroups.diag, HsText.append, String.append_assoc]

/-! ## The concatenations -/

theorem bindingReferenceErrors_e :
    HsList.concatMap (fun r => CheckTranslated.bindingReferenceErrors r) (CheckTranslated.checkRules.rules_251 (G g ty)) =
      (g.rules.flatMap (CheckGroups.bindingReferenceErrors (oracleE g ty).codeVariables)).map eDiag := by
  apply concatMap_map_map
  intro r _
  exact CheckBridgeGroups.bindingReferenceErrors_e g ty r

/-- A repetition of the model, embedded (root ADR 0140). -/
def eRep (rp : CheckGroups.Repetition) : CheckTranslated.Repetition := .Repetition rp.name rp.memoised

/-! ## Repetitions (root ADR 0140) -/

section Sets
variable {α : Type} [BEq α] [LawfulBEq α]

theorem hs_member_insert (x y : α) (s : HsSet α) :
    HsSet.member x (HsSet.insert y s) = (HsSet.member x s || y == x) := by
  unfold HsSet.insert
  split
  · rename_i h
    by_cases e : y = x
    · subst e; simp [h]
    · simp [e]
  · simp [HsSet.member, List.any_append]

theorem hs_member_union (x : α) (a b : HsSet α) :
    HsSet.member x (HsSet.union a b) = (HsSet.member x a || HsSet.member x b) := by
  unfold HsSet.union
  obtain ⟨bs⟩ := b
  induction bs generalizing a with
  | nil => simp [HsSet.member]
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [ih, hs_member_insert]
    simp only [HsSet.member, List.any_cons, Bool.or_assoc]

theorem hs_member_unions (x : α) (ss : List (HsSet α)) :
    HsSet.member x (HsSet.unions ss) = ss.any (HsSet.member x ·) := by
  unfold HsSet.unions
  have : ∀ acc : HsSet α, HsSet.member x (ss.foldl HsSet.union acc) =
      (HsSet.member x acc || ss.any (HsSet.member x ·)) := by
    induction ss with
    | nil => simp
    | cons s ss ih => intro acc; simp [ih, hs_member_union, Bool.or_assoc]
  rw [this]; simp [HsSet.member, HsSet.empty]

theorem hs_member_fromList (x : α) (xs : List α) :
    HsSet.member x (HsSet.fromList xs) = xs.contains x := by
  unfold HsSet.fromList
  have : ∀ acc : HsSet α, HsSet.member x (xs.foldl (fun s y => HsSet.insert y s) acc) =
      (HsSet.member x acc || xs.contains x) := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons, ih, hs_member_insert, List.contains_cons, Bool.or_assoc]
      cases h : (y == x) <;> cases h' : (x == y) <;> simp_all [beq_iff_eq]
  rw [this]; simp [HsSet.member]

end Sets

theorem setEq_insert {s : HsSet String} {L : List String} (h : SetEq s L) (y : String) :
    SetEq (HsSet.insert y s) (L ++ [y]) := by
  intro x
  rw [hs_member_insert, h x]
  by_cases e : x = y
  · simp_all
  · have e' : ¬ y = x := fun h => e h.symm
    simp_all


theorem names_e (c : Loc × String) :
    SetEq (CheckTranslated.ruleRepetitions.names_198 (eLocated c))
      (CheckGroups.codeVarNames (oracleE g ty).codeVariables c) := by
  intro x
  obtain ⟨l, s⟩ := c
  simp only [eLocated, CheckTranslated.ruleRepetitions.names_198, CheckGroups.codeVarNames, oracleE,
    HsList.concatMap]
  rw [hs_member_fromList]
  congr 1
  induction CheckTranslated.Peg_Grammar_codeVariables (eLoc l) s with
  | nil => rfl
  | cons v vs ih => cases v; simp [pLocated, ih]

theorem unions_setEq {β : Type} (F : β → HsSet String) (G : β → List String) :
    ∀ (as : List β), (∀ a ∈ as, SetEq (F a) (G a)) → SetEq (HsSet.unions (as.map F)) (as.flatMap G) := by
  intro as h x
  rw [hs_member_unions]
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.any_cons, List.flatMap_cons, List.contains_append]
    rw [h a (by simp) x, ih (fun b hb => h b (by simp [hb]))]

mutual
theorem codeNames_e : ∀ e : Expr,
    SetEq (CheckTranslated.ruleRepetitions.codeNames_185 (eExpr e))
      (CheckGroups.codeNames (oracleE g ty).codeVariables e)
  | .lit .. | .cls .. | .any | .template .. => by
    intro x
    simp [eExpr, CheckTranslated.ruleRepetitions.codeNames_185, CheckGroups.codeNames, HsSet.member,
      HsSet.empty]
  | .pred _ c => by
    simp only [eExpr]
    rw [CheckTranslated.ruleRepetitions.codeNames_185, CheckGroups.codeNames]
    exact names_e g ty c
  | .ref _ _ as => by
    simp only [eExpr]
    rw [CheckTranslated.ruleRepetitions.codeNames_185, CheckGroups.codeNames, List.map_map]
    exact unions_setEq _ _ as (fun c _ => names_e g ty c)
  | .star x | .plus x | .opt x | .and x | .not x | .capture x | .discard x | .label _ x _ => by
    simp only [eExpr]
    rw [CheckTranslated.ruleRepetitions.codeNames_185, CheckGroups.codeNames]
    exact codeNames_e x
  | .group alts => by
    simp only [eExpr]
    rw [CheckTranslated.ruleRepetitions.codeNames_185, CheckGroups.codeNames]
    intro x
    rw [hs_member_unions]
    exact altsNames_any x alts
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega
theorem altsNames_any (x : String) : ∀ alts : List (List Item),
    (HsList.concatMap (fun is => HsList.concatMap
      (fun i => [CheckTranslated.ruleRepetitions.codeNames_185 (CheckTranslated.Item.itemExpr i)]) is)
      (eAlts alts)).any (HsSet.member x ·) =
      (CheckGroups.codeNames.alts (oracleE g ty).codeVariables alts).contains x
  | [] => by simp [eAlts, HsList.concatMap, CheckGroups.codeNames.alts]
  | a :: as => by
    simp only [eAlts, HsList.concatMap, List.flatMap_cons, List.any_append, CheckGroups.codeNames.alts,
      List.contains_append]
    rw [← itemsNames_any x a, ← altsNames_any x as]
    rfl
termination_by as => sizeOf as
decreasing_by all_goals simp_wf <;> omega
theorem itemsNames_any (x : String) : ∀ is : List Item,
    (HsList.concatMap
      (fun i => [CheckTranslated.ruleRepetitions.codeNames_185 (CheckTranslated.Item.itemExpr i)])
      (eItems is)).any (HsSet.member x ·) =
      (CheckGroups.codeNames.items (oracleE g ty).codeVariables is).contains x
  | [] => by simp [eItems, HsList.concatMap, CheckGroups.codeNames.items]
  | (l, b, e) :: is => by
    simp only [eItems, HsList.concatMap, List.flatMap_cons, List.any_append, CheckGroups.codeNames.items,
      List.contains_append, CheckBridgeValues.itemExpr_mk, List.any_cons, List.any_nil, Bool.or_false]
    rw [codeNames_e e x, ← itemsNames_any x is]
    rfl
termination_by is => sizeOf is
decreasing_by all_goals simp_wf <;> omega
end

theorem mem_of_setEq {a : HsSet String} {A : List String} (h : SetEq a A) (x : String) :
    x ∈ a.elems ↔ x ∈ A := by
  have := h x
  rw [CheckBridgeGroups.member_eq] at this
  simpa [List.contains_iff_mem] using congrArg (· = true) this

theorem disjoint_setEq {a b : HsSet String} {A B : List String} (ha : SetEq a A) (hb : SetEq b B) :
    HsSet.disjoint a b = A.all (fun v => !B.contains v) := by
  unfold HsSet.disjoint HsSet.null HsSet.intersection
  rw [Bool.eq_iff_iff]
  simp only [List.isEmpty_iff, List.filter_eq_nil_iff, List.all_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h v hv
    have := h v ((mem_of_setEq ha v).mpr hv)
    rw [hb v] at this
    simpa using this
  · intro h v hv
    rw [hb v]
    simpa using h v ((mem_of_setEq ha v).mp hv)

mutual
theorem inExpr_e (V : List String) (vis : HsSet String) (hv : SetEq vis V) : ∀ e : Expr,
    CheckTranslated.ruleRepetitions.inExpr_172 vis (eExpr e) =
      CheckGroups.repFree (oracleE g ty).codeVariables V e
  | .lit .. | .cls .. | .any | .template .. | .ref .. | .pred .. => by
    simp [eExpr, CheckTranslated.ruleRepetitions.inExpr_172, CheckGroups.repFree]
  | .star x | .plus x => by
    simp only [eExpr]
    rw [CheckTranslated.ruleRepetitions.inExpr_172, CheckGroups.repFree,
      disjoint_setEq hv (codeNames_e g ty x), inExpr_e V vis hv x]
  | .opt x | .and x | .not x | .capture x | .discard x | .label _ x _ => by
    simp only [eExpr]
    rw [CheckTranslated.ruleRepetitions.inExpr_172, CheckGroups.repFree]
    exact inExpr_e V vis hv x
  | .group alts => by
    simp only [eExpr]
    rw [CheckTranslated.ruleRepetitions.inExpr_172, CheckGroups.repFree]
    exact altsIn_e V vis hv alts
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega
theorem altsIn_e (V : List String) (vis : HsSet String) (hv : SetEq vis V) : ∀ alts : List (List Item),
    HsList.concat (HsList.concatMap (fun is => HsList.concatMap
      (fun i => [CheckTranslated.ruleRepetitions.inExpr_172 vis (CheckTranslated.Item.itemExpr i)]) is)
      (eAlts alts)) =
      CheckGroups.repFree.alts (oracleE g ty).codeVariables V alts
  | [] => by simp [eAlts, HsList.concatMap, HsList.concat, CheckGroups.repFree.alts]
  | a :: as => by
    simp only [eAlts, HsList.concatMap, List.flatMap_cons, HsList.concat, List.flatten_append,
      CheckGroups.repFree.alts]
    rw [← itemsIn_e V vis hv a, ← altsIn_e V vis hv as]
    rfl
termination_by as => sizeOf as
decreasing_by all_goals simp_wf <;> omega
theorem itemsIn_e (V : List String) (vis : HsSet String) (hv : SetEq vis V) : ∀ is : List Item,
    HsList.concat (HsList.concatMap
      (fun i => [CheckTranslated.ruleRepetitions.inExpr_172 vis (CheckTranslated.Item.itemExpr i)])
      (eItems is)) =
      CheckGroups.repFree.items (oracleE g ty).codeVariables V is
  | [] => by simp [eItems, HsList.concatMap, HsList.concat, CheckGroups.repFree.items]
  | (l, b, e) :: is => by
    simp only [eItems, HsList.concatMap, List.flatMap_cons, HsList.concat, List.flatten_append,
      CheckGroups.repFree.items, CheckBridgeValues.itemExpr_mk, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rw [inExpr_e V vis hv e, ← itemsIn_e V vis hv is]
    rfl
termination_by is => sizeOf is
decreasing_by all_goals simp_wf <;> omega
end

/-- The repetitions of the items of an alternative, each with the names
bound at the top on its left. -/
def goRep (vars : Loc → String → List (Loc × String)) (V : List String) : List Item → List Bool
  | [] => []
  | (_, b, e) :: is => CheckGroups.repFree vars V e ++ goRep vars (V ++ b.toList) is

theorem bind_setEq {vis : HsSet String} {V : List String} (hv : SetEq vis V) (l : TLoc) (b : Option String)
    (x : TExpr) :
    SetEq (CheckTranslated.ruleRepetitions.bind__171 vis (.Item l b x)) (V ++ b.toList) := by
  cases b with
  | none => simpa [CheckTranslated.ruleRepetitions.bind__171, HsBase.maybe] using hv
  | some n => simpa [CheckTranslated.ruleRepetitions.bind__171, HsBase.maybe] using setEq_insert hv n

theorem scan_e : ∀ (is : List Item) (vis : HsSet String) (V : List String), SetEq vis V →
    HsList.concat (HsList.concatMap (fun p => [CheckTranslated.ruleRepetitions.inExpr_172 p.1
      (CheckTranslated.Item.itemExpr p.2)])
      (List.zip (List.scanl (fun s i => CheckTranslated.ruleRepetitions.bind__171 s i) vis (eItems is))
        (eItems is))) =
      goRep (oracleE g ty).codeVariables V is
  | [], _, _, _ => by simp [eItems, HsList.concatMap, HsList.concat, goRep]
  | (l, b, e) :: is, vis, V, hv => by
    simp only [eItems, List.scanl_cons, List.zip_cons_cons, HsList.concatMap, List.flatMap_cons,
      HsList.concat, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      CheckBridgeValues.itemExpr_mk, goRep]
    rw [inExpr_e g ty V vis hv e]
    congr 1
    exact scan_e is _ _ (bind_setEq hv (eLoc l) b (eExpr e))

theorem pre_e (vars : Loc → String → List (Loc × String)) : ∀ (is pre : List Item),
    (PegHs.LabelCheck.indexed pre.length is).flatMap (fun p =>
      CheckGroups.repFree vars (((pre ++ is).take p.1).filterMap (fun i => i.2.1)) p.2.2.2) =
      goRep vars (pre.filterMap (fun i => i.2.1)) is
  | [], _ => by simp [PegHs.LabelCheck.indexed, goRep]
  | (l, b, e) :: is, pre => by
    simp only [PegHs.LabelCheck.indexed, List.flatMap_cons, goRep, List.take_left]
    congr 1
    have h := pre_e vars is (pre ++ [(l, b, e)])
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append,
      List.filterMap_append] at h
    rw [h]
    cases b <;> rfl

theorem alternative_e (a : CheckGroups.Alt) :
    CheckTranslated.ruleRepetitions.alternative_170 (eAlt a) =
      CheckGroups.altRepFree (oracleE g ty).codeVariables a := by
  unfold CheckTranslated.ruleRepetitions.alternative_170 CheckGroups.altRepFree
  have h0 : SetEq (HsSet.empty : HsSet String) [] := fun x => by simp [HsSet.member, HsSet.empty]
  have := scan_e g ty a.items HsSet.empty [] h0
  have hp := pre_e (oracleE g ty).codeVariables a.items []
  simp only [List.length_nil, List.nil_append, List.filterMap_nil] at hp
  rw [hp, ← this]
  rfl

theorem zipWithFrom_eq {α β : Type} (f : Int → α → β) : ∀ (n : Nat) (xs : List α),
    HsList.zipWithFrom f (n : Int) xs = (PegHs.LabelCheck.indexed n xs).map (fun p => f p.1 p.2)
  | _, [] => rfl
  | n, x :: xs => by
    simp only [HsList.zipWithFrom, PegHs.LabelCheck.indexed, List.map_cons]
    rw [← zipWithFrom_eq f (n + 1) xs]
    rfl

theorem show_e (k : Nat) : HsText.pack (HsInt.«show» (Int.ofNat k)) = toString k := by
  have := CheckBridgeValues.showT_eq k
  simpa [CheckTranslated.showT, CheckGroups.showT] using this

theorem memoised_e (a : CheckTranslated.Analysis) (r : CheckGroups.Rule) :
    HsBase.ne (CheckTranslated.ruleMemoisation (G g ty) a (eRule ty r))
      CheckTranslated.Memoisation.NotMemoised = !(g.noMemo.map Prod.snd).contains r.name := by
  have he : HsList.elem (eRule ty r).ruleName
      (List.map CheckTranslated.Located.unLoc (G g ty).grammarNoMemo) =
      (g.noMemo.map Prod.snd).contains r.name := by
    show HsList.elem r.name (List.map CheckTranslated.Located.unLoc (g.noMemo.map eLocated)) = _
    rw [CheckBridgeGroups.elem_eq, List.map_map]
    rfl
  unfold CheckTranslated.ruleMemoisation
  rw [he]
  cases (g.noMemo.map Prod.snd).contains r.name
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false]
    split <;> (try split) <;> rfl
  · rfl

theorem excluded_e (r : CheckGroups.Rule) (k : Nat) :
    HsSet.notMember (HsInt.toInteger (Int.ofNat k))
      (HsSet.fromList (HsList.concatMap (fun ν => match ν with
        | (name, n) => if HsBase.eq (CheckTranslated.Located.unLoc name) (eRule ty r).ruleName then [n] else [])
        (G g ty).grammarNoMemoRepeats)) =
      !((g.noMemoRepeats.filter fun x => x.2.1 == r.name).map fun x => x.2.2).contains k := by
  unfold HsSet.notMember
  rw [hs_member_fromList]
  congr 1
  show (HsList.concatMap _ (g.noMemoRepeats.map eRepeat)).contains (Int.ofNat k) = _
  induction g.noMemoRepeats with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l, n, m⟩ := x
    simp only [List.map_cons, HsList.concatMap, List.flatMap_cons, List.contains_append, List.filter_cons]
    simp only [HsList.concatMap] at ih
    rw [ih]
    by_cases h : n = r.name
    · subst h
      simp [eRepeat, eLocated, HsBase.eq, eRule, CheckTranslated.Located.unLoc, CheckTranslated.Rule.ruleName]
      by_cases hk : k = m
      · simp [hk]
      · have : (k == m) = false := by simpa using hk
        have h2 : decide ((k : Int) = (m : Int)) = false :=
          decide_eq_false (fun e => hk (by omega))
        simp only [this, h2]
    · simp [eRepeat, eLocated, HsBase.eq, eRule, CheckTranslated.Located.unLoc, CheckTranslated.Rule.ruleName, h]

/-- Root ADR 0140: the translated `ruleRepetitions` is the model's, embedded,
for every analysis: `ruleMemoisation g an r /= NotMemoised` reads only
`%nomemo`. -/
theorem ruleRepetitions_e (a : CheckTranslated.Analysis) (an : CheckGroups.Analysis) (r : CheckGroups.Rule) :
    CheckTranslated.ruleRepetitions (G g ty) a (eRule ty r) =
      (CheckGroups.ruleRepetitions (oracleE g ty).codeVariables g an r).map eRep := by
  unfold CheckTranslated.ruleRepetitions CheckGroups.ruleRepetitions
  have halts : HsList.concatMap (fun x => CheckTranslated.ruleRepetitions.alternative_170 x)
      (CheckTranslated.Rule.ruleAlts (eRule ty r)) =
      r.alts.flatMap (CheckGroups.altRepFree (oracleE g ty).codeVariables) := by
    show HsList.concatMap _ (r.alts.map eAlt) = _
    simp only [HsList.concatMap, List.flatMap_map, alternative_e g ty]
  simp only []
  rw [halts, show (1 : Int) = ((1 : Nat) : Int) from rfl, zipWithFrom_eq, List.map_map]
  apply List.map_congr_left
  intro ⟨k, free⟩ _
  simp only [Function.comp, CheckTranslated.ruleRepetitions.repetition_166, eRep, HsText.append,
    HsBase.and, memoised_e g ty a r, String.append_assoc]
  rw [show ((k : Nat) : Int) = Int.ofNat k from rfl, show_e, excluded_e g ty r k, Bool.and_assoc]
  rfl

theorem lookup_zipFrom_e : ∀ (L : List CheckGroups.Repetition) (n k : Nat),
    HsList.lookup (Int.ofNat k) (HsList.zipFrom (n : Int) (L.map eRep)) =
      ((PegHs.LabelCheck.indexed n L).lookup k).map eRep
  | [], _, _ => rfl
  | x :: xs, n, k => by
    simp only [List.map_cons, HsList.zipFrom, HsList.lookup, PegHs.LabelCheck.indexed, List.lookup]
    by_cases h : k = n
    · subst h; simp
    · have h1 : ((n : Int) == Int.ofNat k) = false := by simp; omega
      have h2 : (k == n) = false := by simpa using h
      simp only [h1, h2, Bool.false_eq_true, ite_false]
      have := lookup_zipFrom_e xs (n + 1) k
      simpa using this

theorem noMemoRepeatError_e (n : Nat) (fr : CheckGroups.Rule) (name : String) (k : Nat) :
    CheckTranslated.checkRules.noMemoRepeatError_393 n (G g ty) (eRule ty fr) name (Int.ofNat k) =
      CheckGroups.noMemoRepeatError (oracleE g ty).codeVariables g
        (CheckGroups.analysisOf g fr (oracleE g ty)) name k := by
  unfold CheckTranslated.checkRules.noMemoRepeatError_393 CheckGroups.noMemoRepeatError
  simp only []
  rw [CheckBridgeFix.lookup_ruleMap]
  cases CheckGroups.lookupRule g.rules name with
  | none => simp [HsText.append, String.append_assoc]
  | some r =>
    simp only [Option.map_some]
    have hw : CheckTranslated.checkRules.withoutOverrides_392 (G g ty) =
        G { g with noMemoRepeats := [] } ty := rfl
    rw [hw, ruleRepetitions_e { g with noMemoRepeats := [] } ty _
      (CheckGroups.analysisOf g fr (oracleE g ty)) r,
      show (1 : Int) = ((1 : Nat) : Int) from rfl, lookup_zipFrom_e]
    have ho : (oracleE { g with noMemoRepeats := [] } ty).codeVariables = (oracleE g ty).codeVariables := rfl
    rw [ho]
    cases (PegHs.LabelCheck.indexed 1 (CheckGroups.ruleRepetitions (oracleE g ty).codeVariables
      { g with noMemoRepeats := [] } (CheckGroups.analysisOf g fr (oracleE g ty)) r)).lookup k with
    | none =>
      simp only [Option.map_none, HsText.append, show_e, CheckGroups.showT, String.append_assoc]
    | some rep =>
      cases hm : rep.memoised <;>
        simp [eRep, HsBase.not, hm, HsText.append, String.append_assoc,
          CheckTranslated.Repetition.repetitionMemoised, CheckTranslated.Repetition.repetitionName]

/-- The repetitions excluded from memoisation (ADR 0129, root ADR 0140): the
group of the translation is the model's, embedded. -/
theorem nomemoRepeatErrors_e (n : Nat) (fr : CheckGroups.Rule) :
    CheckTranslated.checkRules.nomemoRepeatErrors_387 n (G g ty) (eRule ty fr) =
      (CheckGroups.nomemoRepeatErrors (oracleE g ty).codeVariables g
        (CheckGroups.analysisOf g fr (oracleE g ty))).map eDiag := by
  unfold CheckTranslated.checkRules.nomemoRepeatErrors_387 CheckGroups.nomemoRepeatErrors
  show HsList.concatMap _ (g.noMemoRepeats.map eRepeat) = _
  induction g.noMemoRepeats with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨l, name, k⟩ := x
    simp only [List.map_cons, HsList.concatMap, List.flatMap_cons, List.filterMap_cons] at ih ⊢
    rw [ih]
    simp only [eRepeat, eLocated]
    rw [noMemoRepeatError_e g ty n fr name k]
    cases CheckGroups.noMemoRepeatError (oracleE g ty).codeVariables g
      (CheckGroups.analysisOf g fr (oracleE g ty)) name k <;> simp [eDiag_diag]



/-- The fuel from which `errors` agrees with the model. -/
def bound (fr : CheckGroups.Rule) : Nat := CheckBridgeFix.reachBound g fr + g.rules.length + 2

/-- The sixteen groups of `errors`, concatenated. -/
theorem errors_e (hnodup : (g.rules.map (·.name)).Nodup) (fr : CheckGroups.Rule) (n : Nat) (hn : bound g fr ≤ n) :
    CheckTranslated.checkRules.errors_262 n (G g ty) (eRule ty fr) =
      (CheckGroups.errors g fr (oracleE g ty)).map eDiag := by
  unfold bound at hn
  unfold CheckTranslated.checkRules.errors_262
  rw [undefinedErrors_e, arityErrors_e, entryErrors_e, reachabilityErrors_e g ty fr n (by omega),
    repetitionErrors_e g ty n (by omega), altErrors_e, bindingReferenceErrors_e, constructorErrors_e,
    paramLrErrors_e g ty hnodup n (by omega), CheckBridgeGroups.syntaxNameErrors_e, hygieneErrors_e,
    CheckBridgeGroups.languageErrors_e, nomemoErrors_e g ty hnodup n (by omega),
    nomemoRepeatErrors_e g ty n fr, syntaxErrors_e, recoverErrors_e]
  simp only [CheckGroups.errors, CheckGroups.groups, HsList.append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.map_append]

/-- The six groups of `libraryErrors`, concatenated. -/
theorem libraryErrors_e (hnodup : (g.rules.map (·.name)).Nodup) (n : Nat) (hn : g.rules.length + 2 ≤ n) :
    CheckTranslated.checkRules.libraryErrors_244 n (G g ty) = (CheckGroups.libraryErrors g (oracleE g ty)).map eDiag := by
  unfold CheckTranslated.checkRules.libraryErrors_244
  rw [undefinedErrors_e, arityErrors_e, repetitionErrors_e g ty n hn, altErrors_e, bindingReferenceErrors_e,
    paramLrErrors_e g ty hnodup n hn]
  simp only [CheckGroups.libraryErrors, CheckGroups.libraryGroups, HsList.append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.map_append]

end Groups

/-! ## check and checkLibrary -/

theorem errs_match (L : List Diagnostic) (a : CheckTranslated.Analysis) (b : CheckGroups.Analysis) :
    errs (match L.map eDiag with
      | [] => (Except.ok a : Except (List CheckTranslated.Diagnostic) CheckTranslated.Analysis)
      | es => Except.error es) =
      (errs (match L with
        | [] => (Except.ok b : Except (List Diagnostic) CheckGroups.Analysis)
        | es => Except.error es)).map (·.map eDiag) := by
  cases L <;> rfl

theorem checkRules_e (g : CheckGroups.Grammar) (ty : String → String) (hnodup : (g.rules.map (·.name)).Nodup)
    (root : Bool) (fr : CheckGroups.Rule) (n : Nat) (hn : bound g fr ≤ n) :
    errs (CheckTranslated.checkRules n root (eGrammar g ty) (eRule ty fr)) =
      (errs (CheckGroups.checkRules root g fr (oracleE g ty))).map (·.map eDiag) := by
  have hn' : g.rules.length + 2 ≤ n := by unfold bound at hn; omega
  unfold CheckTranslated.checkRules CheckGroups.checkRules
  cases root
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [libraryErrors_e g ty hnodup n hn', sortOnOrd_eDiag]
    exact errs_match _ _ _
  · simp only [↓reduceIte]
    rw [errors_e g ty hnodup fr n hn, sortOnOrd_eDiag]
    exact errs_match _ _ _

/-- `check`: the translation rejects with the model's diagnostics, embedded, from some fuel on. -/
theorem check_translated (g : CheckGroups.Grammar) (ty : String → String)
    (hnodup : (g.rules.map (·.name)).Nodup) :
    Eventually (fun n => errs (CheckTranslated.check n (eGrammar g ty)) =
      (errs (CheckGroups.check g (oracleE g ty))).map (·.map eDiag)) := by
  have hL : (eGrammar g ty).grammarLibrary = g.library.map eLoc := rfl
  have hR : (eGrammar g ty).grammarRules = g.rules.map (eRule ty) := rfl
  unfold CheckTranslated.check CheckGroups.check
  rw [hL, hR]
  cases g.library with
  | some _ => exact Eventually.of fun _ => rfl
  | none =>
    cases hr : g.rules with
    | nil => exact Eventually.of fun _ => rfl
    | cons fr rs => exact ⟨bound g fr, fun n hn => checkRules_e g ty hnodup true fr n hn⟩

/-- `checkLibrary`: the translated diagnostics are the model's, embedded, from some fuel on. -/
theorem checkLibrary_translated (g : CheckGroups.Grammar) (ty : String → String)
    (hnodup : (g.rules.map (·.name)).Nodup) :
    Eventually (fun n => CheckTranslated.checkLibrary n (eGrammar g ty) =
      (CheckGroups.checkLibrary g (oracleE g ty)).map eDiag) := by
  have hR : (eGrammar g ty).grammarRules = g.rules.map (eRule ty) := rfl
  unfold CheckTranslated.checkLibrary CheckGroups.checkLibrary
  rw [hR]
  cases hr : g.rules with
  | nil => exact Eventually.of fun _ => rfl
  | cons fr rs =>
    refine ⟨bound g fr, fun n hn => ?_⟩
    have h := checkRules_e g ty hnodup false fr n hn
    simp only [List.map_cons]
    revert h
    cases CheckTranslated.checkRules n false (eGrammar g ty) (eRule ty fr) <;>
      cases CheckGroups.checkRules false g fr (oracleE g ty) <;> simp [errs, HsEither.either, HsBase.id, HsBase.const]

/-- The translation rejects exactly when the model rejects, from some fuel on. -/
theorem check_ok_iff_translated (g : CheckGroups.Grammar) (ty : String → String)
    (hnodup : (g.rules.map (·.name)).Nodup) :
    Eventually (fun n => (errs (CheckTranslated.check n (eGrammar g ty))).isNone ↔
      (errs (CheckGroups.check g (oracleE g ty))).isNone) :=
  (check_translated g ty hnodup).mono fun n h => by rw [h]; simp

/-- A rejection of the translation has at least one diagnostic, from some fuel on. -/
theorem check_error_ne_nil_translated (g : CheckGroups.Grammar) (ty : String → String)
    (hnodup : (g.rules.map (·.name)).Nodup) :
    Eventually (fun n => ∀ ds, errs (CheckTranslated.check n (eGrammar g ty)) = some ds → ds ≠ []) :=
  (check_translated g ty hnodup).mono fun n h ds hds => by
    rw [h] at hds
    cases hm : CheckGroups.check g (oracleE g ty) with
    | ok _ => rw [hm] at hds; simp [errs] at hds
    | error es =>
      rw [hm] at hds
      simp only [errs, Option.map_some, Option.some.injEq] at hds
      subst hds
      simpa using CheckGroups.check_error_ne_nil g (oracleE g ty) hm

/-- Root ADR 0140 I4: on every grammar of the model, `%nomemo-repeat` and
`%highlight` included (the embedding carries both), the translated `check`
rejects with the model's diagnostics, embedded, from some fuel on. -/
theorem adr0140_i4_check_with_directives (g : CheckGroups.Grammar) (ty : String → String)
    (hnodup : (g.rules.map (·.name)).Nodup) :
    Eventually (fun n => errs (CheckTranslated.check n (eGrammar g ty)) =
      (errs (CheckGroups.check g (oracleE g ty))).map (·.map eDiag)) :=
  check_translated g ty hnodup

/-- The row of the boundary table of root ADR 0140 for I4: a grammar with
`%nomemo-repeat Foo 1` and `%highlight Foo keyword`. -/
theorem adr0140_i4_row :
    Eventually (fun n =>
      errs (CheckTranslated.check n
        (eGrammar (CheckGroups.adr0140Grammar [] [(⟨0, 2, 16⟩, "Foo", 1)] [(⟨0, 3, 12⟩, "Foo")] [])
          (fun _ => "()"))) =
      (errs (CheckGroups.check (CheckGroups.adr0140Grammar [] [(⟨0, 2, 16⟩, "Foo", 1)] [(⟨0, 3, 12⟩, "Foo")] [])
        (oracleE (CheckGroups.adr0140Grammar [] [(⟨0, 2, 16⟩, "Foo", 1)] [(⟨0, 3, 12⟩, "Foo")] [])
          (fun _ => "()")))).map (·.map eDiag)) :=
  adr0140_i4_check_with_directives _ _ (by simp [CheckGroups.adr0140Grammar])

end PegHs.CheckTranslatedProof
