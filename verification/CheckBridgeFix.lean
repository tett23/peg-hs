import CheckBridge
import HsGraphProof

/-!
The translation of the fixed points and graphs of Peg.Grammar.Check
(CheckTranslated) against the model CheckGroupsModel, on embedded values.
A translated set agrees with a model list when they have the same members
(`SetEq`); a translated recovery map agrees with the model's recovery list
when every lookup finds what `findLast` finds (`RecRel`).

- Nullability (`exprNullableWith_e`, `seqNullableWith_e`, `exprNullable_e`)
  and the left calls of a sequence (`leftCalls_e`) are equal.
- The errors of repetitions are the embedded errors of the model
  (`repetitionErrors_e`).
- The loop of `nullableRulesWith` (and `nullableRules`) agrees from fuel
  `rules.length + 2` on (`nullableRulesWith_e`, `nullableRules_e`).
- For rules with distinct names, the rules in left recursion that
  `stronglyConnComp` gives agree with the model's from fuel
  `rules.length + 2` on (`leftRecursiveRules_e`, through
  `HsGraphProof.stronglyConnComp_cyclic` and
  `CheckGroups.mem_leftRecursiveRules_iff`); `lr_e` applies it to the
  recovery map that checkRules builds (`recRel_grammar`).
- The reachable rules of checkRules agree with the model's `reachable` from
  fuel `reachBound g fr` on, without a hypothesis on the names
  (`reachable_e`, `member_reachable_iff`).
-/

namespace PegHs.CheckBridgeFix

open PegHs.LabelCheck (Loc Expr Item Diagnostic findLast)
open PegHs.CheckBridge

/-- A translated set and a model set read by `contains`: the same members. -/
def SetEq (s : HsSet String) (l : List String) : Prop := ∀ x, HsSet.member x s = l.contains x

/-- A translated recovery map and the model's recovery list: the same lookups. -/
def RecRel (rec : HsMap String String) (lrec : CheckGroups.Recovery) : Prop :=
  ∀ l, HsMap.lookup l rec = findLast lrec l

theorem string_null (t : String) : HsText.null t = t.isEmpty := by
  apply Bool.eq_iff_iff.2
  simp [HsText.null, List.isEmpty_iff, String.isEmpty_iff]

theorem exprNullableWith_go (rec : HsMap String String) (kt : HsSet String) (e : CheckTranslated.Expr) :
    CheckTranslated.exprNullableWith rec kt e = CheckTranslated.exprNullableWith.go_495 rec kt e := by
  rw [CheckTranslated.exprNullableWith]

mutual
theorem go409_e {rec : HsMap String String} {lrec : CheckGroups.Recovery} {kt : HsSet String}
    {km : List String} (hr : RecRel rec lrec) (hk : SetEq kt km) :
    ∀ e : Expr, CheckTranslated.exprNullableWith.go_495 rec kt (eExpr e) =
      CheckGroups.exprNullableWith lrec km e
  | .lit t w => by
    simp [eExpr, CheckTranslated.exprNullableWith.go_495, CheckGroups.exprNullableWith, string_null]
  | .cls .. | .any | .star _ | .opt _ | .and _ | .not _ | .pred .. | .template .. => by
    simp [eExpr, CheckTranslated.exprNullableWith.go_495, CheckGroups.exprNullableWith]
  | .ref l n as => by
    simp [eExpr, CheckTranslated.exprNullableWith.go_495, CheckGroups.exprNullableWith, hk n]
  | .group alts => by
    simp only [eExpr, CheckTranslated.exprNullableWith.go_495, CheckGroups.exprNullableWith]
    exact altsNullable_e hr hk alts
  | .plus x | .capture x | .discard x => by
    simp only [eExpr, CheckTranslated.exprNullableWith.go_495, CheckGroups.exprNullableWith]
    exact go409_e hr hk x
  | .label l x n => by
    simp only [eExpr, CheckTranslated.exprNullableWith.go_495, CheckGroups.exprNullableWith,
      go409_e hr hk x, hr n, HsBase.or]
    cases findLast lrec n with
    | none => simp [HsBase.maybe]
    | some r => simp only [HsBase.maybe]; rw [hk r]

theorem seqNullable_e {rec : HsMap String String} {lrec : CheckGroups.Recovery} {kt : HsSet String}
    {km : List String} (hr : RecRel rec lrec) (hk : SetEq kt km) :
    ∀ is : List Item, CheckTranslated.seqNullableWith rec kt (eItems is) =
      CheckGroups.seqNullableWith lrec km is
  | [] => by simp [eItems, CheckTranslated.seqNullableWith, CheckGroups.seqNullableWith, HsList.all]
  | (l, b, e) :: is => by
    have h1 := go409_e hr hk e
    have h2 := seqNullable_e hr hk is
    simp only [CheckTranslated.seqNullableWith, HsList.all] at h2 ⊢
    simp only [eItems, List.all_cons, h2, CheckGroups.seqNullableWith]
    rw [← h1, exprNullableWith_go]; rfl

theorem altsNullable_e {rec : HsMap String String} {lrec : CheckGroups.Recovery} {kt : HsSet String}
    {km : List String} (hr : RecRel rec lrec) (hk : SetEq kt km) :
    ∀ as : List (List Item), HsList.any (fun a => CheckTranslated.seqNullableWith rec kt a) (eAlts as) =
      CheckGroups.altsNullableWith lrec km as
  | [] => by simp [eAlts, HsList.any, CheckGroups.altsNullableWith]
  | a :: as => by
    have h1 := seqNullable_e hr hk a
    have h2 := altsNullable_e hr hk as
    simp only [HsList.any] at h2
    simp only [eAlts, HsList.any, List.any_cons, h1, h2, CheckGroups.altsNullableWith]
end

/-! ## Left calls -/

mutual
theorem elc_e {rec : HsMap String String} {lrec : CheckGroups.Recovery} {kt : HsSet String}
    {km : List String} (hr : RecRel rec lrec) (hk : SetEq kt km) :
    ∀ e : Expr, CheckTranslated.leftCalls.exprLeftCalls_543 rec kt (eExpr e) =
      CheckGroups.exprLeftCalls lrec km e
  | .ref l n as => by
    simp [eExpr, CheckTranslated.leftCalls.exprLeftCalls_543, CheckGroups.exprLeftCalls]
  | .lit .. | .cls .. | .any | .pred .. | .template .. => by
    simp [eExpr, CheckTranslated.leftCalls.exprLeftCalls_543, CheckGroups.exprLeftCalls]
  | .group alts => by
    simp only [eExpr, CheckTranslated.leftCalls.exprLeftCalls_543, CheckGroups.exprLeftCalls]
    exact elcAlts_e hr hk alts
  | .star x | .plus x | .opt x | .and x | .not x | .capture x | .discard x => by
    simp only [eExpr, CheckTranslated.leftCalls.exprLeftCalls_543, CheckGroups.exprLeftCalls]
    exact elc_e hr hk x
  | .label l x n => by
    simp only [eExpr, CheckTranslated.leftCalls.exprLeftCalls_543, CheckGroups.exprLeftCalls,
      elc_e hr hk x, hr n, HsList.append]
    cases findLast lrec n <;> simp [HsBase.maybe, HsList.pure]

theorem go453_e {rec : HsMap String String} {lrec : CheckGroups.Recovery} {kt : HsSet String}
    {km : List String} (hr : RecRel rec lrec) (hk : SetEq kt km) :
    ∀ is : List Item, CheckTranslated.leftCalls.go_539 rec kt (eItems is) =
      CheckGroups.exprLeftCalls.go lrec km is
  | [] => by simp [eItems, CheckTranslated.leftCalls.go_539, CheckGroups.exprLeftCalls.go]
  | (l, b, e) :: is => by
    simp only [eItems, CheckTranslated.leftCalls.go_539, CheckGroups.exprLeftCalls.go,
      CheckTranslated.Item.itemExpr, HsList.append, exprNullableWith_go]
    rw [elc_e hr hk e, go409_e hr hk e, go453_e hr hk is]

theorem elcAlts_e {rec : HsMap String String} {lrec : CheckGroups.Recovery} {kt : HsSet String}
    {km : List String} (hr : RecRel rec lrec) (hk : SetEq kt km) :
    ∀ as : List (List Item), HsList.concatMap (fun a => CheckTranslated.leftCalls.go_539 rec kt a) (eAlts as) =
      CheckGroups.exprLeftCalls.alts lrec km as
  | [] => by simp [eAlts, HsList.concatMap, CheckGroups.exprLeftCalls.alts]
  | a :: as => by
    have h2 := elcAlts_e hr hk as
    simp only [HsList.concatMap] at h2
    simp only [eAlts, HsList.concatMap, List.flatMap_cons, h2, go453_e hr hk a,
      CheckGroups.exprLeftCalls.alts]
end

/-- Item 2: the left calls of a sequence. -/
theorem leftCalls_e {rec : HsMap String String} {lrec : CheckGroups.Recovery} {kt : HsSet String}
    {km : List String} (hr : RecRel rec lrec) (hk : SetEq kt km) (is : List Item) :
    CheckTranslated.leftCalls rec kt (eItems is) = CheckGroups.leftCalls lrec km is := by
  simp only [CheckTranslated.leftCalls, CheckGroups.leftCalls]
  exact go453_e hr hk is

/-! ## Nullability, stated on the entry points -/

/-- Item 1: `exprNullableWith`. -/
theorem exprNullableWith_e {rec : HsMap String String} {lrec : CheckGroups.Recovery} {kt : HsSet String}
    {km : List String} (hr : RecRel rec lrec) (hk : SetEq kt km) (e : Expr) :
    CheckTranslated.exprNullableWith rec kt (eExpr e) = CheckGroups.exprNullableWith lrec km e := by
  rw [exprNullableWith_go]; exact go409_e hr hk e

/-- Item 1: `seqNullableWith`. -/
theorem seqNullableWith_e {rec : HsMap String String} {lrec : CheckGroups.Recovery} {kt : HsSet String}
    {km : List String} (hr : RecRel rec lrec) (hk : SetEq kt km) (is : List Item) :
    CheckTranslated.seqNullableWith rec kt (eItems is) = CheckGroups.seqNullableWith lrec km is :=
  seqNullable_e hr hk is

theorem recRel_empty : RecRel HsMap.empty [] := by
  intro l; simp [HsMap.lookup, HsMap.empty, findLast]

/-- Item 1: `exprNullable`, with the empty recovery. -/
theorem exprNullable_e {kt : HsSet String} {km : List String} (hk : SetEq kt km) (e : Expr) :
    CheckTranslated.exprNullable kt (eExpr e) = CheckGroups.exprNullable km e := by
  simp only [CheckTranslated.exprNullable, CheckGroups.exprNullable]
  exact exprNullableWith_e recRel_empty hk e

/-! ## Repetitions -/

mutual
theorem exprErrs_e {kt : HsSet String} {km : List String} (hk : SetEq kt km) :
    ∀ (l : Loc) (e : Expr), CheckTranslated.repetitionErrors.exprErrs_516 kt (eLoc l) (eExpr e) =
      (CheckGroups.repExprErrs km l e).map eDiag
  | l, .star x | l, .plus x => by
    simp only [eExpr, CheckTranslated.repetitionErrors.exprErrs_516,
      CheckTranslated.repetitionErrors.rep_527, CheckGroups.repExprErrs, exprNullable_e hk x,
      exprErrs_e hk l x]
    cases CheckGroups.exprNullable km x <;> simp [eDiag, CheckGroups.diag]
  | l, .opt x | l, .and x | l, .not x | l, .capture x | l, .discard x | l, .label _ x _ => by
    simp only [eExpr, CheckTranslated.repetitionErrors.exprErrs_516, CheckGroups.repExprErrs]
    exact exprErrs_e hk l x
  | l, .group alts => by
    simp only [eExpr, CheckTranslated.repetitionErrors.exprErrs_516, CheckGroups.repExprErrs]
    exact altsErrs_e hk alts
  | l, .lit .. | l, .cls .. | l, .any | l, .ref .. | l, .pred .. | l, .template .. => by
    simp [eExpr, CheckTranslated.repetitionErrors.exprErrs_516, CheckGroups.repExprErrs]

theorem seqErrs_e {kt : HsSet String} {km : List String} (hk : SetEq kt km) :
    ∀ is : List Item, CheckTranslated.repetitionErrors.seqErrs_515 kt (eItems is) =
      (CheckGroups.repExprErrs.seq km is).map eDiag
  | [] => by simp [eItems, CheckTranslated.repetitionErrors.seqErrs_515, HsList.concatMap,
      CheckGroups.repExprErrs.seq]
  | (l, b, e) :: is => by
    have h2 := seqErrs_e hk is
    simp only [CheckTranslated.repetitionErrors.seqErrs_515, HsList.concatMap] at h2 ⊢
    simp only [eItems, List.flatMap_cons, h2, CheckGroups.repExprErrs.seq, List.map_append]
    rw [← exprErrs_e hk l e]; rfl

theorem altsErrs_e {kt : HsSet String} {km : List String} (hk : SetEq kt km) :
    ∀ as : List (List Item), HsList.concatMap (fun a => CheckTranslated.repetitionErrors.seqErrs_515 kt a) (eAlts as) =
      (CheckGroups.repExprErrs.alts km as).map eDiag
  | [] => by simp [eAlts, HsList.concatMap, CheckGroups.repExprErrs.alts]
  | a :: as => by
    have h2 := altsErrs_e hk as
    simp only [HsList.concatMap] at h2
    simp only [eAlts, HsList.concatMap, List.flatMap_cons, h2, seqErrs_e hk a,
      CheckGroups.repExprErrs.alts, List.map_append]
end

/-- Item 3: the errors of repetitions of a rule. -/
theorem repetitionErrors_e (ty : String → String) {kt : HsSet String} {km : List String}
    (hk : SetEq kt km) (r : CheckGroups.Rule) :
    CheckTranslated.repetitionErrors kt (eRule ty r) = (CheckGroups.repetitionErrors km r).map eDiag := by
  simp only [CheckTranslated.repetitionErrors, CheckGroups.repetitionErrors, eRule, HsList.concatMap,
    CheckTranslated.Rule.ruleAlts, List.flatMap_map, List.map_flatMap]
  congr 1
  funext a
  exact seqErrs_e hk a.items

/-! ## Sets -/

theorem member_fromList (xs : List String) (x : String) :
    HsSet.member x (HsSet.fromList xs) = xs.contains x := by
  apply Bool.eq_iff_iff.2
  rw [CheckTranslated.HsSet.member_iff, CheckTranslated.HsSet.mem_fromList]
  simp

theorem member_empty (x : String) : HsSet.member x (HsSet.empty : HsSet String) = false := by
  simp [HsSet.member, HsSet.empty]

/-- Equality of sets in the translation is extensional. -/
theorem eq_set_iff (s t : HsSet String) :
    HsBase.eq s t = true ↔ ∀ x, HsSet.member x s = HsSet.member x t := by
  simp only [HsBase.eq, BEq.beq, HsSet.beq, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩ x
    apply Bool.eq_iff_iff.2
    constructor
    · intro hx
      exact h1 x ((CheckTranslated.HsSet.member_iff).1 hx)
    · intro hx
      exact h2 x ((CheckTranslated.HsSet.member_iff).1 hx)
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [← h]; exact (CheckTranslated.HsSet.member_iff).2 hx
    · rw [h]; exact (CheckTranslated.HsSet.member_iff).2 hx

theorem setEq_true_iff (a b : List String) :
    PegHs.LabelCheck.setEq a b = true ↔ ∀ x, a.contains x = b.contains x := by
  simp only [PegHs.LabelCheck.setEq, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩ x
    apply Bool.eq_iff_iff.2
    constructor
    · intro hx; exact h1 x (by simpa using hx)
    · intro hx; exact h2 x (by simpa using hx)
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [← h]; simpa using hx
    · rw [h]; simpa using hx

/-! ## The loop of nullableRulesWith -/

theorem ruleName_e (ty : String → String) (r : CheckGroups.Rule) :
    CheckTranslated.Rule.ruleName (eRule ty r) = r.name := rfl

theorem ruleAlts_e (ty : String → String) (r : CheckGroups.Rule) :
    CheckTranslated.Rule.ruleAlts (eRule ty r) = r.alts.map eAlt := rfl

theorem altItems_e (a : CheckGroups.Alt) : CheckTranslated.Alt.altItems (eAlt a) = eItems a.items := rfl

/-- The step of the translated loop. -/
def stepT (rec : HsMap String String) (rules : List CheckTranslated.Rule) (known : HsSet String) : HsSet String :=
  HsSet.fromList (HsList.concatMap (fun r =>
    if HsList.any (fun a => CheckTranslated.seqNullableWith rec known (CheckTranslated.Alt.altItems a))
      (CheckTranslated.Rule.ruleAlts r) then [CheckTranslated.Rule.ruleName r] else []) rules)

theorem go393_succ (fuel : Nat) (rec : HsMap String String) (rules : List CheckTranslated.Rule)
    (known : HsSet String) :
    CheckTranslated.nullableRulesWith.go_479 (fuel + 1) rec rules known =
      if HsBase.eq (stepT rec rules known) known then known
      else CheckTranslated.nullableRulesWith.go_479 fuel rec rules (stepT rec rules known) := by
  rw [CheckTranslated.nullableRulesWith.go_479]; rfl

theorem stepT_e (ty : String → String) {rec : HsMap String String} {lrec : CheckGroups.Recovery}
    (hr : RecRel rec lrec) (rules : List CheckGroups.Rule) {kt : HsSet String} {km : List String}
    (hk : SetEq kt km) : SetEq (stepT rec (rules.map (eRule ty)) kt) (CheckGroups.nullStepWith lrec rules km) := by
  intro x
  rw [stepT, member_fromList]
  apply Bool.eq_iff_iff.2
  simp only [HsList.concatMap, HsList.any, List.flatMap_map, ruleAlts_e, ruleName_e, List.any_map,
    Function.comp_def, altItems_e, seqNullableWith_e hr hk, CheckGroups.nullStepWith,
    List.contains_iff_mem, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, hr, hx⟩
    split at hx
    · rename_i h; simp at hx; exact ⟨r, ⟨hr, h⟩, hx.symm⟩
    · simp at hx
  · rintro ⟨r, ⟨hr, h⟩, rfl⟩
    exact ⟨r, hr, by simp [h]⟩

theorem setEq_trans {s : HsSet String} {a b : List String} (h : SetEq s a)
    (hab : ∀ x, a.contains x = b.contains x) : SetEq s b := fun x => (h x).trans (hab x)

/-- The number of rule names not yet known: the measure of the model's loop. -/
def missingOf (rules : List CheckGroups.Rule) (km : List String) : Nat :=
  ((rules.map (·.name)).filter (fun x => !km.contains x)).length

theorem go393_e (ty : String → String) {rec : HsMap String String} {lrec : CheckGroups.Recovery}
    (hr : RecRel rec lrec) (rules : List CheckGroups.Rule) :
    ∀ (km : List String) (h : PegHs.LabelCheck.Sub km (CheckGroups.nullStepWith lrec rules km))
      (kt : HsSet String) (n : Nat), SetEq kt km → missingOf rules km + 2 ≤ n →
      SetEq (CheckTranslated.nullableRulesWith.go_479 n rec (rules.map (eRule ty)) kt)
        (CheckGroups.nullableGoWith lrec rules km h) := by
  intro km h
  fun_induction CheckGroups.nullableGoWith lrec rules km h with
  | case1 km h next hne =>
    intro kt n hk hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hs := stepT_e ty hr rules hk
    have hnk := (setEq_true_iff _ _).1 hne
    have hs' : SetEq (stepT rec (rules.map (eRule ty)) kt) km := setEq_trans hs hnk
    rw [go393_succ]
    split
    · exact hk
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [go393_succ]
      have hs2 := setEq_trans (stepT_e ty hr rules hs') hnk
      have heq : HsBase.eq (stepT rec (rules.map (eRule ty)) (stepT rec (rules.map (eRule ty)) kt))
          (stepT rec (rules.map (eRule ty)) kt) = true :=
        (eq_set_iff _ _).2 (fun x => (hs2 x).trans (hs' x).symm)
      simp only [heq, ↓reduceIte]
      exact hs'
  | case2 km h next hne ih =>
    intro kt n hk hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hs := stepT_e ty hr rules hk
    have hlt : missingOf rules next < missingOf rules km := by
      unfold missingOf
      exact PegHs.LabelCheck.missing_lt (names := rules.map (·.name)) h
        (CheckGroups.nullStepWith_names lrec rules km) (by simpa using hne)
    rw [go393_succ]
    have hne' : HsBase.eq (stepT rec (rules.map (eRule ty)) kt) kt = false := by
      cases hb : HsBase.eq (stepT rec (rules.map (eRule ty)) kt) kt
      · rfl
      · exfalso
        have := (eq_set_iff _ _).1 hb
        exact hne ((setEq_true_iff _ _).2 (fun x => ((hs x).symm.trans (this x)).trans (hk x)))
    simp only [hne', Bool.false_eq_true, ↓reduceIte]
    exact ih _ _ hs (by omega)

/-- Item 4: the nullable rules, from fuel `rules.length + 2` on. -/
theorem nullableRulesWith_e (ty : String → String) {rec : HsMap String String} {lrec : CheckGroups.Recovery}
    (hr : RecRel rec lrec) (rules : List CheckGroups.Rule) (n : Nat) (hn : rules.length + 2 ≤ n) :
    SetEq (CheckTranslated.nullableRulesWith n rec (rules.map (eRule ty)))
      (CheckGroups.nullableRulesWith lrec rules) := by
  simp only [CheckTranslated.nullableRulesWith, CheckGroups.nullableRulesWith]
  apply go393_e ty hr rules
  · intro x; simp [member_empty]
  · have : missingOf rules [] ≤ rules.length :=
      Nat.le_trans (List.length_filter_le _ _) (by simp)
    omega

theorem nullableRulesWith_eventually (ty : String → String) {rec : HsMap String String}
    {lrec : CheckGroups.Recovery} (hr : RecRel rec lrec) (rules : List CheckGroups.Rule) :
    Eventually (fun n => SetEq (CheckTranslated.nullableRulesWith n rec (rules.map (eRule ty)))
      (CheckGroups.nullableRulesWith lrec rules)) :=
  ⟨rules.length + 2, nullableRulesWith_e ty hr rules⟩

/-- Item 4: `nullableRules`, with the empty recovery. -/
theorem nullableRules_e (ty : String → String) (rules : List CheckGroups.Rule) (n : Nat)
    (hn : rules.length + 2 ≤ n) :
    SetEq (CheckTranslated.nullableRules n (rules.map (eRule ty))) (CheckGroups.nullableRules rules) :=
  nullableRulesWith_e ty recRel_empty rules n hn

theorem nullableRules_eventually (ty : String → String) (rules : List CheckGroups.Rule) :
    Eventually (fun n => SetEq (CheckTranslated.nullableRules n (rules.map (eRule ty)))
      (CheckGroups.nullableRules rules)) :=
  ⟨rules.length + 2, nullableRules_e ty rules⟩

/-! ## Left recursion -/

theorem mem_insertSorted (x y : String) : ∀ l : List String, x ∈ HsSet.insertSorted y l ↔ x = y ∨ x ∈ l
  | [] => by simp [HsSet.insertSorted]
  | z :: zs => by
    unfold HsSet.insertSorted
    split
    · simp
    · simp only [List.mem_cons, mem_insertSorted x y zs]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem mem_toList (s : HsSet String) (x : String) : x ∈ HsSet.toList s ↔ x ∈ s.elems := by
  unfold HsSet.toList
  induction s.elems with
  | nil => simp
  | cons y ys ih => simp only [List.foldr_cons, mem_insertSorted, ih, List.mem_cons]

theorem nodup_map_inj {α : Type} (f : α → String) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | z :: zs, hn, x, y, hx, hy, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd ⟨y, hy, he.symm⟩ hn.1
    · exact absurd ⟨x, hx, he⟩ hn.1
    · exact nodup_map_inj f hn.2 hx hy he

theorem foldl_findLast_isSome {β : Type} (k : String) : ∀ (xs : List (String × β)) (acc : Option β),
    (xs.foldl (fun acc p => if p.1 == k then some p.2 else acc) acc).isSome =
      (acc.isSome || (xs.map (·.1)).contains k)
  | [], acc => by simp
  | (a, b) :: xs, acc => by
    simp only [List.foldl_cons, foldl_findLast_isSome k xs, List.map_cons, List.contains_cons]
    by_cases h : a = k
    · subst h; simp
    · have : (a == k) = false := by simpa using h
      have h' : (k == a) = false := by simpa using Ne.symm h
      simp [this, h']

theorem findLast_isSome {β : Type} (xs : List (String × β)) (k : String) :
    (findLast xs k).isSome = (xs.map (·.1)).contains k := by
  have := foldl_findLast_isSome k xs none
  simp only [Option.isSome_none, Bool.false_or] at this
  exact this

/-- With distinct names, the rule that a name finds is the rule of that name. -/
theorem findLast_rule_iff {rules : List CheckGroups.Rule} (hnd : (rules.map (·.name)).Nodup)
    (a : String) (r : CheckGroups.Rule) :
    findLast (rules.map (fun r => (r.name, r))) a = some r ↔ r ∈ rules ∧ r.name = a := by
  constructor
  · exact fun h => CheckGroups.lookupRule_mem (rules := rules) h
  · rintro ⟨hr, rfl⟩
    have hs := findLast_isSome (rules.map (fun r => (r.name, r))) r.name
    simp only [List.map_map, Function.comp_def] at hs
    cases hf : findLast (rules.map (fun r => (r.name, r))) r.name with
    | none =>
      have h2 : r.name ∈ rules.map (·.name) := List.mem_map_of_mem hr
      rw [hf] at hs
      simp [h2] at hs
    | some r' =>
      obtain ⟨hr', he⟩ := CheckGroups.lookupRule_mem (rules := rules) hf
      rw [nodup_map_inj (·.name) hnd hr' hr he]

/-- The translated edges of a rule: the model's left calls of its alternatives. -/
theorem mem_edges_e (ty : String → String) {rec : HsMap String String} {lrec : CheckGroups.Recovery}
    (hr : RecRel rec lrec) {kt : HsSet String} {km : List String} (hk : SetEq kt km)
    (r : CheckGroups.Rule) (b : String) :
    b ∈ CheckTranslated.leftRecursiveRules.edges_564 rec kt (eRule ty r) ↔
      b ∈ CheckGroups.edges lrec km r := by
  simp only [CheckTranslated.leftRecursiveRules.edges_564, mem_toList,
    CheckTranslated.HsSet.mem_fromList, CheckGroups.edges, List.mem_eraseDups, HsList.concatMap,
    ruleAlts_e, List.flatMap_map, altItems_e, leftCalls_e hr hk]

theorem concatMap_single {α β : Type} (f : α → β) (l : List α) :
    HsList.concatMap (fun x => [f x]) l = l.map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [HsList.concatMap, List.flatMap_cons, List.map_cons] at ih ⊢; rw [ih]; rfl

theorem cyclic_eq (rec : HsMap String String) (kt : HsSet String) :
    CheckTranslated.leftRecursiveRules.cyclic_566 rec kt =
      HsGraphProof.cyclicNames CheckTranslated.Rule.ruleName
        (CheckTranslated.leftRecursiveRules.edges_564 rec kt) := by
  funext c
  cases c <;> rfl

theorem transGen_iff_plus {R : String → String → Prop} {succ : String → List String}
    (h : ∀ a b, R a b ↔ b ∈ succ a) (a b : String) :
    Relation.TransGen R a b ↔ CheckGroups.Plus succ a b := by
  constructor
  · intro hab
    induction hab with
    | single hab => exact .single ((h _ _).1 hab)
    | tail _ hbc ih => exact .tail ih ((h _ _).1 hbc)
  · intro hab
    induction hab with
    | single hab => exact .single ((h _ _).2 hab)
    | tail _ hbc ih => exact .tail ih ((h _ _).2 hbc)

theorem edge_iff (ty : String → String) {rec : HsMap String String} {lrec : CheckGroups.Recovery}
    (hr : RecRel rec lrec) {kt : HsSet String} (rules : List CheckGroups.Rule)
    (hk : SetEq kt (CheckGroups.nullableRulesWith lrec rules))
    (hnd : (rules.map (·.name)).Nodup) (a b : String) :
    HsGraphProof.Edge (rules.map (eRule ty)) CheckTranslated.Rule.ruleName
        (CheckTranslated.leftRecursiveRules.edges_564 rec kt) a b ↔
      b ∈ CheckGroups.lrSucc lrec rules a := by
  unfold HsGraphProof.Edge
  have hnames : (rules.map (eRule ty)).map CheckTranslated.Rule.ruleName = rules.map (·.name) := by
    simp [List.map_map, Function.comp_def, ruleName_e]
  have hex : (∃ y ∈ rules.map (eRule ty), y.ruleName = a ∧
        b ∈ CheckTranslated.leftRecursiveRules.edges_564 rec kt y) ↔
      ∃ r ∈ rules, r.name = a ∧ b ∈ CheckGroups.edges lrec (CheckGroups.nullableRulesWith lrec rules) r := by
    constructor
    · rintro ⟨y, hy, h1, h2⟩
      obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hy
      exact ⟨r, hr', h1, (mem_edges_e ty hr hk r b).1 h2⟩
    · rintro ⟨r, hr', h1, h2⟩
      exact ⟨eRule ty r, List.mem_map_of_mem hr', h1, (mem_edges_e ty hr hk r b).2 h2⟩
  rw [hnames, hex]
  unfold CheckGroups.lrSucc
  cases hf : findLast (rules.map (fun r => (r.name, r))) a with
  | none =>
    simp only [List.not_mem_nil, iff_false, not_and]
    rintro _ ⟨r, hr', rfl, _⟩
    rw [(findLast_rule_iff hnd _ r).2 ⟨hr', rfl⟩] at hf
    cases hf
  | some r =>
    obtain ⟨hr', rfl⟩ := (findLast_rule_iff hnd a r).1 hf
    simp only [List.mem_filter, List.contains_iff_mem]
    constructor
    · rintro ⟨hb, r', hr'', he, hm⟩
      rw [nodup_map_inj (·.name) hnd hr'' hr' he] at hm
      exact ⟨hm, hb⟩
    · rintro ⟨hm, hb⟩
      exact ⟨hb, r, hr', rfl, hm⟩

/-- Item 5: the rules in left recursion, from fuel `rules.length + 2` on, for rules with
distinct names. -/
theorem leftRecursiveRules_e (ty : String → String) {rec : HsMap String String}
    {lrec : CheckGroups.Recovery} (hr : RecRel rec lrec) (rules : List CheckGroups.Rule)
    (hnd : (rules.map (·.name)).Nodup) (n : Nat) (hn : rules.length + 2 ≤ n) :
    SetEq (CheckTranslated.leftRecursiveRules n rec (rules.map (eRule ty)))
      (CheckGroups.leftRecursiveRules lrec rules) := by
  have hk := nullableRulesWith_e ty hr rules n hn
  simp only [CheckTranslated.leftRecursiveRules, concatMap_single, cyclic_eq]
  generalize CheckTranslated.nullableRulesWith n rec (rules.map (eRule ty)) = kt at hk
  intro x
  apply Bool.eq_iff_iff.2
  rw [member_fromList, List.contains_iff_mem, List.contains_iff_mem, HsList.concatMap,
    HsGraphProof.stronglyConnComp_cyclic _ _ _ (by rw [List.map_map]; exact hnd),
    CheckGroups.mem_leftRecursiveRules_iff, List.map_map]
  apply and_congr Iff.rfl
  apply transGen_iff_plus
  intro a b
  exact edge_iff ty hr rules hk hnd a b

/-- Item 5, as `Eventually`. -/
theorem leftRecursiveRules_eventually (ty : String → String) {rec : HsMap String String}
    {lrec : CheckGroups.Recovery} (hr : RecRel rec lrec) (rules : List CheckGroups.Rule)
    (hnd : (rules.map (·.name)).Nodup) :
    Eventually (fun n => SetEq (CheckTranslated.leftRecursiveRules n rec (rules.map (eRule ty)))
      (CheckGroups.leftRecursiveRules lrec rules)) :=
  ⟨rules.length + 2, leftRecursiveRules_e ty hr rules hnd⟩

/-! ## Lookups in maps built from lists -/

section Maps
variable {β : Type}

def lk (k : String) (ps : List (String × β)) : Option β := (ps.find? (·.1 == k)).map (·.2)

theorem lk_cons (k a : String) (b : β) (ps : List (String × β)) :
    lk k ((a, b) :: ps) = if a = k then some b else lk k ps := by
  by_cases h : a = k <;> simp [lk, h]

theorem lk_map (f : β → β → β) (k k' : String) (v : β) : ∀ (ps : List (String × β)),
    lk k (ps.map (fun p => if p.1 == k' then (k', f v p.2) else p)) =
      if k' = k then (lk k ps).map (f v) else lk k ps
  | [] => by simp [lk]
  | (a, b) :: ps => by
    have ih := lk_map f k k' v ps
    rw [List.map_cons]
    by_cases hak : a = k'
    · subst hak
      simp only [beq_self_eq_true, ↓reduceIte, lk_cons]
      by_cases hk : a = k
      · subst hk; simp
      · simp only [hk, ↓reduceIte]
        rw [ih]
        simp [hk]
    · have hb : (a == k') = false := by simpa using hak
      simp only [hb, Bool.false_eq_true, ↓reduceIte, lk_cons, ih]
      by_cases hk : a = k
      · subst hk
        have : k' ≠ a := Ne.symm hak
        simp [this]
      · simp [hk]

theorem lk_append (k k' : String) (v : β) : ∀ (ps : List (String × β)),
    lk k (ps ++ [(k', v)]) = match lk k ps with
      | some x => some x
      | none => if k' = k then some v else none
  | [] => by by_cases h : k' = k <;> simp [lk, h]
  | (a, b) :: ps => by
    rw [List.cons_append, lk_cons, lk_cons, lk_append k k' v ps]
    by_cases hk : a = k <;> simp [hk]

theorem lookup_insert (k k' : String) (v : β) (m : HsMap String β) :
    HsMap.lookup k (HsMap.insert k' v m) = if k' = k then some v else HsMap.lookup k m := by
  show lk k (HsMap.insertWith (fun new _ => new) k' v m).pairs = if k' = k then some v else lk k m.pairs
  unfold HsMap.insertWith
  split
  · rename_i hmem
    have hm := lk_map (fun new (_ : β) => new) k k' v m.pairs
    rw [hm]
    by_cases h : k' = k
    · subst h
      simp only [↓reduceIte]
      have : (lk k' m.pairs).isSome := by
        simp only [HsMap.member, List.any_eq_true, beq_iff_eq] at hmem
        obtain ⟨p, hp, hpk⟩ := hmem
        simp only [lk, Option.isSome_map, List.find?_isSome, beq_iff_eq]
        exact ⟨p, hp, hpk⟩
      cases h2 : lk k' m.pairs with
      | none => simp [h2] at this
      | some x => simp
    · simp [h]
  · rename_i hmem
    simp only
    rw [lk_append]
    by_cases h : k' = k
    · subst h
      have : lk k' m.pairs = none := by
        simp only [HsMap.member, List.any_eq_true, beq_iff_eq, not_exists, not_and] at hmem
        simp only [lk, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
        exact fun p hp => hmem p hp
      simp [this]
    · cases h2 : lk k m.pairs <;> simp [h]

theorem lookup_foldl_insert (k : String) : ∀ (xs : List (String × β)) (m : HsMap String β),
    HsMap.lookup k (xs.foldl (fun m p => HsMap.insert p.1 p.2 m) m) =
      xs.foldl (fun acc p => if p.1 == k then some p.2 else acc) (HsMap.lookup k m)
  | [], m => rfl
  | (a, b) :: xs, m => by
    simp only [List.foldl_cons]
    rw [lookup_foldl_insert k xs, lookup_insert]
    by_cases h : a = k <;> simp [h]

/-- `M.fromList` keeps the last binding of a key, as the model's `findLast`. -/
theorem lookup_fromList (k : String) (xs : List (String × β)) :
    HsMap.lookup k (HsMap.fromList xs) = findLast xs k := by
  simp only [HsMap.fromList, lookup_foldl_insert, findLast]
  rfl

theorem foldl_findLast_map {β' : Type} (g : β → β') (k : String) : ∀ (xs : List (String × β)) (acc : Option β),
    (xs.map fun p => (p.1, g p.2)).foldl (fun acc p => if p.1 == k then some p.2 else acc) (acc.map g) =
      (xs.foldl (fun acc p => if p.1 == k then some p.2 else acc) acc).map g
  | [], acc => rfl
  | (a, b) :: xs, acc => by
    simp only [List.map_cons, List.foldl_cons]
    by_cases h : (a == k) = true
    · simp only [h, ↓reduceIte]
      rw [show some (g b) = (some b).map g from rfl, foldl_findLast_map g k xs]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [foldl_findLast_map g k xs]

theorem findLast_map {β' : Type} (g : β → β') (xs : List (String × β)) (k : String) :
    findLast (xs.map fun p => (p.1, g p.2)) k = (findLast xs k).map g := by
  simp only [findLast]
  exact foldl_findLast_map g k xs none

end Maps

/-! ## References -/

mutual
theorem exprRefs_e : ∀ e : Expr,
    (CheckTranslated.exprRefs (eExpr e)).map (·.2.1) = (CheckGroups.exprRefs e).map (·.2.1)
  | .ref l n as => by simp [eExpr, CheckTranslated.exprRefs, CheckGroups.exprRefs]
  | .lit .. | .cls .. | .any | .pred .. => by
    simp [eExpr, CheckTranslated.exprRefs, CheckGroups.exprRefs]
  | .group alts => by
    simp only [eExpr, CheckTranslated.exprRefs, CheckGroups.exprRefs]
    exact altsRefs_e alts
  | .template l n as vs => by
    simp only [eExpr, CheckTranslated.exprRefs, CheckGroups.exprRefs]
    exact listRefs_e as
  | .star x | .plus x | .opt x | .and x | .not x | .capture x | .discard x | .label _ x _ => by
    simp only [eExpr, CheckTranslated.exprRefs, CheckGroups.exprRefs]
    exact exprRefs_e x

theorem itemsRefs_e : ∀ is : List Item,
    (CheckTranslated.itemsRefs (eItems is)).map (·.2.1) = (CheckGroups.exprRefs.items is).map (·.2.1)
  | [] => by simp [eItems, CheckTranslated.itemsRefs, HsList.concatMap, CheckGroups.exprRefs.items]
  | (l, b, e) :: is => by
    have h2 := itemsRefs_e is
    simp only [CheckTranslated.itemsRefs, HsList.concatMap] at h2 ⊢
    simp only [eItems, List.flatMap_cons, List.map_append, h2, CheckGroups.exprRefs.items]
    rw [← exprRefs_e e]; rfl

theorem altsRefs_e : ∀ as : List (List Item),
    (HsList.concatMap (fun a => CheckTranslated.itemsRefs a) (eAlts as)).map (·.2.1) =
      (CheckGroups.exprRefs.alts as).map (·.2.1)
  | [] => by simp [eAlts, HsList.concatMap, CheckGroups.exprRefs.alts]
  | a :: as => by
    have h2 := altsRefs_e as
    simp only [HsList.concatMap] at h2
    simp only [eAlts, HsList.concatMap, List.flatMap_cons, List.map_append, h2, itemsRefs_e a,
      CheckGroups.exprRefs.alts]

theorem listRefs_e : ∀ as : List Expr,
    (HsList.concatMap (fun a => CheckTranslated.exprRefs a) (eList as)).map (·.2.1) =
      (CheckGroups.exprRefs.list as).map (·.2.1)
  | [] => by simp [eList, HsList.concatMap, CheckGroups.exprRefs.list]
  | a :: as => by
    have h2 := listRefs_e as
    simp only [HsList.concatMap] at h2
    simp only [eList, HsList.concatMap, List.flatMap_cons, List.map_append, h2, exprRefs_e a,
      CheckGroups.exprRefs.list]
end

theorem itemsRefs_names (is : List Item) :
    (CheckTranslated.itemsRefs (eItems is)).map (·.2.1) = (CheckGroups.itemsRefs is).map (·.2.1) :=
  itemsRefs_e is

/-! ## Reachability in checkRules -/

theorem rules_e (g : CheckGroups.Grammar) (ty : String → String) :
    CheckTranslated.checkRules.rules_251 (eGrammar g ty) = g.rules.map (eRule ty) := rfl

theorem lookup_ruleMap (g : CheckGroups.Grammar) (ty : String → String) (n : String) :
    HsMap.lookup n (CheckTranslated.checkRules.ruleMap_252 (eGrammar g ty)) =
      (CheckGroups.lookupRule g.rules n).map (eRule ty) := by
  have h := concatMap_single (fun r => (CheckTranslated.Rule.ruleName r, r)) (g.rules.map (eRule ty))
  simp only [CheckTranslated.checkRules.ruleMap_252, rules_e]
  rw [h, lookup_fromList, CheckGroups.lookupRule, ← findLast_map, List.map_map, List.map_map]
  rfl

theorem concatMap_names {γ δ : Type} (c : String → Bool) : ∀ L : List (γ × String × δ),
    HsList.concatMap (fun t => match t with | (_, m, _) => if c m then [m] else []) L =
      (L.map (·.2.1)).filter c
  | [] => rfl
  | (a, m, d) :: L => by
    have ih := concatMap_names c L
    simp only [HsList.concatMap] at ih ⊢
    rw [List.flatMap_cons, ih, List.map_cons, List.filter_cons]
    cases c m <;> simp

theorem next_e (g : CheckGroups.Grammar) (ty : String → String) {st : HsSet String}
    {seen : List String} (hk : SetEq st seen) (n : String) :
    CheckTranslated.checkRules.next__326 st n (eGrammar g ty) =
      (CheckGroups.callees g n).filter (fun m => !seen.contains m) := by
  unfold CheckTranslated.checkRules.next__326 CheckGroups.callees
  rw [lookup_ruleMap]
  cases CheckGroups.lookupRule g.rules n with
  | none => simp [HsList.concatMap]
  | some r =>
    simp only [Option.map_some, HsList.concatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ruleAlts_e, List.flatMap_map, altItems_e]
    rw [List.filter_flatMap]
    congr 1
    funext a
    have h := concatMap_names (fun m => HsBase.not (HsSet.member m st))
      (CheckTranslated.itemsRefs (eItems a.items))
    simp only [HsList.concatMap] at h
    rw [h, itemsRefs_names]
    apply List.filter_congr
    intro m _
    simp [HsBase.not, hk m]

theorem length_le_flatMap {α γ : Type} (f : α → List γ) {x : α} :
    ∀ {l : List α}, x ∈ l → (f x).length ≤ (l.flatMap f).length
  | [], hx => by simp at hx
  | y :: ys, hx => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := length_le_flatMap f hx; omega

theorem callees_length (g : CheckGroups.Grammar) (v : String) :
    (CheckGroups.callees g v).length ≤ (CheckGroups.refs g).length := by
  unfold CheckGroups.callees
  split
  · rename_i r hr
    have hm := (CheckGroups.lookupRule_mem hr).1
    have := length_le_flatMap (fun r : CheckGroups.Rule =>
      r.alts.flatMap fun a => CheckGroups.itemsRefs a.items) hm
    simp only [CheckGroups.refs]
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    simp [List.length_flatMap]
  · simp

theorem filter_univ {g : CheckGroups.Grammar} {univ : List String}
    (hsucc : ∀ v, ∀ m ∈ CheckGroups.callees g v, m ∈ univ) {seen : List String} {n : String} :
    (CheckGroups.callees g n).filter (fun m => !seen.contains m) =
      (CheckGroups.callees g n).filter (fun m => !seen.contains m && univ.contains m) := by
  apply List.filter_congr
  intro m hm
  simp [hsucc n m hm]

/-- Fuel enough for `reach`: the unseen names, the stack and the roots. -/
def reachFuel (univ : List String) (C : Nat) (seen ns es : List String) : Nat :=
  CheckGroups.unseen univ seen * (C + 1) + ns.length + 2 * es.length + 1

theorem union_e {st : HsSet String} {seen : List String} (hk : SetEq st seen) (xs : List String) :
    SetEq (HsSet.union st (HsSet.fromList xs)) (seen ++ xs) := by
  intro x
  apply Bool.eq_iff_iff.2
  rw [CheckTranslated.HsSet.member_iff, CheckTranslated.HsSet.mem_union,
    ← CheckTranslated.HsSet.member_iff, hk x, ← CheckTranslated.HsSet.member_iff, member_fromList]
  simp

theorem reach_e (g : CheckGroups.Grammar) (ty : String → String) (univ : List String)
    (hsucc : ∀ v, ∀ m ∈ CheckGroups.callees g v, m ∈ univ) :
    ∀ (seen ns es : List String) (st : HsSet String) (n : Nat), SetEq st seen →
      reachFuel univ (CheckGroups.refs g).length seen ns es ≤ n →
      SetEq (CheckTranslated.checkRules.reach_323 n (eGrammar g ty) st ns es)
        (CheckGroups.reach univ (CheckGroups.callees g) seen ns es) := by
  intro seen ns es
  fun_induction CheckGroups.reach univ (CheckGroups.callees g) seen ns es with
  | case1 seen =>
    intro st n hk hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by unfold reachFuel at hn; omega⟩
    rw [CheckTranslated.checkRules.reach_323]
    exact hk
  | case2 seen e es ih =>
    intro st n hk hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by unfold reachFuel at hn; omega⟩
    rw [CheckTranslated.checkRules.reach_323]
    exact ih st m hk (by unfold reachFuel at hn ⊢; simp at hn ⊢; omega)
  | case3 seen n ns es next hnil ih =>
    intro st k hk hn
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by unfold reachFuel at hn; omega⟩
    rw [CheckTranslated.checkRules.reach_323]
    have hx : CheckTranslated.checkRules.next__326 st n (eGrammar g ty) = next := by
      rw [next_e g ty hk]; exact filter_univ hsucc
    rw [hx, hnil]
    have hk' := union_e hk []
    rw [List.append_nil] at hk'
    exact ih _ m hk' (by unfold reachFuel at hn ⊢; simp at hn ⊢; omega)
  | case4 seen n ns es next hnil ih =>
    intro st k hk hn
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by unfold reachFuel at hn; omega⟩
    rw [CheckTranslated.checkRules.reach_323]
    have hx : CheckTranslated.checkRules.next__326 st n (eGrammar g ty) = next := by
      rw [next_e g ty hk]; exact filter_univ hsucc
    rw [hx]
    obtain ⟨x, hxm⟩ := List.exists_mem_of_ne_nil _ hnil
    have hx' := List.mem_filter.1 hxm
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hx'
    have hlt := CheckGroups.unseen_append_lt univ seen next x hx'.2.2 hxm (by simpa using hx'.2.1)
    have hlen : next.length ≤ (CheckGroups.refs g).length :=
      Nat.le_trans (List.length_filter_le _ _) (callees_length g n)
    have hmul : CheckGroups.unseen univ (seen ++ next) * ((CheckGroups.refs g).length + 1) + ((CheckGroups.refs g).length + 1) ≤
        CheckGroups.unseen univ seen * ((CheckGroups.refs g).length + 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
    exact ih _ m (union_e hk next) (by unfold reachFuel at hn ⊢; simp at hn ⊢; omega)

theorem start_e (g : CheckGroups.Grammar) (ty : String → String) (fr : CheckGroups.Rule) :
    CheckTranslated.checkRules.start_253 (eGrammar g ty) (eRule ty fr) = CheckGroups.startName g fr := by
  unfold CheckTranslated.checkRules.start_253 CheckGroups.startName
  show HsBase.maybe fr.name CheckTranslated.Located.unLoc (g.start.map eLocated) = _
  cases g.start <;> rfl

theorem roots_e (g : CheckGroups.Grammar) (ty : String → String) :
    CheckTranslated.checkRules.roots_321 (eGrammar g ty) = CheckGroups.roots g := by
  unfold CheckTranslated.checkRules.roots_321 CheckGroups.roots
  have h1 := concatMap_single (fun p : CheckTranslated.Located String × CheckTranslated.Located String =>
    CheckTranslated.Located.unLoc p.2) (g.recovers.map ePair)
  have h2 := concatMap_single (fun p : CheckTranslated.Located String × CheckTranslated.HighlightClass =>
    CheckTranslated.Located.unLoc p.1) (g.highlights.map eHighlight)
  simp only [List.map_map] at h1 h2
  show HsList.append ((g.entries.map eLocated).map CheckTranslated.Located.unLoc)
    (HsList.append (HsList.concatMap _ (g.recovers.map ePair)) (HsList.concatMap _ (g.highlights.map eHighlight))) = _
  rw [h1, h2, List.map_map]
  simp only [HsList.append, List.append_assoc]
  rfl

/-- The fuel from which the translated `reachable` agrees with the model. -/
def reachBound (g : CheckGroups.Grammar) (fr : CheckGroups.Rule) : Nat :=
  (CheckGroups.reachUniverse g fr).length * ((CheckGroups.refs g).length + 1) +
    2 * (CheckGroups.roots g).length + 2

/-- Item 6: the reachable rules of checkRules, from fuel `reachBound g fr` on. -/
theorem reachable_e (g : CheckGroups.Grammar) (ty : String → String) (fr : CheckGroups.Rule)
    (n : Nat) (hn : reachBound g fr ≤ n) :
    SetEq (CheckTranslated.checkRules.reachable_322 n (eGrammar g ty) (eRule ty fr))
      (CheckGroups.reachable g fr) := by
  unfold CheckTranslated.checkRules.reachable_322 CheckGroups.reachable
  rw [start_e, roots_e]
  apply reach_e g ty _ (CheckGroups.callees_univ g fr)
  · intro x; exact member_fromList _ x
  · have hu : CheckGroups.unseen (CheckGroups.reachUniverse g fr)
        (CheckGroups.startName g fr :: CheckGroups.roots g) ≤ (CheckGroups.reachUniverse g fr).length :=
      List.length_filter_le _ _
    have := Nat.mul_le_mul_right ((CheckGroups.refs g).length + 1) hu
    unfold reachBound at hn
    unfold reachFuel
    simp only [List.length_singleton]
    omega

theorem reachable_eventually (g : CheckGroups.Grammar) (ty : String → String) (fr : CheckGroups.Rule) :
    Eventually (fun n => SetEq (CheckTranslated.checkRules.reachable_322 n (eGrammar g ty) (eRule ty fr))
      (CheckGroups.reachable g fr)) :=
  ⟨reachBound g fr, reachable_e g ty fr⟩

/-- Item 6, by the characterisation of the model: a name is in the translated reachable set
exactly when the start or a root reaches it through the callees. -/
theorem member_reachable_iff (g : CheckGroups.Grammar) (ty : String → String) (fr : CheckGroups.Rule)
    (n : Nat) (hn : reachBound g fr ≤ n) (v : String) :
    HsSet.member v (CheckTranslated.checkRules.reachable_322 n (eGrammar g ty) (eRule ty fr)) = true ↔
      CheckGroups.Reached (CheckGroups.callees g) (CheckGroups.startName g fr :: CheckGroups.roots g) v := by
  rw [reachable_e g ty fr n hn v, List.contains_iff_mem, CheckGroups.mem_reachable_iff]

/-! ## The recovery map of checkRules -/

theorem recovers_list : ∀ rs : List ((Loc × String) × (Loc × String)),
    HsList.concatMap (fun ν : CheckTranslated.Located String × CheckTranslated.Located String =>
      match ν with | (l, r) => [(CheckTranslated.Located.unLoc l, CheckTranslated.Located.unLoc r)])
      (rs.map ePair) = rs.map (fun p => (p.1.2, p.2.2))
  | [] => rfl
  | p :: rs => by
    have ih := recovers_list rs
    simp only [HsList.concatMap] at ih ⊢
    rw [List.map_cons, List.flatMap_cons, ih]
    rfl

/-- The recovery map that checkRules builds from `grammarRecovers` and the model's `recovery g`. -/
theorem recRel_grammar (g : CheckGroups.Grammar) (ty : String → String) :
    RecRel (HsMap.fromList (HsList.concatMap (fun ν => match ν with
      | (l, r) => [(CheckTranslated.Located.unLoc l, CheckTranslated.Located.unLoc r)])
      (CheckTranslated.Grammar.grammarRecovers (eGrammar g ty)))) (CheckGroups.recovery g) := by
  intro l
  rw [lookup_fromList]
  show findLast (HsList.concatMap _ (g.recovers.map ePair)) l = _
  rw [recovers_list]
  rfl

/-- Items 4 and 5 in checkRules: the rules in left recursion of the grammar (`lr`), for rules
with distinct names. -/
theorem lr_e (g : CheckGroups.Grammar) (ty : String → String)
    (hnd : (g.rules.map (·.name)).Nodup) (n : Nat) (hn : g.rules.length + 2 ≤ n) :
    SetEq (CheckTranslated.checkRules.lr_258 n (eGrammar g ty)) (CheckGroups.lrOf g) := by
  unfold CheckTranslated.checkRules.lr_258 CheckGroups.lrOf
  rw [rules_e]
  exact leftRecursiveRules_e ty (recRel_grammar g ty) g.rules hnd n hn

end PegHs.CheckBridgeFix
