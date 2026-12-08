import CheckBridge

/-!
The functions of values of the translation of Peg.Grammar.Check
(CheckTranslated) against the model CheckGroupsModel, on embedded values.

- References and labels: `exprRefs`/`itemsRefs` (the translation keeps the
  arguments of a reference, the model their number), `exprLabels` and
  `valueRefs` of Peg.Grammar.Types.
- Values with fuel: for sets with the same members (`SetEq`), the translated
  `hasValue`, `isUnit` and `countedItems` equal the model's at every fuel from
  twice the size plus two on (`values_fuel`, `hasValue_eq`, `isUnit_eq`,
  `countedItems_eq`), and so at the fuel their callers pass; `fieldItems`, `omitsUnitAction` and `discardsValues` follow.
- `altErrors`: the translated errors of a rule are the model's, embedded.
  `M.toList (M.fromListWith (flip (++)) …)` of `duplicateErrors` gives the
  distinct keys in ascending order with their values in order
  (`toList_fromListWith`), which is `secondOccurrences` of the model.
-/

namespace PegHs.CheckBridgeValues

open PegHs.LabelCheck (Loc Expr Item Diagnostic)
open PegHs.CheckBridge

abbrev TLocated := CheckTranslated.Located String

@[simp] theorem itemExpr_mk (l : TLoc) (b : Option String) (x : TExpr) :
    CheckTranslated.Item.itemExpr (.Item l b x) = x := rfl
@[simp] theorem itemLoc_mk (l : TLoc) (b : Option String) (x : TExpr) :
    CheckTranslated.Item.itemLoc (.Item l b x) = l := rfl
@[simp] theorem itemBind_mk (l : TLoc) (b : Option String) (x : TExpr) :
    CheckTranslated.Item.itemBind (.Item l b x) = b := rfl

def refShape : TLoc × String × List TLocated → TLoc × String × Nat
  | (l, n, as) => (l, n, as.length)

def eRef : Loc × String × Nat → TLoc × String × Nat
  | (l, n, k) => (eLoc l, n, k)

mutual
theorem exprRefs_eq : ∀ e : Expr,
    (CheckTranslated.exprRefs (eExpr e)).map refShape = (CheckGroups.exprRefs e).map eRef
  | .lit .. | .cls .. | .any | .pred .. => by simp [eExpr, CheckTranslated.exprRefs, CheckGroups.exprRefs]
  | .ref l n as => by simp [eExpr, CheckTranslated.exprRefs, CheckGroups.exprRefs, refShape, eRef]
  | .group alts => by
    simp only [eExpr, CheckTranslated.exprRefs, CheckGroups.exprRefs, HsList.concatMap]
    exact altsRefs_eq alts
  | .star x | .plus x | .opt x | .and x | .not x | .capture x | .discard x | .label _ x _ => by
    simp only [eExpr, CheckTranslated.exprRefs, CheckGroups.exprRefs]; exact exprRefs_eq x
  | .template _ _ as _ => by
    simp only [eExpr, CheckTranslated.exprRefs, CheckGroups.exprRefs, HsList.concatMap]
    exact listRefs_eq as
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega
theorem altsRefs_eq : ∀ alts : List (List Item),
    ((eAlts alts).flatMap CheckTranslated.itemsRefs).map refShape = (CheckGroups.exprRefs.alts alts).map eRef
  | [] => by simp [eAlts, CheckGroups.exprRefs.alts]
  | a :: as => by
    simp only [eAlts, List.flatMap_cons, List.map_append, CheckGroups.exprRefs.alts]
    rw [itemsRefs_eq a, altsRefs_eq as]
termination_by as => sizeOf as
decreasing_by all_goals simp_wf <;> omega
theorem itemsRefs_eq : ∀ is : List Item,
    (CheckTranslated.itemsRefs (eItems is)).map refShape = (CheckGroups.exprRefs.items is).map eRef
  | [] => by simp [eItems, CheckTranslated.itemsRefs, HsList.concatMap, CheckGroups.exprRefs.items]
  | (l, b, e) :: is => by
    have h := itemsRefs_eq is
    simp only [CheckTranslated.itemsRefs, HsList.concatMap] at h ⊢
    simp only [eItems, List.flatMap_cons, List.map_append, CheckGroups.exprRefs.items,
      itemExpr_mk]
    rw [exprRefs_eq e, h]
termination_by is => sizeOf is
decreasing_by all_goals simp_wf <;> omega
theorem listRefs_eq : ∀ es : List Expr,
    ((eList es).flatMap CheckTranslated.exprRefs).map refShape = (CheckGroups.exprRefs.list es).map eRef
  | [] => by simp [eList, CheckGroups.exprRefs.list]
  | e :: es => by
    simp only [eList, List.flatMap_cons, List.map_append, CheckGroups.exprRefs.list]
    rw [exprRefs_eq e, listRefs_eq es]
termination_by es => sizeOf es
decreasing_by all_goals simp_wf <;> omega
end


theorem itemsRefs_top (is : List Item) :
    (CheckTranslated.itemsRefs (eItems is)).map refShape = (CheckGroups.itemsRefs is).map eRef :=
  itemsRefs_eq is

mutual
theorem exprLabels_eq : ∀ e : Expr, CheckTranslated.exprLabels (eExpr e) = CheckGroups.exprLabels e
  | .lit .. | .cls .. | .any | .pred .. | .ref .. => by simp [eExpr, CheckTranslated.exprLabels, CheckGroups.exprLabels]
  | .label _ x n => by simp only [eExpr, CheckTranslated.exprLabels, CheckGroups.exprLabels]; rw [exprLabels_eq x]
  | .star x | .plus x | .opt x | .and x | .not x | .capture x | .discard x => by
    simp only [eExpr, CheckTranslated.exprLabels, CheckGroups.exprLabels]; exact exprLabels_eq x
  | .group alts => by
    simp only [eExpr, CheckTranslated.exprLabels, CheckGroups.exprLabels, HsList.concatMap]
    exact altsLabels_eq alts
  | .template _ _ as _ => by
    simp only [eExpr, CheckTranslated.exprLabels, CheckGroups.exprLabels, HsList.concatMap]
    exact listLabels_eq as
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega
theorem altsLabels_eq : ∀ alts : List (List Item),
    (eAlts alts).flatMap (fun a => a.flatMap fun i => CheckTranslated.exprLabels i.itemExpr) = CheckGroups.exprLabels.alts alts
  | [] => by simp [eAlts, CheckGroups.exprLabels.alts]
  | a :: as => by
    simp only [eAlts, List.flatMap_cons, CheckGroups.exprLabels.alts]
    rw [itemsLabels_eq a, altsLabels_eq as]
termination_by as => sizeOf as
decreasing_by all_goals simp_wf <;> omega
theorem itemsLabels_eq : ∀ is : List Item,
    (eItems is).flatMap (fun i => CheckTranslated.exprLabels i.itemExpr) = CheckGroups.exprLabels.items is
  | [] => by simp [eItems, CheckGroups.exprLabels.items]
  | (l, b, e) :: is => by
    simp only [eItems, List.flatMap_cons, CheckGroups.exprLabels.items, itemExpr_mk]
    rw [exprLabels_eq e, itemsLabels_eq is]
termination_by is => sizeOf is
decreasing_by all_goals simp_wf <;> omega
theorem listLabels_eq : ∀ es : List Expr,
    (eList es).flatMap CheckTranslated.exprLabels = CheckGroups.exprLabels.list es
  | [] => by simp [eList, CheckGroups.exprLabels.list]
  | e :: es => by
    simp only [eList, List.flatMap_cons, CheckGroups.exprLabels.list]
    rw [exprLabels_eq e, listLabels_eq es]
termination_by es => sizeOf es
decreasing_by all_goals simp_wf <;> omega
end

mutual
theorem exprValueRefs_eq : ∀ e : Expr, CheckTranslated.Peg_Grammar_Types_valueRefs (eExpr e) = CheckGroups.valueRefs e
  | .lit .. | .cls .. | .any | .pred .. | .and _ | .not _ | .capture _ | .discard _ => by simp [eExpr, CheckTranslated.Peg_Grammar_Types_valueRefs, CheckGroups.valueRefs]
  | .ref _ n _ => by simp [eExpr, CheckTranslated.Peg_Grammar_Types_valueRefs, CheckGroups.valueRefs]
  | .star x | .plus x | .opt x | .label _ x _ => by
    simp only [eExpr, CheckTranslated.Peg_Grammar_Types_valueRefs, CheckGroups.valueRefs]; exact exprValueRefs_eq x
  | .group alts => by
    simp only [eExpr, CheckTranslated.Peg_Grammar_Types_valueRefs, CheckGroups.valueRefs, HsList.concatMap]
    exact altsValueRefs_eq alts
  | .template _ _ as _ => by
    simp only [eExpr, CheckTranslated.Peg_Grammar_Types_valueRefs, CheckGroups.valueRefs, HsList.concatMap]
    exact listValueRefs_eq as
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega
theorem altsValueRefs_eq : ∀ alts : List (List Item),
    (eAlts alts).flatMap (fun a => a.flatMap fun i => CheckTranslated.Peg_Grammar_Types_valueRefs i.itemExpr) = CheckGroups.valueRefs.alts alts
  | [] => by simp [eAlts, CheckGroups.valueRefs.alts]
  | a :: as => by
    simp only [eAlts, List.flatMap_cons, CheckGroups.valueRefs.alts]
    rw [itemsValueRefs_eq a, altsValueRefs_eq as]
termination_by as => sizeOf as
decreasing_by all_goals simp_wf <;> omega
theorem itemsValueRefs_eq : ∀ is : List Item,
    (eItems is).flatMap (fun i => CheckTranslated.Peg_Grammar_Types_valueRefs i.itemExpr) = CheckGroups.valueRefs.items is
  | [] => by simp [eItems, CheckGroups.valueRefs.items]
  | (l, b, e) :: is => by
    simp only [eItems, List.flatMap_cons, CheckGroups.valueRefs.items, itemExpr_mk]
    rw [exprValueRefs_eq e, itemsValueRefs_eq is]
termination_by is => sizeOf is
decreasing_by all_goals simp_wf <;> omega
theorem listValueRefs_eq : ∀ es : List Expr,
    (eList es).flatMap CheckTranslated.Peg_Grammar_Types_valueRefs = CheckGroups.valueRefs.list es
  | [] => by simp [eList, CheckGroups.valueRefs.list]
  | e :: es => by
    simp only [eList, List.flatMap_cons, CheckGroups.valueRefs.list]
    rw [exprValueRefs_eq e, listValueRefs_eq es]
termination_by es => sizeOf es
decreasing_by all_goals simp_wf <;> omega
end


/-! ## Values with fuel -/

/-- A translated set and a model set have the same members. -/
def SetEq (s : HsSet String) (l : List String) : Prop := ∀ x, HsSet.member x s = l.contains x

/-! ## Sizes -/

open CheckTranslated (exprSize itemsSize altsSize) in
theorem itemsSize_pos : ∀ is : List TItem, 1 ≤ itemsSize is
  | [] => by simp [itemsSize]
  | .Item _ _ e :: is => by simp [itemsSize]

open CheckTranslated (exprSize itemsSize altsSize) in
theorem altsSize_pos : ∀ as : List (List TItem), 1 ≤ altsSize as
  | [] => by simp [altsSize]
  | a :: as => by simp [altsSize]

open CheckTranslated (exprSize itemsSize altsSize) in
theorem itemsSize_mem : ∀ {is : List Item} {i : Item}, i ∈ is →
    exprSize (eExpr i.2.2) + 2 ≤ itemsSize (eItems is)
  | (l, b, e) :: is, i, h => by
    simp only [eItems, itemsSize]
    rcases List.mem_cons.mp h with rfl | h
    · have := itemsSize_pos (eItems is); simp; omega
    · have := itemsSize_mem h; omega

open CheckTranslated (exprSize itemsSize altsSize) in
theorem altsSize_mem : ∀ {as : List (List Item)} {a : List Item}, a ∈ as →
    itemsSize (eItems a) + 2 ≤ altsSize (eAlts as)
  | b :: as, a, h => by
    simp only [eAlts, altsSize]
    rcases List.mem_cons.mp h with rfl | h
    · have := altsSize_pos (eAlts as); omega
    · have := altsSize_mem h; omega

theorem exprSize_group (alts : List (List Item)) :
    CheckTranslated.exprSize (eExpr (.group alts)) = CheckTranslated.altsSize (eAlts alts) + 1 := by
  simp [eExpr, CheckTranslated.exprSize]

/-! ## List helpers -/

theorem all_map_congr {α β : Type} (g : α → β) (p : β → Bool) (q : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p (g a) = q a) → (l.map g).all p = l.all q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.all_cons]
    rw [h a (by simp), all_map_congr g p q l (fun x hx => h x (by simp [hx]))]

theorem flatMap_filter_congr (p : TItem → Bool) (q : Item → Bool) :
    ∀ (l : List Item), (∀ a ∈ l, p (eItem a) = q a) →
      (l.map eItem).flatMap (fun i => if p i then [i] else []) = (l.filter q).map eItem
  | [], _ => rfl
  | a :: l, h => by
    have ih := flatMap_filter_congr p q l (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.flatMap_cons, List.filter_cons, h a (by simp), ih]
    split <;> simp

theorem counted_sub {u : List String} {is : List Item} {i : Item}
    (h : i ∈ CheckGroups.countedItems u is) : i ∈ is := by
  rw [CheckGroups.countedItems_eq] at h
  simp only at h
  split at h <;> simp_all [List.mem_filter]


section Fuel
variable {u : HsSet String} {lu : List String}

open CheckTranslated (exprSize itemsSize altsSize Peg_Grammar_Types_hasValue Peg_Grammar_Types_isUnit
  Peg_Grammar_Types_countedItems)

theorem counted_step (f : Nat)
    (hv : ∀ e, 2 * exprSize (eExpr e) + 1 ≤ f → Peg_Grammar_Types_hasValue f u (eExpr e) = CheckGroups.hasValue lu e)
    (iu : ∀ e, 2 * exprSize (eExpr e) + 2 ≤ f → Peg_Grammar_Types_isUnit f u (eExpr e) = CheckGroups.isUnit lu e)
    (is : List Item) (hb : 2 * itemsSize (eItems is) + 2 ≤ f + 1) :
    Peg_Grammar_Types_countedItems (f + 1) u (eItems is) = eItems (CheckGroups.countedItems lu is) := by
  have hhv : ∀ i ∈ is, Peg_Grammar_Types_hasValue f u (eExpr i.2.2) = CheckGroups.hasValue lu i.2.2 :=
    fun i hi => hv _ (by have := itemsSize_mem hi; omega)
  have hiu : ∀ i ∈ is, Peg_Grammar_Types_isUnit f u (eExpr i.2.2) = CheckGroups.isUnit lu i.2.2 :=
    fun i hi => iu _ (by have := itemsSize_mem hi; omega)
  rw [CheckGroups.countedItems_eq, eItems_map, eItems_map]
  simp only [Peg_Grammar_Types_countedItems, HsList.concatMap]
  have e1 := flatMap_filter_congr (fun i => Peg_Grammar_Types_hasValue f u i.itemExpr)
    (fun i => CheckGroups.hasValue lu i.2.2) is (fun a ha => by simp [eItem, hhv a ha])
  simp only [e1]
  have e2 := flatMap_filter_congr
    (fun i => HsBase.or (HsMaybe.isJust i.itemBind) (HsBase.not (Peg_Grammar_Types_isUnit f u i.itemExpr)))
    (fun i => i.2.1.isSome || !CheckGroups.isUnit lu i.2.2)
    (is.filter (fun i => CheckGroups.hasValue lu i.2.2)) (fun a ha => by
      have ha' := (List.mem_filter.mp ha).1
      simp [eItem, hiu a ha', HsBase.or, HsBase.not, HsMaybe.isJust]
      cases a.2.1 <;> rfl)
  simp only [e2]
  generalize List.filter (fun i => i.2.1.isSome || !CheckGroups.isUnit lu i.2.2)
    (is.filter (fun i => CheckGroups.hasValue lu i.2.2)) = L
  by_cases hL : L = [] <;> simp [hL, HsList.null]

theorem hasValue_step (f : Nat)
    (hv : ∀ e, 2 * exprSize (eExpr e) + 1 ≤ f → Peg_Grammar_Types_hasValue f u (eExpr e) = CheckGroups.hasValue lu e)
    (ci : ∀ is, 2 * itemsSize (eItems is) + 2 ≤ f →
      Peg_Grammar_Types_countedItems f u (eItems is) = eItems (CheckGroups.countedItems lu is))
    (e : Expr) (hb : 2 * exprSize (eExpr e) + 1 ≤ f + 1) :
    Peg_Grammar_Types_hasValue (f + 1) u (eExpr e) = CheckGroups.hasValue lu e := by
  cases e with
  | group alts =>
    simp only [exprSize_group, eAlts_map] at hb
    simp only [eExpr, Peg_Grammar_Types_hasValue, CheckGroups.hasValue, CheckGroups.groupOne_eq,
      HsBase.and, HsBase.not, HsList.null, HsList.all, eAlts_map, List.isEmpty_map]
    rw [all_map_congr eItems _ (fun a => (CheckGroups.countedItems lu a).length == 1) alts (fun a ha => by
      have := altsSize_mem ha
      rw [eAlts_map] at this
      rw [ci a (by omega), eItems_map]
      simp only [HsList.length, HsBase.eq, List.length_map, Int.ofNat_eq_natCast]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h => by omega, fun h => by omega⟩)]
  | star x | plus x | opt x | label _ x _ =>
    simp only [eExpr, CheckTranslated.exprSize] at hb ⊢
    simp only [Peg_Grammar_Types_hasValue, CheckGroups.hasValue]
    exact hv x (by omega)
  | _ => simp [eExpr, Peg_Grammar_Types_hasValue, CheckGroups.hasValue]

theorem isUnit_step (hu : SetEq u lu) (f : Nat)
    (hv : ∀ e, 2 * exprSize (eExpr e) + 1 ≤ f → Peg_Grammar_Types_hasValue f u (eExpr e) = CheckGroups.hasValue lu e)
    (iu : ∀ e, 2 * exprSize (eExpr e) + 2 ≤ f → Peg_Grammar_Types_isUnit f u (eExpr e) = CheckGroups.isUnit lu e)
    (ci : ∀ is, 2 * itemsSize (eItems is) + 2 ≤ f →
      Peg_Grammar_Types_countedItems f u (eItems is) = eItems (CheckGroups.countedItems lu is))
    (e : Expr) (hb : 2 * exprSize (eExpr e) + 2 ≤ f + 1) :
    Peg_Grammar_Types_isUnit (f + 1) u (eExpr e) = CheckGroups.isUnit lu e := by
  cases e with
  | group alts =>
    have hg := hv (.group alts) (by omega)
    simp only [exprSize_group, eAlts_map] at hb
    simp only [eExpr] at hg
    simp only [eExpr, Peg_Grammar_Types_isUnit, CheckGroups.isUnit, CheckGroups.unitAlts_eq,
      HsBase.and, HsBase.not, HsList.null, HsList.all, hg]
    rw [eAlts_map, List.isEmpty_map]
    rw [all_map_congr eItems _ (fun a => (CheckGroups.countedItems lu a).all fun i => CheckGroups.isUnit lu i.2.2)
      alts (fun a ha => by
      have := altsSize_mem ha
      rw [eAlts_map] at this
      rw [ci a (by omega), eItems_map]
      exact all_map_congr eItem _ _ _ (fun i hi => by
        have := itemsSize_mem (counted_sub hi)
        simp only [eItem, itemExpr_mk]
        exact iu _ (by omega)))]
    rw [Bool.and_assoc]
  | star x | plus x | opt x | label _ x _ =>
    simp only [eExpr, CheckTranslated.exprSize] at hb ⊢
    simp only [Peg_Grammar_Types_isUnit, CheckGroups.isUnit]
    exact iu x (by omega)
  | ref l n as => simp [eExpr, Peg_Grammar_Types_isUnit, CheckGroups.isUnit, hu n]
  | _ => simp [eExpr, Peg_Grammar_Types_isUnit, CheckGroups.isUnit]

/-- The three functions agree at every fuel from twice the size on (hasValue
from one less), by induction on the fuel. -/
theorem values_fuel (hu : SetEq u lu) : ∀ n : Nat,
    (∀ e, 2 * exprSize (eExpr e) + 1 ≤ n → Peg_Grammar_Types_hasValue n u (eExpr e) = CheckGroups.hasValue lu e) ∧
    (∀ e, 2 * exprSize (eExpr e) + 2 ≤ n → Peg_Grammar_Types_isUnit n u (eExpr e) = CheckGroups.isUnit lu e) ∧
    (∀ is, 2 * itemsSize (eItems is) + 2 ≤ n →
      Peg_Grammar_Types_countedItems n u (eItems is) = eItems (CheckGroups.countedItems lu is))
  | 0 => ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  | f + 1 => by
    obtain ⟨hv, iu, ci⟩ := values_fuel hu f
    exact ⟨hasValue_step f hv ci, isUnit_step hu f hv iu ci, counted_step f hv iu⟩

theorem hasValue_eq (hu : SetEq u lu) (e : Expr) (n : Nat) (hn : 2 * exprSize (eExpr e) + 2 ≤ n) :
    Peg_Grammar_Types_hasValue n u (eExpr e) = CheckGroups.hasValue lu e :=
  (values_fuel hu n).1 e (by omega)

theorem isUnit_eq (hu : SetEq u lu) (e : Expr) (n : Nat) (hn : 2 * exprSize (eExpr e) + 2 ≤ n) :
    Peg_Grammar_Types_isUnit n u (eExpr e) = CheckGroups.isUnit lu e :=
  (values_fuel hu n).2.1 e hn

theorem countedItems_eq (hu : SetEq u lu) (is : List Item) (n : Nat) (hn : 2 * itemsSize (eItems is) + 2 ≤ n) :
    Peg_Grammar_Types_countedItems n u (eItems is) = eItems (CheckGroups.countedItems lu is) :=
  (values_fuel hu n).2.2 is hn

/-! ## The forms of the callers (the fuel they pass) -/

theorem hasValue_call (hu : SetEq u lu) (e : Expr) :
    Peg_Grammar_Types_hasValue (2 * exprSize (eExpr e) + 2) u (eExpr e) = CheckGroups.hasValue lu e :=
  hasValue_eq hu e _ (Nat.le_refl _)

theorem isUnit_call (hu : SetEq u lu) (e : Expr) :
    Peg_Grammar_Types_isUnit (2 * exprSize (eExpr e) + 2) u (eExpr e) = CheckGroups.isUnit lu e :=
  isUnit_eq hu e _ (Nat.le_refl _)

theorem countedItems_call (hu : SetEq u lu) (is : List Item) :
    Peg_Grammar_Types_countedItems (2 * itemsSize (eItems is) + 2) u (eItems is) =
      eItems (CheckGroups.countedItems lu is) :=
  countedItems_eq hu is _ (Nat.le_refl _)

/-- `fieldItems` of Peg.Grammar.Types: the items with a value that is not `()`. -/
theorem fieldItems_eq (hu : SetEq u lu) (is : List Item) :
    CheckTranslated.Peg_Grammar_Types_fieldItems u (eItems is) =
      eItems (is.filter fun i => CheckGroups.hasValue lu i.2.2 && !CheckGroups.isUnit lu i.2.2) := by
  rw [eItems_map, eItems_map]
  simp only [CheckTranslated.Peg_Grammar_Types_fieldItems, HsList.concatMap]
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filter_cons, ih]
    simp only [eItem, itemExpr_mk, hasValue_call hu, isUnit_call hu, HsBase.not]
    cases CheckGroups.hasValue lu i.2.2 <;> cases CheckGroups.isUnit lu i.2.2 <;> simp [eItem]

theorem omitsUnitAction_eq (hu : SetEq u lu) (rule : String) (is : List Item) :
    CheckTranslated.omitsUnitAction u rule (eItems is) = CheckGroups.omitsUnitAction lu rule is := by
  simp only [CheckTranslated.omitsUnitAction, CheckGroups.omitsUnitAction, CheckGroups.allUnitCounted_eq,
    countedItems_call hu, HsBase.and, HsBase.not, HsList.null, HsList.all, hu rule]
  rw [eItems_map, eItems_map, List.isEmpty_map, Bool.and_assoc]
  congr 2
  exact all_map_congr eItem _ _ _ (fun i _ => by simp only [eItem, itemExpr_mk]; exact isUnit_call hu _)

theorem discardsValues_eq {d : HsSet String} {ld : List String} (hd : SetEq d ld) (rule : String)
    (is : List Item) :
    CheckTranslated.discardsValues d rule (eItems is) = CheckGroups.discardsValues ld rule is := by
  simp [CheckTranslated.discardsValues, CheckGroups.discardsValues, HsBase.and, HsBase.not, HsList.null,
    hd rule, eItems_map]

end Fuel

/-! ## Strings in order -/

theorem string_compare_lt (a b : String) : (compare a b == .lt) = decide (a < b) := by
  show (String.compare a b == .lt) = decide (a < b)
  simp only [String.compare, compareOfLessAndEq]
  by_cases h : a < b
  · simp [h]
  · simp only [h, ite_false, decide_false]
    split <;> rfl

theorem string_lt_of_le_of_ne {a b : String} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := by
  by_cases h : a < b
  · exact h
  · exact absurd (String.le_antisymm h1 (String.not_lt.mp h)) h2

theorem string_lt_of_not_lt {a b : String} (h1 : ¬ a < b) (h2 : a ≠ b) : b < a :=
  string_lt_of_le_of_ne (String.not_lt.mp h1) (Ne.symm h2)

/-- Two strictly ascending lists with the same members are equal. -/
theorem eq_of_sorted : ∀ {l₁ l₂ : List String}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr (by simp)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).mp (by simp)) (by simp)
  | a :: as, b :: bs, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      refine Classical.byContradiction fun hne => ?_
      have ha : a ∈ bs := by
        rcases List.mem_cons.mp ((h a).mp (by simp)) with e | e
        · exact absurd e hne
        · exact e
      have hb : b ∈ as := by
        rcases List.mem_cons.mp ((h b).mpr (by simp)) with e | e
        · exact absurd e.symm hne
        · exact e
      exact String.lt_asymm (h₁.1 b hb) (h₂.1 a ha)
    subst hab
    have rest : as = bs := eq_of_sorted h₁.2 h₂.2 (fun x => by
      constructor
      · intro hx
        have hlt := h₁.1 x hx
        rcases List.mem_cons.mp ((h x).mp (by simp [hx])) with e | e
        · subst e; exact absurd hlt (String.lt_irrefl _)
        · exact e
      · intro hx
        have hlt := h₂.1 x hx
        rcases List.mem_cons.mp ((h x).mpr (by simp [hx])) with e | e
        · subst e; exact absurd hlt (String.lt_irrefl _)
        · exact e)
    rw [rest]

/-! ## eraseDups and mergeSort -/

theorem nodup_eraseDups : ∀ (l : List String), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a).length < as.length + 1 :=
      Nat.lt_add_one_of_le (List.length_filter_le _ as)
    refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups _⟩
    intro h
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length

theorem sorted_keys (l : List String) :
    (l.eraseDups.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· < ·) := by
  have hle := List.pairwise_mergeSort (le := fun a b : String => decide (a ≤ b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact String.le_trans h1 h2)
    (fun a b => by simpa using String.le_total a b) l.eraseDups
  have hnd : (l.eraseDups.mergeSort (fun a b => decide (a ≤ b))).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups l)
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ => string_lt_of_le_of_ne (by simpa using h1) h2

theorem mem_sorted_keys (l : List String) (x : String) :
    x ∈ l.eraseDups.mergeSort (fun a b => decide (a ≤ b)) ↔ x ∈ l := by
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_eraseDups]


/-! ## `M.toList (M.fromListWith (flip (++)) …)` -/

section Groups
variable {β : Type}

/-- The values of key `k` in `acc`, concatenated in order. -/
def valuesOf (acc : List (String × List β)) (k : String) : List β :=
  (acc.filter (·.1 == k)).flatMap (·.2)

/-- What `fromListWith (flip (++))` keeps after reading `acc`: distinct keys,
the keys of `acc`, each with its values in order. -/
def GroupInv (acc : List (String × List β)) (m : HsMap String (List β)) : Prop :=
  (m.pairs.map (·.1)).Nodup ∧ (∀ p ∈ m.pairs, p.2 = valuesOf acc p.1) ∧
    (∀ k, k ∈ m.pairs.map (·.1) ↔ k ∈ acc.map (·.1))

theorem valuesOf_snoc (acc : List (String × List β)) (x : String × List β) (k : String) :
    valuesOf (acc ++ [x]) k = valuesOf acc k ++ (if x.1 == k then x.2 else []) := by
  simp only [valuesOf, List.filter_append, List.flatMap_append, List.filter_cons, List.filter_nil]
  split <;> simp

theorem valuesOf_absent (acc : List (String × List β)) (k : String) (h : k ∉ acc.map (·.1)) :
    valuesOf acc k = [] := by
  simp only [valuesOf, List.flatMap_eq_nil_iff, List.mem_filter, beq_iff_eq]
  intro p ⟨hp, he⟩
  exact absurd (List.mem_map.mpr ⟨p, hp, he⟩) h

theorem groupInv_step (acc : List (String × List β)) (m : HsMap String (List β)) (x : String × List β)
    (h : GroupInv acc m) :
    GroupInv (acc ++ [x]) (HsMap.insertWith (HsBase.flip HsList.append) x.1 x.2 m) := by
  obtain ⟨hnd, hval, hkeys⟩ := h
  unfold HsMap.insertWith
  by_cases hm : HsMap.member x.1 m
  · rw [ite_eq_left hm]
    have hmem : x.1 ∈ m.pairs.map (·.1) := by
      simp only [HsMap.member, List.any_eq_true, beq_iff_eq] at hm
      obtain ⟨p, hp, he⟩ := hm
      exact List.mem_map.mpr ⟨p, hp, he⟩
    have hmapkeys : (m.pairs.map (fun p => if p.1 == x.1 then (x.1, HsBase.flip HsList.append x.2 p.2) else p)).map (·.1)
        = m.pairs.map (·.1) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      by_cases he : p.1 = x.1 <;> simp [he]
    refine ⟨by rw [hmapkeys]; exact hnd, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rw [valuesOf_snoc]
      by_cases he : q.1 = x.1
      · simp [he, HsBase.flip, HsList.append, hval q hq]
      · simp only [he, beq_iff_eq, ite_false]
        have hne : ¬ x.1 = q.1 := Ne.symm he
        rw [hval q hq, ite_eq_right hne, List.append_nil]
    · intro k
      rw [hmapkeys, hkeys, List.map_append]
      simp only [List.mem_append, List.mem_map, List.mem_singleton]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨p, rfl, rfl⟩)
        · exact h
        · exact List.mem_map.mp ((hkeys _).mp hmem)
  · rw [ite_eq_right hm]
    have hnot : x.1 ∉ m.pairs.map (·.1) := by
      intro hmem
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hmem
      apply hm
      simp only [HsMap.member, List.any_eq_true, beq_iff_eq]
      exact ⟨p, hp, he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      intro e; subst e; exact hnot ha
    · intro p hp
      rw [valuesOf_snoc]
      rcases List.mem_append.mp hp with hp | hp
      · have hne : (x.1 == p.1) = false := by
          simp only [beq_eq_false_iff_ne]
          intro e; exact hnot (e ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        simp [hne, hval p hp]
      · simp at hp
        subst hp
        rw [valuesOf_absent acc x.1 (fun h => hnot ((hkeys _).mpr h))]
        simp
    · intro k
      rw [List.map_append, List.map_append, List.mem_append, List.mem_append, hkeys]

theorem groupInv_fold : ∀ (xs acc : List (String × List β)) (m : HsMap String (List β)),
    GroupInv acc m →
      GroupInv (acc ++ xs) (xs.foldl (fun m p => HsMap.insertWith (HsBase.flip HsList.append) p.1 p.2 m) m)
  | [], acc, m, h => by simpa using h
  | x :: xs, acc, m, h => by
    have := groupInv_fold xs (acc ++ [x]) _ (groupInv_step acc m x h)
    simpa using this

theorem groupInv_fromListWith (xs : List (String × List β)) :
    GroupInv xs (HsMap.fromListWith (HsBase.flip HsList.append) xs) := by
  have := groupInv_fold xs [] ⟨[]⟩ ⟨by simp, by simp, by simp⟩
  simpa [HsMap.fromListWith] using this

/-! ### `toList` sorts by key -/

theorem mem_insertByKey (p : String × List β) : ∀ (l : List (String × List β)) (x : String × List β),
    x ∈ HsMap.insertByKey p l ↔ x = p ∨ x ∈ l
  | [], x => by simp [HsMap.insertByKey]
  | q :: qs, x => by
    unfold HsMap.insertByKey
    split
    · simp
    · simp only [List.mem_cons, mem_insertByKey p qs x]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem mem_foldr_insertByKey : ∀ (l : List (String × List β)) (x : String × List β),
    x ∈ l.foldr HsMap.insertByKey [] ↔ x ∈ l
  | [], x => by simp
  | p :: l, x => by
    simp only [List.foldr_cons, mem_insertByKey, mem_foldr_insertByKey l x, List.mem_cons]

theorem sorted_insertByKey (p : String × List β) : ∀ (l : List (String × List β)),
    l.Pairwise (fun a b => a.1 < b.1) → (∀ q ∈ l, q.1 ≠ p.1) →
      (HsMap.insertByKey p l).Pairwise (fun a b => a.1 < b.1)
  | [], _, _ => by simp [HsMap.insertByKey]
  | q :: qs, hs, hne => by
    unfold HsMap.insertByKey
    rw [string_compare_lt] at *
    rw [List.pairwise_cons] at hs
    split
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr hs⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hlt
      · exact String.lt_trans hlt (hs.1 r hr)
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      have hqp : q.1 < p.1 := string_lt_of_not_lt hlt (fun e => hne q (by simp) e.symm)
      refine List.pairwise_cons.mpr ⟨?_, sorted_insertByKey p qs hs.2 (fun r hr => hne r (by simp [hr]))⟩
      intro r hr
      rcases (mem_insertByKey p qs r).mp hr with rfl | hr
      · exact hqp
      · exact hs.1 r hr

theorem sorted_toList : ∀ (l : List (String × List β)), (l.map (·.1)).Nodup →
    (l.foldr HsMap.insertByKey []).Pairwise (fun a b => a.1 < b.1)
  | [], _ => by simp
  | p :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    simp only [List.foldr_cons]
    apply sorted_insertByKey p _ (sorted_toList l h.2)
    intro q hq e
    exact h.1 (e ▸ List.mem_map.mpr ⟨q, (mem_foldr_insertByKey l q).mp hq, rfl⟩)

/-- `M.toList (M.fromListWith (flip (++)) xs)`: the distinct keys of `xs` in
ascending order, each with its values in order. -/
theorem toList_fromListWith (xs : List (String × List β)) :
    HsMap.toList (HsMap.fromListWith (HsBase.flip HsList.append) xs) =
      ((xs.map (·.1)).eraseDups.mergeSort (fun a b => decide (a ≤ b))).map fun k => (k, valuesOf xs k) := by
  obtain ⟨hnd, hval, hkeys⟩ := groupInv_fromListWith xs
  generalize HsMap.fromListWith (HsBase.flip HsList.append) xs = m at hnd hval hkeys
  simp only [HsMap.toList]
  have hs := sorted_toList m.pairs hnd
  have hT : m.pairs.foldr HsMap.insertByKey [] =
      (m.pairs.foldr HsMap.insertByKey []).map fun p => (p.1, valuesOf xs p.1) := by
    conv => lhs; rw [← List.map_id (m.pairs.foldr HsMap.insertByKey [])]
    apply List.map_congr_left
    intro p hp
    have := hval p ((mem_foldr_insertByKey _ _).mp hp)
    simp only [id]
    rw [← this]
  have hc : (fun p : String × List β => (p.1, valuesOf xs p.1)) = (fun k => (k, valuesOf xs k)) ∘ (·.1) := rfl
  rw [hT, hc, ← List.map_map]
  congr 1
  apply eq_of_sorted
  · exact List.pairwise_map.mpr hs
  · exact sorted_keys _
  · intro k
    rw [mem_sorted_keys, ← hkeys]
    simp only [List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, (mem_foldr_insertByKey _ _).mp hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, (mem_foldr_insertByKey _ _).mpr hp, rfl⟩

end Groups

/-! ## Alternatives -/

@[simp] theorem ruleName_eRule (ty : String → String) (r : CheckGroups.Rule) :
    CheckTranslated.Rule.ruleName (eRule ty r) = r.name := rfl
@[simp] theorem ruleAlts_eRule (ty : String → String) (r : CheckGroups.Rule) :
    CheckTranslated.Rule.ruleAlts (eRule ty r) = r.alts.map eAlt := rfl
@[simp] theorem altItems_eAlt (a : CheckGroups.Alt) : CheckTranslated.Alt.altItems (eAlt a) = eItems a.items := rfl
@[simp] theorem altAction_eAlt (a : CheckGroups.Alt) :
    CheckTranslated.Alt.altAction (eAlt a) = a.action.map eLocated := rfl
@[simp] theorem altLoc_eAlt (a : CheckGroups.Alt) : CheckTranslated.Alt.altLoc (eAlt a) = eLoc a.loc := rfl

theorem isPrefixOf_eq (a b : String) : HsText.isPrefixOf a b = a.isPrefixOf b := by
  simp only [HsText.isPrefixOf, String.isPrefixOf]
  apply Bool.eq_iff_iff.mpr
  simp

theorem toChar_ofChar (c : Char) : HsText.toChar (HsChar.ofChar c) = c := by
  have valid : c.toNat.isValidChar := c.valid
  simp [HsText.toChar, HsChar.ofChar, valid, Char.ofNat_toNat]

theorem showT_eq (k : Nat) : CheckTranslated.showT (Int.ofNat k) = CheckGroups.showT k := by
  have h : (HsText.toChar ∘ HsChar.ofChar) = id := funext toChar_ofChar
  simp [CheckTranslated.showT, CheckGroups.showT, HsText.pack, HsInt.show, List.map_map, h]
  rfl

section Alts
variable {u : HsSet String} {lu : List String}

open CheckTranslated (Peg_Grammar_Types_countedItems)

theorem bindingErrors_eq (hu : SetEq u lu) (w : Bool) (is : List Item) :
    CheckTranslated.altErrors.bindingErrors_496 w u (eItems is) = (CheckGroups.bindingErrors w lu is).map eDiag := by
  rw [eItems_map]
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨l, b, e⟩ := i
    simp only [CheckTranslated.altErrors.bindingErrors_496, HsList.concatMap, List.map_cons, List.flatMap_cons,
      CheckGroups.bindingErrors] at ih ⊢
    rw [ih, List.map_append]
    congr 1
    cases b with
    | none => rfl
    | some n =>
      simp only [eItem, itemBind_mk, itemExpr_mk, itemLoc_mk, hasValue_call hu, isPrefixOf_eq]
      cases w <;> cases CheckGroups.hasValue lu e <;> cases "_".isPrefixOf n <;>
        simp [HsList.append, HsText.append, HsBase.not, eDiag, CheckGroups.diag, String.append_assoc]

/-- The bindings of items with their locations, as the model reads them. -/
def bindingsOf (is : List Item) : List (String × Loc) := is.filterMap fun (l, b, _) => b.map (·, l)

theorem dupInput_eq (is : List Item) :
    HsList.concatMap (fun i => HsList.concatMap (fun b => match b with
        | some n => [(n, [CheckTranslated.Item.itemLoc i])]
        | _ => []) [CheckTranslated.Item.itemBind i]) (eItems is) =
      (bindingsOf is).map fun p => (p.1, [eLoc p.2]) := by
  rw [eItems_map]
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨l, b, e⟩ := i
    have hb : bindingsOf ((l, b, e) :: is) = (b.map (·, l)).toList ++ bindingsOf is := by cases b <;> rfl
    simp only [HsList.concatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
    rw [hb, List.map_cons, List.flatMap_cons, ih, List.map_append]
    cases b <;> simp [eItem]

theorem valuesOf_map (xs : List (String × Loc)) (k : String) :
    valuesOf (xs.map fun p => (p.1, [eLoc p.2])) k = ((xs.filter fun x => x.1 == k).map Prod.snd).map eLoc := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [valuesOf] at ih ⊢
    simp only [List.map_cons, List.filter_cons]
    split <;> simp [ih]

theorem duplicateErrors_eq (is : List Item) :
    CheckTranslated.altErrors.duplicateErrors_509 (eItems is) = (CheckGroups.duplicateErrors is).map eDiag := by
  simp only [CheckTranslated.altErrors.duplicateErrors_509]
  erw [dupInput_eq]
  rw [toList_fromListWith, List.map_map]
  simp only [CheckGroups.duplicateErrors, CheckGroups.secondOccurrences, HsList.concatMap, List.flatMap_map,
    List.map_flatMap]
  have hk : ((fun x : String × List TLoc => x.1) ∘ fun p : String × Loc => (p.1, [eLoc p.2])) = (·.1) := rfl
  rw [hk]
  change _ = List.flatMap _ ((List.map Prod.fst (bindingsOf is)).eraseDups.mergeSort fun a b => decide (a ≤ b))
  congr 1
  funext n
  rw [valuesOf_map]
  simp only [bindingsOf]
  generalize List.map Prod.snd (List.filter (fun x => x.fst == n) (List.filterMap _ is)) = L
  match L with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => simp [CheckGroups.secondOf, eDiag, CheckGroups.diag, HsText.append, String.append_assoc]

theorem eq_ofNat (n m : Nat) : HsBase.eq (Int.ofNat n) (Int.ofNat m) = (n == m) := by
  simp only [HsBase.eq, Int.ofNat_eq_natCast]
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem eq_ofNat_one (n : Nat) : HsBase.eq (Int.ofNat n) 1 = (n == 1) := eq_ofNat n 1
theorem eq_ofNat_zero (n : Nat) : HsBase.eq (Int.ofNat n) 0 = (n == 0) := eq_ofNat n 0

theorem omissionErrors_eq (hu : SetEq u lu) {d v k : HsSet String} {ld lv lk : List String}
    (hd : SetEq d ld) (hv : SetEq v lv) (hk : SetEq k lk) (ty : String → String) (r : CheckGroups.Rule)
    (a : CheckGroups.Alt) :
    CheckTranslated.altErrors.omissionErrors_513 u d v k (eRule ty r) (eAlt a) =
      (CheckGroups.omissionErrors lu ld lv lk r a).map eDiag := by
  have hany : ∀ L : List String, HsList.any (fun x => HsSet.member x k) L = L.any (lk.contains ·) := by
    intro L; simp only [HsList.any]; congr; funext x; exact hk x
  have hlen : HsList.length (Peg_Grammar_Types_countedItems (2 * CheckTranslated.itemsSize (eItems a.items) + 2) u
      (eItems a.items)) = Int.ofNat (CheckGroups.countedItems lu a.items).length := by
    rw [countedItems_call hu, eItems_map]; simp [HsList.length]
  simp only [CheckTranslated.altErrors.omissionErrors_513, CheckGroups.omissionErrors, ruleName_eRule,
    altAction_eAlt, altItems_eAlt, altLoc_eAlt]
  cases a.action with
  | some _ => rfl
  | none =>
    simp only [Option.map_none, hv r.name, HsList.concatMap, itemsValueRefs_eq, hany, hk r.name, HsBase.or, hlen,
      omitsUnitAction_eq hu, discardsValues_eq hd]
    simp only [eq_ofNat_one, eq_ofNat_zero, showT_eq]
    repeat' split
    all_goals first | rfl | simp [eDiag, CheckGroups.diag, HsText.append]

theorem groupErrors_item (w : Bool) (i : TItem) :
    CheckTranslated.altErrors.groupErrors_527 w u i =
      CheckTranslated.altErrors.exprGroupErrors_528 w u (CheckTranslated.Item.itemExpr i) := by
  simp [CheckTranslated.altErrors.groupErrors_527]

mutual
theorem exprGroupErrors_eq (hu : SetEq u lu) (w : Bool) : ∀ e : Expr,
    CheckTranslated.altErrors.exprGroupErrors_528 w u (eExpr e) = (CheckGroups.groupExprErrs w lu e).map eDiag
  | .lit .. | .cls .. | .any | .pred .. | .ref .. | .template .. => by
    simp [eExpr, CheckTranslated.altErrors.exprGroupErrors_528, CheckGroups.groupExprErrs]
  | .star x | .plus x | .opt x | .and x | .not x | .capture x | .discard x | .label _ x _ => by
    simp only [eExpr, CheckTranslated.altErrors.exprGroupErrors_528, CheckGroups.groupExprErrs]
    exact exprGroupErrors_eq hu w x
  | .group alts => by
    simp only [eExpr, CheckTranslated.altErrors.exprGroupErrors_528, CheckGroups.groupExprErrs, HsList.concatMap,
      HsList.append]
    exact altsGroupErrors_eq hu w alts
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega
theorem altsGroupErrors_eq (hu : SetEq u lu) (w : Bool) : ∀ alts : List (List Item),
    (eAlts alts).flatMap (fun is => CheckTranslated.altErrors.bindingErrors_496 w u is ++
        is.flatMap (CheckTranslated.altErrors.groupErrors_527 w u)) =
      (CheckGroups.groupExprErrs.alts w lu alts).map eDiag
  | [] => by simp [eAlts, CheckGroups.groupExprErrs.alts]
  | a :: as => by
    simp only [eAlts, List.flatMap_cons, CheckGroups.groupExprErrs.alts, List.map_append, List.append_assoc]
    rw [bindingErrors_eq hu, itemsGroupErrors_eq hu w a, altsGroupErrors_eq hu w as]
termination_by as => sizeOf as
decreasing_by all_goals simp_wf <;> omega
theorem itemsGroupErrors_eq (hu : SetEq u lu) (w : Bool) : ∀ is : List Item,
    (eItems is).flatMap (CheckTranslated.altErrors.groupErrors_527 w u) =
      (CheckGroups.groupExprErrs.items w lu is).map eDiag
  | [] => by simp [eItems, CheckGroups.groupExprErrs.items]
  | (l, b, e) :: is => by
    simp only [eItems, List.flatMap_cons, CheckGroups.groupExprErrs.items, List.map_append, groupErrors_item,
      itemExpr_mk]
    rw [exprGroupErrors_eq hu w e, itemsGroupErrors_eq hu w is]
termination_by is => sizeOf is
decreasing_by all_goals simp_wf <;> omega
end

/-- `altErrors`: the translated errors of the alternatives of a rule are the
model's, embedded, when the four sets have the same members. -/
theorem altErrors_eq (hu : SetEq u lu) {d v k : HsSet String} {ld lv lk : List String}
    (hd : SetEq d ld) (hv : SetEq v lv) (hk : SetEq k lk) (w : Bool) (ty : String → String)
    (r : CheckGroups.Rule) :
    CheckTranslated.altErrors w u d v k (eRule ty r) = (CheckGroups.altErrors w lu ld lv lk r).map eDiag := by
  simp only [CheckTranslated.altErrors, CheckTranslated.altErrors.alt_491, CheckGroups.altErrors, ruleAlts_eRule,
    HsList.concatMap, HsList.append, List.flatMap_map, List.map_flatMap]
  congr 1
  funext a
  simp only [altItems_eAlt, bindingErrors_eq hu, duplicateErrors_eq, omissionErrors_eq hu hd hv hk,
    itemsGroupErrors_eq hu, List.map_append, List.append_assoc]
  cases w <;> simp

end Alts

end PegHs.CheckBridgeValues
