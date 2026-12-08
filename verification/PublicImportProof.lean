import PublicGeneration
import ImportTranslated

/-!
ADR 0097: the functions of resolveImports that PublicGeneration's `resolve`
uses on `Grammar` are those of Import.hs. ImportTranslated is the translation
of `ruleRefs`, `relocateRule` and `directiveRules` from GHC's syntax tree
(TranslateHaskell.hs, check-translate-import.sh), with the types of the
translation of Assemble.hs. On every rule and grammar of the translation:

- `refs_agrees`: `Rule.refs` of the view is `ruleRefs`;
- `relocate_agrees`: the view of `relocateRule i` is `Rule.relocate i` of
  the view, for every file number `i`;
- `directiveNames_agrees`: `directiveNames` of the view is `directiveRules`.
-/

namespace PegHs.PublicGeneration.ImportProof

open PegHs.PublicGeneration
open PegHs.LabelCheck (Loc Expr Item)

/-! ## ruleRefs -/

mutual
theorem expr_refs : ∀ e : AssembleTranslated.Expr,
    exprRefs (Assembled.expr e) = ImportTranslated.ruleRefs.exprRefs_124 e
  | .ELit .. | .EClass .. | .EAny | .ERef .. | .EPred .. => by
    simp [Assembled.expr, exprRefs, ImportTranslated.ruleRefs.exprRefs_124]
  | .EGroup alts => by
    simp only [Assembled.expr, exprRefs, ImportTranslated.ruleRefs.exprRefs_124, alts_refs alts]
  | .EStar x | .EPlus x | .EOpt x | .EAnd x | .ENot x | .ECapture x | .EDiscard x => by
    simp only [Assembled.expr, exprRefs, ImportTranslated.ruleRefs.exprRefs_124, expr_refs x]
  | .ELabel l x n => by
    simp only [Assembled.expr, exprRefs, ImportTranslated.ruleRefs.exprRefs_124, expr_refs x]
  | .ETemplate l n as vs => by
    simp only [Assembled.expr, exprRefs, ImportTranslated.ruleRefs.exprRefs_124, list_refs as]

theorem items_refs : ∀ is : List AssembleTranslated.Item,
    itemsRefs (Assembled.items is) =
      HsList.concatMap (fun i => ImportTranslated.ruleRefs.exprRefs_124 i.itemExpr) is
  | [] => by simp [Assembled.items, itemsRefs, HsList.concatMap]
  | .Item l b e :: is => by
    simp only [Assembled.items, Assembled.item, itemsRefs, expr_refs e, items_refs is]
    simp [HsList.concatMap, AssembleTranslated.Item.itemExpr]

theorem alts_refs : ∀ as : List (List AssembleTranslated.Item),
    altsRefs (Assembled.alts' as) =
      HsList.concatMap (fun a => HsList.concatMap
        (fun i => ImportTranslated.ruleRefs.exprRefs_124 i.itemExpr) a) as
  | [] => by simp [Assembled.alts', altsRefs, HsList.concatMap]
  | a :: as => by
    simp only [Assembled.alts', altsRefs, items_refs a, alts_refs as]
    simp [HsList.concatMap]

theorem list_refs : ∀ es : List AssembleTranslated.Expr,
    listRefs (Assembled.list es) = HsList.concatMap ImportTranslated.ruleRefs.exprRefs_124 es
  | [] => by simp [Assembled.list, listRefs, HsList.concatMap]
  | e :: es => by
    simp only [Assembled.list, listRefs, expr_refs e, list_refs es]
    simp [HsList.concatMap]
end

theorem refs_agrees (r : AssembleTranslated.Rule) :
    (Assembled.rule r).refs = ImportTranslated.ruleRefs r := by
  cases r with
  | Rule n l ps tps ty ann as =>
    simp only [Assembled.rule, Rule.refs, ImportTranslated.ruleRefs, AssembleTranslated.Rule.ruleAlts]
    induction as with
    | nil => simp [HsList.concatMap]
    | cons a as ih =>
      cases a
      simp_all [Assembled.alt, items_refs, HsList.concatMap, AssembleTranslated.Alt.altItems]

/-! ## relocateRule -/

theorem loc_at (i : Nat) (l : AssembleTranslated.Loc) :
    Assembled.loc (ImportTranslated.relocateRule.at__162 (i : Int) l) =
      relocateLoc i (Assembled.loc l) := by
  cases l
  simp [Assembled.loc, ImportTranslated.relocateRule.at__162, relocateLoc,
    AssembleTranslated.Loc.locLine, AssembleTranslated.Loc.locColumn]

theorem located_at {α : Type} [Inhabited α] (i : Nat) (p : AssembleTranslated.Located α) :
    Assembled.located (ImportTranslated.relocateRule.located_163 (i : Int) p) =
      relocateLocated i (Assembled.located p) := by
  cases p
  simp [Assembled.located, ImportTranslated.relocateRule.located_163, relocateLocated, loc_at]

mutual
theorem expr_at (i : Nat) : ∀ e : AssembleTranslated.Expr,
    Assembled.expr (ImportTranslated.relocateRule.expr_172 (i : Int) e) =
      relocateExpr i (Assembled.expr e)
  | .ELit .. | .EClass .. | .EAny => by
    simp [Assembled.expr, relocateExpr, ImportTranslated.relocateRule.expr_172]
  | .ERef l n args => by
    simp [Assembled.expr, relocateExpr, ImportTranslated.relocateRule.expr_172, loc_at,
      located_at, Function.comp_def]
  | .EGroup alts => by
    simp only [Assembled.expr, relocateExpr, ImportTranslated.relocateRule.expr_172]
    rw [alts_at i alts]
  | .EStar x | .EPlus x | .EOpt x | .EAnd x | .ENot x | .ECapture x | .EDiscard x => by
    simp only [Assembled.expr, relocateExpr, ImportTranslated.relocateRule.expr_172, expr_at i x]
  | .ELabel l x n => by
    simp only [Assembled.expr, relocateExpr, ImportTranslated.relocateRule.expr_172, expr_at i x,
      loc_at]
  | .EPred b c => by
    simp only [Assembled.expr, relocateExpr, ImportTranslated.relocateRule.expr_172, located_at]
  | .ETemplate l n as vs => by
    simp only [Assembled.expr, relocateExpr, ImportTranslated.relocateRule.expr_172, loc_at]
    rw [list_at i as]
    simp [located_at, Function.comp_def]

theorem items_at (i : Nat) : ∀ is : List AssembleTranslated.Item,
    Assembled.items (is.map (ImportTranslated.relocateRule.item_171 (i : Int))) =
      relocateItems i (Assembled.items is)
  | [] => by simp [Assembled.items, relocateItems]
  | .Item l b e :: is => by
    simp only [List.map, Assembled.items, relocateItems, ImportTranslated.relocateRule.item_171,
      Assembled.item, AssembleTranslated.Item.itemLoc, AssembleTranslated.Item.itemBind,
      AssembleTranslated.Item.itemExpr, loc_at, expr_at i e, items_at i is]

theorem alts_at (i : Nat) : ∀ as : List (List AssembleTranslated.Item),
    Assembled.alts' (as.map fun a => a.map (ImportTranslated.relocateRule.item_171 (i : Int))) =
      relocateAlts i (Assembled.alts' as)
  | [] => by simp [Assembled.alts', relocateAlts]
  | a :: as => by
    simp only [List.map, Assembled.alts', relocateAlts, items_at i a, alts_at i as]

theorem list_at (i : Nat) : ∀ es : List AssembleTranslated.Expr,
    Assembled.list (es.map (ImportTranslated.relocateRule.expr_172 (i : Int))) =
      relocateList i (Assembled.list es)
  | [] => by simp [Assembled.list, relocateList]
  | e :: es => by
    simp only [List.map, Assembled.list, relocateList, expr_at i e, list_at i es]
end

theorem relocate_agrees (i : Nat) (r : AssembleTranslated.Rule) :
    Assembled.rule (ImportTranslated.relocateRule (i : Int) r) =
      (Assembled.rule r).relocate i := by
  cases r with
  | Rule n l ps tps ty ann as =>
    have params : ∀ ps : List AssembleTranslated.Param,
        (HsList.concatMap (fun p => [AssembleTranslated.Param.Param p.paramName
          (ImportTranslated.relocateRule.located_163 (i : Int) p.paramType)]) ps).map
            (fun | .Param p t => (p, Assembled.located t)) =
          (ps.map fun | .Param p t => (p, Assembled.located t)).map
            fun p => (p.1, relocateLocated i p.2) := by
      intro ps
      induction ps with
      | nil => simp [HsList.concatMap]
      | cons p ps ih =>
        cases p
        simp_all [HsList.concatMap, AssembleTranslated.Param.paramName,
          AssembleTranslated.Param.paramType, located_at]
    have alts : ∀ as : List AssembleTranslated.Alt,
        (as.map (ImportTranslated.relocateRule.alt_164 (i : Int))).map Assembled.alt =
          (as.map Assembled.alt).map fun a =>
            { a with
              loc := relocateLoc i a.loc
              items := relocateItems i a.items
              action := a.action.map (relocateLocated i)
              constructor := a.constructor.map (relocateLocated i) } := by
      intro as
      induction as with
      | nil => rfl
      | cons a as ih =>
        cases a with
        | Alt l is act con =>
          simp only [List.map, ih, ImportTranslated.relocateRule.alt_164, Assembled.alt,
            AssembleTranslated.Alt.altLoc, AssembleTranslated.Alt.altItems,
            AssembleTranslated.Alt.altAction, AssembleTranslated.Alt.altConstructor, loc_at,
            items_at]
          cases act <;> cases con <;> simp [HsMaybe.fmap, located_at]
    simp only [ImportTranslated.relocateRule, Assembled.rule, Rule.relocate,
      AssembleTranslated.Rule.ruleName, AssembleTranslated.Rule.ruleLoc,
      AssembleTranslated.Rule.ruleParams, AssembleTranslated.Rule.ruleTemplateParams,
      AssembleTranslated.Rule.ruleType, AssembleTranslated.Rule.ruleAnnotation,
      AssembleTranslated.Rule.ruleAlts, loc_at, located_at, params, alts]
    cases ann <;> simp [HsMaybe.fmap, loc_at]

/-! ## directiveRules -/

theorem located_name {α : Type} [Inhabited α] (p : AssembleTranslated.Located α) :
    (Assembled.located p).2 = p.unLoc := by
  cases p
  rfl

theorem directiveNames_agrees (g : AssembleTranslated.Grammar) :
    directiveNames (Assembled.grammar g) = ImportTranslated.directiveRules g := by
  cases g
  simp [directiveNames, Assembled.grammar, ImportTranslated.directiveRules, HsList.append,
    HsMaybe.maybeToList, AssembleTranslated.Grammar.grammarStart,
    AssembleTranslated.Grammar.grammarEntries, AssembleTranslated.Grammar.grammarNoMemo,
    AssembleTranslated.Grammar.grammarTokens, AssembleTranslated.Grammar.grammarTrivia,
    AssembleTranslated.Grammar.grammarInline, AssembleTranslated.Grammar.grammarRecovers,
    AssembleTranslated.Grammar.grammarExpects, located_name, Function.comp_def]
  split <;> simp_all [located_name]

end PegHs.PublicGeneration.ImportProof
