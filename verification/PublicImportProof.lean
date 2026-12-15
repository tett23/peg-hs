import PublicGeneration
import ImportTranslated

/-!
ADR 0097: the functions of resolveImports that PublicGeneration's `resolve`
uses on `Grammar` are those of Import.hs. ImportTranslated is the translation
of `ruleRefs`, `relocateRule`, `directiveRules` and `inFile` from GHC's
syntax tree
(TranslateHaskell.hs, check-translate-import.sh), with the types of the
translation of Assemble.hs. On every rule and grammar of the translation:

- `refs_agrees`: `Rule.refs (aRule r)` is `ruleRefs r`;
- `relocate_agrees`: `aRule (relocateRule i r)` is `Rule.relocate i (aRule r)`,
  for every file number `i`;
- `directiveNames_agrees`: `directiveNames (ofAssemble g)` is
  `directiveRules g`;
- `inFile_agrees`: on a diagnostic written by `DiagnosticText.text`,
  `inFile i` writes the translated `inFile i` of it.
-/

namespace PegHs.PublicGeneration.ImportProof

open PegHs.PublicGeneration
open PegHs.LabelCheck (Loc Expr Item)

/-! ## ruleRefs -/

mutual
theorem expr_refs : ∀ e : AssembleTranslated.Expr,
    exprRefs (aExpr e) = ImportTranslated.ruleRefs.exprRefs_140 e
  | .ELit .. | .EClass .. | .EAny | .ERef .. | .EPred .. => by
    simp [aExpr, exprRefs, ImportTranslated.ruleRefs.exprRefs_140]
  | .EGroup alts => by
    simp only [aExpr, exprRefs, ImportTranslated.ruleRefs.exprRefs_140, alts_refs alts]
  | .EStar x | .EPlus x | .EOpt x | .EAnd x | .ENot x | .ECapture x | .EDiscard x => by
    simp only [aExpr, exprRefs, ImportTranslated.ruleRefs.exprRefs_140, expr_refs x]
  | .ELabel l x n => by
    simp only [aExpr, exprRefs, ImportTranslated.ruleRefs.exprRefs_140, expr_refs x]
  | .ETemplate l n as vs => by
    simp only [aExpr, exprRefs, ImportTranslated.ruleRefs.exprRefs_140, list_refs as]

theorem items_refs : ∀ is : List AssembleTranslated.Item,
    itemsRefs (aItems is) =
      HsList.concatMap (fun i => ImportTranslated.ruleRefs.exprRefs_140 i.itemExpr) is
  | [] => by simp [aItems, itemsRefs, HsList.concatMap]
  | .Item l b e :: is => by
    simp only [aItems, itemsRefs, expr_refs e, items_refs is]
    simp [HsList.concatMap, AssembleTranslated.Item.itemExpr]

theorem alts_refs : ∀ as : List (List AssembleTranslated.Item),
    altsRefs (aAlts as) =
      HsList.concatMap (fun a => HsList.concatMap
        (fun i => ImportTranslated.ruleRefs.exprRefs_140 i.itemExpr) a) as
  | [] => by simp [aAlts, altsRefs, HsList.concatMap]
  | a :: as => by
    simp only [aAlts, altsRefs, items_refs a, alts_refs as]
    simp [HsList.concatMap]

theorem list_refs : ∀ es : List AssembleTranslated.Expr,
    listRefs (aList es) = HsList.concatMap ImportTranslated.ruleRefs.exprRefs_140 es
  | [] => by simp [aList, listRefs, HsList.concatMap]
  | e :: es => by
    simp only [aList, listRefs, expr_refs e, list_refs es]
    simp [HsList.concatMap]
end

theorem refs_agrees (r : AssembleTranslated.Rule) :
    (aRule r).refs = ImportTranslated.ruleRefs r := by
  cases r with
  | Rule n l ps tps ty ann as =>
    simp only [aRule, Rule.refs, ImportTranslated.ruleRefs, AssembleTranslated.Rule.ruleAlts]
    induction as with
    | nil => simp [HsList.concatMap]
    | cons a as ih =>
      cases a
      simp_all [aAlt, items_refs, HsList.concatMap, AssembleTranslated.Alt.altItems]

/-! ## relocateRule -/

theorem loc_at (i : Nat) (l : AssembleTranslated.Loc) :
    aLoc (ImportTranslated.relocateRule.at__178 (i : Int) l) =
      relocateLoc i (aLoc l) := by
  cases l
  simp [aLoc, ImportTranslated.relocateRule.at__178, relocateLoc,
    AssembleTranslated.Loc.locLine, AssembleTranslated.Loc.locColumn]

theorem located_at {α : Type} [Inhabited α] (i : Nat) (p : AssembleTranslated.Located α) :
    aLocated (ImportTranslated.relocateRule.located_179 (i : Int) p) =
      relocateLocated i (aLocated p) := by
  cases p
  simp [aLocated, ImportTranslated.relocateRule.located_179, relocateLocated, loc_at]

mutual
theorem expr_at (i : Nat) : ∀ e : AssembleTranslated.Expr,
    aExpr (ImportTranslated.relocateRule.expr_188 (i : Int) e) =
      relocateExpr i (aExpr e)
  | .ELit .. | .EClass .. | .EAny => by
    simp [aExpr, relocateExpr, ImportTranslated.relocateRule.expr_188]
  | .ERef l n args => by
    simp [aExpr, relocateExpr, ImportTranslated.relocateRule.expr_188, loc_at,
      located_at, Function.comp_def]
  | .EGroup alts => by
    simp only [aExpr, relocateExpr, ImportTranslated.relocateRule.expr_188]
    rw [alts_at i alts]
  | .EStar x | .EPlus x | .EOpt x | .EAnd x | .ENot x | .ECapture x | .EDiscard x => by
    simp only [aExpr, relocateExpr, ImportTranslated.relocateRule.expr_188, expr_at i x]
  | .ELabel l x n => by
    simp only [aExpr, relocateExpr, ImportTranslated.relocateRule.expr_188, expr_at i x,
      loc_at]
  | .EPred b c => by
    simp only [aExpr, relocateExpr, ImportTranslated.relocateRule.expr_188, located_at]
  | .ETemplate l n as vs => by
    simp only [aExpr, relocateExpr, ImportTranslated.relocateRule.expr_188, loc_at]
    rw [list_at i as]
    simp [located_at, Function.comp_def]

theorem items_at (i : Nat) : ∀ is : List AssembleTranslated.Item,
    aItems (is.map (ImportTranslated.relocateRule.item_187 (i : Int))) =
      relocateItems i (aItems is)
  | [] => by simp [aItems, relocateItems]
  | .Item l b e :: is => by
    simp only [List.map, aItems, relocateItems, ImportTranslated.relocateRule.item_187,
      AssembleTranslated.Item.itemLoc, AssembleTranslated.Item.itemBind,
      AssembleTranslated.Item.itemExpr, loc_at, expr_at i e, items_at i is]

theorem alts_at (i : Nat) : ∀ as : List (List AssembleTranslated.Item),
    aAlts (as.map fun a => a.map (ImportTranslated.relocateRule.item_187 (i : Int))) =
      relocateAlts i (aAlts as)
  | [] => by simp [aAlts, relocateAlts]
  | a :: as => by
    simp only [List.map, aAlts, relocateAlts, items_at i a, alts_at i as]

theorem list_at (i : Nat) : ∀ es : List AssembleTranslated.Expr,
    aList (es.map (ImportTranslated.relocateRule.expr_188 (i : Int))) =
      relocateList i (aList es)
  | [] => by simp [aList, relocateList]
  | e :: es => by
    simp only [List.map, aList, relocateList, expr_at i e, list_at i es]
end

theorem relocate_agrees (i : Nat) (r : AssembleTranslated.Rule) :
    aRule (ImportTranslated.relocateRule (i : Int) r) =
      (aRule r).relocate i := by
  cases r with
  | Rule n l ps tps ty ann as =>
    have params : ∀ ps : List AssembleTranslated.Param,
        (HsList.concatMap (fun p => [AssembleTranslated.Param.Param p.paramName
          (ImportTranslated.relocateRule.located_179 (i : Int) p.paramType)]) ps).map
            (fun | .Param p t => (p, aLocated t)) =
          (ps.map fun | .Param p t => (p, aLocated t)).map
            fun p => (p.1, relocateLocated i p.2) := by
      intro ps
      induction ps with
      | nil => simp [HsList.concatMap]
      | cons p ps ih =>
        cases p
        simp_all [HsList.concatMap, AssembleTranslated.Param.paramName,
          AssembleTranslated.Param.paramType, located_at]
    have alts : ∀ as : List AssembleTranslated.Alt,
        (as.map (ImportTranslated.relocateRule.alt_180 (i : Int))).map aAlt =
          (as.map aAlt).map fun a =>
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
          simp only [List.map, ih, ImportTranslated.relocateRule.alt_180, aAlt,
            AssembleTranslated.Alt.altLoc, AssembleTranslated.Alt.altItems,
            AssembleTranslated.Alt.altAction, AssembleTranslated.Alt.altConstructor, loc_at,
            items_at]
          cases act <;> cases con <;> simp [HsMaybe.fmap, located_at]
    simp only [ImportTranslated.relocateRule, aRule, Rule.relocate,
      AssembleTranslated.Rule.ruleName, AssembleTranslated.Rule.ruleLoc,
      AssembleTranslated.Rule.ruleParams, AssembleTranslated.Rule.ruleTemplateParams,
      AssembleTranslated.Rule.ruleType, AssembleTranslated.Rule.ruleAnnotation,
      AssembleTranslated.Rule.ruleAlts, loc_at, located_at, params, alts]
    cases ann <;> simp [HsMaybe.fmap, loc_at]

/-! ## directiveRules -/

theorem located_name {α : Type} [Inhabited α] (p : AssembleTranslated.Located α) :
    (aLocated p).2 = p.unLoc := by
  cases p
  rfl

theorem directiveNames_agrees (g : AssembleTranslated.Grammar) :
    directiveNames (ofAssemble g) = ImportTranslated.directiveRules g := by
  cases g
  simp [directiveNames, ofAssemble, ImportTranslated.directiveRules, HsList.append,
    HsMaybe.maybeToList, AssembleTranslated.Grammar.grammarStart,
    AssembleTranslated.Grammar.grammarEntries, AssembleTranslated.Grammar.grammarNoMemo,
    AssembleTranslated.Grammar.grammarNoMemoRepeats,
    AssembleTranslated.Grammar.grammarTokens, AssembleTranslated.Grammar.grammarTrivia,
    AssembleTranslated.Grammar.grammarInline, AssembleTranslated.Grammar.grammarRecovers,
    AssembleTranslated.Grammar.grammarExpects, located_name, aPair, Function.comp_def]
  split <;> simp_all [located_name]

/-! ## inFile -/

/-- `ImportTranslated.inFile` moves the file with `relocateDiagnostic`
(root ADR 0140), which keeps the line and the column, so the rendered message
stays (`DiagnosticText.renderMessage_relocate_file`, root ADR 0139 I4). -/
theorem inFile_agrees (i : Nat) (d : AssembleTranslated.Diagnostic) :
    inFile i (DiagnosticText.text d) = DiagnosticText.text (ImportTranslated.inFile (i : Int) d) := by
  have keeps : ∀ l : AssembleTranslated.Loc,
      (AssembleTranslated.Loc.Loc (i : Int) l.locLine l.locColumn).locLine = l.locLine ∧
        (AssembleTranslated.Loc.Loc (i : Int) l.locLine l.locColumn).locColumn = l.locColumn :=
    fun _ => ⟨rfl, rfl⟩
  have hr := DiagnosticText.renderMessage_relocate_file _ keeps d
  obtain ⟨⟨f, l, c⟩, ps⟩ := d
  unfold inFile diagnostic
  rw [DiagnosticText.loc_text, DiagnosticText.message_text]
  refine DiagnosticText.text_eq_iff.mpr ⟨rfl, ?_⟩
  simp only [ImportTranslated.inFile]
  rw [hr]
  simp [DiagnosticText.renderMessage, DiagnosticText.diagParts]

/-! ## Root ADR 0140 I7 -/

/-- A location moved to the file `i`. -/
def toFile (i : Int) : AssembleTranslated.Loc → AssembleTranslated.Loc
  | .Loc _ line col => .Loc i line col

/-- Root ADR 0140 I7: the translated `inFile i` moves the location of the
diagnostic and the location of every `Place` of its parts to the file `i`,
and keeps the words. -/
theorem adr0140_i7_in_file_relocates (i : Int) (l : AssembleTranslated.Loc)
    (parts : List AssembleTranslated.MessagePart) :
    ImportTranslated.inFile i (.DiagnosticWith l parts) =
      .DiagnosticWith (toFile i l) (parts.map fun
        | .Place q => .Place (toFile i q)
        | .Words t => .Words t) := by
  obtain ⟨f, line, col⟩ := l
  simp only [ImportTranslated.inFile, AssembleTranslated.relocateDiagnostic, toFile,
    AssembleTranslated.Loc.locLine, AssembleTranslated.Loc.locColumn]
  congr 1

/-- The row of the boundary table of root ADR 0140 for I7. -/
theorem adr0140_i7_row :
    ImportTranslated.inFile 2
        (.DiagnosticWith (.Loc 0 3 4) [.Words "undefined rule ", .Place (.Loc 0 5 6), .Words "."]) =
      .DiagnosticWith (.Loc 2 3 4) [.Words "undefined rule ", .Place (.Loc 2 5 6), .Words "."] := by
  rfl

end PegHs.PublicGeneration.ImportProof
