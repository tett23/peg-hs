import FileTops
import SelfHostedRuntime
import PublicEntryProof
import AssembleValidation
import AssembleTranslatedProof
import ImportResolution
import TemplateExpansionWhole
import TemplateQueue
import TemplatesTranslated
import LabelCheckTheorems
import LabelsBridgeCheck
import LabelsTranslatedProof
import CheckGroupsTheorems
import CheckTranslatedProof
import InnerGeneration
import RenderFinalize
import DiagnosticText

/-!
The public entries of peg-codegen, `generateWithWarnings` and `generate`
(packages/peg-codegen/src/Peg/Codegen.hs), with the stages of the earlier
modules in place of the abstract arguments of Pipeline.pipeline and
InnerGeneration.innerGenerate (ADR 0097 invariants 1 to 3).

`Grammar` is the grammar that the stages pass on. Its expressions, items and
locations are those of LabelCheckModel, which CheckGroupsModel also uses, and
its fields are the fields that one of the stage models reads or writes. Each
stage model reads a view of it:
- `toLabel` is the grammar of LabelCheckModel (`labelWarnings`,
  `stripLabelsAs`), and `stripAs` is `stripLabelsAs` on `Grammar`
  (`toLabel_stripAs`);
- `toCheck` is the grammar of CheckGroupsModel (`check`);
- `toTemplate` is the grammar of TemplateExpansionWhole; the locations
  retained by this model keep all three components;
- ImportResolution takes the rules of `Grammar` as its rules, and `resolve`
  puts the merged rules back into the root grammar
  (`Right root {grammarRules = ...}`).

The stages, in the order of Codegen's `generateWithWarnings`:
- `parse`: `parseGrammar src = parseTops src >>= assemble`, the checked
  translation of PublicParsing (TranslatedEntry, translate-public-entry.awk)
  applied to the start result of the File rule run on the translated runtime
  (`SelfHostedRuntime.runtimeStart`), and the translation of `assemble` from
  GHC's syntax tree (AssembleTranslated, TranslateHaskell.hs).
  `invariant1_runtimeStart_eq` shows that the start result is the
  `startTops` of FileTops for the derivation's reply;
- `resolve`: ImportResolution.resolve, with `lookupLibrary` reading each
  library with the same `tops` and `assembleTops` as `parse` and with
  `libraryErrors` (Import.libraryErrors), and with `Rule.refs`,
  `Rule.relocate` and `directiveNames`, which PublicImportProof shows equal
  to the translated `ruleRefs`, `relocateRule` and `directiveRules`;
- `Inputs.expand`: `expandTemplates` (see the premises);
- `checkStage`: CheckGroups.check with the oracle `oracleOf` that the
  translation of Peg.Grammar.Check computes;
  CheckTranslatedProof.check_translated shows the translated `check`
  returning the same diagnostics;
- `notes`: TemplateQueue.templateNotes;
- `stripAs` and `warningFor`: LabelCheck.stripLabelsAs and labelWarnings,
  with the keys of the translated visited set (`labelWarningsBy tKeyOf`).
  `stripAs_translated` and `warningFor_translated` show that they are what
  the translated `stripLabelsAs` and `labelWarnings` return on the grammar;
- `inner`: InnerGeneration.innerGenerate with InnerGeneration's file-name and
  module-name guards, the same expand, check and notes, `selectMarker`
  (Pragmas) for `freshRestoreMarker`, and RenderFinalize.finalize.

check-pipeline.sh, check-inner-generation.sh, check-assemble-validation.sh,
check-public-parsing.sh and check-import-resolution.sh fix the Haskell that
joins the stages; check-public-generation.sh fixes `generateFromSource`,
the `Generation` record that `generateWithWarnings` returns and
Import.libraryErrors.

Theorems:
- `invariant2_generateWithWarnings`, `invariant2_generate`,
  `invariant2_generateFromSource`: a rejection carries at least one
  diagnostic, and every input gives a diagnostic list or a module text.
- `invariant2_check_rejects_public`, `invariant2_group_error_public`,
  `invariant2_undefined_reference_public`: when `check` rejects the expanded
  grammar (an error of one of its groups, such as a reference to an
  undefined rule), the public entry returns at least one diagnostic and no
  module text.
- `invariant1_generateWithWarnings`: a module text implies that parseTops
  derived the whole input (FileTops.ParsesTo), that the translated assemble
  accepted its items, and that the assemble model accepts their view
  (AssembleTranslatedProof.assemble_agrees); `invariant1_parse_iff` is the
  stage itself.
- `invariant3_generateWithWarnings_text`: a module text is
  `finalize shown marker (render g a marker)` for the expanded, checked
  target grammar, with the marker that selectMarker picks from the first
  render; the target has no template, no template call and no reference to
  a template (TemplateExpansionWhole.Accepted), and `check` accepts it.
  PublicGenerationGHC carries this text to GHC's module grammar.

Premises (the fields of `Inputs` and `Premises`, not proved here):
- `Premises.expandRefines`: the Haskell `expandTemplates` on `Grammar`
  refines the model on the view: on the template view of a grammar, the
  model's result (`ExpandTemplates`, which exists and is unique) is the view
  of the Haskell result, and a rejection's diagnostics are the model's,
  rendered. TemplateExpansionWholeProbe compares the two on parsed grammars.
  The fields of `Grammar` that the view drops are not constrained.
- Unmodelled functions, taken as parameters: the diagnostic texts
  (`Inputs.failure`, `Inputs.note`), the Haskell `Top` items
  of the parsed items (`Inputs.items`), `classify` of the template expansion
  (`classify`), `undefinedExports` (`missing`), `render` and the value of each
  top item (`value`). Pipeline models `[Diagnostic]` as a list of strings: the
  diagnostics of the translated `assemble`, of resolveImports, of the
  template expansion (`templateDiag`) and of `check` and `labelWarnings`
  (`checkDiag`) are the Haskell `Diagnostic` written by
  `DiagnosticText.text`, from which `locationLE` reads the location back
  (`DiagnosticText.loc_text`). The grammar that the translated `assemble`
  returns is read field by field (`ofAssemble`). public-hypotheses.allow lists each
  with the reason that permits it; PublicHypotheses.lean reads them from the
  types of the public theorems.
- The premises of the stage modules that these theorems use. The premises of
  ImportResolution about the libraries are proved here
  (`lookupLibrary_parse_nonempty`, `lookupLibrary_assemble_nonempty`).

PublicPremises shows that `Premises` can be met (`modelInputs_premises`), and
PublicPremisesMeta applies it to Peg.hpeg and PegSyntax.hpeg.
-/

namespace PegHs.PublicGeneration

open PegHs.LabelCheck (Loc Expr Item)

abbrev Diagnostics := PegHs.Pipeline.Diagnostics

/-! ## The grammar between the stages -/

structure Alt where
  loc : Loc
  items : List Item
  action : Option (Loc × String)
  constructor : Option (Loc × String)

structure Rule where
  name : String
  loc : Loc
  params : List (String × (Loc × String))
  templateParams : List (String × Option String)
  type : Loc × String
  annotation : Option Loc
  alts : List Alt

structure Grammar where
  module : Loc × String
  library : Option Loc
  imports : List (Loc × String)
  start : Option (Loc × String)
  entries : List (Loc × String)
  noMemo : List (Loc × String)
  noMemoRepeats : List ((Loc × String) × Int) := []
  languages : List (Loc × String)
  syntaxLoc : Option Loc
  tokens : List (Loc × String)
  trivia : List (Loc × String)
  inline : List (Loc × String)
  recovers : List ((Loc × String) × (Loc × String))
  safe : List (Loc × String)
  expects : List ((Loc × String) × (Loc × String))
  messages : List ((Loc × String) × (Loc × String))
  verbatim : List (Loc × String)
  rules : List Rule
  exports : List (Loc × String) := []
  env : Option (Loc × String) := none
  tabstop : Option (Loc × Int) := none
  derivingClasses : Option (Loc × List (Loc × String)) := none

/-! ## The views of the stage models -/

def Alt.toLabel (a : Alt) : LabelCheck.Alt := ⟨a.loc, a.items, []⟩

def Rule.toLabel (r : Rule) : LabelCheck.Rule :=
  ⟨r.name, r.params.map (·.1), r.alts.map Alt.toLabel, []⟩

def toLabel (g : Grammar) : LabelCheck.Grammar :=
  ⟨g.module, g.start, g.entries, g.recovers, g.safe, g.messages, g.rules.map Rule.toLabel, []⟩

def Alt.toCheck (a : Alt) : CheckGroups.Alt := ⟨a.loc, a.items, a.action, a.constructor⟩

def Rule.toCheck (r : Rule) : CheckGroups.Rule :=
  ⟨r.name, r.loc, r.params.map (·.1), r.templateParams.length, r.annotation,
    r.alts.map Alt.toCheck⟩

def toCheck (g : Grammar) : CheckGroups.Grammar where
  library := g.library
  start := g.start
  entries := g.entries
  noMemo := g.noMemo
  languages := g.languages
  syntaxLoc := g.syntaxLoc
  tokens := g.tokens
  trivia := g.trivia
  inline := g.inline
  recovers := g.recovers
  safe := g.safe
  expects := g.expects
  messages := g.messages
  verbatim := g.verbatim
  rules := g.rules.map Rule.toCheck

-- The location of TemplateExpansionWhole, as its probe writes `Loc f l c`.
def templateLoc (l : Loc) : TemplateSubstitution.Location := ⟨l.file, l.line, l.col⟩

def located (p : Loc × String) : TemplateSubstitution.Location × String := (templateLoc p.1, p.2)

mutual
def exprT : Expr → TemplateSubstitution.Expr
  | .lit t w => .lit t w
  | .cls _ w => .charClass w
  | .any => .any
  | .ref l n args => .ref (templateLoc l) n (args.map (·.2))
  | .group alts => .group (altsT alts)
  | .star x => .star (exprT x)
  | .plus x => .plus (exprT x)
  | .opt x => .opt (exprT x)
  | .and x => .and (exprT x)
  | .not x => .not (exprT x)
  | .capture x => .capture (exprT x)
  | .label l x n => .label (templateLoc l) (exprT x) n
  | .pred b c => .predicate b c.2
  | .template l n as vs => .template (templateLoc l) n (listT as) (vs.map (·.2))
  | .discard x => .discard (exprT x)
termination_by e => sizeOf e

def itemsT : List Item → List (Option String × TemplateSubstitution.Expr)
  | [] => []
  | (_, b, e) :: is => (b, exprT e) :: itemsT is
termination_by is => sizeOf is

def altsT : List (List Item) → List (List (Option String × TemplateSubstitution.Expr))
  | [] => []
  | a :: as => itemsT a :: altsT as
termination_by as => sizeOf as

def listT : List Expr → List TemplateSubstitution.Expr
  | [] => []
  | e :: es => exprT e :: listT es
termination_by es => sizeOf es
end

def Rule.toTemplate (r : Rule) : TemplateExpansionWhole.Rule where
  name := r.name
  location := templateLoc r.loc
  params := r.params.map fun p => (p.1, p.2.2)
  templateParams := r.templateParams
  type := r.type.2
  alts := r.alts.map fun a =>
    { items := itemsT a.items, action := a.action.map (·.2), constructor := a.constructor.map Prod.snd }
  annotation := r.annotation.map templateLoc

def toTemplate (g : Grammar) : TemplateExpansionWhole.Grammar where
  rules := g.rules.map Rule.toTemplate
  start := g.start.toList.map located
  entries := g.entries.map located
  recovers := g.recovers.map (fun p => located p.2)
  nomemo := g.noMemo.map located
  -- The model does not carry `%nomemo-repeat` (root ADR 0139), so the view
  -- of TemplateExpansionWhole (root ADR 0140) has none.
  nomemoRepeats := []
  tokens := g.tokens.map located
  trivia := g.trivia.map located
  inline := g.inline.map located
  expects := g.expects.map (fun p => located p.1)
  syntaxMode := g.syntaxLoc.isSome

/-! ## The grammar that the translated `assemble` builds -/

-- `Grammar` is the Haskell `Grammar` with the expressions of LabelCheckModel
-- and its locations as natural numbers. `ofAssemble` reads it from the
-- value that the translated `assemble` returns (AssembleTranslated), field
-- by field, as LabelsTranslatedProof.pGrammar reads the label check's view.
section OfAssemble
open AssembleTranslated (Located)

def aLoc : AssembleTranslated.Loc → Loc
  | .Loc f l c => ⟨f.toNat, l.toNat, c.toNat⟩

def aLocated {α : Type} : Located α → Loc × α
  | .Located l x => (aLoc l, x)

def aChar (c : HsChar) : LabelCheck.HChar :=
  ⟨c.val, by have := c.isLt; simp [LabelCheck.maxCode]; omega⟩

mutual
def aExpr : AssembleTranslated.Expr → Expr
  | .ELit t w => .lit t w
  | .EClass rs w => .cls (rs.map fun p => (aChar p.1, aChar p.2)) w
  | .EAny => .any
  | .ERef l n as => .ref (aLoc l) n (as.map aLocated)
  | .EGroup alts => .group (aAlts alts)
  | .EStar x => .star (aExpr x)
  | .EPlus x => .plus (aExpr x)
  | .EOpt x => .opt (aExpr x)
  | .EAnd x => .and (aExpr x)
  | .ENot x => .not (aExpr x)
  | .ECapture x => .capture (aExpr x)
  | .ELabel l x n => .label (aLoc l) (aExpr x) n
  | .EPred b c => .pred b (aLocated c)
  | .ETemplate l n as vs => .template (aLoc l) n (aList as) (vs.map aLocated)
  | .EDiscard x => .discard (aExpr x)
def aItems : List AssembleTranslated.Item → List Item
  | [] => []
  | .Item l b e :: is => (aLoc l, b, aExpr e) :: aItems is
def aAlts : List (List AssembleTranslated.Item) → List (List Item)
  | [] => []
  | a :: as => aItems a :: aAlts as
def aList : List AssembleTranslated.Expr → List Expr
  | [] => []
  | e :: es => aExpr e :: aList es
end

def aAlt : AssembleTranslated.Alt → Alt
  | .Alt l is a c => ⟨aLoc l, aItems is, a.map aLocated, c.map aLocated⟩

def aRule : AssembleTranslated.Rule → Rule
  | .Rule n l ps tps ty ann alts =>
    ⟨n, aLoc l, ps.map (fun | .Param x t => (x, aLocated t)),
      tps.map (fun | .TemplateParam x d => (x, d)), aLocated ty, ann.map aLoc, alts.map aAlt⟩

def aPair (p : Located String × Located String) : (Loc × String) × (Loc × String) :=
  (aLocated p.1, aLocated p.2)

/-- The grammar that the translated `assemble` returns, as `Grammar`. -/
def ofAssemble : AssembleTranslated.Grammar → Grammar
  -- `grammarNoMemoRepeats` and `grammarHighlights` (root ADR 0139: the model
  -- does not state their values) are not read.
  | .Grammar m imps lib st ents exps env tab noMemo nmr langs syn toks _ triv inl recs safe expects
      msgs derivs verb rules =>
    { module := aLocated m
      imports := imps.map fun | .Located l p => (aLoc l, HsText.pack p)
      library := lib.map aLoc
      start := st.map aLocated
      entries := ents.map aLocated
      exports := exps.map aLocated
      env := env.map aLocated
      tabstop := tab.map aLocated
      noMemo := noMemo.map aLocated
      noMemoRepeats := nmr.map fun p => (aLocated p.1, p.2)
      languages := langs.map aLocated
      syntaxLoc := syn.map aLoc
      tokens := toks.map aLocated
      trivia := triv.map aLocated
      inline := inl.map aLocated
      recovers := recs.map aPair
      safe := safe.map aLocated
      expects := expects.map aPair
      messages := msgs.map aPair
      derivingClasses := derivs.map fun | .Located l cs => (aLoc l, cs.map aLocated)
      verbatim := verb.map aLocated
      rules := rules.map aRule }

end OfAssemble

/-! ## stripLabelsAs on the grammar -/

def stripAs (m : String) (g : Grammar) : Grammar :=
  { g with
    module := (g.module.1, m)
    recovers := []
    safe := []
    messages := []
    entries := g.entries ++ LabelCheck.recoveryEntries (toLabel g)
    rules := g.rules.map fun r =>
      { r with alts := r.alts.map fun a => { a with items := LabelCheck.stripItems a.items } } }

theorem toLabel_stripAs (m : String) (g : Grammar) :
    toLabel (stripAs m g) = LabelCheck.stripLabelsAs m (toLabel g) := by
  simp [toLabel, stripAs, LabelCheck.stripLabelsAs, LabelCheck.stripLabels, Rule.toLabel,
    Alt.toLabel, Function.comp_def]

/-! ## The functions of resolveImports on the grammar

`Rule.refs`, `Rule.relocate` and `directiveNames` are `ruleRefs`,
`relocateRule` and `directiveRules` of Import.hs on `Grammar`:
PublicImportProof shows that each agrees with the translation of the Haskell
function (ImportTranslated) through `aRule` and `ofAssemble`, on every rule
and grammar of the translated `assemble`. -/

mutual
def exprRefs : Expr → List String
  | .ref _ n _ => [n]
  | .template _ n as _ => n :: listRefs as
  | .group alts => altsRefs alts
  | .star x | .plus x | .opt x | .and x | .not x | .capture x | .label _ x _ | .discard x =>
    exprRefs x
  | .lit .. | .cls .. | .any | .pred .. => []

def itemsRefs : List Item → List String
  | [] => []
  | (_, _, e) :: is => exprRefs e ++ itemsRefs is

def altsRefs : List (List Item) → List String
  | [] => []
  | a :: as => itemsRefs a ++ altsRefs as

def listRefs : List Expr → List String
  | [] => []
  | e :: es => exprRefs e ++ listRefs es
end

-- ruleRefs: the names of the rules and templates that a rule calls.
def Rule.refs (r : Rule) : List String := r.alts.flatMap fun a => itemsRefs a.items

def relocateLoc (i : Nat) (l : Loc) : Loc := { l with file := i }

def relocateLocated {α : Type} (i : Nat) (p : Loc × α) : Loc × α := (relocateLoc i p.1, p.2)

mutual
def relocateExpr (i : Nat) : Expr → Expr
  | .ref l n args => .ref (relocateLoc i l) n (args.map (relocateLocated i))
  | .group alts => .group (relocateAlts i alts)
  | .star x => .star (relocateExpr i x)
  | .plus x => .plus (relocateExpr i x)
  | .opt x => .opt (relocateExpr i x)
  | .and x => .and (relocateExpr i x)
  | .not x => .not (relocateExpr i x)
  | .capture x => .capture (relocateExpr i x)
  | .label l x n => .label (relocateLoc i l) (relocateExpr i x) n
  | .pred b c => .pred b (relocateLocated i c)
  | .template l n as vs => .template (relocateLoc i l) n (relocateList i as) (vs.map (relocateLocated i))
  | .discard x => .discard (relocateExpr i x)
  | e@(.lit ..) | e@(.cls ..) | e@.any => e

def relocateItems (i : Nat) : List Item → List Item
  | [] => []
  | (l, b, e) :: is => (relocateLoc i l, b, relocateExpr i e) :: relocateItems i is

def relocateAlts (i : Nat) : List (List Item) → List (List Item)
  | [] => []
  | a :: as => relocateItems i a :: relocateAlts i as

def relocateList (i : Nat) : List Expr → List Expr
  | [] => []
  | e :: es => relocateExpr i e :: relocateList i es
end

-- relocateRule: every location of the rule in the file of number `i`.
def Rule.relocate (i : Nat) (r : Rule) : Rule :=
  { r with
    loc := relocateLoc i r.loc
    params := r.params.map fun p => (p.1, relocateLocated i p.2)
    type := relocateLocated i r.type
    annotation := r.annotation.map (relocateLoc i)
    alts := r.alts.map fun a =>
      { a with
        loc := relocateLoc i a.loc
        items := relocateItems i a.items
        action := a.action.map (relocateLocated i)
        constructor := a.constructor.map (relocateLocated i) } }

-- directiveRules: the rules named by the directives of a grammar.
def directiveNames (g : Grammar) : List String :=
  g.start.toList.map (·.2)
    ++ (g.entries ++ g.noMemo ++ g.noMemoRepeats.map (·.1) ++ g.tokens ++ g.trivia ++ g.inline).map (·.2)
    ++ g.recovers.map (·.2.2)
    ++ g.expects.map (·.1.2)

-- `null [() | TDirective _ "library" _ _ <- tops]` of resolveImports, negated
-- (check-import-resolution.sh fixes the line).
def isLibraryDirective : AssembleTranslated.Top → Bool
  | .TDirective _ "library" _ _ => true
  | _ => false

/-! ## The diagnostics of resolveImports

Each is the Haskell `Diagnostic` that resolveImports builds, written by
`DiagnosticText.text`, so that `locationLE` reads its location back as
`sortOn diagLoc` does (check-import-resolution.sh fixes the source of the
messages). `inFile` rewrites the file of the location that `DiagnosticText`
reads; PublicImportProof shows that on a written diagnostic it is the
translated `inFile`. -/

def hLoc (l : Loc) : AssembleTranslated.Loc := .Loc l.file l.line l.col

-- `Diagnostic l m` constructs `DiagnosticWith l [Words m]` (root ADR 0138).
def diagnostic (l : AssembleTranslated.Loc) (m : String) : String :=
  DiagnosticText.text (.DiagnosticWith l [.Words m])

-- `Left [Diagnostic (Loc 0 1 1) "missing %module directive"]`
def libraryRoot : String := diagnostic (.Loc 0 1 1) "missing %module directive"

-- `Diagnostic l ("cannot import " <> T.pack p <> ": no such file")`
def noSuchFile (l : Loc) (p : String) : String :=
  diagnostic (hLoc l) ("cannot import " ++ p ++ ": no such file")

-- `Diagnostic l (T.pack p <> " is not a library: it has no %library directive")`
def notALibrary (l : Loc) (p : String) : String :=
  diagnostic (hLoc l) (p ++ " is not a library: it has no %library directive")

-- `Diagnostic l ("undefined rule " <> name <> " in %highlight")`
def missingHighlight (l : Loc) (name : String) : String :=
  diagnostic (hLoc l) ("undefined rule " ++ name ++ " in %highlight")

-- `Diagnostic (ruleLoc r) ("duplicate definition of " <> ruleName r)` of duplicates
def duplicate (r : Rule) : String :=
  diagnostic (hLoc r.loc) ("duplicate definition of " ++ r.name)

-- `inFile i (Diagnostic l m) = Diagnostic (l {locFile = i}) m`
def inFile (i : Nat) (d : String) : String :=
  match DiagnosticText.loc d with
  | .Loc _ l c => diagnostic (.Loc i l c) (DiagnosticText.message d)

/-! ## The environment of the template expansion

`templateEnv` is the environment that Templates.hs gives `expandTemplates`:
`haskellIdents` (the lexer `codeVariables`) and `instanceType`, both
translated from GHC's syntax tree (TemplatesTranslated). `instanceType` reads
only the type code and the template parameters of the rule
(TemplateIdentifiersProof.root_adr0097_i2_instance_type_fields), which
`instanceRule` carries over from the rule of the model. -/

def instanceRule (r : TemplateExpansionWhole.Rule) : TemplatesTranslated.Rule :=
  .Rule r.name (.Loc 0 0 0) [] (r.templateParams.map fun p => .TemplateParam p.1 p.2)
    (.Located (.Loc 0 0 0) r.type) none []

def templateEnv : TemplateExpansionWhole.Env where
  idents := TemplatesTranslated.haskellIdents
  instanceType r tys := TemplatesTranslated.instanceType (instanceRule r) tys

-- The diagnostics of the template expansion: the Haskell `Diagnostic` of
-- the location (file, line, column) and the message, written by
-- `DiagnosticText.text` as those of resolveImports are.
def templateDiag (d : TemplateSubstitution.Diagnostic) : String :=
  diagnostic (.Loc d.1.file d.1.line d.1.col) d.2

-- The diagnostics of `check`, `checkLibrary` and `labelWarnings`: the
-- Haskell `Diagnostic` of the location and the rendered message of the
-- model's diagnostic (`renderMessage lineColumn`, root ADR 0139), written by
-- `DiagnosticText.text` as those of resolveImports are. `checkStage_translated`, `checkLibrary_text` and `warnings_text` show
-- that they are the diagnostics that the translated Check.hs and Labels.hs
-- return, written by `DiagnosticText.text`.
def checkDiag (d : LabelCheck.Diagnostic) : String :=
  diagnostic (hLoc d.loc) (LabelCheck.renderMessage LabelCheck.lineColumn d.msg)

/-! ## The inputs of the stages -/

structure Inputs (T : Type) where
  -- parseTops: the value of each top item and the text of a failure.
  value : FileTops.Kind → Nat → T
  failure : PublicParsing.Failure → String
  -- assemble (translated): the Haskell `Top` items of the parsed items.
  items : List T → List AssembleTranslated.Top
  -- resolveImports (ImportResolution's inputs). A library is read by
  -- `lookupLibrary` below from its text, `lookup p texts`.
  libraryText : String → Option (List Char)
  -- expandTemplates and templateNotes.
  expand : Grammar → Except Diagnostics Grammar
  classify : TemplateExpansionWhole.Grammar → TemplateExpansionWhole.Known
  note : Grammar → String → String
  -- The options of generate and the functions after check.
  strip : Option String
  source : List Nat
  output : List Nat
  missing : Grammar → CheckGroups.Analysis → List String
  render : Grammar → CheckGroups.Analysis → String → String
  shown : String

variable {T : Type}

/-! ## The stages -/

-- assemble on the parsed items: the translation of `Assemble.hs`.
def assembleTops (s : Inputs T) (t : List T) : Except Diagnostics Grammar :=
  match AssembleTranslated.assemble (s.items t) with
  | .ok g => .ok (ofAssemble g)
  | .error ds => .error (ds.map DiagnosticText.text)

noncomputable def parse (s : Inputs T) (input : List Char) : Except Diagnostics Grammar :=
  PublicParsing.translatedGrammar input.utf8Encode.size
    (SelfHostedRuntime.runtimeStart s.value input) s.failure (assembleTops s)

-- The view of the items that AssembleValidation reads.
def view (s : Inputs T) (ts : List T) : List AssembleValidation.Top :=
  AssembleTranslatedProof.view (s.items ts)

-- `(<=)` on `diagLoc`, the order of resolveImports' `sortOn diagLoc`: the
-- derived `Ord` of `Loc` (rule H11; check-public-generation.sh fixes the
-- declaration) on the locations that DiagnosticText reads from the texts.
def locationLE (a b : String) : Bool := compare (DiagnosticText.loc a) (DiagnosticText.loc b) != .gt

-- parseTops and assemble, the two halves of `parse`
-- (`parse s input = (tops s input).bind (assembleTops s)`, `parse_tops`).
noncomputable def tops (s : Inputs T) (input : List Char) : Except Diagnostics (List T) :=
  PublicParsing.translatedPublic s.failure (PublicParsing.translatedRuntime input.utf8Encode.size
    (SelfHostedRuntime.runtimeStart s.value input))

theorem assembleTops_ok_iff (s : Inputs T) (t : List T) (g : Grammar) :
    assembleTops s t = .ok g ↔ ∃ tg, AssembleTranslated.assemble (s.items t) = .ok tg ∧ ofAssemble tg = g := by
  unfold assembleTops
  split <;> simp_all

theorem parse_tops (s : Inputs T) (input : List Char) :
    parse s input = (tops s input).bind (assembleTops s) := rfl

-- The text of each rule's type annotation, which classify reads.
def typeOf (g : Grammar) (n : String) : String :=
  ((g.rules.find? (·.name == n)).map (·.type.2)).getD ""

/-- The oracle of CheckGroupsModel computed by the translation of
Peg.Grammar.Check (`classify`, `codeVariables`, `isUpper`, `toUpper`). With it,
the model's `check` returns the diagnostics of the translated `check` at
every fuel from some bound on (`CheckTranslatedProof.check_translated`, on
`CheckBridge.eGrammar (toCheck g) (typeOf g)`, when the rule names are
distinct, rule H8). -/
def oracleOf (g : Grammar) : CheckGroups.Oracle := CheckBridge.oracleE (toCheck g) (typeOf g)

def checkStage (g : Grammar) : Except Diagnostics CheckGroups.Analysis :=
  match CheckGroups.check (toCheck g) (oracleOf g) with
  | .error ds => .error (ds.map checkDiag)
  | .ok a => .ok a

def notes (s : Inputs T) (g0 : Grammar) : Diagnostics → Diagnostics :=
  TemplateQueue.templateNotes (s.note g0)

-- Import.libraryErrors: `templateNotes g (either id checkLibrary (expandTemplates g))`.
def libraryErrors (s : Inputs T) (g : Grammar) : Diagnostics :=
  notes s g (match s.expand g with
    | .error ds => ds
    | .ok h => (CheckGroups.checkLibrary (toCheck h) (oracleOf h)).map checkDiag)

-- The local `library i (Located l p)` of resolveImports before it relocates
-- anything: `lookup p texts`, parseTops, the `%library` check, assemble and
-- libraryErrors.
noncomputable def lookupLibrary (s : Inputs T) (p : String) : ImportResolution.Library String Rule :=
  match s.libraryText p with
  | none => .noText
  | some text =>
    match tops s text with
    | .error ds => .parseError ds
    | .ok ts =>
      if (s.items ts).any isLibraryDirective then
        match assembleTops s ts with
        | .error ds => .assemblyError ds
        | .ok g => .assembled (libraryErrors s g) g.rules
      else .notLibrary

noncomputable def resolve (s : Inputs T) (g : Grammar) : Except Diagnostics Grammar :=
  match ImportResolution.resolve g.library.isSome libraryRoot g.rules (directiveNames g) []
      g.imports (lookupLibrary s) inFile Rule.relocate noSuchFile notALibrary missingHighlight
      locationLE Rule.name (fun r => r.loc.file) Rule.refs duplicate with
  | .error ds => .error ds
  | .ok rs => .ok { g with rules := rs }

noncomputable def warningFor (s : Inputs T) (g0 g : Grammar) : Diagnostics :=
  notes s g0 ((LabelCheck.labelWarningsBy LabelsBridge.tKeyOf (toLabel g)).map checkDiag)

def finalizeStage (s : Inputs T) (marker text : String) : String :=
  RenderFinalize.finalize s.shown marker text

-- Codegen.generate opts g0.
def inner (s : Inputs T) (g0 : Grammar) : Except Diagnostics String :=
  InnerGeneration.innerGenerate (InnerGeneration.fileNameBad s.source s.output)
    (AssembleTranslated.isModuleName g0.module.2) g0.module.2 g0
    s.expand checkStage (notes s) s.missing s.render Peg.Verification.selectMarker
    (finalizeStage s)

-- The grammar that generateWithWarnings generates: `maybe g (`stripLabelsAs` g) strip`.
def target (s : Inputs T) (g : Grammar) : Grammar :=
  match s.strip.map stripAs with
  | none => g
  | some change => change g

-- Codegen.generateWithWarnings opts strip libraries src.
noncomputable def generateWithWarnings (s : Inputs T) (input : List Char) :
    Except Diagnostics (Pipeline.Generation Grammar) :=
  Pipeline.pipeline (parse s input) (resolve s) s.expand
    (fun g => (checkStage g).map (fun _ => ())) (notes s) (s.strip.map stripAs)
    (warningFor s) (inner s)

-- What the CLI writes: the diagnostics, or the module after
-- `generationModule` is evaluated.
noncomputable def publicModule (s : Inputs T) (input : List Char) : Except Diagnostics String :=
  Pipeline.visible (generateWithWarnings s input)

-- Codegen.generateFromSource opts src: no library, no strip, no warning.
noncomputable def generateFromSource (s : Inputs T) (input : List Char) : Except Diagnostics String :=
  ((parse s input).bind (resolve s)).bind (inner s)

/-! ## Premises -/

-- The relation of the model's result to the result on `Grammar`.
def Refines :
    Except (List TemplateSubstitution.Diagnostic) TemplateExpansionWhole.Grammar →
      Except Diagnostics Grammar → Prop
  | .error ds, .error es => es = ds.map templateDiag
  | .ok g', .ok h => toTemplate h = g'
  | _, _ => False

structure Premises (s : Inputs T) : Prop where
  expandRefines : ∀ g, ∃ r, TemplateExpansionWhole.ExpandTemplates templateEnv s.classify (toTemplate g) r ∧
    Refines r (s.expand g)

/-! ## Each stage: a rejection carries a diagnostic -/

theorem parse_error_nonempty (s : Inputs T) (input : List Char) (ds : Diagnostics)
    (h : parse s input = .error ds) : ds ≠ [] := by
  unfold parse PublicParsing.translatedGrammar at h
  rw [SelfHostedRuntime.invariant1_runtimeStart_eq] at h
  cases hr : PublicParsing.translatedRuntime input.utf8Encode.size
      (FileTops.startTops s.value input (MetaExecution.recognizeFile false input).val) with
  | error e =>
    rw [hr] at h
    simp [PublicParsing.translatedPublic, Except.bind] at h
    rw [← h]
    simp
  | ok t =>
    rw [hr] at h
    simp only [PublicParsing.translatedPublic, Except.bind] at h
    unfold assembleTops at h
    split at h
    · cases h
    · rename_i es he
      cases h
      have := AssembleTranslatedProof.assemble_error_nonempty _ es he
      simpa using this

theorem tops_error_nonempty (s : Inputs T) (input : List Char) (ds : Diagnostics)
    (h : tops s input = .error ds) : ds ≠ [] := by
  unfold tops at h
  rw [SelfHostedRuntime.invariant1_runtimeStart_eq] at h
  cases hr : PublicParsing.translatedRuntime input.utf8Encode.size
      (FileTops.startTops s.value input (MetaExecution.recognizeFile false input).val) with
  | error e =>
    rw [hr] at h
    simp [PublicParsing.translatedPublic] at h
    rw [← h]
    simp
  | ok t =>
    rw [hr] at h
    simp [PublicParsing.translatedPublic] at h

theorem assembleTops_error_nonempty (s : Inputs T) (t : List T) (ds : Diagnostics)
    (h : assembleTops s t = .error ds) : ds ≠ [] := by
  unfold assembleTops at h
  split at h
  · cases h
  · rename_i es he
    cases h
    have := AssembleTranslatedProof.assemble_error_nonempty _ es he
    simpa using this

-- The premises of ImportResolution about the libraries hold: a library that
-- parseTops or assemble rejects carries a diagnostic.
theorem lookupLibrary_parse_nonempty (s : Inputs T) (p : String) (ds : Diagnostics)
    (h : lookupLibrary s p = .parseError ds) : ds ≠ [] := by
  unfold lookupLibrary at h
  split at h
  · cases h
  · split at h
    · cases h; exact tops_error_nonempty s _ _ (by assumption)
    · split at h
      · split at h <;> cases h
      · cases h

theorem lookupLibrary_assemble_nonempty (s : Inputs T) (p : String) (ds : Diagnostics)
    (h : lookupLibrary s p = .assemblyError ds) : ds ≠ [] := by
  unfold lookupLibrary at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; exact assembleTops_error_nonempty s _ _ (by assumption)
        · cases h
      · cases h

theorem resolve_error_nonempty (s : Inputs T) (g : Grammar) (ds : Diagnostics)
    (h : resolve s g = .error ds) : ds ≠ [] := by
  unfold resolve at h
  split at h
  · rename_i es he
    cases h
    exact ImportResolution.invariant2_resolve_error_nonempty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (lookupLibrary_parse_nonempty s) (lookupLibrary_assemble_nonempty s) _ he
  · cases h

theorem expand_error_nonempty (s : Inputs T) (p : Premises s) (g : Grammar) (ds : Diagnostics)
    (h : s.expand g = .error ds) : ds ≠ [] := by
  obtain ⟨r, hx, hr⟩ := p.expandRefines g
  rw [h] at hr
  cases r with
  | error tds =>
    have nonempty := (TemplateExpansionWhole.expandTemplates_whole templateEnv s.classify (toTemplate g)).2.2.1
      tds hx
    simp only [Refines] at hr
    rw [hr]
    simpa using nonempty
  | ok _ => simp [Refines] at hr

theorem expand_ok_accepted (s : Inputs T) (p : Premises s) (g h : Grammar)
    (ok : s.expand g = .ok h) :
    TemplateExpansionWhole.ExpandTemplates templateEnv s.classify (toTemplate g) (.ok (toTemplate h)) ∧
      TemplateExpansionWhole.Accepted (toTemplate g) (toTemplate h) := by
  obtain ⟨r, hx, hr⟩ := p.expandRefines g
  rw [ok] at hr
  cases r with
  | error _ => simp [Refines] at hr
  | ok g' =>
    simp only [Refines] at hr
    rw [hr]
    exact ⟨hx, (TemplateExpansionWhole.expandTemplates_whole templateEnv s.classify (toTemplate g)).2.2.2
      g' hx⟩

theorem check_error_nonempty (g : Grammar) (ds : Diagnostics)
    (h : checkStage g = .error ds) : ds ≠ [] := by
  unfold checkStage at h
  split at h
  · rename_i es he
    cases h
    simpa using CheckGroups.check_error_ne_nil _ _ he
  · cases h

theorem check_ok_iff (g : Grammar) :
    (∃ a, checkStage g = .ok a) ↔ ∃ a, CheckGroups.check (toCheck g) (oracleOf g) = .ok a := by
  unfold checkStage
  cases CheckGroups.check (toCheck g) (oracleOf g) <;> simp

theorem notes_nonempty (s : Inputs T) (g : Grammar) (ds : Diagnostics) (h : ds ≠ []) :
    notes s g ds ≠ [] :=
  TemplateQueue.invariant2_templateNotes_nonempty _ ds h

/-! ## Invariant 2 at the public entries -/

-- Codegen.generate: a diagnostic list with at least one diagnostic, or a text.
theorem invariant2_generate (s : Inputs T) (p : Premises s) (g : Grammar) :
    (∃ ds, ds ≠ [] ∧ inner s g = .error ds) ∨ (∃ code, inner s g = .ok code) :=
  InnerGeneration.diagnosticOrModule _ _ _ g s.expand checkStage (notes s) s.missing s.render _ _
    (expand_error_nonempty s p g) check_error_nonempty (notes_nonempty s g)

theorem inner_error_nonempty (s : Inputs T) (p : Premises s) (g : Grammar) (ds : Diagnostics)
    (h : inner s g = .error ds) : ds ≠ [] :=
  InnerGeneration.failureNonempty _ _ _ g s.expand checkStage (notes s) s.missing s.render _ _
    (expand_error_nonempty s p g) check_error_nonempty (notes_nonempty s g) ds h

-- Codegen.generateWithWarnings, with `generationModule` evaluated.
theorem invariant2_generateWithWarnings (s : Inputs T) (p : Premises s) (input : List Char) :
    (∃ ds, ds ≠ [] ∧ publicModule s input = .error ds) ∨
      (∃ code, publicModule s input = .ok code) :=
  Pipeline.invariant2_diagnosticOrModule (parse s input) (resolve s) s.expand
    (fun g => (checkStage g).map (fun _ => ())) (notes s) (s.strip.map stripAs)
    (warningFor s) (inner s)
    (parse_error_nonempty s input) (resolve_error_nonempty s) (expand_error_nonempty s p)
    (fun g ds h => check_error_nonempty g ds (by
      cases hc : checkStage g <;> simp [hc, Except.map] at h ⊢; exact h))
    (fun g ds h => notes_nonempty s g ds h) (inner_error_nonempty s p)

theorem invariant2_generateFromSource (s : Inputs T) (p : Premises s) (input : List Char) :
    (∃ ds, ds ≠ [] ∧ generateFromSource s input = .error ds) ∨
      (∃ code, generateFromSource s input = .ok code) := by
  unfold generateFromSource
  cases hp : parse s input with
  | error ds => exact Or.inl ⟨ds, parse_error_nonempty s input ds hp, rfl⟩
  | ok g =>
    cases hr : resolve s g with
    | error ds =>
      exact Or.inl ⟨ds, resolve_error_nonempty s g ds hr, by simp only [Except.bind, hr]⟩
    | ok r =>
      simp only [Except.bind, hr]
      rcases invariant2_generate s p r with ⟨ds, ne, h⟩ | ⟨code, h⟩
      · exact Or.inl ⟨ds, ne, h⟩
      · exact Or.inr ⟨code, h⟩

/-! ## Invariant 2 at the public entry: the rejections of `check` -/

-- When `check` rejects the expanded grammar, the public entry returns at
-- least one diagnostic and no module text.
theorem invariant2_check_rejects_public (s : Inputs T) (input : List Char) (parsed g0 g : Grammar)
    (es : List LabelCheck.Diagnostic) (hp : parse s input = .ok parsed) (hr : resolve s parsed = .ok g0)
    (he : s.expand g0 = .ok g) (hc : CheckGroups.check (toCheck g) (oracleOf g) = .error es) :
    ∃ ds, ds ≠ [] ∧ publicModule s input = .error ds ∧ ¬ ∃ code, publicModule s input = .ok code := by
  have hcs : (fun g => (checkStage g).map (fun _ => ())) g = .error (es.map checkDiag) := by
    simp [checkStage, hc, Except.map]
  have failed := Pipeline.invariant2_checkFailure parsed g0 g (es.map checkDiag) (resolve s) s.expand
    (fun g => (checkStage g).map (fun _ => ())) (notes s) (s.strip.map stripAs) (warningFor s)
    (inner s) hr he hcs
  have visible : publicModule s input = .error (notes s g0 (es.map checkDiag)) := by
    unfold publicModule generateWithWarnings
    rw [hp]
    exact failed
  refine ⟨_, notes_nonempty s g0 _ ?_, visible, ?_⟩
  · simpa using CheckGroups.check_error_ne_nil _ _ hc
  · rintro ⟨code, hcode⟩
    rw [visible] at hcode
    cases hcode

-- An error of one of the fifteen groups of `check` (CheckGroups.check_rejects)
-- reaches the public entry.
theorem invariant2_group_error_public (s : Inputs T) (input : List Char) (parsed g0 g : Grammar)
    (hp : parse s input = .ok parsed) (hr : resolve s parsed = .ok g0) (he : s.expand g0 = .ok g)
    {fr : CheckGroups.Rule} {rs : List CheckGroups.Rule} (hl : (toCheck g).library = none)
    (hrules : (toCheck g).rules = fr :: rs) {G : List LabelCheck.Diagnostic}
    (hG : G ∈ CheckGroups.groups (toCheck g) fr (oracleOf g)) {d : LabelCheck.Diagnostic} (hd : d ∈ G) :
    ∃ ds, ds ≠ [] ∧ publicModule s input = .error ds ∧ ¬ ∃ code, publicModule s input = .ok code := by
  obtain ⟨es, hc, _⟩ := CheckGroups.check_rejects (toCheck g) (oracleOf g) hl hrules hG hd
  exact invariant2_check_rejects_public s input parsed g0 g es hp hr he hc

-- A reference to an undefined rule in the expanded grammar (the first group,
-- `undefinedErrors`) reaches the public entry.
theorem invariant2_undefined_reference_public (s : Inputs T) (input : List Char)
    (parsed g0 g : Grammar) (hp : parse s input = .ok parsed) (hr : resolve s parsed = .ok g0)
    (he : s.expand g0 = .ok g) (hl : g.library = none) (hrules : g.rules ≠ [])
    {l : Loc} {n : String} {k : Nat} (href : (l, n, k) ∈ CheckGroups.refs (toCheck g))
    (hundefined : n ∉ CheckGroups.ruleNames (toCheck g)) :
    ∃ ds, ds ≠ [] ∧ publicModule s input = .error ds ∧ ¬ ∃ code, publicModule s input = .ok code := by
  obtain ⟨fr, rs, hfr⟩ : ∃ fr rs, (toCheck g).rules = fr :: rs := by
    cases hg : g.rules with
    | nil => exact absurd hg hrules
    | cons r rs => exact ⟨r.toCheck, rs.map Rule.toCheck, by simp [toCheck, hg]⟩
  have nonempty : CheckGroups.undefinedErrors (toCheck g) ≠ [] := by
    intro empty
    exact hundefined ((CheckGroups.undefinedErrors_nil _).mp empty |>.1 l n k href)
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact invariant2_group_error_public s input parsed g0 g hp hr he (by simp [toCheck, hl]) hfr
    (G := CheckGroups.undefinedErrors (toCheck g)) (by simp [CheckGroups.groups]) hd

/-! ## Invariant 1 at the public entry -/

-- parseGrammar succeeds exactly when parseTops derives the whole input and
-- assemble accepts its items.
theorem invariant1_parse_iff (s : Inputs T) (input : List Char) (g : Grammar) :
    parse s input = .ok g ↔
      ∃ ts tg, FileTops.ParsesTo s.value input ts ∧
        AssembleTranslated.assemble (s.items ts) = .ok tg ∧ ofAssemble tg = g := by
  unfold parse
  rw [SelfHostedRuntime.invariant1_runtimeStart_eq, PublicParsing.invariant1_translated_grammar]
  simp only [assembleTops_ok_iff]
  have entry (ts : List T) :
      FileTops.startTops s.value input (MetaExecution.recognizeFile false input).val =
          .ok input.utf8Encode.size ts ↔ FileTops.ParsesTo s.value input ts := by
    rw [← PublicParsing.invariant1_parseTops_iff _ _ s.failure]
    exact FileTops.invariant1_parseTops_value s.value (MetaExecution.recognizeFile false input).property
      s.failure ts
  simp only [entry]
  constructor
  · rintro ⟨ts, hts, tg, ha, hg⟩
    exact ⟨ts, tg, hts, ha, hg⟩
  · rintro ⟨ts, tg, hts, ha, hg⟩
    exact ⟨ts, hts, tg, ha, hg⟩

theorem invariant1_generateWithWarnings (s : Inputs T) (input : List Char)
    (code : String) (success : publicModule s input = .ok code) :
    ∃ ts tg, FileTops.ParsesTo s.value input ts ∧
      AssembleTranslated.assemble (s.items ts) = .ok tg ∧
      AssembleValidation.assemble (view s ts) = .ok () := by
  unfold publicModule generateWithWarnings at success
  obtain ⟨parsed, _, _, hp, _⟩ := (Pipeline.invariant3_visible_success_iff ..).mp success
  obtain ⟨ts, tg, hts, ha, _⟩ := (invariant1_parse_iff s input parsed).mp hp
  exact ⟨ts, tg, hts, ha, AssembleTranslatedProof.assemble_agrees _ tg ha⟩

-- No derivation of the whole input: one diagnostic and no module.
theorem invariant1_no_derivation (s : Inputs T) (input : List Char)
    (none : ¬ ∃ ts, FileTops.ParsesTo s.value input ts) :
    ∃ ds, ds ≠ [] ∧ publicModule s input = .error ds := by
  cases hp : parse s input with
  | ok g =>
    obtain ⟨ts, _, hts, _⟩ := (invariant1_parse_iff s input g).mp hp
    exact absurd ⟨ts, hts⟩ none
  | error ds =>
    refine ⟨ds, parse_error_nonempty s input ds hp, ?_⟩
    unfold publicModule generateWithWarnings
    rw [hp]
    exact Pipeline.invariant2_parseFailure ..

/-! ## Invariant 3 at the public entry: the text -/

theorem invariant3_generateWithWarnings_text (s : Inputs T) (p : Premises s) (input : List Char)
    (code : String) (success : publicModule s input = .ok code) :
    ∃ parsed resolved g final a,
      parse s input = .ok parsed ∧ resolve s parsed = .ok resolved ∧
      s.expand resolved = .ok g ∧ (∃ a0, checkStage g = .ok a0) ∧
      InnerGeneration.fileNameBad s.source s.output = false ∧
      AssembleTextProof.ModuleNameSyntax
        (target s g).module.2 ∧
      s.expand (target s g) = .ok final ∧
      TemplateExpansionWhole.Accepted (toTemplate (target s g)) (toTemplate final) ∧
      CheckGroups.check (toCheck final) (oracleOf final) = .ok a ∧
      s.missing final a = [] ∧
      code = RenderFinalize.finalize s.shown
        (Peg.Verification.selectMarker (s.render final a ""))
        (s.render final a (Peg.Verification.selectMarker (s.render final a ""))) := by
  unfold publicModule generateWithWarnings inner at success
  obtain ⟨pp, r, g, hp, hr, he, hc, bad, valid, final, a, hf, hca, hm, hcode⟩ :=
    (InnerGeneration.invariant3_public_render_iff ..).mp success
  have hca' : CheckGroups.check (toCheck final) (oracleOf final) = .ok a := by
    unfold checkStage at hca
    split at hca
    · cases hca
    · rename_i a' h'; cases hca; exact h'
  cases hs : s.strip with
  | none =>
    simp only [hs, Option.map_none] at valid hf
    simp only [target, hs, Option.map_none]
    exact ⟨pp, r, g, final, a, hp, hr, he, hc, bad,
      (AssembleTextProof.isModuleName_iff _).mp valid, hf, (expand_ok_accepted s p _ _ hf).2,
      hca', hm, hcode⟩
  | some m =>
    simp only [hs, Option.map_some] at valid hf
    simp only [target, hs, Option.map_some]
    exact ⟨pp, r, g, final, a, hp, hr, he, hc, bad,
      (AssembleTextProof.isModuleName_iff _).mp valid, hf, (expand_ok_accepted s p _ _ hf).2,
      hca', hm, hcode⟩

/-! ## The translated label check on the grammar -/

section Translated
open PegHs.LabelsBridge (eLoc eLocated eItems eExpr eAlts eList eChar eCharPair)

def Alt.toTranslated (a : Alt) : LabelsTranslated.Alt :=
  .Alt (eLoc a.loc) (eItems a.items) (a.action.map eLocated) (a.constructor.map eLocated)

def Rule.toTranslated (r : Rule) : LabelsTranslated.Rule :=
  .Rule r.name (eLoc r.loc) (r.params.map fun p => .Param p.1 (eLocated p.2))
    (r.templateParams.map fun p => .TemplateParam p.1 p.2) (eLocated r.type)
    (r.annotation.map eLoc) (r.alts.map Alt.toTranslated)

/-- The grammar as the value of the Haskell type that Peg.Grammar.Labels
receives (LabelsTranslated.Grammar), including the fields that the label
check and the removal of labels do not read. -/
def toTranslated (g : Grammar) : LabelsTranslated.Grammar :=
  .Grammar (eLocated g.module) (g.imports.map fun p => .Located (eLoc p.1) (p.2.toList.map HsChar.ofChar))
    (g.library.map eLoc) (g.start.map eLocated) (g.entries.map eLocated) (g.exports.map eLocated)
    (g.env.map eLocated) (g.tabstop.map fun p => .Located (eLoc p.1) p.2)
    (g.noMemo.map eLocated) [] (g.languages.map eLocated) (g.syntaxLoc.map eLoc) (g.tokens.map eLocated)
    [] (g.trivia.map eLocated) (g.inline.map eLocated) (g.recovers.map fun p => (eLocated p.1, eLocated p.2))
    (g.safe.map eLocated) (g.expects.map fun p => (eLocated p.1, eLocated p.2))
    (g.messages.map fun p => (eLocated p.1, eLocated p.2))
    (g.derivingClasses.map fun p => .Located (eLoc p.1) (p.2.map eLocated)) (g.verbatim.map eLocated)
    (g.rules.map Rule.toTranslated)

theorem toTranslated_corr (g : Grammar) : LabelsBridge.GrammarCorr (toTranslated g) (toLabel g) where
  start := rfl
  entries := rfl
  recovers := rfl
  safe := rfl
  rules := by
    show LabelsBridge.RulesCorr (g.rules.map Rule.toTranslated) (g.rules.map Rule.toLabel)
    induction g.rules with
    | nil => exact .nil
    | cons r rs ih =>
      refine .cons ⟨rfl, ?_, ?_⟩ ih
      · simp [Rule.toTranslated, Rule.toLabel, LabelsTranslated.Rule.ruleParams, Function.comp_def,
          LabelsTranslated.Param.paramName]
      · simp [Rule.toTranslated, Rule.toLabel, LabelsTranslated.Rule.ruleAlts, Alt.toTranslated, Alt.toLabel,
          LabelsTranslated.Alt.altLoc, LabelsTranslated.Alt.altItems, LabelsBridge.eGalts, Function.comp_def]

/-- `warningFor` is what the translated `labelWarnings` returns on the grammar:
at every fuel from some bound on, its warnings are the warnings `warningFor`
renders, embedded in the translated types. -/
theorem warningFor_translated (g : Grammar) :
    LabelsBridge.Eventually (fun n => LabelsTranslated.labelWarnings n (toTranslated g) =
      (LabelCheck.labelWarningsBy LabelsBridge.tKeyOf (toLabel g)).map LabelsBridge.eDiag) :=
  LabelsBridge.labelWarnings_translated (toTranslated_corr g)

open PegHs.LabelsTranslatedProof (pLoc pLocated pChar pExpr pItem pItems pAlts pList pRule pAlt pGrammar) in
mutual
theorem pExpr_e : (e : Expr) → pExpr (eExpr e) = e
  | .lit .. | .any => by simp [LabelsBridge.eExpr, pExpr]
  | .cls rs w => by
    simp only [LabelsBridge.eExpr, pExpr, List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id rs]
    apply List.map_congr_left
    intro p _
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    rfl
  | .ref l n as => by
    simp [LabelsBridge.eExpr, pExpr, LabelsBridge.eLoc, pLoc, LabelsBridge.eLocated, pLocated, Function.comp_def]
  | .group alts => by simp only [LabelsBridge.eExpr, pExpr]; rw [pAlts_e alts]
  | .star x => by simp only [LabelsBridge.eExpr, pExpr]; rw [pExpr_e x]
  | .plus x => by simp only [LabelsBridge.eExpr, pExpr]; rw [pExpr_e x]
  | .opt x => by simp only [LabelsBridge.eExpr, pExpr]; rw [pExpr_e x]
  | .and x => by simp only [LabelsBridge.eExpr, pExpr]; rw [pExpr_e x]
  | .not x => by simp only [LabelsBridge.eExpr, pExpr]; rw [pExpr_e x]
  | .capture x => by simp only [LabelsBridge.eExpr, pExpr]; rw [pExpr_e x]
  | .discard x => by simp only [LabelsBridge.eExpr, pExpr]; rw [pExpr_e x]
  | .label l x n => by
    simp only [LabelsBridge.eExpr, pExpr]; rw [pExpr_e x]
    simp [LabelsBridge.eLoc, pLoc]
  | .pred b c => by simp [LabelsBridge.eExpr, pExpr, LabelsBridge.eLocated, pLocated, LabelsBridge.eLoc, pLoc]
  | .template l n as vs => by
    simp only [LabelsBridge.eExpr, pExpr]; rw [pList_e as]
    simp [LabelsBridge.eLoc, pLoc, LabelsBridge.eLocated, pLocated, Function.comp_def]
termination_by e => sizeOf e
theorem pItems_e : (is : List Item) → pItems (eItems is) = is
  | [] => by simp [LabelsBridge.eItems, pItems]
  | (l, b, e) :: is => by
    simp only [LabelsBridge.eItems, pItems, pItem]; rw [pExpr_e e, pItems_e is]
    simp [LabelsBridge.eLoc, pLoc]
termination_by is => sizeOf is
theorem pAlts_e : (as : List (List Item)) → pAlts (eAlts as) = as
  | [] => by simp [LabelsBridge.eAlts, pAlts]
  | a :: as => by simp only [LabelsBridge.eAlts, pAlts]; rw [pItems_e a, pAlts_e as]
termination_by as => sizeOf as
theorem pList_e : (es : List Expr) → pList (eList es) = es
  | [] => by simp [LabelsBridge.eList, pList]
  | e :: es => by simp only [LabelsBridge.eList, pList]; rw [pExpr_e e, pList_e es]
termination_by es => sizeOf es
end

open PegHs.LabelsTranslatedProof (pLoc pLocated pChar pExpr pItem pItems pAlts pList pRule pAlt pGrammar pPair) in
theorem pGrammar_toTranslated (g : Grammar) : pGrammar (toTranslated g) = toLabel g := by
  simp only [pGrammar, toTranslated, toLabel, LabelsTranslated.Grammar.grammarModule,
    LabelsTranslated.Grammar.grammarStart, LabelsTranslated.Grammar.grammarEntries,
    LabelsTranslated.Grammar.grammarRecovers, LabelsTranslated.Grammar.grammarSafe,
    LabelsTranslated.Grammar.grammarMessages, LabelsTranslated.Grammar.grammarRules, List.map_map, Option.map_map]
  have hl : ∀ p : Loc × String, pLocated (eLocated p) = p := by
    intro p; obtain ⟨⟨f, l, c⟩, x⟩ := p; simp [LabelsBridge.eLocated, LabelsBridge.eLoc, pLocated, pLoc]
  have hlf : (pLocated ∘ eLocated) = id := funext hl
  have hpair : ∀ p : (Loc × String) × (Loc × String), pPair (eLocated p.1, eLocated p.2) = p := by
    intro p; simp [pPair, hl]
  have hloc : ∀ l : Loc, pLoc (eLoc l) = l := by
    intro l; obtain ⟨f, l, c⟩ := l; simp [LabelsBridge.eLoc, pLoc]
  have hrule : ∀ r : Rule, pRule r.toTranslated = r.toLabel := by
    intro r
    simp only [pRule, Rule.toTranslated, Rule.toLabel, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [pAlt, Alt.toTranslated, Alt.toLabel, pItems_e, hloc]
  simp [hl, hlf, hpair, hrule, Function.comp_def]

/-- `stripAs` is what the translated `stripLabelsAs` returns on the grammar,
under the projection of LabelsTranslatedProof. -/
theorem stripAs_translated (m : String) (g : Grammar) :
    PegHs.LabelsTranslatedProof.pGrammar (LabelsTranslated.stripLabelsAs m (toTranslated g)) =
      toLabel (stripAs m g) := by
  rw [PegHs.LabelsTranslatedProof.stripLabelsAs_translated, pGrammar_toTranslated, toLabel_stripAs]

/-! ## The diagnostics of check and labelWarnings

The translated Check.hs and Labels.hs return the Haskell `Diagnostic` of
Peg.Grammar, each in the types of its own translation. `ofCheckDiag` and
`ofLabelsDiag` carry it to the types of AssembleTranslated, which
`DiagnosticText.text` writes. -/

def ofCheckLoc : CheckTranslated.Loc → AssembleTranslated.Loc
  | .Loc f l c => .Loc f l c

def ofCheckPart : CheckTranslated.MessagePart → AssembleTranslated.MessagePart
  | .Words t => .Words t
  | .Place p => .Place (ofCheckLoc p)

def ofCheckDiag : CheckTranslated.Diagnostic → AssembleTranslated.Diagnostic
  | .DiagnosticWith l ps => .DiagnosticWith (ofCheckLoc l) (ps.map ofCheckPart)

def ofLabelsLoc : LabelsTranslated.Loc → AssembleTranslated.Loc
  | .Loc f l c => .Loc f l c

def ofLabelsPart : LabelsTranslated.MessagePart → AssembleTranslated.MessagePart
  | .Words t => .Words t
  | .Place p => .Place (ofLabelsLoc p)

def ofLabelsDiag : LabelsTranslated.Diagnostic → AssembleTranslated.Diagnostic
  | .DiagnosticWith l ps => .DiagnosticWith (ofLabelsLoc l) (ps.map ofLabelsPart)

theorem render_words (m : String) :
    DiagnosticText.renderMessage DiagnosticText.lineColumn [.Words m] = m := by
  simp [DiagnosticText.renderMessage]

/-- `lineColumn` of Peg.Grammar on a location of the model is
`LabelCheck.lineColumn`. -/
theorem lineColumn_hLoc (l : LabelCheck.Loc) :
    DiagnosticText.lineColumn (hLoc l) = LabelCheck.lineColumn l := by
  simp only [hLoc, DiagnosticText.lineColumn, LabelCheck.lineColumn,
    ← DiagnosticText.ofList_intChars_ofNat]
  simp [String.ofList_append, String.append_assoc]

theorem render_check (ps : List LabelCheck.MessagePart) :
    DiagnosticText.renderMessage DiagnosticText.lineColumn (ps.map (ofCheckPart ∘ CheckBridge.ePart)) =
      LabelCheck.renderMessage LabelCheck.lineColumn ps := by
  simp only [DiagnosticText.renderMessage, LabelCheck.renderMessage, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  cases p with
  | words t => rfl
  | place l => exact lineColumn_hLoc l

theorem render_labels (ps : List LabelCheck.MessagePart) :
    DiagnosticText.renderMessage DiagnosticText.lineColumn ((LabelsBridge.eParts ps).map ofLabelsPart) =
      LabelCheck.renderMessage LabelCheck.lineColumn ps := by
  simp only [DiagnosticText.renderMessage, LabelCheck.renderMessage, LabelsBridge.eParts, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  cases p with
  | words t => rfl
  | place l => exact lineColumn_hLoc l

/-- `checkDiag` writes the model's diagnostic as the Haskell `Diagnostic`
that the translated Check.hs returns for it (CheckBridge.eDiag). -/
theorem checkDiag_check (d : LabelCheck.Diagnostic) :
    DiagnosticText.text (ofCheckDiag (CheckBridge.eDiag d)) = checkDiag d := by
  unfold checkDiag diagnostic
  refine DiagnosticText.text_eq_iff.mpr ⟨rfl, ?_⟩
  simp only [CheckBridge.eDiag, ofCheckDiag, DiagnosticText.diagParts, List.map_map, render_words]
  exact render_check d.msg

/-- `checkDiag` writes the model's diagnostic as the Haskell `Diagnostic`
that the translated Labels.hs returns for it (LabelsBridge.eDiag). -/
theorem checkDiag_labels (d : LabelCheck.Diagnostic) :
    DiagnosticText.text (ofLabelsDiag (LabelsBridge.eDiag d)) = checkDiag d := by
  unfold checkDiag diagnostic
  refine DiagnosticText.text_eq_iff.mpr ⟨rfl, ?_⟩
  simp only [LabelsBridge.eDiag, ofLabelsDiag, DiagnosticText.diagParts, render_words]
  exact render_labels d.msg

/-- `checkStage` rejects with the diagnostics of the translated `check`,
written by `DiagnosticText.text`, at every fuel from some bound on, when the
rule names are distinct (rule H8). -/
theorem checkStage_translated (g : Grammar) (hnodup : ((toCheck g).rules.map (·.name)).Nodup) :
    CheckBridge.Eventually (fun n =>
      (CheckBridge.errs (CheckTranslated.check n (CheckBridge.eGrammar (toCheck g) (typeOf g)))).map
        (·.map (DiagnosticText.text ∘ ofCheckDiag)) = CheckBridge.errs (checkStage g)) := by
  obtain ⟨N, hN⟩ := CheckTranslatedProof.check_translated (toCheck g) (typeOf g) hnodup
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  rw [hN n hn]
  unfold checkStage oracleOf
  cases CheckGroups.check (toCheck g) (CheckBridge.oracleE (toCheck g) (typeOf g)) <;>
    simp [CheckBridge.errs, Function.comp_def, checkDiag_check]

/-- The diagnostics of `checkLibrary` in `libraryErrors` are those of the
translated `checkLibrary`, written by `DiagnosticText.text`, at every fuel
from some bound on, when the rule names are distinct (rule H8). -/
theorem checkLibrary_text (g : Grammar) (hnodup : ((toCheck g).rules.map (·.name)).Nodup) :
    CheckBridge.Eventually (fun n =>
      (CheckTranslated.checkLibrary n (CheckBridge.eGrammar (toCheck g) (typeOf g))).map
        (DiagnosticText.text ∘ ofCheckDiag) =
      (CheckGroups.checkLibrary (toCheck g) (oracleOf g)).map checkDiag) := by
  obtain ⟨N, hN⟩ := CheckTranslatedProof.checkLibrary_translated (toCheck g) (typeOf g) hnodup
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  rw [hN n hn, List.map_map]
  congr 1
  funext d
  exact checkDiag_check d

/-- The warnings that `warningFor` writes are those of the translated
`labelWarnings`, written by `DiagnosticText.text`, at every fuel from some
bound on. -/
theorem warnings_text (g : Grammar) :
    LabelsBridge.Eventually (fun n =>
      (LabelsTranslated.labelWarnings n (toTranslated g)).map (DiagnosticText.text ∘ ofLabelsDiag) =
      (LabelCheck.labelWarningsBy LabelsBridge.tKeyOf (toLabel g)).map checkDiag) := by
  obtain ⟨N, hN⟩ := warningFor_translated g
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  rw [hN n hn, List.map_map]
  congr 1
  funext d
  exact checkDiag_labels d

end Translated

/-! ## The text of a diagnostic of check and labelWarnings -/

theorem checkDiag_loc (d : LabelCheck.Diagnostic) : DiagnosticText.loc (checkDiag d) = hLoc d.loc := by
  unfold checkDiag diagnostic
  rw [DiagnosticText.loc_text]
  rfl

theorem checkDiag_message (d : LabelCheck.Diagnostic) :
    DiagnosticText.message (checkDiag d) = LabelCheck.renderMessage LabelCheck.lineColumn d.msg := by
  unfold checkDiag diagnostic
  rw [DiagnosticText.message_text]
  exact render_words _

/-- Root ADR 0139 replaces `checkDiag_injective`: two diagnostics of the model
have the same text exactly when their locations and rendered messages are
equal. -/
theorem checkDiag_eq_iff {d e : LabelCheck.Diagnostic} :
    checkDiag d = checkDiag e ↔ d.loc = e.loc ∧
      LabelCheck.renderMessage LabelCheck.lineColumn d.msg =
      LabelCheck.renderMessage LabelCheck.lineColumn e.msg := by
  unfold checkDiag diagnostic
  rw [DiagnosticText.text_eq_iff]
  simp only [AssembleTranslated.Diagnostic.diagLoc, DiagnosticText.diagParts, render_words]
  obtain ⟨⟨f, l, c⟩, m⟩ := d
  obtain ⟨⟨f', l', c'⟩, m'⟩ := e
  simp only [hLoc, AssembleTranslated.Loc.Loc.injEq, LabelCheck.Loc.mk.injEq]
  constructor <;> rintro ⟨⟨h1, h2, h3⟩, h4⟩ <;> exact ⟨⟨by omega, by omega, by omega⟩, h4⟩

/-- Root ADR 0139 I3. -/
theorem adr0139_i3_check_diag_eq_iff {d e : LabelCheck.Diagnostic} :
    checkDiag d = checkDiag e ↔ d.loc = e.loc ∧
      LabelCheck.renderMessage LabelCheck.lineColumn d.msg =
      LabelCheck.renderMessage LabelCheck.lineColumn e.msg :=
  checkDiag_eq_iff

/-- Root ADR 0139, the row "`[.words "ab"]` and `[.words "a", .words "b"]`
at one location" (I3). -/
theorem adr0139_i3_split_words_same_check_diag (l : LabelCheck.Loc) :
    checkDiag ⟨l, [.words "ab"]⟩ = checkDiag ⟨l, [.words "a", .words "b"]⟩ :=
  checkDiag_eq_iff.mpr ⟨rfl, by simp [LabelCheck.renderMessage]⟩

end PegHs.PublicGeneration

#print axioms PegHs.PublicGeneration.toLabel_stripAs
#print axioms PegHs.PublicGeneration.warningFor_translated
#print axioms PegHs.PublicGeneration.stripAs_translated
#print axioms PegHs.PublicGeneration.invariant2_generate
#print axioms PegHs.PublicGeneration.invariant2_generateWithWarnings
#print axioms PegHs.PublicGeneration.invariant2_generateFromSource
#print axioms PegHs.PublicGeneration.invariant1_parse_iff
#print axioms PegHs.PublicGeneration.invariant1_generateWithWarnings
#print axioms PegHs.PublicGeneration.invariant1_no_derivation
#print axioms PegHs.PublicGeneration.invariant3_generateWithWarnings_text
#print axioms PegHs.PublicGeneration.invariant2_check_rejects_public
#print axioms PegHs.PublicGeneration.invariant2_group_error_public
#print axioms PegHs.PublicGeneration.invariant2_undefined_reference_public
#print axioms PegHs.PublicGeneration.lookupLibrary_parse_nonempty
#print axioms PegHs.PublicGeneration.lookupLibrary_assemble_nonempty
#print axioms PegHs.PublicGeneration.checkStage_translated
#print axioms PegHs.PublicGeneration.checkLibrary_text
#print axioms PegHs.PublicGeneration.warnings_text
#print axioms PegHs.PublicGeneration.checkDiag_eq_iff
#print axioms PegHs.PublicGeneration.adr0139_i3_check_diag_eq_iff
