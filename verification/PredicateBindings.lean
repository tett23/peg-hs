import MetagrammarPredicates
import EnvironmentEval

namespace PegHs.PredicateBindings
open MetagrammarPredicates SemanticPredicates EnvironmentEval

def captureName : Kind → Option String
  | .depth => none
  | .typeText => some "ty"
  | .unicodeEscape => some "h"
  | .classItem => some "s"
  | .nameIs => some "n"
  | _ => some "c"

def predicateEnv (k : Kind) (env : EnvironmentEval.Env) : SemanticPredicates.Env :=
  { depth := env.depth, captured := (captureName k).map env.lookup |>.getD [] }

-- A call, under any labels, of a rule whose value is the text it reads.
-- `textRules` lists those rules: one alternative, no action, and a body that
-- is a single `$(...)` (root ADR 0141).
def callsTextRule (textRules : List Nat) : Body → Bool
  | .label _ _ a => callsTextRule textRules a
  | .call _ rule => textRules.contains rule
  | _ => false

def bindsText (textRules : List Nat) : Body → Bool
  | .capture _ => true
  | a => callsTextRule textRules a

-- A rule starts with no local text bindings. Text captures and calls of
-- rules whose value is their text create bindings; a later binding with the
-- same name shadows the previous one.
def scope (sites : Array Site) (textRules : List Nat) (bound : List String) :
    Body → Option (List String)
  | .eps | .terminal _ | .call .. => some bound
  | .predicate i => do
      let site ← sites[i]?
      let kind ← classifySite site
      guard ((captureName kind).all bound.contains)
      return bound
  | .seq a b => do scope sites textRules (← scope sites textRules bound a) b
  | .alt a b => do
      let left ← scope sites textRules bound a
      let right ← scope sites textRules bound b
      return left.filter right.contains
  | .ahead a | .notAhead a => do
      let _ ← scope sites textRules bound a
      return bound
  | .star a | .starLoop a => do
      let after ← scope sites textRules bound a
      guard (bound.all after.contains)
      return bound
  | .capture a | .action _ a | .label _ _ a => scope sites textRules bound a
  | .bind _ name a => do
      let after ← scope sites textRules bound a
      if bindsText textRules a then return name :: after
      else return after.filter (· != name)

def allScoped (sites : Array Site) (textRules : List Nat) (rules : Array Body) :=
  rules.all fun body => (scope sites textRules [] body).isSome

theorem invariant1_local_captures :
    allScoped MetaTerminal1.predicateSites MetaTerminal1.textRules
      MetaTerminal1.environmentBodyTable = true ∧
    allScoped MetaTerminal2.predicateSites MetaTerminal2.textRules
      MetaTerminal2.environmentBodyTable = true := by
  decide +kernel

end PegHs.PredicateBindings
