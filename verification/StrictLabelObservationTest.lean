import Lean
import StrictLabelObservation

namespace PegHs.StrictLabelObservation.Test

def a : Expr 0 := .byte 97
def b : Expr 0 := .byte 98
def labelA : Expr 0 := .label 0 "L" a
def noRules : Grammar 0 := Fin.elim0
def input : List UInt8 := [120, 98]
def start := 1
def expected : Emission := ⟨0, start, "L"⟩

-- root ADR 0131 I1 and I2. Both runs use nonzero start in the same input.
def adr0131_i1_uncaught := compare noRules input 0 start (.choice labelA b)
#guard adr0131_i1_uncaught.labelled == some ⟨.throw expected, []⟩
#guard adr0131_i1_uncaught.erased == some ⟨.ok 2, []⟩

def adr0131_i1_caught_same := compare noRules input 0 start (.seq (.look false labelA) b)
#guard adr0131_i1_caught_same.labelled == some ⟨.ok 2, [⟨false, start, expected⟩]⟩
#guard adr0131_i1_caught_same.erased == some ⟨.ok 2, []⟩

def adr0131_i2_caught_changes := compare noRules input 0 start (.seq (.look false (.choice labelA b)) b)
#guard adr0131_i2_caught_changes.labelled == some ⟨.ok 2, [⟨false, start, expected⟩]⟩
#guard adr0131_i2_caught_changes.erased == some ⟨.fail, []⟩

-- A positive lookahead catches the emission and returns ordinary failure.
#guard (compare noRules input 0 start (.look true labelA)).labelled ==
  some ⟨.fail, [⟨true, start, expected⟩]⟩

-- A previous catch remains distinct from a later uncaught emission.
#guard (compare noRules input 0 start (.seq (.look false labelA) (.label 1 "M" a))).labelled ==
  some ⟨.throw ⟨1, start, "M"⟩, [⟨false, start, expected⟩]⟩

-- An exhausted rule call yields no observation, rather than failing normally.
#guard (compare (fun _ : Fin 1 => .label 0 "L" (.byte 97)) input 0 start (.call 0)).labelled == none

open Lean Elab Command in
run_cmd do
  for declaration in [``lookahead_does_not_throw, ``lookahead_records_catch,
      ``lookahead_reply_of_throw_eq_failure] do
    let axioms ← collectAxioms declaration
    unless axioms.isEmpty do
      throwError "{declaration} unexpectedly depends on {axioms}"

end PegHs.StrictLabelObservation.Test
