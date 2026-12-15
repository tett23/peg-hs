import Std

/-! Strict recognition for root ADR 0131. A completed result carries either a
position, ordinary failure or the emission that escaped to the caller. The
trace records emissions at the lookahead that caught them. -/

namespace PegHs.StrictLabelObservation

structure Emission where
  site : Nat
  position : Nat
  labelName : String
  deriving BEq, DecidableEq, Repr

inductive Reply where
  | ok (ending : Nat)
  | fail
  | throw (emission : Emission)
  deriving BEq, DecidableEq, Repr

structure Catch where
  positive : Bool
  start : Nat
  emission : Emission
  deriving BEq, Repr

structure Observation where
  reply : Reply
  caught : List Catch
  deriving BEq, Repr

inductive Expr (rules : Nat) where
  | empty
  | byte (value : UInt8)
  | call (rule : Fin rules)
  | seq (first second : Expr rules)
  | choice (first second : Expr rules)
  | look (positive : Bool) (operand : Expr rules)
  | label (site : Nat) (name : String) (operand : Expr rules)
  deriving Repr

abbrev Grammar (rules : Nat) := Fin rules → Expr rules
abbrev Calls (rules : Nat) := Fin rules → Nat → Option Observation

def addPrefix (initial suffix : Observation) : Observation :=
  { suffix with caught := initial.caught ++ suffix.caught }

def lookahead (positive : Bool) (start : Nat) (result : Observation) : Observation :=
  match result.reply with
  | .ok _ => ⟨if positive then .ok start else .fail, result.caught⟩
  | .fail => ⟨if positive then .fail else .ok start, result.caught⟩
  | .throw e => ⟨if positive then .fail else .ok start, result.caught ++ [⟨positive, start, e⟩]⟩

-- The local operator consumes a throw. Its caller can see an ordinary
-- success or failure and the trace still records where it was caught.
theorem lookahead_does_not_throw (positive : Bool) (start : Nat)
    (result : Observation) (e : Emission) :
    (lookahead positive start result).reply ≠ .throw e := by
  cases result with
  | mk reply caught => cases reply <;> cases positive <;> intro impossible <;> cases impossible

theorem lookahead_records_catch (positive : Bool) (start : Nat)
    (e : Emission) (caught : List Catch) :
    (lookahead positive start ⟨.throw e, caught⟩).caught =
      caught ++ [⟨positive, start, e⟩] := by
  rfl

-- An erased operand that fails at the same lookahead gives its caller the
-- same reply. Whether erasure preserves the operand failure is separate.
theorem lookahead_reply_of_throw_eq_failure (positive : Bool) (start : Nat)
    (e : Emission) (labelled erased : List Catch) :
    (lookahead positive start ⟨.throw e, labelled⟩).reply =
      (lookahead positive start ⟨.fail, erased⟩).reply := by
  rfl

def body (input : List UInt8) (call : Calls rules) : Expr rules → Nat → Option Observation
  | .empty, start => some ⟨.ok start, []⟩
  | .byte value, start =>
      some ⟨if input[start]? == some value then .ok (start + 1) else .fail, []⟩
  | .call rule, start => call rule start
  | .seq first second, start => do
      let result ← body input call first start
      match result.reply with
      | .ok ending => return addPrefix result (← body input call second ending)
      | _ => return result
  | .choice first second, start => do
      let result ← body input call first start
      match result.reply with
      | .fail => return addPrefix result (← body input call second start)
      | _ => return result
  | .look positive operand, start =>
      lookahead positive start <$> body input call operand start
  | .label site name operand, start => do
      let result ← body input call operand start
      match result.reply with
      | .fail => return { result with reply := .throw ⟨site, start, name⟩ }
      | _ => return result

-- The bound applies to rule calls. Exhaustion is separate from failure so
-- that it cannot cause a later alternative to run.
def run (grammar : Grammar rules) (input : List UInt8) :
    Nat → Expr rules → Nat → Option Observation
  | 0 => body input (fun _ _ => none)
  | n + 1 => body input (fun rule pos => run grammar input n (grammar rule) pos)

def erase : Expr rules → Expr rules
  | .seq first second => .seq (erase first) (erase second)
  | .choice first second => .choice (erase first) (erase second)
  | .look positive operand => .look positive (erase operand)
  | .label _ _ operand => erase operand
  | other => other

structure Comparison where
  labelled : Option Observation
  erased : Option Observation

def compare (grammar : Grammar rules) (input : List UInt8) (fuel start : Nat)
    (entry : Expr rules) : Comparison :=
  ⟨run grammar input fuel entry start,
   run (fun rule => erase (grammar rule)) input fuel (erase entry) start⟩

def acceptsAll (input : List UInt8) (result : Observation) : Prop :=
  result.reply = .ok input.length

-- The obligations below name the conditions to check for a particular
-- grammar and context. The static checker has not yet been linked to them.
def UncaughtErasesToFailure (grammar : Grammar rules) (entry : Expr rules) (site : Nat) : Prop :=
  ∀ input fuel start labelled erased actual,
    (compare grammar input fuel start entry).labelled = some labelled →
    (compare grammar input fuel start entry).erased = some erased →
    labelled.reply = .throw actual → actual.site = site → erased.reply = .fail

def CaughtLookaheadPreservesReply (grammar : Grammar rules) (operand : Expr rules)
    (positive : Bool) (site : Nat) : Prop :=
  ∀ input fuel start labelled erased actual,
    (compare grammar input fuel start operand).labelled = some labelled →
    (compare grammar input fuel start operand).erased = some erased →
    labelled.reply = .throw actual → actual.site = site →
    (lookahead positive start labelled).reply = (lookahead positive start erased).reply

def CaughtEntryPreservesAcceptance (grammar : Grammar rules) (entry : Expr rules) : Prop :=
  ∀ input fuel start labelled erased,
    (compare grammar input fuel start entry).labelled = some labelled →
    (compare grammar input fuel start entry).erased = some erased →
    labelled.caught ≠ [] → (∀ e, labelled.reply ≠ .throw e) →
    (acceptsAll input labelled ↔ acceptsAll input erased)

end PegHs.StrictLabelObservation
