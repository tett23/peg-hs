import MetaExecution

/-!
The suffix predicate of `%nomemo-repeat` in the metagrammar (root ADR 0141).

`Directive` reads `n:(Ident ^ident)` and then reads the suffix `-repeat` only
when the predicate `n == T.pack "nomemo"` holds. The predicate is classified
as `SemanticPredicates.Kind.nameIs`, and `PredicateBindings.scope` counts the
binding of `n` because `Ident` is a rule whose value is the text it reads.

Theorems:
- `adr0141_i4_meta_binding_text` (I4): with the hooks of the metagrammar
  execution, a successful binding stores the text that the bound body read.
- `adr0141_i1_nameIs_site`: the predicate site of `Directive` is classified
  as `nameIs` (the I1 row of the boundary table).
- `adr0141_i2_nomemo_repeat_accepted`, `adr0141_i2_nomemo_accepted`,
  `adr0141_i2_token_repeat_rejected`: the I2 and I4 rows, running the
  `Directive` rule of both metagrammars on a directive line.
- `adr0141_i3_text_rule_binds`, `adr0141_i3_other_rule_unbound`: the I3 rows,
  applying `scope` to concrete bodies.

Premises: none besides those of MetaExecution.lean. That the Haskell value of
a rule whose body is a single `$(...)` is the captured text is a promise of
the generator, as for `.bind _ name (.capture _)`, and is not proved here.
-/

namespace PegHs.NomemoSuffix
open PegHs PegHs.EnvironmentEval PegHs.MetagrammarPredicates PegHs.MetaExecution

/-- I4: in the metagrammar execution, a successful binding stores, under the
bound name, the text that the bound body read. -/
theorem adr0141_i4_meta_binding_text (mode : Bool) (input : List Char) (fuel site : Nat)
    (name : String) (body : Body) (remaining rest : Nat) (env out : Env)
    (ran : runFuel (context mode input) (fuel + 1) (.bind site name body) remaining env =
      some (.ok rest out)) :
    out.lookup name = matchedText input remaining rest := by
  obtain ⟨calls, hooks⟩ : ∃ calls, (context mode input).hooks =
      EnvironmentDepth.hooks calls (fun _ _ _ => none) := by
    cases mode
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have source : (context mode input).input = input := by cases mode <;> rfl
  simp only [runFuel, hooks, source] at ran
  split at ran
  · simp only [EnvironmentDepth.hooks, EnvironmentDepth.bindShape, Option.some.injEq,
      Reply.ok.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    simp [Env.lookup, Env.put, Env.putDepth]
  · simp_all

/-! ## The boundary table -/

/-- The predicate site of `Directive`, as both tables retain it. -/
def nomemoSite : Site := ("Directive", true, " n == T.pack \"nomemo\" ")

/-- The I1 row: the site of the suffix predicate is classified as `nameIs`. -/
theorem adr0141_i1_nameIs_site :
    classifySite nomemoSite = some .nameIs ∧
    MetaTerminal1.predicateSites.contains nomemoSite = true ∧
    MetaTerminal2.predicateSites.contains nomemoSite = true := by
  decide +kernel

/-- The rule number of `Directive`: thirteenth in `Peg.hpeg` (`MetaTerminal1.textRules = [8]`)
and seventeenth in `PegSyntax.hpeg` (`MetaTerminal2.textRules = [12]`). -/
def directiveRule (mode : Bool) : Nat :=
  if mode then 16 else 12

def bound (env : Env) (name : String) : Bool :=
  env.captures.any fun pair => pair.1 == name

/-- Run `Directive` from the start of `line` with enough fuel. -/
def runDirective (mode : Bool) (line : String) (fuel : Nat) : Option Reply :=
  runFuel (context mode line.toList) fuel ((context mode line.toList).rules (directiveRule mode))
    line.length {}

/-- A run that succeeds at the end of the line with an environment that
satisfies `p`. -/
private def rowCheck (r : Option Reply) (p : Env → Bool) : Bool :=
  match r with
  | some (.ok 0 env) => p env
  | _ => false

private theorem of_rowCheck {r : Option Reply} {p : Env → Bool} (h : rowCheck r p = true) :
    ∃ env, r = some (.ok 0 env) ∧ p env = true := by
  unfold rowCheck at h
  split at h
  · exact ⟨_, rfl, h⟩
  · cases h

/-- The I2 and I4 row `%nomemo-repeat Foo 1`: `n` is `nomemo`, the predicate
holds, and the suffix is read. -/
theorem adr0141_i2_nomemo_repeat_accepted (mode : Bool) :
    ∃ fuel env, runDirective mode "%nomemo-repeat Foo 1" fuel = some (.ok 0 env) ∧
      env.lookup "n" = "nomemo".toList ∧ env.lookup "suffix" = "-repeat".toList ∧
      env.lookup "raw" = "Foo 1".toList := by
  have h : rowCheck (runDirective mode "%nomemo-repeat Foo 1" 2000) (fun env =>
      env.lookup "n" == "nomemo".toList && env.lookup "suffix" == "-repeat".toList &&
        env.lookup "raw" == "Foo 1".toList) = true := by
    cases mode <;> decide +kernel
  obtain ⟨env, ran, ok⟩ := of_rowCheck h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨2000, env, ran, ok.1.1, ok.1.2, ok.2⟩

/-- The I2 row `%nomemo Foo`: the predicate holds, but there is no suffix to
read, so `suffix` stays unbound. -/
theorem adr0141_i2_nomemo_accepted (mode : Bool) :
    ∃ fuel env, runDirective mode "%nomemo Foo" fuel = some (.ok 0 env) ∧
      env.lookup "n" = "nomemo".toList ∧ bound env "suffix" = false ∧
      env.lookup "raw" = "Foo".toList := by
  have h : rowCheck (runDirective mode "%nomemo Foo" 2000) (fun env =>
      env.lookup "n" == "nomemo".toList && !bound env "suffix" &&
        env.lookup "raw" == "Foo".toList) = true := by
    cases mode <;> decide +kernel
  obtain ⟨env, ran, ok⟩ := of_rowCheck h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  exact ⟨2000, env, ran, ok.1.1, ok.1.2, ok.2⟩

/-- The I2 row `%token-repeat Foo`: `n` is `token`, the predicate fails, and
the suffix is left to the argument. -/
theorem adr0141_i2_token_repeat_rejected (mode : Bool) :
    ∃ fuel env, runDirective mode "%token-repeat Foo" fuel = some (.ok 0 env) ∧
      env.lookup "n" = "token".toList ∧ bound env "suffix" = false ∧
      env.lookup "raw" = "-repeat Foo".toList := by
  have h : rowCheck (runDirective mode "%token-repeat Foo" 2000) (fun env =>
      env.lookup "n" == "token".toList && !bound env "suffix" &&
        env.lookup "raw" == "-repeat Foo".toList) = true := by
    cases mode <;> decide +kernel
  obtain ⟨env, ran, ok⟩ := of_rowCheck h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  exact ⟨2000, env, ran, ok.1.1, ok.1.2, ok.2⟩

/-- The I3 row `n:(Ident ^ident)` followed by the predicate: a call of a rule
in `textRules`, under a label, binds `n`. -/
theorem adr0141_i3_text_rule_binds (rule : Nat) :
    PredicateBindings.scope #[nomemoSite] [rule] []
      (.seq (.bind 0 "n" (.label "ident" none (.call 0 rule))) (.predicate 0)) = some ["n"] := by
  have site : classifySite nomemoSite = some .nameIs := by decide
  simp [PredicateBindings.scope, PredicateBindings.bindsText, PredicateBindings.callsTextRule,
    site, PredicateBindings.captureName, guard]

/-- The I3 and I5 row `n:(Other ^x)`: a call of a rule outside `textRules`
does not bind `n`, so the predicate is rejected. -/
theorem adr0141_i3_other_rule_unbound (rule : Nat) (textRules : List Nat)
    (other : rule ∉ textRules) :
    PredicateBindings.scope #[nomemoSite] textRules []
      (.seq (.bind 0 "n" (.label "x" none (.call 0 rule))) (.predicate 0)) = none := by
  have site : classifySite nomemoSite = some .nameIs := by decide
  simp [PredicateBindings.scope, PredicateBindings.bindsText, PredicateBindings.callsTextRule,
    site, PredicateBindings.captureName, other, guard]

#print axioms adr0141_i4_meta_binding_text
#print axioms adr0141_i1_nameIs_site
#print axioms adr0141_i2_nomemo_repeat_accepted
#print axioms adr0141_i2_nomemo_accepted
#print axioms adr0141_i2_token_repeat_rejected
#print axioms adr0141_i3_text_rule_binds
#print axioms adr0141_i3_other_rule_unbound

end PegHs.NomemoSuffix
