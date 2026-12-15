import StrictWhitespaceScan
import StrictDirective
import StrictInlineSpace
import StrictComment
import StrictWhitespace
import FileEnd

namespace PegHs.MetaExecution
open EnvironmentEval ConcreteTerminal
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

/-! The `%nomemo-repeat` suffix of Directive (root ADR 0141) is optional: it
either reads nothing or the seven characters of `-repeat`, and the argument
that follows ends at the same newline. -/

private def repeatChars : List Char := "-repeat".toList

private theorem literal_none : ∀ {chars xs : List Char},
    (¬ ∃ ys, xs = chars ++ ys) → ConcreteTerminal.matchLiteral chars xs = none
  | [], xs, h => absurd ⟨xs, rfl⟩ h
  | _ :: _, [], _ => rfl
  | c :: cs, x :: xs, h => by
    simp only [ConcreteTerminal.matchLiteral]
    split
    · rename_i eq
      simp at eq; subst eq
      exact literal_none (fun ⟨ys, e⟩ => h ⟨ys, by simp [e]⟩)
    · rfl

private theorem literal_append : ∀ (chars tail : List Char),
    ConcreteTerminal.matchLiteral chars (chars ++ tail) = some tail
  | [], tail => rfl
  | c :: cs, tail => by simp [ConcreteTerminal.matchLiteral, literal_append cs tail]

private theorem dropWhile_newline_inline (l : List Char) :
    (l.dropWhile PegVerification.isInlineSpace).dropWhile (· != '\n') = l.dropWhile (· != '\n') := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    by_cases hq : PegVerification.isInlineSpace c = true
    · have hp : (c != '\n') = true := by
        simp [PegVerification.isInlineSpace] at hq; rcases hq with rfl | rfl <;> rfl
      rw [List.dropWhile_cons_of_pos hq, ih, List.dropWhile_cons]
      simp [hp]
    · rw [List.dropWhile_cons_of_neg hq]

private theorem dropWhile_repeat (ys : List Char) :
    (repeatChars ++ ys).dropWhile (· != '\n') = ys.dropWhile (· != '\n') := by
  simp [repeatChars, List.dropWhile]

/-- InlineSp, the location of the argument and the raw argument, from any
environment. -/
private theorem directive_tail (before ys : List Char) (e : Env) :
    ∃ res : Env, res.resultDepth = 0 ∧ Derives (context false (before ++ ys))
      (.seq (.call 15 7) (.seq (.bind 8 "al" (.call 16 3))
        (.bind 9 "raw" (.capture (.star (.seq (.notAhead (.terminal 14)) (.terminal 15)))))))
      ys.length e (.ok ((ys.dropWhile PegVerification.isInlineSpace).dropWhile (· != '\n')).length res) := by
  let input := before ++ ys
  let ctx := context false input
  let e0 : Env := {e with resultDepth := 0}
  let arg := ys.dropWhile PegVerification.isInlineSpace
  let rest := arg.dropWhile (· != '\n')
  let argLoc := (e0.put "al" (matchedText input arg.length arg.length)).putDepth "al" 0
  have spaces := invariant1_strict_inline_space before ys e
  have spaceBody : Derives ctx (ctx.rules 7) ys.length e (.ok arg.length e0) := spaces
  have spaceCall : Derives ctx (.call 15 7) ys.length e (.ok arg.length e0) :=
    Derives.call (callee := e) (by rfl) spaceBody
  have argHere : Derives ctx (ctx.rules 3) arg.length e0 (.ok arg.length e0) := .eps
  have argHereCall : Derives ctx (.call 16 3) arg.length e0 (.ok arg.length e0) :=
    Derives.call (callee := e0) (by rfl) argHere
  have boundArgLoc := Derives.bind (site := 8) (name := "al") argHereCall
  let beforeArg := before ++ ys.takeWhile PegVerification.isInlineSpace
  have splitArg : beforeArg ++ arg = input := by simp [beforeArg, arg, input]
  have raw := invariant1_directive_argument_scan beforeArg arg argLoc
  rw [splitArg] at raw
  have boundRaw := Derives.bind (site := 9) (name := "raw") raw
  exact ⟨_, rfl, .seqOk spaceCall (.seqOk boundArgLoc boundRaw)⟩

/-- The optional suffix reads nothing, or `-repeat`. -/
private theorem directive_suffix (before xs : List Char) (named : Env) (zero : named.resultDepth = 0) :
    ∃ ys e', (ys = xs ∨ xs = repeatChars ++ ys) ∧ Derives (context false (before ++ xs))
      (.alt (.bind 7 "suffix" (.seq (.predicate 3) (.capture (.seq (.terminal 13) (.notAhead (.call 14 10))))))
        .eps) xs.length named (.ok ys.length e') := by
  let input := before ++ xs
  let ctx := context false input
  have same : ({named with resultDepth := 0} : Env) = named := by cases named; simp_all
  have retry : Derives ctx (.seq (.predicate 3) (.capture (.seq (.terminal 13) (.notAhead (.call 14 10)))))
      xs.length named .fail →
      ∃ ys e', (ys = xs ∨ xs = repeatChars ++ ys) ∧ Derives ctx
        (.alt (.bind 7 "suffix" (.seq (.predicate 3) (.capture (.seq (.terminal 13) (.notAhead (.call 14 10))))))
          .eps) xs.length named (.ok ys.length e') := fun f =>
    ⟨xs, _, Or.inl rfl, .altRetry (Derives.bind (site := 7) (name := "suffix") f) .eps⟩
  cases hp : predicateTest ctx 3 named with
  | none => exact retry (.seqCarryFail (.predicateFail (Or.inl hp)))
  | some b =>
    cases b with
    | false => exact retry (.seqCarryFail (.predicateFail (Or.inr hp)))
    | true =>
      have predOk : Derives ctx (.predicate 3) xs.length named (.ok xs.length named) := by
        have := Derives.predicateOk (ctx := ctx) (n := xs.length) hp
        rw [same] at this; exact this
      have term : ctx.terms 13 = some (.lit repeatChars) := rfl
      have src : ctx.input = input := rfl
      have oracle := invariant1_oracle_suffix (.lit repeatChars) before xs
      by_cases hx : ∃ ys, xs = repeatChars ++ ys
      · obtain ⟨ys, rfl⟩ := hx
        rw [ConcreteTerminal.matchTerm, literal_append] at oracle
        have hlt : ys.length < (repeatChars ++ ys).length := by
          simp [repeatChars]; omega
        have oracle' : terminalOracle (.lit repeatChars) input (repeatChars ++ ys).length = some ys.length := by
          simpa using oracle
        have lit : runFuel ctx 1 (.terminal 13) (repeatChars ++ ys).length named =
            some (.ok ys.length named) := by
          simp only [runFuel, term, src, oracle']
          simp [hlt, same, repeatChars]; omega
        have litD := invariant1_runFuel_sound lit
        -- The identifier character after `-repeat`.
        have entered : ctx.hooks.enterCall 14 named = some named := rfl
        cases ys with
        | nil =>
          have step := invariant1_strict_char_eof .identChar input named
          have body : CharRule.identChar.body = ctx.rules 10 := rfl
          rw [body] at step
          have callD := Derives.call (ctx := ctx) (rule := 10) entered (invariant1_runFuel_sound step)
          have nt := Derives.notAhead (n := 0) callD
          have inner : Derives ctx (.seq (.predicate 3) (.capture (.seq (.terminal 13) (.notAhead (.call 14 10)))))
              (repeatChars ++ []).length named (.ok 0 named) :=
            .seqOk predOk (.capture (.seqOk litD nt))
          exact ⟨[], _, Or.inr rfl, .altLeft (Derives.bind (site := 7) (name := "suffix") inner)
            (by simp [bindResult, EnvironmentDepth.hooks, EnvironmentDepth.bindShape])⟩
        | cons d ds =>
          have step := invariant1_strict_char .identChar (before ++ repeatChars) d ds named
          have body : CharRule.identChar.body = ctx.rules 10 := rfl
          have split : (before ++ repeatChars) ++ d :: ds = input := by simp [input]
          dsimp only at step
          rw [split, body] at step
          cases hc : CharRule.identChar.accepts d with
          | true =>
            rw [hc] at step
            have callD := Derives.call (ctx := ctx) (rule := 10) entered (invariant1_runFuel_sound step)
            have nt := Derives.notAhead (n := (d :: ds).length) callD
            exact retry (.seqOk predOk (.capture (.seqOk litD nt)))
          | false =>
            rw [hc] at step
            have callD := Derives.call (ctx := ctx) (rule := 10) entered (invariant1_runFuel_sound step)
            have nt := Derives.notAhead (n := (d :: ds).length) callD
            have inner : Derives ctx (.seq (.predicate 3) (.capture (.seq (.terminal 13) (.notAhead (.call 14 10)))))
                (repeatChars ++ d :: ds).length named (.ok (d :: ds).length named) :=
              .seqOk predOk (.capture (.seqOk litD nt))
            exact ⟨d :: ds, _, Or.inr rfl, .altLeft (Derives.bind (site := 7) (name := "suffix") inner)
              (by simp [bindResult, EnvironmentDepth.hooks, EnvironmentDepth.bindShape])⟩
      · rw [ConcreteTerminal.matchTerm, literal_none hx] at oracle
        have lit : runFuel ctx 1 (.terminal 13) xs.length named = some .fail := by
          simp [runFuel, term, src, input, oracle]
        exact retry (.seqOk predOk (.capture (.seqCarryFail (invariant1_runFuel_sound lit))))

-- The name, horizontal separator, and raw argument each consume their own prefix.
theorem invariant1_directive_call (pre : List Char) (c : Char) (cs : List Char) (env : Env)
    (start : CharRule.identStart.accepts c = true) :
    let afterName := cs.dropWhile CharRule.identChar.accepts
    let arg := afterName.dropWhile PegVerification.isInlineSpace
    let rest := arg.dropWhile (· != '\n')
    Derives (context false (pre ++ '%' :: c :: cs)) (.call 5 12) (cs.length + 2) env
      (.ok rest.length {env with resultDepth := 0}) := by
  let input := pre ++ '%' :: c :: cs
  let ctx := context false input
  let n := cs.length + 2
  let cleared := {env with resultDepth := 0}
  let afterName := cs.dropWhile CharRule.identChar.accepts
  let arg := afterName.dropWhile PegVerification.isInlineSpace
  let rest := arg.dropWhile (· != '\n')
  let loc := (cleared.put "l" (matchedText input n n)).putDepth "l" 0
  let named := (loc.put "n" (matchedText input (cs.length + 1) afterName.length)).putDepth "n" 0
  let argLoc := (named.put "al" (matchedText input arg.length arg.length)).putDepth "al" 0
  let result := (argLoc.put "raw" (matchedText input arg.length rest.length)).putDepth "raw" 0
  have here : Derives ctx (ctx.rules 3) n env (.ok n cleared) := .eps
  have hereCall : Derives ctx (.call 12 3) n env (.ok n cleared) :=
    Derives.call (callee := env) (by rfl) here
  have location : Derives ctx (.bind 5 "l" (.call 12 3)) n env (.ok n loc) := Derives.bind hereCall
  have literal : ctx.terms 12 = some (.lit ['%']) := rfl
  have src : ctx.input = input := rfl
  have oracle := invariant1_oracle_suffix (.lit ['%']) pre ('%' :: c :: cs)
  simp [matchTerm, matchLiteral] at oracle
  have percent : runFuel ctx 1 (.terminal 12) n loc = some (.ok (cs.length + 1) loc) := by
    simp [runFuel, literal, src, input, n, oracle, loc, Env.putDepth, Env.put, cleared]
  have identifier := invariant1_strict_identifier (pre ++ ['%']) (c :: cs) loc
  have split : (pre ++ ['%']) ++ c :: cs = input := by simp [input]
  rw [split] at identifier
  simp only [start, ite_true] at identifier
  have nameBody : Derives ctx (ctx.rules 8) (cs.length + 1) loc (.ok afterName.length loc) := identifier
  have nameCall : Derives ctx (.call 13 8) (cs.length + 1) loc (.ok afterName.length loc) :=
    Derives.call (callee := loc) (by rfl) nameBody
  have boundName := Derives.bind (site := 6) (name := "n") (Derives.label
    (name := "ident") (msg := some "expected an identifier") nameCall)
  let beforeSpace := (pre ++ ['%', c]) ++ cs.takeWhile CharRule.identChar.accepts
  have splitSpace : beforeSpace ++ afterName = input := by
    simp [beforeSpace, afterName, input, List.append_assoc]
  have namedZero : named.resultDepth = 0 := rfl
  obtain ⟨ys, e', hys, suffix⟩ := directive_suffix beforeSpace afterName named namedZero
  rw [splitSpace] at suffix
  have before : ∃ b, b ++ ys = input := by
    rcases hys with h | h
    · exact ⟨beforeSpace, by rw [h]; exact splitSpace⟩
    · exact ⟨beforeSpace ++ repeatChars, by rw [List.append_assoc, ← h]; exact splitSpace⟩
  obtain ⟨b, hb⟩ := before
  obtain ⟨res, resZero, tail⟩ := directive_tail b ys e'
  rw [hb] at tail
  have sameRest : (ys.dropWhile PegVerification.isInlineSpace).dropWhile (· != '\n') = rest := by
    rw [dropWhile_newline_inline]
    show _ = (afterName.dropWhile PegVerification.isInlineSpace).dropWhile (· != '\n')
    rw [dropWhile_newline_inline]
    rcases hys with h | h
    · rw [h]
    · rw [h, dropWhile_repeat]
  rw [sameRest] at tail
  have directive : Derives ctx (ctx.rules 12) n env (.ok rest.length res) :=
    .seqOk location (.seqOk (invariant1_runFuel_sound percent) (.seqOk boundName (.seqOk suffix tail)))
  have called := Derives.call (callee := env) (ctx := ctx) (site := 5) (rule := 12) (by rfl) directive
  have leave : callResult ctx 5 env (.ok rest.length res) = .ok rest.length {env with resultDepth := 0} := by
    show Reply.ok rest.length {env with resultDepth := res.resultDepth} = _
    rw [resZero]
  rw [leave] at called
  exact called

theorem invariant1_directive_top_item (pre : List Char) (c : Char) (cs : List Char)
    (start : CharRule.identStart.accepts c = true) :
    let rest := ((cs.dropWhile CharRule.identChar.accepts).dropWhile PegVerification.isInlineSpace
      |>.dropWhile (· != '\n'))
    Derives (context false (pre ++ '%' :: c :: cs)) (.call 1 1) (cs.length + 2) {}
      (.ok (afterWhitespace rest).length {}) := by
  let input := pre ++ '%' :: c :: cs
  let ctx := context false input
  let n := cs.length + 2
  let names := cs.dropWhile CharRule.identChar.accepts
  let raw := names.dropWhile PegVerification.isInlineSpace
  let rest := raw.dropWhile (· != '\n')
  have directive := invariant1_directive_call pre c cs {} start
  have ne : '{' ≠ c := by
    intro same
    subst c
    have bad : CharRule.identStart.accepts '{' = false := by decide +kernel
    simp [bad] at start
  have literal : ctx.terms 8 = some (.lit ['%', '{']) := rfl
  have src : ctx.input = input := rfl
  have oracle := invariant1_oracle_suffix (.lit ['%', '{']) pre ('%' :: c :: cs)
  simp [matchTerm, matchLiteral, ne] at oracle
  have fail : runFuel ctx 1 (.terminal 8) n {} = some .fail := by
    simp [runFuel, literal, src, input, n, oracle]
  have verbatim : Derives ctx (ctx.rules 11) n {} .fail := .seqCarryFail (invariant1_runFuel_sound fail)
  have first : Derives ctx (.call 4 11) n {} .fail := Derives.call (callee := {}) (by rfl) verbatim
  have one : Derives ctx (ctx.rules 2) n {} (.ok rest.length {}) :=
    .altRetry first (.altLeft directive (by intro h; cases h))
  have oneCall : Derives ctx (.call 2 2) n {} (.ok rest.length {}) := Derives.call (callee := {}) (by rfl) one
  let before := pre ++ ['%', c] ++ cs.takeWhile CharRule.identChar.accepts ++
    names.takeWhile PegVerification.isInlineSpace ++ raw.takeWhile (· != '\n')
  have split : before ++ rest = input := by simp [before, rest, raw, names, input, List.append_assoc]
  have scanned := invariant1_strict_whitespace_scan before rest {}
  rw [split] at scanned
  have wsCall : Derives ctx (.call 3 4) rest.length {} (.ok (afterWhitespace rest).length {}) :=
    Derives.call (rule := 4) (callee := {}) (by rfl) scanned
  have item : Derives ctx (ctx.rules 1) n {} (.ok (afterWhitespace rest).length {}) := .seqOk oneCall wsCall
  exact Derives.call (callee := {}) (by rfl) item

def afterDirectiveItem (cs : List Char) : List Char :=
  afterWhitespace (((cs.dropWhile CharRule.identChar.accepts).dropWhile PegVerification.isInlineSpace)
    |>.dropWhile (· != '\n'))

theorem invariant1_directive_item_progress (cs : List Char) :
    (afterDirectiveItem cs).length < cs.length + 2 := by
  let names := cs.dropWhile CharRule.identChar.accepts
  let raw := names.dropWhile PegVerification.isInlineSpace
  let rest := raw.dropWhile (· != '\n')
  have ws := invariant1_success_remaining_le (invariant1_strict_whitespace_scan [] rest {}) _ _ rfl
  have namesLe := (List.dropWhile_suffix CharRule.identChar.accepts (l := cs)).length_le
  have rawLe := (List.dropWhile_suffix PegVerification.isInlineSpace (l := names)).length_le
  have restLe := (List.dropWhile_suffix (· != '\n') (l := raw)).length_le
  change (afterWhitespace rest).length < cs.length + 2
  exact Nat.lt_of_le_of_lt (Nat.le_trans ws (Nat.le_trans restLe (Nat.le_trans rawLe namesLe))) (by omega)

theorem invariant1_directive_then_items (pre : List Char) (c : Char) (cs : List Char)
    (start : CharRule.identStart.accepts c = true) {stop : Nat} {finalEnv : Env}
    (tail : TopItems (context false (pre ++ '%' :: c :: cs))
      (afterDirectiveItem cs).length {} stop finalEnv) :
    TopItems (context false (pre ++ '%' :: c :: cs)) (cs.length + 2) {} stop finalEnv :=
  .next (invariant1_directive_top_item pre c cs start) (invariant1_directive_item_progress cs) tail

-- For a single directive the raw argument may extend all the way to EOF.
theorem invariant1_single_directive_file (c : Char) (cs : List Char)
    (start : CharRule.identStart.accepts c = true)
    (endOfArg : ((cs.dropWhile CharRule.identChar.accepts).dropWhile PegVerification.isInlineSpace
      |>.dropWhile (· != '\n')) = []) :
    FileResult false ('%' :: c :: cs) (.ok 0 {}) := by
  let input := '%' :: c :: cs
  let ctx := context false input
  let n := cs.length + 2
  have itemCall := invariant1_directive_top_item [] c cs start
  dsimp only at itemCall
  rw [endOfArg] at itemCall
  have leading : Derives ctx (ctx.rules 4) n {} (.ok n {}) :=
    invariant1_strict_ws_stop [] '%' (c :: cs) {} (by decide +kernel) (by decide)
  have firstWs : Derives ctx (.call 0 4) n {} (.ok n {}) := Derives.call (callee := {}) (by rfl) leading
  exact invariant1_file_from_top_items false input firstWs
    (.next (by simpa [afterWhitespace] using itemCall) (by dsimp [n]; omega) (invariant1_top_items_end false input {}))
    (invariant1_eof_terminal _ _)

#print axioms invariant1_single_directive_file
#print axioms invariant1_directive_call
end PegHs.MetaExecution
