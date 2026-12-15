namespace Peg.Verification.RenderExpression

-- The grammar checker supplies a rule name whose characters may continue a
-- Haskell variable identifier. The lower-case generated prefix supplies its
-- initial character and separates it from the following Haskell token.
def RuleTail (tailChar : Char → Prop) (name : String) : Prop :=
  ∀ c ∈ name.toList, tailChar c

inductive VariableSyntax (tailChar : Char → Prop) : String → Prop where
  | rule (name : String) (valid : RuleTail tailChar name) :
      VariableSyntax tailChar ("peg'rule'" ++ name)
  | qualifiedAny : VariableSyntax tailChar "PegRt.anyChar"
  | qualifiedChoice : VariableSyntax tailChar "PegRt.choice"
  | qualifiedMany : VariableSyntax tailChar "PegRt.many"
  | qualifiedSkipMany : VariableSyntax tailChar "PegRt.skipMany"
  | qualifiedMany1 : VariableSyntax tailChar "PegRt.many1"
  | qualifiedSkipMany1 : VariableSyntax tailChar "PegRt.skipMany1"
  | qualifiedOptional : VariableSyntax tailChar "PegRt.optional"
  | qualifiedSkipOptional : VariableSyntax tailChar "PegRt.skipOptional"
  | qualifiedAnd : VariableSyntax tailChar "PegRt.andP"
  | qualifiedNot : VariableSyntax tailChar "PegRt.notP"
  | qualifiedCapture : VariableSyntax tailChar "PegRt.capture"
  | qualifiedVoid : VariableSyntax tailChar "PegRt.voidP"
  -- The repetitions of root ADR 0140: the memoised loops, the counted
  -- iteration, the slots and the key of the arguments.
  | qualifiedManyMemo : VariableSyntax tailChar "PegRt.manyMemo"
  | qualifiedSkipManyMemo : VariableSyntax tailChar "PegRt.skipManyMemo"
  | qualifiedMany1Memo : VariableSyntax tailChar "PegRt.many1Memo"
  | qualifiedSkipMany1Memo : VariableSyntax tailChar "PegRt.skipMany1Memo"
  | qualifiedIteration : VariableSyntax tailChar "PegRt.iteration"
  | qualifiedRepSlot : VariableSyntax tailChar "PegRt.repSlot"
  | qualifiedRepArgSlot : VariableSyntax tailChar "PegRt.repArgSlot"
  | key : VariableSyntax tailChar "peg'key"
  | repetition (name : String) (k : Nat) (valid : RuleTail tailChar name) :
      VariableSyntax tailChar ("peg'rep'" ++ name ++ "'" ++ toString k)

/-! The string literals that `hsString` (`show` on a `String`) writes:
`showLitString` and `showLitChar` of GHC's base. -/

def asciiTab : List String :=
  ["NUL", "SOH", "STX", "ETX", "EOT", "ENQ", "ACK", "BEL", "BS", "HT", "LF", "VT", "FF", "CR",
   "SO", "SI", "DLE", "DC1", "DC2", "DC3", "DC4", "NAK", "SYN", "ETB", "CAN", "EM", "SUB", "ESC",
   "FS", "GS", "RS", "US", "SP"]

-- `protectEsc p`: `\&` before the rest when it starts with a character of `p`.
def protectEsc (p : Char → Bool) (rest : List Char) : List Char :=
  match rest with
  | c :: _ => if p c then '\\' :: '&' :: rest else rest
  | [] => rest

-- `showLitChar c rest`.
def showLitChar (c : Char) (rest : List Char) : List Char :=
  if c.toNat > 127 then '\\' :: (toString c.toNat).toList ++ protectEsc Char.isDigit rest
  else if c.toNat = 127 then "\\DEL".toList ++ rest
  else if c = '\\' then '\\' :: '\\' :: rest
  else if c.toNat ≥ 32 then c :: rest
  else if c.toNat = 7 then "\\a".toList ++ rest
  else if c.toNat = 8 then "\\b".toList ++ rest
  else if c.toNat = 12 then "\\f".toList ++ rest
  else if c.toNat = 10 then "\\n".toList ++ rest
  else if c.toNat = 13 then "\\r".toList ++ rest
  else if c.toNat = 9 then "\\t".toList ++ rest
  else if c.toNat = 11 then "\\v".toList ++ rest
  else if c.toNat = 14 then "\\SO".toList ++ protectEsc (· == 'H') rest
  else '\\' :: (asciiTab.getD c.toNat "").toList ++ rest

-- `showLitString`: a double quote is escaped, every other character by
-- `showLitChar`.
def showLitString : List Char → List Char
  | [] => []
  | '"' :: cs => '\\' :: '"' :: showLitString cs
  | c :: cs => showLitChar c (showLitString cs)

-- `hsString`: `show` on a `String`.
def hsString (s : String) : String :=
  "\"" ++ String.ofList (showLitString s.toList) ++ "\""

inductive ExpressionSyntax (tailChar : Char → Prop) : String → Prop where
  | variable (s : String) (valid : VariableSyntax tailChar s) :
      ExpressionSyntax tailChar s
  | parenthesized (s : String) (valid : ExpressionSyntax tailChar s) :
      ExpressionSyntax tailChar ("(" ++ s ++ ")")
  | application (f arg : String)
      (function : ExpressionSyntax tailChar f)
      (argument : ExpressionSyntax tailChar arg) :
      ExpressionSyntax tailChar (f ++ " " ++ arg)
  | applicationParenthesized (f arg : String)
      (function : ExpressionSyntax tailChar f)
      (argument : ExpressionSyntax tailChar arg) :
      ExpressionSyntax tailChar (f ++ " (" ++ arg ++ ")")
  | choice (items : List String)
      (valid : ∀ item ∈ items, ExpressionSyntax tailChar item) :
      ExpressionSyntax tailChar
        ("PegRt.choice [" ++ String.intercalate ", " items ++ "]")
  -- A string literal written by `hsString` (root ADR 0140).
  | string (s : String) : ExpressionSyntax tailChar (hsString s)
  -- The composition `(f PegPrelude.. g)` of a slot (root ADR 0140).
  | compose (f g : String)
      (left : ExpressionSyntax tailChar f)
      (right : ExpressionSyntax tailChar g) :
      ExpressionSyntax tailChar ("(" ++ f ++ " PegPrelude.. " ++ g ++ ")")

def renderRule (name : String) : String := "peg'rule'" ++ name

def renderWrap (function inner : String) : String :=
  function ++ " (" ++ inner ++ ")"

/-! The repetitions of exprCodeU (root ADR 0140): `repetition`, `slotOf`
and `repVar` of Codegen.hs. -/

-- The loop of a repetition: `many`, `skipMany`, `many1` or `skipMany1`.
inductive Loop where
  | many | skipMany | many1 | skipMany1
  deriving DecidableEq, Repr

def Loop.name : Loop → String
  | .many => "many"
  | .skipMany => "skipMany"
  | .many1 => "many1"
  | .skipMany1 => "skipMany1"

-- `repVar r k`.
def renderRepVar (rule : String) (k : Nat) : String :=
  "peg'rep'" ++ rule ++ "'" ++ toString k

-- `slotOf k`: with arguments, the slot is keyed by `peg'key`.
def renderSlot (rule : String) (k : Nat) (withArguments : Bool) : String :=
  if withArguments then "(PegRt.repArgSlot peg'key PegPrelude.. " ++ renderRepVar rule k ++ ")"
  else "(PegRt.repSlot PegPrelude.. " ++ renderRepVar rule k ++ ")"

-- `repetitionName`: `<rule>*<n>`.
def repetitionName (rule : String) (n : Nat) : String := rule ++ "*" ++ toString n

-- `repetition f x`: the memoised form, or the counted form.
def renderRepetition (f : Loop) (memoised : Bool) (slot name inner : String) : String :=
  if memoised then "PegRt." ++ f.name ++ "Memo " ++ slot ++ " " ++ hsString name ++ " (" ++ inner ++ ")"
  else "PegRt." ++ f.name ++ " (PegRt.iteration " ++ hsString name ++ " (" ++ inner ++ "))"

def renderChoice (items : List String) : String :=
  "PegRt.choice [" ++ String.intercalate ", " items ++ "]"

inductive DoSyntax (statementSyntax : String → Prop) : String → Prop where
  | block (statements : List String)
      (nonempty : statements ≠ [])
      (valid : ∀ statement ∈ statements, statementSyntax statement) :
      DoSyntax statementSyntax
        ("do { " ++ String.intercalate "\n          ; " statements ++ "\n          }")

def renderDo (statements : List String) : String :=
  "do { " ++ String.intercalate "\n          ; " statements ++ "\n          }"

inductive GroupSyntax (statementSyntax : String → Prop) : String → Prop where
  | choice (alternatives : List (List String))
      (valid : ∀ statements ∈ alternatives,
        statements ≠ [] ∧ ∀ statement ∈ statements, statementSyntax statement) :
      GroupSyntax statementSyntax
        ("PegRt.choice [" ++
          String.intercalate ", " (alternatives.map renderDo) ++ "]")

def renderGroup (alternatives : List (List String)) : String :=
  renderChoice (alternatives.map renderDo)

theorem invariant3_rule_reference (tailChar : Char → Prop) (name : String)
    (valid : RuleTail tailChar name) :
    ExpressionSyntax tailChar (renderRule name) := by
  exact ExpressionSyntax.variable _ (VariableSyntax.rule name valid)

theorem invariant3_application (tailChar : Char → Prop) (function inner : String)
    (validFunction : ExpressionSyntax tailChar function)
    (validInner : ExpressionSyntax tailChar inner) :
    ExpressionSyntax tailChar (renderWrap function inner) := by
  exact ExpressionSyntax.applicationParenthesized function inner validFunction validInner

theorem invariant3_choice (tailChar : Char → Prop) (items : List String)
    (valid : ∀ item ∈ items, ExpressionSyntax tailChar item) :
    ExpressionSyntax tailChar (renderChoice items) := by
  exact ExpressionSyntax.choice items valid

theorem invariant3_any (tailChar : Char → Prop) :
    ExpressionSyntax tailChar "PegRt.anyChar" := by
  exact ExpressionSyntax.variable _ VariableSyntax.qualifiedAny

-- Root ADR 0140: the slot of a repetition satisfies `ExpressionSyntax`.
theorem invariant3_slot (tailChar : Char → Prop) (rule : String) (k : Nat) (withArguments : Bool)
    (valid : RuleTail tailChar rule) :
    ExpressionSyntax tailChar (renderSlot rule k withArguments) := by
  have var := ExpressionSyntax.variable _ (VariableSyntax.repetition (tailChar := tailChar) rule k valid)
  cases withArguments
  · have e : renderSlot rule k false =
        "(" ++ "PegRt.repSlot" ++ " PegPrelude.. " ++ ("peg'rep'" ++ rule ++ "'" ++ toString k) ++ ")" := by
      simp [renderSlot, renderRepVar, String.append_assoc]
    rw [e]
    exact .compose _ _ (.variable _ .qualifiedRepSlot) var
  · have e : renderSlot rule k true =
        "(" ++ ("PegRt.repArgSlot" ++ " " ++ "peg'key") ++ " PegPrelude.. " ++
          ("peg'rep'" ++ rule ++ "'" ++ toString k) ++ ")" := by
      simp [renderSlot, renderRepVar, String.append_assoc]
    rw [e]
    exact .compose _ _ (.application _ _ (.variable _ .qualifiedRepArgSlot) (.variable _ .key)) var

theorem memo_head (tailChar : Char → Prop) (f : Loop) :
    ExpressionSyntax tailChar ("PegRt." ++ f.name ++ "Memo") := by
  cases f
  · exact .variable _ .qualifiedManyMemo
  · exact .variable _ .qualifiedSkipManyMemo
  · exact .variable _ .qualifiedMany1Memo
  · exact .variable _ .qualifiedSkipMany1Memo

theorem loop_head (tailChar : Char → Prop) (f : Loop) :
    ExpressionSyntax tailChar ("PegRt." ++ f.name) := by
  cases f
  · exact .variable _ .qualifiedMany
  · exact .variable _ .qualifiedSkipMany
  · exact .variable _ .qualifiedMany1
  · exact .variable _ .qualifiedSkipMany1

-- Root ADR 0140, replacing `invariant3_many`: the memoised form of a
-- repetition satisfies `ExpressionSyntax`.
theorem invariant3_repetition_memoised (tailChar : Char → Prop) (f : Loop) (rule : String) (k n : Nat)
    (withArguments : Bool) (inner : String) (validRule : RuleTail tailChar rule)
    (validInner : ExpressionSyntax tailChar inner) :
    ExpressionSyntax tailChar
      (renderRepetition f true (renderSlot rule k withArguments) (repetitionName rule n) inner) := by
  have e : renderRepetition f true (renderSlot rule k withArguments) (repetitionName rule n) inner =
      ("PegRt." ++ f.name ++ "Memo") ++ " " ++ renderSlot rule k withArguments ++ " " ++
        hsString (repetitionName rule n) ++ " (" ++ inner ++ ")" := by
    simp [renderRepetition, String.append_assoc]
  rw [e]
  exact .applicationParenthesized _ _
    (.application _ _ (.application _ _ (memo_head tailChar f) (invariant3_slot tailChar rule k _ validRule))
      (.string _)) validInner

-- Root ADR 0140, replacing `invariant3_many`: the counted form of a
-- repetition satisfies `ExpressionSyntax`.
theorem invariant3_repetition_counted (tailChar : Char → Prop) (f : Loop) (rule slot : String) (n : Nat)
    (inner : String) (validInner : ExpressionSyntax tailChar inner) :
    ExpressionSyntax tailChar (renderRepetition f false slot (repetitionName rule n) inner) := by
  have e : renderRepetition f false slot (repetitionName rule n) inner =
      ("PegRt." ++ f.name) ++ " (" ++
        ("PegRt.iteration" ++ " " ++ hsString (repetitionName rule n) ++ " (" ++ inner ++ ")") ++ ")" := by
    simp [renderRepetition, String.append_assoc]
    rw [← String.append_assoc]
    rfl
  rw [e]
  exact .applicationParenthesized _ _ (loop_head tailChar f)
    (.applicationParenthesized _ _ (.application _ _ (.variable _ .qualifiedIteration) (.string _)) validInner)

/-- Root ADR 0140 I3: a repetition of any rule, memoised or not, satisfies
`ExpressionSyntax`. -/
theorem adr0140_i3_repetition (tailChar : Char → Prop) (f : Loop) (memoised : Bool) (rule : String)
    (k n : Nat) (withArguments : Bool) (inner : String) (validRule : RuleTail tailChar rule)
    (validInner : ExpressionSyntax tailChar inner) :
    ExpressionSyntax tailChar
      (renderRepetition f memoised (renderSlot rule k withArguments) (repetitionName rule n) inner) := by
  cases memoised
  · exact invariant3_repetition_counted tailChar f rule _ n inner validInner
  · exact invariant3_repetition_memoised tailChar f rule k n withArguments inner validRule validInner

/-! The rows of the boundary table of root ADR 0140 for I3, with
`PegRt.anyChar` repeated. -/

theorem adr0140_i3_star_memoised (tailChar : Char → Prop) (valid : RuleTail tailChar "S") :
    ExpressionSyntax tailChar
      "PegRt.manyMemo (PegRt.repSlot PegPrelude.. peg'rep'S'1) \"S*1\" (PegRt.anyChar)" := by
  have e : "PegRt.manyMemo (PegRt.repSlot PegPrelude.. peg'rep'S'1) \"S*1\" (PegRt.anyChar)" =
      renderRepetition .many true (renderSlot "S" 1 false) (repetitionName "S" 1) "PegRt.anyChar" := by
    decide
  rw [e]
  exact invariant3_repetition_memoised tailChar .many "S" 1 1 false _ valid (invariant3_any tailChar)

theorem adr0140_i3_star_counted (tailChar : Char → Prop) :
    ExpressionSyntax tailChar "PegRt.many (PegRt.iteration \"S*1\" (PegRt.anyChar))" := by
  have e : "PegRt.many (PegRt.iteration \"S*1\" (PegRt.anyChar))" =
      renderRepetition .many false "" (repetitionName "S" 1) "PegRt.anyChar" := by
    decide
  rw [e]
  exact invariant3_repetition_counted tailChar .many "S" "" 1 _ (invariant3_any tailChar)

theorem adr0140_i3_plus_arguments (tailChar : Char → Prop) (valid : RuleTail tailChar "S") :
    ExpressionSyntax tailChar
      "PegRt.many1Memo (PegRt.repArgSlot peg'key PegPrelude.. peg'rep'S'1) \"S*1\" (PegRt.anyChar)" := by
  have e : "PegRt.many1Memo (PegRt.repArgSlot peg'key PegPrelude.. peg'rep'S'1) \"S*1\" (PegRt.anyChar)" =
      renderRepetition .many1 true (renderSlot "S" 1 true) (repetitionName "S" 1) "PegRt.anyChar" := by
    decide
  rw [e]
  exact invariant3_repetition_memoised tailChar .many1 "S" 1 1 true _ valid (invariant3_any tailChar)

theorem adr0140_i3_escaped_name (tailChar : Char → Prop) (_valid : RuleTail tailChar "Ä") :
    hsString (repetitionName "Ä" 1) = "\"\\196*1\"" ∧
    ExpressionSyntax tailChar
      (renderRepetition .many false "" (repetitionName "Ä" 1) "PegRt.anyChar") := by
  exact ⟨by decide, invariant3_repetition_counted tailChar .many "Ä" "" 1 _ (invariant3_any tailChar)⟩

theorem invariant3_sequence (statementSyntax : String → Prop)
    (statements : List String) (nonempty : statements ≠ [])
    (valid : ∀ statement ∈ statements, statementSyntax statement) :
    DoSyntax statementSyntax (renderDo statements) := by
  exact DoSyntax.block statements nonempty valid

theorem invariant3_group (statementSyntax : String → Prop)
    (alternatives : List (List String))
    (valid : ∀ statements ∈ alternatives,
      statements ≠ [] ∧ ∀ statement ∈ statements, statementSyntax statement) :
    GroupSyntax statementSyntax (renderGroup alternatives) := by
  exact GroupSyntax.choice alternatives valid

#print axioms invariant3_rule_reference
#print axioms invariant3_application
#print axioms invariant3_choice
#print axioms invariant3_any
#print axioms invariant3_slot
#print axioms invariant3_repetition_memoised
#print axioms invariant3_repetition_counted
#print axioms adr0140_i3_repetition
#print axioms invariant3_sequence
#print axioms invariant3_group

end Peg.Verification.RenderExpression
