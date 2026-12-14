import AssembleTranslated

/-!
A Haskell `Diagnostic` (Peg.Grammar, translated in AssembleTranslated) as a
string of the stage models (ADR 0097, root ADR 0139).

Pipeline.lean models `[Diagnostic]` as a list of strings. `text` writes a
diagnostic as its location and its rendered message,
`file:line:column:message` with each `Int` in decimal and a leading `-` when
it is negative. The message is `renderMessage lineColumn` of the message
parts (root ADR 0138): a `Place` is written as `line:column`, without its
file. `loc` reads the location back. A string that `text` does not write has
the location `Loc 0 0 0`.

`renderMessage`, `lineColumn` and `diagParts` are those of Peg.Grammar,
which the translation of Assemble.hs does not carry (root ADR 0139).

Theorems:
- `read_text` (`adr0139_i1_read_text`): `read` reads back the location and
  the rendered message.
- `loc_text`: `loc` reads back the location that `text` wrote.
- `message_text`: `message` reads back the rendered message.
- `text_eq_iff` (`adr0139_i2_text_eq_iff`): two diagnostics have the same
  text exactly when their locations and rendered messages are equal.
- `renderMessage_relocate_file` (`adr0139_i4_relocate_file_keeps_text`): a
  move that keeps the line and the column of every location leaves the
  rendered message as it is.
-/

namespace PegHs.DiagnosticText
open AssembleTranslated (Loc Diagnostic MessagePart)

/-! ## Decimal numerals -/

def digit (d : Nat) : Char := Char.ofNat (48 + d % 10)

/-- The decimal digits of `n`, most significant first. -/
def natChars (n : Nat) : List Char :=
  (if n < 10 then [] else natChars (n / 10)) ++ [digit n]
termination_by n
decreasing_by omega

def readNat (cs : List Char) : Nat := cs.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

theorem digit_toNat (n : Nat) : (digit n).toNat = 48 + n % 10 := by
  have : n % 10 < 10 := Nat.mod_lt _ (by decide)
  have valid : Nat.isValidChar (48 + n % 10) := Or.inl (by omega)
  simp [digit, Char.ofNat, valid, Char.ofNatAux, Char.toNat]; omega

theorem readNat_snoc (cs : List Char) (c : Char) :
    readNat (cs ++ [c]) = readNat cs * 10 + (c.toNat - 48) := by
  simp [readNat, List.foldl_append]

theorem readNat_natChars (n : Nat) : readNat (natChars n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natChars, readNat_snoc, digit_toNat]
    split
    · simp [readNat]; omega
    · rw [ih (n / 10) (by omega)]; omega

theorem natChars_ne_nil (n : Nat) : natChars n ≠ [] := by
  rw [natChars]; simp

/-- Every character of `natChars` is a decimal digit. -/
theorem mem_natChars {n : Nat} {c : Char} (h : c ∈ natChars n) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    rw [natChars] at h
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · split at h
      · simp at h
      · exact ih (n / 10) (by omega) h
    · subst h; rw [digit_toNat]; omega

theorem digit_eq_digitChar {n : Nat} (h : n < 10) : digit n = n.digitChar := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `natChars` is `Nat.toDigits 10`, which `toString` of a `Nat` writes. -/
theorem natChars_eq_toDigits (n : Nat) : natChars n = Nat.toDigits 10 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natChars]
    split
    · rename_i h
      rw [Nat.toDigits_of_lt_base h, digit_eq_digitChar h]
      rfl
    · rename_i h
      have hd : digit n = digit (n % 10) := by simp [digit]
      rw [ih (n / 10) (by omega), hd, digit_eq_digitChar (Nat.mod_lt _ (by decide)),
        ← Nat.toDigits_of_lt_base (Nat.mod_lt _ (by decide)),
        Nat.toDigits_append_toDigits (by decide) (by omega) (Nat.mod_lt _ (by decide)),
        Nat.div_add_mod]

def intChars (i : Int) : List Char :=
  if i < 0 then '-' :: natChars i.natAbs else natChars i.natAbs

def readInt : List Char → Int
  | '-' :: cs => -(readNat cs : Int)
  | cs => readNat cs

theorem readInt_intChars (i : Int) : readInt (intChars i) = i := by
  unfold intChars
  split
  · simp only [readInt, readNat_natChars]; omega
  · have hd : (natChars i.natAbs).head? ≠ some '-' := by
      cases h : natChars i.natAbs with
      | nil => exact absurd h (natChars_ne_nil _)
      | cons c cs =>
        have := mem_natChars (n := i.natAbs) (c := c) (by rw [h]; simp)
        intro e
        simp only [List.head?_cons, Option.some.injEq] at e
        subst e
        simp at this
    cases h : natChars i.natAbs with
    | nil => exact absurd h (natChars_ne_nil _)
    | cons c cs =>
      rw [h] at hd
      have hc : c ≠ '-' := by simpa using hd
      have : readInt (c :: cs) = (readNat (c :: cs) : Int) := by
        unfold readInt; split
        · rename_i heq; cases heq; exact absurd rfl hc
        · rfl
      rw [this, ← h, readNat_natChars]; omega

theorem colon_not_mem_intChars (i : Int) : ':' ∉ intChars i := by
  intro h
  unfold intChars at h
  split at h
  · simp only [List.mem_cons] at h
    rcases h with h | h
    · cases h
    · have := mem_natChars h; simp at this
  · have := mem_natChars h; simp at this

/-- A natural number written by `intChars` is `toString` of it. -/
theorem ofList_intChars_ofNat (n : Nat) : String.ofList (intChars (n : Int)) = toString n := by
  simp [intChars, natChars_eq_toDigits]
  rfl

/-! ## The text of a diagnostic -/

/-- The characters before the first `:`, and those after it. -/
def field (cs : List Char) : List Char × List Char :=
  (cs.takeWhile (· != ':'), (cs.dropWhile (· != ':')).drop 1)

theorem field_append {xs ys : List Char} (h : ':' ∉ xs) : field (xs ++ ':' :: ys) = (xs, ys) := by
  induction xs with
  | nil => simp [field]
  | cons x xs ih =>
    have hx : x ≠ ':' := fun e => h (by simp [e])
    have hxs : ':' ∉ xs := fun m => h (by simp [m])
    have := ih hxs
    simp only [field, Prod.mk.injEq] at this
    simp [field, hx, this]

def locChars : Loc → List Char
  | .Loc f l c => intChars f ++ ':' :: intChars l ++ ':' :: intChars c

/-! ## The rendered message (Peg.Grammar) -/

/-- `lineColumn (Loc _ line col) = T.pack (show line) <> ":" <> T.pack (show col)`. -/
def lineColumn : Loc → String
  | .Loc _ l c => String.ofList (intChars l ++ ':' :: intChars c)

/-- `renderMessage display = T.concat . map part`. -/
def renderMessage (display : Loc → String) (parts : List MessagePart) : String :=
  String.join (parts.map fun
    | .Words t => t
    | .Place p => display p)

/-- `diagParts (DiagnosticWith _ parts) = parts`. -/
def diagParts : Diagnostic → List MessagePart
  | .DiagnosticWith _ ps => ps

/-- PLACEHOLDER (root ADR 0140): until `Peg.Grammar.relocateDiagnostic` is
translated into `AssembleTranslated.relocateDiagnostic`. Then this
definition is removed and the theorems below name the translated one. The
equations are those of Grammar.hs:303-307. -/
def relocateDiagnostic (move : Loc → Loc) : Diagnostic → Diagnostic
  | .DiagnosticWith l ps => .DiagnosticWith (move l) (ps.map fun
    | .Place p => .Place (move p)
    | .Words t => .Words t)

/-! ## The text of a diagnostic -/

def text : Diagnostic → String
  | .DiagnosticWith l ps => String.ofList (locChars l ++ ':' :: (renderMessage lineColumn ps).toList)

/-- The location and the message of a string that `text` writes. -/
def read (s : String) : Option (Loc × String) :=
  let (f, r1) := field s.toList
  let (l, r2) := field r1
  let (c, m) := field r2
  if s = String.ofList (intChars (readInt f) ++ ':' :: intChars (readInt l) ++ ':' ::
      intChars (readInt c) ++ ':' :: m) then
    some (.Loc (readInt f) (readInt l) (readInt c), String.ofList m)
  else none

def loc (s : String) : Loc := ((read s).map Prod.fst).getD (.Loc 0 0 0)

def message (s : String) : String := ((read s).map Prod.snd).getD s

theorem read_text (d : Diagnostic) :
    read (text d) = some (d.diagLoc, renderMessage lineColumn (diagParts d)) := by
  obtain ⟨⟨f, l, c⟩, ps⟩ := d
  have hs : (text (.DiagnosticWith (.Loc f l c) ps)).toList =
      intChars f ++ ':' :: (intChars l ++ ':' :: (intChars c ++ ':' ::
        (renderMessage lineColumn ps).toList)) := by
    simp [text, locChars, List.append_assoc]
  simp only [read, hs, field_append (colon_not_mem_intChars _), readInt_intChars]
  rw [ite_eq_left_iff.mpr]
  · simp [AssembleTranslated.Diagnostic.diagLoc, diagParts]
  · simp [text, locChars, List.append_assoc]

theorem loc_text (d : Diagnostic) : loc (text d) = d.diagLoc := by
  simp [loc, read_text]

theorem message_text (d : Diagnostic) :
    message (text d) = renderMessage lineColumn (diagParts d) := by
  simp [message, read_text]

/-- Root ADR 0139 replaces `text_injective`: the text keeps the location and
the rendered message, and no more. -/
theorem text_eq_iff {d e : Diagnostic} :
    text d = text e ↔ d.diagLoc = e.diagLoc ∧
      renderMessage lineColumn (diagParts d) = renderMessage lineColumn (diagParts e) := by
  constructor
  · intro h
    have := read_text d
    rw [h, read_text e] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · obtain ⟨l, ps⟩ := d
    obtain ⟨l', ps'⟩ := e
    rintro ⟨hl, hm⟩
    simp only [AssembleTranslated.Diagnostic.diagLoc, diagParts] at hl hm
    simp only [text, hl, hm]

/-- `lineColumn` reads only the line and the column. -/
theorem lineColumn_of_keeps (move : Loc → Loc)
    (keeps : ∀ l, (move l).locLine = l.locLine ∧ (move l).locColumn = l.locColumn) (l : Loc) :
    lineColumn (move l) = lineColumn l := by
  obtain ⟨h1, h2⟩ := keeps l
  revert h1 h2
  cases move l
  cases l
  simp only [AssembleTranslated.Loc.locLine, AssembleTranslated.Loc.locColumn, lineColumn]
  rintro rfl rfl
  rfl

/-- `lineColumn` keeps the line. -/
theorem lineColumn_injective_line {f f' l l' c c' : Int}
    (h : lineColumn (.Loc f l c) = lineColumn (.Loc f' l' c')) : l = l' := by
  simp only [lineColumn] at h
  have h2 := congrArg String.toList h
  simp only [String.toList_ofList] at h2
  have := congrArg field h2
  rw [field_append (colon_not_mem_intChars _), field_append (colon_not_mem_intChars _)] at this
  have := congrArg readInt (Prod.mk.inj this).1
  simpa [readInt_intChars] using this

/-- A move that keeps the line and the column of every location (it may change
the file) leaves the rendered message as it is. -/
theorem renderMessage_relocate_file (move : Loc → Loc)
    (keeps : ∀ l, (move l).locLine = l.locLine ∧ (move l).locColumn = l.locColumn)
    (d : Diagnostic) :
    renderMessage lineColumn (diagParts (relocateDiagnostic move d)) =
      renderMessage lineColumn (diagParts d) := by
  obtain ⟨l, ps⟩ := d
  simp only [relocateDiagnostic, diagParts, renderMessage, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  cases p <;> simp [lineColumn_of_keeps move keeps]

/-! ## Root ADR 0139: the invariants and the rows of the boundary table -/

/-- I1. -/
theorem adr0139_i1_read_text (d : Diagnostic) :
    read (text d) = some (d.diagLoc, renderMessage lineColumn (diagParts d)) :=
  read_text d

/-- I2. -/
theorem adr0139_i2_text_eq_iff {d e : Diagnostic} :
    text d = text e ↔ d.diagLoc = e.diagLoc ∧
      renderMessage lineColumn (diagParts d) = renderMessage lineColumn (diagParts e) :=
  text_eq_iff

/-- I4. -/
theorem adr0139_i4_relocate_file_keeps_text (move : Loc → Loc)
    (keeps : ∀ l, (move l).locLine = l.locLine ∧ (move l).locColumn = l.locColumn)
    (d : Diagnostic) :
    renderMessage lineColumn (diagParts (relocateDiagnostic move d)) =
      renderMessage lineColumn (diagParts d) :=
  renderMessage_relocate_file move keeps d

/-- Row "an empty list of message parts" (I1): the rendered message is empty,
and it is read back. -/
theorem adr0139_i1_empty_message (l : Loc) :
    renderMessage lineColumn [] = "" ∧
      read (text (.DiagnosticWith l [])) = some (l, "") := by
  refine ⟨rfl, ?_⟩
  rw [read_text]
  rfl

/-- Row "`[Words "ab"]` and `[Words "a", Words "b"]` at one location" (I2). -/
theorem adr0139_i2_split_words_same_text (l : Loc) :
    text (.DiagnosticWith l [.Words "ab"]) = text (.DiagnosticWith l [.Words "a", .Words "b"]) :=
  text_eq_iff.mpr ⟨rfl, by simp [renderMessage, diagParts]⟩

/-- Row "two diagnostics at one location, each with a `Place` that differs
only in its file" (I2, I4). -/
theorem adr0139_i2_place_file_same_text (l : Loc) (f g line col : Int) :
    text (.DiagnosticWith l [.Place (.Loc f line col)]) =
      text (.DiagnosticWith l [.Place (.Loc g line col)]) :=
  text_eq_iff.mpr ⟨rfl, by simp [renderMessage, diagParts, lineColumn]⟩

/-- Row "the same message at two locations" (I2). -/
theorem adr0139_i2_other_loc_other_text {l l' : Loc} (h : l ≠ l') (ps : List MessagePart) :
    text (.DiagnosticWith l ps) ≠ text (.DiagnosticWith l' ps) :=
  fun e => h (text_eq_iff.mp e).1

/-- Row "a move that changes the line" (I4): outside the premise of I4, the
rendered message can change. -/
theorem adr0139_i4_line_move_changes_text :
    renderMessage lineColumn (diagParts (relocateDiagnostic
        (fun | .Loc f l c => .Loc f (l + 1) c) (.DiagnosticWith (.Loc 0 1 1) [.Place (.Loc 0 1 1)]))) ≠
      renderMessage lineColumn (diagParts (.DiagnosticWith (.Loc 0 1 1) [.Place (.Loc 0 1 1)])) := by
  intro h
  simp only [relocateDiagnostic, diagParts, renderMessage, List.map_cons, List.map_nil] at h
  simp only [String.join, List.foldl_cons, List.foldl_nil, String.empty_append] at h
  have := lineColumn_injective_line h
  omega

end PegHs.DiagnosticText

#print axioms PegHs.DiagnosticText.loc_text
#print axioms PegHs.DiagnosticText.message_text
#print axioms PegHs.DiagnosticText.text_eq_iff
#print axioms PegHs.DiagnosticText.adr0139_i1_read_text
#print axioms PegHs.DiagnosticText.adr0139_i2_text_eq_iff
#print axioms PegHs.DiagnosticText.adr0139_i4_relocate_file_keeps_text
