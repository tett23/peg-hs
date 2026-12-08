import AssembleTranslated

/-!
A Haskell `Diagnostic` (Peg.Grammar, translated in AssembleTranslated) as a
string of the stage models (ADR 0097).

Pipeline.lean models `[Diagnostic]` as a list of strings. `text` writes a
diagnostic as its location and its message, `file:line:column:message` with
each `Int` in decimal and a leading `-` when it is negative. `loc` reads the
location back. A string that `text` does not write has the location
`Loc 0 0 0`.

Theorems:
- `loc_text`: `loc` reads back the location that `text` wrote.
- `message_text`: `message` reads back the message.
- `text_injective`: two diagnostics with the same text are equal, so the
  string loses nothing of the Haskell value.
-/

namespace PegHs.DiagnosticText
open AssembleTranslated (Loc Diagnostic)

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

def text : Diagnostic → String
  | .Diagnostic l m => String.ofList (locChars l ++ ':' :: m.toList)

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

theorem read_text (d : Diagnostic) : read (text d) = some (d.diagLoc, d.diagMessage) := by
  obtain ⟨⟨f, l, c⟩, m⟩ := d
  have hs : (text (.Diagnostic (.Loc f l c) m)).toList =
      intChars f ++ ':' :: (intChars l ++ ':' :: (intChars c ++ ':' :: m.toList)) := by
    simp [text, locChars, List.append_assoc]
  simp only [read, hs, field_append (colon_not_mem_intChars _), readInt_intChars]
  rw [ite_eq_left_iff.mpr]
  · simp [AssembleTranslated.Diagnostic.diagLoc, AssembleTranslated.Diagnostic.diagMessage]
  · simp [text, locChars, List.append_assoc]

theorem loc_text (d : Diagnostic) : loc (text d) = d.diagLoc := by
  simp [loc, read_text]

theorem message_text (d : Diagnostic) : message (text d) = d.diagMessage := by
  simp [message, read_text]

theorem text_injective {d e : Diagnostic} (h : text d = text e) : d = e := by
  have := read_text d
  rw [h, read_text e] at this
  obtain ⟨l1, m1⟩ := d
  obtain ⟨l2, m2⟩ := e
  simp only [Option.some.injEq, Prod.mk.injEq, AssembleTranslated.Diagnostic.diagLoc,
    AssembleTranslated.Diagnostic.diagMessage] at this
  obtain ⟨rfl, rfl⟩ := this
  rfl

end PegHs.DiagnosticText

#print axioms PegHs.DiagnosticText.loc_text
#print axioms PegHs.DiagnosticText.message_text
#print axioms PegHs.DiagnosticText.text_injective
