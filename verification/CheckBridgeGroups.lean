import CheckBridge

/-!
Five groups of errors of `checkRules` of Peg.Grammar.Check: the translation
(CheckTranslated) on embedded values equals the model (CheckGroupsModel)
with the oracle of the translation (`oracleE`), embedded by `eDiag`.

- `languageErrors_e`: `%language` errors.
- `hygieneErrors_e`: the names and module aliases reserved for generated
  code in verbatim blocks (`T.lines` is `linesOf`, `T.words` is `wordsOf`,
  `zipWith f [l0 ..]` is `indexed`).
- `syntaxNameErrors_e`: the type names of the syntax tree
  (`syntaxTypeName_e`; `isUpper` is false on the surrogates that `T.pack`
  replaces, `isUpper_toChar`).
- `constructorErrors_e`: the constructor names, for every classification
  whose rule types have distinct keys and whose constructor locations are
  nonnegative; `classify_keys` and `classify_e_locs` show both of the
  classification of an embedded grammar, so `constructorErrors_classify`
  holds unconditionally.
- `bindingReferenceErrors_e`: the references to bindings. The scanner `go`
  of `codeVariables` reports only locations of its input (`go_good`, hence
  `goLocs`), and `scanl advance` from an embedded location gives
  nonnegative locations, which `pLocated` keeps (`cvNonNeg_of_go`).
-/

namespace PegHs.CheckBridgeGroups

open PegHs.LabelCheck (Loc Expr Item Diagnostic)
open PegHs.CheckBridge

theorem flatMap_map_map {α β γ δ : Type} (xs : List α) (h : α → β) (f : β → List γ) (g : δ → γ) (k : α → List δ)
    (e : ∀ x ∈ xs, f (h x) = (k x).map g) :
    (xs.map h).flatMap f = (xs.flatMap k).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all

theorem languageErrors_e (g : CheckGroups.Grammar) (ty : String → String) :
    CheckTranslated.checkRules.languageErrors_272 (eGrammar g ty) = (CheckGroups.languageErrors g).map eDiag := by
  simp only [CheckTranslated.checkRules.languageErrors_272, eGrammar, CheckGroups.languageErrors,
    CheckTranslated.Grammar.grammarLanguages, HsList.concatMap]
  apply flatMap_map_map
  intro ⟨l, x⟩ _
  simp only [eLocated, HsList.elem]
  by_cases h : x = "RebindableSyntax"
  · subst h; simp [CheckGroups.diag, eDiag, HsText.append]
  · have h' : ¬"RebindableSyntax" = x := fun e => h e.symm
    simp [h, h']


/-! ## Hygiene -/

theorem ofChar_beq (a b : Char) : (HsChar.ofChar a == HsChar.ofChar b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, HsChar.ofChar, HsChar.mk.injEq]
  exact ⟨fun h => Char.ext (UInt32.toNat_inj.mp h), fun h => h ▸ rfl⟩

theorem ofNat_char (c : Char) : HsChar.ofNat c.toNat = HsChar.ofChar c := by
  simp [HsChar.ofNat, HsChar.ofChar, char_toNat_lt c]

theorem ofNat_32 : HsChar.ofNat 32 = HsChar.ofChar ' ' := ofNat_char ' '
theorem ofNat_9 : HsChar.ofNat 9 = HsChar.ofChar '\t' := ofNat_char '\t'
theorem ofNat_40 : HsChar.ofNat 40 = HsChar.ofChar '(' := ofNat_char '('
theorem ofNat_58 : HsChar.ofNat 58 = HsChar.ofChar ':' := ofNat_char ':'

theorem linesList_eq : ∀ (cs acc : List Char), HsText.linesList cs acc = CheckGroups.linesGo cs acc
  | [], acc => by simp [HsText.linesList, CheckGroups.linesGo]
  | c :: cs, acc => by
    simp only [HsText.linesList, CheckGroups.linesGo, linesList_eq cs]

theorem lines_eq (s : String) : HsText.lines s = CheckGroups.linesOf s := by
  simp [HsText.lines, CheckGroups.linesOf, linesList_eq]

theorem isSpaceChar_eq (c : Char) : isSpaceChar c = PegHs.LabelCheck.isSpace c := by
  simp only [isSpaceChar, PegHs.LabelCheck.isSpace, inRangesNat, PegHs.AssembleChars.inRanges, Bool.decide_and]
  rfl

theorem wordsList_eq : ∀ (cs acc : List Char), HsText.wordsList acc cs = CheckGroups.wordsGo cs acc
  | [], acc => by simp [HsText.wordsList, CheckGroups.wordsGo]
  | c :: cs, acc => by
    simp only [HsText.wordsList, CheckGroups.wordsGo, wordsList_eq cs, isSpaceChar_eq]
    split
    · split <;> simp
    · rfl

theorem words_eq (s : String) : HsText.words s = CheckGroups.wordsOf s := by
  simp [HsText.words, CheckGroups.wordsOf, wordsList_eq]

theorem isPrefixOf_eq (a b : String) : HsText.isPrefixOf a b = a.isPrefixOf b := by
  simp only [HsText.isPrefixOf, String.isPrefixOf]
  apply Bool.eq_iff_iff.mpr
  simp [List.isPrefixOf_iff_prefix]


theorem atColumnOne_eq (line : String) :
    (HsBase.and (HsBase.not (HsText.null line)) (HsBase.not (HsBase.or (HsBase.eq (HsText.head line) (HsChar.ofNat 32))
      (HsBase.eq (HsText.head line) (HsChar.ofNat 9))))) = CheckGroups.atColumnOne line := by
  simp only [CheckGroups.atColumnOne, HsText.null, HsText.head, HsBase.and, HsBase.not, HsBase.or, HsBase.eq,
    ofNat_32, ofNat_9]
  cases line.toList <;> simp [ofChar_beq]

theorem takeWhile_eq (n : String) (a b : Char) :
    HsText.takeWhile (fun (c : HsChar) => HsBase.and (HsBase.ne c (HsChar.ofChar a)) (HsBase.ne c (HsChar.ofChar b))) n =
      CheckGroups.takeWhileS (fun c => c != a && c != b) n := by
  simp only [HsText.takeWhile, HsText.span, CheckGroups.takeWhileS, HsBase.and, HsBase.ne, ofChar_beq]
  rfl

theorem afterAs_eq (ws : List String) :
    CheckTranslated.hygieneErrors.afterAs_707 ws = CheckGroups.afterAs ws := by
  simp only [CheckTranslated.hygieneErrors.afterAs_707, CheckGroups.afterAs, ofNat_40, ofNat_32, takeWhile_eq]
  simp only [HsBase.ne, bne]
  generalize List.dropWhile _ ws = l
  rcases l with _ | ⟨x, _ | ⟨a, t⟩⟩ <;> rfl

theorem elem_eq (x : String) (xs : List String) : HsList.elem x xs = xs.contains x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [HsList.elem, List.any_cons, List.contains_cons] at ih ⊢
    rw [ih]
    by_cases h : x = y
    · subst h; simp
    · have h' : ¬y = x := fun e => h e.symm
      have e1 : (y == x) = false := by simp [h']
      have e2 : (x == y) = false := by simp [h]
      rw [e1, e2]

theorem fromMaybe_eq {α : Type} (d : α) (o : Option α) : HsMaybe.fromMaybe d o = o.getD d := by
  cases o <;> rfl

theorem reservedName_eq (n : String) :
    CheckTranslated.hygieneErrors.reservedName_687 n = CheckGroups.reservedName n := by
  simp only [CheckTranslated.hygieneErrors.reservedName_687, CheckGroups.reservedName, isPrefixOf_eq, HsBase.or]

-- `definedName` and `aliases` of the model, as functions of the words of a line.
def definedOf (a : Bool) : List String → Option String
  | k :: n :: _ =>
    if ["data", "newtype", "type", "class", "pattern"].contains k then some n
    else if a then some (CheckGroups.takeWhileS (fun c => c != '(' && c != ':') k) else none
  | [n] => if a then some (CheckGroups.takeWhileS (fun c => c != '(' && c != ':') n) else none
  | [] => none

def aliasesOf : List String → List String
  | k :: rest => if k == "import" then (CheckGroups.afterAs rest).getD [] else []
  | [] => []

theorem definedName_eq (line : String) :
    CheckGroups.definedName line = definedOf (CheckGroups.atColumnOne line) (CheckGroups.wordsOf line) := by
  simp only [CheckGroups.definedName]
  split <;> simp_all [definedOf]

theorem aliases_eq (line : String) : CheckGroups.aliases line = aliasesOf (CheckGroups.wordsOf line) := by
  simp only [CheckGroups.aliases]
  generalize CheckGroups.wordsOf line = ws
  rcases ws with _ | ⟨k, rest⟩
  · rfl
  · by_cases hk : k = "import"
    · subst hk; simp [aliasesOf]
    · split
      · rename_i e; exact absurd (List.cons.inj e).1 hk
      · simp [aliasesOf, hk]

theorem flatMap_map' {α γ δ : Type} (xs : List α) (f : α → List γ) (g : δ → γ) (k : α → List δ)
    (e : ∀ x ∈ xs, f x = (k x).map g) :
    xs.flatMap f = (xs.flatMap k).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all

theorem alias_list (f ln : Nat) (xs : List String) :
    List.flatMap (fun a => if ["PegRt", "PegPrelude"].contains a = true then
        [CheckTranslated.Diagnostic.DiagnosticWith (CheckTranslated.Loc.Loc (↑f) (↑ln) 1)
          [CheckTranslated.MessagePart.Words (HsText.append "the module alias " (HsText.append a " is reserved for generated code"))]]
      else []) xs =
    List.map eDiag (List.flatMap (fun a => if ["PegRt", "PegPrelude"].contains a = true then
        [CheckGroups.diag { file := f, line := ln, col := 1 } ("the module alias " ++ a ++ " is reserved for generated code")]
      else []) xs) := by
  apply flatMap_map'
  intro a _
  cases ["PegRt", "PegPrelude"].contains a <;> simp [CheckGroups.diag, eDiag, eLoc, HsText.append, String.append_assoc]

theorem lineErrors_e (f ln : Nat) (line : String) :
    CheckTranslated.hygieneErrors.lineErrors_688 f ln line = (CheckGroups.lineErrors f ln line).map eDiag := by
  simp only [CheckTranslated.hygieneErrors.lineErrors_688, CheckGroups.lineErrors, atColumnOne_eq, words_eq,
    definedName_eq, aliases_eq, reservedName_eq, afterAs_eq, ofNat_40, ofNat_58, takeWhile_eq]
  generalize CheckGroups.atColumnOne line = a
  generalize CheckGroups.wordsOf line = ws
  simp only [HsList.append, HsList.concatMap, elem_eq, fromMaybe_eq, List.map_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [alias_list]
  congr 1
  · rcases ws with _ | ⟨k, _ | ⟨n, t⟩⟩
    · cases a <;> rfl
    · cases a <;>
        cases hr : CheckGroups.reservedName (CheckGroups.takeWhileS (fun c => c != '(' && c != ':') k) <;>
        simp [definedOf, hr, CheckGroups.diag, eDiag, eLoc, HsText.append, String.append_assoc]
    · cases hc : ["data", "newtype", "type", "class", "pattern"].contains k <;> cases a <;>
        simp only [definedOf, hc, ↓reduceIte, Bool.false_eq_true, Option.toList, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.map_nil, Bool.true_and, Bool.false_and] <;>
        split <;> simp_all [CheckGroups.diag, eDiag, eLoc, HsText.append, String.append_assoc]
  · rcases ws with _ | ⟨k, rest⟩
    · rfl
    · by_cases hi : k = "import"
      · subst hi; simp [aliasesOf, HsBase.eq]
      · simp [aliasesOf, HsBase.eq, hi]

theorem zipLines (f : Nat) : ∀ (n : Nat) (xs : List String),
    HsList.concat (HsList.zipWithFrom (fun a b => CheckTranslated.hygieneErrors.lineErrors_688 (↑f) a b) (↑n) xs) =
      ((PegHs.LabelCheck.indexed n xs).flatMap fun p => CheckGroups.lineErrors f p.1 p.2).map eDiag
  | _, [] => rfl
  | n, x :: xs => by
    have ih := zipLines f (n + 1) xs
    simp only [HsList.concat, HsList.zipWithFrom, PegHs.LabelCheck.indexed, List.flatten_cons, List.flatMap_cons,
      List.map_append, lineErrors_e] at ih ⊢
    push_cast at ih
    rw [ih]

theorem hygieneErrors_e (v : Loc × String) :
    CheckTranslated.hygieneErrors (eLocated v) = (CheckGroups.hygieneErrors v).map eDiag := by
  simp only [eLocated, eLoc, CheckTranslated.hygieneErrors, CheckGroups.hygieneErrors, lines_eq, zipLines]

/-! ## Names in the syntax tree -/

set_option maxRecDepth 8192 in
theorem upper_no_surrogate :
    PegHs.AssembleChars.upperRanges.all (fun r => decide (r.2 < 0xD800 ∨ 0xDFFF < r.1)) = true := by
  decide

set_option maxRecDepth 8192 in
theorem replacement_not_upper : HsChar.isUpper (HsChar.ofChar '\uFFFD') = false := by
  decide

theorem isUpper_surrogate (v : Nat) (lo : 0xD800 ≤ v) (hi : v ≤ 0xDFFF) :
    inRangesNat PegHs.AssembleChars.upperRanges v = false := by
  simp only [inRangesNat, List.any_eq_false]
  intro r mem
  have := List.all_eq_true.mp upper_no_surrogate r mem
  simp only [decide_eq_true_eq] at this ⊢
  omega

theorem ofChar_toChar_valid (u : HsChar) (h : u.val.isValidChar) : HsChar.ofChar (Char.ofNat u.val) = u := by
  cases u with
  | mk v lt =>
    simp only [HsChar.ofChar, HsChar.mk.injEq]
    simp [Char.ofNat, h, Char.ofNatAux, Char.toNat, UInt32.toNat_ofNatLT]

/-- `isUpper` is false on the surrogates, which `T.pack` replaces. -/
theorem isUpper_toChar (u : HsChar) : HsChar.isUpper (HsChar.ofChar (HsText.toChar u)) = HsChar.isUpper u := by
  simp only [HsText.toChar]
  split
  · rename_i h; rw [ofChar_toChar_valid u h]
  · rename_i h
    have lt := u.isLt
    simp only [Nat.isValidChar, not_or, not_and, Nat.not_lt] at h
    have : HsChar.isUpper u = false := isUpper_surrogate u.val (by omega) (by omega)
    rw [this]
    exact replacement_not_upper

theorem syntaxTypeName_e (g : CheckGroups.Grammar) (ty : String → String) (n : String) :
    CheckTranslated.Peg_Grammar_syntaxTypeName n = CheckGroups.syntaxTypeName (oracleE g ty) n := by
  simp only [CheckTranslated.Peg_Grammar_syntaxTypeName, CheckGroups.syntaxTypeName, HsText.uncons, oracleE,
    isUpper_toChar]
  cases n.toList <;> simp [HsText.append, HsText.cons, HsText.singleton, String.append_assoc]

theorem lookup_eq {ν : Type} (k : String) (seen : List (String × ν)) :
    HsMap.lookup k ⟨seen⟩ = PegHs.LabelCheck.lookupFirst seen k := rfl

theorem insert_absent {ν : Type} (k : String) (v : ν) (seen : List (String × ν))
    (h : PegHs.LabelCheck.lookupFirst seen k = none) : HsMap.insert k v ⟨seen⟩ = ⟨seen ++ [(k, v)]⟩ := by
  simp only [PegHs.LabelCheck.lookupFirst, Option.map_eq_none_iff, List.find?_eq_none] at h
  have : HsMap.member k ⟨seen⟩ = false := by
    simp only [HsMap.member, List.any_eq_false]
    exact h
  simp [HsMap.insert, HsMap.insertWith, this]

theorem notElem_eq (x : String) (xs : List String) : HsList.notElem x xs = !xs.contains x := by
  rw [← elem_eq]; rfl

theorem syntaxGo_e (g : CheckGroups.Grammar) (ty : String → String) :
    ∀ (seen : List (String × String)) (rs : List CheckGroups.Rule),
      CheckTranslated.syntaxNameErrors.go_720 ⟨seen⟩ (rs.map (eRule ty)) =
        (CheckGroups.syntaxNameGo (oracleE g ty) seen rs).map eDiag
  | _, [] => rfl
  | seen, r :: rs => by
    simp only [List.map_cons, CheckTranslated.syntaxNameErrors.go_720, CheckGroups.syntaxNameGo, eRule,
      CheckTranslated.Rule.ruleName, CheckTranslated.Rule.ruleLoc, syntaxTypeName_e g ty, lookup_eq]
    cases h : PegHs.LabelCheck.lookupFirst seen (CheckGroups.syntaxTypeName (oracleE g ty) r.name) with
    | some earlier =>
      have ih := syntaxGo_e g ty seen rs
      simp [ih, CheckGroups.diag, eDiag, HsText.append, String.append_assoc]
    | none =>
      have ih := syntaxGo_e g ty (seen ++ [(CheckGroups.syntaxTypeName (oracleE g ty) r.name, r.name)]) rs
      simp only [insert_absent _ _ _ h, ih]

theorem syntaxNameErrors_e (g : CheckGroups.Grammar) (ty : String → String) :
    CheckTranslated.syntaxNameErrors (eGrammar g ty) = (CheckGroups.syntaxNameErrors g (oracleE g ty)).map eDiag := by
  simp only [CheckTranslated.syntaxNameErrors, CheckGroups.syntaxNameErrors, eGrammar,
    CheckTranslated.Grammar.grammarSyntax, CheckTranslated.Grammar.grammarTokens,
    CheckTranslated.Grammar.grammarInline, CheckTranslated.Grammar.grammarRules]
  cases g.syntaxLoc with
  | none => rfl
  | some _ =>
    simp only [Option.map_some]
    have filt : ∀ (noNode : List String) (rs : List CheckGroups.Rule),
        HsList.concatMap (fun r => if HsList.notElem (CheckTranslated.Rule.ruleName r) noNode = true then [r] else [])
          (rs.map (eRule ty)) = (rs.filter fun r => !noNode.contains r.name).map (eRule ty) := by
      intro noNode rs
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        have hn : CheckTranslated.Rule.ruleName (eRule ty r) = r.name := rfl
        simp only [HsList.concatMap] at ih
        simp only [HsList.concatMap, List.map_cons, List.flatMap_cons, List.filter_cons]
        rw [ih]
        simp only [notElem_eq, hn]
        cases noNode.contains r.name <;> rfl
    have nn : List.map CheckTranslated.Located.unLoc
        (HsList.append (g.tokens.map eLocated) (g.inline.map eLocated)) = (g.tokens ++ g.inline).map Prod.snd := by
      simp [HsList.append, Function.comp_def, eLocated, CheckTranslated.Located.unLoc]
    simp only [nn, filt]
    exact syntaxGo_e g ty [] _

/-! ## Constructor names -/

theorem member_eq (x : String) (s : HsSet String) : HsSet.member x s = s.elems.contains x := elem_eq x s.elems

/-- A location of the translation with nonnegative fields: `pLoc` loses nothing. -/
def NonNeg (l : TLoc) : Prop := 0 ≤ l.locFile ∧ 0 ≤ l.locLine ∧ 0 ≤ l.locColumn

theorem eLoc_pLoc (l : TLoc) (h : NonNeg l) : eLoc (pLoc l) = l := by
  cases l with
  | Loc f ln col =>
    simp only [NonNeg, CheckTranslated.Loc.locFile, CheckTranslated.Loc.locLine,
      CheckTranslated.Loc.locColumn] at h
    simp only [pLoc, eLoc, CheckTranslated.Loc.Loc.injEq]
    omega

-- `M.insertWith (\_ x -> x)` keeps the first binding: the model's `insertFirst`.
theorem insertWith_first (n v : String) (seen : List (String × String)) :
    HsMap.insertWith (fun (_ : String) (x : String) => x) n v ⟨seen⟩ = ⟨CheckGroups.insertFirst seen n v⟩ := by
  simp only [HsMap.insertWith, HsMap.member, CheckGroups.insertFirst]
  by_cases h : seen.any (·.1 == n) = true
  · have h' : (seen.map Prod.fst).contains n = true := by
      simp only [List.any_eq_true, beq_iff_eq] at h
      simp only [List.contains_iff_mem, List.mem_map]
      obtain ⟨p, mem, e⟩ := h
      exact ⟨p, mem, e⟩
    simp only [h, h', ite_true, HsMap.mk.injEq]
    conv => rhs; rw [← List.map_id seen]
    apply List.map_congr_left
    intro p _
    by_cases e : p.1 = n
    · subst e; simp
    · simp [e]
  · have h' : (seen.map Prod.fst).contains n = false := by
      cases hc : (seen.map Prod.fst).contains n
      · rfl
      · simp only [List.contains_iff_mem, List.mem_map] at hc
        obtain ⟨p, mem, e⟩ := hc
        exact absurd (List.any_eq_true.mpr ⟨p, mem, by simp [e]⟩) h
    simp only [h, h', Bool.false_eq_true, ite_false]

theorem lookupFirst_append (xs ys : List (String × String)) (n : String) :
    PegHs.LabelCheck.lookupFirst (xs ++ ys) n =
      (PegHs.LabelCheck.lookupFirst xs n).or (PegHs.LabelCheck.lookupFirst ys n) := by
  simp only [PegHs.LabelCheck.lookupFirst, List.find?_append, Option.map_or]

theorem lookupFirst_cons (x : String × String) (xs : List (String × String)) (n : String) :
    PegHs.LabelCheck.lookupFirst (x :: xs) n = if x.1 = n then some x.2 else PegHs.LabelCheck.lookupFirst xs n := by
  simp only [PegHs.LabelCheck.lookupFirst, List.find?_cons]
  split <;> simp_all

theorem lookupFirst_insertFirst (seen : List (String × String)) (k v : String) (rest : List (String × String))
    (n : String) :
    PegHs.LabelCheck.lookupFirst (CheckGroups.insertFirst seen k v ++ rest) n =
      PegHs.LabelCheck.lookupFirst (seen ++ (k, v) :: rest) n := by
  simp only [CheckGroups.insertFirst]
  split
  · rename_i h
    simp only [lookupFirst_append, lookupFirst_cons]
    cases hs : PegHs.LabelCheck.lookupFirst seen n with
    | some w => rfl
    | none =>
      have kn : ¬k = n := by
        intro e
        subst e
        simp only [List.contains_iff_mem, List.mem_map] at h
        obtain ⟨p, mem, e⟩ := h
        simp only [PegHs.LabelCheck.lookupFirst, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq] at hs
        exact hs p mem e
      simp [kn]
  · simp

-- `M.fromListWith (\_ x -> x)`: the first binding of each key.
theorem lookup_fromListWith_first (xs : List (String × String)) (n : String) :
    HsMap.lookup n (HsMap.fromListWith (fun (_ : String) (x : String) => x) xs) = PegHs.LabelCheck.lookupFirst xs n := by
  have gen : ∀ (seen : List (String × String)),
      HsMap.lookup n (xs.foldl (fun m p => HsMap.insertWith (fun (_ : String) (x : String) => x) p.1 p.2 m) ⟨seen⟩) =
        PegHs.LabelCheck.lookupFirst (seen ++ xs) n := by
    induction xs with
    | nil => intro seen; simp [lookup_eq]
    | cons x xs ih =>
      intro seen
      simp only [List.foldl_cons, insertWith_first, ih, lookupFirst_insertFirst]
  have := gen []
  simp only [List.nil_append] at this
  exact this

theorem lookup_insert {ν : Type} (k n : String) (v : ν) (m : HsMap String ν) :
    HsMap.lookup n (HsMap.insert k v m) = if k = n then some v else HsMap.lookup n m := by
  obtain ⟨ps⟩ := m
  simp only [HsMap.insert, HsMap.insertWith, HsMap.member, HsMap.lookup]
  split
  · rename_i hm
    rw [List.find?_map]
    have pred : ((fun (q : String × ν) => q.1 == n) ∘ fun p => if p.1 == k then (k, v) else p) =
        (fun q => q.1 == n) := by
      funext p
      by_cases e : p.1 = k
      · simp [e]
      · simp [e]
    rw [pred, Option.map_map]
    by_cases kn : k = n
    · subst kn
      obtain ⟨p, mem, e⟩ := List.any_eq_true.mp hm
      cases hf : ps.find? (fun q => q.1 == k) with
      | none =>
        simp only [List.find?_eq_none] at hf
        exact absurd e (hf p mem)
      | some q =>
        have := List.find?_some hf
        simp only [beq_iff_eq] at this
        simp [this]
    · simp only [kn, ite_false]
      cases hf : ps.find? (fun q => q.1 == n) with
      | none => rfl
      | some q =>
        have := List.find?_some hf
        simp only [beq_iff_eq] at this
        have : ¬q.1 = k := fun e => kn (e ▸ this)
        simp [this]
  · rename_i hm
    rw [List.find?_append]
    by_cases kn : k = n
    · subst kn
      have : ps.find? (fun q => q.1 == k) = none := by
        simp only [List.find?_eq_none]
        intro q mem e
        exact hm (List.any_eq_true.mpr ⟨q, mem, e⟩)
      simp [this]
    · cases ps.find? (fun q => q.1 == n) <;> simp [kn]

theorem lookup_fromList {ν : Type} (xs : List (String × ν)) (n : String) :
    HsMap.lookup n (HsMap.fromList xs) = PegHs.LabelCheck.findLast xs n := by
  have gen : ∀ (m : HsMap String ν),
      HsMap.lookup n (xs.foldl (fun m p => HsMap.insert p.1 p.2 m) m) =
        xs.foldl (fun acc p => if p.1 == n then some p.2 else acc) (HsMap.lookup n m) := by
    induction xs with
    | nil => intro m; rfl
    | cons x xs ih =>
      intro m
      simp only [List.foldl_cons, ih, lookup_insert, beq_iff_eq]
  exact gen ⟨[]⟩

theorem generatedOf_cons (p : String × CheckTranslated.RuleType) (ps : List (String × CheckTranslated.RuleType)) :
    generatedOf ⟨p :: ps⟩ = (match p.2 with | .Generated _ => [p.1] | _ => []) ++ generatedOf ⟨ps⟩ := by
  obtain ⟨k, t⟩ := p
  cases t <;> simp [generatedOf]

theorem generatedOf_sub (ps : List (String × CheckTranslated.RuleType)) (n : String)
    (h : n ∈ generatedOf ⟨ps⟩) : n ∈ ps.map Prod.fst := by
  induction ps with
  | nil => simp [generatedOf] at h
  | cons p ps ih =>
    rw [generatedOf_cons] at h
    simp only [List.mem_append] at h
    rcases h with h | h
    · obtain ⟨k, t⟩ := p
      cases t <;> simp_all
    · exact List.mem_cons_of_mem _ (ih h)

/-- With distinct keys, `isGenerated` (the first binding of the key) is the
model's membership in the generated rules. -/
theorem isGenerated_eq (c : CheckTranslated.Classification) (hd : (c.classRules.pairs.map Prod.fst).Nodup)
    (n : String) :
    CheckTranslated.constructorErrors.isGenerated_635 c n = (generatedOf c.classRules).contains n := by
  simp only [CheckTranslated.constructorErrors.isGenerated_635, HsMap.lookup]
  generalize c.classRules = m at hd ⊢
  obtain ⟨ps⟩ := m
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    rw [generatedOf_cons, List.find?_cons]
    by_cases e : p.1 = n
    · subst e
      have notIn : (generatedOf ⟨ps⟩).contains p.1 = false := by
        cases hc : (generatedOf ⟨ps⟩).contains p.1
        · rfl
        · exact absurd (generatedOf_sub ps p.1 (by simpa using hc)) hd.1
      obtain ⟨k, t⟩ := p
      cases t <;> simp_all
    · have kn : (p.1 == n) = false := by simp [e]
      have e' : ¬n = p.1 := fun h => e h.symm
      simp only [kn]
      rw [ih hd.2]
      obtain ⟨k, t⟩ := p
      cases t <;> simp_all

theorem zipFrom_eq {α : Type} : ∀ (n : Nat) (xs : List α),
    HsList.zipFrom (↑n) xs = (PegHs.LabelCheck.indexed n xs).map (fun p => ((p.1 : Int), p.2))
  | _, [] => rfl
  | n, x :: xs => by
    simp only [HsList.zipFrom, PegHs.LabelCheck.indexed, List.map_cons]
    have := zipFrom_eq (n + 1) xs
    push_cast at this
    rw [this]

/-- The locations of the constructors of a classification are nonnegative. -/
def LocsNonNeg (c : CheckTranslated.Classification) : Prop :=
  ∀ d ∈ c.classDataTypes, ∀ k ∈ d.dataConstructors, NonNeg k.conAltLoc ∧ ∀ l, k.conNameLoc = some l → NonNeg l

theorem prefix_rule (x : String) :
    " names a constructor, but " ++ ("rule " ++ x) = " names a constructor, but rule " ++ x := by
  rw [← String.append_assoc]; rfl

theorem grammarRules_e (g : CheckGroups.Grammar) (ty : String → String) :
    (eGrammar g ty).grammarRules = g.rules.map (eRule ty) := rfl

theorem ruleName_e (ty : String → String) (r : CheckGroups.Rule) : (eRule ty r).ruleName = r.name := rfl

theorem ruleAlts_e (ty : String → String) (r : CheckGroups.Rule) : (eRule ty r).ruleAlts = r.alts.map eAlt := rfl

theorem altConstructor_e (a : CheckGroups.Alt) : (eAlt a).altConstructor = a.constructor.map eLocated := rfl

theorem startsUpper_e (g : CheckGroups.Grammar) (ty : String → String) (n : String) :
    CheckTranslated.constructorErrors.startsUpper_646 n = CheckGroups.startsUpper (oracleE g ty).isUpper n := by
  simp only [CheckTranslated.constructorErrors.startsUpper_646, CheckGroups.startsUpper, HsText.uncons, oracleE]
  cases n.toList <;> rfl

theorem misplaced_e (g : CheckGroups.Grammar) (ty : String → String) (c : CheckTranslated.Classification)
    (hd : (c.classRules.pairs.map Prod.fst).Nodup) (r : CheckGroups.Rule) (n : String) :
    CheckTranslated.constructorErrors.misplaced_638 (eGrammar g ty) c.classUnknown c (eRule ty r) n =
      CheckGroups.misplaced g (classesOf c) r n := by
  have hany : HsList.any (fun a => HsMaybe.isJust (CheckTranslated.Alt.altAction a)) (r.alts.map eAlt) =
      r.alts.any (fun a => a.action.isSome) := by
    simp only [HsList.any, List.any_map]
    congr 1
    funext a
    cases h : a.action <;> simp [eAlt, CheckTranslated.Alt.altAction, HsMaybe.isJust, h]
  simp only [CheckTranslated.constructorErrors.misplaced_638, CheckGroups.misplaced, eGrammar, eRule,
    CheckTranslated.Grammar.grammarSyntax, CheckTranslated.Rule.ruleAnnotation, CheckTranslated.Rule.ruleAlts,
    CheckTranslated.Rule.ruleName, hany, member_eq, isGenerated_eq c hd, classesOf,
    CheckTranslated.constructorErrors.prefix__645, CheckGroups.constructorPrefix, HsText.append, HsBase.not]
  cases g.syntaxLoc <;> cases r.annotation <;> simp [String.append_assoc, prefix_rule]

theorem filter_concatMap {α : Type} (p : α → Bool) (xs : List α) :
    HsList.concatMap (fun x => if p x = true then [x] else []) xs = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [HsList.concatMap] at ih
    simp only [HsList.concatMap, List.flatMap_cons, ih, List.filter_cons]
    cases p x <;> rfl

theorem pDataType_rule (d : CheckTranslated.DataType) : (pDataType d).rule = d.dataRule := by cases d; rfl
theorem pDataType_name (d : CheckTranslated.DataType) : (pDataType d).name = d.dataName := by cases d; rfl
theorem pDataType_constructors (d : CheckTranslated.DataType) :
    (pDataType d).constructors = d.dataConstructors.map pConstructor := by cases d; rfl

-- The data types of known rules, in the translation.
def knownT (c : CheckTranslated.Classification) : List CheckTranslated.DataType :=
  c.classDataTypes.filter (fun d => !c.classUnknown.elems.contains d.dataRule)

theorem types_eq (c : CheckTranslated.Classification) :
    HsList.concatMap (fun d => if HsBase.not (HsSet.member (CheckTranslated.DataType.dataRule d) c.classUnknown) = true
      then [d] else []) c.classDataTypes = knownT c := by
  simp only [member_eq, HsBase.not]
  exact filter_concatMap _ _

theorem known_eq (c : CheckTranslated.Classification) :
    CheckGroups.knownTypes (classesOf c) = (knownT c).map pDataType := by
  simp only [CheckGroups.knownTypes, classesOf, knownT, List.filter_map]
  congr 1

theorem indexed_map {α β : Type} (f : α → β) : ∀ (n : Nat) (xs : List α),
    PegHs.LabelCheck.indexed n (xs.map f) = (PegHs.LabelCheck.indexed n xs).map (fun p => (p.1, f p.2))
  | _, [] => rfl
  | n, x :: xs => by simp [PegHs.LabelCheck.indexed, indexed_map f (n + 1) xs]

theorem findLast_map {β : Type} (f : CheckGroups.Rule → β) (rules : List CheckGroups.Rule) (n : String) :
    PegHs.LabelCheck.findLast (rules.map fun r => (r.name, f r)) n =
      (PegHs.LabelCheck.findLast (rules.map fun r => (r.name, r)) n).map f := by
  simp only [PegHs.LabelCheck.findLast]
  have gen : ∀ (acc : Option CheckGroups.Rule),
      List.foldl (fun acc p => if p.1 == n then some p.2 else acc) (acc.map f) (rules.map fun r => (r.name, f r)) =
        (List.foldl (fun acc p => if p.1 == n then some p.2 else acc) acc (rules.map fun r => (r.name, r))).map f := by
    induction rules with
    | nil => intro acc; rfl
    | cons r rs ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      by_cases e : r.name = n
      · have hb : (r.name == n) = true := by simp [e]
        have := ih (some r)
        simp only [Option.map_some] at this
        simp only [hb, ite_true]
        exact this
      · have hb : (r.name == n) = false := by simp [e]
        simp only [hb, Bool.false_eq_true, ite_false]
        exact ih acc
  exact gen none

theorem ruleLocOf_e (g : CheckGroups.Grammar) (ty : String → String) (n : String) :
    CheckTranslated.constructorErrors.ruleLocOf_656
        (HsMap.fromList (HsList.concatMap (fun r => [(CheckTranslated.Rule.ruleName r, r)]) (g.rules.map (eRule ty)))) n =
      eLoc (((CheckGroups.lookupRule g.rules n).map (·.loc)).getD ⟨0, 1, 1⟩) := by
  have hl : HsList.concatMap (fun r => [(CheckTranslated.Rule.ruleName r, r)]) (g.rules.map (eRule ty)) =
      g.rules.map (fun r => (r.name, eRule ty r)) := by
    simp only [HsList.concatMap]
    induction g.rules with
    | nil => rfl
    | cons r rs ih => simp only [List.map_cons, List.flatMap_cons, ih, ruleName_e]; rfl
  simp only [CheckTranslated.constructorErrors.ruleLocOf_656]
  rw [hl, lookup_fromList, findLast_map]
  simp only [CheckGroups.lookupRule]
  cases PegHs.LabelCheck.findLast (g.rules.map fun r => (r.name, r)) n <;> rfl

def pPair (p : CheckTranslated.DataType × CheckTranslated.Constructor) : CheckGroups.DataType × CheckGroups.Constructor :=
  (pDataType p.1, pConstructor p.2)

/-- The constructor's locations are nonnegative. -/
def ConNonNeg (k : CheckTranslated.Constructor) : Prop :=
  NonNeg k.conAltLoc ∧ ∀ l, k.conNameLoc = some l → NonNeg l

theorem at_e (k : CheckTranslated.Constructor) (h : ConNonNeg k) :
    HsBase.maybe k.conAltLoc HsBase.id k.conNameLoc = eLoc ((pConstructor k).nameLoc.getD (pConstructor k).altLoc) := by
  obtain ⟨n, nl, al, fs⟩ := k
  obtain ⟨ha, hn⟩ := h
  simp only [CheckTranslated.Constructor.conAltLoc, CheckTranslated.Constructor.conNameLoc] at ha hn ⊢
  cases nl with
  | none => simp [HsBase.maybe, pConstructor, eLoc_pLoc al ha]
  | some l => simp [HsBase.maybe, HsBase.id, pConstructor, eLoc_pLoc l (hn l rfl)]

theorem clashes_e (M : HsMap String String) (O : List (String × String))
    (hM : ∀ n, HsMap.lookup n M = PegHs.LabelCheck.lookupFirst O n) :
    ∀ (S : List (String × String)) (L : List (CheckTranslated.DataType × CheckTranslated.Constructor)),
      (∀ p ∈ L, ConNonNeg p.2) →
      CheckTranslated.constructorErrors.clashes_665 M ⟨S⟩ L = (CheckGroups.clashes O S (L.map pPair)).map eDiag
  | _, [], _ => rfl
  | S, (d, k) :: L, hL => by
    have hk : ConNonNeg k := hL (d, k) (List.mem_cons_self ..)
    have ih := clashes_e M O hM (CheckGroups.insertFirst S k.conName d.dataRule) L
      (fun p mem => hL p (List.mem_cons_of_mem _ mem))
    have hname : (pConstructor k).name = k.conName := by cases k; rfl
    simp only [CheckTranslated.constructorErrors.clashes_665, List.map_cons, pPair, CheckGroups.clashes,
      HsList.append, List.map_append, insertWith_first, ih, at_e k hk, lookup_eq, hM, CheckGroups.clashAgain,
      CheckGroups.ownerClash, hname, pDataType_rule]
    congr 1
    cases PegHs.LabelCheck.lookupFirst S k.conName with
    | some owner =>
      by_cases e : owner = d.dataRule <;>
        simp [e, HsBase.eq, CheckGroups.diag, eDiag, HsText.append, String.append_assoc]
    | none =>
      cases PegHs.LabelCheck.lookupFirst O k.conName with
      | none => rfl
      | some owner =>
        by_cases e : owner = d.dataRule <;>
          simp [e, HsBase.ne, CheckGroups.diag, eDiag, HsText.append, String.append_assoc]

theorem pConstructor_name (k : CheckTranslated.Constructor) : (pConstructor k).name = k.conName := by
  cases k; rfl

theorem mem_indexed {α : Type} {i n : Nat} {x : α} {xs : List α} (h : (i, x) ∈ PegHs.LabelCheck.indexed n xs) :
    x ∈ xs := by
  induction xs generalizing n with
  | nil => simp [PegHs.LabelCheck.indexed] at h
  | cons y ys ih =>
    simp only [PegHs.LabelCheck.indexed, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem constructorErrors_e (g : CheckGroups.Grammar) (ty : String → String) (c : CheckTranslated.Classification)
    (hd : (c.classRules.pairs.map Prod.fst).Nodup) (hl : LocsNonNeg c) :
    CheckTranslated.constructorErrors (eGrammar g ty) c =
      (CheckGroups.constructorErrors g (classesOf c) (oracleE g ty).isUpper).map eDiag := by
  simp only [CheckTranslated.constructorErrors, CheckGroups.constructorErrors, List.map_append, List.append_assoc,
    HsList.append]
  congr 1
  · simp only [grammarRules_e, CheckGroups.misplacedErrors, HsList.concatMap]
    apply flatMap_map_map
    intro r _
    apply flatMap_map_map
    intro a _
    simp only [eAlt, CheckTranslated.Alt.altConstructor, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases a.constructor with
    | none => rfl
    | some p =>
      obtain ⟨l, n⟩ := p
      simp only [Option.map_some, eLocated]
      rw [misplaced_e g ty c hd r n]
      cases CheckGroups.misplaced g (classesOf c) r n <;> rfl
  congr 1
  · simp only [grammarRules_e, CheckGroups.lowerErrors, HsList.concatMap]
    apply flatMap_map_map
    intro r _
    simp only [ruleName_e, isGenerated_eq c hd, member_eq, HsBase.or, classesOf]
    split
    · rename_i h
      simp only [h, ite_true, ruleAlts_e]
      apply flatMap_map_map
      intro a _
      simp only [altConstructor_e, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases a.constructor with
      | none => rfl
      | some p =>
        obtain ⟨l, n⟩ := p
        simp only [Option.map_some, eLocated, startsUpper_e g ty n, HsBase.not]
        cases CheckGroups.startsUpper (oracleE g ty).isUpper n <;>
          simp [CheckGroups.diag, eDiag, HsText.append, String.append_assoc]
    · rename_i h
      simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ite_false]
      rfl
  congr 1
  · simp only [types_eq, grammarRules_e, ruleLocOf_e, CheckGroups.typeNameErrors, known_eq, indexed_map,
      List.flatMap_map]
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, zipFrom_eq]
    simp only [HsList.concatMap]
    apply flatMap_map_map
    intro ⟨k, d⟩ _
    simp only [HsList.take, Int.toNat_natCast, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hf : HsList.concatMap (fun e => if HsBase.eq (CheckTranslated.DataType.dataName e) d.dataName = true
        then [e] else []) ((knownT c).take k) = ((knownT c).take k).filter (fun e => e.dataName == d.dataName) :=
      filter_concatMap _ _
    have hm : (List.take k (List.map pDataType (knownT c))).filter (fun e => e.name == (pDataType d).name) =
        (((knownT c).take k).filter (fun e => e.dataName == d.dataName)).map pDataType := by
      simp only [← List.map_take, List.filter_map]
      congr 1
    simp only [HsList.concatMap] at hf
    rw [hf, hm]
    cases ((knownT c).take k).filter (fun e => e.dataName == d.dataName) with
    | nil => rfl
    | cons e _ =>
      simp [pDataType_rule, pDataType_name, CheckGroups.diag, eDiag, HsText.append, String.append_assoc]
  · simp only [types_eq]
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, zipFrom_eq]
    refine (clashes_e _ _ (lookup_fromListWith_first _) [] _ ?_).trans ?_
    · intro p mem
      simp only [HsList.concatMap, List.mem_flatMap, List.mem_map] at mem
      obtain ⟨q, ⟨⟨i, d⟩, memIdx, rfl⟩, memInner⟩ := mem
      have hdT : d ∈ knownT c := mem_indexed memIdx
      have hdC : d ∈ c.classDataTypes := (List.mem_filter.mp hdT).1
      split at memInner
      · simp only [List.mem_flatMap, List.mem_singleton] at memInner
        obtain ⟨k, memK, rfl⟩ := memInner
        exact hl d hdC k memK
      · simp at memInner
    · congr 2
      · simp only [CheckGroups.typeOwners, known_eq]
        generalize knownT c = T
        induction T with
        | nil => rfl
        | cons d T ih =>
          have hcon : (d.dataConstructors.map pConstructor).map (fun x => x.name) =
              d.dataConstructors.map CheckTranslated.Constructor.conName := by
            simp [List.map_map, Function.comp_def, pConstructor_name]
          simp only [HsList.concatMap] at ih
          simp only [HsList.concatMap, List.flatMap_cons, List.map_cons, List.filter_cons]
          rw [ih]
          simp only [pDataType_constructors, pDataType_name, hcon, notElem_eq]
          cases (d.dataConstructors.map CheckTranslated.Constructor.conName).contains d.dataName <;> rfl
      · simp only [CheckGroups.constructorList, known_eq, indexed_map, HsList.concatMap, List.flatMap_map]
        symm
        apply flatMap_map'
        intro ⟨i, d⟩ _
        simp only [HsList.take, Int.toNat_natCast, ← List.map_take, List.map_map, pDataType_name, notElem_eq,
          pDataType_constructors]
        have hn : (CheckGroups.DataType.name ∘ pDataType) = CheckTranslated.DataType.dataName := by
          funext e; simp [pDataType_name]
        rw [hn]
        cases ((knownT c).take i |>.map CheckTranslated.DataType.dataName).contains d.dataName with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          generalize d.dataConstructors = ks
          induction ks with
          | nil => rfl
          | cons k ks ih => simp_all [pPair]

/-! ### The classification of an embedded grammar -/

theorem insert_keys {ν : Type} (k : String) (v : ν) (m : HsMap String ν) (h : (m.pairs.map Prod.fst).Nodup) :
    ((HsMap.insert k v m).pairs.map Prod.fst).Nodup := by
  obtain ⟨ps⟩ := m
  simp only [HsMap.insert, HsMap.insertWith, HsMap.member]
  split
  · have : (ps.map fun p => if p.1 == k then (k, v) else p).map Prod.fst = ps.map Prod.fst := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro p _
      by_cases e : p.1 = k <;> simp [e]
    show (List.map Prod.fst (List.map _ ps)).Nodup
    rw [this]
    exact h
  · rename_i hm
    simp only [List.map_append, List.map_cons, List.map_nil]
    apply List.nodup_append.mpr
    refine ⟨h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro e
    subst e
    simp only [List.mem_map] at ha
    obtain ⟨p, mem, e⟩ := ha
    exact hm (List.any_eq_true.mpr ⟨p, mem, by simp [e]⟩)

theorem fromList_keys {ν : Type} (xs : List (String × ν)) : ((HsMap.fromList xs).pairs.map Prod.fst).Nodup := by
  have gen : ∀ (m : HsMap String ν), (m.pairs.map Prod.fst).Nodup →
      ((xs.foldl (fun m p => HsMap.insert p.1 p.2 m) m).pairs.map Prod.fst).Nodup := by
    induction xs with
    | nil => intro m h; exact h
    | cons x xs ih => intro m h; exact ih _ (insert_keys _ _ _ h)
  exact gen ⟨[]⟩ List.nodup_nil

theorem classify_keys (G : CheckTranslated.Grammar) :
    ((CheckTranslated.Peg_Grammar_Types_classify G).classRules.pairs.map Prod.fst).Nodup := by
  exact fromList_keys _

-- The locations of the alternatives of a rule are nonnegative.
def GoodRule (r : CheckTranslated.Rule) : Prop :=
  ∀ a ∈ r.ruleAlts, NonNeg a.altLoc ∧ ∀ x, a.altConstructor = some x → NonNeg x.locOf

theorem nonNeg_eLoc (l : Loc) : NonNeg (eLoc l) := by
  simp [NonNeg, eLoc, CheckTranslated.Loc.locFile, CheckTranslated.Loc.locLine, CheckTranslated.Loc.locColumn]

theorem goodRule_e (ty : String → String) (r : CheckGroups.Rule) : GoodRule (eRule ty r) := by
  intro a ha
  rw [ruleAlts_e, List.mem_map] at ha
  obtain ⟨a, _, rfl⟩ := ha
  refine ⟨nonNeg_eLoc _, ?_⟩
  intro x hx
  rw [altConstructor_e] at hx
  cases hc : a.constructor with
  | none => simp [hc] at hx
  | some p =>
    simp only [hc, Option.map_some, Option.some.injEq] at hx
    subst hx
    exact nonNeg_eLoc _

theorem dataTypeOf_good (u : HsSet String) (dc : List String) (gen : HsSet String)
    (inf : HsMap String CheckTranslated.ValueType) (ann : HsMap String String) (r : CheckTranslated.Rule)
    (hr : GoodRule r) :
    ∀ k ∈ (CheckTranslated.Peg_Grammar_Types_classify.dataTypeOf_304 u dc gen inf ann r).dataConstructors,
      ConNonNeg k := by
  intro k hk
  simp only [CheckTranslated.Peg_Grammar_Types_classify.dataTypeOf_304, CheckTranslated.DataType.dataConstructors,
    HsList.concatMap, List.mem_flatMap, List.mem_singleton] at hk
  obtain ⟨⟨i, a⟩, hmem, rfl⟩ := hk
  have ha : a ∈ r.ruleAlts := by
    have gen : ∀ (n : Int) (xs : List CheckTranslated.Alt), (i, a) ∈ HsList.zipFrom n xs → a ∈ xs := by
      intro n xs
      induction xs generalizing n with
      | nil => simp [HsList.zipFrom]
      | cons y ys ih =>
        simp only [HsList.zipFrom, List.mem_cons, Prod.mk.injEq]
        rintro (⟨_, rfl⟩ | h)
        · exact Or.inl rfl
        · exact Or.inr (ih _ h)
    exact gen _ _ hmem
  obtain ⟨hl, hc⟩ := hr a ha
  refine ⟨hl, ?_⟩
  intro l hl'
  simp only [CheckTranslated.Constructor.conNameLoc, HsMaybe.fmap] at hl'
  cases hx : a.altConstructor with
  | none => simp [hx] at hl'
  | some x =>
    simp only [hx, Option.some.injEq] at hl'
    subst hl'
    exact hc x hx

theorem typeOf_good (u : HsSet String) (ann : HsMap String String) (gen : HsSet String)
    (inf : HsMap String CheckTranslated.ValueType) (dc : List String) (r : CheckTranslated.Rule)
    (hr : GoodRule r) (d : CheckTranslated.DataType)
    (h : CheckTranslated.Peg_Grammar_Types_classify.typeOf_322 u ann gen inf dc r = .Generated d) :
    ∀ k ∈ d.dataConstructors, ConNonNeg k := by
  unfold CheckTranslated.Peg_Grammar_Types_classify.typeOf_322 at h
  repeat' split at h
  all_goals first
    | (simp only [reduceCtorEq] at h)
    | (simp only [CheckTranslated.RuleType.Generated.injEq] at h; subst h; exact dataTypeOf_good _ _ _ _ _ r hr)

theorem classify_locs (G : CheckTranslated.Grammar) (hG : ∀ r ∈ G.grammarRules, GoodRule r) :
    LocsNonNeg (CheckTranslated.Peg_Grammar_Types_classify G) := by
  intro d hd
  simp only [CheckTranslated.Peg_Grammar_Types_classify, CheckTranslated.Classification.classDataTypes,
    HsList.concatMap, List.mem_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hd
  obtain ⟨r, hr, hmem⟩ := hd
  have hrG : r ∈ G.grammarRules := by
    obtain ⟨r', hr', hm⟩ := hr
    split at hm
    · simp only [List.mem_singleton] at hm; subst hm; exact hr'
    · simp at hm
  split at hmem
  · rename_i heq
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact typeOf_good _ _ _ _ _ r (hG r hrG) _ heq
  · simp at hmem

/-- The classification of an embedded grammar satisfies the premises of `constructorErrors_e`. -/
theorem classify_e_locs (g : CheckGroups.Grammar) (ty : String → String) :
    LocsNonNeg (CheckTranslated.Peg_Grammar_Types_classify (eGrammar g ty)) := by
  apply classify_locs
  intro r hr
  rw [grammarRules_e, List.mem_map] at hr
  obtain ⟨r, _, rfl⟩ := hr
  exact goodRule_e ty r

theorem constructorErrors_classify (g : CheckGroups.Grammar) (ty : String → String) :
    CheckTranslated.constructorErrors (eGrammar g ty) (CheckTranslated.Peg_Grammar_Types_classify (eGrammar g ty)) =
      (CheckGroups.constructorErrors g (oracleE g ty).classes (oracleE g ty).isUpper).map eDiag :=
  constructorErrors_e g ty _ (classify_keys _) (classify_e_locs g ty)

/-! ## References to bindings -/

@[simp] theorem itemExpr_mk (l : TLoc) (b : Option String) (x : TExpr) :
    CheckTranslated.Item.itemExpr (.Item l b x) = x := rfl
@[simp] theorem itemBind_mk (l : TLoc) (b : Option String) (x : TExpr) :
    CheckTranslated.Item.itemBind (.Item l b x) = b := rfl

mutual
theorem exprBound_eq : ∀ e : Expr,
    CheckTranslated.bindingReferenceErrors.exprBound_595 (eExpr e) = CheckGroups.exprBound e
  | .lit .. | .cls .. | .any | .pred .. | .ref .. => by
    simp [eExpr, CheckTranslated.bindingReferenceErrors.exprBound_595, CheckGroups.exprBound]
  | .star x | .plus x | .opt x | .and x | .not x | .capture x | .discard x | .label _ x _ => by
    simp only [eExpr, CheckTranslated.bindingReferenceErrors.exprBound_595, CheckGroups.exprBound]
    exact exprBound_eq x
  | .group alts => by
    simp only [eExpr, CheckTranslated.bindingReferenceErrors.exprBound_595, CheckGroups.exprBound, HsList.concatMap]
    exact altsBound_eq alts
  | .template _ _ as _ => by
    simp only [eExpr, CheckTranslated.bindingReferenceErrors.exprBound_595, CheckGroups.exprBound, HsList.concatMap]
    exact listBound_eq as
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega
theorem altsBound_eq : ∀ alts : List (List Item),
    (eAlts alts).flatMap CheckTranslated.bindingReferenceErrors.boundIn_594 = CheckGroups.exprBound.alts alts
  | [] => by simp [eAlts, CheckGroups.exprBound.alts]
  | a :: as => by
    simp only [eAlts, List.flatMap_cons, CheckGroups.exprBound.alts]
    rw [boundIn_eq a, altsBound_eq as]
termination_by as => sizeOf as
decreasing_by all_goals simp_wf <;> omega
theorem boundIn_eq : ∀ is : List Item,
    CheckTranslated.bindingReferenceErrors.boundIn_594 (eItems is) = CheckGroups.exprBound.boundIn is
  | [] => by
    simp [eItems, CheckTranslated.bindingReferenceErrors.boundIn_594, HsList.concat, HsList.concatMap,
      CheckGroups.exprBound.boundIn]
  | (l, b, e) :: is => by
    have h := boundIn_eq is
    simp only [CheckTranslated.bindingReferenceErrors.boundIn_594, HsList.concat, HsList.concatMap,
      HsList.append] at h ⊢
    simp only [eItems, List.flatMap_cons, List.flatten_append, CheckGroups.exprBound.boundIn, itemExpr_mk,
      itemBind_mk, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [exprBound_eq e, h]
    cases b <;> simp [HsBase.maybe, HsList.pure]
termination_by is => sizeOf is
decreasing_by all_goals simp_wf <;> omega
theorem listBound_eq : ∀ es : List Expr,
    (eList es).flatMap CheckTranslated.bindingReferenceErrors.exprBound_595 = CheckGroups.exprBound.list es
  | [] => by simp [eList, CheckGroups.exprBound.list]
  | e :: es => by
    simp only [eList, List.flatMap_cons, CheckGroups.exprBound.list]
    rw [exprBound_eq e, listBound_eq es]
termination_by es => sizeOf es
decreasing_by all_goals simp_wf <;> omega
end

/-- A code of the model in the translation: the bindings on its left become a set. -/
def eCode (x : CheckGroups.Code) : String × HsSet String × CheckTranslated.Located String :=
  (x.1, HsSet.fromList x.2.1, eLocated x.2.2)

theorem argCodes (L : List String) (vs : List (Loc × String)) :
    List.flatMap (fun c => [("argument", HsSet.fromList L, c)]) (vs.map eLocated) =
      (vs.map (fun x => ("argument", L, x))).map eCode := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp_all [eCode]

mutual
theorem exprCodes_eq (L : List String) : ∀ e : Expr,
    CheckTranslated.bindingReferenceErrors.exprCodes_579 (HsSet.fromList L) (eExpr e) =
      (CheckGroups.exprCodes L e).map eCode
  | .lit .. | .cls .. | .any => by
    simp [eExpr, CheckTranslated.bindingReferenceErrors.exprCodes_579, CheckGroups.exprCodes]
  | .pred _ c => by
    simp [eExpr, CheckTranslated.bindingReferenceErrors.exprCodes_579, CheckGroups.exprCodes, eCode]
  | .ref _ _ as => by
    simp only [eExpr, CheckTranslated.bindingReferenceErrors.exprCodes_579, CheckGroups.exprCodes, HsList.concatMap]
    exact argCodes L as
  | .star x | .plus x | .opt x | .and x | .not x | .capture x | .discard x | .label _ x _ => by
    simp only [eExpr, CheckTranslated.bindingReferenceErrors.exprCodes_579, CheckGroups.exprCodes]
    exact exprCodes_eq L x
  | .group alts => by
    simp only [eExpr, CheckTranslated.bindingReferenceErrors.exprCodes_579, CheckGroups.exprCodes, HsList.concatMap]
    exact altsCodes_eq L alts
  | .template _ _ as vs => by
    simp only [eExpr, CheckTranslated.bindingReferenceErrors.exprCodes_579, CheckGroups.exprCodes, HsList.concatMap,
      HsList.append, List.map_append]
    rw [listCodes_eq L as, argCodes L vs]
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega
theorem altsCodes_eq (L : List String) : ∀ alts : List (List Item),
    (eAlts alts).flatMap (fun a => a.flatMap fun i =>
      CheckTranslated.bindingReferenceErrors.exprCodes_579 (HsSet.fromList L) i.itemExpr) =
      (CheckGroups.exprCodes.alts L alts).map eCode
  | [] => by simp [eAlts, CheckGroups.exprCodes.alts]
  | a :: as => by
    simp only [eAlts, List.flatMap_cons, CheckGroups.exprCodes.alts, List.map_append]
    rw [itemsCodes_eq L a, altsCodes_eq L as]
termination_by as => sizeOf as
decreasing_by all_goals simp_wf <;> omega
theorem itemsCodes_eq (L : List String) : ∀ is : List Item,
    (eItems is).flatMap (fun i => CheckTranslated.bindingReferenceErrors.exprCodes_579 (HsSet.fromList L) i.itemExpr) =
      (CheckGroups.exprCodes.items L is).map eCode
  | [] => by simp [eItems, CheckGroups.exprCodes.items]
  | (l, b, e) :: is => by
    simp only [eItems, List.flatMap_cons, CheckGroups.exprCodes.items, itemExpr_mk, List.map_append]
    rw [exprCodes_eq L e, itemsCodes_eq L is]
termination_by is => sizeOf is
decreasing_by all_goals simp_wf <;> omega
theorem listCodes_eq (L : List String) : ∀ es : List Expr,
    (eList es).flatMap (CheckTranslated.bindingReferenceErrors.exprCodes_579 (HsSet.fromList L)) =
      (CheckGroups.exprCodes.list L es).map eCode
  | [] => by simp [eList, CheckGroups.exprCodes.list]
  | e :: es => by
    simp only [eList, List.flatMap_cons, CheckGroups.exprCodes.list, List.map_append]
    rw [exprCodes_eq L e, listCodes_eq L es]
termination_by es => sizeOf es
decreasing_by all_goals simp_wf <;> omega
end

theorem flatMap_bind_eq (F : TItem → List String) (hF : ∀ l b e, F (.Item l b e) = b.toList) :
    ∀ xs : List Item, List.flatMap F (xs.map eItem) = CheckGroups.topBound xs
  | [] => rfl
  | (l, b, e) :: xs => by
    simp only [List.map_cons, List.flatMap_cons, eItem, hF, CheckGroups.topBound, List.filterMap_cons]
    rw [flatMap_bind_eq F hF xs]
    cases b <;> rfl

theorem flatten_single {α β : Type} (f : α → List β) (l : List α) :
    (l.flatMap fun x => [f x]).flatten = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp_all

theorem codes_e (items : List Item) :
    CheckTranslated.bindingReferenceErrors.codes_574 (eItems items) = (CheckGroups.codes items).map eCode := by
  simp only [CheckTranslated.bindingReferenceErrors.codes_574, CheckGroups.codes, HsList.concat, HsList.concatMap]
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, zipFrom_eq, eItems_map, indexed_map, flatten_single,
    List.flatMap_map, List.flatMap_map]
  apply flatMap_map'
  intro ⟨k, i⟩ _
  simp only [HsList.take, Int.toNat_natCast, ← List.map_take]
  rw [flatMap_bind_eq _ (by intro l b e; cases b <;> rfl)]
  obtain ⟨l, b, e⟩ := i
  exact exprCodes_eq _ e

theorem member_fromList (x : String) (xs : List String) : HsSet.member x (HsSet.fromList xs) = xs.contains x := by
  rw [member_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  exact CheckTranslated.HsSet.mem_fromList

theorem message_e (kind n : String) (top inAlt : List String) :
    CheckTranslated.bindingReferenceErrors.message_568 kind n (HsSet.fromList top) (HsSet.fromList inAlt) =
      CheckGroups.refMessage kind n top inAlt := by
  simp only [CheckTranslated.bindingReferenceErrors.message_568, CheckGroups.refMessage, member_fromList,
    HsText.append, String.append_assoc]

theorem eLocated_pLocated (x : CheckTranslated.Located String) (h : NonNeg x.locOf) : eLocated (pLocated x) = x := by
  obtain ⟨l, n⟩ := x
  simp only [CheckTranslated.Located.locOf] at h
  simp [pLocated, eLocated, eLoc_pLoc l h]

-- The references of one piece of code.
theorem codeRefs_e (P A : List String) (top inAlt : List String) (x : CheckGroups.Code)
    (hcv : ∀ y ∈ CheckTranslated.Peg_Grammar_codeVariables (eLoc x.2.2.1) x.2.2.2, NonNeg y.locOf) (g : CheckGroups.Grammar)
    (ty : String → String) :
    HsList.concatMap (fun y => match y with
      | .Located l n => if HsSet.notMember n (HsSet.fromList P) = true then
          (if HsSet.member n (HsSet.fromList A) = true then
            (if HsSet.notMember n (HsSet.fromList x.2.1) = true then
              [CheckTranslated.Diagnostic.DiagnosticWith l [CheckTranslated.MessagePart.Words (CheckTranslated.bindingReferenceErrors.message_568 x.1 n
                (HsSet.fromList top) (HsSet.fromList inAlt))]] else []) else []) else [])
      (CheckTranslated.Peg_Grammar_codeVariables (eLoc x.2.2.1) x.2.2.2) =
    (((oracleE g ty).codeVariables x.2.2.1 x.2.2.2).flatMap fun (l, n) =>
        if !P.contains n && A.contains n && !x.2.1.contains n then
          [CheckGroups.diag l (CheckGroups.refMessage x.1 n top inAlt)]
        else []).map eDiag := by
  have hmap : CheckTranslated.Peg_Grammar_codeVariables (eLoc x.2.2.1) x.2.2.2 =
      ((oracleE g ty).codeVariables x.2.2.1 x.2.2.2).map eLocated := by
    simp only [oracleE, List.map_map]
    conv => lhs; rw [← List.map_id (CheckTranslated.Peg_Grammar_codeVariables _ _)]
    apply List.map_congr_left
    intro y hy
    exact (eLocated_pLocated y (hcv y hy)).symm
  rw [hmap]
  apply flatMap_map_map
  intro ⟨l, n⟩ _
  simp only [eLocated, HsSet.notMember, member_fromList, message_e]
  cases P.contains n <;> cases A.contains n <;> cases x.2.1.contains n <;> rfl

/-- The locations that `codeVariables` gives from an embedded start are nonnegative. -/
def CvNonNeg : Prop :=
  ∀ (l : Loc) (code : String), ∀ y ∈ CheckTranslated.Peg_Grammar_codeVariables (eLoc l) code, NonNeg y.locOf

theorem advance_nonneg (l : TLoc) (c : HsChar) (h : NonNeg l) :
    NonNeg (CheckTranslated.Peg_Grammar_codeVariables.advance_389 l c) := by
  obtain ⟨f, ln, col⟩ := l
  simp only [NonNeg, CheckTranslated.Loc.locFile, CheckTranslated.Loc.locLine, CheckTranslated.Loc.locColumn] at h
  simp only [CheckTranslated.Peg_Grammar_codeVariables.advance_389, HsInt.add]
  split <;> simp only [NonNeg, CheckTranslated.Loc.locFile, CheckTranslated.Loc.locLine,
    CheckTranslated.Loc.locColumn] <;> omega

theorem scanl_nonneg : ∀ (cs : List HsChar) (l : TLoc), NonNeg l →
    ∀ m ∈ List.scanl (fun a b => CheckTranslated.Peg_Grammar_codeVariables.advance_389 a b) l cs, NonNeg m
  | [], l, h => by simp [h]
  | c :: cs, l, h => by
    intro m hm
    simp only [List.scanl_cons, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact h
    · exact scanl_nonneg cs _ (advance_nonneg l c h) m hm

/-! ### The scanner `go` of `codeVariables`

`go` reports only locations of its input: every recursive call takes a
suffix-like sublist of its input (the helpers `string`, `blockComment`,
`charLiteral`, `identifier`, `qualified`, `fields`, `dropWhile` return
subsets), and `variable` reports the location of the first element. The
proof is by induction on the length of the input; the body of `go` is
walked by `good_ite`, `split` on its matches, and the leaves are closed by
`grind` with the length and subset lemmas. -/

section GoScan
open CheckTranslated

/-- The input of `go`: characters with their locations. -/
abbrev GoInput := List (TLoc × HsChar)


def GoGood (s : GoInput) (L : List (CheckTranslated.Located String)) : Prop :=
  ∀ x ∈ L, ∃ p ∈ s, x.locOf = p.1

theorem good_nil (s : GoInput) : GoGood s [] := by simp [GoGood]
theorem good_undef (s : GoInput) : GoGood s hsUndefined := good_nil s
theorem good_append {s : GoInput} {a b} (ha : GoGood s a) (hb : GoGood s b) : GoGood s (HsList.append a b) := by
  intro x hx
  simp only [HsList.append, List.mem_append] at hx
  exact hx.elim (ha x) (hb x)
theorem good_var {s : GoInput} {l c} (name : String) (h : (l, c) ∈ s) :
    GoGood s (Peg_Grammar_codeVariables.variable__410 l c name) := by
  intro x hx
  simp only [Peg_Grammar_codeVariables.variable__410] at hx
  split at hx
  · simp at hx
  · simp only [List.mem_singleton] at hx; subst hx; exact ⟨_, h, rfl⟩
theorem good_single {s : GoInput} {l c} (name : String) (h : (l, c) ∈ s) :
    GoGood s [CheckTranslated.Located.Located l name] := by
  intro x hx
  simp only [List.mem_singleton] at hx; subst hx; exact ⟨_, h, rfl⟩
theorem good_mono {s t : GoInput} {L} (h : GoGood t L) (sub : t ⊆ s) : GoGood s L := by
  intro x hx
  obtain ⟨p, hp, e⟩ := h x hx
  exact ⟨p, sub hp, e⟩

theorem dropWhile_sub {α : Type} (p : α → Bool) (xs : List α) : xs.dropWhile p ⊆ xs :=
  (List.dropWhile_suffix p).subset
theorem string_sub {τa : Type} [Inhabited τa] (s : List (τa × HsChar)) :
    Peg_Grammar_codeVariables.string_420 s ⊆ s := by
  fun_induction Peg_Grammar_codeVariables.string_420 s <;> (repeat' split) <;> grind [hsUndefined]
theorem blockComment_sub (depth : Int) (s : List (TLoc × HsChar)) :
    Peg_Grammar_codeVariables.blockComment_433 depth s ⊆ s := by
  fun_induction Peg_Grammar_codeVariables.blockComment_433 depth s <;> (repeat' split) <;> grind [hsUndefined]
theorem charLiteral_sub {τa : Type} [Inhabited τa] {s r : List (τa × HsChar)}
    (h : Peg_Grammar_codeVariables.charLiteral_428 s = some r) : r ⊆ s := by
  unfold Peg_Grammar_codeVariables.charLiteral_428 at h
  repeat' split at h
  all_goals simp only [HsList.drop, Option.some.injEq, reduceCtorEq] at h
  all_goals subst h; grind [dropWhile_sub, List.mem_of_mem_drop]
theorem identifier_sub {τa : Type} [Inhabited τa] (s : List (τa × HsChar)) :
    (Peg_Grammar_codeVariables.identifier_409 s).2 ⊆ s := by
  simp only [Peg_Grammar_codeVariables.identifier_409, HsList.span]
  exact dropWhile_sub _ _
theorem qualified_sub {τa : Type} [Inhabited τa] (s : List (τa × HsChar)) :
    Peg_Grammar_codeVariables.qualified_440 s ⊆ s := by
  fun_induction Peg_Grammar_codeVariables.qualified_440 s <;> (repeat' split) <;>
    grind [identifier_sub, dropWhile_sub]
theorem fields_sub {τa : Type} [Inhabited τa] (s : List (τa × HsChar)) :
    Peg_Grammar_codeVariables.fields_449 s ⊆ s := by
  fun_induction Peg_Grammar_codeVariables.fields_449 s <;> (repeat' split) <;>
    grind [identifier_sub]

theorem good_maybe {s : GoInput} {m : Option GoInput} {d : List (CheckTranslated.Located String)} {f}
    (hd : GoGood s d) (hf : ∀ y, m = some y → GoGood s (f y)) : GoGood s (HsBase.maybe d f m) := by
  cases m with
  | none => exact hd
  | some y => exact hf y rfl

theorem good_maybe_char {s r : GoInput} {d : List (CheckTranslated.Located String)} {f}
    (hd : GoGood s d) (hf : ∀ y : GoInput, y.length ≤ r.length → y ⊆ r → GoGood s (f y)) :
    GoGood s (HsBase.maybe d f (Peg_Grammar_codeVariables.charLiteral_428 r)) := by
  cases h : Peg_Grammar_codeVariables.charLiteral_428 r with
  | none => exact hd
  | some y => exact hf y (codeVariables.charLiteral_le h) (charLiteral_sub h)

theorem good_ite {s : GoInput} {p : Prop} [Decidable p] {a b : List (CheckTranslated.Located String)}
    (ha : p → GoGood s a) (hb : ¬p → GoGood s b) : GoGood s (if p then a else b) := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

theorem dropWhile_cons_pos_le {α : Type} (p : α → Bool) (x : α) (xs : List α) (h : p x = true) :
    ((x :: xs).dropWhile p).length ≤ xs.length := by
  rw [List.dropWhile_cons_of_pos h]
  exact codeVariables.dropWhile_le p xs

set_option maxHeartbeats 4000000 in
/-- Every location that `go` reports is the location of an element of its input. -/
theorem go_good (n : Nat) : ∀ s : GoInput, s.length < n → GoGood s (Peg_Grammar_codeVariables.go_393 s) := by
  induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s hn
    have leaf : ∀ t : GoInput, t.length < s.length → t ⊆ s → GoGood s (Peg_Grammar_codeVariables.go_393 t) :=
      fun t hl hs => good_mono (ih t (by omega)) hs
    clear ih
    rw [Peg_Grammar_codeVariables.go_393.eq_def]
    split
    · exact good_nil _
    · rename_i l c rest
      repeat' (first
        | (apply good_ite <;> intro)
        | exact good_nil _
        | exact good_undef _
        | apply good_append
        | apply good_maybe_char
        | (intro y hyl hys)
        | exact good_single (c := c) _ (List.mem_cons_self ..)
        | (apply leaf
           · grind [codeVariables.dropWhile_le, codeVariables.string_le, codeVariables.blockComment_le,
               codeVariables.qualified_le, codeVariables.fields_le, codeVariables.identifier_cons,
               codeVariables.span_cons_le, dropWhile_cons_pos_le]
           · grind [dropWhile_sub, string_sub, blockComment_sub, qualified_sub, fields_sub, identifier_sub])
        | split)

end GoScan

/-- The scanner `go` of `codeVariables` reports only nonnegative locations
when its input has only nonnegative locations. -/
def GoLocs : Prop :=
  ∀ s : List (TLoc × HsChar), (∀ p ∈ s, NonNeg p.1) →
    ∀ x ∈ CheckTranslated.Peg_Grammar_codeVariables.go_393 s, NonNeg x.locOf

theorem goLocs : GoLocs := by
  intro s hs x hx
  obtain ⟨p, hp, e⟩ := go_good (s.length + 1) s (Nat.lt_succ_self _) x hx
  rw [e]
  exact hs p hp

/-- The locations of `codeVariables` from an embedded start are nonnegative
when `go` keeps the locations of its input: `scanl advance` only adds. -/
theorem cvNonNeg_of_go (h : GoLocs) : CvNonNeg := by
  intro l code y hy
  simp only [CheckTranslated.Peg_Grammar_codeVariables] at hy
  refine h _ ?_ y hy
  intro p hp
  exact scanl_nonneg _ _ (nonNeg_eLoc l) _ (List.of_mem_zip hp).1

theorem alt_e (hcv : CvNonNeg) (g : CheckGroups.Grammar) (ty : String → String) (P A : List String)
    (a : CheckGroups.Alt) :
    CheckTranslated.bindingReferenceErrors.alt_556 (HsSet.fromList P) (HsSet.fromList A) (eAlt a) =
      (((CheckGroups.altCodes a).flatMap fun (kind, left, l0, code) =>
        ((oracleE g ty).codeVariables l0 code).flatMap fun (l, n) =>
          if !P.contains n && A.contains n && !left.contains n then
            [CheckGroups.diag l (CheckGroups.refMessage kind n (CheckGroups.topBound a.items) (CheckGroups.boundIn a.items))]
          else [])).map eDiag := by
  obtain ⟨loc, items, action, ctor⟩ := a
  simp only [CheckTranslated.bindingReferenceErrors.alt_556, eAlt, CheckTranslated.Alt.altItems,
    CheckTranslated.Alt.altAction, HsList.concatMap, HsList.append]
  rw [eItems_map, flatMap_bind_eq _ (by intro l b e; cases b <;> rfl), ← eItems_map, boundIn_eq, codes_e]
  have step : ∀ (L : List CheckGroups.Code),
      List.flatMap (fun x => HsList.concatMap (fun y => match y with
        | .Located l n => if HsSet.notMember n (HsSet.fromList P) = true then
            (if HsSet.member n (HsSet.fromList A) = true then
              (if HsSet.notMember n x.2.1 = true then
                [CheckTranslated.Diagnostic.DiagnosticWith l [CheckTranslated.MessagePart.Words (CheckTranslated.bindingReferenceErrors.message_568 x.1 n
                  (HsSet.fromList (CheckGroups.topBound items)) (HsSet.fromList (CheckGroups.exprBound.boundIn items)))]]
                else []) else []) else [])
        (CheckTranslated.Peg_Grammar_codeVariables x.2.2.locOf x.2.2.unLoc)) (L.map eCode) =
      (L.flatMap fun x => ((oracleE g ty).codeVariables x.2.2.1 x.2.2.2).flatMap fun (l, n) =>
          if !P.contains n && A.contains n && !x.2.1.contains n then
            [CheckGroups.diag l (CheckGroups.refMessage x.1 n (CheckGroups.topBound items)
              (CheckGroups.exprBound.boundIn items))]
          else []).map eDiag := by
    intro L
    apply flatMap_map_map
    intro x _
    exact codeRefs_e P A _ _ x (hcv _ _) g ty
  cases action with
  | none => exact step _
  | some c => exact step (("action", CheckGroups.topBound items, c) :: CheckGroups.codes items)

theorem bindingReferenceErrors_of (hcv : CvNonNeg) (g : CheckGroups.Grammar) (ty : String → String)
    (r : CheckGroups.Rule) :
    CheckTranslated.bindingReferenceErrors (eRule ty r) =
      (CheckGroups.bindingReferenceErrors (oracleE g ty).codeVariables r).map eDiag := by
  have hA : HsList.concatMap (fun a => CheckTranslated.bindingReferenceErrors.boundIn_594 (CheckTranslated.Alt.altItems a))
      ((eRule ty r).ruleAlts) = r.alts.flatMap (fun a => CheckGroups.boundIn a.items) := by
    simp only [ruleAlts_e, HsList.concatMap, List.flatMap_map]
    congr 1
    funext a
    exact boundIn_eq a.items
  have hP : List.map CheckTranslated.Param.paramName (eRule ty r).ruleParams = r.params := by
    simp only [eRule, CheckTranslated.Rule.ruleParams, List.map_map]
    conv => rhs; rw [← List.map_id r.params]
    rfl
  simp only [CheckTranslated.bindingReferenceErrors, CheckGroups.bindingReferenceErrors]
  rw [hA, hP, ruleAlts_e]
  simp only [HsList.concatMap]
  apply flatMap_map_map
  intro a _
  exact alt_e hcv g ty _ _ a

/-- The references to bindings. -/
theorem bindingReferenceErrors_e (g : CheckGroups.Grammar) (ty : String → String)
    (r : CheckGroups.Rule) :
    CheckTranslated.bindingReferenceErrors (eRule ty r) =
      (CheckGroups.bindingReferenceErrors (oracleE g ty).codeVariables r).map eDiag :=
  bindingReferenceErrors_of (cvNonNeg_of_go goLocs) g ty r


end PegHs.CheckBridgeGroups
