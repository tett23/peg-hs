import HsPrelude

/-!
# Correctness of `HsGraph.stronglyConnComp` on cycles

`HsGraph.stronglyConnComp` (HsPrelude, section "Data.Graph") is a fuel-bounded
copy of containers' Kosaraju-style SCC algorithm. The main theorem
`stronglyConnComp_cyclic` shows that the names it puts in cyclic components
(as `leftRecursiveRules` of Peg.Grammar.Check reads them) are exactly the
names on a cycle of the name graph.

Outline:
1. `DL` is a fuel-free relational specification of `dfsList`/`dfsNode`;
   `fuel_ok` and `dfs_spec` show that `fuelOf g` is enough fuel.
2. `DL.kosaraju`: in the first pass (on the transpose), a path to `r` through
   vertices that finish no later than `r` starts at a descendant of `r`.
3. `DL.second`: in the second pass, roots in reverse finishing order make every
   tree a strongly connected component (`Good`); `scc_spec` assembles both
   passes on the concrete `transposeG`/`postOrd`/`scc`.
4. `stronglyConnComp_cyclic` translates keys to vertices (`insertOnKey`,
   `findIdx?`, `filterMap`) and decodes the trees.
-/

namespace HsGraphProof
open HsGraph

/-! ## Trees: vertex lists -/

mutual
/-- `postTree` only appends to its accumulator. -/
theorem postTree_acc : ∀ (t : Tree) (acc : List Nat), postTree t acc = postTree t [] ++ acc
  | .node v ts, acc => by
    simp only [postTree]
    rw [postForest_acc ts (v :: acc), postForest_acc ts [v]]
    simp
/-- `postForest` only appends to its accumulator. -/
theorem postForest_acc : ∀ (ts : List Tree) (acc : List Nat), postForest ts acc = postForest ts [] ++ acc
  | [], acc => by simp [postForest]
  | t :: ts, acc => by
    simp only [postForest]
    rw [postTree_acc t (postForest ts acc), postTree_acc t (postForest ts []), postForest_acc ts acc]
    simp
end

/-- The vertices of a forest, in postorder. -/
def post (F : List Tree) : List Nat := postForest F []

@[simp] theorem post_nil : post [] = [] := by simp [post, postForest]

/-- The postorder of a forest whose first tree is `node v cs`. -/
theorem post_cons (v : Nat) (cs ts : List Tree) :
    post (.node v cs :: ts) = post cs ++ v :: post ts := by
  simp only [post, postForest, postTree]
  rw [postForest_acc cs]

mutual
/-- The labels `decTree` emits are the labels of the tree's vertices. -/
theorem decTree_mem {β : Type} (vf : Nat → β) : ∀ (t : Tree) (acc : List β) (x : β),
    x ∈ decTree vf t acc ↔ (∃ u ∈ postTree t [], vf u = x) ∨ x ∈ acc
  | .node v ts, acc, x => by
    simp only [decTree, postTree, List.mem_cons]
    rw [decForest_mem vf ts acc x, postForest_acc ts [v]]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | ⟨u, hu, rfl⟩ | h)
      · exact .inl ⟨v, .inr rfl, h.symm⟩
      · exact .inl ⟨u, .inl hu, rfl⟩
      · exact .inr h
    · rintro (⟨u, hu | rfl, rfl⟩ | h)
      · exact .inr (.inl ⟨u, hu, rfl⟩)
      · exact .inl rfl
      · exact .inr (.inr h)
/-- The labels `decForest` emits are the labels of the forest's vertices. -/
theorem decForest_mem {β : Type} (vf : Nat → β) : ∀ (ts : List Tree) (acc : List β) (x : β),
    x ∈ decForest vf ts acc ↔ (∃ u ∈ postForest ts [], vf u = x) ∨ x ∈ acc
  | [], acc, x => by simp [decForest, postForest]
  | t :: ts, acc, x => by
    simp only [decForest, postForest]
    rw [decTree_mem vf t _ x, decForest_mem vf ts acc x, postTree_acc t (postForest ts [])]
    simp only [List.mem_append]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | h)
      · exact .inl ⟨u, .inl hu, rfl⟩
      · exact .inl ⟨u, .inr hu, rfl⟩
      · exact .inr h
    · rintro (⟨u, hu | hu, rfl⟩ | h)
      · exact .inl ⟨u, hu, rfl⟩
      · exact .inr (.inl ⟨u, hu, rfl⟩)
      · exact .inr (.inr h)
end

/-! ## A fuel-free specification of the DFS -/

/-- `b` is a successor of `a`. -/
def Adj (g : Array (List Nat)) (a b : Nat) : Prop := b ∈ g.getD a []

/-- `DL g L vis F vis'`: from the visited list `vis`, the DFS from the roots
`L` builds the forest `F` and ends with the visited list `vis'`. -/
inductive DL (g : Array (List Nat)) : List Nat → List Nat → List Tree → List Nat → Prop
  | nil (vis : List Nat) : DL g [] vis [] vis
  | skip {v : Nat} {vs vis ts vis'} : v ∈ vis → DL g vs vis ts vis' → DL g (v :: vs) vis ts vis'
  | visit {v : Nat} {vs vis cs vis1 ts vis2} : v ∉ vis → DL g (g.getD v []) (v :: vis) cs vis1 →
      DL g vs vis1 ts vis2 → DL g (v :: vs) vis (.node v cs :: ts) vis2

/-! ## Counting the unvisited vertices -/

/-- The number of vertices below `k` not in `vis`. -/
def unv (vis : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => unv vis k + (if k ∈ vis then 0 else 1)

theorem unv_nil : ∀ k, unv [] k = k
  | 0 => rfl
  | k + 1 => by simp [unv, unv_nil k]

theorem unv_mono {vis vis' : List Nat} (h : ∀ x ∈ vis, x ∈ vis') : ∀ k, unv vis' k ≤ unv vis k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have := unv_mono h k
    simp only [unv]
    by_cases h1 : k ∈ vis
    · simp [h1, h k h1]; omega
    · by_cases h2 : k ∈ vis' <;> simp [h1, h2] <;> omega

theorem unv_cons_ge {v : Nat} {vis : List Nat} : ∀ k, k ≤ v → unv (v :: vis) k = unv vis k
  | 0, _ => rfl
  | k + 1, hk => by
    have hne : k ≠ v := by omega
    have ih := unv_cons_ge (v := v) (vis := vis) k (by omega)
    simp [unv, ih, hne]

theorem unv_cons_lt {v : Nat} {vis : List Nat} (hv : v ∉ vis) : ∀ k, v < k → unv (v :: vis) k + 1 = unv vis k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, hk => by
    by_cases hkv : v = k
    · subst hkv
      simp [unv, unv_cons_ge v (Nat.le_refl v), hv]
    · have := unv_cons_lt hv k (by omega)
      have hne : k ≠ v := fun h => hkv h.symm
      simp only [unv, List.mem_cons, hne, false_or]
      omega

/-! ## Basic facts on DL -/

/-- The visited list only grows. -/
theorem DL.mono {g : Array (List Nat)} {L vis F vis'} (h : DL g L vis F vis') :
    ∀ x ∈ vis, x ∈ vis' := by
  induction h with
  | nil => exact fun _ hx => hx
  | skip _ _ ih => exact ih
  | visit _ _ _ ih1 ih2 => exact fun x hx => ih2 x (ih1 x (List.mem_cons_of_mem _ hx))

/-! ## Fuel -/

theorem dfsList_nil (g : Array (List Nat)) (vis : List Nat) : ∀ f, dfsList g f [] vis = ([], vis)
  | 0 => by rw [dfsList]
  | _ + 1 => by rw [dfsList]

theorem dfsNode_leaf {g : Array (List Nat)} {v : Nat} (h : g.getD v [] = []) :
    ∀ f vis, dfsNode g f v vis = (.node v [], vis)
  | 0, vis => by rw [dfsNode]
  | f + 1, vis => by rw [dfsNode, h, dfsList_nil]

theorem getD_ge {g : Array (List Nat)} {v : Nat} (h : g.size ≤ v) : g.getD v [] = [] := by
  simp [Array.getD, Nat.not_lt.2 h]

/-- With fuel at least the length of the roots plus `(D + 2)` per unvisited
vertex, `dfsList` computes the specification. -/
theorem fuel_ok {g : Array (List Nat)} {D : Nat} (hD : ∀ v, (g.getD v []).length ≤ D) :
    ∀ f L vis, L.length + (D + 2) * unv vis g.size ≤ f →
      DL g L vis (dfsList g f L vis).1 (dfsList g f L vis).2 := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro L vis hf
    match f, L with
    | f, [] => rw [dfsList_nil]; exact .nil vis
    | 0, v :: vs => simp at hf
    | f + 1, v :: vs =>
      rw [dfsList]
      by_cases hc : vis.contains v = true
      · simp only [hc, ↓reduceIte]
        exact .skip (List.contains_iff_mem.1 hc) (ih f (by omega) vs vis (by simp at hf; omega))
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hv : v ∉ vis := fun h => hc (List.contains_iff_mem.2 h)
        simp only [List.length_cons] at hf
        obtain ⟨cs, vis1, hnode, hdl⟩ : ∃ cs vis1, dfsNode g f v (v :: vis) = (.node v cs, vis1) ∧
            DL g (g.getD v []) (v :: vis) cs vis1 := by
          by_cases hlt : v < g.size
          · have hu := unv_cons_lt hv g.size hlt
            match f, hf with
            | 0, hf => exfalso; rw [← hu, Nat.mul_add] at hf; omega
            | f' + 1, hf =>
              rw [dfsNode]
              refine ⟨_, _, rfl, ih f' (by omega) _ _ ?_⟩
              have := hD v
              rw [← hu, Nat.mul_add] at hf
              omega
          · rw [dfsNode_leaf (getD_ge (Nat.not_lt.1 hlt))]
            rw [getD_ge (Nat.not_lt.1 hlt)]
            exact ⟨[], _, rfl, .nil _⟩
        simp only [hnode]
        have hmono : unv vis1 g.size ≤ unv vis g.size :=
          Nat.le_trans (unv_mono (hdl.mono) _) (unv_mono (fun x hx => List.mem_cons_of_mem _ hx) _)
        exact .visit hv hdl (ih f (by omega) vs vis1 (by
          have := Nat.mul_le_mul_left (D + 2) hmono
          omega))


/-! ## Paths -/

/-- Reflexive-transitive reachability along `Adj g`. -/
inductive Reach (g : Array (List Nat)) : Nat → Nat → Prop
  | refl (a : Nat) : Reach g a a
  | tail {a b c : Nat} : Reach g a b → Adj g b c → Reach g a c

/-- A path from `a` to `b` whose vertices all satisfy `S`. -/
inductive Within (g : Array (List Nat)) (S : Nat → Prop) : Nat → Nat → Prop
  | refl {a : Nat} : S a → Within g S a a
  | tail {a b c : Nat} : Within g S a b → Adj g b c → S c → Within g S a c

/-- Reachability in at least one step. -/
def Reach1 (g : Array (List Nat)) (a b : Nat) : Prop := ∃ c, Adj g a c ∧ Reach g c b

theorem Reach.head {g : Array (List Nat)} {a b c : Nat} (hab : Adj g a b) (h : Reach g b c) :
    Reach g a c := by
  induction h with
  | refl => exact .tail (.refl _) hab
  | tail _ hbc ih => exact .tail ih hbc

theorem Reach.trans {g : Array (List Nat)} {a b c : Nat} (h1 : Reach g a b) (h2 : Reach g b c) :
    Reach g a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hbc ih => exact .tail ih hbc

/-- A path followed by a path of one or more steps is a path of one or more steps. -/
theorem Reach.reach1 {g : Array (List Nat)} {a b c : Nat} (h : Reach g a b) (h1 : Reach1 g b c) :
    Reach1 g a c := by
  induction h with
  | refl => exact h1
  | tail _ hbc ih =>
    obtain ⟨d, hd, hdr⟩ := h1
    exact ih ⟨_, hbc, Reach.head hd hdr⟩

theorem Reach1.reach {g : Array (List Nat)} {a b : Nat} (h : Reach1 g a b) : Reach g a b :=
  let ⟨_, h1, h2⟩ := h; Reach.head h1 h2

theorem Reach1.trans_reach {g : Array (List Nat)} {a b c : Nat} (h1 : Reach1 g a b) (h2 : Reach g b c) :
    Reach1 g a c :=
  let ⟨d, hd, hdb⟩ := h1; ⟨d, hd, hdb.trans h2⟩

/-- Reversing every edge reverses reachability. -/
theorem Reach.rev {g h : Array (List Nat)} (hgh : ∀ a b, Adj h a b → Adj g b a) {a b : Nat}
    (hr : Reach h a b) : Reach g b a := by
  induction hr with
  | refl => exact .refl _
  | tail _ hbc ih => exact Reach.head (hgh _ _ hbc) ih

theorem Within.start {g : Array (List Nat)} {S : Nat → Prop} {a b : Nat} (h : Within g S a b) : S a := by
  induction h with
  | refl h => exact h
  | tail _ _ _ ih => exact ih

theorem Within.finish {g : Array (List Nat)} {S : Nat → Prop} {a b : Nat} (h : Within g S a b) : S b := by
  cases h with
  | refl h => exact h
  | tail _ _ h => exact h

theorem Within.head {g : Array (List Nat)} {S : Nat → Prop} {a b c : Nat} (ha : S a) (hab : Adj g a b)
    (h : Within g S b c) : Within g S a c := by
  induction h with
  | refl _ => exact .tail (.refl ha) hab ‹_›
  | tail _ hbc hc ih => exact .tail ih hbc hc

theorem Within.mono {g : Array (List Nat)} {S S' : Nat → Prop} (hS : ∀ x, S x → S' x) {a b : Nat}
    (h : Within g S a b) : Within g S' a b := by
  induction h with
  | refl h => exact .refl (hS _ h)
  | tail _ hbc hc ih => exact .tail ih hbc (hS _ hc)

theorem Within.reach {g : Array (List Nat)} {S : Nat → Prop} {a b : Nat} (h : Within g S a b) :
    Reach g a b := by
  induction h with
  | refl _ => exact .refl _
  | tail _ hbc _ ih => exact .tail ih hbc

/-- A property kept along every edge inside `S` holds at the end of a path. -/
theorem Within.stay {g : Array (List Nat)} {S S0 : Nat → Prop}
    (hS0 : ∀ x y, S0 x → Adj g x y → S y → S0 y) {a b : Nat} (ha : S0 a) (h : Within g S a b) :
    S0 b := by
  induction h with
  | refl _ => exact ha
  | tail _ hbc hc ih => exact hS0 _ _ ih hbc hc

/-- Reversing every edge inside `S` reverses a path inside `S`. -/
theorem Within.rev {g h : Array (List Nat)} {S : Nat → Prop}
    (hgh : ∀ a b, S a → S b → Adj g a b → Adj h b a) {a b : Nat} (hw : Within g S a b) :
    Within h S b a := by
  induction hw with
  | refl h => exact .refl h
  | tail hab hbc hc ih => exact Within.head hc (hgh _ _ hab.finish hc hbc) ih

/-! ## What the DFS visits -/

/-- The final visited list is the old one plus the vertices of the forest. -/
theorem DL.mem {g : Array (List Nat)} {L vis F vis'} (h : DL g L vis F vis') :
    ∀ x, x ∈ vis' ↔ x ∈ post F ∨ x ∈ vis := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih
  | @visit v vs vis cs vis1 ts vis2 _ _ _ ih1 ih2 =>
    intro x
    rw [post_cons, ih2 x, ih1 x]
    simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h | h | h)
      · exact .inl (.inr (.inr h))
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inr h
    · rintro ((h | h | h) | h)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inl h
      · exact .inr (.inr (.inr h))

/-- The vertices of the forest were not visited before. -/
theorem DL.fresh {g : Array (List Nat)} {L vis F vis'} (h : DL g L vis F vis') :
    ∀ x ∈ post F, x ∉ vis := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih
  | @visit v vs vis cs vis1 ts vis2 hv h1 _ ih1 ih2 =>
    intro x hx hxv
    rw [post_cons] at hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact ih1 x hx (List.mem_cons_of_mem _ hxv)
    · exact hv hxv
    · exact ih2 x hx (h1.mono x (List.mem_cons_of_mem _ hxv))

/-- Every root ends up visited. -/
theorem DL.roots {g : Array (List Nat)} {L vis F vis'} (h : DL g L vis F vis') :
    ∀ l ∈ L, l ∈ vis' := by
  induction h with
  | nil => simp
  | skip hv h2 ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact h2.mono _ hv
    · exact ih l hl
  | visit _ h1 h2 _ ih2 =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact h2.mono _ (h1.mono _ List.mem_cons_self)
    · exact ih2 l hl

/-- Every successor of a newly visited vertex is visited. -/
theorem DL.clo {g : Array (List Nat)} {L vis F vis'} (h : DL g L vis F vis') :
    ∀ x ∈ vis', x ∉ vis → ∀ y, Adj g x y → y ∈ vis' := by
  induction h with
  | nil => exact fun x hx hn => absurd hx hn
  | skip _ _ ih => exact ih
  | @visit v vs vis cs vis1 ts vis2 _ h1 h2 ih1 ih2 =>
    intro x hx hxn y hxy
    by_cases hx1 : x ∈ vis1
    · apply h2.mono
      by_cases hxv : x = v
      · subst hxv; exact h1.roots y hxy
      · exact ih1 x hx1 (by simp [hxv, hxn]) y hxy
    · exact ih2 x hx hx1 y hxy

/-- Every vertex of the forest is reached from a root inside the forest. -/
theorem DL.reach {g : Array (List Nat)} {L vis F vis'} (h : DL g L vis F vis') :
    ∀ u ∈ post F, ∃ l ∈ L, Within g (· ∈ post F) l u := by
  induction h with
  | nil => simp
  | skip _ _ ih =>
    intro u hu
    obtain ⟨l, hl, hw⟩ := ih u hu
    exact ⟨l, List.mem_cons_of_mem _ hl, hw⟩
  | @visit v vs vis cs vis1 ts vis2 _ _ _ ih1 ih2 =>
    intro u hu
    have hsub1 : ∀ x, x ∈ post cs → x ∈ post (.node v cs :: ts) := by
      intro x hx; rw [post_cons]; simp [hx]
    have hsub2 : ∀ x, x ∈ post ts → x ∈ post (.node v cs :: ts) := by
      intro x hx; rw [post_cons]; simp [hx]
    have hvin : v ∈ post (.node v cs :: ts) := by rw [post_cons]; simp
    have hu' := hu
    rw [post_cons] at hu'
    simp only [List.mem_append, List.mem_cons] at hu'
    rcases hu' with hu' | rfl | hu'
    · obtain ⟨l, hl, hw⟩ := ih1 u hu'
      exact ⟨v, List.mem_cons_self, Within.head hvin hl (hw.mono hsub1)⟩
    · exact ⟨u, List.mem_cons_self, .refl hu⟩
    · obtain ⟨l, hl, hw⟩ := ih2 u hu'
      exact ⟨l, List.mem_cons_of_mem _ hl, hw.mono hsub2⟩

/-- With roots and edges below `N`, the forest's vertices are below `N`. -/
theorem DL.lt {g : Array (List Nat)} {N : Nat} (hg : ∀ a b, Adj g a b → b < N)
    {L vis F vis'} (h : DL g L vis F vis') : (∀ l ∈ L, l < N) → ∀ x ∈ post F, x < N := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact fun hL => ih (fun l hl => hL l (List.mem_cons_of_mem _ hl))
  | @visit v vs vis cs vis1 ts vis2 _ _ _ ih1 ih2 =>
    intro hL x hx
    rw [post_cons] at hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact ih1 (fun l hl => hg v l hl) x hx
    · exact hL x List.mem_cons_self
    · exact ih2 (fun l hl => hL l (List.mem_cons_of_mem _ hl)) x hx

/-- Each vertex of the forest uses up one unvisited vertex. -/
theorem DL.count {g : Array (List Nat)} {N : Nat} (hg : ∀ a b, Adj g a b → b < N)
    {L vis F vis'} (h : DL g L vis F vis') :
    (∀ l ∈ L, l < N) → (post F).length + unv vis' N = unv vis N := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact fun hL => ih (fun l hl => hL l (List.mem_cons_of_mem _ hl))
  | @visit v vs vis cs vis1 ts vis2 hv _ _ ih1 ih2 =>
    intro hL
    have e1 := ih1 (fun l hl => hg v l hl)
    have e2 := ih2 (fun l hl => hL l (List.mem_cons_of_mem _ hl))
    have e3 := unv_cons_lt hv N (hL v List.mem_cons_self)
    rw [post_cons]
    simp only [List.length_append, List.length_cons]
    omega

/-! ## The first pass: postorder (finishing order) -/

/-- Splitting a list `a ++ x :: b` at another occurrence. -/
theorem split3 {a b A Z : List Nat} {x y : Nat} (h : a ++ x :: b = A ++ y :: Z) :
    (∃ Z1, a = A ++ y :: Z1 ∧ Z = Z1 ++ x :: b) ∨ (A = a ∧ y = x ∧ Z = b) ∨
      (∃ A2, A = a ++ x :: A2 ∧ b = A2 ++ y :: Z) := by
  induction a generalizing A with
  | nil =>
    cases A with
    | nil => simp at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
    | cons a' A => simp at h; exact .inr (.inr ⟨A, by simp [h.1], h.2⟩)
  | cons c a ih =>
    cases A with
    | nil =>
      simp at h
      exact .inl ⟨a, by simp [h.1], h.2.symm⟩
    | cons c' A =>
      simp at h
      obtain ⟨rfl, h⟩ := h
      rcases ih h with ⟨Z1, h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨A2, h1, h2⟩
      · exact .inl ⟨Z1, by simp [h1], h2⟩
      · exact .inr (.inl ⟨by simp [h1], h2, h3⟩)
      · exact .inr (.inr ⟨A2, by simp [h1], h2⟩)

/-- The key property of a finishing order (Kosaraju): a path to `r` through
vertices that finish no later than `r` (here: finished before the call, or at
or before `r` in this forest) starts at a descendant of `r`. `S` is the DFS
stack: the visited vertices that have not finished. -/
theorem DL.kosaraju {h : Array (List Nat)} {L vis F vis'} (hd : DL h L vis F vis') :
    ∀ S : List Nat, (∀ x ∈ S, x ∈ vis) → (∀ x ∈ vis, x ∉ S → ∀ y, Adj h x y → y ∈ vis) →
      ∀ A r Z, post F = A ++ r :: Z → ∀ u,
        Within h (fun x => (x ∈ vis ∧ x ∉ S) ∨ x ∈ A ∨ x = r) u r → Reach h r u := by
  induction hd with
  | nil => intro _ _ _ A r Z hp; simp at hp
  | skip _ _ ih => exact ih
  | @visit v vs vis cs vis1 ts vis2 hv h1 h2 ih1 ih2 =>
    intro S hS hcl A r Z hp u hw
    rw [post_cons] at hp
    -- the newly visited vertices of the first tree
    have hnew : ∀ x, x ∈ vis1 → x ∉ vis → x = v ∨ x ∈ post cs := by
      intro x hx hxn
      rcases (h1.mem x).1 hx with hx | hx
      · exact .inr hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inl rfl
        · exact absurd hx hxn
    have hcsfresh : ∀ x ∈ post cs, x ∉ vis := fun x hx hxv =>
      h1.fresh x hx (List.mem_cons_of_mem _ hxv)
    rcases split3 hp with ⟨Z1, hcs, _⟩ | ⟨rfl, hrv, rfl⟩ | ⟨A2, rfl, hts⟩
    · -- `r` is in the first tree below `v`: the stack gains `v`
      refine ih1 (v :: S) ?_ ?_ A r Z1 hcs u (hw.mono ?_)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hS x hx)
      · intro x hx hxS y hxy
        have hxv : x ≠ v := fun e => hxS (e ▸ List.mem_cons_self)
        have hx' : x ∈ vis := by simpa [hxv] using hx
        exact List.mem_cons_of_mem _ (hcl x hx' (fun h => hxS (List.mem_cons_of_mem _ h)) y hxy)
      · rintro x (⟨hx, hxS⟩ | hx | hx)
        · have hxv : x ≠ v := fun e => hv (e ▸ hx)
          exact .inl ⟨List.mem_cons_of_mem _ hx, by simp [hxv, hxS]⟩
        · exact .inr (.inl hx)
        · exact .inr (.inr hx)
    · -- `r = v`: a path to `v` from a finished vertex never leaves them
      rw [hrv] at hw ⊢
      have hst : ∀ x y, (x ∈ vis ∧ x ∉ S) → Adj h x y →
          ((y ∈ vis ∧ y ∉ S) ∨ y ∈ post cs ∨ y = v) → (y ∈ vis ∧ y ∉ S) := by
        rintro x y ⟨hx, hxS⟩ hxy (hy | hy | rfl)
        · exact hy
        · exact absurd (hcl x hx hxS y hxy) (hcsfresh y hy)
        · exact absurd (hcl x hx hxS _ hxy) hv
      rcases hw.start with hu | hu | rfl
      · exact absurd (hw.stay hst hu).1 hv
      · obtain ⟨l, hl, hlw⟩ := h1.reach u hu
        exact Reach.head hl hlw.reach
      · exact .refl _
    · -- `r` is in a later tree: `v`'s tree has finished
      refine ih2 S (fun x hx => h1.mono x (List.mem_cons_of_mem _ (hS x hx))) ?_ A2 r Z hts u (hw.mono ?_)
      · intro x hx hxS y hxy
        by_cases hxv : x ∈ vis
        · exact h1.mono y (List.mem_cons_of_mem _ (hcl x hxv hxS y hxy))
        · by_cases hxe : x = v
          · subst hxe; exact h1.roots y hxy
          · exact h1.clo x hx (by simp [hxe, hxv]) y hxy
      · rintro x (⟨hx, hxS⟩ | hx | hx)
        · exact .inl ⟨h1.mono x (List.mem_cons_of_mem _ hx), hxS⟩
        · simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with hx | rfl | hx
          · exact .inl ⟨(h1.mem x).2 (.inl hx), fun hxS => hcsfresh x hx (hS x hxS)⟩
          · exact .inl ⟨h1.mono _ List.mem_cons_self, fun hxS => hv (hS _ hxS)⟩
          · exact .inr (.inl hx)
        · exact .inr (.inr hx)

/-! ## The second pass: each tree is a strongly connected component -/

theorem post_single (v : Nat) (cs : List Tree) : post [.node v cs] = post cs ++ [v] := by
  rw [post_cons, post_nil]

/-- A set closed under successors contains everything reachable from it. -/
theorem Reach.closed {g : Array (List Nat)} {V : List Nat} (hV : ∀ x ∈ V, ∀ y, Adj g x y → y ∈ V)
    {a b : Nat} (h : Reach g a b) (ha : a ∈ V) : b ∈ V := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hV _ ih _ hbc

/-- What the second pass guarantees of a tree `node r cs` it outputs. -/
def Good (G : Array (List Nat)) (n : Nat) (T : Tree) : Prop :=
  ∃ r cs, T = .node r cs ∧ (∀ u ∈ post [T], u < n) ∧ (∀ u ∈ post cs, Reach1 G r u) ∧
    (∀ u ∈ post [T], Reach G u r) ∧
    (∀ u ∈ post [T], ∀ w, Reach G u w → Reach G w u → w ∈ post [T])

/-- Kosaraju's second pass: a DFS of `G` with the roots in reverse finishing
order `R` of a DFS of the transpose `H` outputs strongly connected components.
`pre` is the part of `R` already processed. -/
theorem DL.second {G H : Array (List Nat)} {n : Nat} {R : List Nat}
    (hGlt : ∀ a b, Adj G a b → b < n)
    (hGH : ∀ a b, a < n → Adj G a b → Adj H b a)
    (hHG : ∀ a b, Adj H a b → Adj G b a)
    (hkos : ∀ A r Z, R.reverse = A ++ r :: Z → ∀ u,
      Within H (fun x => x ∈ A ∨ x = r) u r → Reach H r u)
    (hcov : ∀ x, x < n → x ∈ R)
    {L V F V'} (hd : DL G L V F V') :
    ∀ pre, pre ++ L = R → (∀ x ∈ pre, x ∈ V) → (∀ x ∈ V, ∀ y, Adj G x y → y ∈ V) →
      (∀ l ∈ L, l < n) → ∀ T ∈ F, Good G n T := by
  induction hd with
  | nil => simp
  | @skip v vs V ts V' hv _ ih =>
    intro pre hpre hpV hcl hL
    exact ih (pre ++ [v]) (by simp [← hpre]) (by
      intro x hx; simp at hx; rcases hx with hx | rfl
      · exact hpV x hx
      · exact hv) hcl (fun l hl => hL l (List.mem_cons_of_mem _ hl))
  | @visit v vs V cs V1 ts V2 hv h1 h2 _ ih2 =>
    intro pre hpre hpV hcl hL
    have hvn : v < n := hL v List.mem_cons_self
    -- the new vertices: `V1` minus `V`
    have hV1cl : ∀ x ∈ V1, x ∉ V → ∀ y, Adj G x y → y ∈ V1 := by
      intro x hx hxV y hxy
      by_cases hxv : x = v
      · subst hxv; exact h1.roots y hxy
      · exact h1.clo x hx (by simp [hxv, hxV]) y hxy
    have hV1 : ∀ x ∈ V1, ∀ y, Adj G x y → y ∈ V1 := by
      intro x hx y hxy
      by_cases hxV : x ∈ V
      · exact h1.mono y (List.mem_cons_of_mem _ (hcl x hxV y hxy))
      · exact hV1cl x hx hxV y hxy
    intro T hT
    rcases List.mem_cons.1 hT with rfl | hT
    · -- the tree `node v cs`
      have hmemT : ∀ x, x ∈ post [.node v cs] ↔ x ∈ post cs ∨ x = v := by
        intro x; rw [post_single]; simp
      have hlt : ∀ x ∈ post cs, x < n := h1.lt hGlt (fun l hl => hGlt v l hl)
      have hfresh : ∀ x, (x ∈ post cs ∨ x = v) → x ∉ V := by
        rintro x (hx | rfl) hxV
        · exact h1.fresh x hx (List.mem_cons_of_mem _ hxV)
        · exact hv hxV
      have hTlt : ∀ x, (x ∈ post cs ∨ x = v) → x < n := by
        rintro x (hx | rfl)
        · exact hlt x hx
        · exact hvn
      -- tree paths from the root
      have hpath : ∀ u, (u ∈ post cs ∨ u = v) → Within G (fun x => x ∈ post cs ∨ x = v) v u := by
        rintro u (hu | rfl)
        · obtain ⟨l, hl, hw⟩ := h1.reach u hu
          exact Within.head (.inr rfl) hl (hw.mono (fun x hx => .inl hx))
        · exact .refl (.inr rfl)
      refine ⟨v, cs, rfl, ?_, ?_, ?_, ?_⟩
      · intro u hu; exact hTlt u ((hmemT u).1 hu)
      · intro u hu
        obtain ⟨l, hl, hw⟩ := h1.reach u hu
        exact ⟨l, hl, hw.reach⟩
      · -- every vertex reaches the root, by the finishing order
        intro u hu
        have hu := (hmemT u).1 hu
        have hP : R.reverse = vs.reverse ++ v :: pre.reverse := by simp [← hpre]
        have hw : Within H (fun x => x ∈ vs.reverse ∨ x = v) u v := by
          refine ((hpath u hu).rev (fun a b ha _ hab => hGH a b (hTlt a ha) hab)).mono ?_
          intro x hx
          have hxR : x ∈ R.reverse := List.mem_reverse.2 (hcov x (hTlt x hx))
          rw [hP] at hxR
          simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hxR
          rcases hxR with hxR | hxR | hxR
          · exact .inl (List.mem_reverse.2 hxR)
          · exact .inr hxR
          · exact absurd (hpV x hxR) (hfresh x hx)
        exact (hkos _ _ _ hP u hw).rev hHG
      · -- a vertex strongly connected to the tree is in it (white path)
        intro u hu w huw hwu
        have hu := (hmemT u).1 hu
        have hvw : Reach G v w := (hpath u hu).reach.trans huw
        have hsplit : ∀ w, Reach G v w → w ∈ V ∨ (w ∈ V1 ∧ w ∉ V) := by
          intro w hw
          induction hw with
          | refl => exact .inr ⟨h1.mono _ List.mem_cons_self, hv⟩
          | @tail b c _ hbc ih =>
            rcases ih with hb | ⟨hb, hbV⟩
            · exact .inl (hcl b hb c hbc)
            · by_cases hcV : c ∈ V
              · exact .inl hcV
              · exact .inr ⟨hV1cl b hb hbV c hbc, hcV⟩
        rcases hsplit w hvw with hwV | ⟨hw1, hwV⟩
        · exact absurd (hwu.closed hcl hwV) (hfresh u hu)
        · apply (hmemT w).2
          rcases (h1.mem w).1 hw1 with h | h
          · exact .inl h
          · rcases List.mem_cons.1 h with h | h
            · exact .inr h
            · exact absurd h hwV
    · exact ih2 (pre ++ [v]) (by simp [← hpre]) (by
        intro x hx; simp at hx; rcases hx with hx | rfl
        · exact h1.mono x (List.mem_cons_of_mem _ (hpV x hx))
        · exact h1.mono _ List.mem_cons_self) hV1
        (fun l hl => hL l (List.mem_cons_of_mem _ hl)) T hT

/-! ## The concrete graph functions -/

/-- A vertex of a forest is a vertex of one of its trees. -/
theorem post_mem_iff : ∀ (F : List Tree) (x : Nat), x ∈ post F ↔ ∃ T ∈ F, x ∈ post [T]
  | [], x => by simp
  | t :: ts, x => by
    have e1 : post (t :: ts) = postTree t [] ++ post ts := by
      simp only [post, postForest]; rw [postTree_acc]
    have e2 : post [t] = postTree t [] := by simp [post, postForest]
    rw [e1, List.mem_append, post_mem_iff ts x, ← e2]
    simp

/-- One `modify` that conses `j` onto entry `i`. -/
theorem mem_modify_getD (acc : Array (List Nat)) (i j w x : Nat) :
    x ∈ (acc.modify i (fun es => j :: es)).getD w [] ↔
      x ∈ acc.getD w [] ∨ (w < acc.size ∧ i = w ∧ x = j) := by
  simp only [Array.getD, Array.size_modify]
  by_cases hw : w < acc.size
  · simp only [hw, ↓reduceDIte, true_and]
    have := Array.getElem_modify (f := fun es => j :: es) (xs := acc) (j := i) (i := w)
      (by simpa using hw)
    simp only [Array.getInternal_eq_getElem]
    rw [this]
    by_cases hiw : i = w
    · simp [hiw, or_comm]
    · simp [hiw]
  · simp [hw]

/-- The adjacency lists built by `transposeG`'s fold. -/
theorem mem_fold_getD : ∀ (es : List (Nat × Nat)) (init : Array (List Nat)) (w x : Nat),
    (x ∈ (es.foldl (fun acc (e : Nat × Nat) => acc.modify e.1 (fun es => e.2 :: es)) init).getD w [] ↔
      x ∈ init.getD w [] ∨ (w < init.size ∧ (w, x) ∈ es)) ∧
    (es.foldl (fun acc (e : Nat × Nat) => acc.modify e.1 (fun es => e.2 :: es)) init).size = init.size
  | [], init, w, x => by simp
  | e :: es, init, w, x => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := mem_fold_getD es (init.modify e.1 (fun es => e.2 :: es)) w x
    rw [Array.size_modify] at h2
    refine ⟨?_, h2⟩
    rw [h1, mem_modify_getD, Array.size_modify]
    obtain ⟨a, b⟩ := e
    simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ((h | ⟨hw, rfl, rfl⟩) | ⟨hw, h⟩)
      · exact .inl h
      · exact .inr ⟨hw, .inl ⟨rfl, rfl⟩⟩
      · exact .inr ⟨hw, .inr h⟩
    · rintro (h | ⟨hw, ⟨rfl, rfl⟩ | h⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨hw, rfl, rfl⟩)
      · exact .inr ⟨hw, h⟩

theorem transposeG_size (g : Array (List Nat)) : (transposeG g).size = g.size := by
  simp only [transposeG]
  rw [(mem_fold_getD _ _ 0 0).2]
  simp

/-- The edges of the transpose are the reversed edges between vertices. -/
theorem adj_transposeG (g : Array (List Nat)) (w x : Nat) :
    Adj (transposeG g) w x ↔ w < g.size ∧ x < g.size ∧ Adj g x w := by
  simp only [Adj, transposeG]
  rw [(mem_fold_getD _ _ w x).1]
  have hrep : (Array.replicate g.size ([] : List Nat)).getD w [] = [] := by
    simp only [Array.getD]; split <;> simp
  rw [hrep]
  simp only [List.not_mem_nil, false_or, Array.size_replicate, List.mem_flatMap, List.mem_range,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨hw, v, hv, w', hw', rfl, rfl⟩
    exact ⟨hw, hv, hw'⟩
  · rintro ⟨hw, hx, h⟩
    exact ⟨hw, x, hx, w, h, rfl, rfl⟩

/-- A sum of lengths bounds each length. -/
theorem foldl_len_ge : ∀ (l : List (List Nat)) (a : Nat),
    a ≤ l.foldl (fun n es => n + es.length) a ∧
      ∀ x ∈ l, x.length ≤ l.foldl (fun n es => n + es.length) a
  | [], a => by simp
  | y :: l, a => by
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := foldl_len_ge l (a + y.length)
    refine ⟨by omega, ?_⟩
    rintro x (rfl | hx)
    · omega
    · exact h2 x hx

/-- The out-degree is at most the total number of edges. -/
theorem degree_le (g : Array (List Nat)) (v : Nat) :
    (g.getD v []).length ≤ g.foldl (fun n es => n + es.length) 0 := by
  rw [← Array.foldl_toList]
  simp only [Array.getD]
  split
  · exact (foldl_len_ge g.toList 0).2 _ (by simp)
  · simp

/-- `fuelOf g` is enough for a DFS of `g` from at most `g.size` roots. -/
theorem dfs_spec (g : Array (List Nat)) (roots : List Nat) (hr : roots.length ≤ g.size) :
    DL g roots [] (dfs g roots) (dfsList g (fuelOf g) roots []).2 := by
  apply fuel_ok (degree_le g)
  rw [unv_nil, fuelOf, Nat.mul_comm (g.size + 1), Nat.mul_succ]
  have := Nat.mul_le_mul_right g.size
    (show g.foldl (fun n es => n + es.length) 0 + 2 ≤ g.foldl (fun n es => n + es.length) 0 + g.size + 2
      by omega)
  omega

/-- Kosaraju on the concrete `scc`: its trees are strongly connected
components, and every vertex is in one of them. -/
theorem scc_spec (g : Array (List Nat)) (hg : ∀ a b, Adj g a b → b < g.size) :
    (∀ T ∈ scc g, Good g g.size T) ∧ (∀ x, x < g.size → ∃ T ∈ scc g, x ∈ post [T]) := by
  have hHs := transposeG_size g
  have hHadj := adj_transposeG g
  have hHlt : ∀ a b, Adj (transposeG g) a b → b < g.size := fun a b h => ((hHadj a b).1 h).2.1
  -- first pass, on the transpose
  have hd1 := dfs_spec (transposeG g) (List.range (transposeG g).size) (by simp)
  have hroots1 : ∀ l ∈ List.range (transposeG g).size, l < g.size := by
    intro l hl; rw [hHs] at hl; exact List.mem_range.1 hl
  have hpost : postOrd (transposeG g) = post (dfs (transposeG g) (List.range (transposeG g).size)) := rfl
  have hcount := hd1.count hHlt hroots1
  rw [unv_nil] at hcount
  -- second pass, on `g`
  have hR : (postOrd (transposeG g)).reverse.length ≤ g.size := by
    rw [List.length_reverse, hpost]; omega
  have hd2 := dfs_spec g _ hR
  have hcov : ∀ x, x < g.size → x ∈ (postOrd (transposeG g)).reverse := by
    intro x hx
    have := hd1.roots x (by rw [hHs]; exact List.mem_range.2 hx)
    rcases (hd1.mem x).1 this with h | h
    · rw [List.mem_reverse, hpost]; exact h
    · simp at h
  have hRlt : ∀ l ∈ (postOrd (transposeG g)).reverse, l < g.size := by
    intro l hl
    rw [List.mem_reverse, hpost] at hl
    exact hd1.lt hHlt hroots1 l hl
  have hkos := hd1.kosaraju [] (by simp) (by simp)
  refine ⟨?_, ?_⟩
  · exact hd2.second (n := g.size) hg
      (fun a b ha hab => (hHadj b a).2 ⟨hg a b hab, ha, hab⟩)
      (fun a b hab => ((hHadj a b).1 hab).2.2)
      (fun A r Z hP u hw => hkos A r Z (by rw [← hpost, ← hP, List.reverse_reverse]) u
        (hw.mono (fun x hx => .inr hx)))
      hcov [] rfl (by simp) (by simp) hRlt
  · intro x hx
    have := hd2.roots x (hcov x hx)
    rcases (hd2.mem x).1 this with h | h
    · exact (post_mem_iff _ x).1 h
    · simp at h

/-! ## From keys to vertices (`graphFromEdges`) -/

/-- `insertOnKey` inserts. -/
theorem insertOnKey_perm {α : Type} (x : α × String × List String) :
    ∀ l : List (α × String × List String), (insertOnKey x l).Perm (x :: l)
  | [] => by simp [insertOnKey]
  | y :: ys => by
    simp only [insertOnKey]
    split
    · exact ((insertOnKey_perm x ys).cons y).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

/-- Sorting by `insertOnKey` permutes. -/
theorem foldr_insertOnKey_perm {α : Type} :
    ∀ l : List (α × String × List String), (l.foldr insertOnKey []).Perm l
  | [] => by simp
  | x :: l => by
    simp only [List.foldr_cons]
    exact (insertOnKey_perm x _).trans ((foldr_insertOnKey_perm l).cons x)

/-- The vertex of a key is the index of the node with that key. -/
theorem findIdx_key {α : Type} {nodes : List (α × String × List String)}
    (hk : (nodes.map (·.2.1)).Nodup) (s : String) (j : Nat) :
    nodes.findIdx? (fun e => e.2.1 == s) = some j ↔ ∃ h : j < nodes.length, nodes[j].2.1 = s := by
  rw [List.findIdx?_eq_some_iff_getElem]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨h, hj, _⟩; exact ⟨h, hj⟩
  · rintro ⟨h, hj⟩
    refine ⟨h, hj, fun j' hj' heq => ?_⟩
    have := (hk.getElem_inj (i := j') (j := j) (hi := by simp; omega) (hj := by simpa using h)).1
      (by simp [heq, hj])
    omega

/-- Distinct indices have distinct keys. -/
theorem key_inj {α : Type} {nodes : List (α × String × List String)}
    (hk : (nodes.map (·.2.1)).Nodup) {i j : Nat} (hi : i < nodes.length) (hj : j < nodes.length)
    (h : nodes[i].2.1 = nodes[j].2.1) : i = j :=
  (hk.getElem_inj (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).1 (by simp [h])

theorem getD_toArray_map {β : Type} (l : List β) (f : β → List Nat) (i : Nat) :
    (l.map f).toArray.getD i [] = if h : i < l.length then f l[i] else [] := by
  simp only [Array.getD, List.size_toArray, List.length_map]
  split <;> simp

/-! ## The main theorem -/

-- An edge from name a to name b: some node named a lists b, and b is a node's name.
def Edge {α : Type} (xs : List α) (nm : α → String) (E : α → List String) (a b : String) : Prop :=
  b ∈ xs.map nm ∧ ∃ x ∈ xs, nm x = a ∧ b ∈ E x

-- The names that leftRecursiveRules of Peg.Grammar.Check keeps from the components.
def cyclicNames {α : Type} (nm : α → String) (E : α → List String) : HsSCC α → List String
  | .CyclicSCC ys => ys.map nm
  | .AcyclicSCC y => if HsList.elem (nm y) (E y) then [nm y] else []

/-- `stronglyConnComp` puts in cyclic components exactly the names on a cycle. -/
theorem stronglyConnComp_cyclic {α : Type} [Inhabited α] (xs : List α) (nm : α → String)
    (E : α → List String) (hnodup : (xs.map nm).Nodup) (k : String) :
    k ∈ (stronglyConnComp (xs.map fun x => (x, nm x, E x))).flatMap (cyclicNames nm E) ↔
      k ∈ xs.map nm ∧ Relation.TransGen (Edge xs nm E) k k := by
  unfold stronglyConnComp
  dsimp only
  have hperm := foldr_insertOnKey_perm (xs.map fun x => (x, nm x, E x))
  generalize List.foldr insertOnKey [] (xs.map fun x => (x, nm x, E x)) = nodes at hperm ⊢
  have hG := getD_toArray_map nodes
    (fun e => e.2.2.filterMap (fun k => nodes.findIdx? (fun e => e.2.1 == k)))
  have hGsize : (List.map (fun e => e.2.2.filterMap (fun k => nodes.findIdx? (fun e => e.2.1 == k)))
    nodes).toArray.size = nodes.length := by simp
  generalize (List.map (fun e => e.2.2.filterMap (fun k => nodes.findIdx? (fun e => e.2.1 == k)))
    nodes).toArray = G at hG hGsize ⊢
  -- facts on the nodes
  have hkeys : (nodes.map (·.2.1)).Nodup := by
    rw [(hperm.map _).nodup_iff, List.map_map]; exact hnodup
  have hform : ∀ e ∈ nodes, e.1 ∈ xs ∧ e = (e.1, nm e.1, E e.1) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 he)
    exact ⟨hx, rfl⟩
  have hnd : ∀ i (h : i < nodes.length), nodes.getD i default = nodes[i] := by
    intro i h; simp [List.getD_eq_getElem?_getD, h]
  have hmemx : ∀ x ∈ xs, ∃ i, ∃ h : i < nodes.length, nodes[i] = (x, nm x, E x) := by
    intro x hx
    have : (x, nm x, E x) ∈ nodes := hperm.mem_iff.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    obtain ⟨i, h, he⟩ := List.mem_iff_getElem.1 this
    exact ⟨i, h, he⟩
  -- names are the keys of vertices
  have hname : ∀ a, a ∈ xs.map nm ↔ ∃ i, ∃ h : i < nodes.length, nodes[i].2.1 = a := by
    intro a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨i, h, he⟩ := hmemx x hx
      exact ⟨i, h, by simp [he]⟩
    · rintro ⟨i, h, rfl⟩
      have := hform _ (List.getElem_mem h)
      rw [this.2]
      exact List.mem_map.2 ⟨_, this.1, rfl⟩
  -- the adjacency of G
  have hadj : ∀ i j, Adj G i j ↔ ∃ hi : i < nodes.length, ∃ hj : j < nodes.length,
      nodes[j].2.1 ∈ nodes[i].2.2 := by
    intro i j
    simp only [Adj, hG]
    constructor
    · intro h
      split at h
      · rename_i hi
        obtain ⟨s, hs, hsj⟩ := List.mem_filterMap.1 h
        obtain ⟨hj, rfl⟩ := (findIdx_key hkeys s j).1 hsj
        exact ⟨hi, hj, hs⟩
      · simp at h
    · rintro ⟨hi, hj, h⟩
      simp only [hi, ↓reduceDIte]
      exact List.mem_filterMap.2 ⟨_, h, (findIdx_key hkeys _ j).2 ⟨hj, rfl⟩⟩
  -- the same facts with `getD`, as `stronglyConnComp` reads the nodes
  have hkey : ∀ i, i < nodes.length → (nodes.getD i default).1 ∈ xs ∧
      nm (nodes.getD i default).1 = (nodes.getD i default).2.1 ∧
      E (nodes.getD i default).1 = (nodes.getD i default).2.2 := by
    intro i hi
    rw [hnd i hi]
    have := hform _ (List.getElem_mem hi)
    refine ⟨this.1, ?_, ?_⟩ <;> rw [this.2]
  have hadj' : ∀ i j, Adj G i j ↔ i < nodes.length ∧ j < nodes.length ∧
      (nodes.getD j default).2.1 ∈ (nodes.getD i default).2.2 := by
    intro i j
    rw [hadj]
    constructor
    · rintro ⟨hi, hj, h⟩; exact ⟨hi, hj, by rw [hnd i hi, hnd j hj]; exact h⟩
    · rintro ⟨hi, hj, h⟩; exact ⟨hi, hj, by rw [hnd i hi, hnd j hj] at h; exact h⟩
  have hname' : ∀ a, a ∈ xs.map nm ↔ ∃ i, i < nodes.length ∧ (nodes.getD i default).2.1 = a := by
    intro a
    rw [hname]
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rw [hnd i hi]; exact h⟩
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rw [hnd i hi] at h; exact h⟩
  have hinj : ∀ i j, i < nodes.length → j < nodes.length →
      (nodes.getD i default).2.1 = (nodes.getD j default).2.1 → i = j := by
    intro i j hi hj h
    rw [hnd i hi, hnd j hj] at h
    exact key_inj hkeys hi hj h
  -- an edge of `G` is an `Edge` between the names
  have hedge : ∀ i j, i < nodes.length → j < nodes.length →
      (Adj G i j ↔ Edge xs nm E (nodes.getD i default).2.1 (nodes.getD j default).2.1) := by
    intro i j hi hj
    rw [hadj']
    constructor
    · rintro ⟨_, _, h⟩
      obtain ⟨hx, hnm, hE⟩ := hkey i hi
      exact ⟨(hname' _).2 ⟨j, hj, rfl⟩, _, hx, hnm, by rw [hE]; exact h⟩
    · rintro ⟨_, x, hx, hxa, hb⟩
      obtain ⟨i', hi', he⟩ := hmemx x hx
      have hi'' : nodes.getD i' default = (x, nm x, E x) := by rw [hnd i' hi', he]
      have : i' = i := hinj i' i hi' hi (by rw [hi'', ← hxa])
      subst this
      exact ⟨hi, hj, by rw [hi'']; exact hb⟩
  have hGlt : ∀ a b, Adj G a b → b < G.size := by
    intro a b h; rw [hGsize]; exact ((hadj' a b).1 h).2.1
  -- cycles through names are cycles through vertices
  have hcyc : (k ∈ xs.map nm ∧ Relation.TransGen (Edge xs nm E) k k) ↔
      ∃ i, i < nodes.length ∧ (nodes.getD i default).2.1 = k ∧ Reach1 G i i := by
    constructor
    · rintro ⟨hk, ht⟩
      have key : ∀ a b, Relation.TransGen (Edge xs nm E) a b → ∀ i, i < nodes.length →
          (nodes.getD i default).2.1 = a →
          ∃ j, j < nodes.length ∧ (nodes.getD j default).2.1 = b ∧ Reach1 G i j := by
        intro a b hab
        induction hab with
        | single he =>
          intro i hi hia
          obtain ⟨j, hj, rfl⟩ := (hname' _).1 he.1
          exact ⟨j, hj, rfl, j, (hedge i j hi hj).2 (hia ▸ he), .refl _⟩
        | tail _ he ih =>
          intro i hi hia
          obtain ⟨j, hj, hjb, hr⟩ := ih i hi hia
          obtain ⟨l, hl, rfl⟩ := (hname' _).1 he.1
          exact ⟨l, hl, rfl, hr.trans_reach (.tail (.refl _) ((hedge j l hj hl).2 (hjb ▸ he)))⟩
      obtain ⟨i, hi, rfl⟩ := (hname' k).1 hk
      obtain ⟨j, hj, hji, hr⟩ := key _ _ ht i hi rfl
      have := hinj j i hj hi hji
      subst this
      exact ⟨j, hj, rfl, hr⟩
    · rintro ⟨i, hi, rfl, c, hic, hci⟩
      have back : ∀ a b, Reach G a b → a < nodes.length → b < nodes.length ∧
          (a = b ∨ Relation.TransGen (Edge xs nm E) (nodes.getD a default).2.1
            (nodes.getD b default).2.1) := by
        intro a b hab ha
        induction hab with
        | refl => exact ⟨ha, .inl rfl⟩
        | @tail b d _ hbd ih =>
          obtain ⟨hb, hab⟩ := ih
          have hd : d < nodes.length := ((hadj' b d).1 hbd).2.1
          have he := (hedge b d hb hd).1 hbd
          refine ⟨hd, .inr ?_⟩
          rcases hab with rfl | hab
          · exact .single he
          · exact .tail hab he
      have hc : c < nodes.length := ((hadj' i c).1 hic).2.1
      refine ⟨(hname' _).2 ⟨i, hi, rfl⟩, ?_⟩
      have he := (hedge i c hi hc).1 hic
      rcases (back c i hci hc).2 with rfl | ht
      · exact .single he
      · exact Relation.TransGen.trans (.single he) ht
  obtain ⟨hgood, hcover⟩ := scc_spec G hGlt
  rw [hGsize] at hgood hcover
  rw [hcyc]
  simp only [List.mem_flatMap, List.mem_map]
  have hpostT : ∀ T, postTree T [] = post [T] := by intro T; simp [post, postForest]
  have hsingle : ∀ r, post [.node r []] = [r] := by intro r; rw [post_single, post_nil]; rfl
  -- a self loop as `contains`, and as `HsList.elem` of the names
  have hloop : ∀ r, r < nodes.length → ((G.getD r []).contains r = true ↔ Adj G r r) := by
    intro r _; exact List.contains_iff_mem
  have helem : ∀ r, r < nodes.length →
      (HsList.elem (nm (nodes.getD r default).1) (E (nodes.getD r default).1) = true ↔ Adj G r r) := by
    intro r hr
    obtain ⟨_, hnm, hE⟩ := hkey r hr
    rw [hnm, hE, hadj', HsList.elem, List.any_eq_true]
    simp only [beq_iff_eq]
    constructor
    · rintro ⟨_, h, rfl⟩; exact ⟨hr, hr, h⟩
    · rintro ⟨_, _, h⟩; exact ⟨_, h, rfl⟩
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, hk⟩
    obtain ⟨r, cs, rfl, hlt, hA1, hA2, _⟩ := hgood T hT
    have hr : r < nodes.length := hlt r (by rw [post_single]; simp)
    cases cs with
    | nil =>
      by_cases hc : (G.getD r []).contains r = true
      · simp only [hc, ↓reduceIte, cyclicNames, List.map_cons, List.map_nil,
          List.mem_singleton] at hk
        exact ⟨r, hr, by rw [hk, (hkey r hr).2.1], r, (hloop r hr).1 hc, .refl _⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, cyclicNames] at hk
        split at hk
        · rename_i he
          exact absurd ((hloop r hr).2 ((helem r hr).1 he)) hc
        · simp at hk
    | cons c cs' =>
      simp only [cyclicNames, List.mem_map] at hk
      obtain ⟨y, hy, rfl⟩ := hk
      rcases (decTree_mem _ _ _ y).1 hy with ⟨u, hu, rfl⟩ | hy
      · rw [hpostT] at hu
        have hu' : u < nodes.length := hlt u hu
        refine ⟨u, hu', (hkey u hu').2.1.symm, ?_⟩
        -- the root is on a cycle through its first child
        obtain ⟨w, ds⟩ := c
        have hw : w ∈ post (Tree.node w ds :: cs') := by rw [post_cons]; simp
        have hrr : Reach1 G r r :=
          (hA1 w hw).trans_reach (hA2 w (by rw [post_single]; simp [hw]))
        have hru : Reach G r u := by
          rw [post_single] at hu
          rcases List.mem_append.1 hu with hu | hu
          · exact (hA1 u hu).reach
          · rw [List.mem_singleton.1 hu]; exact .refl _
        exact (hA2 u hu).reach1 (hrr.trans_reach hru)
      · simp at hy
  · rintro ⟨i, hi, rfl, hii⟩
    obtain ⟨T, hT, hiT⟩ := hcover i hi
    obtain ⟨r, cs, rfl, _, _, _, hC⟩ := hgood T hT
    refine ⟨_, ⟨_, hT, rfl⟩, ?_⟩
    cases cs with
    | nil =>
      rw [hsingle, List.mem_singleton] at hiT
      subst hiT
      obtain ⟨c, hic, hci⟩ := hii
      have hc := hC i (by rw [hsingle]; simp) c (Reach.head hic (.refl _)) hci
      rw [hsingle, List.mem_singleton] at hc
      subst hc
      have hc : (G.getD c []).contains c = true := (hloop c hi).2 hic
      simp only [hc, ↓reduceIte, cyclicNames, List.map_cons, List.map_nil, List.mem_singleton]
      exact (hkey c hi).2.1.symm
    | cons c cs' =>
      simp only [cyclicNames, List.mem_map]
      refine ⟨_, (decTree_mem _ _ _ _).2 (.inl ⟨i, by rw [hpostT]; exact hiT, rfl⟩), ?_⟩
      exact (hkey i hi).2.1
end HsGraphProof
