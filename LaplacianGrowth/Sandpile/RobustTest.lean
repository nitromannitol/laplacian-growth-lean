import LaplacianGrowth.Sandpile.Stabilization
import LaplacianGrowth.Sandpile.Parallel
import LaplacianGrowth.Graph.Eulerian

/-!
# A test for robustness (`l.lemma:robust-test`)

`chapter-sandpile.tex`, lines 1884-1916. Part (a), as in the book: `Γ` is `{v}` together with one directed path from `v` to
each vertex of `supp ξ`; for each vertex of `Γ` other than `v` one keeps an incoming edge on a shortest path from `v` in
`Γ` (`exists_rootedTree`: the parent `par y` of `y`, the depth `dep y`); the numbers `q(x)` are chosen from the leaves
toward the root (`RootedTree.q`), `n` is chosen from `q(v)`, and the vertices are toppled root first, `x` exactly `q(x)`
times (`RootedTree.exists_legal_ge`). Part (b) follows from (a) and the least action principle.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-! ### Toppling one vertex repeatedly -/

/-- Toppling `x` `k` times is legal as soon as `x` holds at least `k deg x` grains (the height bound of the book:
before the `(j+1)`st toppling the height is at least `deg x`). -/
theorem isLegal_replicate (x : G.NonSink) (k : ℕ) (σ : G.Sandpile) (h : (k : ℤ) * G.deg x ≤ σ x) :
    G.IsLegal σ (List.replicate k x) := by
  induction k generalizing σ with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, isLegal_cons]
    have hd : (0 : ℤ) ≤ G.deg x := by positivity
    have hk : (0 : ℤ) ≤ k := by positivity
    have hadj : (0 : ℤ) ≤ G.adj x x := by positivity
    refine ⟨?_, ih _ ?_⟩
    · show (G.deg x : ℤ) ≤ σ x
      push_cast at h
      nlinarith
    · rw [topple_apply]
      simp only [if_true]
      push_cast at h
      linarith

/-! ### The tree -/

/-- A finite directed tree rooted at `v` inside the non-sink vertices: every vertex of `verts` other than `v` has a parent
in `verts`, joined to it by an edge, one step closer to `v` (`dep`). -/
structure RootedTree (v : G.NonSink) where
  verts : Finset G.NonSink
  par : G.NonSink → G.NonSink
  dep : G.NonSink → ℕ
  root_mem : v ∈ verts
  par_mem : ∀ y ∈ verts, y ≠ v → par y ∈ verts
  par_adj : ∀ y ∈ verts, y ≠ v → 1 ≤ G.adj (par y).1 y.1
  dep_par : ∀ y ∈ verts, y ≠ v → dep (par y) + 1 = dep y

/-- Walks from `v` inside the finite set `Γ`, counted by length. -/
inductive Reach (Γ : Finset G.NonSink) (v : G.NonSink) : ℕ → G.NonSink → Prop
  | base : Reach Γ v 0 v
  | step {k : ℕ} {x y : G.NonSink} : Reach Γ v k x → y ∈ Γ → 1 ≤ G.adj x.1 y.1 → Reach Γ v (k + 1) y

theorem Reach.mem {Γ : Finset G.NonSink} {v : G.NonSink} (hv : v ∈ Γ) {k : ℕ} {x : G.NonSink}
    (h : Reach G Γ v k x) : x ∈ Γ := by
  cases h with
  | base => exact hv
  | step _ hy _ => exact hy

/-- A path in a relation: `b` is reached from `a` along a chain. -/
theorem exists_chain_of_reflTransGen {α : Type*} {R : α → α → Prop} {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ l : List α, List.IsChain R (a :: l) ∧ b ∈ a :: l := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, by simp⟩
  | head hab _ ih =>
    obtain ⟨l, hl, hb⟩ := ih
    exact ⟨_ :: l, List.isChain_cons_cons.2 ⟨hab, hl⟩, by simp only [List.mem_cons] at hb ⊢; tauto⟩

theorem reflTransGen_nonSink {v : G.NonSink} :
    ∀ c, G.Reaches v.1 c → ∀ hc : G.deg c ≠ 0,
      Relation.ReflTransGen (fun a b : G.NonSink => 1 ≤ G.adj a.1 b.1) v ⟨c, hc⟩ := by
  intro c h
  induction h with
  | refl => intro hc; exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    intro hc
    have hbne : G.deg b ≠ 0 := by
      obtain ⟨i, _⟩ := hbc
      exact (Nat.pos_of_ne_zero (fun h0 => by have := i.2; omega)).ne'
    refine Relation.ReflTransGen.tail (ih hbne) ?_
    obtain ⟨i, hi⟩ := hbc
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

/-- The tree of the book: `Γ` is `{v}` and one directed path from `v` to each vertex of `F`; each other vertex of `Γ`
keeps an incoming edge on a shortest path from `v` in `Γ`. -/
theorem exists_rootedTree (hconn : G.IsStronglyConnected) (v : G.NonSink) (F : Finset G.NonSink) :
    ∃ T : RootedTree G v, F ⊆ T.verts := by
  classical
  have hpath : ∀ w : G.NonSink, ∃ l : List G.NonSink,
      List.IsChain (fun a b : G.NonSink => 1 ≤ G.adj a.1 b.1) (v :: l) ∧ w ∈ v :: l := fun w =>
    exists_chain_of_reflTransGen (reflTransGen_nonSink G w.1 (hconn v.1 w.1) w.2)
  choose P hP using hpath
  let Γ : Finset G.NonSink := insert v (F.biUnion fun w => (P w).toFinset)
  have hvΓ : v ∈ Γ := Finset.mem_insert_self _ _
  have hFΓ : F ⊆ Γ := by
    intro w hw
    have := (hP w).2
    rcases List.mem_cons.1 this with h | h
    · rw [h]; exact hvΓ
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨w, hw, List.mem_toFinset.2 h⟩)
  -- along a chain inside `Γ` every vertex is reached by a walk inside `Γ`
  have hchain : ∀ (l : List G.NonSink) (a : G.NonSink) (k : ℕ),
      List.IsChain (fun a b : G.NonSink => 1 ≤ G.adj a.1 b.1) (a :: l) → Reach G Γ v k a →
        (∀ y ∈ l, y ∈ Γ) → ∀ y ∈ l, ∃ k, Reach G Γ v k y := by
    intro l
    induction l with
    | nil => intro a k _ _ _ y hy; simp at hy
    | cons b l ih =>
      intro a k hc hk hΓ y hy
      rw [List.isChain_cons_cons] at hc
      have hb : Reach G Γ v (k + 1) b := Reach.step hk (hΓ b (by simp)) hc.1
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨_, hb⟩
      · exact ih b (k + 1) hc.2 hb (fun z hz => hΓ z (by simp [hz])) y hy
  have hreach : ∀ y ∈ Γ, ∃ k, Reach G Γ v k y := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨0, Reach.base⟩
    · obtain ⟨w, hw, hyw⟩ := Finset.mem_biUnion.1 hy
      have hyP : y ∈ P w := List.mem_toFinset.1 hyw
      refine hchain (P w) v 0 (hP w).1 Reach.base (fun z hz => ?_) y hyP
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨w, hw, List.mem_toFinset.2 hz⟩)
  -- depth: the length of a shortest walk inside `Γ`
  let dep : G.NonSink → ℕ := fun y => if h : ∃ k, Reach G Γ v k y then Nat.find h else 0
  have hdep : ∀ y ∈ Γ, Reach G Γ v (dep y) y := by
    intro y hy
    have h := hreach y hy
    simp only [dep, dif_pos h]
    exact Nat.find_spec h
  have hdepmin : ∀ y k, Reach G Γ v k y → dep y ≤ k := by
    intro y k hk
    have h : ∃ k, Reach G Γ v k y := ⟨k, hk⟩
    simp only [dep, dif_pos h]
    exact Nat.find_min' h hk
  -- the parent: the previous vertex of a shortest walk
  have hparex : ∀ y ∈ Γ, y ≠ v → ∃ x, Reach G Γ v (dep y - 1) x ∧ 1 ≤ G.adj x.1 y.1 ∧ dep y ≠ 0 := by
    intro y hy hyv
    have h := hdep y hy
    generalize hm : dep y = m at h ⊢
    cases h with
    | base => exact absurd rfl hyv
    | step hx _ hadj => exact ⟨_, by simpa using hx, hadj, by omega⟩
  let par : G.NonSink → G.NonSink := fun y =>
    if h : y ∈ Γ ∧ y ≠ v then (hparex y h.1 h.2).choose else v
  have hpar : ∀ y ∈ Γ, y ≠ v →
      Reach G Γ v (dep y - 1) (par y) ∧ 1 ≤ G.adj (par y).1 y.1 ∧ dep y ≠ 0 := by
    intro y hy hyv
    simp only [par, dif_pos (And.intro hy hyv)]
    exact (hparex y hy hyv).choose_spec
  refine ⟨⟨Γ, par, dep, hvΓ, ?_, ?_, ?_⟩, hFΓ⟩
  · intro y hy hyv
    exact Reach.mem G hvΓ (hpar y hy hyv).1
  · intro y hy hyv
    exact (hpar y hy hyv).2.1
  · intro y hy hyv
    obtain ⟨h1, h2, h3⟩ := hpar y hy hyv
    have hp : par y ∈ Γ := Reach.mem G hvΓ h1
    have a1 := hdepmin _ _ h1
    have a2 := hdepmin y (dep (par y) + 1) (Reach.step (hdep _ hp) hy h2)
    omega

/-! ### The numbers `q` and the toppling sequence -/

/-- The amount `max {ξ(y), -η(y)}` that the parent of `y` must supply. -/
def demand (η ξ : G.Sandpile) (y : G.NonSink) : ℕ := (max (ξ y) (-η y)).toNat

omit [DecidableEq V] in
theorem le_demand_left (η ξ : G.Sandpile) (y : G.NonSink) : ξ y ≤ demand G η ξ y :=
  (le_max_left _ _).trans (Int.self_le_toNat _)

omit [DecidableEq V] in
theorem le_demand_right (η ξ : G.Sandpile) (y : G.NonSink) : -η y ≤ demand G η ξ y :=
  (le_max_right _ _).trans (Int.self_le_toNat _)

namespace RootedTree

variable {G} {v : G.NonSink} (T : RootedTree G v)

/-- The children of `x` in the tree. -/
def children (x : G.NonSink) : Finset G.NonSink := T.verts.filter fun y => y ≠ v ∧ T.par y = x

/-- The numbers `q`, from the leaves toward the root, with `fuel` levels left: `q = 0` at a leaf, and
`q(x) = ∑_{y child of x} (deg y · q(y) + max {ξ(y), -η(y)})`, so that `q(x) ≥ deg y · q(y) + max {ξ(y), -η(y)}` for
every child `y`. -/
def qf (η ξ : G.Sandpile) : ℕ → G.NonSink → ℕ
  | 0, _ => 0
  | m + 1, x => ∑ y ∈ T.children x, (G.deg y.1 * qf η ξ m y + demand G η ξ y)

/-- `q(x)`: the recursion started at the largest depth of the tree. -/
def q (η ξ : G.Sandpile) (x : G.NonSink) : ℕ := T.qf η ξ (T.verts.sup T.dep - T.dep x) x

/-- `q(par y) ≥ deg y · q(y) + max {ξ(y), -η(y)}`. -/
theorem q_le (η ξ : G.Sandpile) {y : G.NonSink} (hy : y ∈ T.verts) (hyv : y ≠ v) :
    G.deg y.1 * T.q η ξ y + demand G η ξ y ≤ T.q η ξ (T.par y) := by
  have h1 : T.dep y ≤ T.verts.sup T.dep := Finset.le_sup (f := T.dep) hy
  have h2 := T.dep_par y hy hyv
  have h3 : T.verts.sup T.dep - T.dep (T.par y) = (T.verts.sup T.dep - T.dep y) + 1 := by omega
  have hmem : y ∈ T.children (T.par y) := Finset.mem_filter.2 ⟨hy, hyv, rfl⟩
  unfold q
  rw [h3, qf]
  exact Finset.single_le_sum
    (f := fun y₁ => G.deg y₁.1 * T.qf η ξ (T.verts.sup T.dep - T.dep y) y₁ + demand G η ξ y₁)
    (fun _ _ => Nat.zero_le _) hmem

/-- The toppling sequence: each vertex `x` of a list, `q x` times in a row. -/
def seq (q : G.NonSink → ℕ) (ys : List G.NonSink) : List G.NonSink := ys.flatMap fun y => List.replicate (q y) y

theorem count_seq (q : G.NonSink → ℕ) : ∀ ys : List G.NonSink, ys.Nodup → ∀ x,
    (seq q ys).count x = if x ∈ ys then q x else 0 := by
  intro ys
  induction ys with
  | nil => intro _ x; simp [seq]
  | cons y ys ih =>
    intro hnd x
    have hnd' := List.nodup_cons.1 hnd
    have := ih hnd'.2 x
    simp only [seq, List.flatMap_cons, List.count_append, List.count_replicate] at this ⊢
    by_cases hxy : x = y
    · subst hxy
      simp [hnd'.1] at this ⊢
      exact this
    · have hyx : ¬ y.1 = x.1 := fun h => hxy (Subtype.ext h).symm
      simp [hxy, hyx, this]

omit [DecidableEq V] in
theorem mem_seq (q : G.NonSink → ℕ) (ys : List G.NonSink) {w : G.NonSink} (h : w ∈ seq q ys) : w ∈ ys := by
  simp only [seq, List.mem_flatMap, List.mem_replicate] at h
  obtain ⟨y, hy, _, rfl⟩ := h
  exact hy

/-- Root first: the parent of every vertex other than `v` comes earlier. -/
def Ordered (ys : List G.NonSink) : Prop := ∀ pre x post, ys = pre ++ x :: post → x ≠ v → T.par x ∈ pre

/-- Legality of the toppling sequence: each vertex `x` topples `q x` times once its parent has toppled `q (par x)`
times (the height bound of the book). -/
theorem legal_seq (η ξ : G.Sandpile) (n : ℕ) (hn : G.deg v.1 * T.q η ξ v + demand G η ξ v ≤ n) :
    ∀ ys : List G.NonSink, ys.Nodup → (∀ y ∈ ys, y ∈ T.verts) → T.Ordered ys →
      G.IsLegal (η + Pi.single v (n : ℤ)) (seq (T.q η ξ) ys) := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil => intro _ _ _; simp [seq]
  | append_singleton ys x ih =>
    intro hnd hmem hord
    have hnd' := List.nodup_append.1 hnd
    have hxys : x ∉ ys := fun h => hnd'.2.2 x h x (by simp) rfl
    have hord' : T.Ordered ys := fun pre y post h hy => hord pre y (post ++ [x]) (by simp [h]) hy
    have hmem' : ∀ y ∈ ys, y ∈ T.verts := fun y hy => hmem y (by simp [hy])
    have hl := ih hnd'.1 hmem' hord'
    have hx : x ∈ T.verts := hmem x (by simp)
    rw [seq, List.flatMap_append, List.flatMap_singleton, ← seq, isLegal_append]
    refine ⟨hl, isLegal_replicate G x _ _ ?_⟩
    rw [toppleList_apply G _ (seq (T.q η ξ) ys) T.verts (fun w hw => hmem' w (mem_seq _ _ hw)) x]
    have hc : ∀ w, (seq (T.q η ξ) ys).count w = if w ∈ ys then T.q η ξ w else 0 := count_seq _ ys hnd'.1
    rw [hc x, if_neg hxys]
    have hnn : (0 : ℤ) ≤ ∑ w ∈ T.verts, ((seq (T.q η ξ) ys).count w : ℤ) * G.adj w x := by
      apply Finset.sum_nonneg
      intro w _
      positivity
    by_cases hxv : x = v
    · subst hxv
      have hd := le_demand_right G η ξ x
      simp only [Pi.add_apply, Pi.single_eq_same]
      push_cast at hn ⊢
      nlinarith
    · have hp : T.par x ∈ ys := by
        have := hord ys x [] rfl hxv
        exact this
      have hpv : T.par x ∈ T.verts := T.par_mem x hx hxv
      have hsum : ((seq (T.q η ξ) ys).count (T.par x) : ℤ) * G.adj (T.par x) x ≤
          ∑ w ∈ T.verts, ((seq (T.q η ξ) ys).count w : ℤ) * G.adj w x :=
        Finset.single_le_sum (f := fun w => ((seq (T.q η ξ) ys).count w : ℤ) * G.adj w x)
          (fun w _ => by positivity) hpv
      rw [hc (T.par x), if_pos hp] at hsum
      have hadj : (1 : ℤ) ≤ G.adj (T.par x).1 x.1 := by exact_mod_cast T.par_adj x hx hxv
      have hq : (0 : ℤ) ≤ T.q η ξ (T.par x) := by positivity
      have hle := T.q_le η ξ hx hxv
      have hd := le_demand_right G η ξ x
      have hle' : (G.deg x.1 : ℤ) * T.q η ξ x + demand G η ξ x ≤ T.q η ξ (T.par x) := by exact_mod_cast hle
      simp only [Pi.add_apply, Pi.single_eq_of_ne hxv, add_zero]
      push_cast
      nlinarith

/-- Part (a) for the tree: topple the vertices root first (a list sorted by depth), each `q x` times. -/
theorem exists_legal_ge (η ξ : G.Sandpile) (hsupp : ∀ w, w ∉ T.verts → ξ w = 0) :
    ∃ n : ℕ, ∃ l : List G.NonSink, G.IsLegal (η + Pi.single v (n : ℤ)) l ∧
      η + ξ ≤ G.toppleList (η + Pi.single v (n : ℤ)) l := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, G.deg v.1 * T.q η ξ v + demand G η ξ v ≤ n := ⟨_, le_rfl⟩
  -- the vertices of the tree, sorted by depth
  let ys : List G.NonSink := T.verts.toList.mergeSort (fun a b => decide (T.dep a ≤ T.dep b))
  have hperm : ys.Perm T.verts.toList := List.mergeSort_perm _ _
  have hnd : ys.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hmemys : ∀ y, y ∈ ys ↔ y ∈ T.verts := fun y => by rw [hperm.mem_iff, Finset.mem_toList]
  have hsort : List.Pairwise (fun a b => T.dep a ≤ T.dep b) ys := by
    have := List.pairwise_mergeSort (le := fun a b => decide (T.dep a ≤ T.dep b))
      (by intro a b c h1 h2; simp at h1 h2 ⊢; omega) (by intro a b; simp; omega) T.verts.toList
    exact this.imp (fun h => by simpa using h)
  have hord : T.Ordered ys := by
    intro pre x post h hxv
    have hx : x ∈ T.verts := (hmemys x).1 (by rw [h]; simp)
    have hp : T.par x ∈ ys := (hmemys _).2 (T.par_mem x hx hxv)
    have hd := T.dep_par x hx hxv
    rw [h] at hp hsort
    rcases List.mem_append.1 hp with hp | hp
    · exact hp
    · rcases List.mem_cons.1 hp with hp | hp
      · rw [hp] at hd; omega
      · have := (List.pairwise_append.1 hsort).2.1
        have h2 := List.pairwise_cons.1 (List.pairwise_append.1 hsort).2.1
        have := h2.1 _ hp
        omega
  have hlegal := T.legal_seq η ξ n hn ys hnd (fun y hy => (hmemys y).1 hy) hord
  refine ⟨n, seq (T.q η ξ) ys, hlegal, ?_⟩
  have hc : ∀ w, (seq (T.q η ξ) ys).count w = if w ∈ T.verts then T.q η ξ w else 0 := by
    intro w
    rw [count_seq _ ys hnd]
    simp only [hmemys]
  intro z
  rw [toppleList_apply G _ (seq (T.q η ξ) ys) T.verts (fun w hw => (hmemys w).1 (mem_seq _ _ hw)) z, hc z]
  have hnn : (0 : ℤ) ≤ ∑ w ∈ T.verts, ((seq (T.q η ξ) ys).count w : ℤ) * G.adj w z := by
    apply Finset.sum_nonneg
    intro w _
    positivity
  simp only [Pi.add_apply]
  by_cases hz : z ∈ T.verts
  · rw [if_pos hz]
    by_cases hzv : z = v
    · subst hzv
      simp only [Pi.single_eq_same]
      have h1 := le_demand_left G η ξ z
      nlinarith
    · have hp := T.par_mem z hz hzv
      have hsum : ((seq (T.q η ξ) ys).count (T.par z) : ℤ) * G.adj (T.par z) z ≤
          ∑ w ∈ T.verts, ((seq (T.q η ξ) ys).count w : ℤ) * G.adj w z :=
        Finset.single_le_sum (f := fun w => ((seq (T.q η ξ) ys).count w : ℤ) * G.adj w z)
          (fun w _ => by positivity) hp
      rw [hc (T.par z), if_pos hp] at hsum
      have hadj : (1 : ℤ) ≤ G.adj (T.par z).1 z.1 := by exact_mod_cast T.par_adj z hz hzv
      have hq : (0 : ℤ) ≤ T.q η ξ (T.par z) := by positivity
      have hle := T.q_le η ξ hz hzv
      have hd := le_demand_left G η ξ z
      have hle' : (G.deg z.1 : ℤ) * T.q η ξ z + demand G η ξ z ≤ T.q η ξ (T.par z) := by exact_mod_cast hle
      simp only [Pi.single_eq_of_ne hzv, add_zero]
      nlinarith
  · rw [if_neg hz]
    have hzv : z ≠ v := fun h => hz (h ▸ T.root_mem)
    simp only [Pi.single_eq_of_ne hzv, add_zero, hsupp z hz, Nat.cast_zero, zero_mul]
    linarith

end RootedTree

/-- Part (a) of `l.lemma:robust-test`. -/
theorem exists_legal_ge_add_single (hconn : G.IsStronglyConnected) (v : G.NonSink) (η ξ : G.Sandpile) (_hξ : 0 ≤ ξ)
    (hfin : (Function.support ξ).Finite) :
    ∃ n : ℕ, ∃ l : List G.NonSink, G.IsLegal (η + Pi.single v (n : ℤ)) l ∧
      η + ξ ≤ G.toppleList (η + Pi.single v (n : ℤ)) l := by
  obtain ⟨T, hsub⟩ := exists_rootedTree G hconn v hfin.toFinset
  exact T.exists_legal_ge η ξ (fun w hw => by
    by_contra h
    exact hw (hsub (by simpa using h)))

/-! ### Part (b) -/

/-- Sequences with the same counts end at the same sandpile. -/
theorem toppleList_eq_of_perm (σ : G.Sandpile) {l₁ l₂ : List G.NonSink} (h : l₁.Perm l₂) :
    G.toppleList σ l₁ = G.toppleList σ l₂ := by
  funext w
  rw [toppleList_apply G σ l₁ (l₁ ++ l₂).toFinset (fun x hx => by simp [hx]) w,
    toppleList_apply G σ l₂ (l₁ ++ l₂).toFinset (fun x hx => by simp [hx]) w]
  simp only [h.count_eq]

/-- Part (b) of `l.lemma:robust-test`: robust iff `η + n δ_v` stabilizes for every `n`. -/
theorem isRobust_iff_stabilizes_add_single (hconn : G.IsStronglyConnected) (v : G.NonSink) (η : G.Sandpile) :
    G.IsRobust η ↔ ∀ n : ℕ, G.Stabilizes (η + Pi.single v (n : ℤ)) := by
  constructor
  · intro h n
    refine h _ ?_ ?_
    · intro w
      by_cases hw : w = v
      · subst hw; simp
      · simp [Pi.single_eq_of_ne hw]
    · exact (Set.finite_singleton v).subset (fun w hw => by
        by_contra hne
        exact hw (by simp [Pi.single_eq_of_ne hne]))
  · intro h ξ hξ hfin
    obtain ⟨n, l, hl, hβ⟩ := exists_legal_ge_add_single G hconn v η ξ hξ hfin
    obtain ⟨L, hL, hst⟩ := h n
    have hcount := G.count_le_of_isStable_of_isLegal _ L l hst hl
    have hperm : (l ++ L.diff l).Perm L :=
      List.subperm_append_diff_self_of_count_le (fun x _ => hcount x)
    have hstab : G.IsStable (G.toppleList (G.toppleList (η + Pi.single v (n : ℤ)) l) (L.diff l)) := by
      rw [← toppleList_append, toppleList_eq_of_perm G _ hperm]
      exact hst
    exact stabilizes_of_le G _ _ hβ (stabilizes_of_isStable_toppleList G _ _ hstab)

end LaplacianGrowth.Digraph
