import LaplacianGrowth.Graph.ForestToward
import LaplacianGrowth.Rotor.ReflectingBoundary
import LaplacianGrowth.Rotor.Routing

/-!
# A rotor mechanism and initial rotors for `p.circuitconverse` (Step 1)

`chapter-rotor-basic.tex`, lines 1119-1131: choose the cyclic order at each `y ∈ ∂S_n` so that the edges into `S_n` come
first, with the initial rotor just before them (so `S_n` has a reflecting boundary; the boundaries are pairwise disjoint),
and choose the rotors on `S_1 ∖ {o}` as a forest toward `o` and on `S_{n+1} ∖ (S_n ∪ ∂S_n)` as a forest toward
`S_n ∪ ∂S_n`, inside the connected sets `S_1` and `S_{n+1}`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Renumber the out-edges of each vertex `v` by a permutation `π v` of `Fin (G.deg v)`. -/
def cvSetup_reindex (π : (v : V) → Equiv.Perm (Fin (G.deg v))) : Digraph V where
  deg := G.deg
  head v i := G.head v (π v i)

omit [DecidableEq V] in
theorem cvSetup_reindex_adj (π : (v : V) → Equiv.Perm (Fin (G.deg v))) (v w : V) :
    (cvSetup_reindex G π).Adj v w ↔ G.Adj v w := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨π v i, hi⟩
  · rintro ⟨j, hj⟩
    refine ⟨(π v).symm j, ?_⟩
    show G.head v (π v ((π v).symm j)) = w
    rw [Equiv.apply_symm_apply]
    exact hj

omit [DecidableEq V] in
theorem cvSetup_reindex_isSimple (hs : G.IsSimple) (π : (v : V) → Equiv.Perm (Fin (G.deg v))) :
    (cvSetup_reindex G π).IsSimple :=
  ⟨fun v i => hs.1 v (π v i), fun v => (hs.2 v).comp (π v).injective⟩

omit [DecidableEq V] in
theorem cvSetup_reindex_outerBoundary (π : (v : V) → Equiv.Perm (Fin (G.deg v))) (S : Set V) :
    (cvSetup_reindex G π).outerBoundary S = G.outerBoundary S := by
  ext y
  simp only [outerBoundary, Set.mem_setOf_eq, cvSetup_reindex_adj]

omit [DecidableEq V] in
theorem cvSetup_rotorNext_apply (H : Digraph V) (ρ : H.RotorConfig (∅ : Set V)) (u : V) :
    H.rotorNext ρ u = H.head u (ρ ⟨u, by simp⟩) := by
  simp [rotorNext]

open Classical in
/-- The index of an out-edge of `v` with head `w`, if there is one (otherwise `0`). -/
noncomputable def cvSetup_idx (H : Digraph V) (v w : V) (hv : 0 < H.deg v) : Fin (H.deg v) :=
  if h : ∃ i, H.head v i = w then h.choose else ⟨0, hv⟩

theorem cvSetup_idx_spec (H : Digraph V) (v w : V) (hv : 0 < H.deg v) (h : ∃ i, H.head v i = w) :
    H.head v (cvSetup_idx H v w hv) = w := by
  unfold cvSetup_idx
  rw [dif_pos h]
  exact h.choose_spec

/-- Advancing the last index `d - 1` by `j` steps (`1 ≤ j ≤ d`) gives index `j - 1`. -/
theorem cvSetup_iter_last (d : ℕ) (hd : 0 < d) (r : Fin d) (hr : (r : ℕ) + 1 = d) (j : ℕ) (hj1 : 1 ≤ j)
    (hjd : j ≤ d) : (((finRotate d)^[j] r : Fin d) : ℕ) = j - 1 := by
  haveI : NeZero d := ⟨hd.ne'⟩
  rw [finRotate_iterate_eq, Fin.val_add, Fin.val_natCast]
  have hr' : (r : ℕ) = d - 1 := by omega
  rw [hr']
  rcases Nat.lt_or_ge j d with h | h
  · have e : d - 1 + j % d = (j - 1) + d := by
      rw [Nat.mod_eq_of_lt h]
      omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (show j - 1 < d by omega)]
  · have hjd' : j = d := by omega
    rw [hjd', Nat.mod_self, add_zero, Nat.mod_eq_of_lt (show d - 1 < d by omega)]

/-- Following `g` from `x` until it first enters `T`, `f` agrees with `g` on the way, if `f = g` off `T` on `R`. -/
theorem cvSetup_track {X : Type*} (f g : X → X) (R T : Set X) (hfg : ∀ y ∈ R, y ∉ T → f y = g y) (x : X)
    (k : ℕ) (hk : g^[k] x ∈ T) (hR : ∀ j ≤ k, g^[j] x ∈ R) :
    ∃ k', g^[k'] x ∈ T ∧ (∀ j ≤ k', f^[j] x = g^[j] x) ∧ ∀ j ≤ k', g^[j] x ∈ R := by
  classical
  have hex : ∃ k, g^[k] x ∈ T := ⟨k, hk⟩
  have hRk : ∀ j ≤ Nat.find hex, g^[j] x ∈ R := fun j hj => hR j (hj.trans (Nat.find_min' hex hk))
  have hnot : ∀ j < Nat.find hex, g^[j] x ∉ T := fun j hj => Nat.find_min hex hj
  have heq : ∀ j ≤ Nat.find hex, f^[j] x = g^[j] x := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      exact hfg _ (hRk j (by omega)) (hnot j (by omega))
  exact ⟨Nat.find hex, Nat.find_spec hex, heq, hRk⟩

omit [DecidableEq V] in
theorem cvSetup_mono (S : ℕ → Set V) (hgrow : ∀ n, 1 ≤ n → S n ∪ G.outerBoundary (S n) ⊆ S (n + 1)) :
    ∀ m, 1 ≤ m → ∀ n, m ≤ n → S m ⊆ S n := by
  intro m hm n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact subset_rfl
  | succ k hk ih => exact ih.trans fun x hx => hgrow k (by omega) (Set.mem_union_left _ hx)

omit [DecidableEq V] in
/-- The outer boundaries `∂S_n` are pairwise disjoint (book lines 1124-1126). -/
theorem outerBoundary_disjoint (S : ℕ → Set V) (hgrow : ∀ n, 1 ≤ n → S n ∪ G.outerBoundary (S n) ⊆ S (n + 1))
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : Disjoint (G.outerBoundary (S m)) (G.outerBoundary (S n)) := by
  refine Set.disjoint_left.2 fun y hy1 hy2 => ?_
  exact hy2.1 (cvSetup_mono G S hgrow (m + 1) (by omega) n (by omega) (hgrow m hm (Set.mem_union_right _ hy1)))

omit [DecidableEq V] in
/-- Step 1 of `p.circuitconverse`, `chapter-rotor-basic.tex` lines 1127-1129 ("At each $y\in\partial S_n$, choose the
cyclic order so that the edges from $y$ into $S_n$ are consecutive"): one renumbering `π y` of the out-edges of each
vertex, listing the edges into `S_n` first at each `y ∈ ∂S_n`. It is well defined because the boundaries `∂S_n` are
pairwise disjoint (lines 1124-1126, `outerBoundary_disjoint`). -/
theorem cvSetup_exists_order (S : ℕ → Set V) (hgrow : ∀ n, 1 ≤ n → S n ∪ G.outerBoundary (S n) ⊆ S (n + 1)) :
    ∃ (π : (v : V) → Equiv.Perm (Fin (G.deg v))) (K : ℕ → V → ℕ), ∀ n, 1 ≤ n → ∀ y ∈ G.outerBoundary (S n),
      ∀ i : Fin (G.deg y), G.head y (π y i) ∈ S n ↔ (i : ℕ) < K n y := by
  classical
  -- one permutation per layer `n` and vertex, listing the out-edges into `S n` first
  have hpermEx : ∀ n (v : V), ∃ π : Equiv.Perm (Fin (G.deg v)), ∃ K : ℕ,
      ∀ i : Fin (G.deg v), G.head v (π i) ∈ S n ↔ (i : ℕ) < K := by
    intro n v
    obtain ⟨π, hπ⟩ := exists_perm_fin_prop_first (G.deg v) (fun j => G.head v j ∈ S n)
    exact ⟨π, _, hπ⟩
  choose σ K hσ using hpermEx
  -- the layer of `y ∈ ∂S n` is unique, so the permutation at `y` is that of `S n`
  obtain ⟨π, hπ⟩ : ∃ π : (v : V) → Equiv.Perm (Fin (G.deg v)),
      ∀ n, 1 ≤ n → ∀ y ∈ G.outerBoundary (S n), π y = σ n y := by
    refine ⟨fun v => if hb : ∃ n, 1 ≤ n ∧ v ∈ G.outerBoundary (S n) then σ (Classical.choose hb) v else 1, ?_⟩
    intro n hn y hy
    have hb : ∃ n, 1 ≤ n ∧ y ∈ G.outerBoundary (S n) := ⟨n, hn, hy⟩
    have hch : Classical.choose hb = n := by
      obtain ⟨hm1, hym⟩ := Classical.choose_spec hb
      rcases lt_trichotomy (Classical.choose hb) n with h | h | h
      · exact absurd hy (Set.disjoint_left.1 (G.outerBoundary_disjoint S hgrow hm1 h) hym)
      · exact h
      · exact absurd hym (Set.disjoint_left.1 (G.outerBoundary_disjoint S hgrow hn h) hy)
    try dsimp only
    rw [dif_pos hb, hch]
  exact ⟨π, K, fun n hn y hy i => by rw [hπ n hn y hy]; exact hσ n y i⟩

/-- Step 1 of `p.circuitconverse`, `chapter-rotor-basic.tex` lines 1128-1131 ("let the initial rotor at $y$ be the edge
just before them. We then define the initial rotors so that the rotors on $S_1\setminus\{o\}$ form a directed forest
pointing toward $o$ and, for all $n\geq1$, the rotors on $S_{n+1}\setminus(S_n\cup\partial S_n)$ form a directed forest
pointing toward $S_n\cup\partial S_n$ [...] Choose all remaining rotors [...] arbitrarily"): the initial rotors, as
indices of the renumbered out-edges, given the parents `par₁`, `parL n` of the two forests. -/
theorem cvSetup_exists_rotors (S : ℕ → Set V) (hgrow : ∀ n, 1 ≤ n → S n ∪ G.outerBoundary (S n) ⊆ S (n + 1)) (o : V)
    (π : (v : V) → Equiv.Perm (Fin (G.deg v))) (hpos : ∀ v, 0 < G.deg v) (par₁ : V → V)
    (hpar₁ : ∀ y ∈ S 1, y ≠ o → G.Adj y (par₁ y)) (parL : ℕ → V → V)
    (hparL : ∀ n, 1 ≤ n → ∀ y ∈ S (n + 1), y ∉ S n ∪ G.outerBoundary (S n) → G.Adj y (parL n y)) :
    ∃ ρ0 : (v : V) → Fin (G.deg v),
      (∀ n, 1 ≤ n → ∀ y ∈ G.outerBoundary (S n), (ρ0 y : ℕ) + 1 = G.deg y) ∧
      (∀ y ∈ S 1, y ≠ o → (cvSetup_reindex G π).head y (ρ0 y) = par₁ y) ∧
      ∀ n, 1 ≤ n → ∀ y ∈ S (n + 1), y ∉ S n → y ∉ G.outerBoundary (S n) →
        (cvSetup_reindex G π).head y (ρ0 y) = parL n y := by
  classical
  set H : Digraph V := cvSetup_reindex G π with hH
  have hHadj : ∀ v w, H.Adj v w ↔ G.Adj v w := cvSetup_reindex_adj G π
  have hmono := cvSetup_mono G S hgrow
  have hbd_notin : ∀ m, ∀ y ∈ G.outerBoundary (S m), y ∉ S m := fun m y hy => hy.1
  have hbd_S1 : ∀ n, 1 ≤ n → ∀ y ∈ S 1, y ∉ G.outerBoundary (S n) := fun n hn y hy hyn =>
    hbd_notin n y hyn (hmono 1 le_rfl n hn hy)
  -- the rotors: last index on `∂S n`; parent index on the two forest classes; index `0` otherwise
  refine ⟨fun v => if hb : ∃ n, 1 ≤ n ∧ v ∈ G.outerBoundary (S n) then
      ⟨G.deg v - 1, by have := hpos v; omega⟩
    else if hv : v ∈ S 1 ∧ v ≠ o then cvSetup_idx H v (par₁ v) (hpos v)
    else if hL : ∃ n, 1 ≤ n ∧ v ∈ S (n + 1) ∧ v ∉ S n ∧ v ∉ G.outerBoundary (S n) then
      cvSetup_idx H v (parL (Classical.choose hL) v) (hpos v)
    else ⟨0, hpos v⟩, ?_, ?_, ?_⟩
  · intro n hn y hy
    have hb : ∃ n, 1 ≤ n ∧ y ∈ G.outerBoundary (S n) := ⟨n, hn, hy⟩
    try dsimp only
    rw [dif_pos hb]
    show G.deg y - 1 + 1 = G.deg y
    have := hpos y
    omega
  · intro y hy hne
    have hnb : ¬ ∃ n, 1 ≤ n ∧ y ∈ G.outerBoundary (S n) := fun ⟨n, hn, hyn⟩ => hbd_S1 n hn y hy hyn
    have hv : y ∈ S 1 ∧ y ≠ o := ⟨hy, hne⟩
    try dsimp only
    rw [dif_neg hnb, dif_pos hv]
    exact cvSetup_idx_spec H y (par₁ y) (hpos y) ((hHadj y (par₁ y)).2 (hpar₁ y hy hne))
  · intro n hn y hy hyS hyB
    have hnb : ¬ ∃ m, 1 ≤ m ∧ y ∈ G.outerBoundary (S m) := by
      rintro ⟨m, hm, hym⟩
      rcases lt_trichotomy m n with h | h | h
      · exact hyS (hmono (m + 1) (by omega) n (by omega) (hgrow m hm (Set.mem_union_right _ hym)))
      · subst h
        exact hyB hym
      · exact hbd_notin m y hym (hmono (n + 1) (by omega) m (by omega) hy)
    have hnv : ¬ (y ∈ S 1 ∧ y ≠ o) := fun h => hyS (hmono 1 le_rfl n hn h.1)
    have hL : ∃ m, 1 ≤ m ∧ y ∈ S (m + 1) ∧ y ∉ S m ∧ y ∉ G.outerBoundary (S m) :=
      ⟨n, hn, hy, hyS, hyB⟩
    have hm : Classical.choose hL = n := by
      obtain ⟨_, hym1, hymS, _⟩ := Classical.choose_spec hL
      rcases lt_trichotomy (Classical.choose hL) n with h | h | h
      · exact absurd (hmono (Classical.choose hL + 1) (by omega) n (by omega) hym1) hyS
      · exact h
      · exact absurd (hmono (n + 1) (by omega) (Classical.choose hL) (by omega) hy) hymS
    try dsimp only
    rw [dif_neg hnb, dif_neg hnv, dif_pos hL, hm]
    exact cvSetup_idx_spec H y (parL n y) (hpos y)
      ((hHadj y (parL n y)).2 (hparL n hn y hy (not_or.2 ⟨hyS, hyB⟩)))

omit [DecidableEq V] in
/-- Step 1 of `p.circuitconverse`, `chapter-rotor-basic.tex` lines 1122-1129 ("so that $S_n$ has a reflecting boundary
[...] choose the cyclic order so that the edges from $y$ into $S_n$ are consecutive, and let the initial rotor at $y$ be
the edge just before them"): with the edges into `S_n` first at each `y ∈ ∂S_n` and the rotor at `y` on the last
edge, the first `k` advances try the edges in index order `0, …, k-2`, so `S_n` has a reflecting boundary. -/
theorem cvSetup_hasReflectingBoundary (π : (v : V) → Equiv.Perm (Fin (G.deg v))) (Sn : Set V) (K : V → ℕ)
    (hK : ∀ y ∈ G.outerBoundary Sn, ∀ i : Fin (G.deg y), G.head y (π y i) ∈ Sn ↔ (i : ℕ) < K y)
    (hpos : ∀ v, 0 < G.deg v) (ρ0 : (v : V) → Fin (G.deg v))
    (hρ0a : ∀ y ∈ G.outerBoundary Sn, (ρ0 y : ℕ) + 1 = G.deg y) (ρ : (cvSetup_reindex G π).RotorConfig (∅ : Set V))
    (hρ : ∀ v (hv : v ∉ (∅ : Set V)), ρ ⟨v, hv⟩ = ρ0 v) : (cvSetup_reindex G π).HasReflectingBoundary Sn ρ := by
  intro y hy k hk1 hkd hout w hw hadjw
  set H : Digraph V := cvSetup_reindex G π with hH
  rw [cvSetup_reindex_outerBoundary] at hy
  have hdy : 0 < H.deg y := hpos y
  have hr : (ρ0 y : ℕ) + 1 = H.deg y := hρ0a y hy
  have hout' : H.head y ((finRotate (H.deg y))^[k] (ρ0 y)) ∉ Sn := by
    rw [hρ y] at hout
    exact hout
  have hiv : ∀ j, 1 ≤ j → j ≤ H.deg y → (((finRotate (H.deg y))^[j] (ρ0 y) : Fin (H.deg y)) : ℕ) = j - 1 :=
    fun j h1 h2 => cvSetup_iter_last (H.deg y) hdy (ρ0 y) hr j h1 h2
  have key : ∀ i : Fin (H.deg y), H.head y i ∈ Sn ↔ (i : ℕ) < K y := fun i => hK y hy i
  have hki : k - 1 < H.deg y := by omega
  have hk_eq : (finRotate (H.deg y))^[k] (ρ0 y) = ⟨k - 1, hki⟩ := Fin.ext (hiv k hk1 hkd)
  have hK : K y ≤ k - 1 := by
    by_contra hlt
    apply hout'
    rw [hk_eq]
    exact (key ⟨k - 1, hki⟩).2 (not_le.1 hlt)
  obtain ⟨i, hi⟩ := hadjw
  have hiK : (i : ℕ) < K y := (key i).1 (by rw [hi]; exact hw)
  have hiH : (i : ℕ) < H.deg y := i.isLt
  refine ⟨(i : ℕ) + 1, by omega, by omega, ?_⟩
  have hj : (finRotate (H.deg y))^[(i : ℕ) + 1] (ρ0 y) = i :=
    Fin.ext (by rw [hiv ((i : ℕ) + 1) (by omega) (by omega)]; omega)
  rw [hρ y, hj]
  exact hi

/-- Step 1 of `p.circuitconverse` (`chapter-rotor-basic.tex` lines 1122-1131), assembled in the printed order: the
cyclic orders on the boundaries (`cvSetup_exists_order`), the two forests (`exists_parent_toward`, "This is possible
because $S_{n+1}$ is connected", lines 1129-1130), the initial rotors (`cvSetup_exists_rotors`), and the three
properties: reflecting boundaries (`cvSetup_hasReflectingBoundary`) and the two forests followed by the rotors. -/
theorem exists_mechanism_reflecting_forest (hs : G.IsSimple) (_hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (S : ℕ → Set V) (hconn : ∀ n, 1 ≤ n → G.IsConnectedSet (S n))
    (hgrow : ∀ n, 1 ≤ n → S n ∪ G.outerBoundary (S n) ⊆ S (n + 1)) (o : V) (ho : o ∈ S 1) (hdeg : 1 ≤ G.deg o) :
    ∃ G' : Digraph V, G'.deg = G.deg ∧ (∀ v w, G'.Adj v w ↔ G.Adj v w) ∧ G'.IsSimple ∧
      ∃ ρ : G'.RotorConfig (∅ : Set V), (∀ n, 1 ≤ n → G'.HasReflectingBoundary (S n) ρ) ∧
        (∀ x ∈ S 1, ∃ k, (G'.rotorNext ρ)^[k] x = o ∧ ∀ j ≤ k, (G'.rotorNext ρ)^[j] x ∈ S 1) ∧
        ∀ n, 1 ≤ n → ∀ x ∈ S (n + 1), ∃ k, (G'.rotorNext ρ)^[k] x ∈ S n ∪ G'.outerBoundary (S n) ∧
          ∀ j ≤ k, (G'.rotorNext ρ)^[j] x ∈ S (n + 1) := by
  classical
  have hmono := cvSetup_mono G S hgrow
  -- every vertex has an out-edge: a path from it to `o` starts with one (or it is `o`)
  have hpos : ∀ v, 0 < G.deg v := by
    intro v
    rcases Relation.ReflTransGen.cases_head (hc v o) with h | ⟨c, ⟨i, _⟩, _⟩
    · rw [h]
      omega
    · exact i.pos
  -- the cyclic orders: the edges into `S n` first at each `y ∈ ∂S n`
  obtain ⟨π, K, hK⟩ := G.cvSetup_exists_order S hgrow
  set H : Digraph V := cvSetup_reindex G π with hH
  have hHadj : ∀ v w, H.Adj v w ↔ G.Adj v w := cvSetup_reindex_adj G π
  have hHbd : ∀ S' : Set V, H.outerBoundary S' = G.outerBoundary S' := cvSetup_reindex_outerBoundary G π
  have hHsimple : H.IsSimple := cvSetup_reindex_isSimple G hs π
  -- parents: a forest toward `o` in `S 1`, and toward `S n ∪ ∂S n` in `S (n+1)`
  obtain ⟨par₁, hpar₁a, hpar₁b⟩ :=
    G.exists_parent_toward (S 1) {o} (hconn 1 le_rfl) ⟨o, rfl, ho⟩
  have hparL : ∀ n : ℕ, ∃ par : V → V, 1 ≤ n →
      (∀ x ∈ S (n + 1), x ∉ S n ∪ G.outerBoundary (S n) → G.Adj x (par x) ∧ par x ∈ S (n + 1)) ∧
        ∀ x ∈ S (n + 1), ∃ k, par^[k] x ∈ S n ∪ G.outerBoundary (S n) ∧ ∀ j ≤ k, par^[j] x ∈ S (n + 1) := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨par, h1, h2⟩ := G.exists_parent_toward (S (n + 1)) (S n ∪ G.outerBoundary (S n))
        (hconn (n + 1) (by omega))
        ⟨o, Set.mem_union_left _ (hmono 1 le_rfl n hn ho), hmono 1 le_rfl (n + 1) (by omega) ho⟩
      exact ⟨par, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨id, fun h => absurd h hn⟩
  choose parL hparL using hparL
  -- the rotors: last index on `∂S n`; parent index on the two forest classes; index `0` otherwise
  obtain ⟨ρ0, hρ0a, hρ0b, hρ0c⟩ := G.cvSetup_exists_rotors S hgrow o π hpos par₁
    (fun y hy hne => (hpar₁a y hy hne).1) parL (fun n hn y hy hT => ((hparL n hn).1 y hy hT).1)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : H.RotorConfig (∅ : Set V), ∀ v (hv : v ∉ (∅ : Set V)), ρ ⟨v, hv⟩ = ρ0 v :=
    ⟨fun v => ρ0 v.1, fun v _ => rfl⟩
  refine ⟨H, rfl, hHadj, hHsimple, ρ, ?_, ?_, ?_⟩
  · -- reflecting boundaries
    exact fun n hn => G.cvSetup_hasReflectingBoundary π (S n) (K n) (hK n hn) hpos ρ0 (hρ0a n hn) ρ hρ
  · -- the forest toward `o` in `S 1`
    intro x hx
    obtain ⟨k, hk, hkR⟩ := hpar₁b x hx
    have hfg : ∀ y ∈ S 1, y ∉ ({o} : Set V) → H.rotorNext ρ y = par₁ y := by
      intro y hy hne
      rw [cvSetup_rotorNext_apply, hρ y]
      exact hρ0b y hy hne
    obtain ⟨k', hk', heq', hR'⟩ :=
      cvSetup_track (H.rotorNext ρ) par₁ (S 1) {o} hfg x k hk hkR
    refine ⟨k', ?_, fun j hj => ?_⟩
    · rw [heq' k' le_rfl]
      exact hk'
    · rw [heq' j hj]
      exact hR' j hj
  · -- the forest toward `S n ∪ ∂S n` in `S (n+1)`
    intro n hn x hx
    obtain ⟨k, hk, hkR⟩ := (hparL n hn).2 x hx
    have hfg : ∀ y ∈ S (n + 1), y ∉ S n ∪ G.outerBoundary (S n) → H.rotorNext ρ y = parL n y := by
      intro y hy hT
      rw [cvSetup_rotorNext_apply, hρ y]
      exact hρ0c n hn y hy (fun h => hT (Set.mem_union_left _ h)) (fun h => hT (Set.mem_union_right _ h))
    obtain ⟨k', hk', heq', hR'⟩ :=
      cvSetup_track (H.rotorNext ρ) (parL n) (S (n + 1)) (S n ∪ G.outerBoundary (S n)) hfg x k hk hkR
    refine ⟨k', ?_, fun j hj => ?_⟩
    · rw [heq' k' le_rfl, hHbd]
      exact hk'
    · rw [heq' j hj]
      exact hR' j hj

end LaplacianGrowth.Digraph
