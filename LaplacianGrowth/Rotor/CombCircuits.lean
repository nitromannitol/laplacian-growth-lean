import LaplacianGrowth.Rotor.CombTree
import LaplacianGrowth.Rotor.Circuit
import LaplacianGrowth.Rotor.CircuitBasic
import LaplacianGrowth.Rotor.LivePath
import LaplacianGrowth.Rotor.HitsAbsorbing
import LaplacianGrowth.Rotor.Range

/-!
# Circuits of rotor walk on the comb

`chapter-rotor-basic.tex` at `65beea4`, lines 2160-2201 (`l.comb-circuits`; statement 2160-2178, proof 2180-2201): circuit `k` is a depth-first tour of the finite subtree
`H_k = {h ≤ k}`. The walk is followed through its rotors: `Good j σ u` says that the rotor of `u` points to the parent if
`h u < j` and is still the initial one if `j ≤ h u`.
-/

namespace LaplacianGrowth

/-! ### Cyclic positions of the out-edges at a vertex -/

theorem mod_cases2 (a δ : ℕ) (h : a < 2 * δ) :
    (a < δ ∧ a % δ = a) ∨ (δ ≤ a ∧ a % δ = a - δ) := by
  by_cases h1 : a < δ
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · refine Or.inr ⟨not_lt.1 h1, ?_⟩
    rw [Nat.mod_eq_sub_mod (not_lt.1 h1), Nat.mod_eq_of_lt (by omega)]

/-- The rotor `r` advanced `j` times. -/
def advR {δ : ℕ} (r : Fin δ) (j : ℕ) : Fin δ := ⟨(r.val + j) % δ, Nat.mod_lt _ (Fin.pos r)⟩

/-- Position of `i` in the cyclic order that starts just after `r` (same formula as `Digraph.rotorPos`). -/
def posR {δ : ℕ} (r i : Fin δ) : ℕ := (i.val + δ - r.val - 1) % δ + 1

theorem advR_zero {δ : ℕ} (r : Fin δ) : advR r 0 = r := by
  ext
  simp [advR, Nat.mod_eq_of_lt r.2]

theorem finRotate_advR {δ : ℕ} (r : Fin δ) (j : ℕ) : finRotate δ (advR r j) = advR r (j + 1) := by
  ext
  rw [val_finRotate]
  simp only [advR]
  rw [Nat.mod_add_mod, add_assoc]

theorem advR_add {δ : ℕ} (r : Fin δ) (j : ℕ) : advR r (j + δ) = advR r j := by
  ext
  simp only [advR]
  rw [← add_assoc, Nat.add_mod_right]

theorem posR_advR {δ : ℕ} (r : Fin δ) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ δ) : posR r (advR r j) = j := by
  have hr := r.2
  unfold posR advR
  dsimp only
  rcases mod_cases2 (r.val + j) δ (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h4]
    rcases mod_cases2 (r.val + j + δ - r.val - 1) δ (by omega) with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · omega
    · rw [h6]; omega
  · rw [h4]
    rcases mod_cases2 (r.val + j - δ + δ - r.val - 1) δ (by omega) with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [h6]; omega
    · rw [h6]; omega

theorem posR_bounds {δ : ℕ} (r i : Fin δ) : 1 ≤ posR r i ∧ posR r i ≤ δ := by
  unfold posR
  have := Nat.mod_lt (i.val + δ - r.val - 1) (Fin.pos r)
  omega

theorem eq_advR_posR {δ : ℕ} (r i : Fin δ) : i = advR r (posR r i) := by
  have hr := r.2
  have hi := i.2
  ext
  unfold advR posR
  dsimp only
  rcases mod_cases2 (i.val + δ - r.val - 1) δ (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h4]
    rcases mod_cases2 (r.val + (i.val + δ - r.val - 1 + 1)) δ (by omega) with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · omega
    · rw [h6]; omega
  · rw [h4]
    rcases mod_cases2 (r.val + (i.val + δ - r.val - 1 - δ + 1)) δ (by omega) with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · omega
    · rw [h6]; omega

theorem posR_injective {δ : ℕ} (r : Fin δ) : Function.Injective (posR r) := by
  intro i i' h
  rw [eq_advR_posR r i, eq_advR_posR r i', h]

theorem posR_self {δ : ℕ} (r : Fin δ) : posR r r = δ := by
  have := posR_advR r δ (Fin.pos r) le_rfl
  have e : advR r δ = r := by
    have := advR_add r 0
    rw [zero_add] at this
    rw [this, advR_zero]
  rwa [e] at this

theorem advR_deg {δ : ℕ} (r : Fin δ) : advR r δ = r := by
  have := advR_add r 0
  rw [zero_add] at this
  rw [this, advR_zero]

/-! ### Rotor steps -/

namespace Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- One step of the walk from `x`, seen from the walk at time `m` standing at `x`: the rotor at `x` advances, the others stay, and the
walker moves along the new rotor. -/
theorem step_facts (σ : G.RotorConfig (∅ : Set V)) (v x : V) (m : ℕ) (hw : G.rotorWalk σ v m = x) :
    G.rt (G.rotorAt σ v (m + 1)) x = finRotate _ (G.rt (G.rotorAt σ v m) x) ∧
    (∀ u, u ≠ x → G.rt (G.rotorAt σ v (m + 1)) u = G.rt (G.rotorAt σ v m) u) ∧
    G.rotorWalk σ v (m + 1) = G.head x (G.rt (G.rotorAt σ v (m + 1)) x) := by
  have e1 : G.rotorAt σ v (m + 1) = (G.walkStep (G.rotorAt σ v m, x)).1 := by
    show (G.walkStep^[m + 1] (σ, v)).1 = _
    rw [Function.iterate_succ_apply']
    show (G.walkStep (G.rotorAt σ v m, G.rotorWalk σ v m)).1 = _
    rw [hw]
  have e2 : G.rotorWalk σ v (m + 1) = (G.walkStep (G.rotorAt σ v m, x)).2 := by
    show (G.walkStep^[m + 1] (σ, v)).2 = _
    rw [Function.iterate_succ_apply']
    show (G.walkStep (G.rotorAt σ v m, G.rotorWalk σ v m)).2 = _
    rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact G.walkStep_rotor_visit (G.rotorAt σ v m, x) (Set.notMem_empty x) x (Set.notMem_empty x) rfl
  · intro u hu
    rw [e1]
    exact G.walkStep_rotor_other (G.rotorAt σ v m, x) (Set.notMem_empty x) u (Set.notMem_empty u) (Ne.symm hu)
  · rw [e2, e1]
    exact G.walkStep_head (G.rotorAt σ v m, x) (Set.notMem_empty x)

end Digraph

/-! ### The state invariant and the order of the children -/

section Comb

variable {d : ℕ} (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ)))

/-- After the circuits `< j` are complete: the rotor of `u` points to the parent if `h u < j`, and is the initial rotor if `j ≤ h u`. -/
def CombGood (j : ℕ) (σ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (u : Fin d → ℤ) : Prop :=
  (G.combLabel ρ u < j → G.head u (G.rt σ u) = combPar u) ∧ (j ≤ G.combLabel ρ u → G.rt σ u = G.rt ρ u)

theorem CombGood.congr {j : ℕ} {σ σ' : G.RotorConfig (∅ : Set (Fin d → ℤ))} {u : Fin d → ℤ}
    (h : G.rt σ' u = G.rt σ u) (hg : CombGood G ρ j σ u) : CombGood G ρ j σ' u := by
  unfold CombGood at *
  rw [h]
  exact hg

open Classical in
theorem combLabel_child {v c : Fin d → ℤ} (hv : v ≠ 0) (hc : c ≠ 0) (hp : combPar c = v) :
    G.combLabel ρ c = G.combLabel ρ v + (if G.EdgePrecedes ρ v (combPar v) c then 1 else 0) := by
  have h := combLabel_succ G ρ hc (by rw [hp]; exact hv)
  rwa [hp] at h

theorem ne_par_of_child {v c : Fin d → ℤ} (hv : v ≠ 0) (hc : c ≠ 0) (hp : combPar c = v) : c ≠ combPar v := by
  intro h
  have h1 := combDist_succ_of_par hc hp
  have h2 := combDist_par v
  have h3 := combDist_pos hv
  rw [← h] at h2
  omega

/-- The children of `v` that precede the parent in the cyclic order after the rotor of `σ` at `v` are exactly the children `c`
with `h c ≤ k` (`chapter-rotor-basic.tex` lines 2190-2195), if the rotor of `v` points to the parent when `h v < k` and is the
initial rotor when `h v = k`. -/
theorem combLabel_le_iff_pos (hs : G.IsSimple) (k : ℕ) (σ : G.RotorConfig (∅ : Set (Fin d → ℤ))) {v c : Fin d → ℤ}
    (hv0 : v ≠ 0) (hvk : G.combLabel ρ v ≤ k) (hgood : CombGood G ρ k σ v) (hc0 : c ≠ 0) (hpc : combPar c = v)
    {ip ic : Fin (G.deg v)} (hip : G.head v ip = combPar v) (hic : G.head v ic = c) :
    G.combLabel ρ c ≤ k ↔ posR (G.rt σ v) ic < posR (G.rt σ v) ip := by
  classical
  have hne : ic ≠ ip := fun h => ne_par_of_child hv0 hc0 hpc (by rw [← hic, ← hip, h])
  have hinj := posR_injective (G.rt σ v)
  have hne' : posR (G.rt σ v) ic ≠ posR (G.rt σ v) ip := fun h => hne (hinj h)
  have hch := combLabel_child G ρ hv0 hc0 hpc
  by_cases hlt : G.combLabel ρ v < k
  · have hr : G.rt σ v = ip := hs.2 v ((hgood.1 hlt).trans hip.symm)
    have h1 : posR (G.rt σ v) ip = G.deg v := by rw [hr]; exact posR_self ip
    have h2 := (posR_bounds (G.rt σ v) ic).2
    have h3 : G.combLabel ρ c ≤ k := by
      rw [hch]
      split_ifs <;> omega
    constructor
    · intro _
      omega
    · intro _
      exact h3
  · have hk : G.combLabel ρ v = k := by omega
    have hr : G.rt σ v = G.rt ρ v := hgood.2 (by omega)
    have hprec : G.EdgePrecedes ρ v (combPar v) c ↔ posR (G.rt σ v) ip < posR (G.rt σ v) ic := by
      rw [hr]
      constructor
      · rintro ⟨i, j, hi, hj, hlt'⟩
        have e1 : i = ip := hs.2 v (hi.trans hip.symm)
        have e2 : j = ic := hs.2 v (hj.trans hic.symm)
        subst e1 e2
        exact hlt'
      · intro hlt'
        exact ⟨ip, ic, hip, hic, hlt'⟩
    rw [hch, hk]
    by_cases hp' : posR (G.rt σ v) ip < posR (G.rt σ v) ic
    · rw [if_pos (hprec.2 hp')]
      constructor <;> intro h <;> omega
    · rw [if_neg (fun h => hp' (hprec.1 h))]
      constructor <;> intro h <;> omega

end Comb

/-! ### Restarting the walk -/

namespace Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

theorem rotorWalk_add' (σ : G.RotorConfig (∅ : Set V)) (v : V) (t : ℕ) (c : V) (hc : G.rotorWalk σ v t = c) (s : ℕ) :
    G.rotorWalk σ v (t + s) = G.rotorWalk (G.rotorAt σ v t) c s := by
  rw [G.rotorWalk_add σ v t s, hc]
  rfl

theorem rotorAt_add' (σ : G.RotorConfig (∅ : Set V)) (v : V) (t : ℕ) (c : V) (hc : G.rotorWalk σ v t = c) (s : ℕ) :
    G.rotorAt σ v (t + s) = G.rotorAt (G.rotorAt σ v t) c s := by
  rw [G.rotorAt_add σ v t s, hc]

/-- The `i`th child of `v` in the order of the departures from `v`, starting from the rotor `r`. -/
def childAt (v : V) (r : Fin (G.deg v)) (i : ℕ) : V := G.head v (advR r i)

omit [DecidableEq V] in
theorem childAt_injective (hs : G.IsSimple) (v : V) (r : Fin (G.deg v)) {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ G.deg v)
    (hj1 : 1 ≤ j) (hj2 : j ≤ G.deg v) (h : G.childAt v r i = G.childAt v r j) : i = j := by
  have h1 : advR r i = advR r j := hs.2 v h
  have h2 := posR_advR r i hi1 hi2
  rw [h1, posR_advR r j hj1 hj2] at h2
  exact h2.symm

end Digraph

theorem count_add_one_exc (p : ℕ → Prop) [DecidablePred p] (a b : ℕ) (ha : p a) (hb : ∀ s, s < b → ¬ p (a + 1 + s)) :
    Nat.count p (a + 1 + b) = Nat.count p a + 1 := by
  rw [Nat.count_add, Nat.count_succ, if_pos ha]
  have : Nat.count (fun k => p (a + 1 + k)) b = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs
    exact hb s (Finset.mem_range.1 hs)
  rw [this]

theorem ne_of_combDesc {d : ℕ} {v c u : Fin d → ℤ} (hc0 : c ≠ 0) (hp : combPar c = v) (h : CombDesc c u) : u ≠ v := by
  intro hu
  subst hu
  have := h.dist_le
  have := combDist_succ_of_par hc0 hp
  omega

/-! ### Excursions and the loop at a vertex -/

section Loop

variable {d : ℕ} (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ)))

/-- The vertices of the subtree of `c` with label at most `k`. -/
def CombS (k : ℕ) (c : Fin d → ℤ) : Set (Fin d → ℤ) := {u | CombDesc c u ∧ G.combLabel ρ u ≤ k}

/-- The vertices visited by the first `N` excursions from `v` (the children numbered by the rotor `r` of `v`). -/
def CombVis (k : ℕ) (v : Fin d → ℤ) (r : Fin (G.deg v)) (N : ℕ) : Set (Fin d → ℤ) :=
  {x | x = v ∨ ∃ i, 1 ≤ i ∧ i ≤ N ∧ x ∈ CombS G ρ k (G.childAt v r i)}

/-- The excursion lemma at `c` (`chapter-rotor-basic.tex` lines 2188-2198): the walker, arriving at `c` from its parent with the rotors
of the subtree as after the circuit `k - 1`, tours the part of the subtree of `c` with labels `≤ k` and returns to the parent
after `2 #(H_k ∩ sub c) - 1` steps, leaving the rotors of the tour pointing to the parents. -/
def CombExc (k : ℕ) (c : Fin d → ℤ) : Prop :=
  ∀ σ : G.RotorConfig (∅ : Set (Fin d → ℤ)), (∀ u, CombDesc c u → CombGood G ρ k σ u) →
    ∃ m : ℕ, m + 1 = 2 * (CombS G ρ k c).ncard ∧ G.rotorWalk σ c m = combPar c ∧
      (∀ u, ¬ CombDesc c u → G.rt (G.rotorAt σ c m) u = G.rt σ u) ∧
      (∀ u, CombDesc c u → CombGood G ρ (k + 1) (G.rotorAt σ c m) u) ∧
      (∀ s, s < m → G.rotorWalk σ c s ∈ CombS G ρ k c) ∧ (∀ x ∈ CombS G ρ k c, ∃ s, s < m ∧ G.rotorWalk σ c s = x)

theorem CombS_finite {k : ℕ} (hFk : {x | G.combLabel ρ x ≤ k}.Finite) (c : Fin d → ℤ) : (CombS G ρ k c).Finite :=
  hFk.subset fun _ hx => hx.2

theorem CombVis_succ (k : ℕ) (v : Fin d → ℤ) (r : Fin (G.deg v)) (N : ℕ) :
    CombVis G ρ k v r (N + 1) = CombVis G ρ k v r N ∪ CombS G ρ k (G.childAt v r (N + 1)) := by
  ext x
  simp only [CombVis, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro (h | ⟨i, h1, h2, h3⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hi : i = N + 1
      · subst hi
        exact Or.inr h3
      · exact Or.inl (Or.inr ⟨i, h1, by omega, h3⟩)
  · rintro ((h | ⟨i, h1, h2, h3⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨i, h1, by omega, h3⟩
    · exact Or.inr ⟨N + 1, by omega, le_rfl, h⟩

theorem CombVis_zero (k : ℕ) (v : Fin d → ℤ) (r : Fin (G.deg v)) : CombVis G ρ k v r 0 = {v} := by
  ext x
  simp only [CombVis, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro (h | ⟨i, h1, h2, h3⟩)
    · exact h
    · omega
  · exact Or.inl


/-- The case `N = 0` of `comb_loop` (FILL): before the first excursion only `v` is visited. -/
theorem comb_loop_vis_zero (k : ℕ) (v : Fin d → ℤ) (r : Fin (G.deg v)) (σ : G.RotorConfig (∅ : Set (Fin d → ℤ))) :
    {x | ∃ s, s ≤ 0 ∧ G.rotorWalk σ v s = x} = CombVis G ρ k v r 0 := by
  rw [CombVis_zero]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, hs0, rfl⟩
    obtain rfl : s = 0 := by omega
    rfl
  · rintro rfl
    exact ⟨0, le_rfl, rfl⟩

/-- The inductive step of `comb_loop` for the visited set (`chapter-rotor-basic.tex` lines 2196-2198, "Thus the walk
explores exactly the children in $H_k$ before returning to the parent"): the vertices visited up to the return from the
`(N+1)`st excursion, into the child `c`, are those of the first `N` excursions and the part `CombS k c` of the subtree
of `c` toured by the excursion. -/
theorem comb_loop_vis_succ (k : ℕ) (v : Fin d → ℤ) (r : Fin (G.deg v)) (N : ℕ)
    (σ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (m mc : ℕ) (c : Fin d → ℤ) (hcdef : c = G.childAt v r (N + 1))
    (σ' : G.RotorConfig (∅ : Set (Fin d → ℤ))) (hσ' : σ' = G.rotorAt σ v (m + 1))
    (hvis : {x | ∃ s, s ≤ m ∧ G.rotorWalk σ v s = x} = CombVis G ρ k v r N)
    (hwc : G.rotorWalk σ v (m + 1) = c) (hck : G.combLabel ρ c ≤ k) (hcp : combPar c = v)
    (hwalk : G.rotorWalk σ' c mc = combPar c) (hv1 : ∀ s, s < mc → G.rotorWalk σ' c s ∈ CombS G ρ k c)
    (hv2 : ∀ x ∈ CombS G ρ k c, ∃ s, s < mc ∧ G.rotorWalk σ' c s = x) :
    {x | ∃ s, s ≤ m + 1 + mc ∧ G.rotorWalk σ v s = x} = CombVis G ρ k v r (N + 1) := by
  subst hσ'
  rw [CombVis_succ, ← hcdef]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨s, hs1, rfl⟩
    by_cases hsm : s ≤ m
    · exact Or.inl (hvis ▸ ⟨s, hsm, rfl⟩)
    · by_cases hsm' : s = m + 1
      · subst hsm'
        rw [hwc]
        exact Or.inr ⟨⟨0, rfl⟩, hck⟩
      · obtain ⟨s', rfl⟩ : ∃ s', s = m + 1 + s' := ⟨s - (m + 1), by omega⟩
        rw [G.rotorWalk_add' σ v (m + 1) c hwc s']
        by_cases hs' : s' < mc
        · exact Or.inr (hv1 s' hs')
        · obtain rfl : s' = mc := by omega
          rw [hwalk, hcp]
          exact Or.inl (Or.inl rfl)
  · rintro (hx | hx)
    · have : x ∈ {x | ∃ s, s ≤ m ∧ G.rotorWalk σ v s = x} := by rw [hvis]; exact hx
      obtain ⟨s, hs1, hs2⟩ := this
      exact ⟨s, by omega, hs2⟩
    · obtain ⟨s', hs', hs''⟩ := hv2 x hx
      exact ⟨m + 1 + s', by omega, by rw [G.rotorWalk_add' σ v (m + 1) c hwc s']; exact hs''⟩

/-- The loop at a vertex `v`: starting at `v` with rotor `r`, the walker makes `N` excursions into the children `c_1, …, c_N` that
`v` sends it to in turn, each of which returns to `v` (`chapter-rotor-basic.tex` lines
2187-2198 at `65beea4`). The visited set is `comb_loop_vis_zero` and `comb_loop_vis_succ`. -/
theorem comb_loop (hs : G.IsSimple) (k : ℕ) (hFk : {x | G.combLabel ρ x ≤ k}.Finite) (v : Fin d → ℤ)
    (hvk : G.combLabel ρ v ≤ k) (σ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (r : Fin (G.deg v)) (hr : G.rt σ v = r)
    (Nmax : ℕ) (hN : Nmax ≤ G.deg v)
    (hch : ∀ i, 1 ≤ i → i ≤ Nmax → G.childAt v r i ≠ 0 ∧ combPar (G.childAt v r i) = v ∧
      G.combLabel ρ (G.childAt v r i) ≤ k)
    (hexc : ∀ c, c ≠ 0 → combPar c = v → G.combLabel ρ c ≤ k → CombExc G ρ k c)
    (hgood : ∀ i, 1 ≤ i → i ≤ Nmax → ∀ u, CombDesc (G.childAt v r i) u → CombGood G ρ k σ u) :
    ∀ N, N ≤ Nmax → ∃ m : ℕ, G.rotorWalk σ v m = v ∧ G.rt (G.rotorAt σ v m) v = advR r N ∧
      (∀ u, u ≠ v → (∀ i, 1 ≤ i → i ≤ N → ¬ CombDesc (G.childAt v r i) u) → G.rt (G.rotorAt σ v m) u = G.rt σ u) ∧
      (∀ i, 1 ≤ i → i ≤ N → ∀ u, CombDesc (G.childAt v r i) u → CombGood G ρ (k + 1) (G.rotorAt σ v m) u) ∧
      {x | ∃ s, s ≤ m ∧ G.rotorWalk σ v s = x} = CombVis G ρ k v r N ∧
      m + 2 = 2 * (CombVis G ρ k v r N).ncard ∧
      Nat.count (fun s => G.rotorWalk σ v s = v) m = N := by
  intro N
  induction N with
  | zero =>
    intro _
    refine ⟨0, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show G.rt σ v = advR r 0
      rw [hr, advR_zero]
    · intro u _ _
      rfl
    · intro i h1 h2
      omega
    · exact comb_loop_vis_zero G ρ k v r σ
    · rw [CombVis_zero]
      simp
    · simp
  | succ N ih =>
    intro hNm
    obtain ⟨m, hw, hrv, hfr, hgd, hvis, hcard, hcnt⟩ := ih (by omega)
    obtain ⟨hc0, hcp, hck⟩ := hch (N + 1) (by omega) hNm
    obtain ⟨sf1, sf2, sf3⟩ := G.step_facts σ v v m hw
    have hrv' : G.rt (G.rotorAt σ v (m + 1)) v = advR r (N + 1) := by
      rw [sf1, hrv, finRotate_advR]
    have hwc : G.rotorWalk σ v (m + 1) = G.childAt v r (N + 1) := by
      rw [sf3, hrv']
      rfl
    set c := G.childAt v r (N + 1) with hcdef
    set σ' := G.rotorAt σ v (m + 1) with hσ'
    -- the subtrees of the earlier children are disjoint from that of `c`
    have hdisj : ∀ i, 1 ≤ i → i ≤ N → ∀ u, CombDesc c u → ¬ CombDesc (G.childAt v r i) u := by
      intro i h1 h2 u hu hu'
      obtain ⟨a1, a2, _⟩ := hch i h1 (by omega)
      have := combDesc_disjoint a1 hc0 a2 hcp hu' hu
      exact absurd (G.childAt_injective hs v r h1 (by omega) (by omega) (by omega) this) (by omega)
    have hvnot : ¬ CombDesc c v := fun h => ne_of_combDesc hc0 hcp h rfl
    have hG' : ∀ u, CombDesc c u → CombGood G ρ k σ' u := by
      intro u hu
      have hne := ne_of_combDesc hc0 hcp hu
      have e1 : G.rt σ' u = G.rt σ u := by
        rw [sf2 u hne]
        exact hfr u hne (fun i h1 h2 => hdisj i h1 h2 u hu)
      exact CombGood.congr G ρ e1 (hgood (N + 1) (by omega) hNm u hu)
    obtain ⟨mc, hmc, hwalk, hfr2, hgd2, hv1, hv2⟩ := hexc c hc0 hcp hck σ' hG'
    have R1 : G.rotorWalk σ v (m + 1 + mc) = G.rotorWalk σ' c mc := G.rotorWalk_add' σ v (m + 1) c hwc mc
    have R2 : G.rotorAt σ v (m + 1 + mc) = G.rotorAt σ' c mc := G.rotorAt_add' σ v (m + 1) c hwc mc
    have hSfin := CombS_finite G ρ hFk c
    have hVfin : (CombVis G ρ k v r N).Finite := by
      refine (hFk.insert v).subset ?_
      rintro x (h | ⟨i, h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr h3.2
    have hdj : Disjoint (CombVis G ρ k v r N) (CombS G ρ k c) := by
      rw [Set.disjoint_left]
      rintro x (h | ⟨i, h1, h2, h3⟩) hx
      · subst h
        exact hvnot hx.1
      · exact hdisj i h1 h2 x hx.1 h3.1
    refine ⟨m + 1 + mc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [R1, hwalk, hcp]
    · rw [R2, hfr2 v hvnot, hrv']
    · intro u hu hnd
      rw [R2, hfr2 u (hnd (N + 1) (by omega) le_rfl), sf2 u hu]
      exact hfr u hu (fun i h1 h2 => hnd i h1 (by omega))
    · intro i h1 h2 u hu
      rw [R2]
      by_cases hi : i = N + 1
      · subst hi
        exact hgd2 u hu
      · have hu' : CombDesc (G.childAt v r i) u := hu
        have hne : u ≠ v := by
          obtain ⟨a1, a2, _⟩ := hch i h1 (by omega)
          exact ne_of_combDesc a1 a2 hu'
        have hnd : ¬ CombDesc c u := fun h => hdisj i h1 (by omega) u h hu'
        have e1 : G.rt (G.rotorAt σ' c mc) u = G.rt (G.rotorAt σ v m) u := by
          rw [hfr2 u hnd, sf2 u hne]
        exact CombGood.congr G ρ e1 (hgd i h1 (by omega) u hu')
    · exact comb_loop_vis_succ G ρ k v r N σ m mc c hcdef σ' hσ' hvis hwc hck hcp hwalk hv1 hv2
    · rw [CombVis_succ, Set.ncard_union_eq hdj hVfin hSfin]
      omega
    · rw [count_add_one_exc _ m mc hw, hcnt]
      intro s hs hs'
      rw [G.rotorWalk_add' σ v (m + 1) c hwc s] at hs'
      exact ne_of_combDesc hc0 hcp (hv1 s hs).1 hs'

/-- Proof of `l.comb-circuits`, `chapter-rotor-basic.tex` lines 2190-2195 ("If $\mathsf h(v)<k$, its rotor points to its
parent, so it sends the walker once to every child. All these children belong to $H_k$. If $\mathsf h(v)=k$, its rotor
is untouched, so it sends the walker exactly to the children that precede its parent. These are precisely its children in
$H_k$."): with the rotors as after circuit `k - 1`, the children of `v` in `H_k` are exactly the vertices numbered
`1, …, posR r ip - 1` from the rotor `r` of `v`, those before the parent (index `ip`). -/
theorem comb_children_before_parent (hG : IsCombMechanism G) (k : ℕ) (σ : G.RotorConfig (∅ : Set (Fin d → ℤ)))
    (v : Fin d → ℤ) (hv0 : v ≠ 0) (hvk : G.combLabel ρ v ≤ k) (hgv : CombGood G ρ k σ v) (ip : Fin (G.deg v))
    (hip : G.head v ip = combPar v) :
    (∀ i, 1 ≤ i → i ≤ posR (G.rt σ v) ip - 1 → G.childAt v (G.rt σ v) i ≠ 0 ∧
      combPar (G.childAt v (G.rt σ v) i) = v ∧ G.combLabel ρ (G.childAt v (G.rt σ v) i) ≤ k) ∧
    ∀ c', c' ≠ 0 → combPar c' = v → G.combLabel ρ c' ≤ k →
      ∃ i, 1 ≤ i ∧ i ≤ posR (G.rt σ v) ip - 1 ∧ G.childAt v (G.rt σ v) i = c' := by
  have hs := hG.1
  set r := G.rt σ v with hr
  have hpb := posR_bounds r ip
  have hδ : G.deg v ≤ G.deg v := le_rfl
  -- the children of `v` with label at most `k` are those before the parent
  have hchild_adj : ∀ c, G.Adj v c → c ≠ combPar v → c ≠ 0 ∧ combPar c = v := by
    intro c hc hcp
    rcases (hG.2 v c).1 hc with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact absurd h hcp
    · exact ⟨h1, h2.symm⟩
  have hindex : ∀ i, 1 ≤ i → i ≤ posR r ip - 1 → G.childAt v r i ≠ 0 ∧ combPar (G.childAt v r i) = v ∧
      G.combLabel ρ (G.childAt v r i) ≤ k := by
    intro i h1 h2
    have hne : G.childAt v r i ≠ combPar v := by
      intro h
      have : advR r i = ip := hs.2 v (h.trans hip.symm)
      have h3 := posR_advR r i h1 (by omega)
      rw [this] at h3
      omega
    obtain ⟨a1, a2⟩ := hchild_adj _ ⟨advR r i, rfl⟩ hne
    refine ⟨a1, a2, ?_⟩
    refine (combLabel_le_iff_pos G ρ hs k σ hv0 hvk hgv a1 a2 hip (ic := advR r i) rfl).2 ?_
    show posR r (advR r i) < posR r ip
    rw [posR_advR r i h1 (by omega)]
    omega
  have hchild : ∀ c', c' ≠ 0 → combPar c' = v → G.combLabel ρ c' ≤ k →
      ∃ i, 1 ≤ i ∧ i ≤ posR r ip - 1 ∧ G.childAt v r i = c' := by
    intro c' hc0 hcp hck
    obtain ⟨ic, hic⟩ : ∃ ic : Fin (G.deg v), G.head v ic = c' :=
      (hG.2 v c').2 (Or.inr ⟨hc0, hcp.symm⟩)
    have hlt := (combLabel_le_iff_pos G ρ hs k σ hv0 hvk hgv hc0 hcp hip hic).1 hck
    have hb := posR_bounds r ic
    change posR r ic < posR r ip at hlt
    refine ⟨posR r ic, hb.1, by omega, ?_⟩
    unfold Digraph.childAt
    rw [← eq_advR_posR r ic, hic]
  exact ⟨hindex, hchild⟩

/-- The excursion lemma (`chapter-rotor-basic.tex` lines 2188-2198; the
children before the parent are `comb_children_before_parent`), by induction from the leaves of the finite subtree `H_k`
(strong induction on the distance of `v` from the boundary of the ball of radius `M ≥` every distance in `H_k`). -/
theorem comb_excursion (hG : IsCombMechanism G) (k : ℕ) (hFk : {x | G.combLabel ρ x ≤ k}.Finite) :
    ∀ v : Fin d → ℤ, v ≠ 0 → G.combLabel ρ v ≤ k → CombExc G ρ k v := by
  obtain ⟨M, hM⟩ := (hFk.image combDist).bddAbove
  have hMb : ∀ x, G.combLabel ρ x ≤ k → combDist x ≤ M := fun x hx => hM ⟨x, hx, rfl⟩
  have key : ∀ t : ℕ, ∀ v : Fin d → ℤ, M - combDist v = t → v ≠ 0 → G.combLabel ρ v ≤ k → CombExc G ρ k v := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro v ht hv0 hvk σ hgood
    have hs := hG.1
    have hgv : CombGood G ρ k σ v := hgood v (CombDesc.refl v)
    obtain ⟨ip, hip⟩ : ∃ ip : Fin (G.deg v), G.head v ip = combPar v :=
      (hG.2 v (combPar v)).2 (Or.inl ⟨hv0, rfl⟩)
    -- the children of `v` in `H_k` are those before the parent
    obtain ⟨hindex, hchild⟩ := comb_children_before_parent G ρ hG k σ v hv0 hvk hgv ip hip
    set r := G.rt σ v with hr
    have hpb := posR_bounds r ip
    have hexc : ∀ c, c ≠ 0 → combPar c = v → G.combLabel ρ c ≤ k → CombExc G ρ k c := by
      intro c hc0 hcp hck
      have h1 := combDist_succ_of_par hc0 hcp
      have h2 := hMb c hck
      exact ih (M - combDist c) (by omega) c rfl hc0 hck
    have hdesc_v : ∀ i, 1 ≤ i → i ≤ posR r ip - 1 → ∀ u, CombDesc (G.childAt v r i) u → CombDesc v u :=
      fun i h1 h2 u hu => hu.of_par (hindex i h1 h2).2.1
    obtain ⟨m, hw, hrv, hfr, hgd, hvis, hcard, -⟩ := comb_loop G ρ hs k hFk v hvk σ r rfl (posR r ip - 1) (by omega)
      (fun i h1 h2 => hindex i h1 h2) hexc
      (fun i h1 h2 u hu => hgood u (hdesc_v i h1 h2 u hu)) (posR r ip - 1) le_rfl
    obtain ⟨sf1, sf2, sf3⟩ := G.step_facts σ v v m hw
    have hrv' : G.rt (G.rotorAt σ v (m + 1)) v = ip := by
      rw [sf1, hrv, finRotate_advR, show posR r ip - 1 + 1 = posR r ip by omega, ← eq_advR_posR]
    have hW : CombVis G ρ k v r (posR r ip - 1) = CombS G ρ k v := by
      ext x
      constructor
      · rintro (rfl | ⟨i, h1, h2, h3⟩)
        · exact ⟨CombDesc.refl _, hvk⟩
        · exact ⟨hdesc_v i h1 h2 x h3.1, h3.2⟩
      · rintro ⟨hx, hxk⟩
        by_cases hxv : x = v
        · exact Or.inl hxv
        · obtain ⟨c', hc0, hcp, hcx⟩ := exists_child_of_desc hx hxv
          have hck : G.combLabel ρ c' ≤ k := (combLabel_le_of_desc G ρ hcx).trans hxk
          obtain ⟨i, h1, h2, rfl⟩ := hchild c' hc0 hcp hck
          exact Or.inr ⟨i, h1, h2, hcx, hxk⟩
    refine ⟨m + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hW]
      omega
    · rw [sf3, hrv', hip]
    · intro u hu
      have hne : u ≠ v := fun h => hu (h ▸ CombDesc.refl _)
      rw [sf2 u hne]
      exact hfr u hne (fun i h1 h2 hc => hu (hdesc_v i h1 h2 u hc))
    · intro u hu
      by_cases huv : u = v
      · subst huv
        refine ⟨fun _ => by rw [hrv', hip], fun h => absurd hvk (by omega)⟩
      · obtain ⟨c', hc0, hcp, hcx⟩ := exists_child_of_desc hu huv
        have hsf : G.rt (G.rotorAt σ v (m + 1)) u = G.rt (G.rotorAt σ v m) u := sf2 u huv
        by_cases hck : G.combLabel ρ c' ≤ k
        · obtain ⟨i, h1, h2, rfl⟩ := hchild c' hc0 hcp hck
          exact CombGood.congr G ρ hsf (hgd i h1 h2 u hcx)
        · have hlt : k < G.combLabel ρ u := lt_of_lt_of_le (not_le.1 hck) (combLabel_le_of_desc G ρ hcx)
          refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
          have e : G.rt (G.rotorAt σ v m) u = G.rt σ u := by
            refine hfr u huv (fun i h1 h2 hc => ?_)
            obtain ⟨a1, a2, a3⟩ := hindex i h1 h2
            have := combDesc_disjoint a1 hc0 a2 hcp hc hcx
            exact hck (this ▸ a3)
          rw [hsf, e]
          exact (hgood u hu).2 (by omega)
    · intro s hs
      rw [← hW, ← hvis]
      exact ⟨s, by omega, rfl⟩
    · intro x hx
      rw [← hW, ← hvis] at hx
      obtain ⟨s, hs, hsx⟩ := hx
      exact ⟨s, by omega, hsx⟩
  intro v hv0 hvk
  exact key _ v rfl hv0 hvk

theorem combDesc_zero (u : Fin d → ℤ) : CombDesc 0 u := by
  refine ⟨combDist u, ?_⟩
  rw [← combDist_eq_zero_iff, combDist_iterate_par]
  omega

/-- One circuit of the walk from the root (`chapter-rotor-basic.tex` lines 2186-2200): if the rotors are as after circuit `k - 1`
(`CombGood k`, root rotor initial), then circuit `k` is the tour of `H_k`. -/
theorem comb_first_circuit (hG : IsCombMechanism G) (k : ℕ) (hk : 1 ≤ k) (hFk : {x | G.combLabel ρ x ≤ k}.Finite)
    (σ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (h0 : G.rt σ 0 = G.rt ρ 0) (hgood : ∀ u, u ≠ 0 → CombGood G ρ k σ u) :
    ∃ m : ℕ, m + 2 = 2 * {x | G.combLabel ρ x ≤ k}.ncard ∧ G.circuitTime σ 0 1 = m ∧
      G.circuitRange σ 0 1 = {x | G.combLabel ρ x ≤ k} ∧ G.rt (G.rotorAt σ 0 m) 0 = G.rt ρ 0 ∧
      (∀ u, u ≠ 0 → CombGood G ρ (k + 1) (G.rotorAt σ 0 m) u) ∧ (∀ s, s ≤ m → G.combLabel ρ (G.rotorWalk σ 0 s) ≤ k) := by
  have hs := hG.1
  set r := G.rt σ 0 with hr
  have hlab0 : G.combLabel ρ 0 = 0 := by simp [Digraph.combLabel]
  have hv0 : G.combLabel ρ 0 ≤ k := by omega
  have hchild_adj : ∀ c, G.Adj 0 c → c ≠ 0 ∧ combPar c = 0 := by
    intro c hc
    rcases (hG.2 0 c).1 hc with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact absurd rfl h
    · exact ⟨h1, h2.symm⟩
  have hch : ∀ i, 1 ≤ i → i ≤ G.deg 0 → G.childAt 0 r i ≠ 0 ∧ combPar (G.childAt 0 r i) = 0 ∧
      G.combLabel ρ (G.childAt 0 r i) ≤ k := by
    intro i _ _
    obtain ⟨a1, a2⟩ : G.childAt 0 r i ≠ 0 ∧ combPar (G.childAt 0 r i) = 0 := hchild_adj _ ⟨advR r i, rfl⟩
    exact ⟨a1, a2, by rw [combLabel_of_par_eq_zero G ρ a1 a2]; exact hk⟩
  have hchild : ∀ c', c' ≠ 0 → combPar c' = 0 → ∃ i, 1 ≤ i ∧ i ≤ G.deg 0 ∧ G.childAt 0 r i = c' := by
    intro c' hc0 hcp
    obtain ⟨ic, hic⟩ : ∃ ic : Fin (G.deg 0), G.head 0 ic = c' := (hG.2 0 c').2 (Or.inr ⟨hc0, hcp.symm⟩)
    have hb := posR_bounds r ic
    refine ⟨posR r ic, hb.1, hb.2, ?_⟩
    unfold Digraph.childAt
    rw [← eq_advR_posR r ic, hic]
  have hexc : ∀ c, c ≠ 0 → combPar c = 0 → G.combLabel ρ c ≤ k → CombExc G ρ k c :=
    fun c hc0 _ hck => comb_excursion G ρ hG k hFk c hc0 hck
  obtain ⟨m, hw, hrv, hfr, hgd, hvis, hcard, hcnt⟩ := comb_loop G ρ hs k hFk 0 hv0 σ r rfl (G.deg 0) le_rfl hch hexc
    (fun i h1 h2 u hu => hgood u (fun h => not_combDesc_zero (hch i h1 h2).1 (h ▸ hu))) (G.deg 0) le_rfl
  have hW : CombVis G ρ k 0 r (G.deg 0) = {x | G.combLabel ρ x ≤ k} := by
    ext x
    constructor
    · rintro (rfl | ⟨i, h1, h2, h3⟩)
      · exact hv0
      · exact h3.2
    · intro hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · obtain ⟨c', hc0, hcp, hcx⟩ := exists_child_of_desc (combDesc_zero x) hx0
        obtain ⟨i, h1, h2, rfl⟩ := hchild c' hc0 hcp
        exact Or.inr ⟨i, h1, h2, hcx, hx⟩
  have hend : G.IsCircuitEnd σ 0 1 m := by
    refine ⟨hw, ?_⟩
    show 1 * G.deg 0 ≤ Nat.count (fun r => G.rotorWalk σ 0 r = 0) m
    rw [hcnt]
    omega
  have hmin : ∀ s < m, ¬ G.IsCircuitEnd σ 0 1 s := by
    rintro s hs' ⟨hs1, hs2⟩
    have h1 : 1 * G.deg 0 ≤ Nat.count (fun r => G.rotorWalk σ 0 r = 0) s := hs2
    have h2 := Nat.count_succ (fun r => G.rotorWalk σ 0 r = 0) s
    rw [if_pos hs1] at h2
    have h3 := Nat.count_monotone (fun r => G.rotorWalk σ 0 r = 0) (show s + 1 ≤ m by omega)
    rw [hcnt] at h3
    omega
  have hT : G.circuitTime σ 0 1 = m := G.circBasic_circuitTime_eq_of_min σ 0 1 m hend hmin
  refine ⟨m, ?_, hT, ?_, ?_, ?_, ?_⟩
  · rw [← hW]
    exact hcard
  · rw [← hW, ← hvis]
    ext x
    show (∃ s : ℕ, G.circuitTime σ 0 0 ≤ s ∧ (s : ℕ∞) ≤ G.circuitTime σ 0 (0 + 1) ∧ G.rotorWalk σ 0 s = x) ↔ _
    rw [G.circuitTime_zero σ 0]
    simp only [zero_add, hT, Set.mem_setOf_eq, zero_le, true_and, Nat.cast_le]
  · rw [hrv, advR_deg, h0]
  · intro u hu
    obtain ⟨c', hc0, hcp, hcx⟩ := exists_child_of_desc (combDesc_zero u) hu
    obtain ⟨i, h1, h2, rfl⟩ := hchild c' hc0 hcp
    exact hgd i h1 h2 u hcx
  · intro s hs'
    have : G.rotorWalk σ 0 s ∈ CombVis G ρ k 0 r (G.deg 0) := by
      rw [← hvis]
      exact ⟨s, hs', rfl⟩
    rw [hW] at this
    exact this

/-- The first `n` circuits, by induction on the circuit (`chapter-rotor-basic.tex` lines 2181-2186 and 2198-2200): at `T(k)` the walker is at the root,
the root rotor is back to its initial value, every vertex has the rotor `CombGood (k + 1)`, the circuit range is `H_k`, and `T(k)`
is the sum of the lengths `2 (#H_i - 1)`. -/
theorem comb_circuits_aux (hG : IsCombMechanism G) (n : ℕ) (hF : {x | G.combLabel ρ x ≤ n}.Finite) :
    ∀ k, k ≤ n → ∃ t : ℕ, G.circuitTime ρ 0 k = t ∧ G.rotorWalk ρ 0 t = 0 ∧ G.rt (G.rotorAt ρ 0 t) 0 = G.rt ρ 0 ∧
      (∀ u, u ≠ 0 → CombGood G ρ (k + 1) (G.rotorAt ρ 0 t) u) ∧ G.circuitRange ρ 0 k = {x | G.combLabel ρ x ≤ k} ∧
      t = 2 * ∑ i ∈ Finset.Icc 1 k, ({x | G.combLabel ρ x ≤ i}.ncard - 1) ∧
      (∀ s, s ≤ t → G.combLabel ρ (G.rotorWalk ρ 0 s) ≤ k) := by
  have hdeg : 1 ≤ G.deg 0 := Fin.pos (G.rt ρ 0)
  have hlab0 : G.combLabel ρ 0 = 0 := by simp [Digraph.combLabel]
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, by simpa using G.circuitTime_zero ρ 0, rfl, rfl, ?_, ?_, by simp, ?_⟩
    · intro u hu
      exact ⟨fun h => absurd h (by have := one_le_combLabel G ρ hu; omega), fun _ => rfl⟩
    · ext x
      show x ∈ ({0} : Set (Fin d → ℤ)) ↔ _
      rw [Set.mem_singleton_iff]
      constructor
      · rintro rfl
        simp [hlab0]
      · intro hx
        by_contra hx0
        have := one_le_combLabel G ρ hx0
        simp only [Set.mem_setOf_eq] at hx
        omega
    · intro s hs
      obtain rfl : s = 0 := by omega
      show G.combLabel ρ 0 ≤ 0
      omega
  | succ k ih =>
    intro hkn
    obtain ⟨t, hT, hw, hr0, hgd, hrange, hsum, hvis⟩ := ih (by omega)
    have hFk : {x | G.combLabel ρ x ≤ k + 1}.Finite := hF.subset fun x hx => le_trans hx hkn
    obtain ⟨m, hm, hTm, hrg, hr1, hgd1, hvis1⟩ := comb_first_circuit G ρ hG (k + 1) (by omega) hFk (G.rotorAt ρ 0 t) hr0 hgd
    have hne : 1 ≤ {x | G.combLabel ρ x ≤ k + 1}.ncard := by
      rw [Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero hFk]
      intro h
      have : (0 : Fin d → ℤ) ∈ {x | G.combLabel ρ x ≤ k + 1} := by simp [hlab0]
      rw [h] at this
      exact this
    refine ⟨t + m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [G.circuitTime_succ ρ 0 hdeg k t hT, hTm]
      rfl
    · rw [G.rotorWalk_add' ρ 0 t 0 hw m]
      exact (G.isCircuitEnd_of_circuitTime_eq _ 0 1 m hTm).1.1
    · rw [G.rotorAt_add' ρ 0 t 0 hw m]
      exact hr1
    · rw [G.rotorAt_add' ρ 0 t 0 hw m]
      exact hgd1
    · rw [G.circuitRange_succ ρ 0 hdeg k t hT]
      exact hrg
    · rw [Finset.sum_Icc_succ_top (by omega), hsum]
      omega
    · intro s hs
      by_cases hst : s ≤ t
      · exact (hvis s hst).trans (by omega)
      · obtain ⟨s', rfl⟩ : ∃ s', s = t + s' := ⟨s - t, by omega⟩
        rw [G.rotorWalk_add' ρ 0 t 0 hw s']
        exact hvis1 s' (by omega)

end Loop

/-- `l.comb-circuits` (`chapter-rotor-basic.tex` statement lines 2160-2178, proof lines 2180-2201). -/
theorem comb_circuits {d : ℕ} (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G)
    (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (n : ℕ) (hF : {x | G.combLabel ρ x ≤ n}.Finite) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n → G.circuitTime ρ 0 k < ⊤) ∧
    (∀ k : ℕ, k ≤ n → G.circuitRange ρ 0 k = {x | G.combLabel ρ x ≤ k}) ∧
    (∀ x : Fin d → ℤ, x ≠ 0 → x ∈ G.rotorRange ρ 0 (G.circuitTime ρ 0 n).toNat →
      G.head x (G.rotorAt ρ 0 (G.circuitTime ρ 0 n).toNat ⟨x, by simp⟩) = combPar x) ∧
    G.circuitTime ρ 0 n = ((2 * ∑ k ∈ Finset.Icc 1 n, ((G.circuitRange ρ 0 k).ncard - 1) : ℕ) : ℕ∞) := by
  have aux := comb_circuits_aux G ρ hG n hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ hk
    obtain ⟨t, hT, -⟩ := aux k hk
    rw [hT]
    exact ENat.coe_lt_top t
  · intro k hk
    obtain ⟨_, -, -, -, -, h, -⟩ := aux k hk
    exact h
  · intro x hx hxr
    obtain ⟨t, hT, -, -, hgd, -, -, hvis⟩ := aux n le_rfl
    rw [hT, ENat.toNat_coe] at hxr ⊢
    obtain ⟨s, hs, rfl⟩ := hxr
    have hlab := hvis s hs
    exact (hgd _ hx).1 (by omega)
  · obtain ⟨t, hT, -, -, -, -, hsum, -⟩ := aux n le_rfl
    rw [hT, hsum]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨_, -, -, -, -, h, -⟩ := aux k (Finset.mem_Icc.1 hk).2
    rw [h]

end LaplacianGrowth
