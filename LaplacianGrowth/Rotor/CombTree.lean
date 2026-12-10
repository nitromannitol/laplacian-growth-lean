import LaplacianGrowth.Rotor.Comb

/-!
# The comb is a tree, and the recursion for its labels

`chapter-rotor-basic.tex` at `65beea4`, lines 2099-2111 (the comb is a tree with root `0` and parent map `combPar`, the distance
from `0` to `x` is `‖x‖₁`) and 2144-2150 (the labels `h`, nondecreasing along paths away from the root).
-/

namespace LaplacianGrowth

variable {d : ℕ}

theorem combPar_zero : combPar (0 : Fin d → ℤ) = 0 := by
  unfold combPar
  rw [dif_neg (by simp)]

theorem combPar_spec {x : Fin d → ℤ} (hx : x ≠ 0) :
    ∃ j, x j ≠ 0 ∧ combPar x = Function.update x j (x j - Int.sign (x j)) := by
  classical
  have h : ∃ j, x j ≠ 0 := by
    by_contra hc
    exact hx (funext fun j => by simpa using not_exists.1 hc j)
  have hm := Finset.max'_mem (Finset.univ.filter fun j => x j ≠ 0) (by obtain ⟨j, hj⟩ := h; exact ⟨j, by simpa using hj⟩)
  refine ⟨combIdx x h, by simpa [combIdx] using hm, ?_⟩
  unfold combPar
  rw [dif_pos h]

theorem combDist_eq_zero_iff (x : Fin d → ℤ) : combDist x = 0 ↔ x = 0 := by
  unfold combDist
  rw [Int.toNat_eq_zero]
  constructor
  · intro h
    have hs : ∑ j, |x j| = 0 := le_antisymm h (Finset.sum_nonneg fun j _ => abs_nonneg (x j))
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (x j))] at hs
    funext j
    simpa using hs j (Finset.mem_univ j)
  · rintro rfl
    simp

theorem combDist_zero : combDist (0 : Fin d → ℤ) = 0 := (combDist_eq_zero_iff _).2 rfl

theorem combDist_par (x : Fin d → ℤ) : combDist (combPar x) = combDist x - 1 := by
  by_cases hx : x = 0
  · subst hx
    rw [combPar_zero]
    simp [combDist_zero]
  obtain ⟨j, hj, hp⟩ := combPar_spec hx
  have hsum : ∑ i, |(combPar x) i| + 1 = ∑ i, |x i| := by
    rw [hp]
    have h1 : ∀ i, |(Function.update x j (x j - Int.sign (x j))) i| =
        Function.update (fun i => |x i|) j |x j - Int.sign (x j)| i := fun i => by
      rw [Function.apply_update (fun _ (a : ℤ) => |a|)]
    simp_rw [h1]
    rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have h2 : |x j - Int.sign (x j)| + 1 = |x j| := by
      rcases lt_or_gt_of_ne hj with hneg | hpos
      · rw [Int.sign_eq_neg_one_of_neg hneg, abs_of_neg hneg, abs_of_nonpos (by omega)]
        ring
      · rw [Int.sign_eq_one_of_pos hpos, abs_of_pos hpos, abs_of_nonneg (by omega)]
        ring
    have h3 : (Finset.univ \ {j} : Finset (Fin d)) = Finset.univ.erase j := by
      ext; simp
    rw [h3]
    linarith
  unfold combDist
  have h0 : 0 ≤ ∑ i, |(combPar x) i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  omega

theorem combDist_pos {x : Fin d → ℤ} (hx : x ≠ 0) : 1 ≤ combDist x := by
  have := (combDist_eq_zero_iff x).not.2 hx
  omega

theorem combDist_succ_of_par {c v : Fin d → ℤ} (hc : c ≠ 0) (hp : combPar c = v) : combDist c = combDist v + 1 := by
  have h1 := combDist_par c
  have h2 := combDist_pos hc
  rw [hp] at h1
  omega

theorem combDist_iterate_par (u : Fin d → ℤ) (m : ℕ) : combDist (combPar^[m] u) = combDist u - m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', combDist_par, ih]; omega

/-- `u` lies in the subtree of `v`: `v` is an ancestor of `u` (or `u` itself). -/
def CombDesc (v u : Fin d → ℤ) : Prop := ∃ m : ℕ, combPar^[m] u = v

theorem CombDesc.refl (v : Fin d → ℤ) : CombDesc v v := ⟨0, rfl⟩

theorem CombDesc.of_par {c v u : Fin d → ℤ} (hc : combPar c = v) (h : CombDesc c u) : CombDesc v u := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, hc]⟩

theorem not_combDesc_zero {c : Fin d → ℤ} (hc : c ≠ 0) : ¬ CombDesc c 0 := by
  rintro ⟨m, hm⟩
  rw [Function.iterate_fixed combPar_zero] at hm
  exact hc hm.symm

theorem CombDesc.dist_le {v u : Fin d → ℤ} (h : CombDesc v u) : combDist v ≤ combDist u := by
  obtain ⟨m, hm⟩ := h
  have := combDist_iterate_par u m
  rw [hm] at this
  omega

/-- A vertex `u ≠ v` of the subtree of `v` lies in the subtree of a child of `v`. -/
theorem exists_child_of_desc {v u : Fin d → ℤ} (h : CombDesc v u) (hne : u ≠ v) :
    ∃ c, c ≠ 0 ∧ combPar c = v ∧ CombDesc c u := by
  obtain ⟨m, hm⟩ := h
  by_cases hv : v = 0
  · subst hv
    have hu : 1 ≤ combDist u := combDist_pos hne
    refine ⟨combPar^[combDist u - 1] u, ?_, ?_, ⟨_, rfl⟩⟩
    · intro h0
      have := combDist_iterate_par u (combDist u - 1)
      rw [h0, combDist_zero] at this
      omega
    · rw [← Function.iterate_succ_apply' combPar, ← combDist_eq_zero_iff,
        combDist_iterate_par]
      omega
  · have hm0 : m ≠ 0 := by
      rintro rfl
      exact hne hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    refine ⟨combPar^[m'] u, ?_, ?_, ⟨_, rfl⟩⟩
    · intro h0
      rw [Function.iterate_succ_apply', h0, combPar_zero] at hm
      exact hv hm.symm
    · rw [← Function.iterate_succ_apply' combPar]
      exact hm

/-- The subtrees of two distinct children are disjoint. -/
theorem combDesc_disjoint {v c c' u : Fin d → ℤ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hp : combPar c = v)
    (hp' : combPar c' = v) (h : CombDesc c u) (h' : CombDesc c' u) : c = c' := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  have e1 := combDist_iterate_par u m
  have e2 := combDist_iterate_par u m'
  rw [hm] at e1
  rw [hm'] at e2
  have f1 := combDist_succ_of_par hc hp
  have f2 := combDist_succ_of_par hc' hp'
  have : m = m' := by omega
  rw [← hm, ← hm', this]

/-! ### Labels -/

theorem combLabel_of_par_eq_zero (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) {x : Fin d → ℤ}
    (hx : x ≠ 0) (hp : combPar x = 0) : G.combLabel ρ x = 1 := by
  have h1 : combDist x = 1 := by
    have := combDist_succ_of_par hx hp
    rw [combDist_zero] at this
    exact this
  unfold Digraph.combLabel
  rw [if_neg hx, h1]
  simp

theorem one_le_combLabel (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) {x : Fin d → ℤ}
    (hx : x ≠ 0) : 1 ≤ G.combLabel ρ x := by
  unfold Digraph.combLabel
  rw [if_neg hx]
  omega

open Classical in
theorem combLabel_succ (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) {x : Fin d → ℤ}
    (hx : x ≠ 0) (hp : combPar x ≠ 0) :
    G.combLabel ρ x = G.combLabel ρ (combPar x) +
      (if G.EdgePrecedes ρ (combPar x) (combPar (combPar x)) x then 1 else 0) := by
  have hr : combDist (combPar x) + 1 = combDist x := (combDist_succ_of_par hx rfl).symm
  have hr2 : 1 ≤ combDist (combPar x) := combDist_pos hp
  generalize hdx : combDist (combPar x) = s at hr hr2
  unfold Digraph.combLabel
  rw [if_neg hx, if_neg hp, hdx, ← hr, Finset.sum_Ico_succ_top hr2, add_assoc]
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Ico.1 hi
    have e1 : s + 1 - i = (s - i) + 1 := by omega
    have e2 : s + 1 - (i - 1) = (s - (i - 1)) + 1 := by omega
    have e3 : s + 1 - (i + 1) = (s - (i + 1)) + 1 := by omega
    simp only [e1, e2, e3, Function.iterate_succ_apply]
  · have e1 : s + 1 - s = 1 := by omega
    have e2 : s + 1 - (s - 1) = 2 := by omega
    have e3 : s + 1 - (s + 1) = 0 := by omega
    simp only [e1, e2, e3, Function.iterate_one, Function.iterate_zero, id_eq]
    rfl

theorem combLabel_par_le (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (x : Fin d → ℤ) :
    G.combLabel ρ (combPar x) ≤ G.combLabel ρ x := by
  by_cases hx : x = 0
  · subst hx
    rw [combPar_zero]
  by_cases hp : combPar x = 0
  · rw [hp]
    simp [Digraph.combLabel]
  · rw [combLabel_succ G ρ hx hp]
    omega

theorem combLabel_le_of_desc (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) {c u : Fin d → ℤ}
    (h : CombDesc c u) : G.combLabel ρ c ≤ G.combLabel ρ u := by
  obtain ⟨m, hm⟩ := h
  subst hm
  induction m generalizing u with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (ih).trans (combLabel_par_le G ρ u)

end LaplacianGrowth
