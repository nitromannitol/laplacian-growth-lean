import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Divisible.Toppling
import LaplacianGrowth.Rotor.Recurrence

/-!
# Parallel toppling: the update rule and the mass bound (`E.parallel.formal`, `l.recursion`)

`chapter-divisible-sandpile.tex`, lines 387-435 and 687-716.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Algebra for `l.recursion`: `max{a, 0, b} = max{0, b}` when `a ≤ b` (book line 713). -/
theorem par_max_absorb (a b : ℝ) (h : a ≤ b) : max (max a 0) b = max b 0 :=
  le_antisymm (max_le (max_le (h.trans (le_max_left _ _)) (le_max_right _ _)) (le_max_left _ _))
    (max_le (le_max_right _ _) ((le_max_right a 0).trans (le_max_left _ _)))

omit [DecidableEq V] in
theorem parallelOdometer_nonneg (σ : V → ℝ) (k : ℕ) : 0 ≤ G.parallelOdometer σ k := by
  induction k with
  | zero => simp [parallelOdometer]
  | succ k ih =>
    refine Pi.le_def.2 fun v => ?_
    simp only [parallelOdometer, Pi.zero_apply]
    exact add_nonneg (ih v) (div_nonneg (le_max_right _ _) (Nat.cast_nonneg _))

omit [DecidableEq V] in
theorem parallelOdometer_mono (σ : V → ℝ) : Monotone (G.parallelOdometer σ) := by
  refine monotone_nat_of_le_succ fun k => ?_
  refine Pi.le_def.2 fun v => ?_
  simp only [parallelOdometer]
  exact le_add_of_nonneg_right (div_nonneg (le_max_right _ _) (Nat.cast_nonneg _))

omit [DecidableEq V] in
/-- Book eq. `parallel-update-max`: the update rule `eq:odometer-update` applied at all vertices at once. -/
theorem parallelOdometer_succ_eq_max (σ : V → ℝ) (k : ℕ) (x : V) (hdeg : 1 ≤ G.deg x) :
    G.parallelOdometer σ (k + 1) x = max (G.parallelOdometer σ k x)
      ((∑ i : Fin (G.deg x), G.parallelOdometer σ k (G.head x i)) / G.deg x + (σ x - 1) / G.deg x) := by
  have hD : (0 : ℝ) < G.deg x := Nat.cast_pos.mpr (by omega)
  simp only [parallelOdometer]
  rw [laplacian_apply_eq]
  exact divTop_alg _ _ _ _ hD

omit [DecidableEq V] in
/-- `l.recursion` (line 687, proof 699-716). -/
theorem parallelOdometer_succ_eq_posPart (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (n : ℕ) (x : V) :
    G.parallelOdometer σ (n + 1) x =
      max ((∑ i : Fin (G.deg x), G.parallelOdometer σ n (G.head x i)) / G.deg x + (σ x - 1) / G.deg x) 0 := by
  induction n with
  | zero =>
    rw [G.parallelOdometer_succ_eq_max σ 0 x (hdeg x), max_comm]
    simp [parallelOdometer]
  | succ n ih =>
    rw [G.parallelOdometer_succ_eq_max σ (n + 1) x (hdeg x), ih]
    refine par_max_absorb _ _ (add_le_add ?_ le_rfl)
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => G.parallelOdometer_mono σ (Nat.le_succ n) (G.head x i)) (Nat.cast_nonneg _)

/-- Algebra for `parallel-mass-lower`: `a - (a - 1)_+ = min {a, 1}`. -/
theorem par_sub_max_eq_min (a : ℝ) : a - max (a - 1) 0 = min a 1 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right (show a - 1 ≤ 0 by linarith), min_eq_left h, sub_zero]
  · rw [max_eq_left (show 0 ≤ a - 1 by linarith), min_eq_right h]
    ring

omit [DecidableEq V] in
/-- Book eq. `parallel-mass-lower`: each vertex keeps `min {σ_k(v), 1}` and receives `(σ_k(y) - 1)_+ / deg y` from each
neighbour `y`. -/
theorem parallelConfig_succ (_hs : G.IsSimple) (_hsym : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (k : ℕ) (v : V) :
    σ v + G.laplacian (G.parallelOdometer σ (k + 1)) v =
      min (σ v + G.laplacian (G.parallelOdometer σ k) v) 1 +
        ∑ i : Fin (G.deg v), max (σ (G.head v i) + G.laplacian (G.parallelOdometer σ k) (G.head v i) - 1) 0 /
          G.deg (G.head v i) := by
  have hD' : (G.deg v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg v; omega)
  have hsucc : ∀ x, G.parallelOdometer σ (k + 1) x = G.parallelOdometer σ k x +
      max (σ x + G.laplacian (G.parallelOdometer σ k) x - 1) 0 / G.deg x := fun x => rfl
  -- Δ of the new odometer: the sum over out-neighbours of the increments, minus `deg v` times the increment at `v`.
  have hL : G.laplacian (G.parallelOdometer σ (k + 1)) v = G.laplacian (G.parallelOdometer σ k) v +
      (∑ i : Fin (G.deg v), max (σ (G.head v i) + G.laplacian (G.parallelOdometer σ k) (G.head v i) - 1) 0 /
          G.deg (G.head v i)) -
        G.deg v * (max (σ v + G.laplacian (G.parallelOdometer σ k) v - 1) 0 / G.deg v) := by
    simp only [laplacian_apply_eq, hsucc, Finset.sum_add_distrib]
    ring
  -- `deg v * ((σ_k(v) - 1)_+ / deg v) = (σ_k(v) - 1)_+`
  have hdv : (G.deg v : ℝ) * (max (σ v + G.laplacian (G.parallelOdometer σ k) v - 1) 0 / G.deg v) =
      max (σ v + G.laplacian (G.parallelOdometer σ k) v - 1) 0 := by
    field_simp
  have hmin := par_sub_max_eq_min (σ v + G.laplacian (G.parallelOdometer σ k) v)
  linarith [hL, hdv, hmin]

omit [DecidableEq V] in
/-- Book lines 433-434: `σ^U_k ≥ min {σ, 1}`. -/
theorem min_le_parallelConfig (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (k : ℕ) (v : V) :
    min (σ v) 1 ≤ σ v + G.laplacian (G.parallelOdometer σ k) v := by
  induction k generalizing v with
  | zero =>
    have h0 : G.laplacian (G.parallelOdometer σ 0) v = 0 := by
      simp [parallelOdometer, laplacian_zero]
    rw [h0, add_zero]
    exact min_le_left (σ v) 1
  | succ k ih =>
    rw [G.parallelConfig_succ hs hsym hdeg σ k v]
    have hnn : 0 ≤ ∑ i : Fin (G.deg v), max (σ (G.head v i) + G.laplacian (G.parallelOdometer σ k) (G.head v i) - 1) 0 /
        G.deg (G.head v i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
    have h1 : min (min (σ v) 1) 1 ≤ min (σ v + G.laplacian (G.parallelOdometer σ k) v) 1 :=
      min_le_min (ih v) le_rfl
    rw [min_eq_left (min_le_right (σ v) 1)] at h1
    linarith

end LaplacianGrowth.Digraph
