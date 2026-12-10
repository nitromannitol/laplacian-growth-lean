import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Rotor.Basic

/-!
# Divisible toppling: `σ_k = σ + Δu_k` and the odometer update

`divisible-foundations.tex` (book pin `65beea4`), lines 37-70. The net change of mass is `σ_k - σ = Δu_k`, and toppling `x`
raises the odometer at `x` from `u(x)` to `max{u(x), (1/deg x) ∑_{y∼x} u(y) + ζ(x)}` (eq. `odometer-update`), a map that is nondecreasing in `u`
and fixes `u(x)` exactly when `(σ + Δu)(x) ≤ 1`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
theorem laplacian_add (f g : V → ℝ) : G.laplacian (f + g) = G.laplacian f + G.laplacian g := by
  funext x
  simp only [laplacian, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq V] in
theorem laplacian_smul (c : ℝ) (f : V → ℝ) : G.laplacian (c • f) = c • G.laplacian f := by
  funext x
  simp only [laplacian, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq V] in
theorem laplacian_zero : G.laplacian 0 = 0 := by
  funext x
  simp [laplacian]

omit [DecidableEq V] in
/-- `Δf(x) = ∑_{y∼x} f(y) - deg(x) f(x)`. -/
theorem laplacian_apply_eq (f : V → ℝ) (x : V) :
    G.laplacian f x = ∑ i : Fin (G.deg x), f (G.head x i) - G.deg x * f x := by
  simp only [laplacian]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Book lines 44-51: the net change of mass is `σ_k - σ = Δu_k`. -/
theorem divConfig_eq (σ : V → ℝ) (v : ℕ → V) (k : ℕ) :
    G.divConfig σ v k = σ + G.laplacian (G.divOdometer σ v k) := by
  induction k with
  | zero => simp [divConfig, divOdometer, laplacian_zero]
  | succ k ih =>
    have hodo : G.divOdometer σ v (k + 1) = G.divOdometer σ v k +
        (max (G.divConfig σ v k (v k) - 1) 0 / G.deg (v k)) • Pi.single (v k) 1 := by
      unfold divOdometer
      rw [Finset.sum_range_succ]
    rw [hodo, laplacian_add, laplacian_smul, ← add_assoc, ← ih]
    rfl

theorem divOdometer_succ (σ : V → ℝ) (v : ℕ → V) (k : ℕ) :
    G.divOdometer σ v (k + 1) =
      G.divOdometer σ v k + (max (G.divConfig σ v k (v k) - 1) 0 / G.deg (v k)) • Pi.single (v k) 1 := by
  unfold divOdometer
  rw [Finset.sum_range_succ]

theorem divOdometer_succ_of_ne (σ : V → ℝ) (v : ℕ → V) (k : ℕ) (y : V) (hy : y ≠ v k) :
    G.divOdometer σ v (k + 1) y = G.divOdometer σ v k y := by
  rw [divOdometer_succ, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hy, smul_zero, add_zero]

/-- Each toppling adds a nonnegative multiple of `δ_{v k}` to the odometer. -/
theorem divTop_term_nonneg (σ : V → ℝ) (v : ℕ → V) (k : ℕ) :
    0 ≤ (max (G.divConfig σ v k (v k) - 1) 0 / G.deg (v k)) • Pi.single (v k) (1 : ℝ) := by
  have hc : 0 ≤ max (G.divConfig σ v k (v k) - 1) 0 / G.deg (v k) :=
    div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  refine Pi.le_def.2 fun y => ?_
  by_cases hy : y = v k
  · subst hy
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact hc
  · simp [Pi.single_eq_of_ne hy]

theorem divOdometer_nonneg (σ : V → ℝ) (v : ℕ → V) (k : ℕ) : 0 ≤ G.divOdometer σ v k := by
  induction k with
  | zero => simp [divOdometer]
  | succ k ih =>
    rw [divOdometer_succ]
    exact add_nonneg ih (divTop_term_nonneg G σ v k)

theorem divOdometer_mono (σ : V → ℝ) (v : ℕ → V) : Monotone (G.divOdometer σ v) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [divOdometer_succ]
  exact le_add_of_nonneg_right (divTop_term_nonneg G σ v k)

/-- The new odometer value at `x` when `x` topples with current odometer `u` (book eq. `odometer-update`). -/
noncomputable def divUpdate (σ u : V → ℝ) (x : V) : ℝ :=
  max (u x) ((∑ i : Fin (G.deg x), u (G.head x i)) / G.deg x + (σ x - 1) / G.deg x)

/-- Algebra of one update: for `D > 0`, `a + (t + (S - D a) - 1)_+ / D = max{a, S/D + (t - 1)/D}`. -/
theorem divTop_alg (a S t D : ℝ) (hD : 0 < D) :
    a + max (t + (S - D * a) - 1) 0 / D = max a (S / D + (t - 1) / D) := by
  have hD' : D ≠ 0 := hD.ne'
  have hid : S / D + (t - 1) / D = a + (t + (S - D * a) - 1) / D := by
    field_simp
    ring
  rw [hid]
  rcases le_total (t + (S - D * a) - 1) 0 with h | h
  · have hX : (t + (S - D * a) - 1) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hD.le
    rw [max_eq_right h, zero_div, add_zero,
      max_eq_left (show a + (t + (S - D * a) - 1) / D ≤ a by linarith)]
  · have hX : 0 ≤ (t + (S - D * a) - 1) / D := div_nonneg h hD.le
    rw [max_eq_left h, max_eq_right (show a ≤ a + (t + (S - D * a) - 1) / D by linarith)]

/-- Book eq. `odometer-update`: toppling `v k` raises the odometer at `v k` to `divUpdate`. -/
theorem divOdometer_succ_self (σ : V → ℝ) (v : ℕ → V) (k : ℕ) (hdeg : 1 ≤ G.deg (v k)) :
    G.divOdometer σ v (k + 1) (v k) = G.divUpdate σ (G.divOdometer σ v k) (v k) := by
  have hD : (0 : ℝ) < G.deg (v k) := Nat.cast_pos.mpr (by omega)
  rw [divOdometer_succ, divUpdate, divConfig_eq]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, laplacian_apply_eq]
  exact divTop_alg _ _ _ _ hD

omit [DecidableEq V] in
/-- The update is nondecreasing in each value of `u` (book lines 68-69). -/
theorem divUpdate_mono (σ : V → ℝ) {u u' : V → ℝ} (h : u ≤ u') (x : V) : G.divUpdate σ u x ≤ G.divUpdate σ u' x := by
  unfold divUpdate
  refine max_le_max (h x) (add_le_add ?_ le_rfl)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h _) (Nat.cast_nonneg _)

omit [DecidableEq V] in
/-- The update fixes `u(x)` exactly when `(σ + Δu)(x) ≤ 1` (book lines 69-70). -/
theorem divUpdate_eq_iff (σ u : V → ℝ) (x : V) (hdeg : 1 ≤ G.deg x) :
    G.divUpdate σ u x = u x ↔ (σ + G.laplacian u) x ≤ 1 := by
  have hD : (0 : ℝ) < G.deg x := Nat.cast_pos.mpr (by omega)
  rw [divUpdate, max_eq_left_iff, Pi.add_apply, laplacian_apply_eq, ← add_div, div_le_iff₀ hD]
  constructor <;> intro h <;> linarith

/-- Algebra of one stable toppling: `d - (d - 1)_+ = min d 1 ≤ 1`. -/
theorem divTop_stable_alg (d D : ℝ) (hD : 0 < D) : d + max (d - 1) 0 / D * -D ≤ 1 := by
  have h1 : max (d - 1) 0 / D * -D = -max (d - 1) 0 := by
    rw [mul_neg, div_mul_cancel₀ _ hD.ne']
  rw [h1]
  rcases le_total (d - 1) 0 with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- After toppling `x = v k` in a graph without loops, `σ_{k+1}(x) ≤ 1`. -/
theorem divConfig_succ_self_le (hsimple : G.IsSimple) (σ : V → ℝ) (v : ℕ → V) (k : ℕ) (hdeg : 1 ≤ G.deg (v k)) :
    G.divConfig σ v (k + 1) (v k) ≤ 1 := by
  have hD : (0 : ℝ) < G.deg (v k) := Nat.cast_pos.mpr (by omega)
  have hz : ∀ i : Fin (G.deg (v k)), (Pi.single (v k) (1 : ℝ) : V → ℝ) (G.head (v k) i) = 0 :=
    fun i => Pi.single_eq_of_ne (hsimple.1 (v k) i) _
  have hL : G.laplacian (Pi.single (v k) (1 : ℝ) : V → ℝ) (v k) = -(G.deg (v k) : ℝ) := by
    rw [laplacian_apply_eq]
    simp only [hz, Finset.sum_const_zero, Pi.single_eq_same]
    ring
  simp only [divConfig, divTopple, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hL]
  exact divTop_stable_alg _ _ hD

end LaplacianGrowth.Digraph
