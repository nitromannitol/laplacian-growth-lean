import LaplacianGrowth.Potential.PotentialKernel
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exercise `x.2dreturn`, parts (a) and (b)

`chapter-discrete-potential-theory.tex` line 2903; solution `chapter-solutions.tex`, lines 2109-2141. The proof follows
the solution step by step:

* lines 2110-2121: `U` and `V` are independent one-dimensional simple random walks (`eq:rotated-walks`), so
  `P{X_{2k} = 0} = b_k²` with `b_k = binom(2k, k) 2^{-2k}`: `walk_sq`, `bb_binom`;
* lines 2121-2124: `I_m = ∫_0^{π/2} cos^m`, `(m + 1) I_{m+1} = m I_{m-1}` by integration by parts, `I_0 = π/2`, `I_1 = 1`,
  and `b_k = (2/π) I_{2k}`: `II`, `II_succ_succ`, `II_zero`, `II_one`, `bb_succ_mul`, `bb_eq_II`;
* lines 2124-2126: `(m + 1) I_m I_{m+1}` does not depend on `m`, so `I_m I_{m+1} = π / (2(m + 1))`: `II_mul`;
* lines 2126-2136: `I_m` decreases in `m`, so `1/(π(k + 1/2)) ≤ b_k² ≤ 1/(πk)` for `k ≥ 1`: `II_succ_le`, `bb_sq_bounds`,
  `bb_sq_le`;
* lines 2137-2138: `P{X_{2k} = 0} = 1/(πk) + O(k^{-2})`: `return_prob_estimate` (constant `1`);
* lines 2140-2141: the walk returns only at even times, and the estimate is summed: `walk_odd`, `return_sum_estimate`
  (FILL: `log n ≤ ∑_{m ≤ n} 1/m ≤ 1 + log n` and `∑_{m ≤ n} 1/m² ≤ 2`; constant `4`).
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace LaplacianGrowth.ExercisesDiagonalReturn

open LaplacianGrowth.DiagonalPotential

/-! ### `P{X_{2k} = 0} = b_k²` (solution lines 2110-2121) -/

/-- `P{X_{2k} = 0} = b_k²`: `X_{2k} = 0` if and only if `U_{2k} = V_{2k} = 0`, and `U`, `V` are independent
(`eq:rotated-walks`). -/
theorem walk_sq (k : ℕ) :
    (driverLaw {ω : ℕ → ℝ | (zd 2).walkPath 0 ω (2 * k) = 0}).toReal = bb k ^ 2 := by
  rw [walk_prob, sub_zero]
  simp only [rot, Pi.zero_apply, add_zero, sub_zero, bb]
  ring

/-- The walk is at the origin only at even times (solution line 2140). -/
theorem walk_odd (k : ℕ) (hk : k % 2 = 1) :
    (driverLaw {ω : ℕ → ℝ | (zd 2).walkPath 0 ω k = 0}).toReal = 0 := by
  rw [walk_prob, sub_zero]
  simp only [rot, Pi.zero_apply, add_zero, sub_zero]
  rw [srw_parity k 0 (by omega), mul_zero]

/-- `b_k = binom(2k, k) 2^{-2k}` (solution line 2117). -/
theorem bb_binom (k : ℕ) : bb k = (Nat.centralBinom k : ℝ) / 4 ^ k := by
  rw [bb_eq_pp]
  have h := PotentialKernel.pp_choose k 0
  simpa [Nat.centralBinom_eq_two_mul_choose] using h

/-- `(2k + 2) b_{k+1} = (2k + 1) b_k`, from the binomial coefficients. FILL (minimal): the ratio of consecutive central
binomial coefficients, which the solution uses without writing it when it compares `b_k` with `(2/π) I_{2k}`. -/
theorem bb_succ_mul (k : ℕ) : (2 * (k : ℝ) + 2) * bb (k + 1) = (2 * (k : ℝ) + 1) * bb k := by
  rw [bb_binom, bb_binom, pow_succ]
  have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) = 2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hc : (0 : ℝ) < 4 ^ k := by positivity
  generalize (4 : ℝ) ^ k = c at hc ⊢
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff (by positivity) hc.ne']
  linear_combination (2 * c) * h

/-! ### The integrals `I_m` (solution lines 2121-2126) -/

/-- `I_m = ∫_0^{π/2} cos^m t dt` (solution line 2122). -/
noncomputable def II (m : ℕ) : ℝ := ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t ^ m

theorem II_zero : II 0 = Real.pi / 2 := by simp [II]

theorem II_one : II 1 = 1 := by simp [II]

/-- `(m + 1) I_{m+1} = m I_{m-1}`, by integration by parts (solution line 2123), written with `m = n + 1`. -/
theorem II_succ_succ (n : ℕ) : ((n : ℝ) + 2) * II (n + 2) = ((n : ℝ) + 1) * II n := by
  have h : II (n + 2) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * II n := by
    unfold II
    rw [integral_cos_pow]
    simp
  have hy : ((n : ℝ) + 2) * ((n : ℝ) + 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [h]
  linear_combination (((n : ℝ) + 1) * II n) * hy

/-- `b_k = (2/π) I_{2k}` (solution line 2124), written as `π b_k = 2 I_{2k}`. -/
theorem bb_eq_II (k : ℕ) : Real.pi * bb k = 2 * II (2 * k) := by
  induction k with
  | zero =>
    rw [bb_zero, Nat.mul_zero, II_zero]
    ring
  | succ k ih =>
    have h1 := bb_succ_mul k
    have h2 : (2 * (k : ℝ) + 2) * II (2 * k + 2) = (2 * (k : ℝ) + 1) * II (2 * k) := by
      have := II_succ_succ (2 * k)
      push_cast at this
      exact this
    have hpos : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e]
    refine mul_left_cancel₀ hpos ?_
    linear_combination Real.pi * h1 + (2 * (k : ℝ) + 1) * ih - 2 * h2

/-- `(m + 1) I_m I_{m+1}` does not depend on `m`, so `I_m I_{m+1} = π / (2(m + 1))` (solution lines 2124-2126). -/
theorem II_mul (m : ℕ) : ((m : ℝ) + 1) * (II m * II (m + 1)) = Real.pi / 2 := by
  induction m with
  | zero => simp [II_zero, II_one]
  | succ m ih =>
    have h := II_succ_succ m
    push_cast
    linear_combination ih + II (m + 1) * h

theorem II_nonneg (m : ℕ) : 0 ≤ II m :=
  intervalIntegral.integral_nonneg (by positivity) fun t ht =>
    pow_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos]) ht.2) m

/-- `I_m` decreases in `m` (solution line 2126). -/
theorem II_succ_le (m : ℕ) : II (m + 1) ≤ II m := by
  unfold II
  refine intervalIntegral.integral_mono_on (by positivity) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  have h0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos]) ht.2
  exact pow_le_pow_of_le_one h0 (Real.cos_le_one t) (Nat.le_succ m)

/-! ### The bounds on `b_k²` (solution lines 2126-2138) -/

/-- `I_{2k} I_{2k+1} ≤ I_{2k}² ≤ I_{2k-1} I_{2k}` (solution line 2127), for `k = j + 1`, multiplied out. -/
theorem bb_sq_bounds (j : ℕ) :
    Real.pi ≤ (Real.pi * bb (j + 1)) ^ 2 * ((j : ℝ) + 1 + 1 / 2) ∧
      (Real.pi * bb (j + 1)) ^ 2 * ((j : ℝ) + 1) ≤ Real.pi := by
  have hb : Real.pi * bb (j + 1) = 2 * II (2 * j + 2) := bb_eq_II (j + 1)
  have h1 := II_mul (2 * j + 2)
  have h2 : (((2 * j + 1 : ℕ) : ℝ) + 1) * (II (2 * j + 1) * II (2 * j + 2)) = Real.pi / 2 := II_mul (2 * j + 1)
  push_cast at h1 h2
  have hA0 := II_nonneg (2 * j + 2)
  have hBA : II (2 * j + 2 + 1) ≤ II (2 * j + 2) := II_succ_le (2 * j + 2)
  have hAC : II (2 * j + 2) ≤ II (2 * j + 1) := II_succ_le (2 * j + 1)
  have t1 : II (2 * j + 2) * II (2 * j + 2 + 1) ≤ II (2 * j + 2) * II (2 * j + 2) :=
    mul_le_mul_of_nonneg_left hBA hA0
  have t2 : (2 * (j : ℝ) + 2 + 1) * (II (2 * j + 2) * II (2 * j + 2 + 1)) ≤
      (2 * (j : ℝ) + 2 + 1) * (II (2 * j + 2) * II (2 * j + 2)) :=
    mul_le_mul_of_nonneg_left t1 (by positivity)
  have t3 : II (2 * j + 2) * II (2 * j + 2) ≤ II (2 * j + 1) * II (2 * j + 2) :=
    mul_le_mul_of_nonneg_right hAC hA0
  have t4 : (2 * (j : ℝ) + 1 + 1) * (II (2 * j + 2) * II (2 * j + 2)) ≤
      (2 * (j : ℝ) + 1 + 1) * (II (2 * j + 1) * II (2 * j + 2)) :=
    mul_le_mul_of_nonneg_left t3 (by positivity)
  rw [hb]
  constructor <;> nlinarith [t2, t4, h1, h2]

/-- `1/(π(k + 1/2)) ≤ b_k² ≤ 1/(πk)` for `k = j + 1 ≥ 1` (solution lines 2128-2135). -/
theorem bb_sq_le (j : ℕ) :
    1 / (Real.pi * ((j : ℝ) + 1 + 1 / 2)) ≤ bb (j + 1) ^ 2 ∧ bb (j + 1) ^ 2 ≤ 1 / (Real.pi * ((j : ℝ) + 1)) := by
  obtain ⟨h1, h2⟩ := bb_sq_bounds j
  have hpi := Real.pi_pos
  constructor
  · rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hpi
    nlinarith [h1]
  · rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hpi
    nlinarith [h2]

/-- The two bounds differ by at most `x^{-2}`. FILL (minimal): the algebra behind the `O(k^{-2})` of solution lines
2137-2138, `1/(πx) - 1/(π(x + 1/2)) ≤ x^{-2}` for `x ≥ 1`. -/
theorem gap_le {x : ℝ} (hx : 1 ≤ x) :
    1 / (Real.pi * x) - 1 / (Real.pi * (x + 1 / 2)) ≤ 1 / x ^ 2 := by
  have hpi := Real.pi_pos
  have hpi2 := Real.two_le_pi
  have hx0 : 0 < x := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ Real.pi - 1 / 2)) (sq_nonneg x),
    mul_nonneg (sq_nonneg Real.pi) hx0.le]

theorem term_bound (m : ℕ) :
    |bb (m + 1) ^ 2 - 1 / (Real.pi * ((m : ℝ) + 1))| ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
  obtain ⟨hl, hu⟩ := bb_sq_le m
  have hgap := gap_le (x := (m : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- Part (a) of `x.2dreturn` (solution lines 2110-2138): `P{X_{2k} = 0} = 1/(πk) + O(k^{-2})`, with the constant `1`. -/
theorem return_prob_estimate :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      |(driverLaw {ω : ℕ → ℝ | (zd 2).walkPath 0 ω (2 * k) = 0}).toReal - 1 / (Real.pi * k)| ≤ C / (k : ℝ) ^ 2 := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [walk_sq]
  push_cast
  exact term_bound j

/-! ### Part (b): summing the estimate (solution lines 2140-2141) -/

theorem log_step_le {x : ℝ} (hx : 0 < x) : Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hx1 : 0 < x + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx)
  rw [Real.log_div hx1.ne' hx.ne'] at h
  have hu : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  have e : (x + 1) / x - 1 = 1 / x := by linear_combination hu
  linarith

theorem le_log_step {x : ℝ} (hx : 0 < x) : 1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx hx1)
  rw [Real.log_div hx.ne' hx1.ne'] at h
  have hv : (x + 1) * (x + 1)⁻¹ = 1 := mul_inv_cancel₀ hx1.ne'
  have e : x / (x + 1) - 1 = -(1 / (x + 1)) := by linear_combination hv
  linarith

/-- FILL: `log(n + 1) ≤ ∑_{m=1}^n 1/m`. -/
theorem log_succ_le_harmonic (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ m ∈ range n, 1 / ((m : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have := log_step_le (x := (n : ℝ) + 1) (by positivity)
    linarith

/-- FILL: `∑_{m=1}^n 1/m ≤ 1 + log n` for `n ≥ 1`. -/
theorem harmonic_le (n : ℕ) (hn : 1 ≤ n) : ∑ m ∈ range n, 1 / ((m : ℝ) + 1) ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have := le_log_step hx
    linarith

theorem inv_sq_step {x : ℝ} (hx : 0 < x) : 1 / (x + 1) ^ 2 + 1 / (x + 1) ≤ 1 / x := by
  have hu : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  have hv : (x + 1) * (x + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hu0 : 0 < x⁻¹ := inv_pos.2 hx
  have hv0 : 0 < (x + 1)⁻¹ := inv_pos.2 (by positivity)
  have e : x⁻¹ - (x + 1)⁻¹ = x⁻¹ * (x + 1)⁻¹ := by linear_combination (x + 1)⁻¹ * hu - x⁻¹ * hv
  have e2 : 1 / (x + 1) ^ 2 = (x + 1)⁻¹ * (x + 1)⁻¹ := by rw [one_div, ← inv_pow, sq]
  have hvu : (x + 1)⁻¹ ≤ x⁻¹ := by nlinarith [mul_pos hu0 hv0]
  have h3 := mul_le_mul_of_nonneg_right hvu hv0.le
  rw [e2, one_div, one_div]
  linarith

theorem sum_inv_sq_aux (n : ℕ) :
    ∑ m ∈ range (n + 1), 1 / ((m : ℝ) + 1) ^ 2 + 1 / ((n : ℝ) + 1) ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have := inv_sq_step (x := (n : ℝ) + 1) (by positivity)
    linarith

/-- FILL: `∑_{m=1}^n 1/m² ≤ 2`. -/
theorem sum_inv_sq_le (n : ℕ) : ∑ m ∈ range n, 1 / ((m : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases n with _ | n
  · simp
  · have h := sum_inv_sq_aux n
    have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- Part (b) of `x.2dreturn`, `eq:2dreturn` (solution lines 2140-2141): `∑_{k ≤ 2n} P{X_k = 0} = (1/π) log n + O(1)`,
with the constant `4`. -/
theorem return_sum_estimate :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |∑ k ∈ Finset.range (2 * n + 1), (driverLaw {ω : ℕ → ℝ | (zd 2).walkPath 0 ω k = 0}).toReal -
        1 / Real.pi * Real.log n| ≤ C := by
  refine ⟨4, fun n hn => ?_⟩
  rw [sum_range_even (fun k => (driverLaw {ω : ℕ → ℝ | (zd 2).walkPath 0 ω k = 0}).toReal)
    (fun k hk => walk_odd k hk) n]
  simp only [walk_sq]
  rw [Finset.sum_range_succ', bb_zero, one_pow]
  have hd : |∑ m ∈ range n, bb (m + 1) ^ 2 - ∑ m ∈ range n, 1 / (Real.pi * ((m : ℝ) + 1))| ≤ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun m _ => term_bound m).trans (sum_inv_sq_le n))
  have hsum : ∑ m ∈ range n, 1 / (Real.pi * ((m : ℝ) + 1)) = 1 / Real.pi * ∑ m ∈ range n, 1 / ((m : ℝ) + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by simp only [one_div, mul_inv]
  have hH1 := log_succ_le_harmonic n
  have hH2 := harmonic_le n hn
  have hlog : Real.log n ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hn) (by linarith)
  have hpi := Real.pi_pos
  have hc0 : (0 : ℝ) ≤ 1 / Real.pi := by positivity
  have hc1 : 1 / Real.pi ≤ 1 := (div_le_one hpi).2 (by linarith [Real.two_le_pi])
  rw [hsum] at hd
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  generalize 1 / Real.pi = c at *
  have e1 : 0 ≤ c * (∑ m ∈ range n, 1 / ((m : ℝ) + 1) - Real.log n) := mul_nonneg hc0 (by linarith)
  have e2 : c * (∑ m ∈ range n, 1 / ((m : ℝ) + 1) - Real.log n) ≤ 1 * 1 :=
    mul_le_mul hc1 (by linarith) (by linarith) zero_le_one
  rw [abs_le]
  constructor <;> nlinarith [e1, e2, d1, d2]

end LaplacianGrowth.ExercisesDiagonalReturn
