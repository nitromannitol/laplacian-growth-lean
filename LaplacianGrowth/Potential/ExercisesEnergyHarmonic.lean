import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The odd harmonic sum (exercise `x.odd-harmonic-sum`)

Book: `chapter-discrete-potential-theory.tex` line 2725 (pin `65beea4`); solution: `chapter-solutions.tex`, lines
1896-1921. With `𝒮_n = ∑_{j=1}^n 1/j` (Mathlib's `harmonic n`), the steps of the solution:

* lines 1897-1903, `∑_{j=1}^n 1/(2j - 1) = 𝒮_{2n} - 𝒮_n / 2`: `sum_odd_eq`;
* lines 1904-1908, `r_m = 𝒮_m - log m - 1/(2m)`: `harmRem`;
* line 1909, "By Taylor expansion `r_{m+1} - r_m = O(m^{-3})`": `log_one_add_taylor`, `harmRem_succ_sub`,
  `abs_harmRem_succ_sub_le` (the bound is written as the difference `1/(m(m-1)) - 1/((m+1)m)`, which is at least
  `2/m³`, so that the increments can be summed);
* lines 1909-1913, "since `r_m → γ_E`, summing the increments from `m` to infinity gives
  `𝒮_m = log m + γ_E + 1/(2m) + O(m^{-2})`": `tendsto_harmRem`, `abs_harmRem_sub_le`, `abs_euler_sub_harmRem_le`,
  `harmTail_le`;
* lines 1915-1921, "Substituting, the terms of order `n^{-1}` cancel": `odd_harmonic_sum`.
-/

namespace LaplacianGrowth.ExercisesEnergy

open Filter Topology

/-- `∑_{j=1}^n 1/(2j - 1) = 𝒮_{2n} - 𝒮_n / 2` (solution lines 1897-1903). -/
theorem sum_odd_eq (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, 1 / (2 * (j : ℝ) - 1) = (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have key : (2 * ((n : ℝ) + 1))⁻¹ = ((n : ℝ) + 1)⁻¹ / 2 := by
      rw [mul_inv]
      ring
    rw [Finset.sum_Icc_succ_top (by omega), ih, h2, harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    linear_combination (-1 : ℝ) * key

/-- `r_m = 𝒮_m - log m - 1/(2m)` (solution lines 1904-1908). -/
noncomputable def harmRem (m : ℕ) : ℝ := (harmonic m : ℝ) - Real.log m - 1 / (m : ℝ) / 2

/-- The bound `1/(m(m-1))` for `|r_m - γ_E|`, `m ≥ 2`; its differences bound the increments of `r`. -/
noncomputable def harmTail (m : ℕ) : ℝ := 1 / (m : ℝ) * (1 / ((m : ℝ) - 1))

/-- Taylor expansion of the logarithm with remainder (solution line 1909): for `0 ≤ y ≤ 1/2`,
`|log(1 + y) - (y - y²/2 + y³/3)| ≤ 2 y⁴`. -/
theorem log_one_add_taylor (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    |Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3)| ≤ 2 * y ^ 4 := by
  have habs : |(-y)| < 1 := by
    rw [abs_neg, abs_of_nonneg hy0]
    linarith
  have h := Real.abs_log_sub_add_sum_range_le habs 3
  have hsum : ∑ i ∈ Finset.range 3, (-y) ^ (i + 1) / ((i : ℝ) + 1) = -(y - y ^ 2 / 2 + y ^ 3 / 3) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  rw [hsum, abs_neg, abs_of_nonneg hy0, sub_neg_eq_add] at h
  have h2 : y ^ (3 + 1) / (1 - y) ≤ 2 * y ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    have hprod := mul_nonneg (pow_nonneg hy0 4) (by linarith : (0 : ℝ) ≤ 1 - 2 * y)
    have e : 2 * y ^ 4 * (1 - y) - y ^ (3 + 1) = y ^ 4 * (1 - 2 * y) := by ring
    linarith
  have h3 : Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3) = -(y - y ^ 2 / 2 + y ^ 3 / 3) + Real.log (1 + y) := by
    ring
  rw [h3]
  exact h.trans h2

/-- The increment of `r` (solution line 1909): `r_{m+1} - r_m = 1/(2m) + 1/(2(m+1)) - log(1 + 1/m)`. -/
theorem harmRem_succ_sub (m : ℕ) (hm : 1 ≤ m) :
    harmRem (m + 1) - harmRem m = 1 / (m : ℝ) / 2 + 1 / ((m : ℝ) + 1) / 2 - Real.log (1 + 1 / (m : ℝ)) := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : Real.log (1 + 1 / (m : ℝ)) = Real.log ((m : ℝ) + 1) - Real.log m := by
    have h1 : (1 : ℝ) + 1 / (m : ℝ) = ((m : ℝ) + 1) / m := by rw [add_div, div_self hM.ne']
    rw [h1, Real.log_div (by positivity) hM.ne']
  unfold harmRem
  rw [harmonic_succ]
  push_cast
  linear_combination hlog

/-- `1/(m(m-1)) ≥ 0` for `m ≥ 2`. -/
theorem harmTail_nonneg (m : ℕ) (hm : 2 ≤ m) : 0 ≤ harmTail m := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_nonneg (one_div_nonneg.2 (by linarith)) (one_div_nonneg.2 (by linarith))

/-- "By Taylor expansion `r_{m+1} - r_m = O(m^{-3})`" (solution line 1909), in the form
`|r_{m+1} - r_m| ≤ 1/(m(m-1)) - 1/((m+1)m)` for `m ≥ 2`. With `a = 1/m` and `b = 1/(m+1)`: the increment is
`a² b / 2 - a³/3` minus the remainder of the Taylor expansion of `log(1 + a)`, so its absolute value is at most `2a³`,
and `1/(m(m-1)) - 1/((m+1)m) = 2/(m(m-1)(m+1)) ≥ 2a³`. -/
theorem abs_harmRem_succ_sub_le (m : ℕ) (hm : 2 ≤ m) :
    |harmRem (m + 1) - harmRem m| ≤ harmTail m - harmTail (m + 1) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0 : ℝ) < m := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / (m : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / ((m : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 / ((m : ℝ) - 1) := ⟨_, rfl⟩
  have haM : (m : ℝ) * a = 1 := by
    rw [ha]
    exact mul_one_div_cancel hM0.ne'
  have hbM : ((m : ℝ) + 1) * b = 1 := by
    rw [hb]
    exact mul_one_div_cancel (by linarith : (0 : ℝ) < (m : ℝ) + 1).ne'
  have hpM : ((m : ℝ) - 1) * p = 1 := by
    rw [hp]
    exact mul_one_div_cancel (by linarith : (0 : ℝ) < (m : ℝ) - 1).ne'
  have ha0 : 0 < a := by
    rw [ha]
    exact one_div_pos.2 hM0
  have hb0 : 0 < b := by
    rw [hb]
    exact one_div_pos.2 (by linarith)
  have hp0 : 0 < p := by
    rw [hp]
    exact one_div_pos.2 (by linarith)
  have ha2 : a ≤ 1 / 2 := by
    rw [ha]
    exact one_div_le_one_div_of_le (by norm_num) hM
  -- the right side
  have hD : harmTail m - harmTail (m + 1) = a * p - b * a := by
    unfold harmTail
    push_cast
    rw [ha, hb, hp]
    ring
  -- relations between `a`, `b`, `p`
  have hab : b + a * b = a := by linear_combination a * hbM - b * haM
  have hba : b ≤ a := by
    have := mul_pos ha0 hb0
    linarith
  have hpb : ((m : ℝ) - 1) * ((m : ℝ) + 1) * (p * b) = 1 := by
    linear_combination ((m : ℝ) + 1) * b * hpM + hbM
  have hdiff : p - b = 2 * (p * b) := by linear_combination b * hpM - p * hbM
  have h2 : p * b = a ^ 2 + a ^ 2 * (p * b) := by
    linear_combination a ^ 2 * hpb - p * b * (a * (m : ℝ) + 1) * haM
  have hDeq : a * p - b * a = 2 * a ^ 3 + 2 * (a ^ 3 * (p * b)) := by
    linear_combination a * hdiff + 2 * a * h2
  have hpb0 : 0 ≤ a ^ 3 * (p * b) := by positivity
  -- the increment
  have hT := log_one_add_taylor a ha0.le ha2
  obtain ⟨hT1, hT2⟩ := abs_le.1 hT
  have hinc : a / 2 + b / 2 - Real.log (1 + a) =
      a ^ 2 * b / 2 - a ^ 3 / 3 - (Real.log (1 + a) - (a - a ^ 2 / 2 + a ^ 3 / 3)) := by
    linear_combination (1 - a) / 2 * hab
  have hq0 : 0 ≤ a ^ 2 * b := by positivity
  have hq : a ^ 2 * b ≤ a ^ 3 := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 hba)]
  have h4 : 2 * a ^ 4 ≤ a ^ 3 := by
    nlinarith [mul_nonneg (pow_nonneg ha0.le 3) (by linarith : (0 : ℝ) ≤ 1 - 2 * a)]
  have ha3 : 0 ≤ a ^ 3 := by positivity
  rw [harmRem_succ_sub m (by omega), ← ha, ← hb, hD, hinc, abs_le]
  constructor <;> linarith

/-- Summing the increments (solution lines 1909-1910): `|r_{k+m} - r_m| ≤ 1/(m(m-1)) - 1/((k+m)(k+m-1))` for
`m ≥ 2`. -/
theorem abs_harmRem_sub_le (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    |harmRem (k + m) - harmRem m| ≤ harmTail m - harmTail (k + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := abs_harmRem_succ_sub_le (k + m) (by omega)
    have heq : k + 1 + m = k + m + 1 := by omega
    have htri := abs_sub_le (harmRem (k + m + 1)) (harmRem (k + m)) (harmRem m)
    rw [heq]
    linarith

/-- `r_m → γ_E` (solution line 1909). -/
theorem tendsto_harmRem : Tendsto harmRem atTop (𝓝 Real.eulerMascheroniConstant) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => 1 / (n : ℝ) / 2) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
    rwa [zero_div] at h
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  exact Filter.Tendsto.congr (fun n => rfl) h3

/-- "Summing the increments from `m` to infinity" (solution lines 1909-1913): `|γ_E - r_m| ≤ 1/(m(m-1))` for
`m ≥ 2`, that is, `𝒮_m = log m + γ_E + 1/(2m) + O(m^{-2})`. -/
theorem abs_euler_sub_harmRem_le (m : ℕ) (hm : 2 ≤ m) :
    |Real.eulerMascheroniConstant - harmRem m| ≤ harmTail m := by
  have hlim : Tendsto (fun k : ℕ => |harmRem (k + m) - harmRem m|) atTop
      (𝓝 |Real.eulerMascheroniConstant - harmRem m|) :=
    (((tendsto_add_atTop_iff_nat m).2 tendsto_harmRem).sub_const (harmRem m)).abs
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k => ?_)
  have h := abs_harmRem_sub_le m hm k
  have h0 := harmTail_nonneg (k + m) (by omega)
  linarith

/-- `1/(m(m-1)) ≤ 2/m²` for `m ≥ 2`. -/
theorem harmTail_le (m : ℕ) (hm : 2 ≤ m) : harmTail m ≤ 2 * (1 / (m : ℝ)) ^ 2 := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0 : ℝ) < m := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / (m : ℝ) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 / ((m : ℝ) - 1) := ⟨_, rfl⟩
  have haM : (m : ℝ) * a = 1 := by
    rw [ha]
    exact mul_one_div_cancel hM0.ne'
  have hpM : ((m : ℝ) - 1) * p = 1 := by
    rw [hp]
    exact mul_one_div_cancel (by linarith : (0 : ℝ) < (m : ℝ) - 1).ne'
  have ha0 : 0 < a := by
    rw [ha]
    exact one_div_pos.2 hM0
  have hp0 : 0 < p := by
    rw [hp]
    exact one_div_pos.2 (by linarith)
  have ha2 : a ≤ 1 / 2 := by
    rw [ha]
    exact one_div_le_one_div_of_le (by norm_num) hM
  have hpa : p = a + a * p := by linear_combination a * hpM - p * haM
  have hp2 : p ≤ 2 * a := by nlinarith [mul_nonneg hp0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - a)]
  unfold harmTail
  rw [← ha, ← hp]
  nlinarith [mul_le_mul_of_nonneg_left hp2 ha0.le]

/-- The exercise (solution lines 1897-1921): `∑_{j=1}^n 1/(2j - 1) = (1/2) log n + log 2 + γ_E/2 + O(n^{-2})`.
Substituting `𝒮_m = r_m + log m + 1/(2m)` in `𝒮_{2n} - 𝒮_n / 2`, the terms of order `n^{-1}` cancel, and the
difference from `(1/2) log n + log 2 + γ_E/2` is `(r_{2n} - γ_E) - (r_n - γ_E)/2`. The constant is taken large enough
for `n = 1` too. -/
theorem odd_harmonic_sum :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |∑ j ∈ Finset.Icc 1 n, 1 / (2 * (j : ℝ) - 1) -
          (1 / 2 * Real.log n + Real.log 2 + Real.eulerMascheroniConstant / 2)| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 + |∑ j ∈ Finset.Icc (1 : ℕ) 1, 1 / (2 * (j : ℝ) - 1) -
      (1 / 2 * Real.log ((1 : ℕ) : ℝ) + Real.log 2 + Real.eulerMascheroniConstant / 2)| := ⟨_, rfl⟩
  have hC2 : 2 ≤ C := by
    rw [hCdef]
    exact le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨C, fun n hn => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    have h1 : (((1 : ℕ) : ℝ)) ^ 2 = 1 := by norm_num
    rw [h1, div_one, hCdef]
    linarith
  · have hN : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : Real.log ((2 * n : ℕ) : ℝ) = Real.log 2 + Real.log n := by
      push_cast
      exact Real.log_mul (by norm_num) hN.ne'
    have hE : ∑ j ∈ Finset.Icc 1 n, 1 / (2 * (j : ℝ) - 1) -
        (1 / 2 * Real.log n + Real.log 2 + Real.eulerMascheroniConstant / 2) =
        (harmRem (2 * n) - Real.eulerMascheroniConstant) - (harmRem n - Real.eulerMascheroniConstant) / 2 := by
      rw [sum_odd_eq]
      unfold harmRem
      rw [hlog]
      push_cast
      ring
    obtain ⟨h1a, h1b⟩ := abs_le.1 (abs_euler_sub_harmRem_le (2 * n) (by omega))
    obtain ⟨h2a, h2b⟩ := abs_le.1 (abs_euler_sub_harmRem_le n hn2)
    have t1' : 2 * (1 / ((2 * n : ℕ) : ℝ)) ^ 2 = 1 / 2 * (1 / (n : ℝ) ^ 2) := by
      push_cast
      ring
    have t2' : 2 * (1 / (n : ℝ)) ^ 2 = 2 * (1 / (n : ℝ) ^ 2) := by ring
    have t1 : harmTail (2 * n) ≤ 1 / 2 * (1 / (n : ℝ) ^ 2) := (harmTail_le (2 * n) (by omega)).trans_eq t1'
    have t2 : harmTail n ≤ 2 * (1 / (n : ℝ) ^ 2) := (harmTail_le n hn2).trans_eq t2'
    have hq : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
    have hC : 2 * (1 / (n : ℝ) ^ 2) ≤ C / (n : ℝ) ^ 2 := by
      rw [div_eq_mul_one_div C]
      exact mul_le_mul_of_nonneg_right hC2 hq
    rw [hE, abs_le]
    constructor <;> linarith

end LaplacianGrowth.ExercisesEnergy
