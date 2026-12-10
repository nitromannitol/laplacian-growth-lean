import LaplacianGrowth.Rotor.ExercisesRangeSharpTime
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The asymptotics of `T(n)` and `#R_{T(n)}` for the diamond configuration

The end of the solution of `x.rotor-range-sharp` (`chapter-solutions.tex` at `65beea4`, lines 5190-5200): from
`T(n) = 4n(n+1)(2n+1)/3` and `#R_{T(n)} = 2n^2 + 2n + 1`, `T(n) = (8/3) n^3 + O(n^2)`, `#R_{T(n)} = 2n^2 + O(n)`, and
`#R_{T(n)} / T(n)^{2/3}` converges to `2 / (8/3)^{2/3} = (9/8)^{1/3}`. The bounds and the limit computation are FILL.
-/

namespace LaplacianGrowth.ExercisesRangeSharp

open Filter Topology

/-- `T(n) = (8/3) n^3 + O(n^2)`: `T(n) - (8/3) n^3 = (12 n^2 + 4 n)/3 ≤ 6 n^2` (FILL). -/
theorem time_bound {n : ℕ} (hn : 1 ≤ n) : |(tt n : ℝ) - 8 / 3 * (n : ℝ) ^ 3| ≤ 6 * (n : ℝ) ^ 2 := by
  have h : (3 * tt n : ℝ) = 4 * n * (n + 1) * (2 * n + 1) := by exact_mod_cast three_tt n
  have e : (tt n : ℝ) - 8 / 3 * (n : ℝ) ^ 3 = (12 * (n : ℝ) ^ 2 + 4 * n) / 3 := by linear_combination h / 3
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [e, abs_of_nonneg (by positivity)]
  nlinarith

/-- `#R_{T(n)} = 2n^2 + O(n)`: `#R_{T(n)} - 2n^2 = 2n + 1 ≤ 3n` (FILL). -/
theorem range_bound {n : ℕ} (hn : 1 ≤ n) :
    |((squareClockwise.rotorRange rho0 0 (tt n)).ncard : ℝ) - 2 * (n : ℝ) ^ 2| ≤ 3 * (n : ℝ) := by
  have h : ((squareClockwise.rotorRange rho0 0 (tt n)).ncard : ℝ) = 2 * (n : ℝ) ^ 2 + 2 * n + 1 := by
    exact_mod_cast range_ncard hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [h, abs_of_nonneg (by linarith)]
  linarith

/-- `2 / (8/3)^{2/3} = (9/8)^{1/3}` (line 5197): both sides are positive with cube `9/8` (FILL). -/
theorem limit_const : (2 : ℝ) / (8 / 3 : ℝ) ^ ((2 : ℝ) / 3) = (9 / 8 : ℝ) ^ ((1 : ℝ) / 3) := by
  have h1 : ((9 / 8 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 9 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((8 / 3 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (8 / 3) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < (8 / 3 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
  rw [h1, div_pow, h2]
  norm_num

/-- For `n ≥ 1`, `#R_{T(n)} / T(n)^{2/3} = b_n / a_n^{2/3}` with `b_n = #R_{T(n)}/n^2 = 2 + 2/n + 1/n^2` and
`a_n = T(n)/n^3 = 8/3 + 4/n + 4/(3 n^2)`. -/
theorem ratio_eq {n : ℕ} (hn : 1 ≤ n) :
    ((squareClockwise.rotorRange rho0 0 (tt n)).ncard : ℝ) / (tt n : ℝ) ^ ((2 : ℝ) / 3) =
      (2 + 2 * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2) / (8 / 3 + 4 * (n : ℝ)⁻¹ + 4 / 3 * ((n : ℝ)⁻¹) ^ 2) ^ ((2 : ℝ) / 3) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : ((squareClockwise.rotorRange rho0 0 (tt n)).ncard : ℝ) =
      (n : ℝ) ^ 2 * (2 + 2 * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2) := by
    rw [show ((squareClockwise.rotorRange rho0 0 (tt n)).ncard : ℝ) = 2 * (n : ℝ) ^ 2 + 2 * n + 1 by
      exact_mod_cast range_ncard hn]
    field_simp
  have hT : (tt n : ℝ) = (n : ℝ) ^ 3 * (8 / 3 + 4 * (n : ℝ)⁻¹ + 4 / 3 * ((n : ℝ)⁻¹) ^ 2) := by
    have h : (3 * tt n : ℝ) = 4 * n * (n + 1) * (2 * n + 1) := by exact_mod_cast three_tt n
    field_simp
    linear_combination h
  have hn3 : ((n : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    norm_num
  rw [hR, hT, Real.mul_rpow (by positivity) (by positivity), hn3, mul_div_mul_left _ _ (by positivity)]

/-- `chapter-solutions.tex` lines 5195-5199: `#R_{T(n)} / T(n)^{2/3} → 2 / (8/3)^{2/3} = (9/8)^{1/3}` (FILL: the limit of
`b_n / a_n^{2/3}` by continuity, `b_n → 2`, `a_n → 8/3`). -/
theorem ratio_tendsto :
    Tendsto (fun n : ℕ => ((squareClockwise.rotorRange rho0 0 (tt n)).ncard : ℝ) / (tt n : ℝ) ^ ((2 : ℝ) / 3))
      atTop (𝓝 ((9 / 8 : ℝ) ^ ((1 : ℝ) / 3))) := by
  have hx := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hb : Tendsto (fun n : ℕ => 2 + 2 * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 (2 + 2 * 0 + 0 ^ 2)) :=
    ((hx.const_mul 2).const_add 2).add (hx.pow 2)
  have ha : Tendsto (fun n : ℕ => 8 / 3 + 4 * (n : ℝ)⁻¹ + 4 / 3 * ((n : ℝ)⁻¹) ^ 2) atTop
      (𝓝 (8 / 3 + 4 * 0 + 4 / 3 * 0 ^ 2)) :=
    ((hx.const_mul 4).const_add (8 / 3)).add ((hx.pow 2).const_mul (4 / 3))
  have hlim := hb.div (ha.rpow_const (p := (2 : ℝ) / 3) (Or.inl (by norm_num))) (by positivity)
  have hval : (2 + 2 * 0 + 0 ^ 2 : ℝ) / (8 / 3 + 4 * 0 + 4 / 3 * 0 ^ 2 : ℝ) ^ ((2 : ℝ) / 3) =
      (9 / 8 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← limit_const]
    norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ratio_eq hn, Pi.div_apply]

end LaplacianGrowth.ExercisesRangeSharp
