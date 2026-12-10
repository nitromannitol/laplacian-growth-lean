import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Exercise `x.halfdisk-exit`: the integral (`chapter-solutions.tex`, lines 1382-1402, book pin `65beea4`)

With `a = x/s ∈ (0,1)`, the solution computes
`(1 - a²)/(2π) ∫_{-π/2}^{π/2} (1/(1 - 2a cos θ + a²) - 1/(1 + 2a cos θ + a²)) dθ = (2/π) arctan(2a/(1 - a²))
= (4/π) arctan a` "substituting `t = sin θ` for the first equality, and using the double-angle formula for the tangent
for the second", and "since `arctan a ≤ a` for `a > 0`, this probability is at most `4a/π`".

* `integrand_eq` (FILL, the algebra before the substitution): the integrand is `4a cos θ/((1 - a²)² + 4a² sin² θ)`;
* `halfdisk_integral`: the first equality (`t = sin θ`, and the antiderivative `(2/(1-a²)) arctan(2at/(1-a²))`);
* `halfdisk_value`: the second equality (`Real.two_mul_arctan`);
* `arctan_le_self'`: `arctan a ≤ a` for `a ≥ 0` (FILL, from `Real.le_tan`).
-/

open Real intervalIntegral Set

namespace LaplacianGrowth.Continuum.ExercisesBrownian

theorem denom_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (c : ℝ) (hc : |c| ≤ 1) : 0 < 1 - 2 * a * c + a ^ 2 := by
  have h := abs_le.1 hc
  nlinarith

/-- FILL (the algebra before the substitution `t = sin θ`). -/
theorem integrand_eq {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (θ : ℝ) :
    1 / (1 - 2 * a * cos θ + a ^ 2) - 1 / (1 + 2 * a * cos θ + a ^ 2) =
      4 * a / ((1 - a ^ 2) ^ 2 + 4 * a ^ 2 * sin θ ^ 2) * cos θ := by
  have h1 := denom_pos ha ha1 (cos θ) (abs_cos_le_one θ)
  have h2 : 0 < 1 + 2 * a * cos θ + a ^ 2 := by
    have := denom_pos ha ha1 (-cos θ) (by rw [abs_neg]; exact abs_cos_le_one θ)
    linarith
  have hb : 0 < 1 - a ^ 2 := by nlinarith
  have h3 : 0 < (1 - a ^ 2) ^ 2 + 4 * a ^ 2 * sin θ ^ 2 := by
    have := pow_pos hb 2
    nlinarith [sq_nonneg (sin θ), sq_nonneg a, mul_nonneg (sq_nonneg a) (sq_nonneg (sin θ))]
  rw [div_sub_div _ _ h1.ne' h2.ne', div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h1.ne' h2.ne') h3.ne']
  linear_combination 16 * a ^ 3 * cos θ * sin_sq_add_cos_sq θ

/-- The antiderivative of `4a/((1 - a²)² + 4a² t²)`. -/
theorem hasDerivAt_antideriv {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (t : ℝ) :
    HasDerivAt (fun t => 2 / (1 - a ^ 2) * arctan (2 * a / (1 - a ^ 2) * t))
      (4 * a / ((1 - a ^ 2) ^ 2 + 4 * a ^ 2 * t ^ 2)) t := by
  have hb : 0 < 1 - a ^ 2 := by nlinarith
  have h := (((hasDerivAt_id t).const_mul (2 * a / (1 - a ^ 2))).arctan).const_mul (2 / (1 - a ^ 2))
  simp only [id] at h
  refine h.congr_deriv ?_
  field_simp
  ring

/-- The first equality of the solution (lines 1384-1393; its reason, "substituting `t = sin θ`", line 1398). -/
theorem halfdisk_integral {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (1 - a ^ 2) / (2 * π) *
        ∫ θ in -(π / 2)..π / 2, (1 / (1 - 2 * a * cos θ + a ^ 2) - 1 / (1 + 2 * a * cos θ + a ^ 2)) =
      2 / π * arctan (2 * a / (1 - a ^ 2)) := by
  have hb : 0 < 1 - a ^ 2 := by nlinarith
  set g : ℝ → ℝ := fun t => 4 * a / ((1 - a ^ 2) ^ 2 + 4 * a ^ 2 * t ^ 2) with hg
  have hgc : Continuous g := by
    refine continuous_const.div (by fun_prop) fun t => ?_
    have : 0 < (1 - a ^ 2) ^ 2 := by positivity
    positivity
  have hcongr : (∫ θ in -(π / 2)..π / 2, (1 / (1 - 2 * a * cos θ + a ^ 2) - 1 / (1 + 2 * a * cos θ + a ^ 2))) =
      ∫ θ in -(π / 2)..π / 2, (g ∘ sin) θ * cos θ :=
    integral_congr fun θ _ => by simp only [Function.comp, hg]; exact integrand_eq ha ha1 θ
  rw [hcongr, integral_comp_mul_deriv (fun x _ => hasDerivAt_sin x) continuousOn_cos hgc, sin_neg, sin_pi_div_two,
    integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_antideriv ha ha1 t) (hgc.intervalIntegrable _ _)]
  simp only [mul_neg, mul_one, arctan_neg]
  field_simp
  ring

/-- The second equality of the solution (lines 1394-1396; its reason, the double-angle formula for the tangent,
line 1399). -/
theorem halfdisk_value {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    2 / π * arctan (2 * a / (1 - a ^ 2)) = 4 / π * arctan a := by
  rw [← two_mul_arctan (by linarith) ha1]
  ring

/-- FILL (line 1401, "`arctan a ≤ a` for `a > 0`"): from `tan y ≥ y` on `[0, π/2)`. -/
theorem arctan_le_self' {a : ℝ} (ha : 0 ≤ a) : arctan a ≤ a := by
  have h0 : 0 ≤ arctan a := arctan_nonneg.2 ha
  have h := le_tan h0 (arctan_lt_pi_div_two a)
  rwa [tan_arctan] at h

/-- The bound of the exercise (lines 1401-1402): `(4/π) arctan a ≤ 4a/π`. -/
theorem halfdisk_bound {a : ℝ} (ha : 0 ≤ a) : 4 / π * arctan a ≤ 4 * a / π := by
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [arctan_le_self' ha]) pi_pos.le

end LaplacianGrowth.Continuum.ExercisesBrownian
