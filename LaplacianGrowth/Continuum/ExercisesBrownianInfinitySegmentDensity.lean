import LaplacianGrowth.Continuum.ExercisesBrownianInfinityJoukowski
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The image under `φ` of the uniform measure on the unit circle

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.segment-harmonic-measure`, lines 1471-1483: "`u(0) =
(1/2π) ∫_0^{2π} f(φ(e^{iθ})) dθ` ... On that circle `φ(e^{iθ}) = cos θ`, so each `x ∈ (-1, 1)` has two preimages, and
with `x = cos θ`, `|d/dθ cos θ| = √(1 - x²)`, so the image measure has density `1/(π√(1 - x²))`."

* `circleAverage_segData`: the average over the unit circle of `y ↦ f(φ(ȳ))` is `(1/2π) ∫_0^{2π} f(cos θ) dθ`;
* `integral_cos_two_pi`: the two preimages, `∫_0^{2π} = 2 ∫_0^π` (`θ ↦ 2π - θ`);
* `integral_cos_eq_density`: the change of variables `x = cos θ` on `(0, π)`, with `|d/dθ cos θ| = sin θ = √(1 - x²)`;
* `circleAverage_segData_eq_density`: the conclusion.
-/

open MeasureTheory Filter Topology Set Metric
open scoped Real

noncomputable section

namespace LaplacianGrowth.Continuum.ExercisesBrownianInfinity

/-- The data `y ↦ f(φ(ȳ))` on the unit circle (line 1462). -/
def segData (f : ℂ → ℝ) (y : ℂ) : ℝ := f (joukowski ((starRingEnd ℂ) y))

theorem cos_mem_segment (θ : ℝ) : ((Real.cos θ : ℝ) : ℂ) ∈ segment :=
  mem_segment_iff.2 ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Real.abs_cos_le_one θ⟩

/-- On the unit circle, `φ(ȳ) = Re y`. -/
theorem joukowski_conj_of_mem_sphere {y : ℂ} (hy : y ∈ sphere (0 : ℂ) 1) :
    joukowski ((starRingEnd ℂ) y) = (y.re : ℂ) := by
  rw [joukowski_of_norm_eq_one (by rw [Complex.norm_conj]; exact mem_sphere_zero_iff_norm.1 hy), Complex.conj_re]

theorem continuousOn_segData {f : ℂ → ℝ} (hf : ContinuousOn f segment) :
    ContinuousOn (segData f) (sphere 0 1) := by
  have hmaps : MapsTo (fun y : ℂ => ((y.re : ℝ) : ℂ)) (sphere 0 1) segment := fun y hy =>
    mem_segment_iff.2 ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re]
      exact (Complex.abs_re_le_norm y).trans (mem_sphere_zero_iff_norm.1 hy).le⟩
  refine (hf.comp (Complex.continuous_ofReal.comp Complex.continuous_re).continuousOn hmaps).congr
    fun y hy => ?_
  simp only [segData, Function.comp_apply, joukowski_conj_of_mem_sphere hy]

theorem abs_segData_le {f : ℂ → ℝ} {C : ℝ} (hb : ∀ x ∈ segment, |f x| ≤ C) {y : ℂ}
    (hy : y ∈ sphere (0 : ℂ) 1) : |segData f y| ≤ C := by
  rw [segData, joukowski_conj_of_mem_sphere hy]
  exact hb _ (mem_segment_iff.2 ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]
    exact (Complex.abs_re_le_norm y).trans (mem_sphere_zero_iff_norm.1 hy).le⟩)

theorem continuous_comp_cos {f : ℂ → ℝ} (hf : ContinuousOn f segment) :
    Continuous fun θ : ℝ => f (Real.cos θ) :=
  hf.comp_continuous (Complex.continuous_ofReal.comp Real.continuous_cos) cos_mem_segment

/-- Lines 1471-1475: `u(0) = (1/2π) ∫_0^{2π} f(φ(e^{iθ})) dθ` and `φ(e^{iθ}) = cos θ` on the circle (here `φ(ȳ)` at
`y = e^{iθ}`, the same value). -/
theorem circleAverage_segData (f : ℂ → ℝ) :
    Real.circleAverage (segData f) 0 1 = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f (Real.cos θ) := by
  rw [Real.circleAverage, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [segData, joukowski_conj_of_mem_sphere (circleMap_mem_sphere 0 zero_le_one θ)]
  simp [circleMap, Complex.exp_ofReal_mul_I_re]

/-- Line 1476, "each `x ∈ (-1, 1)` has two preimages": `∫_0^{2π} f(cos θ) dθ = 2 ∫_0^π f(cos θ) dθ`, by `θ ↦ 2π - θ` on
`[π, 2π]`. -/
theorem integral_cos_two_pi {F : ℝ → ℝ} (hc : Continuous fun θ => F (Real.cos θ)) :
    ∫ θ in (0 : ℝ)..2 * π, F (Real.cos θ) = 2 * ∫ θ in (0 : ℝ)..π, F (Real.cos θ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h2 : ∫ θ in π..2 * π, F (Real.cos θ) = ∫ θ in (0 : ℝ)..π, F (Real.cos θ) := by
    have := intervalIntegral.integral_comp_sub_left (fun θ => F (Real.cos θ)) (a := 0) (b := π) (2 * π)
    simp only [Real.cos_two_pi_sub] at this
    rw [this]
    congr 1 <;> ring
  rw [h2]
  ring

theorem image_cos_Ioo : Real.cos '' Ioo 0 π = Ioo (-1) 1 := by
  ext x
  constructor
  · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
    constructor
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
      rwa [Real.cos_pi] at this
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
      rwa [Real.cos_zero] at this
  · rintro ⟨h1, h2⟩
    exact ⟨Real.arccos x, ⟨Real.arccos_pos.2 h2, Real.arccos_lt_pi.2 h1⟩, Real.cos_arccos h1.le h2.le⟩

/-- Lines 1476-1482: with `x = cos θ`, `|d/dθ cos θ| = sin θ = √(1 - x²)` on `(0, π)`, so
`∫_0^π f(cos θ) dθ = ∫_{-1}^1 f(x)/√(1 - x²) dx`; written with the factor `1/π`. -/
theorem integral_cos_eq_density (F : ℝ → ℝ) :
    ∫ x in Ioo (-1 : ℝ) 1, F x / (π * Real.sqrt (1 - x ^ 2)) = π⁻¹ * ∫ θ in (0 : ℝ)..π, F (Real.cos θ) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioo 0 π) (f := Real.cos)
    (f' := fun θ => -Real.sin θ) measurableSet_Ioo (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.injOn_cos.mono Ioo_subset_Icc_self) (fun x => F x / (π * Real.sqrt (1 - x ^ 2)))
  rw [image_cos_Ioo] at h
  rw [h, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin.le]
  simp only [smul_eq_mul, abs_neg, abs_of_pos hsin, hsq]
  field_simp

/-- Lines 1471-1483: the average over the unit circle of `y ↦ f(φ(ȳ))` is `∫_{-1}^1 f(x)/(π√(1 - x²)) dx`. -/
theorem circleAverage_segData_eq_density {f : ℂ → ℝ} (hf : ContinuousOn f segment) :
    Real.circleAverage (segData f) 0 1 = ∫ x in Ioo (-1 : ℝ) 1, f (x : ℂ) / (π * Real.sqrt (1 - x ^ 2)) := by
  rw [circleAverage_segData, integral_cos_eq_density (fun x => f (x : ℂ)),
    integral_cos_two_pi (F := fun x : ℝ => f (x : ℂ)) (continuous_comp_cos hf)]
  field_simp

end LaplacianGrowth.Continuum.ExercisesBrownianInfinity
