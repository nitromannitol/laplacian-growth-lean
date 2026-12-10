import LaplacianGrowth.Continuum.ExercisesMuHarmonicMinimum
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averages against a symmetric measure, and against a convolution

For Exercises `x.mu-harmonic-quadratics` and `x.mu-convolution` of `chapter-continuous-potential-theory.tex` (book pin
`65beea4`, chapter lines 2334 and 2349; solutions in `chapter-solutions.tex`, lines 464-476 and 514-523): the first and
second moments of a compactly supported probability measure on `ℝ^d` that is invariant under the reflections across the
hyperplanes `x_i = 0` and `x_i = x_j`, the averages of `x_i`, `x_i x_j` and `x_i² - x_j²`, and the average against
`μ * μ` by Fubini's theorem.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LaplacianGrowth.Continuum.MuHarmonic

variable {d : ℕ}

/-! ### `x.mu-harmonic-quadratics` -/

/-- Solution line 465 ("by the reflection symmetries"): if `μ` is invariant under the linear isometry `e`, then
`∫ f ∘ e dμ = ∫ f dμ`. -/
theorem integral_comp_of_map_eq {μ : Measure (EucSpace d)} (e : EucSpace d ≃ₗᵢ[ℝ] EucSpace d)
    (he : μ.map e = μ) (f : EucSpace d → ℝ) : ∫ y, f (e y) ∂μ = ∫ y, f y ∂μ := by
  have hemb : MeasurableEmbedding (e : EucSpace d → EucSpace d) := e.toHomeomorph.measurableEmbedding
  calc ∫ y, f (e y) ∂μ = ∫ y, f y ∂(μ.map e) := (hemb.integral_map f).symm
    _ = ∫ y, f y ∂μ := by rw [he]

/-- Solution lines 465-471: `∫ y_i dμ(y) = 0`, by the reflection across `x_i = 0`. -/
theorem integral_coord_eq_zero {μ : Measure (EucSpace d)} {i : Fin d} (he : μ.map (coordReflection i) = μ) :
    ∫ y, y i ∂μ = 0 := by
  have h := integral_comp_of_map_eq (coordReflection i) he (fun y => y i)
  have h1 : ∀ y : EucSpace d, (coordReflection i y) i = -(y i) := fun y => by
    rw [coordReflection_apply, if_pos rfl]
  simp only [h1] at h
  rw [integral_neg] at h
  linarith

/-- Solution lines 465-471: `∫ y_i y_j dμ(y) = 0` for `i ≠ j`, by the reflection across `x_i = 0`. -/
theorem integral_coord_mul_coord_eq_zero {μ : Measure (EucSpace d)} {i j : Fin d}
    (he : μ.map (coordReflection i) = μ) (hij : i ≠ j) : ∫ y, y i * y j ∂μ = 0 := by
  have h := integral_comp_of_map_eq (coordReflection i) he (fun y => y i * y j)
  have h1 : ∀ y : EucSpace d, (coordReflection i y) i = -(y i) := fun y => by
    rw [coordReflection_apply, if_pos rfl]
  have h2 : ∀ y : EucSpace d, (coordReflection i y) j = y j := fun y => by
    rw [coordReflection_apply, if_neg (Ne.symm hij)]
  simp only [h1, h2, neg_mul] at h
  rw [integral_neg] at h
  linarith

/-- Solution line 473: `∫ y_i² dμ(y)` does not depend on `i`, by the reflection across `x_i = x_j`. -/
theorem integral_coord_sq_eq {μ : Measure (EucSpace d)} {i j : Fin d}
    (he : μ.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) = μ) :
    ∫ y, y j ^ 2 ∂μ = ∫ y, y i ^ 2 ∂μ := by
  have h := integral_comp_of_map_eq (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) he
    (fun w : EucSpace d => w i ^ 2)
  simpa [Equiv.piCongrLeft'] using h

/-- Linearity of the integral against a probability measure, for the expansions of solution lines 473-475. -/
theorem integral_const_add_three {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (a b c e : ℝ) :
    ∫ y, (a + b * f y + c * g y + e * h y) ∂μ = a + b * ∫ y, f y ∂μ + c * ∫ y, g y ∂μ + e * ∫ y, h y ∂μ := by
  have h1 : Integrable (fun y => a + b * f y) μ := (integrable_const a).add (hf.const_mul b)
  have h2 : Integrable (fun y => a + b * f y + c * g y) μ := h1.add (hg.const_mul c)
  rw [integral_add h2 (hh.const_mul e), integral_add h1 (hg.const_mul c),
    integral_add (integrable_const a) (hf.const_mul b), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- `x.mu-harmonic-quadratics`, the function `x_i` (solution lines 473-475): expanding `x_i + r y_i`,
`∫ (x + r y)_i dμ(y) = x_i`. -/
theorem integral_coord_add_smul {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] (hK : IsCompact μ.support)
    {i : Fin d} (he : μ.map (coordReflection i) = μ) (x : EucSpace d) (r : ℝ) :
    ∫ y, (x + r • y) i ∂μ = x i := by
  have hi : Integrable (fun y : EucSpace d => y i) μ := integrable_of_continuous hK (by fun_prop)
  have hexp : ∀ y : EucSpace d, (x + r • y) i = x i + r * y i + 0 * y i + 0 * y i := fun y => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  simp only [hexp]
  rw [integral_const_add_three hi hi hi, integral_coord_eq_zero he]
  ring

/-- `x.mu-harmonic-quadratics`, the function `x_i x_j`, `i ≠ j` (solution lines 473-475): expanding
`(x_i + r y_i)(x_j + r y_j)`, `∫ (x + r y)_i (x + r y)_j dμ(y) = x_i x_j`. -/
theorem integral_coord_mul_coord_add_smul {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support) {i j : Fin d} (hei : μ.map (coordReflection i) = μ)
    (hej : μ.map (coordReflection j) = μ) (hij : i ≠ j) (x : EucSpace d) (r : ℝ) :
    ∫ y, (x + r • y) i * (x + r • y) j ∂μ = x i * x j := by
  have hi : Integrable (fun y : EucSpace d => y i) μ := integrable_of_continuous hK (by fun_prop)
  have hj : Integrable (fun y : EucSpace d => y j) μ := integrable_of_continuous hK (by fun_prop)
  have hm : Integrable (fun y : EucSpace d => y i * y j) μ := integrable_of_continuous hK (by fun_prop)
  have hexp : ∀ y : EucSpace d, (x + r • y) i * (x + r • y) j =
      x i * x j + r * x j * y i + r * x i * y j + r ^ 2 * (y i * y j) := fun y => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  simp only [hexp]
  rw [integral_const_add_three hi hj hm, integral_coord_eq_zero hei, integral_coord_eq_zero hej,
    integral_coord_mul_coord_eq_zero hei hij]
  ring

/-- `x.mu-harmonic-quadratics`, the function `x_i² - x_j²` (solution lines 473-475): expanding
`(x_i + r y_i)² - (x_j + r y_j)²`, `∫ ((x + r y)_i² - (x + r y)_j²) dμ(y) = x_i² - x_j²`. -/
theorem integral_sq_sub_sq_add_smul {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support) {i j : Fin d} (hei : μ.map (coordReflection i) = μ)
    (hej : μ.map (coordReflection j) = μ)
    (hs : μ.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) = μ) (x : EucSpace d) (r : ℝ) :
    ∫ y, ((x + r • y) i ^ 2 - (x + r • y) j ^ 2) ∂μ = x i ^ 2 - x j ^ 2 := by
  have hi : Integrable (fun y : EucSpace d => y i) μ := integrable_of_continuous hK (by fun_prop)
  have hj : Integrable (fun y : EucSpace d => y j) μ := integrable_of_continuous hK (by fun_prop)
  have hi2 : Integrable (fun y : EucSpace d => y i ^ 2) μ := integrable_of_continuous hK (by fun_prop)
  have hj2 : Integrable (fun y : EucSpace d => y j ^ 2) μ := integrable_of_continuous hK (by fun_prop)
  have hexp : ∀ y : EucSpace d, (x + r • y) i ^ 2 - (x + r • y) j ^ 2 =
      (x i ^ 2 - x j ^ 2) + 2 * r * x i * y i + -(2 * r * x j) * y j + r ^ 2 * (y i ^ 2 - y j ^ 2) := fun y => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hd : Integrable (fun y : EucSpace d => y i ^ 2 - y j ^ 2) μ := hi2.sub hj2
  simp only [hexp]
  rw [integral_const_add_three hi hj hd, integral_coord_eq_zero hei, integral_coord_eq_zero hej,
    integral_sub hi2 hj2, integral_coord_sq_eq hs]
  ring

/-! ### `x.mu-convolution` -/

/-- `x.mu-convolution` (solution lines 514-523): let `μ` be a compactly supported probability measure on `ℝ^d` and `h`
continuous with `∫ h(x + r y) dμ(y) = h(x)` for all `x` and `r > 0`. Then, by Fubini's theorem and this identity (used
at `x + r y` and at `x`), `∫ h(x + r w) d(μ * μ)(w) = ∬ h(x + r(y + z)) dμ(z) dμ(y) = h(x)`. FILL: the integrand is
continuous and `μ ⊗ μ` is carried by the compact set `supp μ × supp μ`, so it is integrable. -/
theorem integral_conv_eq {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] (hK : IsCompact μ.support)
    {h : EucSpace d → ℝ} (hc : Continuous h) (hmv : ∀ x : EucSpace d, ∀ r : ℝ, 0 < r → ∫ y, h (x + r • y) ∂μ = h x)
    (x : EucSpace d) {r : ℝ} (hr : 0 < r) : ∫ w, h (x + r • w) ∂(μ ∗ μ) = h x := by
  have hadd : Measurable (fun p : EucSpace d × EucSpace d => p.1 + p.2) := measurable_fst.add measurable_snd
  have hcomp : Continuous (fun w : EucSpace d => h (x + r • w)) := by fun_prop
  have hF : Continuous (fun p : EucSpace d × EucSpace d => h (x + r • (p.1 + p.2))) := by fun_prop
  have hKm : MeasurableSet μ.support := hK.isClosed.measurableSet
  have hsup : ∀ᵐ y ∂μ, y ∈ μ.support := Measure.support_mem_ae
  have hae : ∀ᵐ p ∂(μ.prod μ), p ∈ μ.support ×ˢ μ.support :=
    (Measure.ae_prod_iff_ae_ae (hKm.prod hKm)).2 (hsup.mono fun y hy => hsup.mono fun z hz => ⟨hy, hz⟩)
  have hint : Integrable (fun p : EucSpace d × EucSpace d => h (x + r • (p.1 + p.2))) (μ.prod μ) :=
    integrable_of_continuousOn_of_ae_mem (hK.prod hK) hae hF
  have h1 : ∫ w, h (x + r • w) ∂(μ ∗ μ) =
      ∫ p : EucSpace d × EucSpace d, h (x + r • (p.1 + p.2)) ∂(μ.prod μ) :=
    integral_map hadd.aemeasurable hcomp.aestronglyMeasurable
  have h2 : ∀ y : EucSpace d, ∫ z, h (x + r • (y + z)) ∂μ = h (x + r • y) := fun y => by
    have e : ∀ z : EucSpace d, x + r • (y + z) = x + r • y + r • z := fun z => by rw [smul_add, add_assoc]
    simp only [e]
    exact hmv (x + r • y) r hr
  rw [h1, integral_prod _ hint]
  dsimp only
  simp only [h2]
  exact hmv x r hr

end LaplacianGrowth.Continuum.MuHarmonic
