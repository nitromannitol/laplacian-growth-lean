import LaplacianGrowth.Continuum.Basic
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Scaling of planar Brownian motion

The chapter on continuous potential theory (pin `65beea4`, `chapter-continuous-potential-theory.tex`, lines 1519-1520)
passes from the exit law of the unit disk to the disk of radius `s` "by scaling". The scaling property used there:
if `Z` is a planar Brownian motion from `z` and `s > 0`, then `t ↦ Z_{s² t}/s` is a planar Brownian motion from `z/s`
(`IsPlanarBrownian.scale`). FILL (the book takes it as known): each coordinate is scaled by Mathlib's
`IsBrownianReal.smul` (`t ↦ (√c)⁻¹ B(ct)` with `c = s²`), and the two scaled coordinates stay independent, being
measurable functions of the independent paths.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LaplacianGrowth.Continuum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}

/-- FILL (the scaling of lines 1519-1520): for `s > 0`, `t ↦ Z_{s² t}/s` is a planar Brownian motion from `z/s`. -/
theorem IsPlanarBrownian.scale (hZ : IsPlanarBrownian P Z z) {s : ℝ≥0} (hs : s ≠ 0) :
    IsPlanarBrownian P (fun t ω => Z (s ^ 2 * t) ω / ((s : ℝ) : ℂ)) (z / ((s : ℝ) : ℂ)) := by
  obtain ⟨B₁, B₂, h₁, h₂, hind, hZB⟩ := hZ
  have hc : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hsq : √((s ^ 2 : ℝ≥0) : ℝ) = (s : ℝ) := by
    rw [NNReal.coe_pow, Real.sqrt_sq s.coe_nonneg]
  have hφ : Measurable fun (f : ℝ≥0 → ℝ) (t : ℝ≥0) => (√((s ^ 2 : ℝ≥0) : ℝ))⁻¹ * f (s ^ 2 * t) :=
    measurable_pi_lambda _ fun t => (measurable_pi_apply _).const_mul _
  refine ⟨fun t ω => (√((s ^ 2 : ℝ≥0) : ℝ))⁻¹ * B₁ (s ^ 2 * t) ω,
    fun t ω => (√((s ^ 2 : ℝ≥0) : ℝ))⁻¹ * B₂ (s ^ 2 * t) ω, h₁.smul hc, h₂.smul hc, hind.comp hφ hφ,
    fun t ω => ?_⟩
  simp only [hZB, hsq]
  push_cast
  ring

end LaplacianGrowth.Continuum
