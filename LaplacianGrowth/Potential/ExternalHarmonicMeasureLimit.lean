import LaplacianGrowth.Potential.ExternalHarmonicMeasure

/-!
# The harmonic measure from infinity as the limit as `|y| → ∞`

Moved from `LaplacianGrowth/Book/Definitions/DefinitionsPotential.lean` (the Book theorem `d_external_harmonic_measure`
is `external_harmonic_measure_norm_limit`): the limit along the cofinite filter (`l.external-harmonic-measure-exists`,
`LaplacianGrowth.ExternalHarmonicMeasure.external_harmonic_measure_exists`) gives the limit as `|y| → ∞`, a finite set
of sites being bounded in norm.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace LaplacianGrowth.ExternalHarmonicMeasure

open LaplacianGrowth

/-! ### `d.external-harmonic-measure` -/

/-- `d.external-harmonic-measure`: the limit along the cofinite filter is the limit as `|y| → ∞`. -/
theorem external_harmonic_measure_norm_limit (K : Finset (Fin 2 → ℤ)) (hK : K.Nonempty) (x : Fin 2 → ℤ) (hx : x ∈ K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ y : Fin 2 → ℤ, R ≤ zdNorm y →
      |zdHitProb 2 (K : Set (Fin 2 → ℤ)) y x - extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x| < ε := by
  have hT := (ExternalHarmonicMeasure.external_harmonic_measure_exists K hK).1.1 x hx
  have hev := (Metric.tendsto_nhds.1 hT) ε hε
  rw [Filter.Eventually, mem_cofinite] at hev
  obtain ⟨R₀, hR₀⟩ := (hev.image zdNorm).bddAbove
  refine ⟨R₀ + 1, fun y hy => ?_⟩
  by_contra hcon
  have hmem : y ∈ {y | dist (zdHitProb 2 (K : Set (Fin 2 → ℤ)) y x) (extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x) < ε}ᶜ :=
    by simpa [Real.dist_eq] using hcon
  have := hR₀ (mem_image_of_mem zdNorm hmem)
  linarith
end LaplacianGrowth.ExternalHarmonicMeasure
