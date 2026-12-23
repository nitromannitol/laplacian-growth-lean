import LaplacianGrowth.Rotor.Aligned.PlaneDefs
import LaplacianGrowth.Rotor.Aligned.RootDefs

/-!
# The limit at the scale of the radial error

Coordinates of the limit: `t` the real part along the circle, `d` the imaginary part, the depth inside the circle of radius `r`.
-/

namespace AlignedRotor

open LaplacianGrowth Filter Set MeasureTheory Metric

/-- The properties of a limit: `Δ f = ρ`, `0 ≤ ρ ≤ 1`, `ρ = 1` where `f > 0`, `f = 0` for `d < -1`, and `f - (d₊)²/2` is bounded. -/
structure IsLimit (f ρ : ℂ → ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ z, 0 ≤ f z
  meas : Measurable ρ
  density : ∀ z, 0 ≤ ρ z ∧ ρ z ≤ 1
  full : ∀ᵐ z, 0 < f z → ρ z = 1
  zero : ∀ z : ℂ, z.im < -1 → f z = 0
  close : ∃ M : ℝ, ∀ z : ℂ, |f z - max z.im 0 ^ 2 / 2| ≤ M
  equation : ∀ φ, IsTest univ φ → ∫ z, f z * lapC φ z = ∫ z, ρ z * φ z

/-- **A limit exists** along a sequence as in `BoundaryLimit`, and it keeps the trace of an extremal site: a zero at depth 1, or occupied
sites of positive density about depth -1. -/
def LimitExists : Prop :=
  ∀ (C : ℝ) (G : ℕ → Agg), Tendsto (fun k => (G k).D) atTop atTop → Tendsto (fun k => (G k).D / (G k).r) atTop (nhds 0) →
    (∀ R : ℝ, ∀ᶠ k in atTop, ∀ y : ℂ, ‖y‖ = (G k).a → ∀ h : ℝ, (G k).D / 2 ≤ h → h ≤ R * (G k).D →
      |(G k).w y 0 h| ≤ C * (G k).D ^ 2) →
    ∃ f ρ : ℂ → ℝ, IsLimit f ρ ∧ (f Complex.I = 0 ∨ 0 < ∫ z in ball (-Complex.I) (1 / 2), ρ z)

/-- **The limit is unique.** -/
def LimitUnique : Prop := ∀ f ρ : ℂ → ℝ, IsLimit f ρ → ∀ z : ℂ, f z = max z.im 0 ^ 2 / 2

/-- The boundary limit from existence and uniqueness: both traces of the extremal site contradict `f = (d₊)²/2`. -/
theorem boundaryLimit_of (hex : LimitExists) (huniq : LimitUnique) : BoundaryLimit := by
  intro C G h1 h2 h3
  obtain ⟨f, ρ, hl, h⟩ := hex C G h1 h2 h3
  have hf := huniq f ρ hl
  rcases h with h | h
  · rw [hf] at h; norm_num at h
  · let B : ContDiffBump (-Complex.I) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
    have hT : IsTest univ B := ⟨B.contDiff, B.hasCompactSupport, subset_univ _⟩
    have hz : ∫ z, f z * lapC B z = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z.im ≤ 0
      · simp [hf z, max_eq_right hz]
      · have hzt : z ∉ tsupport B := by
          rw [B.tsupport_eq, mem_closedBall, dist_eq_norm]
          have := Complex.abs_im_le_norm (z - -Complex.I)
          simp only [Complex.sub_im, Complex.neg_im, Complex.I_im] at this
          push Not at hz ⊢
          have h4 := le_abs_self (z.im - -1)
          change (3 / 4 : ℝ) < _
          linarith
        have h1 : fderiv ℝ (fderiv ℝ (B : ℂ → ℝ)) z = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          exact fun hh => hzt (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ hh))
        simp [lapC, h1]
    rw [hl.equation _ hT] at hz
    have hint : Integrable fun z => ρ z * B z := by
      refine Integrable.bdd_mul (c := 1) (B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport)
        hl.meas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hl.density z).1]; exact (hl.density z).2
    have h5 : ∫ z in ball (-Complex.I) (1 / 2), ρ z = ∫ z in ball (-Complex.I) (1 / 2), ρ z * B z := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have : B z = 1 := B.one_of_mem_closedBall (ball_subset_closedBall hz)
      simp [this]
    have h6 : ∫ z in ball (-Complex.I) (1 / 2), ρ z * B z ≤ ∫ z, ρ z * B z :=
      setIntegral_le_integral hint (Eventually.of_forall fun z => mul_nonneg (hl.density z).1 B.nonneg)
    linarith

end AlignedRotor
