import LaplacianGrowth.Continuum.PoissonBall

/-!
# The mean value definitions of harmonic and superharmonic functions, written out

Moved from `LaplacianGrowth/Book/Definitions/DefinitionsPotential.lean` (the Book theorems `d_harmonic`,
`d_superharmonic` are these theorems). A definition has no printed proof: each proof unfolds the library declaration
and checks the printed defining property.

* `isMVHarmonicOn_iff_ball_integral` (`d.harmonic`), `isSuperharmonicOn_iff_ball_integral` (`d.superharmonic`): the
  neighbourhood of the library may be replaced by its intersection with the open set `Ω` (both conditions pass to
  subsets), and `⨍_{𝔹(y, r)} u = (ω_d r^d)⁻¹ ∫_{𝔹(y, r)} u` (`LaplacianGrowth.Continuum.PoissonBall.setAverage_ball_eq`);
  for `d.superharmonic` also `u ∈ L¹(W)` in the form "almost everywhere measurable with `∫_W |u| < ∞`" is the
  library's `IsEL1On u W` (`isEL1On_iff`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace LaplacianGrowth.Continuum.MeanValueDefinition

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### `d.harmonic` -/

/-- `d.harmonic`: for `r > 0` the book's formula `(ω_d r^d)⁻¹ ∫_{𝔹(y, r)} u` is the library's average. -/
theorem isMVHarmonicOn_iff_ball_integral {d : ℕ} (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) (u : EucSpace d → ℝ) :
    IsMVHarmonicOn Ω u ↔
      ∀ x ∈ Ω, ∃ U : Set (EucSpace d), U ∈ 𝓝 x ∧ U ⊆ Ω ∧ IntegrableOn u U ∧
        ∀ y : EucSpace d, ∀ r : ℝ, 0 < r → Metric.ball y r ⊆ U →
          u y = (unitBallVolume d * r ^ d)⁻¹ * ∫ z in Metric.ball y r, u z := by
  constructor
  · intro h x hx
    obtain ⟨U, hU, hint, hmv⟩ := h x hx
    refine ⟨U ∩ Ω, inter_mem hU (hΩ.mem_nhds hx), inter_subset_right, hint.mono_set inter_subset_left, ?_⟩
    intro y r hr hsub
    rw [hmv y r hr (hsub.trans inter_subset_left), PoissonBall.setAverage_ball_eq hd u y hr]
  · intro h x hx
    obtain ⟨U, hU, -, hint, hmv⟩ := h x hx
    refine ⟨U, hU, hint, fun y r hr hsub => ?_⟩
    rw [hmv y r hr hsub, PoissonBall.setAverage_ball_eq hd u y hr]

/-! ### `d.superharmonic` -/

/-- The absolute value `|·| : [-∞, +∞] → [0, +∞]` is measurable. -/
theorem measurable_ereal_abs : Measurable EReal.abs := by
  have h : EReal.abs = fun v => if v = ⊤ ∨ v = ⊥ then ⊤ else ENNReal.ofReal |v.toReal| := by
    funext v
    induction v using EReal.rec with
    | bot => simp
    | top => simp
    | coe t => simp [EReal.abs_def]
  rw [h]
  refine Measurable.ite ?_ measurable_const
    (ENNReal.measurable_ofReal.comp (measurable_ereal_toReal.abs))
  exact (measurableSet_singleton ⊤).union (measurableSet_singleton ⊥)

/-- For a finite value `v`, `|v| = ‖v‖ₑ` of the real value. -/
theorem abs_eq_enorm_toReal {v : EReal} (h1 : v ≠ ⊤) (h2 : v ≠ ⊥) : v.abs = ‖v.toReal‖ₑ := by
  lift v to ℝ using ⟨h1, h2⟩
  rw [EReal.abs_def, EReal.toReal_coe, Real.enorm_eq_ofReal_abs]

/-- `u ∈ L¹(W)` for `u` with values in `[-∞, +∞]`: almost everywhere measurable with `∫_W |u| < ∞` is the library's
`IsEL1On u W` (finite almost everywhere, real values integrable). -/
theorem isEL1On_iff {d : ℕ} (u : EucSpace d → EReal) (W : Set (EucSpace d)) :
    IsEL1On u W ↔ AEMeasurable u (volume.restrict W) ∧ ∫⁻ y in W, (u y).abs < ∞ := by
  constructor
  · rintro ⟨hfin, hint⟩
    refine ⟨hint.aemeasurable.coe_real_ereal.congr (hfin.mono fun y hy => EReal.coe_toReal hy.1 hy.2), ?_⟩
    rw [lintegral_congr_ae (hfin.mono fun y hy => abs_eq_enorm_toReal hy.1 hy.2)]
    exact hint.hasFiniteIntegral
  · rintro ⟨hm, hlt⟩
    have hfin : ∀ᵐ y ∂(volume.restrict W), u y ≠ ⊤ ∧ u y ≠ ⊥ :=
      (ae_lt_top' (measurable_ereal_abs.comp_aemeasurable hm) hlt.ne).mono fun y hy =>
        ⟨fun h => by simp [h] at hy, fun h => by simp [h] at hy⟩
    refine ⟨hfin, hm.ereal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← lintegral_congr_ae (hfin.mono fun y hy => abs_eq_enorm_toReal hy.1 hy.2)]
    exact hlt

/-- `d.superharmonic`: the library's neighbourhood, intersected with `Ω`, and the ball average written out. -/
theorem isSuperharmonicOn_iff_ball_integral {d : ℕ} (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) (u : EucSpace d → EReal)
    (hbot : ∀ x ∈ Ω, u x ≠ ⊥) :
    IsSuperharmonicOn Ω u ↔
      ∀ x ∈ Ω, ∃ W : Set (EucSpace d), W ∈ 𝓝 x ∧ W ⊆ Ω ∧
        (AEMeasurable u (volume.restrict W) ∧ ∫⁻ y in W, (u y).abs < ∞) ∧
        ∀ y : EucSpace d, ∀ r : ℝ, 0 < r → Metric.ball y r ⊆ W →
          (((unitBallVolume d * r ^ d)⁻¹ * ∫ z in Metric.ball y r, (u z).toReal : ℝ) : EReal) ≤ u y := by
  constructor
  · rintro ⟨-, h⟩ x hx
    obtain ⟨W, hW, ⟨hfin, hint⟩, hmv⟩ := h x hx
    have hL1 : IsEL1On u (W ∩ Ω) :=
      ⟨ae_restrict_of_ae_restrict_of_subset inter_subset_left hfin, hint.mono_set inter_subset_left⟩
    refine ⟨W ∩ Ω, inter_mem hW (hΩ.mem_nhds hx), inter_subset_right, (isEL1On_iff u _).1 hL1, ?_⟩
    intro y r hr hsub
    have := hmv y r hr (hsub.trans inter_subset_left)
    rwa [eBallAvg, PoissonBall.setAverage_ball_eq hd _ y hr] at this
  · intro h
    refine ⟨hbot, fun x hx => ?_⟩
    obtain ⟨W, hW, -, hL1, hmv⟩ := h x hx
    refine ⟨W, hW, (isEL1On_iff u W).2 hL1, fun y r hr hsub => ?_⟩
    rw [eBallAvg, PoissonBall.setAverage_ball_eq hd _ y hr]
    exact hmv y r hr hsub

end LaplacianGrowth.Continuum.MeanValueDefinition
