import LaplacianGrowth.Continuum.Basic

/-!
# The surface measure of a sphere and the spherical averaging operator

Moved from `LaplacianGrowth/Book/Definitions/DefinitionsPotential.lean` (the Book theorem
`d_spherical_averaging_operator` is `spherical_averaging_operator`). The measure `r^{d-1} (y ↦ x + r y)_* S` (`S` the
surface measure of the unit sphere, Mathlib's `toSphere`) has the printed values
`d r^{d-1} Leb(Cone(A ∩ ∂𝔹(x, r) - x) ∩ 𝔹(0, 1))` (`surfMeasure_apply`, from Mathlib's `toSphere_apply'`: the cone over
a set of the unit sphere, cut at radius `1`, is `(0, 1) · A` up to the origin), so every measure with these values is
this one, and its normalized integral is `sphereAvg`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace LaplacianGrowth.Continuum.SphereSurfaceMeasure

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### The spherical averaging operator -/

section Sphere

variable {d : ℕ}

/-- The cone `Cone(A ∩ ∂𝔹(x, r) - x) = {t (a - x) : t ≥ 0, a ∈ A ∩ ∂𝔹(x, r)}` of the statement. -/
def sphereCone (x : EucSpace d) (r : ℝ) (A : Set (EucSpace d)) : Set (EucSpace d) :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ a ∈ A ∩ Metric.sphere x r, z = t • (a - x)}

/-- The map `y ↦ x + r y` from the unit sphere onto `∂𝔹(x, r)`. -/
noncomputable def sphereMap (x : EucSpace d) (r : ℝ) : Metric.sphere (0 : EucSpace d) 1 → EucSpace d :=
  fun y => x + r • (y : EucSpace d)

theorem measurableEmbedding_sphereMap (x : EucSpace d) {r : ℝ} (hr : 0 < r) :
    MeasurableEmbedding (sphereMap x r) := by
  let e : EucSpace d ≃ₜ EucSpace d := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x)
  have he : ∀ z, e z = x + r • z := fun _ => rfl
  have : sphereMap x r = e ∘ (Subtype.val : Metric.sphere (0 : EucSpace d) 1 → EucSpace d) := by
    funext y; simp [sphereMap, he]
  rw [this]
  exact e.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet)

/-- The surface measure of `∂𝔹(x, r)`: `r^{d-1}` times the image of the surface measure of the unit sphere under
`y ↦ x + r y`. -/
noncomputable def surfMeasure (x : EucSpace d) (r : ℝ) : Measure (EucSpace d) :=
  ENNReal.ofReal (r ^ (d - 1)) • (unitSphereMeasure d).map (sphereMap x r)

/-- The cone of the statement, cut at radius `1`, lies between `(0, 1) · B` and `(0, 1) · B ∪ {0}`, `B` the points `b`
of the unit sphere with `x + r b ∈ A`. -/
theorem sphereCone_inter_ball_subset (x : EucSpace d) {r : ℝ} (hr : 0 < r) (A : Set (EucSpace d)) :
    Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap x r ⁻¹' A) : Set (EucSpace d)) ⊆ sphereCone x r A ∩ ball 0 1 ∧
      sphereCone x r A ∩ ball 0 1 ⊆
        Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap x r ⁻¹' A) : Set (EucSpace d)) ∪ {0} := by
  constructor
  · rintro _ ⟨s, ⟨hs0, hs1⟩, _, ⟨b, hbA, rfl⟩, rfl⟩
    have hb : ‖(b : EucSpace d)‖ = 1 := by simp
    refine ⟨⟨s / r, (div_pos hs0 hr).le, x + r • (b : EucSpace d), ⟨hbA, ?_⟩, ?_⟩, ?_⟩
    · simp [norm_smul, hb, abs_of_pos hr]
    · simp only [add_sub_cancel_left, smul_smul]
      rw [div_mul_cancel₀ s hr.ne']
    · simp [norm_smul, hb, abs_of_pos hs0, hs1]
  · rintro z ⟨⟨t, ht, a, ⟨haA, hax⟩, rfl⟩, hz1⟩
    by_cases hz : t • (a - x) = 0
    · exact Or.inr hz
    left
    have hax' : ‖a - x‖ = r := by simpa [dist_eq_norm] using hax
    have ht0 : 0 < t := lt_of_le_of_ne ht (by rintro rfl; simp at hz)
    have hz1' : t * r < 1 := by simpa [norm_smul, hax', abs_of_pos ht0] using hz1
    have hbs : r⁻¹ • (a - x) ∈ Metric.sphere (0 : EucSpace d) 1 := by
      simp [norm_smul, hax', abs_of_pos hr, hr.ne']
    refine ⟨t * r, ⟨mul_pos ht0 hr, hz1'⟩, _, ⟨⟨_, hbs⟩, ?_, rfl⟩, ?_⟩
    · simp [sphereMap, smul_smul, hr.ne', haA]
    · simp only [smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]

/-- The printed values of the surface measure: `S(A) = d r^{d-1} Leb(Cone(A ∩ ∂𝔹(x, r) - x) ∩ 𝔹(0, 1))`. -/
theorem surfMeasure_apply (hd : 1 ≤ d) (x : EucSpace d) {r : ℝ} (hr : 0 < r) {A : Set (EucSpace d)}
    (hA : MeasurableSet A) :
    surfMeasure x r A = ENNReal.ofReal (d * r ^ (d - 1)) * volume (sphereCone x r A ∩ ball 0 1) := by
  haveI : Nontrivial (EucSpace d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hme := measurableEmbedding_sphereMap x hr
  obtain ⟨h1, h2⟩ := sphereCone_inter_ball_subset x hr A
  have hvol : volume (sphereCone x r A ∩ ball 0 1) =
      volume (Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap x r ⁻¹' A) : Set (EucSpace d))) :=
    le_antisymm ((measure_mono h2).trans ((measure_union_le _ _).trans (by simp))) (measure_mono h1)
  rw [surfMeasure, Measure.smul_apply, hme.map_apply, unitSphereMeasure,
    Measure.toSphere_apply' _ (hme.measurable hA), hvol, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, smul_eq_mul]
  ring

/-- The normalized integral against the surface measure of `∂𝔹(x, r)` is `sphereAvg`. -/
theorem sphereAvg_eq_integral_surfMeasure (x : EucSpace d) {r : ℝ} (hr : 0 < r) (u : EucSpace d → ℝ) :
    sphereAvg u x r = (d * unitBallVolume d * r ^ (d - 1))⁻¹ * ∫ y, u y ∂surfMeasure x r := by
  have hme := measurableEmbedding_sphereMap x hr
  have hrd : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr.ne'
  rw [surfMeasure, integral_smul_measure, hme.integral_map, sphereAvg, average_eq, measureReal_def,
    unitSphereMeasure_univ, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul, mul_inv, mul_inv]
  simp only [sphereMap]
  field_simp

end Sphere

/-- `anchor:Spherical Averaging Operator` (`chapter-continuous-potential-theory.tex` lines 318-325 at `65beea4`): the
measure `surfMeasure x r` has the printed values (`surfMeasure_apply`), every measure with these values is equal to it,
and `sphereAvg` is its normalized integral (`sphereAvg_eq_integral_surfMeasure`). -/
theorem spherical_averaging_operator : ∀ d : ℕ, 1 ≤ d → ∀ (x : EucSpace d) (r : ℝ), 0 < r →
    (∃ S : Measure (EucSpace d), ∀ A : Set (EucSpace d), MeasurableSet A →
        S A = ENNReal.ofReal (d * r ^ (d - 1)) *
          volume ({z | ∃ t : ℝ, 0 ≤ t ∧ ∃ a ∈ A ∩ Metric.sphere x r, z = t • (a - x)} ∩ Metric.ball 0 1)) ∧
    ∀ S : Measure (EucSpace d), (∀ A : Set (EucSpace d), MeasurableSet A →
        S A = ENNReal.ofReal (d * r ^ (d - 1)) *
          volume ({z | ∃ t : ℝ, 0 ≤ t ∧ ∃ a ∈ A ∩ Metric.sphere x r, z = t • (a - x)} ∩ Metric.ball 0 1)) →
      ∀ u : EucSpace d → ℝ, sphereAvg u x r = (d * unitBallVolume d * r ^ (d - 1))⁻¹ * ∫ y, u y ∂S := by
  intro d hd x r hr
  refine ⟨⟨_, fun A hA => surfMeasure_apply hd x hr hA⟩, fun S hS u => ?_⟩
  have hSeq : S = surfMeasure x r :=
    Measure.ext fun A hA => (hS A hA).trans (surfMeasure_apply hd x hr hA).symm
  rw [hSeq, sphereAvg_eq_integral_surfMeasure x hr u]

end LaplacianGrowth.Continuum.SphereSurfaceMeasure
