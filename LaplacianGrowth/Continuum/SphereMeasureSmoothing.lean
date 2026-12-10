import LaplacianGrowth.Continuum.Planar
import LaplacianGrowth.Continuum.Poisson
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Smoothing a measure on the sphere, and rotationally invariant measures on the sphere

Exercises `x.spherical-measure-smoothing` and `x.rotation-invariant-sphere-measure` of
`chapter-continuous-potential-theory.tex` (book pin `65beea4`, lines 2233-2245 and 2248-2253), by the two solutions of
`chapter-solutions.tex` (lines 289-315 and 317-324), in every dimension `d`.

A Borel probability measure `μ` on `∂𝔹(0, 1) ⊂ ℝ^d` is a measure on the subtype `Metric.sphere (0 : EucSpace d) 1`, as
the surface measure `S = unitSphereMeasure d` is. The distance of the subtype is the distance of `ℝ^d`, so
`Metric.ball x r` in the subtype is `𝔹(x, r) ∩ ∂𝔹(0, 1)`.

Map of the Lean names to the solutions (FILL = a step the book leaves to the reader):

* Solution `spherical-measure-smoothing`: `surfaceMeasure_ball_eq` (lines 290-292, `c_r` does not depend on `x`),
  `integral_sphericalSmoothing` (lines 292-305, Fubini), `abs_setAverage_ball_sub_le` and
  `abs_integral_sphericalSmoothing_sub_le` (lines 306-311, the bound by the supremum),
  `tendsto_integral_sphericalSmoothing` (lines 312-313, weak convergence), `isProbabilityMeasure_sphericalSmoothing`
  (lines 313-314, `φ ≡ 1`). FILLs: `exists_linearIsometryEquiv_apply_eq`, `sphereEquiv_preimage_ball`,
  `surfaceMeasure_ball_pos`, `measurable_measure_ball`, `integrable_indicator_dist_lt_mul`,
  `integrable_setAverage_ball`.
* Solution `rotation-invariant-sphere-measure`: `measure_ball_eq_of_rotationInvariant` (lines 318-319),
  `sphericalSmoothing_eq_of_rotationInvariant` (lines 319-322), `eq_inv_smul_surfaceMeasure_of_rotationInvariant`
  (lines 322-323), and the exercise, `eq_normalized_surfaceMeasure_of_rotationInvariant`. FILLs:
  `det_reflection_orthogonal_span_singleton`, `exists_ne_zero_inner_eq_zero`, `exists_rotation_apply_eq`.
* The case `d = 2` in the complex plane: `integral_eq_circleAverage_of_rotationInvariant`, from the exercise through
  `eq_map_coe_of_rotationInvariant` (measures on `ℝ^d` carried by the sphere), `exists_mul_of_det_eq_one` and
  `circleMapMeasure`.
-/

open MeasureTheory Metric Set Filter Topology

namespace LaplacianGrowth.Continuum

namespace SphereMeasureSmoothing

open Poisson

variable {d : ℕ}

/-- The measure `μ_r` of exercise `x.spherical-measure-smoothing` (65beea4 lines 2236-2242):
`μ_r(A) = ∫_A μ(𝔹(x, r)) / S(𝔹(x, r) ∩ ∂𝔹(0, 1)) dS(x)`, the measure with density
`x ↦ μ(𝔹(x, r)) / S(𝔹(x, r) ∩ ∂𝔹(0, 1))` with respect to the surface measure `S` of the unit sphere. Here `μ` is a
measure on the sphere, and `Metric.ball x r` is the ball of the sphere, `𝔹(x, r) ∩ ∂𝔹(0, 1)`. -/
noncomputable def sphericalSmoothing (μ : Measure (sphere (0 : EucSpace d) 1)) (r : ℝ) :
    Measure (sphere (0 : EucSpace d) 1) :=
  (unitSphereMeasure d).withDensity fun x => μ (ball x r) / unitSphereMeasure d (ball x r)

/-! ### Solution `spherical-measure-smoothing` -/


/-- FILL (the solution's "by rotational invariance", `chapter-solutions.tex` line 290): for two points `x`, `y` of the
sphere there is an orthogonal map `Q` with `Qx = y`, the reflection in the hyperplane orthogonal to `x - y` (Mathlib's
`Submodule.reflection_sub`). This holds in every dimension; for a rotation see `exists_rotation_apply_eq`. -/
theorem exists_linearIsometryEquiv_apply_eq (x y : sphere (0 : EucSpace d) 1) :
    ∃ Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d, sphereEquiv Q x = y := by
  have h : ‖(x : EucSpace d)‖ = ‖(y : EucSpace d)‖ := by
    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]
  exact ⟨_, Subtype.ext (Submodule.reflection_sub h)⟩

/-- FILL: an orthogonal map `Q` carries `𝔹(x, r) ∩ ∂𝔹(0, 1)` onto `𝔹(Qx, r) ∩ ∂𝔹(0, 1)`, since it preserves
distances. -/
theorem sphereEquiv_preimage_ball (Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d) (x : sphere (0 : EucSpace d) 1) (r : ℝ) :
    sphereEquiv Q ⁻¹' ball (sphereEquiv Q x) r = ball x r := by
  ext z
  simp only [mem_preimage, mem_ball, Subtype.dist_eq, sphereEquiv_apply, Q.dist_map]

/-- DIFFERENCE OF FORM (E-046): the map carrying `x` to `y` is the
reflection `exists_linearIsometryEquiv_apply_eq`, an orthogonal map, not a rotation: the frozen statement includes
`d = 1`, where the only rotation is the identity; the invariance of `S` under all orthogonal maps is the fact the book
uses (CPT 524).

Solution `spherical-measure-smoothing`, `chapter-solutions.tex` lines 290-292: "By rotational invariance, the
surface measure `c_r` of `𝔹(x, r) ∩ ∂𝔹(0, 1)` does not depend on the point `x` of the sphere." The invariance of `S` is
`Poisson.measurePreserving_sphereEquiv`. -/
theorem surfaceMeasure_ball_eq (x y : sphere (0 : EucSpace d) 1) (r : ℝ) :
    unitSphereMeasure d (ball x r) = unitSphereMeasure d (ball y r) := by
  obtain ⟨Q, rfl⟩ := exists_linearIsometryEquiv_apply_eq x y
  rw [← sphereEquiv_preimage_ball Q x r,
    (measurePreserving_sphereEquiv Q).measure_preimage measurableSet_ball.nullMeasurableSet]

/-- FILL (used at `chapter-solutions.tex` line 299, the division by `c_r`): `c_r > 0` for `r > 0`, since
`𝔹(x, r) ∩ ∂𝔹(0, 1)` is a nonempty open set of the sphere and `S` is positive on such sets (Mathlib's
`Measure.toSphere.instIsOpenPosMeasure`). -/
theorem surfaceMeasure_ball_pos (x : sphere (0 : EucSpace d) 1) {r : ℝ} (hr : 0 < r) :
    0 < unitSphereMeasure d (ball x r) :=
  isOpen_ball.measure_pos _ ⟨x, mem_ball_self hr⟩

/-- FILL (the density of `μ_r`, 65beea4 lines 2238-2240, is a Borel function): `x ↦ μ(𝔹(x, r))` is measurable, as the
measure of the sections of the open set `{(x, y) : |y - x| < r}`. -/
theorem measurable_measure_ball (μ : Measure (sphere (0 : EucSpace d) 1)) [SFinite μ] (r : ℝ) :
    Measurable fun x : sphere (0 : EucSpace d) 1 => μ (ball x r) := by
  have hs : MeasurableSet {p : sphere (0 : EucSpace d) 1 × sphere (0 : EucSpace d) 1 | dist p.2 p.1 < r} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  exact measurable_measure_prodMk_left hs

/-- FILL (the hypothesis of Fubini's theorem at `chapter-solutions.tex` lines 292-293): the function
`(x, y) ↦ c φ(x) 1_{|y - x| < r}` is integrable for `S ⊗ μ`, being bounded and measurable. -/
theorem integrable_indicator_dist_lt_mul (μ : Measure (sphere (0 : EucSpace d) 1)) [IsFiniteMeasure μ]
    {φ : sphere (0 : EucSpace d) 1 → ℝ} (hφ : Continuous φ) (c r : ℝ) :
    Integrable (Function.uncurry fun x y : sphere (0 : EucSpace d) 1 => if dist y x < r then c * φ x else 0)
      ((unitSphereMeasure d).prod μ) := by
  have hs : MeasurableSet {p : sphere (0 : EucSpace d) 1 × sphere (0 : EucSpace d) 1 | dist p.2 p.1 < r} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hcont : Continuous fun p : sphere (0 : EucSpace d) 1 × sphere (0 : EucSpace d) 1 => c * φ p.1 := by fun_prop
  have hint := (hcont.integrable_of_hasCompactSupport (μ := (unitSphereMeasure d).prod μ)
    (HasCompactSupport.of_compactSpace _)).indicator hs
  refine hint.congr (Eventually.of_forall fun p => ?_)
  simp [Function.uncurry, indicator]

/-- Solution `spherical-measure-smoothing`, `chapter-solutions.tex` lines 292-305: "If `φ` is continuous on the sphere,
then by Fubini's theorem `∫ φ dμ_r = ∫ (c_r⁻¹ ∫_{𝔹(y, r) ∩ ∂𝔹(0, 1)} φ(x) dS(x)) dμ(y)`." The inner expression is written
as the average `⨍` of `φ` over `𝔹(y, r) ∩ ∂𝔹(0, 1)` for `S`, which is `c_r⁻¹ ∫ φ dS` with
`c_r = S(𝔹(y, r) ∩ ∂𝔹(0, 1))` (`surfaceMeasure_ball_eq`). Here `μ` is a finite measure. The steps of the
computation: the density of `μ_r`, `μ(𝔹(x, r)) = ∫ 1_{|y - x| < r} dμ(y)`, Fubini, and the symmetry of `|y - x| < r`. -/
theorem integral_sphericalSmoothing (μ : Measure (sphere (0 : EucSpace d) 1)) [IsFiniteMeasure μ] {r : ℝ}
    (hr : 0 < r) {φ : sphere (0 : EucSpace d) 1 → ℝ} (hφ : Continuous φ) :
    ∫ x, φ x ∂(sphericalSmoothing μ r) = ∫ y, ⨍ x in ball y r, φ x ∂(unitSphereMeasure d) ∂μ := by
  rcases isEmpty_or_nonempty (sphere (0 : EucSpace d) 1) with hX | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  set c : ℝ := (unitSphereMeasure d).real (ball x₀ r) with hc_def
  have hc : ∀ x, (unitSphereMeasure d).real (ball x r) = c := fun x => by
    rw [hc_def, measureReal_def, measureReal_def, surfaceMeasure_ball_eq x x₀ r]
  have hlt : ∀ᵐ x ∂(unitSphereMeasure d), μ (ball x r) / unitSphereMeasure d (ball x r) < ⊤ :=
    Eventually.of_forall fun x =>
      ENNReal.div_lt_top (measure_ne_top _ _) (surfaceMeasure_ball_pos x hr).ne'
  have hmeas : Measurable fun x : sphere (0 : EucSpace d) 1 => μ (ball x r) / unitSphereMeasure d (ball x r) :=
    (measurable_measure_ball μ r).div (measurable_measure_ball (unitSphereMeasure d) r)
  calc ∫ x, φ x ∂(sphericalSmoothing μ r)
      = ∫ x, (μ (ball x r) / unitSphereMeasure d (ball x r)).toReal • φ x ∂(unitSphereMeasure d) :=
        integral_withDensity_eq_integral_toReal_smul hmeas hlt φ
    _ = ∫ x, ∫ y, (if dist y x < r then c⁻¹ * φ x else 0) ∂μ ∂(unitSphereMeasure d) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have h : (fun y : sphere (0 : EucSpace d) 1 => if dist y x < r then c⁻¹ * φ x else 0) =
            (ball x r).indicator fun _ => c⁻¹ * φ x := by
          ext y
          simp [indicator, mem_ball]
        simp only [h, integral_indicator_const _ measurableSet_ball, ENNReal.toReal_div, ← measureReal_def, hc,
          smul_eq_mul]
        ring
    _ = ∫ y, ∫ x, (if dist y x < r then c⁻¹ * φ x else 0) ∂(unitSphereMeasure d) ∂μ :=
        integral_integral_swap (integrable_indicator_dist_lt_mul μ hφ c⁻¹ r)
    _ = ∫ y, ⨍ x in ball y r, φ x ∂(unitSphereMeasure d) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have h : (fun x : sphere (0 : EucSpace d) 1 => if dist y x < r then c⁻¹ * φ x else 0) =
            (ball y r).indicator fun x => c⁻¹ * φ x := by
          ext x
          simp [indicator, mem_ball, dist_comm]
        simp only [h, integral_indicator measurableSet_ball, setAverage_eq, hc, integral_const_mul, smul_eq_mul]

/-- Solution `spherical-measure-smoothing`, `chapter-solutions.tex` lines 306-311, the pointwise step: if
`|φ(x) - φ(y)| ≤ ω` whenever `|x - y| < r`, the average of `φ` over `𝔹(y, r) ∩ ∂𝔹(0, 1)` differs from `φ(y)` by at
most `ω`. -/
theorem abs_setAverage_ball_sub_le {r : ℝ} (hr : 0 < r)
    {φ : sphere (0 : EucSpace d) 1 → ℝ} (hφ : Continuous φ) {ω : ℝ}
    (hω : ∀ x y, dist x y < r → |φ x - φ y| ≤ ω) (y : sphere (0 : EucSpace d) 1) :
    |⨍ x in ball y r, φ x ∂(unitSphereMeasure d) - φ y| ≤ ω := by
  have h0 : unitSphereMeasure d (ball y r) ≠ 0 := (surfaceMeasure_ball_pos y hr).ne'
  have htop : unitSphereMeasure d (ball y r) ≠ ⊤ := measure_ne_top _ _
  have hint : IntegrableOn φ (ball y r) (unitSphereMeasure d) :=
    (hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hcpos : 0 < (unitSphereMeasure d).real (ball y r) := ENNReal.toReal_pos h0 htop
  have h1 : ⨍ x in ball y r, φ x ∂(unitSphereMeasure d) - φ y =
      ((unitSphereMeasure d).real (ball y r))⁻¹ * ∫ x in ball y r, (φ x - φ y) ∂(unitSphereMeasure d) := by
    rw [integral_sub hint (integrableOn_const htop), setIntegral_const, setAverage_eq, smul_eq_mul, smul_eq_mul]
    field_simp
  have h2 : ‖∫ x in ball y r, (φ x - φ y) ∂(unitSphereMeasure d)‖ ≤ ω * (unitSphereMeasure d).real (ball y r) :=
    norm_setIntegral_le_of_norm_le_const htop.lt_top fun x hx => hω x y hx
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hcpos), inv_mul_le_iff₀ hcpos, mul_comm]
  exact h2

/-- FILL (for the difference of the two integrals at `chapter-solutions.tex` lines 306-307): the function
`y ↦ c_r⁻¹ ∫_{𝔹(y, r) ∩ ∂𝔹(0, 1)} φ dS` is integrable for `μ`, by Fubini's theorem. -/
theorem integrable_setAverage_ball (μ : Measure (sphere (0 : EucSpace d) 1)) [IsFiniteMeasure μ] (r : ℝ)
    {φ : sphere (0 : EucSpace d) 1 → ℝ} (hφ : Continuous φ) :
    Integrable (fun y => ⨍ x in ball y r, φ x ∂(unitSphereMeasure d)) μ := by
  rcases isEmpty_or_nonempty (sphere (0 : EucSpace d) 1) with hX | ⟨⟨x₀⟩⟩
  · exact Integrable.of_isEmpty
  set c : ℝ := (unitSphereMeasure d).real (ball x₀ r) with hc_def
  have hc : ∀ x, (unitSphereMeasure d).real (ball x r) = c := fun x => by
    rw [hc_def, measureReal_def, measureReal_def, surfaceMeasure_ball_eq x x₀ r]
  refine (integrable_indicator_dist_lt_mul μ hφ c⁻¹ r).integral_prod_right.congr (Eventually.of_forall fun y => ?_)
  have h : (fun x : sphere (0 : EucSpace d) 1 => if dist y x < r then c⁻¹ * φ x else 0) =
      (ball y r).indicator fun x => c⁻¹ * φ x := by
    ext x
    simp [indicator, mem_ball, dist_comm]
  simp only [Function.uncurry, h, integral_indicator measurableSet_ball, setAverage_eq, hc, integral_const_mul,
    smul_eq_mul]

/-- Solution `spherical-measure-smoothing`, `chapter-solutions.tex` lines 306-311: "the absolute difference between
this expression and `∫ φ dμ` is at most `sup{|φ(x) - φ(y)| : |x - y| < r}`", stated for every bound `ω` of the set of
the supremum. -/
theorem abs_integral_sphericalSmoothing_sub_le (μ : Measure (sphere (0 : EucSpace d) 1)) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) {φ : sphere (0 : EucSpace d) 1 → ℝ} (hφ : Continuous φ) {ω : ℝ}
    (hω : ∀ x y, dist x y < r → |φ x - φ y| ≤ ω) :
    |∫ x, φ x ∂(sphericalSmoothing μ r) - ∫ x, φ x ∂μ| ≤ ω := by
  have hint : Integrable φ μ := hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sphericalSmoothing μ hr hφ, ← integral_sub (integrable_setAverage_ball μ r hφ) hint]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y => ⨍ x in ball y r, φ x ∂(unitSphereMeasure d) - φ y) (C := ω)
    (Eventually.of_forall fun y => abs_setAverage_ball_sub_le hr hφ hω y)
  simpa using h

/-- Solution `spherical-measure-smoothing`, `chapter-solutions.tex` lines 312-313: "which tends to zero with `r` by
uniform continuity. This proves weak convergence": `∫ φ dμ_r → ∫ φ dμ` as `r ↓ 0`, for `φ` continuous on the sphere
(the sphere is compact, so `φ` is uniformly continuous). -/
theorem tendsto_integral_sphericalSmoothing (μ : Measure (sphere (0 : EucSpace d) 1)) [IsProbabilityMeasure μ]
    {φ : sphere (0 : EucSpace d) 1 → ℝ} (hφ : Continuous φ) :
    Tendsto (fun r : ℝ => ∫ x, φ x ∂(sphericalSmoothing μ r)) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hφ) (ε / 2)
    (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  rw [Real.dist_eq]
  have hω : ∀ x y, dist x y < r → |φ x - φ y| ≤ ε / 2 := fun x y hxy =>
    (Real.dist_eq _ _ ▸ h (hxy.trans hr.2)).le
  linarith [abs_integral_sphericalSmoothing_sub_le μ hr.1 hφ hω]

/-- Solution `spherical-measure-smoothing`, `chapter-solutions.tex` lines 313-314: "taking `φ ≡ 1` in the first display
shows that each `μ_r` is a probability measure". -/
theorem isProbabilityMeasure_sphericalSmoothing (μ : Measure (sphere (0 : EucSpace d) 1)) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (sphericalSmoothing μ r) := by
  have h := integral_sphericalSmoothing μ hr (φ := fun _ => (1 : ℝ)) continuous_const
  have h1 : ∀ y : sphere (0 : EucSpace d) 1, ⨍ _ in ball y r, (1 : ℝ) ∂(unitSphereMeasure d) = 1 := fun y =>
    setAverage_const (surfaceMeasure_ball_pos y hr).ne' (measure_ne_top _ _) 1
  simp only [h1, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  refine ⟨?_⟩
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact h

/-! ### Rotations -/

/-- FILL: the reflection in the hyperplane orthogonal to `v ≠ 0` has determinant `-1` (Mathlib's
`Submodule.det_reflection`). -/
theorem det_reflection_orthogonal_span_singleton {v : EucSpace d} (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : EucSpace d →ₗ[ℝ] EucSpace d) = -1 := by
  have h := Submodule.det_reflection (ℝ ∙ v)ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h
  exact h

/-- FILL: for `d ≥ 2` and `y ≠ 0` there is `u ≠ 0` orthogonal to `y`. -/
theorem exists_ne_zero_inner_eq_zero (hd : 2 ≤ d) {y : EucSpace d} (hy : y ≠ 0) :
    ∃ u : EucSpace d, u ≠ 0 ∧ y ∈ (ℝ ∙ u)ᗮ := by
  haveI : Fact (Module.finrank ℝ (EucSpace d) = (d - 1) + 1) := ⟨by
    rw [finrank_euclideanSpace_fin]; omega⟩
  have hfin : 0 < Module.finrank ℝ (ℝ ∙ y)ᗮ := by
    rw [Submodule.finrank_orthogonal_span_singleton (n := d - 1) hy]; omega
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hfin
  refine ⟨u, fun h => hu (Subtype.ext h), ?_⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 u.2

/-- FILL (the solution's "by rotational invariance", `chapter-solutions.tex` line 318): for `d ≥ 2` the rotations
(linear isometries of determinant `1`) act transitively on the sphere. For `x ≠ y`: the reflection in the hyperplane
orthogonal to `x - y` takes `x` to `y`, the reflection in a hyperplane containing `y` fixes `y`, and the product of two
reflections has determinant `1`. -/
theorem exists_rotation_apply_eq (hd : 2 ≤ d) (x y : sphere (0 : EucSpace d) 1) :
    ∃ Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d,
      LinearMap.det (Q.toLinearEquiv : EucSpace d →ₗ[ℝ] EucSpace d) = 1 ∧ sphereEquiv Q x = y := by
  by_cases hxy : x = y
  · refine ⟨LinearIsometryEquiv.refl ℝ _, ?_, ?_⟩
    · exact LinearMap.det_id
    · exact Subtype.ext (by simp [hxy])
  have hnorm : ‖(x : EucSpace d)‖ = ‖(y : EucSpace d)‖ := by
    rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]
  have hsub : (x : EucSpace d) - y ≠ 0 := fun h => hxy (Subtype.ext (sub_eq_zero.1 h))
  have hy : (y : EucSpace d) ≠ 0 := ne_zero_of_mem_unit_sphere y
  obtain ⟨u, hu, hyu⟩ := exists_ne_zero_inner_eq_zero hd hy
  refine ⟨(ℝ ∙ ((x : EucSpace d) - y))ᗮ.reflection.trans (ℝ ∙ u)ᗮ.reflection, ?_, ?_⟩
  · have h : (((ℝ ∙ ((x : EucSpace d) - y))ᗮ.reflection.trans (ℝ ∙ u)ᗮ.reflection).toLinearEquiv :
        EucSpace d →ₗ[ℝ] EucSpace d) =
        ((ℝ ∙ u)ᗮ.reflection.toLinearEquiv : EucSpace d →ₗ[ℝ] EucSpace d) ∘ₗ
          ((ℝ ∙ ((x : EucSpace d) - y))ᗮ.reflection.toLinearEquiv : EucSpace d →ₗ[ℝ] EucSpace d) := rfl
    rw [h, LinearMap.det_comp, det_reflection_orthogonal_span_singleton hu,
      det_reflection_orthogonal_span_singleton hsub]
    norm_num
  · refine Subtype.ext ?_
    rw [sphereEquiv_apply, LinearIsometryEquiv.trans_apply, Submodule.reflection_sub hnorm,
      Submodule.reflection_mem_subspace_eq_self hyu]

/-- Solution `rotation-invariant-sphere-measure`, `chapter-solutions.tex` lines 318-319: "By rotational invariance,
`μ(𝔹(x, r))` does not depend on `x ∈ ∂𝔹(0, 1)`." -/
theorem measure_ball_eq_of_rotationInvariant (hd : 2 ≤ d) (μ : Measure (sphere (0 : EucSpace d) 1))
    (hinv : ∀ Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d,
      LinearMap.det (Q.toLinearEquiv : EucSpace d →ₗ[ℝ] EucSpace d) = 1 → μ.map (sphereEquiv Q) = μ)
    (x y : sphere (0 : EucSpace d) 1) (r : ℝ) : μ (ball x r) = μ (ball y r) := by
  obtain ⟨Q, hQ, rfl⟩ := exists_rotation_apply_eq hd x y
  conv_rhs => rw [← hinv Q hQ]
  rw [(sphereEquiv Q).map_apply, sphereEquiv_preimage_ball]

/-- Solution `rotation-invariant-sphere-measure`, `chapter-solutions.tex` lines 319-322: "Hence the measure `μ_r` from
Exercise `x.spherical-measure-smoothing` has constant density with respect to surface measure, and since it is a
probability measure, it is the normalized surface measure." The normalized surface measure is written here as
`S(∂𝔹(0, 1))⁻¹ S`. -/
theorem sphericalSmoothing_eq_of_rotationInvariant (hd : 2 ≤ d) (μ : Measure (sphere (0 : EucSpace d) 1))
    [IsProbabilityMeasure μ]
    (hinv : ∀ Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d,
      LinearMap.det (Q.toLinearEquiv : EucSpace d →ₗ[ℝ] EucSpace d) = 1 → μ.map (sphereEquiv Q) = μ)
    {r : ℝ} (hr : 0 < r) :
    sphericalSmoothing μ r = (unitSphereMeasure d univ)⁻¹ • unitSphereMeasure d := by
  obtain ⟨x₀⟩ : Nonempty (sphere (0 : EucSpace d) 1) := μ.nonempty_of_neZero
  have hdens : (fun x : sphere (0 : EucSpace d) 1 => μ (ball x r) / unitSphereMeasure d (ball x r)) =
      fun _ => μ (ball x₀ r) / unitSphereMeasure d (ball x₀ r) := by
    funext x
    rw [measure_ball_eq_of_rotationInvariant hd μ hinv x x₀ r, surfaceMeasure_ball_eq x x₀ r]
  have h1 : sphericalSmoothing μ r =
      (μ (ball x₀ r) / unitSphereMeasure d (ball x₀ r)) • unitSphereMeasure d := by
    rw [sphericalSmoothing, hdens, withDensity_const]
  have h2 : μ (ball x₀ r) / unitSphereMeasure d (ball x₀ r) * unitSphereMeasure d univ = 1 := by
    have h := (isProbabilityMeasure_sphericalSmoothing μ hr).measure_univ
    rwa [h1, Measure.smul_apply, smul_eq_mul] at h
  rw [h1, ENNReal.eq_inv_of_mul_eq_one_left h2]

/-- Solution `rotation-invariant-sphere-measure`, `chapter-solutions.tex` lines 322-323: "Letting `r ↓ 0`, by the weak
convergence of that exercise the same holds for `μ`." FILL: two finite Borel measures with the same integrals of
continuous functions are equal (Mathlib's `ext_of_forall_integral_eq_of_IsFiniteMeasure`). -/
theorem eq_inv_smul_surfaceMeasure_of_rotationInvariant (hd : 2 ≤ d) (μ : Measure (sphere (0 : EucSpace d) 1))
    [IsProbabilityMeasure μ]
    (hinv : ∀ Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d,
      LinearMap.det (Q.toLinearEquiv : EucSpace d →ₗ[ℝ] EucSpace d) = 1 → μ.map (sphereEquiv Q) = μ) :
    μ = (unitSphereMeasure d univ)⁻¹ • unitSphereMeasure d := by
  haveI : IsProbabilityMeasure ((unitSphereMeasure d univ)⁻¹ • unitSphereMeasure d) := by
    rw [← sphericalSmoothing_eq_of_rotationInvariant hd μ hinv one_pos]
    exact isProbabilityMeasure_sphericalSmoothing μ one_pos
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine tendsto_nhds_unique (tendsto_integral_sphericalSmoothing μ f.continuous) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [sphericalSmoothing_eq_of_rotationInvariant hd μ hinv hr]

/-- The normalization of the surface measure (65beea4 line 321, `d ω_d`): `S(∂𝔹(0, 1))⁻¹ = (d ω_d)⁻¹`, `d ≥ 1`. -/
theorem inv_surfaceMeasure_univ (hd : 1 ≤ d) :
    (unitSphereMeasure d univ)⁻¹ = ENNReal.ofReal (((d : ℝ) * unitBallVolume d)⁻¹) := by
  have hpos : 0 < (d : ℝ) * unitBallVolume d := by
    rw [← unitSphereMeasure_univ]
    exact unitSphereMeasure_real_univ_pos hd
  rw [ENNReal.ofReal_inv_of_pos hpos, ← unitSphereMeasure_univ, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Exercise `x.rotation-invariant-sphere-measure` (65beea4 lines 2248-2253; Solution
`rotation-invariant-sphere-measure`, `chapter-solutions.tex` lines 317-324): for `d ≥ 2`, a rotationally invariant
Borel probability measure on the sphere `∂𝔹(0, 1)` is the normalized surface measure `(d ω_d)⁻¹ S`. -/
theorem eq_normalized_surfaceMeasure_of_rotationInvariant (hd : 2 ≤ d) (μ : Measure (sphere (0 : EucSpace d) 1))
    [IsProbabilityMeasure μ]
    (hinv : ∀ Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d,
      LinearMap.det (Q.toLinearEquiv : EucSpace d →ₗ[ℝ] EucSpace d) = 1 → μ.map (sphereEquiv Q) = μ) :
    μ = ENNReal.ofReal (((d : ℝ) * unitBallVolume d)⁻¹) • unitSphereMeasure d := by
  rw [← inv_surfaceMeasure_univ (by omega)]
  exact eq_inv_smul_surfaceMeasure_of_rotationInvariant hd μ hinv

/-- Exercise `x.rotation-invariant-sphere-measure` for a measure on `ℝ^d` carried by the sphere: for `d ≥ 2`, a
probability measure `ν` on `ℝ^d` with `ν(∂𝔹(0, 1)) = 1` whose image under every rotation is `ν` is the image of the
normalized surface measure under the inclusion of the sphere. FILL: `ν` is the image of its restriction to the sphere,
to which `eq_normalized_surfaceMeasure_of_rotationInvariant` applies. -/
theorem eq_map_coe_of_rotationInvariant (hd : 2 ≤ d) (ν : Measure (EucSpace d)) [IsProbabilityMeasure ν]
    (hν : ν (sphere 0 1) = 1)
    (hinv : ∀ Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d,
      LinearMap.det (Q.toLinearEquiv : EucSpace d →ₗ[ℝ] EucSpace d) = 1 → ν.map Q = ν) :
    ν = (ENNReal.ofReal (((d : ℝ) * unitBallVolume d)⁻¹) • unitSphereMeasure d).map Subtype.val := by
  have hemb : MeasurableEmbedding (Subtype.val : sphere (0 : EucSpace d) 1 → EucSpace d) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hmap : (ν.comap (Subtype.val : sphere (0 : EucSpace d) 1 → EucSpace d)).map Subtype.val = ν := by
    rw [hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one isClosed_sphere.measurableSet).2 hν)
  haveI : IsProbabilityMeasure (ν.comap (Subtype.val : sphere (0 : EucSpace d) 1 → EucSpace d)) := ⟨by
    rw [hemb.comap_apply, image_univ, Subtype.range_coe]
    exact hν⟩
  have hinv' : ∀ Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d,
      LinearMap.det (Q.toLinearEquiv : EucSpace d →ₗ[ℝ] EucSpace d) = 1 →
        (ν.comap (Subtype.val : sphere (0 : EucSpace d) 1 → EucSpace d)).map (sphereEquiv Q) = ν.comap Subtype.val := by
    intro Q hQ
    have h : ((ν.comap (Subtype.val : sphere (0 : EucSpace d) 1 → EucSpace d)).map (sphereEquiv Q)).map
        Subtype.val = ν := by
      rw [Measure.map_map hemb.measurable (sphereEquiv Q).measurable]
      have hcomp : (Subtype.val : sphere (0 : EucSpace d) 1 → EucSpace d) ∘ sphereEquiv Q = Q ∘ Subtype.val := rfl
      rw [hcomp, ← Measure.map_map Q.continuous.measurable hemb.measurable, hmap, hinv Q hQ]
    rw [← hemb.comap_map ((ν.comap (Subtype.val : sphere (0 : EucSpace d) 1 → EucSpace d)).map (sphereEquiv Q)), h]
  rw [← eq_normalized_surfaceMeasure_of_rotationInvariant hd _ hinv', hmap]

/-! ### The case `d = 2` in the complex plane -/

section Plane

open Complex Planar Real

/-- FILL: a rotation of `ℝ²` is, through `ℂ = ℝ²` (`Planar.planarEquiv`), the multiplication by some `c` with
`|c| = 1` (Mathlib's `linear_isometry_complex`: a linear isometry of `ℂ` is `z ↦ az` or `z ↦ a z̄`, and the second has
determinant `-1`). -/
theorem exists_mul_of_det_eq_one (Q : EucSpace 2 ≃ₗᵢ[ℝ] EucSpace 2)
    (hQ : LinearMap.det (Q.toLinearEquiv : EucSpace 2 →ₗ[ℝ] EucSpace 2) = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℂ, Q (planarEquiv z) = planarEquiv (c * z) := by
  have hdet : LinearMap.det ((((planarEquiv.trans Q).trans planarEquiv.symm).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) = 1 := by
    have h : ((((planarEquiv.trans Q).trans planarEquiv.symm).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) =
        (planarEquiv.symm.toLinearEquiv : EucSpace 2 →ₗ[ℝ] ℂ) ∘ₗ (Q.toLinearEquiv : EucSpace 2 →ₗ[ℝ] EucSpace 2) ∘ₗ
          (planarEquiv.symm.toLinearEquiv.symm : ℂ →ₗ[ℝ] EucSpace 2) := rfl
    rw [h, LinearMap.det_conj, hQ]
  rcases linear_isometry_complex ((planarEquiv.trans Q).trans planarEquiv.symm) with ⟨a, ha | ha⟩
  · refine ⟨a, Circle.norm_coe a, fun z => ?_⟩
    have h := congrArg (fun g : ℂ ≃ₗᵢ[ℝ] ℂ => planarEquiv (g z)) ha
    simpa [rotation_apply] using h
  · exfalso
    rw [ha] at hdet
    have h : ((conjLIE.trans (rotation a)).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
        ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ (conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := rfl
    rw [h, LinearMap.det_comp, det_rotation, det_conjLIE] at hdet
    norm_num at hdet

/-- The image in `ℝ²` of the normalized Lebesgue measure `(2π)⁻¹ dθ` of `(0, 2π]` under `θ ↦ e^{iθ}`: the measure whose
integrals are Mathlib's circle averages (`integral_circleMapMeasure`). -/
noncomputable def circleMapMeasure : Measure (EucSpace 2) :=
  (ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure ℝ).restrict (Ioc 0 (2 * π))).map fun θ : ℝ =>
    planarEquiv (circleMap 0 1 θ)

/-- The map `θ ↦ e^{iθ}`, as a map to `ℝ²`, is measurable. -/
theorem measurable_planarEquiv_circleMap : Measurable fun θ : ℝ => planarEquiv (circleMap 0 1 θ) :=
  (planarEquiv.continuous.comp (continuous_circleMap 0 1)).measurable

/-- `(2π)⁻¹ dθ` on `(0, 2π]` is a probability measure. -/
theorem isProbabilityMeasure_normalized_Ioc :
    IsProbabilityMeasure (ENNReal.ofReal (2 * π)⁻¹ • (volume : Measure ℝ).restrict (Ioc 0 (2 * π))) := ⟨by
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ two_pi_pos.ne', ENNReal.ofReal_one]⟩

/-- `circleMapMeasure` is a probability measure. -/
theorem isProbabilityMeasure_circleMapMeasure : IsProbabilityMeasure circleMapMeasure := by
  haveI := isProbabilityMeasure_normalized_Ioc
  exact Measure.isProbabilityMeasure_map measurable_planarEquiv_circleMap.aemeasurable

/-- `circleMapMeasure` is carried by the unit circle. -/
theorem circleMapMeasure_sphere : circleMapMeasure (sphere 0 1) = 1 := by
  haveI := isProbabilityMeasure_normalized_Ioc
  have h : (fun θ : ℝ => planarEquiv (circleMap 0 1 θ)) ⁻¹' sphere 0 1 = univ := by
    ext θ
    simp [planarEquiv.norm_map]
  rw [circleMapMeasure, Measure.map_apply measurable_planarEquiv_circleMap isClosed_sphere.measurableSet, h]
  exact measure_univ

/-- The integral for `circleMapMeasure` is `(2π)⁻¹ ∫_0^{2π} G(e^{iθ}) dθ`. -/
theorem integral_circleMapMeasure {G : EucSpace 2 → ℝ} (hG : Measurable G) :
    ∫ w, G w ∂circleMapMeasure = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, G (planarEquiv (circleMap 0 1 θ)) := by
  rw [circleMapMeasure, integral_map measurable_planarEquiv_circleMap.aemeasurable hG.aestronglyMeasurable,
    integral_smul_measure, intervalIntegral.integral_of_le two_pi_pos.le,
    ENNReal.toReal_ofReal (inv_nonneg.2 two_pi_pos.le), smul_eq_mul]

/-- `circleMapMeasure` is rotationally invariant: a rotation is `z ↦ e^{iα} z` (`exists_mul_of_det_eq_one`),
`e^{iα} e^{iθ} = e^{i(θ + α)}`, and the integral of a `2π`-periodic function over an interval of length `2π` does not
depend on the interval (Mathlib's `Function.Periodic.intervalIntegral_add_eq`). -/
theorem map_circleMapMeasure (Q : EucSpace 2 ≃ₗᵢ[ℝ] EucSpace 2)
    (hQ : LinearMap.det (Q.toLinearEquiv : EucSpace 2 →ₗ[ℝ] EucSpace 2) = 1) :
    circleMapMeasure.map Q = circleMapMeasure := by
  obtain ⟨c, hc, hQc⟩ := exists_mul_of_det_eq_one Q hQ
  obtain ⟨α, rfl⟩ := (Complex.norm_eq_one_iff c).1 hc
  haveI := isProbabilityMeasure_circleMapMeasure
  haveI : IsProbabilityMeasure (circleMapMeasure.map Q) :=
    Measure.isProbabilityMeasure_map Q.continuous.measurable.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map Q.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_circleMapMeasure (G := fun w => f (Q w)) (f.continuous.comp Q.continuous).measurable,
    integral_circleMapMeasure f.continuous.measurable]
  congr 1
  have hper : Function.Periodic (fun θ : ℝ => f (planarEquiv (circleMap 0 1 θ))) (2 * π) := fun θ => by
    simp only [periodic_circleMap 0 1 θ]
  have hshift : ∀ θ : ℝ, Q (planarEquiv (circleMap 0 1 θ)) = planarEquiv (circleMap 0 1 (θ + α)) := fun θ => by
    rw [hQc, circleMap_zero, circleMap_zero]
    congr 1
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  calc ∫ θ in (0 : ℝ)..2 * π, f (Q (planarEquiv (circleMap 0 1 θ)))
      = ∫ θ in (0 : ℝ)..2 * π, f (planarEquiv (circleMap 0 1 (θ + α))) := by simp only [hshift]
    _ = ∫ θ in (0 + α)..(2 * π + α), f (planarEquiv (circleMap 0 1 θ)) :=
        intervalIntegral.integral_comp_add_right (fun θ => f (planarEquiv (circleMap 0 1 θ))) α
    _ = ∫ θ in (0 : ℝ)..2 * π, f (planarEquiv (circleMap 0 1 θ)) := by
        have h := hper.intervalIntegral_add_eq α 0
        rw [zero_add] at h ⊢
        rw [add_comm (2 * π) α]
        exact h

/-- The case `d = 2` of `x.rotation-invariant-sphere-measure` for `circleMapMeasure`: it is the image of the normalized
surface measure of the unit circle of `ℝ²`. -/
theorem circleMapMeasure_eq :
    circleMapMeasure = (ENNReal.ofReal ((((2 : ℕ) : ℝ) * unitBallVolume 2)⁻¹) • unitSphereMeasure 2).map Subtype.val :=
  haveI := isProbabilityMeasure_circleMapMeasure
  eq_map_coe_of_rotationInvariant le_rfl circleMapMeasure circleMapMeasure_sphere map_circleMapMeasure

/-- The case `d = 2` of `x.rotation-invariant-sphere-measure` in the complex plane (used in the proof of
`l.harmonic-exit`, 65beea4 lines 1475-1477: "a rotation-invariant probability measure on a circle is uniform"): if `ν`
is a probability measure on `ℂ` with `ν(∂𝔹(0, r)) = 1`, `r > 0`, whose image under `z ↦ cz` is `ν` for every `c` with
`|c| = 1`, then `∫ g dν = (2π)⁻¹ ∫_0^{2π} g(r e^{iθ}) dθ` (Mathlib's `Real.circleAverage g 0 r`) for every Borel
function `g`. Both `ν`, scaled by `r⁻¹` and read in `ℝ²`, and `circleMapMeasure` are rotationally invariant probability
measures carried by the unit circle, so both are the normalized surface measure (`eq_map_coe_of_rotationInvariant`). -/
theorem integral_eq_circleAverage_of_rotationInvariant (ν : Measure ℂ) [IsProbabilityMeasure ν] {r : ℝ} (hr : 0 < r)
    (hν : ν (sphere 0 r) = 1) (hinv : ∀ c : ℂ, ‖c‖ = 1 → ν.map (fun z => c * z) = ν) {g : ℂ → ℝ}
    (hg : Measurable g) : ∫ z, g z ∂ν = circleAverage g 0 r := by
  have hTm : Measurable fun z : ℂ => planarEquiv (r⁻¹ • z) :=
    (planarEquiv.continuous.comp (continuous_const_smul r⁻¹)).measurable
  haveI : IsProbabilityMeasure (ν.map fun z : ℂ => planarEquiv (r⁻¹ • z)) :=
    Measure.isProbabilityMeasure_map hTm.aemeasurable
  have hsph : (ν.map fun z : ℂ => planarEquiv (r⁻¹ • z)) (sphere 0 1) = 1 := by
    rw [Measure.map_apply hTm isClosed_sphere.measurableSet, ← hν]
    congr 1
    ext z
    simp only [mem_preimage, mem_sphere_zero_iff_norm, planarEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr)]
    rw [inv_mul_eq_one₀ hr.ne']
    exact eq_comm
  have hrot : ∀ Q : EucSpace 2 ≃ₗᵢ[ℝ] EucSpace 2,
      LinearMap.det (Q.toLinearEquiv : EucSpace 2 →ₗ[ℝ] EucSpace 2) = 1 →
        (ν.map fun z : ℂ => planarEquiv (r⁻¹ • z)).map Q = ν.map fun z : ℂ => planarEquiv (r⁻¹ • z) := by
    intro Q hQ
    obtain ⟨c, hc, hQc⟩ := exists_mul_of_det_eq_one Q hQ
    rw [Measure.map_map Q.continuous.measurable hTm]
    have hcomp : (Q ∘ fun z : ℂ => planarEquiv (r⁻¹ • z)) = (fun z : ℂ => planarEquiv (r⁻¹ • z)) ∘ fun z => c * z := by
      funext z
      simp only [Function.comp, hQc, mul_smul_comm]
    rw [hcomp, ← Measure.map_map hTm (measurable_const_mul c), hinv c hc]
  have h2 : (ν.map fun z : ℂ => planarEquiv (r⁻¹ • z)) = circleMapMeasure :=
    (eq_map_coe_of_rotationInvariant le_rfl _ hsph hrot).trans circleMapMeasure_eq.symm
  have hG : Measurable fun w : EucSpace 2 => g (r • planarEquiv.symm w) :=
    hg.comp ((continuous_const_smul r).comp planarEquiv.symm.continuous).measurable
  calc ∫ z, g z ∂ν = ∫ z, g (r • planarEquiv.symm (planarEquiv (r⁻¹ • z))) ∂ν := by
        simp only [LinearIsometryEquiv.symm_apply_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    _ = ∫ w, g (r • planarEquiv.symm w) ∂(ν.map fun z : ℂ => planarEquiv (r⁻¹ • z)) :=
        (integral_map hTm.aemeasurable hG.aestronglyMeasurable).symm
    _ = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, g (r • planarEquiv.symm (planarEquiv (circleMap 0 1 θ))) := by
        rw [h2, integral_circleMapMeasure hG]
    _ = circleAverage g 0 r := by
        simp only [LinearIsometryEquiv.symm_apply_apply, circleMap_zero, Complex.real_smul, Complex.ofReal_one,
          one_mul, circleAverage_def, smul_eq_mul]

end Plane

end SphereMeasureSmoothing

end LaplacianGrowth.Continuum
