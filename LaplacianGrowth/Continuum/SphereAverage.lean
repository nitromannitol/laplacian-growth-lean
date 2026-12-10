import LaplacianGrowth.Continuum.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Spherical averages, polar coordinates and the mixture of spheres (`chapter-continuous-potential-theory.tex`, 65beea4)

The part of the proof of `l.equivalentdefs` (book lines 343-368) that comes before the divergence theorem: the spherical
average `avg_r u(x)` (`sphereAvg`, definition at lines 318-325) against the surface measure `S` of lines 306-315
(`unitSphereMeasure`, Mathlib's `Measure.toSphere`), polar coordinates, the mixture of spheres, the limit at `r = 0` and the
derivative in `r`. Map of the Lean names to the book (FILL = the book uses or omits the step without proof):

* `integral_polar` (lines 306-315 and 327-333; FILL: the book uses polar coordinates without proof; here from Mathlib's
  `Measure.measurePreserving_homeomorphUnitSphereProd`, `integral_prod_symm`, and `volumeIoiPow`, as in the proof of
  Mathlib's `integral_fun_norm_addHaar`, which is the radial case) with `integral_volumeIoiPow`, `integrable_volumeIoiPow`.
* `setIntegral_ball_polar` (first line of `eq:mixtureofspheres`, lines 328-329; FILL: `∫_{𝔹(x, R)} u = d ω_d ∫_0^R r^{d-1} avg_r
  u(x) dr`, through `integral_polar` applied to `y ↦ 1_{𝔹(x, R)}(y) u(y)` translated to the origin).
* `ballAvg_eq_mixtureOfSpheres` (`eq:mixtureofspheres`, lines 327-333: `Avg_R u(x) = (d/R^d) ∫_0^R r^{d-1} avg_r u(x) dr`).
* `ballAvg_le_of_sphereAvg_le`, `ballAvg_lt_of_sphereAvg_lt` (the use of `eq:mixtureofspheres` at lines 366-367: `avg_r u(x) ≤ u(x)`
  implies `Avg_r u(x) ≤ u(x)`), and `le_ballAvg_of_le_sphereAvg`, `lt_ballAvg_of_lt_sphereAvg` (its use at lines 359-361:
  `avg_r u(x) > u(x)` for `0 < r ≤ s` gives `Avg_r u(x) > u(x)`; for the strict case FILL: `0 < ∫_0^R r^{d-1} dr`).
* `sphereAvg_zero`, `tendsto_sphereAvg`, `tendsto_sphereAvg_nhdsGT` (line 354: `avg_r u(x) → u(x)` as `r ↓ 0`, "since `u` is
  continuous").
* `hasDerivAt_sphereAvg_of_abs_lt`, `hasDerivAt_sphereAvg` (lines 344-347, the first three lines of `eq:herecomesthenormal`:
  `d/dr avg_r u(x) = ⨍_S (∇u)(x + r y) · y dS(y)`; the fourth line, the normal derivative on `∂𝔹(x, r)`, and the divergence theorem
  of lines 352-353 are not here).

Hypotheses. `u` is continuous on a closed ball `closedBall x R` (items 1-3) or of class `C¹` on an open set containing it
(item 4), as the book assumes `u ∈ C²(Ω)` with `cball(x, r) ⊂ Ω` (line 343). Continuity of `u` on spheres is what makes the
Bochner integrals over `S` mean something (a non-measurable `u` would give the junk value `0`), so `tendsto_sphereAvg` is stated
for `u` continuous on a closed ball and not for `u` continuous at `x` only.
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum

section Polar

variable {d : ℕ}

/-- `ℝ^d` is nontrivial for `d ≥ 1`. -/
theorem nontrivial_eucSpace (hd : 1 ≤ d) : Nontrivial (EucSpace d) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  infer_instance

/-- The radial factor of polar coordinates (Mathlib's `volumeIoiPow n`, the Lebesgue measure on `(0, ∞)` with density
`ρ^n`) in terms of Lebesgue measure on `(0, ∞)`. -/
theorem integral_volumeIoiPow (n : ℕ) (h : ℝ → ℝ) :
    ∫ r : Ioi (0 : ℝ), h r.1 ∂(Measure.volumeIoiPow n) = ∫ r in Ioi (0 : ℝ), r ^ n * h r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a : ℝ => Real.toNNReal (a ^ n) • h a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Integrability against `volumeIoiPow n` in terms of Lebesgue measure on `(0, ∞)`. -/
theorem integrable_volumeIoiPow (n : ℕ) (h : ℝ → ℝ) :
    Integrable (fun r : Ioi (0 : ℝ) => h r.1) (Measure.volumeIoiPow n) ↔
      IntegrableOn (fun r : ℝ => r ^ n * h r) (Ioi 0) := by
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp),
    integrableOn_iff_comap_subtypeVal (f := fun r : ℝ => r ^ n * h r) (μ := volume) measurableSet_Ioi]
  refine integrable_congr (.of_forall ?_)
  rintro ⟨x, hx : 0 < x⟩
  simp (disch := positivity) [ENNReal.toReal_ofReal]

/-- Polar coordinates (65beea4 lines 306-315 and 327-333; the book uses them without proof, FILL): for `f ∈ L¹(ℝ^d)`,
`d ≥ 1`, the integrand `ρ ↦ ρ^{d-1} ∫_{S} f(ρ y) dS(y)` (the integral of `f` over the sphere `∂𝔹(0, ρ)` against its surface
measure) is integrable on `(0, ∞)` and its integral is `∫ f`. -/
theorem integral_polar (hd : 1 ≤ d) {f : EucSpace d → ℝ} (hf : Integrable f) :
    IntegrableOn (fun ρ : ℝ => ρ ^ (d - 1) * ∫ y, f (ρ • (y : EucSpace d)) ∂(unitSphereMeasure d)) (Ioi 0) ∧
    ∫ x, f x = ∫ ρ in Ioi (0 : ℝ), ρ ^ (d - 1) * ∫ y, f (ρ • (y : EucSpace d)) ∂(unitSphereMeasure d) := by
  haveI := nontrivial_eucSpace hd
  have hfr : Module.finrank ℝ (EucSpace d) = d := finrank_euclideanSpace_fin
  have hmp := (volume : Measure (EucSpace d)).measurePreserving_homeomorphUnitSphereProd
  rw [hfr] at hmp
  let g : Metric.sphere (0 : EucSpace d) 1 × Ioi (0 : ℝ) → ℝ :=
    fun p => f ((p.2 : ℝ) • (p.1 : EucSpace d))
  have hgf : ∀ x : ({(0)} ᶜ : Set (EucSpace d)), g (homeomorphUnitSphereProd (EucSpace d) x) = f x := by
    intro x
    have h2 := congrArg (fun z : ({(0)} ᶜ : Set (EucSpace d)) => (z : EucSpace d))
      ((homeomorphUnitSphereProd (EucSpace d)).symm_apply_apply x)
    simp only [homeomorphUnitSphereProd_symm_apply_coe] at h2
    show f _ = f _
    rw [h2]
  have hint1 : Integrable (fun x : ({(0)} ᶜ : Set (EucSpace d)) => f x)
      (Measure.comap (↑) (volume : Measure (EucSpace d))) :=
    (integrableOn_iff_comap_subtypeVal (f := f) (s := ({(0)} ᶜ : Set (EucSpace d)))
      (measurableSet_singleton _).compl).1 hf.integrableOn
  have hint2 : Integrable g ((unitSphereMeasure d).prod (Measure.volumeIoiPow (d - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    exact hint1.congr (.of_forall fun x => (hgf x).symm)
  have h1 : ∫ x, f x = ∫ p, g p ∂((unitSphereMeasure d).prod (Measure.volumeIoiPow (d - 1))) := by
    calc ∫ x, f x = ∫ x : ({(0)} ᶜ : Set (EucSpace d)), f x ∂(Measure.comap (↑) (volume : Measure (EucSpace d))) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
      _ = ∫ x : ({(0)} ᶜ : Set (EucSpace d)), g (homeomorphUnitSphereProd (EucSpace d) x)
            ∂(Measure.comap (↑) (volume : Measure (EucSpace d))) := by simp only [hgf]
      _ = _ := hmp.integral_comp (Homeomorph.measurableEmbedding _) g
  have hG := hint2.integral_prod_right
  refine ⟨?_, ?_⟩
  · exact (integrable_volumeIoiPow (d - 1) fun ρ => ∫ y, f (ρ • (y : EucSpace d)) ∂(unitSphereMeasure d)).1 hG
  · rw [h1, integral_prod_symm g hint2,
      integral_volumeIoiPow (d - 1) fun ρ => ∫ y, f (ρ • (y : EucSpace d)) ∂(unitSphereMeasure d)]

end Polar

section Ball

variable {d : ℕ}

/-- The total mass of the surface measure of the unit sphere is `d ω_d` (the normalisation of `avg_r`, 65beea4 lines
318-321), as a real number, `d ≥ 1`. -/
theorem unitSphereMeasure_real_univ_pos (hd : 1 ≤ d) : 0 < (unitSphereMeasure d).real univ := by
  rw [measureReal_def, unitSphereMeasure_univ]
  exact mul_pos (Nat.cast_pos.2 hd) (GreenContinuum.unitBallVolume_pos d)

/-- The spherical average as the normalised sphere integral (65beea4 lines 318-321): `avg_r u(x) = (d ω_d)⁻¹ ∫_S u(x + r y) dS(y)`
on the unit sphere. -/
theorem sphereAvg_eq (u : EucSpace d → ℝ) (x : EucSpace d) (r : ℝ) :
    sphereAvg u x r = (d * unitBallVolume d)⁻¹ * ∫ y, u (x + r • (y : EucSpace d)) ∂(unitSphereMeasure d) := by
  unfold sphereAvg
  rw [average_eq, measureReal_def, unitSphereMeasure_univ, smul_eq_mul]

/-- The sphere integral is `d ω_d` times the spherical average, `d ≥ 1`. -/
theorem integral_sphere_eq_mul_sphereAvg (hd : 1 ≤ d) (u : EucSpace d → ℝ) (x : EucSpace d) (r : ℝ) :
    ∫ y, u (x + r • (y : EucSpace d)) ∂(unitSphereMeasure d) = (d * unitBallVolume d) * sphereAvg u x r := by
  have h : (d : ℝ) * unitBallVolume d ≠ 0 := (mul_pos (Nat.cast_pos.2 hd) (GreenContinuum.unitBallVolume_pos d)).ne'
  rw [sphereAvg_eq, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The point `x + ρ y`, `y` on the unit sphere and `ρ ≥ 0`, lies in the open ball `𝔹(x, R)` iff `ρ < R`. -/
theorem add_smul_mem_ball_iff {x : EucSpace d} {ρ R : ℝ} (hρ : 0 ≤ ρ) (y : Metric.sphere (0 : EucSpace d) 1) :
    x + ρ • (y : EucSpace d) ∈ ball x R ↔ ρ < R := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere y, mul_one,
    Real.norm_of_nonneg hρ]

/-- Integration over a ball in spherical shells (65beea4 lines 328-329, first line of `eq:mixtureofspheres`, in the form
`∫_{𝔹(x, R)} u = d ω_d ∫_0^R r^{d-1} avg_r u(x) dr`; FILL: the book writes it without proof): `u` continuous on the closed
ball `closedBall x R`. The integrand `r ↦ r^{d-1} avg_r u(x)` is integrable on `(0, R)`. -/
theorem setIntegral_ball_polar (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ}
    (hu : ContinuousOn u (closedBall x R)) :
    IntegrableOn (fun ρ : ℝ => ρ ^ (d - 1) * sphereAvg u x ρ) (Ioo 0 R) ∧
    ∫ y in ball x R, u y = (d * unitBallVolume d) * ∫ ρ in Ioo 0 R, ρ ^ (d - 1) * sphereAvg u x ρ := by
  have hc : (d : ℝ) * unitBallVolume d ≠ 0 := (mul_pos (Nat.cast_pos.2 hd) (GreenContinuum.unitBallVolume_pos d)).ne'
  have hIu : IntegrableOn u (ball x R) :=
    (hu.integrableOn_compact (isCompact_closedBall x R)).mono_set ball_subset_closedBall
  have hI : Integrable ((ball x R).indicator u) := (integrable_indicator_iff measurableSet_ball).2 hIu
  set g : EucSpace d → ℝ := fun z => (ball x R).indicator u (x + z) with hg
  have hgint : Integrable g := hI.comp_add_left x
  obtain ⟨hint, heq⟩ := integral_polar hd hgint
  have hgball : ∫ z, g z = ∫ y in ball x R, u y := by
    rw [hg]
    rw [integral_add_left_eq_self (fun z => (ball x R).indicator u z) x]
    exact integral_indicator measurableSet_ball
  have hinner : ∀ ρ ∈ Ioi (0 : ℝ), ρ ^ (d - 1) * ∫ y, g (ρ • (y : EucSpace d)) ∂(unitSphereMeasure d) =
      (Iio R).indicator (fun ρ : ℝ => (d * unitBallVolume d) * (ρ ^ (d - 1) * sphereAvg u x ρ)) ρ := by
    intro ρ hρ
    have hρ0 : 0 ≤ ρ := le_of_lt hρ
    by_cases hρR : ρ < R
    · rw [indicator_of_mem (show ρ ∈ Iio R from hρR)]
      have : ∀ y : Metric.sphere (0 : EucSpace d) 1, g (ρ • (y : EucSpace d)) = u (x + ρ • (y : EucSpace d)) := by
        intro y
        simp only [hg]
        rw [indicator_of_mem ((add_smul_mem_ball_iff hρ0 y).2 hρR)]
      simp_rw [this]
      rw [integral_sphere_eq_mul_sphereAvg hd]
      ring
    · rw [indicator_of_notMem (show ρ ∉ Iio R from hρR)]
      have : ∀ y : Metric.sphere (0 : EucSpace d) 1, g (ρ • (y : EucSpace d)) = 0 := by
        intro y
        simp only [hg]
        rw [indicator_of_notMem (fun h => hρR ((add_smul_mem_ball_iff hρ0 y).1 h))]
      simp_rw [this]
      simp
  refine ⟨?_, ?_⟩
  · have h1 := (integrableOn_congr_fun hinner measurableSet_Ioi).1 hint
    have h2 : IntegrableOn (fun ρ : ℝ => (d * unitBallVolume d) * (ρ ^ (d - 1) * sphereAvg u x ρ)) (Iio R)
        (volume.restrict (Ioi 0)) := (integrable_indicator_iff measurableSet_Iio).1 h1
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi] at h2
    have h3 := h2.const_mul ((d * unitBallVolume d : ℝ)⁻¹)
    refine Integrable.congr h3 (.of_forall fun ρ => ?_)
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · rw [← hgball, heq, setIntegral_congr_fun measurableSet_Ioi hinner,
      setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul]

/-- The volume of a ball (`ω_d R^d`), `R > 0`. -/
theorem measureReal_ball_eq (x : EucSpace d) {R : ℝ} (hR : 0 < R) :
    (volume : Measure (EucSpace d)).real (ball x R) = unitBallVolume d * R ^ d := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hR, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _), mul_comm]
  rfl

/-- `∫_0^R r^{d-1} dr = R^d / d`, `d ≥ 1`. -/
theorem integral_Ioo_pow_pred (hd : 1 ≤ d) (R : ℝ) (hR : 0 ≤ R) :
    ∫ ρ in Ioo 0 R, ρ ^ (d - 1) = R ^ d / d := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR, integral_pow]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp

/-- The mixture of spheres (65beea4 lines 327-333, `eq:mixtureofspheres`): for `u` continuous on `closedBall x R`,
`R > 0`: `⨍_{𝔹(x, R)} u = (d / R^d) ∫_0^R r^{d-1} avg_r u(x) dr`. (The first line of the equation is
`setIntegral_ball_polar`; FILL, the book does not prove it.) -/
theorem ballAvg_eq_mixtureOfSpheres (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall x R)) :
    ⨍ y in ball x R, u y = d / R ^ d * ∫ ρ in Ioo 0 R, ρ ^ (d - 1) * sphereAvg u x ρ := by
  have hω := GreenContinuum.unitBallVolume_pos d
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  have hRd : R ^ d ≠ 0 := (pow_pos hR d).ne'
  rw [setAverage_eq, measureReal_ball_eq x hR, (setIntegral_ball_polar hd hu).2, smul_eq_mul]
  field_simp

/-- The comparison of the ball average with the spherical averages (65beea4 lines 366-367: `avg_r u(x) ≤ u(x)` for all small `r`
implies `Avg_r u(x) ≤ u(x)`, by `eq:mixtureofspheres`): if `avg_ρ u(x) ≤ c` for `0 < ρ < R` then `⨍_{𝔹(x, R)} u ≤ c`. -/
theorem ballAvg_le_of_sphereAvg_le (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall x R)) {c : ℝ} (h : ∀ ρ ∈ Ioo 0 R, sphereAvg u x ρ ≤ c) :
    ⨍ y in ball x R, u y ≤ c := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hRd : 0 < R ^ d := pow_pos hR d
  have hint := (setIntegral_ball_polar hd hu).1
  have hint2 : IntegrableOn (fun ρ : ℝ => ρ ^ (d - 1) * c) (Ioo 0 R) := by
    have : ContinuousOn (fun ρ : ℝ => ρ ^ (d - 1) * c) (Icc 0 R) := by fun_prop
    exact (this.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hle : ∫ ρ in Ioo 0 R, ρ ^ (d - 1) * sphereAvg u x ρ ≤ ∫ ρ in Ioo 0 R, ρ ^ (d - 1) * c := by
    refine setIntegral_mono_on hint hint2 measurableSet_Ioo fun ρ hρ => ?_
    exact mul_le_mul_of_nonneg_left (h ρ hρ) (pow_nonneg hρ.1.le _)
  rw [integral_mul_const, integral_Ioo_pow_pred hd R hR.le] at hle
  rw [ballAvg_eq_mixtureOfSpheres hd hR hu]
  calc (d : ℝ) / R ^ d * ∫ ρ in Ioo 0 R, ρ ^ (d - 1) * sphereAvg u x ρ
      ≤ d / R ^ d * (R ^ d / d * c) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = c := by field_simp

/-- The strict version of `ballAvg_le_of_sphereAvg_le` (65beea4 lines 359-361 and 366-367; the strict case uses `0 < ∫_0^R r^{d-1} dr`):
if `avg_ρ u(x) < c` for `0 < ρ < R` then `⨍_{𝔹(x, R)} u < c`. -/
theorem ballAvg_lt_of_sphereAvg_lt (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall x R)) {c : ℝ} (h : ∀ ρ ∈ Ioo 0 R, sphereAvg u x ρ < c) :
    ⨍ y in ball x R, u y < c := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hRd : 0 < R ^ d := pow_pos hR d
  have hint := (setIntegral_ball_polar hd hu).1
  have hint2 : IntegrableOn (fun ρ : ℝ => ρ ^ (d - 1) * c) (Ioo 0 R) := by
    have : ContinuousOn (fun ρ : ℝ => ρ ^ (d - 1) * c) (Icc 0 R) := by fun_prop
    exact (this.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hdiff : IntegrableOn (fun ρ : ℝ => ρ ^ (d - 1) * c - ρ ^ (d - 1) * sphereAvg u x ρ) (Ioo 0 R) :=
    hint2.sub hint
  have hpos : 0 < ∫ ρ in Ioo 0 R, (ρ ^ (d - 1) * c - ρ ^ (d - 1) * sphereAvg u x ρ) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hdiff]
    · have hsub : Ioo 0 R ⊆ Function.support (fun ρ : ℝ => ρ ^ (d - 1) * c - ρ ^ (d - 1) * sphereAvg u x ρ) ∩ Ioo 0 R := by
        intro ρ hρ
        refine ⟨?_, hρ⟩
        have h1 : 0 < ρ ^ (d - 1) := pow_pos hρ.1 _
        have h2 := h ρ hρ
        simp only [Function.mem_support, ne_eq]
        nlinarith
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo]
      simpa using hR
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      refine .of_forall fun ρ hρ => ?_
      have h1 : 0 ≤ ρ ^ (d - 1) := pow_nonneg hρ.1.le _
      have h2 := h ρ hρ
      simp only [Pi.zero_apply]
      nlinarith
  rw [integral_sub hint2 hint, integral_mul_const, integral_Ioo_pow_pred hd R hR.le] at hpos
  rw [ballAvg_eq_mixtureOfSpheres hd hR hu]
  calc (d : ℝ) / R ^ d * ∫ ρ in Ioo 0 R, ρ ^ (d - 1) * sphereAvg u x ρ
      < d / R ^ d * (R ^ d / d * c) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = c := by field_simp

/-- The spherical average of `-u` is minus that of `u`. -/
theorem sphereAvg_neg (u : EucSpace d → ℝ) (x : EucSpace d) (r : ℝ) :
    sphereAvg (fun y => -u y) x r = -sphereAvg u x r := by
  unfold sphereAvg
  exact average_neg _ _

/-- The reversed comparison (65beea4 lines 359-361: `avg_r u(x) > u(x)` for `0 < r ≤ s` gives `Avg_r u(x) > u(x)`): if
`c ≤ avg_ρ u(x)` for `0 < ρ < R` then `c ≤ ⨍_{𝔹(x, R)} u`. -/
theorem le_ballAvg_of_le_sphereAvg (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall x R)) {c : ℝ} (h : ∀ ρ ∈ Ioo 0 R, c ≤ sphereAvg u x ρ) :
    c ≤ ⨍ y in ball x R, u y := by
  have h1 := ballAvg_le_of_sphereAvg_le hd hR (u := fun y => -u y) hu.neg (c := -c) fun ρ hρ => by
    rw [sphereAvg_neg]
    linarith [h ρ hρ]
  have h2 : ⨍ y in ball x R, -u y = -⨍ y in ball x R, u y := average_neg _ _
  linarith

/-- The strict reversed comparison (65beea4 lines 359-361): if `c < avg_ρ u(x)` for `0 < ρ < R` then `c < ⨍_{𝔹(x, R)} u`. -/
theorem lt_ballAvg_of_lt_sphereAvg (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall x R)) {c : ℝ} (h : ∀ ρ ∈ Ioo 0 R, c < sphereAvg u x ρ) :
    c < ⨍ y in ball x R, u y := by
  have h1 := ballAvg_lt_of_sphereAvg_lt hd hR (u := fun y => -u y) hu.neg (c := -c) fun ρ hρ => by
    rw [sphereAvg_neg]
    linarith [h ρ hρ]
  have h2 : ⨍ y in ball x R, -u y = -⨍ y in ball x R, u y := average_neg _ _
  linarith

end Ball

section Derivative

variable {d : ℕ}

/-- The total mass of the surface measure is `d ω_d` (as a real number). -/
theorem unitSphereMeasure_real_univ (d : ℕ) : (unitSphereMeasure d).real univ = d * unitBallVolume d := by
  rw [measureReal_def, unitSphereMeasure_univ]

/-- The value at the centre (65beea4 line 354: `avg_r u(x) → u(x)`, the value of the limit): `avg_0 u(x) = u(x)`, `d ≥ 1`. -/
theorem sphereAvg_zero (hd : 1 ≤ d) (u : EucSpace d → ℝ) (x : EucSpace d) : sphereAvg u x 0 = u x := by
  haveI := nontrivial_eucSpace hd
  haveI : NeZero (unitSphereMeasure d) := ⟨Measure.toSphere_ne_zero _⟩
  unfold sphereAvg
  simp only [zero_smul, add_zero]
  exact average_const _ _

/-- For `u` continuous on `closedBall x R` and `|r| ≤ R`, `y ↦ u(x + r y)` is continuous on the unit sphere. -/
theorem continuous_comp_sphere {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ}
    (hu : ContinuousOn u (closedBall x R)) {r : ℝ} (hr : |r| ≤ R) :
    Continuous fun y : Metric.sphere (0 : EucSpace d) 1 => u (x + r • (y : EucSpace d)) :=
  hu.comp_continuous (f := fun y : Metric.sphere (0 : EucSpace d) 1 => x + r • (y : EucSpace d)) (by fun_prop)
    fun y => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere y, mul_one,
        Real.norm_eq_abs]
      exact hr

/-- Integrability of `y ↦ u(x + r y)` on the unit sphere. -/
theorem integrable_comp_sphere {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ}
    (hu : ContinuousOn u (closedBall x R)) {r : ℝ} (hr : |r| ≤ R) :
    Integrable (fun y : Metric.sphere (0 : EucSpace d) 1 => u (x + r • (y : EucSpace d))) (unitSphereMeasure d) :=
  (continuous_comp_sphere hu hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The limit of the spherical averages at the centre (65beea4 line 354, "`avg_r u(x) → u(x)` as `r ↓ 0`, since `u` is
continuous"), for `u` continuous on a closed ball around `x`, `d ≥ 1`. (Continuity at `x` alone does not suffice: the sphere
integrals need `u` measurable on spheres, which the book has from continuity of `u` near `x`.) -/
theorem tendsto_sphereAvg (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall x R)) : Tendsto (sphereAvg u x) (𝓝 0) (𝓝 (u x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcx : ContinuousAt u x := hu.continuousAt (closedBall_mem_nhds x hR)
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousAt_iff.1 hcx (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ hR)] with r hr
  rw [mem_ball, Real.dist_eq, sub_zero] at hr
  have hrδ : |r| < δ := lt_of_lt_of_le hr (min_le_left _ _)
  have hrR : |r| ≤ R := (lt_of_lt_of_le hr (min_le_right _ _)).le
  have hCpos : 0 < (d : ℝ) * unitBallVolume d := mul_pos (Nat.cast_pos.2 hd) (GreenContinuum.unitBallVolume_pos d)
  have hint := integrable_comp_sphere hu hrR
  have hsub : sphereAvg u x r - u x =
      ((d : ℝ) * unitBallVolume d)⁻¹ * ∫ y, (u (x + r • (y : EucSpace d)) - u x) ∂(unitSphereMeasure d) := by
    rw [integral_sub hint (integrable_const _), integral_const, unitSphereMeasure_real_univ, smul_eq_mul,
      sphereAvg_eq, mul_sub, ← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul]
  have hbound : ‖∫ y, (u (x + r • (y : EucSpace d)) - u x) ∂(unitSphereMeasure d)‖ ≤
      ε / 2 * ((d : ℝ) * unitBallVolume d) := by
    have := norm_integral_le_of_norm_le_const (μ := unitSphereMeasure d)
      (f := fun y : Metric.sphere (0 : EucSpace d) 1 => u (x + r • (y : EucSpace d)) - u x) (C := ε / 2) ?_
    · rwa [unitSphereMeasure_real_univ] at this
    · refine .of_forall fun y => ?_
      have hy : dist (x + r • (y : EucSpace d)) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs]
        exact hrδ
      have := hδu hy
      rw [Real.dist_eq] at this
      simpa only [Real.norm_eq_abs] using this.le
  rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.2 hCpos), ← Real.norm_eq_abs]
  calc ((d : ℝ) * unitBallVolume d)⁻¹ * ‖∫ y, (u (x + r • (y : EucSpace d)) - u x) ∂(unitSphereMeasure d)‖
      ≤ ((d : ℝ) * unitBallVolume d)⁻¹ * (ε / 2 * ((d : ℝ) * unitBallVolume d)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hCpos.le)
    _ = ε / 2 := by
        have h1 : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
        have h2 : unitBallVolume d ≠ 0 := (GreenContinuum.unitBallVolume_pos d).ne'
        field_simp
    _ < ε := half_lt_self hε

/-- The one-sided form of `tendsto_sphereAvg` (`r ↓ 0`, 65beea4 line 354). -/
theorem tendsto_sphereAvg_nhdsGT (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall x R)) : Tendsto (sphereAvg u x) (𝓝[>] 0) (𝓝 (u x)) :=
  (tendsto_sphereAvg hd hR hu).mono_left nhdsWithin_le_nhds

/-- Differentiation under the sphere integral (65beea4 lines 344-347, the first three lines of `eq:herecomesthenormal`):
`d/dr avg_r u(x) = ⨍_S d/dr [u(x + r y)] dS(y) = ⨍_S (∇u)(x + r y) · y dS(y)`, for `u` of class `C¹` on an open set `U`
containing `closedBall x R` and `|r| < R` (the book writes it for `cball(x, r) ⊂ Ω`; the proof is the one the book indicates,
Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with the bound `sup_{cball(x, R)} |∇u|`). -/
theorem hasDerivAt_sphereAvg_of_abs_lt {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ} {U : Set (EucSpace d)}
    (hU : IsOpen U) (hxU : closedBall x R ⊆ U) (hu : ContDiffOn ℝ 1 u U) {r : ℝ} (hr : |r| < R) :
    HasDerivAt (fun ρ => sphereAvg u x ρ)
      (⨍ y, fderiv ℝ u (x + r • (y : EucSpace d)) (y : EucSpace d) ∂(unitSphereMeasure d)) r := by
  have hcu : ContinuousOn u (closedBall x R) := hu.continuousOn.mono hxU
  have hdf : ContinuousOn (fderiv ℝ u) U := hu.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn (hdf.mono hxU)
  set ε : ℝ := R - |r| with hεdef
  have hε : 0 < ε := sub_pos.2 hr
  have hs : ball r ε ∈ 𝓝 r := ball_mem_nhds r hε
  -- the radii of the ball `ball r ε` are smaller than `R` in absolute value
  have habs : ∀ ρ ∈ ball r ε, |ρ| ≤ R := by
    intro ρ hρ
    rw [mem_ball, Real.dist_eq] at hρ
    have := abs_sub_abs_le_abs_sub ρ r
    linarith
  -- the point `x + ρ y` lies in `closedBall x R`
  have hmem : ∀ ρ ∈ ball r ε, ∀ y : Metric.sphere (0 : EucSpace d) 1,
      x + ρ • (y : EucSpace d) ∈ closedBall x R := by
    intro ρ hρ y
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere y, mul_one,
      Real.norm_eq_abs]
    exact habs ρ hρ
  have hF'cont : Continuous fun y : Metric.sphere (0 : EucSpace d) 1 =>
      fderiv ℝ u (x + r • (y : EucSpace d)) (y : EucSpace d) := by
    have h1 : Continuous fun y : Metric.sphere (0 : EucSpace d) 1 => fderiv ℝ u (x + r • (y : EucSpace d)) :=
      (hdf.mono hxU).comp_continuous (f := fun y : Metric.sphere (0 : EucSpace d) 1 => x + r • (y : EucSpace d))
        (by fun_prop) (fun y => hmem r (mem_ball_self hε) y)
    exact h1.clm_apply continuous_subtype_val
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := unitSphereMeasure d)
    (F := fun ρ (y : Metric.sphere (0 : EucSpace d) 1) => u (x + ρ • (y : EucSpace d)))
    (F' := fun ρ (y : Metric.sphere (0 : EucSpace d) 1) => fderiv ℝ u (x + ρ • (y : EucSpace d)) (y : EucSpace d))
    (bound := fun _ => C) (x₀ := r) (s := ball r ε) hs
    (by
      filter_upwards [hs] with ρ hρ
      exact (continuous_comp_sphere hcu (habs ρ hρ)).aestronglyMeasurable)
    (integrable_comp_sphere hcu hr.le)
    hF'cont.aestronglyMeasurable
    (by
      refine .of_forall fun y ρ hρ => ?_
      calc ‖fderiv ℝ u (x + ρ • (y : EucSpace d)) (y : EucSpace d)‖
          ≤ ‖fderiv ℝ u (x + ρ • (y : EucSpace d))‖ * ‖(y : EucSpace d)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C := by
            rw [norm_eq_of_mem_sphere y, mul_one]
            exact hC _ (hmem ρ hρ y))
    (integrable_const C)
    (by
      refine .of_forall fun y ρ hρ => ?_
      have hz : x + ρ • (y : EucSpace d) ∈ U := hxU (hmem ρ hρ y)
      have h1 : HasFDerivAt u (fderiv ℝ u (x + ρ • (y : EucSpace d))) (x + ρ • (y : EucSpace d)) :=
        ((hu.differentiableOn_one.differentiableAt (hU.mem_nhds hz))).hasFDerivAt
      have h2 : HasDerivAt (fun ρ : ℝ => x + ρ • (y : EucSpace d)) (y : EucSpace d) ρ := by
        simpa using ((hasDerivAt_id ρ).smul_const (y : EucSpace d)).const_add x
      exact h1.comp_hasDerivAt ρ h2)
  have hfun : (fun ρ => sphereAvg u x ρ) =
      fun ρ => ((d : ℝ) * unitBallVolume d)⁻¹ * ∫ y, u (x + ρ • (y : EucSpace d)) ∂(unitSphereMeasure d) := by
    funext ρ
    exact sphereAvg_eq u x ρ
  rw [hfun, average_eq, unitSphereMeasure_real_univ, smul_eq_mul]
  exact key.2.const_mul _

/-- Differentiation under the sphere integral for `0 < r < R` (65beea4 lines 344-347): for `u` of class `C¹` on an open set
`U ⊇ closedBall x R`,
`HasDerivAt (avg_· u(x)) (⨍_S (∇u)(x + r y) · y dS(y)) r`. -/
theorem hasDerivAt_sphereAvg {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ} {U : Set (EucSpace d)}
    (hU : IsOpen U) (hxU : closedBall x R ⊆ U) (hu : ContDiffOn ℝ 1 u U) {r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    HasDerivAt (fun ρ => sphereAvg u x ρ)
      (⨍ y, fderiv ℝ u (x + r • (y : EucSpace d)) (y : EucSpace d) ∂(unitSphereMeasure d)) r :=
  hasDerivAt_sphereAvg_of_abs_lt hU hxU hu (by rw [abs_of_pos hr0]; exact hrR)

end Derivative

end LaplacianGrowth.Continuum
