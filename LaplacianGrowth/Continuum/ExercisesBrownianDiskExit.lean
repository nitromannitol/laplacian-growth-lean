import LaplacianGrowth.Continuum.Brownian.HarmonicExit
import LaplacianGrowth.Continuum.Brownian.BeurlingEstimateSteps
import LaplacianGrowth.Continuum.PoissonBall
import LaplacianGrowth.Continuum.Planar
import LaplacianGrowth.Continuum.ArcsinePotential
import LaplacianGrowth.Continuum.Brownian.Scaling
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The exit law of a disk, `eq:disk-exit-law` (`chapter-continuous-potential-theory.tex`, lines 1503-1520, pin `65beea4`)

The solution of `x.halfdisk-exit` (line 1382) uses "the harmonic measure `eq:disk-exit-law` of the disk" of radius `s`.
The chapter derives it for the unit disk after `l.harmonic-exit` (lines 1503-1519), then passes to radius `s` "by
scaling" (lines 1519-1520). In the printed order (the library has `l.harmonic-exit` as `Brownian.harmonic_exit` and
`t.poisson` in `ℝ^d` as `PoissonBall.poissonExtension`):

* `pker s w θ = (s² - |w|²)/|s e^{iθ} - w|²`, the density of the exit point at `s e^{iθ}` w.r.t. `dθ/2π`; `pker 1 w θ`
  is the Poisson kernel `P(w, e^{iθ})` of the unit disk;
* unit disk, lines 1504-1511: `integral_exit_unitDisk`, `E_w[f(Z_{τ_1}); τ_1 < ∞] = (2π)⁻¹ ∫_0^{2π} f(e^{iθ}) P(w, e^{iθ}) dθ`
  for continuous `f` on the circle (the Poisson integral `eq:2dimPois` of `f`, from `t.poisson` transferred to `ℂ` by
  `Planar.planarEquiv`; `Brownian.harmonic_exit`);
* unit disk, lines 1511-1517: `exitLaw_eq_unit`, `measure_exit_mem_unit`, the law `eq:disk-exit-law` of `Z_{τ_1}` on Borel
  sets ("two finite measures ... are equal", `ext_of_forall_integral_eq_of_IsFiniteMeasure`);
* "by scaling", lines 1519-1520: `t ↦ Z_{s²t}/s` is planar Brownian motion from `w/s` (`IsPlanarBrownian.scale`); its
  exit event from the unit disk is the exit event of `Z` from the disk of radius `s`, and its exit point is `Z_{τ_s}/s`
  (`setOf_exit_scale`, `exitPoint_scale`); pushing `eq:disk-exit-law` forward by `y ↦ s y`, with
  `P(w/s, e^{iθ}) = pker s w θ` (`pker_one_div`), gives `measure_exit_mem`:
  `P_w{τ_s < ∞, Z_{τ_s} ∈ A} = (2π)⁻¹ ∫_{θ ∈ (-π/2, 3π/2], s e^{iθ} ∈ A} pker s w θ dθ` for Borel `A`.
-/

open MeasureTheory Filter Topology Set Metric Complex Real
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.ExercisesBrownian

open LaplacianGrowth.Continuum

/-- The Poisson kernel of the disk of radius `s` seen from `w`, at the point `s e^{iθ}` (density w.r.t. `dθ/2π`). -/
def pker (s : ℝ) (w : ℂ) (θ : ℝ) : ℝ := (s ^ 2 - ‖w‖ ^ 2) / ‖(s : ℂ) * exp ((θ : ℂ) * I) - w‖ ^ 2

theorem norm_ofReal_of_pos {s : ℝ} (hs : 0 < s) : ‖(s : ℂ)‖ = s := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

theorem norm_circle_sub_pos {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : ‖w‖ < s) (θ : ℝ) :
    0 < ‖(s : ℂ) * exp ((θ : ℂ) * I) - w‖ := by
  have h1 : ‖(s : ℂ) * exp ((θ : ℂ) * I)‖ = s := by
    rw [norm_mul, norm_ofReal_of_pos hs, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 := norm_sub_norm_le ((s : ℂ) * exp ((θ : ℂ) * I)) w
  linarith

theorem continuous_pker {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : ‖w‖ < s) : Continuous (pker s w) := by
  unfold pker
  refine continuous_const.div (by fun_prop) fun θ => ?_
  exact (pow_pos (norm_circle_sub_pos hs hw θ) 2).ne'

theorem pker_pos {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : ‖w‖ < s) (θ : ℝ) : 0 < pker s w θ := by
  unfold pker
  have := norm_nonneg w
  exact div_pos (by nlinarith) (pow_pos (norm_circle_sub_pos hs hw θ) 2)

theorem pker_periodic (s : ℝ) (w : ℂ) : Function.Periodic (pker s w) (2 * π) := by
  intro θ
  unfold pker
  congr 3
  rw [show ((θ + 2 * π : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * π * I by push_cast; ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- `ℝ² = ℂ`: the point `(cos θ, sin θ)` is `e^{iθ}`. -/
theorem planarEquiv_symm_cos_sin (θ : ℝ) :
    Planar.planarEquiv.symm !₂[Real.cos θ, Real.sin θ] = exp ((θ : ℂ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Planar.planarEquiv]

/-! ### Continuous functions of the exit point -/

/-- `eq:disk-exit-law` for continuous `f` (lines 1504-1511): for the unit disk, the expectation of `f(Z_{τ_1})` is the
Poisson integral `eq:2dimPois` of `f`. "By Theorem `t.poisson`, `h` is harmonic in the unit disk and `h(z) → f(y)`",
"since Brownian motion leaves the disk almost surely" (`BeurlingEstimate.measure_hittingAfter_frontier_lt_top`), "by
Lemma `l.harmonic-exit` we have `E_z f(Z_{τ_1}) = h(z)`". -/
theorem integral_exit_unitDisk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℂ} {w : ℂ} (hw : ‖w‖ < 1) (hZ : IsPlanarBrownian P Z w)
    (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ ω in {ω | hittingAfter Z (sphere 0 1) 0 ω < ⊤},
        f (stoppedValue Z (hittingAfter Z (sphere 0 1) 0) ω) ∂P =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f (((1 : ℝ) : ℂ) * exp ((θ : ℂ) * I)) * pker 1 w θ := by
  set e := Planar.planarEquiv
  set G : EucSpace 2 → ℝ := fun y => f (((1 : ℝ) : ℂ) * e.symm y) with hG
  have hGc : Continuous G := hf.comp (continuous_const.mul e.symm.continuous)
  set u := PoissonBall.poissonExtension G with hu_def
  have hu : IsMVHarmonicOn (ball (0 : EucSpace 2) 1) u :=
    PoissonBall.isMVHarmonicOn_poissonExtension (by norm_num) hGc.continuousOn
  have huc : ContinuousOn u (closedBall (0 : EucSpace 2) 1) :=
    PoissonBall.continuousOn_poissonExtension (by norm_num) hGc.continuousOn
  -- `h = u ∘ e` is harmonic in the unit disk
  have hharm : IsMVHarmonicOn (ball (0 : ℂ) 1) (u ∘ e) := by
    rw [← Planar.isMVHarmonicOn_planarEquiv_image_iff]
    have himg : e '' ball (0 : ℂ) 1 = ball 0 1 := by
      ext y
      simp only [mem_image, mem_ball_zero_iff]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rwa [LinearIsometryEquiv.norm_map]
      · intro hy
        exact ⟨e.symm y, by rwa [LinearIsometryEquiv.norm_map], e.apply_symm_apply y⟩
    have hcomp : (u ∘ e) ∘ e.symm = u := by
      funext y
      simp
    rw [himg, hcomp]
    exact hu
  -- `h` is continuous on the closed disk
  have hcont : ContinuousOn (u ∘ e) (closedBall (0 : ℂ) 1) :=
    huc.comp e.continuous.continuousOn fun z hz => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rwa [LinearIsometryEquiv.norm_map]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  obtain ⟨C', hC'⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  -- the boundary values
  have hlim : ∀ y ∈ frontier (ball (0 : ℂ) 1) \ ∅, Tendsto (u ∘ e) (𝓝[ball (0 : ℂ) 1] y) (𝓝 (f y)) := by
    intro y hy
    rw [hfr] at hy
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy.1
    have hval : (u ∘ e) y = f y := by
      show u (e y) = f y
      rw [hu_def, PoissonBall.poissonExtension_of_norm_eq G (by rw [LinearIsometryEquiv.norm_map, hy1])]
      show f (((1 : ℝ) : ℂ) * e.symm (e y)) = f y
      rw [LinearIsometryEquiv.symm_apply_apply, Complex.ofReal_one, one_mul]
    rw [← hval]
    exact ((hcont y (sphere_subset_closedBall hy.1)).mono ball_subset_closedBall).tendsto
  have hfin := Brownian.BeurlingEstimate.measure_hittingAfter_frontier_lt_top hZ hc isOpen_ball isBounded_ball
    (mem_ball_zero_iff.2 hw)
  have key := Brownian.harmonic_exit isOpen_ball (mem_ball_zero_iff.2 hw) hZ hm hc hfin finite_empty
    (empty_subset _) (f := f) (hf.comp continuous_subtype_val).measurable
    ⟨C', fun y hy => by rw [hfr] at hy; exact (Real.norm_eq_abs _).symm.trans_le (hC' y hy)⟩ hharm
    ⟨C, fun z hz => (Real.norm_eq_abs _).symm.trans_le (hC z (ball_subset_closedBall hz))⟩ hlim
  rw [hfr] at key
  rw [← key]
  -- the Poisson integral as an integral over the angle
  have hx : ‖e w‖ < 1 := by rwa [LinearIsometryEquiv.norm_map]
  show u (e w) = _
  rw [hu_def, PoissonBall.poissonExtension_of_norm_lt G hx, Poisson.poissonIntegral,
    ArcsinePotential.average_unitSphereMeasure_two (f := fun y => poissonKernel (e w) y * G y)
      ((measurable_const.div ((measurable_const.sub measurable_id).norm.pow_const _)).mul hGc.measurable)]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hp : !₂[Real.cos θ, Real.sin θ] = e (exp ((θ : ℂ) * I)) := by
    rw [← planarEquiv_symm_cos_sin θ, LinearIsometryEquiv.apply_symm_apply]
  show poissonKernel (e w) !₂[Real.cos θ, Real.sin θ] * G !₂[Real.cos θ, Real.sin θ] = _
  rw [hp]
  have hd : ‖e w - e (exp ((θ : ℂ) * I))‖ = ‖((1 : ℝ) : ℂ) * exp ((θ : ℂ) * I) - w‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, Complex.ofReal_one, one_mul, norm_sub_rev]
  simp only [poissonKernel, hG, LinearIsometryEquiv.symm_apply_apply]
  rw [hd, LinearIsometryEquiv.norm_map, pker]
  ring

/-! ### Borel sets of exit points -/

/-- The exit point, written with `toNNReal` (it is `stoppedValue Z τ_s` on `{τ_s < ∞}`). -/
def exitPoint {Ω : Type*} (Z : ℝ≥0 → Ω → ℂ) (s : ℝ) (ω : Ω) : ℂ :=
  Z (ENNReal.toNNReal (hittingAfter Z (sphere 0 s) 0 ω)) ω

theorem measurable_exitPoint {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℂ} (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (s : ℝ) : Measurable (exitPoint Z s) :=
  Brownian.measurable_eval_toNNReal hm hc (Brownian.measurable_hittingAfter_ennreal hm hc isClosed_sphere)

/-- The law of the exit point on `{τ_s < ∞}`. -/
def exitLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℂ) (s : ℝ) : Measure ℂ :=
  (P.restrict {ω | hittingAfter Z (sphere 0 s) 0 ω < ⊤}).map (exitPoint Z s)

/-- The Poisson measure: the image of `pker s w θ dθ/2π` on `(-π/2, 3π/2]` under `θ ↦ s e^{iθ}`. -/
def poissonLaw (s : ℝ) (w : ℂ) : Measure ℂ :=
  ((volume.restrict (Ioc (-(π / 2)) (3 * π / 2))).withDensity
    fun θ => ENNReal.ofReal ((2 * π)⁻¹ * pker s w θ)).map fun θ : ℝ => (s : ℂ) * exp ((θ : ℂ) * I)

theorem measurable_circle (s : ℝ) : Measurable fun θ : ℝ => (s : ℂ) * exp ((θ : ℂ) * I) := by
  fun_prop

instance isFiniteMeasure_exitLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ≥0 → Ω → ℂ) (s : ℝ) : IsFiniteMeasure (exitLaw P Z s) := by
  unfold exitLaw
  infer_instance

theorem isFiniteMeasure_poissonLaw {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : ‖w‖ < s) :
    IsFiniteMeasure (poissonLaw s w) := by
  unfold poissonLaw
  have hint : Integrable (fun θ => (2 * π)⁻¹ * pker s w θ) (volume.restrict (Ioc (-(π / 2)) (3 * π / 2))) :=
    ((continuous_const.mul (continuous_pker hs hw)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  haveI := isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  infer_instance

/-- The Poisson integral over `(-π/2, 3π/2]` (periodicity). -/
theorem integral_shift (s : ℝ) (w : ℂ) (g : ℂ → ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, g ((s : ℂ) * exp ((θ : ℂ) * I)) * pker s w θ =
      ∫ θ in Ioc (-(π / 2)) (3 * π / 2), g ((s : ℂ) * exp ((θ : ℂ) * I)) * pker s w θ := by
  have hper : Function.Periodic (fun θ : ℝ => g ((s : ℂ) * exp ((θ : ℂ) * I)) * pker s w θ) (2 * π) := by
    intro θ
    simp only
    rw [pker_periodic s w θ,
      show ((θ + 2 * π : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * π * I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have h := hper.intervalIntegral_add_eq 0 (-(π / 2))
  rw [zero_add] at h
  rw [h, intervalIntegral.integral_of_le (by linarith [pi_pos]), show -(π / 2) + 2 * π = 3 * π / 2 by ring]

/-- `eq:disk-exit-law` (lines 1511-1513, "since two finite measures on `𝔠_1` that give every continuous function the
same integral are equal"): the law of the exit point of the unit disk is the Poisson measure. -/
theorem exitLaw_eq_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℂ} {w : ℂ} (hw : ‖w‖ < 1) (hZ : IsPlanarBrownian P Z w)
    (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) : exitLaw P Z 1 = poissonLaw 1 w := by
  haveI := isFiniteMeasure_poissonLaw one_pos hw
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have hS : MeasurableSet {ω | hittingAfter Z (sphere 0 1) 0 ω < ⊤} :=
    Brownian.measurableSet_hittingAfter_lt_top hm hc isClosed_sphere
  have h1 : ∫ z, g z ∂exitLaw P Z 1 =
      ∫ ω in {ω | hittingAfter Z (sphere 0 1) 0 ω < ⊤}, g (stoppedValue Z (hittingAfter Z (sphere 0 1) 0) ω) ∂P := by
    rw [exitLaw, integral_map (measurable_exitPoint hm hc 1).aemeasurable g.continuous.aestronglyMeasurable]
    refine setIntegral_congr_fun hS fun ω hω => ?_
    have hω' : (hittingAfter Z (sphere 0 1) 0 ω : ℝ≥0∞) ≠ ⊤ := ne_of_lt hω
    show g (Z _ ω) = g (Z (WithTop.untopA (hittingAfter Z (sphere 0 1) 0 ω)) ω)
    rw [Brownian.untopA_eq_toNNReal hω']
  have h2 : ∫ z, g z ∂poissonLaw 1 w =
      (2 * π)⁻¹ * ∫ θ in Ioc (-(π / 2)) (3 * π / 2), g (((1 : ℝ) : ℂ) * exp ((θ : ℂ) * I)) * pker 1 w θ := by
    rw [poissonLaw, integral_map (measurable_circle 1).aemeasurable g.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (f := fun θ => ENNReal.ofReal ((2 * π)⁻¹ * pker 1 w θ))
        (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_pker one_pos hw))).measurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (by positivity)) (pker_pos one_pos hw θ).le)]
    ring
  rw [h1, h2, integral_exit_unitDisk hw hZ hm hc g.continuous, integral_shift 1 w g]

/-- `eq:disk-exit-law` (lines 1513-1517): `P_w{τ_1 < ∞, Z_{τ_1} ∈ A}` is the Poisson integral of `𝟙_A`. -/
theorem measure_exit_mem_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℂ} {w : ℂ} (hw : ‖w‖ < 1) (hZ : IsPlanarBrownian P Z w)
    (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) {A : Set ℂ} (hA : MeasurableSet A) :
    P ({ω | hittingAfter Z (sphere 0 1) 0 ω < ⊤} ∩ exitPoint Z 1 ⁻¹' A) =
      ENNReal.ofReal ((2 * π)⁻¹ *
        ∫ θ in Ioc (-(π / 2)) (3 * π / 2) ∩ (fun θ : ℝ => ((1 : ℝ) : ℂ) * exp ((θ : ℂ) * I)) ⁻¹' A, pker 1 w θ) := by
  have hS : MeasurableSet {ω | hittingAfter Z (sphere 0 1) 0 ω < ⊤} :=
    Brownian.measurableSet_hittingAfter_lt_top hm hc isClosed_sphere
  have h := congrArg (fun μ : Measure ℂ => μ A) (exitLaw_eq_unit hw hZ hm hc)
  simp only [exitLaw, poissonLaw] at h
  rw [Measure.map_apply (measurable_exitPoint hm hc 1) hA, Measure.restrict_apply' hS, inter_comm] at h
  rw [h, Measure.map_apply (measurable_circle 1) hA,
    withDensity_apply _ ((measurable_circle 1) hA), Measure.restrict_restrict ((measurable_circle 1) hA),
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal, inter_comm]
  · exact ((continuous_const.mul (continuous_pker one_pos hw)).integrableOn_Icc.mono_set
      (inter_subset_left.trans Ioc_subset_Icc_self))
  · exact ae_of_all _ fun θ => mul_nonneg (inv_nonneg.2 (by positivity)) (pker_pos one_pos hw θ).le

/-! ### By scaling: the disk of radius `s` (lines 1519-1520) -/

/-- The kernel under scaling: `P(w/s, e^{iθ}) = (s² - |w|²)/|s e^{iθ} - w|²`. -/
theorem pker_one_div {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : ‖w‖ < s) (θ : ℝ) : pker 1 (w / s) θ = pker s w θ := by
  unfold pker
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 : ((1 : ℝ) : ℂ) * exp ((θ : ℂ) * I) - w / s = ((s : ℂ) * exp ((θ : ℂ) * I) - w) / s := by
    rw [Complex.ofReal_one, one_mul]
    field_simp
  have hpos := norm_circle_sub_pos hs hw θ
  rw [h1, norm_div, norm_div, norm_ofReal_of_pos hs]
  field_simp

/-- By scaling: the process `Y/s` meets the unit circle exactly when `Y` meets the circle of radius `s`. -/
theorem hittingAfter_div_sphere {Ω : Type*} (Y : ℝ≥0 → Ω → ℂ) {s : ℝ} (hs : 0 < s) :
    hittingAfter (fun t ω => Y t ω / (s : ℂ)) (sphere 0 1) 0 = hittingAfter Y (sphere 0 s) 0 := by
  have h : ∀ y : ℂ, y / (s : ℂ) ∈ sphere (0 : ℂ) 1 ↔ y ∈ sphere (0 : ℂ) s := fun y => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_div, norm_ofReal_of_pos hs,
      div_eq_one_iff_eq hs.ne']
  funext ω
  simp only [hittingAfter]
  by_cases hex : ∃ j, 0 ≤ j ∧ Y j ω ∈ sphere (0 : ℂ) s
  · rw [if_pos hex, if_pos (show ∃ j, 0 ≤ j ∧ Y j ω / (s : ℂ) ∈ sphere (0 : ℂ) 1 by simpa only [h] using hex)]
    simp only [h]
  · rw [if_neg hex, if_neg (show ¬∃ j, 0 ≤ j ∧ Y j ω / (s : ℂ) ∈ sphere (0 : ℂ) 1 by simpa only [h] using hex)]

/-- By scaling, the time change `t ↦ c t`: the process `t ↦ Y_{ct}` never meets `F` exactly when `Y` never does. -/
theorem hittingAfter_time_eq_top_iff {Ω : Type*} (Y : ℝ≥0 → Ω → ℂ) (F : Set ℂ) {c : ℝ≥0} (hc0 : c ≠ 0) (ω : Ω) :
    hittingAfter (fun t ω => Y (c * t) ω) F 0 ω = ⊤ ↔ hittingAfter Y F 0 ω = ⊤ := by
  rw [hittingAfter_eq_top_iff, hittingAfter_eq_top_iff]
  constructor
  · intro h j _ hj
    refine h (c⁻¹ * j) zero_le ?_
    show Y (c * (c⁻¹ * j)) ω ∈ F
    rwa [mul_inv_cancel_left₀ hc0]
  · intro h j _ hj
    exact h (c * j) zero_le hj

/-- By scaling, the time change `t ↦ c t`: if `t ↦ Y_{ct}` first meets the closed set `F` at time `t`, then `Y` first
meets it at time `c t`. -/
theorem hittingAfter_time_eq_coe {Ω : Type*} {Y : ℝ≥0 → Ω → ℂ} (hc : ∀ ω, Continuous fun t => Y t ω) {F : Set ℂ}
    (hF : IsClosed F) {c : ℝ≥0} (hc0 : c ≠ 0) {ω : Ω} {t : ℝ≥0}
    (ht : hittingAfter (fun t ω => Y (c * t) ω) F 0 ω = t) : hittingAfter Y F 0 ω = (c * t : ℝ≥0) := by
  have hc' : ∀ ω, Continuous fun t => Y (c * t) ω := fun ω => (hc ω).comp (continuous_const.mul continuous_id)
  rw [Brownian.hittingAfter_eq_pathHit hc' hF] at ht
  obtain ⟨t0, hmem, he, hmin⟩ := Brownian.exists_pathHit_eq hF (hc' ω) (by rw [ht]; exact WithTop.coe_ne_top)
  have h0 : t0 = t := by
    rw [he] at ht
    exact WithTop.coe_injective ht
  rw [h0] at hmem hmin
  have hl : IsLeast {i : ℝ≥0 | 0 ≤ i ∧ Y i ω ∈ F} (c * t) := by
    refine ⟨⟨zero_le, hmem⟩, fun u hu => ?_⟩
    have h1 := hmin (c⁻¹ * u) (by show Y (c * (c⁻¹ * u)) ω ∈ F; rw [mul_inv_cancel_left₀ hc0]; exact hu.2)
    calc c * t ≤ c * (c⁻¹ * u) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = u := mul_inv_cancel_left₀ hc0 u
  simp only [hittingAfter]
  rw [if_pos ⟨c * t, zero_le, hmem⟩, hl.csInf_eq]

/-- By scaling (line 1519): `Z'_t = Z_{s²t}/s` leaves the unit disk exactly when `Z` leaves the disk of radius `s`. -/
theorem setOf_exit_scale {Ω : Type*} {Z Z' : ℝ≥0 → Ω → ℂ} {σ : ℝ≥0}
    (hσ : σ ≠ 0) (hZ' : Z' = fun t ω => Z (σ ^ 2 * t) ω / ((σ : ℝ) : ℂ)) :
    {ω | hittingAfter Z' (sphere 0 1) 0 ω < ⊤} = {ω | hittingAfter Z (sphere 0 (σ : ℝ)) 0 ω < ⊤} := by
  have hσ0 : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  subst hZ'
  ext ω
  simp only [mem_setOf_eq, lt_top_iff_ne_top, ne_eq]
  rw [hittingAfter_div_sphere (fun t ω => Z (σ ^ 2 * t) ω) hσ0,
    hittingAfter_time_eq_top_iff Z _ (pow_ne_zero 2 hσ) ω]

/-- By scaling (line 1519): the exit point of `Z'_t = Z_{s²t}/s` from the unit disk is `Z_{τ_s}/s`. -/
theorem exitPoint_scale {Ω : Type*} {Z Z' : ℝ≥0 → Ω → ℂ} (hc : ∀ ω, Continuous fun t => Z t ω) {σ : ℝ≥0}
    (hσ : σ ≠ 0) (hZ' : Z' = fun t ω => Z (σ ^ 2 * t) ω / ((σ : ℝ) : ℂ)) (ω : Ω) :
    exitPoint Z' 1 ω = exitPoint Z σ ω / ((σ : ℝ) : ℂ) := by
  have hσ0 : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  subst hZ'
  simp only [exitPoint]
  rw [hittingAfter_div_sphere (fun t ω => Z (σ ^ 2 * t) ω) hσ0]
  by_cases htop : hittingAfter (fun t ω => Z (σ ^ 2 * t) ω) (sphere 0 (σ : ℝ)) 0 ω = ⊤
  · rw [htop, (hittingAfter_time_eq_top_iff Z _ (pow_ne_zero 2 hσ) ω).1 htop]
    show Z (σ ^ 2 * (0 : ℝ≥0)) ω / ((σ : ℝ) : ℂ) = Z (0 : ℝ≥0) ω / ((σ : ℝ) : ℂ)
    rw [mul_zero]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 htop
    rw [← ht, hittingAfter_time_eq_coe hc isClosed_sphere (pow_ne_zero 2 hσ) ht.symm]
    try rfl

/-- The law `eq:disk-exit-law` "by scaling" for the disk of radius `s` (lines 1519-1520): `P_w{τ_s < ∞, Z_{τ_s} ∈ A}` is
`(2π)⁻¹ ∫ pker s w θ dθ` over the angles of `A`. `Z'_t = Z_{s²t}/s` is planar Brownian motion from `w/s`
(`IsPlanarBrownian.scale`), its exit point from the unit disk is `Z_{τ_s}/s` (`setOf_exit_scale`, `exitPoint_scale`),
so the law of `Z_{τ_s}` is the image of `eq:disk-exit-law` for `Z'` under `y ↦ s y` (`measure_exit_mem_unit`), with
the kernel `P(w/s, e^{iθ}) = pker s w θ` (`pker_one_div`). -/
theorem measure_exit_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℂ} {w : ℂ} {s : ℝ} (hs : 0 < s) (hw : ‖w‖ < s) (hZ : IsPlanarBrownian P Z w)
    (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) {A : Set ℂ} (hA : MeasurableSet A) :
    P ({ω | hittingAfter Z (sphere 0 s) 0 ω < ⊤} ∩ exitPoint Z s ⁻¹' A) =
      ENNReal.ofReal ((2 * π)⁻¹ *
        ∫ θ in Ioc (-(π / 2)) (3 * π / 2) ∩ (fun θ : ℝ => (s : ℂ) * exp ((θ : ℂ) * I)) ⁻¹' A, pker s w θ) := by
  obtain ⟨σ, rfl⟩ : ∃ σ : ℝ≥0, (σ : ℝ) = s := ⟨⟨s, hs.le⟩, rfl⟩
  have hσ : σ ≠ 0 := by
    rintro rfl
    simp at hs
  obtain ⟨Z', hZ'⟩ : ∃ Z' : ℝ≥0 → Ω → ℂ, Z' = fun t ω => Z (σ ^ 2 * t) ω / ((σ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hZs : IsPlanarBrownian P Z' (w / ((σ : ℝ) : ℂ)) := by
    rw [hZ']
    exact hZ.scale hσ
  have hm' : ∀ t, Measurable (Z' t) := by
    rw [hZ']
    exact fun t => (hm _).div_const _
  have hc' : ∀ ω, Continuous fun t => Z' t ω := by
    rw [hZ']
    exact fun ω => ((hc ω).comp (continuous_const.mul continuous_id)).div_const _
  have hw' : ‖w / ((σ : ℝ) : ℂ)‖ < 1 := by
    rw [norm_div, norm_ofReal_of_pos hs]
    exact (div_lt_one hs).2 hw
  have hs0 : ((σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsd : ∀ y : ℂ, ((σ : ℝ) : ℂ) * (y / ((σ : ℝ) : ℂ)) = y := fun y => by field_simp
  have hset : {ω | hittingAfter Z (sphere 0 (σ : ℝ)) 0 ω < ⊤} ∩ exitPoint Z σ ⁻¹' A =
      {ω | hittingAfter Z' (sphere 0 1) 0 ω < ⊤} ∩ exitPoint Z' 1 ⁻¹' ((fun y => ((σ : ℝ) : ℂ) * y) ⁻¹' A) := by
    rw [setOf_exit_scale hσ hZ']
    ext ω
    simp only [mem_inter_iff, mem_preimage, exitPoint_scale hc hσ hZ' ω, hsd]
  have hpre : (fun θ : ℝ => ((1 : ℝ) : ℂ) * exp ((θ : ℂ) * I)) ⁻¹' ((fun y => ((σ : ℝ) : ℂ) * y) ⁻¹' A) =
      (fun θ : ℝ => ((σ : ℝ) : ℂ) * exp ((θ : ℂ) * I)) ⁻¹' A := by
    ext θ
    simp only [mem_preimage, Complex.ofReal_one, one_mul]
  rw [hset, measure_exit_mem_unit hw' hZs hm' hc' (hA.preimage
    (show Measurable fun y : ℂ => ((σ : ℝ) : ℂ) * y from (continuous_const.mul continuous_id).measurable)), hpre]
  simp only [pker_one_div hs hw]

end LaplacianGrowth.Continuum.ExercisesBrownian
