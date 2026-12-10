import LaplacianGrowth.Continuum.SphereAverage
import LaplacianGrowth.Potential.Taylor
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The divergence theorem on a ball for `∇u` (`chapter-continuous-potential-theory.tex`, 65beea4 lines 343-353)

In the proof of `l.equivalentdefs` the book writes `d/dr avg_r u(x) = ⨍_{∂𝔹(x, r)} ∂u/∂n dS` (`eq:herecomesthenormal`, lines
344-351) and then (lines 352-353) "By the divergence theorem, the right side equals `(d ω_d r^{d-1})⁻¹ ∫_{𝔹(x, r)} Δu(y) dy`".
The divergence theorem is used without proof (and Mathlib has it for boxes only), so this file is a FILL: the
divergence theorem on a ball for the field `∇u`, `u` of class `C²` on an open set `U ⊇ cball(x, R)`, `0 < r < R`:

    ∫_{𝔹(x, r)} Δu = r^{d-1} ∫_S (∇u)(x + r y) · y dS(y)          (`setIntegral_ball_laplacian`)

(`S` the surface measure of the unit sphere, `unitSphereMeasure d`, of total mass `d ω_d`; the right side is
`∫_{∂𝔹(x, r)} ∂u/∂n dS` written on the unit sphere through `y ↦ x + r y`, as in `sphereAvg`).

Proof (the minimal argument): integration by parts against a smooth radial cutoff and a limit.
1. `φ(z) = S(a (r² - |z|²))` (`radialCutoff`, `S` Mathlib's `Real.smoothTransition`) is smooth, `1` near `0`, `0` off
   `𝔹(0, r)`. Mathlib's integration by parts `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` in the direction `𝐞_i`
   for `∂_i v` and `φ`, summed over `i`: `∫ Δv φ = -∫ ∇v · ∇φ = ∫ 2 a S'(a (r² - |z|²)) (∇v(z) · z) dz`
   (`integral_laplacian_mul_radialCutoff`).
2. Polar coordinates (`integral_polar`): the right side is `∫_0^∞ w(ρ) Θ(ρ) dρ` with the weight
   `w(ρ) = 2 a ρ S'(a (r² - ρ²)) ≥ 0` (`radialWeight`) and `Θ(ρ) = ρ^{d-1} ∫_S (∇v)(ρ y) · y dS(y)`
   (`sphereIntegralNormalDeriv`) (`integral_radialCutoff_polar`).
3. `a = (n + 1)/r²`, `n → ∞`: the left side tends to `∫_{𝔹(0, r)} Δv` (dominated convergence); the weights have mass `1`
   (`integral_radialWeight`, fundamental theorem of calculus) and are supported in `[r_n, r]`, `r_n → r`, so the right side
   tends to `Θ(r)` by continuity of `Θ` at `r` (`continuousAt_sphereIntegralNormalDeriv`).

Map of the Lean names to the book:
* `setIntegral_ball_laplacian`, `setIntegral_ball_laplacian_eq_sphereAvg` (lines 352-353, "By the divergence theorem";
  FILL): `∫_{𝔹(x, r)} Δu = d ω_d r^{d-1} ⨍_S (∇u)(x + r y) · y dS(y)`; the normalisation `d ω_d` is the total mass of
  `unitSphereMeasure d`, the one in the definition of `sphereAvg` (`sphereAvg_eq`).
* `hasDerivAt_sphereAvg_eq_laplacian` (lines 344-353, `eq:herecomesthenormal` and the sentence after it):
  `d/dr avg_r u(x) = (d ω_d r^{d-1})⁻¹ ∫_{𝔹(x, r)} Δu`; `hasDerivAt_sphereAvg_eq_ballAvg_laplacian`: the same as
  `(r/d) ⨍_{𝔹(x, r)} Δu`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace

namespace LaplacianGrowth.Continuum

namespace DivergenceBall

variable {d : ℕ}

section Support

/-- A function on `ℝ^d` continuous on `𝔹(0, R)` and vanishing off `cball(0, r)`, `r < R`, is continuous. -/
theorem continuous_of_continuousOn_ball {F : EucSpace d → ℝ} {r R : ℝ} (hrR : r < R)
    (hF : ContinuousOn F (ball 0 R)) (h0 : ∀ z : EucSpace d, r < ‖z‖ → F z = 0) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : ‖z‖ < R
  · exact hF.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))
  · have hzr : r < ‖z‖ := lt_of_lt_of_le hrR (not_lt.1 hz)
    have hev : (fun _ : EucSpace d => (0 : ℝ)) =ᶠ[𝓝 z] F := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hzr] with w hw
      exact (h0 w hw).symm
    exact continuousAt_const.congr hev

/-- A function on `ℝ^d` continuous on `𝔹(0, R)` and vanishing off `cball(0, r)`, `r < R`, is integrable. -/
theorem integrable_of_continuousOn_ball {F : EucSpace d → ℝ} {r R : ℝ} (hrR : r < R)
    (hF : ContinuousOn F (ball 0 R)) (h0 : ∀ z : EucSpace d, r < ‖z‖ → F z = 0) : Integrable F :=
  (continuous_of_continuousOn_ball hrR hF h0).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 r) fun z hz =>
      h0 z (lt_of_not_ge fun h => hz (mem_closedBall_zero_iff.2 h)))

end Support

section Transition

/-- `S = Real.smoothTransition` is differentiable. -/
theorem hasDerivAt_smoothTransition (t : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) t).hasDerivAt

/-- `S'` is continuous. -/
theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

/-- `S' ≥ 0` (`S` is monotone). -/
theorem deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- `S' = 0` on `(-∞, 0)`, where `S = 0`. -/
theorem deriv_smoothTransition_of_neg {t : ℝ} (ht : t < 0) : deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- `S' = 0` on `(1, ∞)`, where `S = 1`. -/
theorem deriv_smoothTransition_of_one_lt {t : ℝ} (ht : 1 < t) : deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- `a (r² - t²) < 0` for `0 < a`, `0 ≤ r < t`. -/
theorem cutoff_arg_neg {a r t : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (ht : r < t) : a * (r ^ 2 - t ^ 2) < 0 :=
  mul_neg_of_pos_of_neg ha (by nlinarith)

end Transition

section Cutoff

/-- The smooth radial cutoff `φ(z) = S(a (r² - |z|²))` (`S = Real.smoothTransition`): `0` off `𝔹(0, r)` for `a ≥ 0`, `1`
where `a (r² - |z|²) ≥ 1`. -/
noncomputable def radialCutoff (a r : ℝ) (z : EucSpace d) : ℝ :=
  Real.smoothTransition (a * (r ^ 2 - ‖z‖ ^ 2))

/-- `∇φ(z) = -2 a S'(a (r² - |z|²)) z`. -/
theorem hasFDerivAt_radialCutoff (a r : ℝ) (z : EucSpace d) :
    HasFDerivAt (radialCutoff a r)
      ((-(2 * a * deriv Real.smoothTransition (a * (r ^ 2 - ‖z‖ ^ 2)))) • innerSL ℝ z) z := by
  have h1 : HasFDerivAt (fun w : EucSpace d => ‖w‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h3 := (hasDerivAt_smoothTransition (a * (r ^ 2 - ‖z‖ ^ 2))).comp_hasFDerivAt z
    ((h1.const_sub (r ^ 2)).const_mul a)
  refine h3.congr_fderiv ?_
  ext w
  simp
  ring

theorem fderiv_radialCutoff_apply (a r : ℝ) (z w : EucSpace d) :
    fderiv ℝ (radialCutoff a r) z w =
      -(2 * a * deriv Real.smoothTransition (a * (r ^ 2 - ‖z‖ ^ 2))) * ⟪z, w⟫ := by
  rw [(hasFDerivAt_radialCutoff a r z).fderiv]
  simp

theorem differentiable_radialCutoff (a r : ℝ) : Differentiable ℝ (radialCutoff (d := d) a r) :=
  fun z => (hasFDerivAt_radialCutoff a r z).differentiableAt

theorem continuous_radialCutoff (a r : ℝ) : Continuous (radialCutoff (d := d) a r) :=
  (differentiable_radialCutoff a r).continuous

theorem radialCutoff_nonneg (a r : ℝ) (z : EucSpace d) : 0 ≤ radialCutoff a r z :=
  Real.smoothTransition.nonneg _

theorem radialCutoff_le_one (a r : ℝ) (z : EucSpace d) : radialCutoff a r z ≤ 1 :=
  Real.smoothTransition.le_one _

/-- `φ = 0` off `𝔹(0, r)`. -/
theorem radialCutoff_eq_zero {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) {z : EucSpace d} (hz : r ≤ ‖z‖) :
    radialCutoff a r z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := pow_le_pow_left₀ hr hz 2
  nlinarith

/-- `φ = 1` where `a (r² - |z|²) ≥ 1`. -/
theorem radialCutoff_eq_one {a r : ℝ} {z : EucSpace d} (h : 1 ≤ a * (r ^ 2 - ‖z‖ ^ 2)) :
    radialCutoff a r z = 1 :=
  Real.smoothTransition.one_of_one_le h

/-- `∇φ = 0` off `cball(0, r)`. -/
theorem fderiv_radialCutoff_eq_zero {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) {z : EucSpace d} (hz : r < ‖z‖)
    (w : EucSpace d) : fderiv ℝ (radialCutoff a r) z w = 0 := by
  rw [fderiv_radialCutoff_apply, deriv_smoothTransition_of_neg (cutoff_arg_neg ha hr hz)]
  ring

/-- The support of `φ` lies in `cball(0, r)`. -/
theorem tsupport_radialCutoff_subset {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    tsupport (radialCutoff (d := d) a r) ⊆ closedBall 0 r := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hz (radialCutoff_eq_zero ha hr (le_of_lt (not_le.1 h)))

end Cutoff

section SecondDerivatives

/-- For `v` of class `C²` on an open set `V` and `z ∈ V`, the derivative of `w ↦ Dv(w)(e)` at `z`. -/
theorem hasFDerivAt_fderiv_apply {v : EucSpace d → ℝ} {V : Set (EucSpace d)} (hV : IsOpen V)
    (hv : ContDiffOn ℝ 2 v V) {z : EucSpace d} (hz : z ∈ V) (e : EucSpace d) :
    HasFDerivAt (fun w => fderiv ℝ v w e) ((fderiv ℝ (fderiv ℝ v) z).flip e) z := by
  have hdv : ContDiffOn ℝ 1 (fderiv ℝ v) V := hv.fderiv_of_isOpen hV (by norm_num)
  have h1 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) z :=
    (((hdv.differentiableOn one_ne_zero) z hz).differentiableAt (hV.mem_nhds hz)).hasFDerivAt
  exact (h1.clm_apply (hasFDerivAt_const e z)).congr_fderiv (by simp)

/-- `∑_i Dv(𝐞_i) ⟨z, 𝐞_i⟩ = Dv(z)`. -/
theorem sum_apply_eucBasis_mul_inner (L : EucSpace d →L[ℝ] ℝ) (z : EucSpace d) :
    ∑ i, L (eucBasis d i) * ⟪z, eucBasis d i⟫ = L z := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply, real_inner_comm, mul_comm]
  rfl

end SecondDerivatives

section IntegrationByParts

variable {v : EucSpace d → ℝ} {V : Set (EucSpace d)} {r R : ℝ}

/-- Step 1 of the FILL: integration by parts against the cutoff,
`∫ Δv φ = -∑_i ∫ ∂_i v ∂_i φ = ∫ 2 a S'(a (r² - |z|²)) Dv(z)(z) dz`. -/
theorem integral_laplacian_mul_radialCutoff (hV : IsOpen V) (hRV : closedBall 0 R ⊆ V)
    (hv : ContDiffOn ℝ 2 v V) (hr : 0 < r) (hrR : r < R) {a : ℝ} (ha : 0 < a) :
    ∫ z, euclLaplacian d v z * radialCutoff a r z =
      ∫ z, 2 * a * deriv Real.smoothTransition (a * (r ^ 2 - ‖z‖ ^ 2)) * fderiv ℝ v z z := by
  have hBV : ball (0 : EucSpace d) R ⊆ V := ball_subset_closedBall.trans hRV
  have hdv : ContDiffOn ℝ 1 (fderiv ℝ v) V := hv.fderiv_of_isOpen hV (by norm_num)
  have hdvc : ContinuousOn (fderiv ℝ v) V := hdv.continuousOn
  have hddvc : ContinuousOn (fderiv ℝ (fderiv ℝ v)) V := hdv.continuousOn_fderiv_of_isOpen hV le_rfl
  have hS' : Continuous fun z : EucSpace d => deriv Real.smoothTransition (a * (r ^ 2 - ‖z‖ ^ 2)) :=
    continuous_deriv_smoothTransition.comp (by fun_prop)
  have hφ0 : ∀ z : EucSpace d, r < ‖z‖ → radialCutoff a r z = 0 :=
    fun z hz => radialCutoff_eq_zero ha.le hr.le hz.le
  have hfd : ∀ i, ∀ z ∈ V, fderiv ℝ (fun w => fderiv ℝ v w (eucBasis d i)) z (eucBasis d i) =
      fderiv ℝ (fderiv ℝ v) z (eucBasis d i) (eucBasis d i) := by
    intro i z hz
    rw [(hasFDerivAt_fderiv_apply hV hv hz (eucBasis d i)).fderiv]
    rfl
  -- the three integrability conditions of the integration by parts
  have hI1 : ∀ i, Integrable (fun z =>
      fderiv ℝ (fun w => fderiv ℝ v w (eucBasis d i)) z (eucBasis d i) * radialCutoff a r z) := by
    intro i
    refine integrable_of_continuousOn_ball hrR ?_ fun z hz => by rw [hφ0 z hz, mul_zero]
    have h1 : ContinuousOn (fun z => fderiv ℝ (fun w => fderiv ℝ v w (eucBasis d i)) z (eucBasis d i))
        (ball 0 R) :=
      (((hddvc.clm_apply continuousOn_const).clm_apply continuousOn_const).mono hBV).congr
        fun z hz => hfd i z (hBV hz)
    exact h1.mul (continuous_radialCutoff a r).continuousOn
  have hI2 : ∀ i, Integrable (fun z =>
      fderiv ℝ v z (eucBasis d i) * fderiv ℝ (radialCutoff a r) z (eucBasis d i)) := by
    intro i
    refine integrable_of_continuousOn_ball hrR ?_ fun z hz => by
      rw [fderiv_radialCutoff_eq_zero ha hr.le hz, mul_zero]
    have h2 : Continuous fun z => fderiv ℝ (radialCutoff a r) z (eucBasis d i) := by
      simp_rw [fderiv_radialCutoff_apply]
      exact ((continuous_const.mul hS').neg).mul (continuous_id.inner continuous_const)
    exact ((hdvc.clm_apply continuousOn_const).mono hBV).mul h2.continuousOn
  have hI3 : ∀ i, Integrable (fun z => fderiv ℝ v z (eucBasis d i) * radialCutoff a r z) := by
    intro i
    refine integrable_of_continuousOn_ball hrR ?_ fun z hz => by rw [hφ0 z hz, mul_zero]
    exact ((hdvc.clm_apply continuousOn_const).mono hBV).mul (continuous_radialCutoff a r).continuousOn
  have htsupp := tsupport_radialCutoff_subset (d := d) ha.le hr.le
  have hIBP : ∀ i, ∫ z, fderiv ℝ (fun w => fderiv ℝ v w (eucBasis d i)) z (eucBasis d i) * radialCutoff a r z =
      -∫ z, fderiv ℝ v z (eucBasis d i) * fderiv ℝ (radialCutoff a r) z (eucBasis d i) := by
    intro i
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (hI1 i) (hI2 i) (hI3 i)
      (fun z hz => (hasFDerivAt_fderiv_apply hV hv
        (hRV (closedBall_subset_closedBall hrR.le (htsupp hz))) (eucBasis d i)).differentiableAt)
      (fun z _ => differentiable_radialCutoff a r z)
    linarith
  have hsumL : ∫ z, euclLaplacian d v z * radialCutoff a r z =
      ∫ z, ∑ i, fderiv ℝ (fun w => fderiv ℝ v w (eucBasis d i)) z (eucBasis d i) * radialCutoff a r z := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only
    rw [← Finset.sum_mul]
    by_cases hz : ‖z‖ < R
    · rw [euclLaplacian_eq_sum_fderiv_fderiv]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (hfd i z (hBV (mem_ball_zero_iff.2 hz))).symm
    · rw [hφ0 z (lt_of_lt_of_le hrR (not_lt.1 hz)), mul_zero, mul_zero]
  have hsumR : ∫ z, 2 * a * deriv Real.smoothTransition (a * (r ^ 2 - ‖z‖ ^ 2)) * fderiv ℝ v z z =
      -∫ z, ∑ i, fderiv ℝ v z (eucBasis d i) * fderiv ℝ (radialCutoff a r) z (eucBasis d i) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [fderiv_radialCutoff_apply]
    rw [← sum_apply_eucBasis_mul_inner (fderiv ℝ v z) z, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsumL, integral_finsetSum _ fun i _ => hI1 i, hsumR, integral_finsetSum _ fun i _ => hI2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hIBP i

end IntegrationByParts

section Polar

/-- The weight `w(ρ) = 2 a ρ S'(a (r² - ρ²)) = -d/dρ [S(a (r² - ρ²))]`. -/
noncomputable def radialWeight (a r ρ : ℝ) : ℝ :=
  2 * a * ρ * deriv Real.smoothTransition (a * (r ^ 2 - ρ ^ 2))

/-- `Θ(ρ) = ρ^{d-1} ∫_S (∇v)(ρ y) · y dS(y)`, the integral of the normal derivative of `v` over `∂𝔹(0, ρ)` written on the unit
sphere. -/
noncomputable def sphereIntegralNormalDeriv (v : EucSpace d → ℝ) (ρ : ℝ) : ℝ :=
  ρ ^ (d - 1) * ∫ y, fderiv ℝ v (ρ • (y : EucSpace d)) y ∂(unitSphereMeasure d)

theorem continuous_radialWeight (a r : ℝ) : Continuous (radialWeight a r) := by
  unfold radialWeight
  exact (continuous_const.mul continuous_id).mul (continuous_deriv_smoothTransition.comp (by fun_prop))

theorem radialWeight_nonneg {a r ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) : 0 ≤ radialWeight a r ρ :=
  mul_nonneg (by positivity) (deriv_smoothTransition_nonneg _)

theorem radialWeight_eq_zero_of_lt {a r ρ : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hρ : r < ρ) : radialWeight a r ρ = 0 := by
  rw [radialWeight, deriv_smoothTransition_of_neg (cutoff_arg_neg ha hr hρ), mul_zero]

theorem radialWeight_eq_zero_of_one_lt {a r ρ : ℝ} (h : 1 < a * (r ^ 2 - ρ ^ 2)) : radialWeight a r ρ = 0 := by
  rw [radialWeight, deriv_smoothTransition_of_one_lt h, mul_zero]

/-- The weights have mass `1` (`a r² ≥ 1`): `∫_0^∞ w = S(a r²) - S(0) = 1`. -/
theorem integral_radialWeight {a r : ℝ} (hr : 0 < r) (ha : 0 < a) (har : 1 ≤ a * r ^ 2) :
    IntegrableOn (radialWeight a r) (Ioi 0) ∧ ∫ ρ in Ioi (0 : ℝ), radialWeight a r ρ = 1 := by
  have hwc := continuous_radialWeight a r
  have hw0 : ∀ ρ ∈ Ioi r, radialWeight a r ρ = 0 := fun ρ hρ => radialWeight_eq_zero_of_lt ha hr.le hρ
  have hIoc : IntegrableOn (radialWeight a r) (Ioc 0 r) := hwc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (radialWeight a r) (Ioi r) :=
    (integrableOn_congr_fun (g := fun _ => (0 : ℝ)) hw0 measurableSet_Ioi).2 integrableOn_zero
  refine ⟨?_, ?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi hr.le]
    exact hIoc.union hIoi
  have hG : ∀ ρ : ℝ, HasDerivAt (fun ρ => -Real.smoothTransition (a * (r ^ 2 - ρ ^ 2))) (radialWeight a r ρ) ρ := by
    intro ρ
    have h1 : HasDerivAt (fun ρ : ℝ => a * (r ^ 2 - ρ ^ 2)) (a * -(2 * ρ)) ρ := by
      exact (((hasDerivAt_pow 2 ρ).const_sub (r ^ 2)).const_mul a).congr_deriv (by norm_num)
    have h2 := ((hasDerivAt_smoothTransition _).comp ρ h1).neg
    exact h2.congr_deriv (by unfold radialWeight; ring)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun ρ hρ => hw0 ρ (lt_of_not_ge fun h => hρ.2 ⟨hρ.1, h⟩)),
    ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hG ρ) (hwc.intervalIntegrable 0 r)]
  have h1 : Real.smoothTransition (a * (r ^ 2 - r ^ 2)) = 0 := by
    rw [sub_self, mul_zero]
    exact Real.smoothTransition.zero
  have h2 : Real.smoothTransition (a * (r ^ 2 - 0 ^ 2)) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    simpa using har
  simp only [h1, h2]
  norm_num

variable {v : EucSpace d → ℝ} {V : Set (EucSpace d)} {r R : ℝ}

/-- Step 2 of the FILL, polar coordinates: `∫ 2 a S'(a (r² - |z|²)) Dv(z)(z) dz = ∫_0^∞ w(ρ) Θ(ρ) dρ`. -/
theorem integral_radialCutoff_polar (hd : 1 ≤ d) (hV : IsOpen V) (hRV : closedBall 0 R ⊆ V)
    (hv : ContDiffOn ℝ 1 v V) (hr : 0 < r) (hrR : r < R) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun ρ => radialWeight a r ρ * sphereIntegralNormalDeriv v ρ) (Ioi 0) ∧
    ∫ z, 2 * a * deriv Real.smoothTransition (a * (r ^ 2 - ‖z‖ ^ 2)) * fderiv ℝ v z z =
      ∫ ρ in Ioi (0 : ℝ), radialWeight a r ρ * sphereIntegralNormalDeriv v ρ := by
  have hBV : ball (0 : EucSpace d) R ⊆ V := ball_subset_closedBall.trans hRV
  have hdvc : ContinuousOn (fderiv ℝ v) V := hv.continuousOn_fderiv_of_isOpen hV le_rfl
  have hS' : Continuous fun z : EucSpace d => deriv Real.smoothTransition (a * (r ^ 2 - ‖z‖ ^ 2)) :=
    continuous_deriv_smoothTransition.comp (by fun_prop)
  set h : EucSpace d → ℝ := fun z => 2 * a * deriv Real.smoothTransition (a * (r ^ 2 - ‖z‖ ^ 2)) *
    fderiv ℝ v z z with hh
  have hint : Integrable h := by
    refine integrable_of_continuousOn_ball hrR ?_ fun z hz => ?_
    · exact ((continuous_const.mul hS').continuousOn.mul ((hdvc.clm_apply continuousOn_id).mono hBV))
    · simp only [hh]
      rw [deriv_smoothTransition_of_neg (cutoff_arg_neg ha hr.le hz)]
      ring
  obtain ⟨hI, hEq⟩ := integral_polar hd hint
  have hpt : ∀ ρ ∈ Ioi (0 : ℝ), ρ ^ (d - 1) * ∫ y, h (ρ • (y : EucSpace d)) ∂(unitSphereMeasure d) =
      radialWeight a r ρ * sphereIntegralNormalDeriv v ρ := by
    intro ρ _
    have h1 : ∀ y : sphere (0 : EucSpace d) 1, h (ρ • (y : EucSpace d)) =
        2 * a * ρ * deriv Real.smoothTransition (a * (r ^ 2 - ρ ^ 2)) *
          fderiv ℝ v (ρ • (y : EucSpace d)) y := by
      intro y
      simp only [hh]
      rw [norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs, sq_abs, map_smul, smul_eq_mul]
      ring
    simp_rw [h1]
    rw [integral_const_mul, radialWeight, sphereIntegralNormalDeriv]
    ring
  exact ⟨(integrableOn_congr_fun hpt measurableSet_Ioi).1 hI,
    by rw [hEq]; exact setIntegral_congr_fun measurableSet_Ioi hpt⟩

/-- `Θ` is continuous at `r`, `|r| < R` (continuity of the sphere integral by dominated convergence, with the bound
`sup_{cball(0, R)} |∇v|`). -/
theorem continuousAt_sphereIntegralNormalDeriv (hV : IsOpen V) (hRV : closedBall 0 R ⊆ V)
    (hv : ContDiffOn ℝ 1 v V) (hr : |r| < R) :
    ContinuousAt (sphereIntegralNormalDeriv v) r := by
  have hdvc : ContinuousOn (fderiv ℝ v) V := hv.continuousOn_fderiv_of_isOpen hV le_rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EucSpace d) R).exists_bound_of_continuousOn (hdvc.mono hRV)
  have hmem : ∀ ρ : ℝ, |ρ| ≤ R → ∀ y : sphere (0 : EucSpace d) 1, ρ • (y : EucSpace d) ∈ closedBall 0 R := by
    intro ρ hρ y
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs]
    exact hρ
  have hev : ∀ᶠ ρ in 𝓝 r, |ρ| < R := (continuous_abs.tendsto r) (Iio_mem_nhds hr)
  have hcont : ∀ ρ : ℝ, |ρ| ≤ R →
      Continuous fun y : sphere (0 : EucSpace d) 1 => fderiv ℝ v (ρ • (y : EucSpace d)) y := by
    intro ρ hρ
    exact ((hdvc.mono hRV).comp_continuous (f := fun y : sphere (0 : EucSpace d) 1 => ρ • (y : EucSpace d))
      (by fun_prop) (hmem ρ hρ)).clm_apply continuous_subtype_val
  have hint := MeasureTheory.continuousAt_of_dominated (μ := unitSphereMeasure d)
    (F := fun ρ (y : sphere (0 : EucSpace d) 1) => fderiv ℝ v (ρ • (y : EucSpace d)) y)
    (bound := fun _ => C)
    (by
      filter_upwards [hev] with ρ hρ
      exact (hcont ρ hρ.le).aestronglyMeasurable)
    (by
      filter_upwards [hev] with ρ hρ
      refine .of_forall fun y => ?_
      calc ‖fderiv ℝ v (ρ • (y : EucSpace d)) y‖ ≤ ‖fderiv ℝ v (ρ • (y : EucSpace d))‖ * ‖(y : EucSpace d)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C := by
            rw [norm_eq_of_mem_sphere y, mul_one]
            exact hC _ (hmem ρ hρ.le y))
    (integrable_const C)
    (.of_forall fun y => by
      have h1 : ContinuousAt (fderiv ℝ v) (r • (y : EucSpace d)) :=
        hdvc.continuousAt (hV.mem_nhds (hRV (hmem r hr.le y)))
      have h2 : ContinuousAt (fun ρ : ℝ => ρ • (y : EucSpace d)) r := by fun_prop
      exact (ContinuousAt.comp (g := fderiv ℝ v) (f := fun ρ : ℝ => ρ • (y : EucSpace d)) h1 h2).clm_apply
        continuousAt_const)
  exact (continuousAt_id.pow _).mul hint

end Polar

section Limit

variable {v : EucSpace d → ℝ} {V : Set (EucSpace d)} {r R : ℝ}

/-- Step 3 of the proof of `setIntegral_ball_zero_laplacian` (FILL), the left side: with `a = (n + 1)/r²`,
`∫ Δv · χ_{a, r} → ∫_{𝔹(0, r)} Δv` by dominated convergence (`Δv` is continuous on `V`, `0 ≤ χ_{a, r} ≤ 1`, and
`χ_{a, r} = 0` off `cball(0, r)`, `χ_{a, r}(z) = 1` once `a (r² - |z|²) ≥ 1`). -/
theorem tendsto_integral_laplacian_mul_radialCutoff (hV : IsOpen V) (hRV : closedBall 0 R ⊆ V)
    (hv : ContDiffOn ℝ 2 v V) (hr : 0 < r) (hrR : r < R) :
    Tendsto (fun n : ℕ => ∫ z, euclLaplacian d v z * radialCutoff (((n : ℝ) + 1) / r ^ 2) r z) atTop
      (𝓝 (∫ z in ball (0 : EucSpace d) r, euclLaplacian d v z)) := by
  have hBV : ball (0 : EucSpace d) R ⊆ V := ball_subset_closedBall.trans hRV
  have hr2 : 0 < r ^ 2 := by positivity
  set a : ℕ → ℝ := fun n => ((n : ℝ) + 1) / r ^ 2 with ha_def
  have ha : ∀ n, 0 < a n := fun n => by positivity
  show Tendsto (fun n => ∫ z, euclLaplacian d v z * radialCutoff (a n) r z) atTop _
  -- the continuity of `Δv` on `V`
  have hLapc : ContinuousOn (euclLaplacian d v) V := by
    have hdv : ContDiffOn ℝ 1 (fderiv ℝ v) V := hv.fderiv_of_isOpen hV (by norm_num)
    have hddvc := hdv.continuousOn_fderiv_of_isOpen hV le_rfl
    have : euclLaplacian d v = fun z => ∑ i, fderiv ℝ (fderiv ℝ v) z (eucBasis d i) (eucBasis d i) :=
      funext (euclLaplacian_eq_sum_fderiv_fderiv v)
    rw [this]
    exact continuousOn_finsetSum _ fun i _ =>
      (hddvc.clm_apply continuousOn_const).clm_apply continuousOn_const
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EucSpace d) r).exists_bound_of_continuousOn
    (hLapc.mono ((closedBall_subset_closedBall hrR.le).trans hRV))
  rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_of_dominated_convergence (fun z => (closedBall (0 : EucSpace d) r).indicator
    (fun _ => C) z) (fun n => ?_) ?_ (fun n => ?_) ?_
  · exact (integrable_of_continuousOn_ball hrR ((hLapc.mono hBV).mul (continuous_radialCutoff _ _).continuousOn)
      fun z hz => by
        simp only [Pi.mul_apply, radialCutoff_eq_zero (ha n).le hr.le hz.le, mul_zero]).aestronglyMeasurable
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : EucSpace d)) (r := r)).ne)
  · refine .of_forall fun z => ?_
    by_cases hz : ‖z‖ ≤ r
    · have hzm : z ∈ closedBall (0 : EucSpace d) r := mem_closedBall_zero_iff.2 hz
      rw [indicator_of_mem hzm, norm_mul]
      have h1 : ‖radialCutoff (a n) r z‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (radialCutoff_nonneg _ _ _)]
        exact radialCutoff_le_one _ _ _
      calc ‖euclLaplacian d v z‖ * ‖radialCutoff (a n) r z‖ ≤ C * 1 :=
            mul_le_mul (hC z hzm) h1 (norm_nonneg _) ((norm_nonneg _).trans (hC z hzm))
        _ = C := mul_one C
    · rw [indicator_of_notMem (fun h => hz (mem_closedBall_zero_iff.1 h)),
        radialCutoff_eq_zero (ha n).le hr.le (not_le.1 hz).le, mul_zero, norm_zero]
  · refine .of_forall fun z => ?_
    by_cases hz : ‖z‖ < r
    · rw [indicator_of_mem (mem_ball_zero_iff.2 hz)]
      have hpos : 0 < r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      obtain ⟨N, hN⟩ := exists_nat_ge (r ^ 2 / (r ^ 2 - ‖z‖ ^ 2))
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
      show euclLaplacian d v z = euclLaplacian d v z * radialCutoff (a n) r z
      have hn' : r ^ 2 / (r ^ 2 - ‖z‖ ^ 2) ≤ (n : ℝ) + 1 :=
        hN.trans (by exact_mod_cast (Nat.le_succ_of_le hn : N ≤ n + 1))
      rw [div_le_iff₀ hpos] at hn'
      rw [radialCutoff_eq_one, mul_one]
      simp only [ha_def]
      rw [div_mul_eq_mul_div, le_div_iff₀ hr2]
      linarith
    · rw [indicator_of_notMem (fun h => hz (mem_ball_zero_iff.1 h))]
      have : ∀ n, euclLaplacian d v z * radialCutoff (a n) r z = 0 := fun n => by
        rw [radialCutoff_eq_zero (ha n).le hr.le (not_lt.1 hz), mul_zero]
      simp_rw [this]
      exact tendsto_const_nhds

/-- Step 3 of the proof of `setIntegral_ball_zero_laplacian` (FILL), the right side: with `a = (n + 1)/r²`,
`∫ Δv · χ_{a, r} = ∫_0^∞ w_{a, r}(ρ) Θ(ρ) dρ` (`integral_laplacian_mul_radialCutoff`, `integral_radialCutoff_polar`)
with weights `w_{a, r} ≥ 0` of total mass one that vanish off `(r - δ, r]` for large `n`, and `Θ` continuous at `r`
(`continuousAt_sphereIntegralNormalDeriv`), so the integrals tend to `Θ(r)`. -/
theorem tendsto_integral_laplacian_mul_radialCutoff_sphere (hd : 1 ≤ d) (hV : IsOpen V) (hRV : closedBall 0 R ⊆ V)
    (hv : ContDiffOn ℝ 2 v V) (hr : 0 < r) (hrR : r < R) :
    Tendsto (fun n : ℕ => ∫ z, euclLaplacian d v z * radialCutoff (((n : ℝ) + 1) / r ^ 2) r z) atTop
      (𝓝 (sphereIntegralNormalDeriv v r)) := by
  have hv1 : ContDiffOn ℝ 1 v V := hv.of_le (by norm_num)
  have hr2 : 0 < r ^ 2 := by positivity
  set a : ℕ → ℝ := fun n => ((n : ℝ) + 1) / r ^ 2 with ha_def
  have ha : ∀ n, 0 < a n := fun n => by positivity
  have har : ∀ n, 1 ≤ a n * r ^ 2 := fun n => by
    simp only [ha_def]
    rw [div_mul_cancel₀ _ hr2.ne']
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  set L : ℕ → ℝ := fun n => ∫ z, euclLaplacian d v z * radialCutoff (a n) r z with hL
  show Tendsto L atTop _
  have hL' : ∀ n, L n = ∫ ρ in Ioi (0 : ℝ), radialWeight (a n) r ρ * sphereIntegralNormalDeriv v ρ :=
    fun n => by
      simp only [hL]
      rw [integral_laplacian_mul_radialCutoff hV hRV hv hr hrR (ha n),
        (integral_radialCutoff_polar hd hV hRV hv1 hr hrR (ha n)).2]
  have hΘc : ContinuousAt (sphereIntegralNormalDeriv v) r :=
    continuousAt_sphereIntegralNormalDeriv hV hRV hv1 (by rwa [abs_of_pos hr])
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδΘ⟩ := Metric.continuousAt_iff.1 hΘc (ε / 2) (half_pos hε)
  set δ' := min δ r with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hr
  have hδ'r : δ' ≤ r := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  set c := r ^ 2 - (r - δ') ^ 2 with hc
  have hc0 : 0 < c := by nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (r ^ 2 / c)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hwI, hw1⟩ := integral_radialWeight hr (ha n) (har n)
  have hwΘI := (integral_radialCutoff_polar hd hV hRV hv1 hr hrR (ha n)).1
  -- outside `(r - δ, r + δ)` the weight vanishes
  have hac : 1 < a n * c := by
    have h1 : r ^ 2 / c < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (Nat.le_succ_of_le hn : N ≤ n + 1))
    rw [div_lt_iff₀ hc0] at h1
    simp only [ha_def]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hr2]
    linarith
  have hpt : ∀ ρ ∈ Ioi (0 : ℝ), ‖radialWeight (a n) r ρ * (sphereIntegralNormalDeriv v ρ -
      sphereIntegralNormalDeriv v r)‖ ≤ ε / 2 * radialWeight (a n) r ρ := by
    intro ρ hρ
    have hw0 := radialWeight_nonneg (r := r) (ha n).le (le_of_lt hρ)
    rw [norm_mul, Real.norm_of_nonneg hw0, mul_comm (ε / 2)]
    by_cases hρr : dist ρ r < δ
    · exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa [Real.dist_eq, Real.norm_eq_abs] using hδΘ hρr)) hw0
    · rw [Real.dist_eq, not_lt] at hρr
      have hzero : radialWeight (a n) r ρ = 0 := by
        rcases le_abs'.1 hρr with h | h
        · refine radialWeight_eq_zero_of_one_lt (lt_of_lt_of_le hac ?_)
          refine mul_le_mul_of_nonneg_left ?_ (ha n).le
          have h1 : ρ ≤ r - δ' := by linarith
          have h2 : ρ ^ 2 ≤ (r - δ') ^ 2 := pow_le_pow_left₀ (le_of_lt hρ) h1 2
          linarith
        · exact radialWeight_eq_zero_of_lt (ha n) hr.le (by linarith)
      rw [hzero, zero_mul, zero_mul]
  have hdiff : (∫ ρ in Ioi (0 : ℝ), radialWeight (a n) r ρ * sphereIntegralNormalDeriv v ρ) -
      sphereIntegralNormalDeriv v r = ∫ ρ in Ioi (0 : ℝ), radialWeight (a n) r ρ *
        (sphereIntegralNormalDeriv v ρ - sphereIntegralNormalDeriv v r) := by
    simp_rw [mul_sub]
    rw [integral_sub hwΘI (hwI.mul_const _), integral_mul_const, hw1, one_mul]
  rw [Real.dist_eq, hL' n, hdiff, ← Real.norm_eq_abs]
  calc ‖∫ ρ in Ioi (0 : ℝ), radialWeight (a n) r ρ * (sphereIntegralNormalDeriv v ρ -
        sphereIntegralNormalDeriv v r)‖ ≤ ∫ ρ in Ioi (0 : ℝ), ε / 2 * radialWeight (a n) r ρ :=
        norm_integral_le_of_norm_le (hwI.const_mul _) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hpt))
    _ = ε / 2 := by rw [integral_const_mul, hw1, mul_one]
    _ < ε := half_lt_self hε

/-- The divergence theorem on the ball `𝔹(0, r)` for `∇v` (FILL, centred form): for `v` of class `C²` on an open set
`V ⊇ cball(0, R)` and `0 < r < R`, `∫_{𝔹(0, r)} Δv = r^{d-1} ∫_S (∇v)(r y) · y dS(y)`. Step 3 of the proof: the limit
`a = (n + 1)/r² → ∞` in `integral_laplacian_mul_radialCutoff` and `integral_radialCutoff_polar`. -/
theorem setIntegral_ball_zero_laplacian (hd : 1 ≤ d) (hV : IsOpen V) (hRV : closedBall 0 R ⊆ V)
    (hv : ContDiffOn ℝ 2 v V) (hr : 0 < r) (hrR : r < R) :
    ∫ z in ball (0 : EucSpace d) r, euclLaplacian d v z = sphereIntegralNormalDeriv v r :=
  -- the left side: dominated convergence; the right side: the weights concentrate at `r`
  tendsto_nhds_unique (tendsto_integral_laplacian_mul_radialCutoff hV hRV hv hr hrR)
    (tendsto_integral_laplacian_mul_radialCutoff_sphere hd hV hRV hv hr hrR)

end Limit

end DivergenceBall

open DivergenceBall

variable {d : ℕ}

/-- The divergence theorem on a ball for the field `∇u` (65beea4 lines 352-353, "By the divergence theorem"; FILL, the
book uses it without proof): for `u` of class `C²` on an open set `U ⊇ cball(x, R)` and `0 < r < R`,
`∫_{𝔹(x, r)} Δu = r^{d-1} ∫_S (∇u)(x + r y) · y dS(y)`, the right side being `∫_{∂𝔹(x, r)} ∂u/∂n dS` written on the unit
sphere. -/
theorem setIntegral_ball_laplacian (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R r : ℝ}
    {U : Set (EucSpace d)} (hU : IsOpen U) (hxU : closedBall x R ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hr : 0 < r) (hrR : r < R) :
    ∫ z in ball x r, euclLaplacian d u z =
      r ^ (d - 1) * ∫ y, fderiv ℝ u (x + r • (y : EucSpace d)) y ∂(unitSphereMeasure d) := by
  have hV : IsOpen ((x + ·) ⁻¹' U) := hU.preimage (continuous_const.add continuous_id)
  have hRV : closedBall (0 : EucSpace d) R ⊆ (x + ·) ⁻¹' U := fun z hz => hxU (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.1 hz)
  have hv : ContDiffOn ℝ 2 (fun z => u (x + z)) ((x + ·) ⁻¹' U) :=
    hu.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
  have key := setIntegral_ball_zero_laplacian hd hV hRV hv hr hrR
  have hLap : ∀ z, euclLaplacian d (fun z => u (x + z)) z = euclLaplacian d u (x + z) := fun z => by
    simp only [euclLaplacian, iteratedFDeriv_comp_add_left]
  simp only [hLap, sphereIntegralNormalDeriv, fderiv_comp_add_left] at key
  rw [← key]
  have hpre : (x + ·) ⁻¹' ball x r = ball (0 : EucSpace d) r := by
    ext z
    simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  rw [← (measurePreserving_add_left volume x).setIntegral_preimage_emb (measurableEmbedding_addLeft x), hpre]

/-- The divergence theorem on a ball in the normalisation of `sphereAvg` (65beea4 lines 352-353):
`∫_{𝔹(x, r)} Δu = d ω_d r^{d-1} ⨍_S (∇u)(x + r y) · y dS(y)` (`d ω_d` the total mass of `unitSphereMeasure d`). -/
theorem setIntegral_ball_laplacian_eq_sphereAvg (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R r : ℝ}
    {U : Set (EucSpace d)} (hU : IsOpen U) (hxU : closedBall x R ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hr : 0 < r) (hrR : r < R) :
    ∫ z in ball x r, euclLaplacian d u z =
      (d * unitBallVolume d) * r ^ (d - 1) *
        ⨍ y, fderiv ℝ u (x + r • (y : EucSpace d)) y ∂(unitSphereMeasure d) := by
  have hω : unitBallVolume d ≠ 0 := (GreenContinuum.unitBallVolume_pos d).ne'
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  rw [setIntegral_ball_laplacian hd hU hxU hu hr hrR, average_eq, unitSphereMeasure_real_univ, smul_eq_mul]
  field_simp

/-- The derivative of the spherical average (65beea4 lines 344-353, `eq:herecomesthenormal` and "By the divergence theorem,
the right side equals `(d ω_d r^{d-1})⁻¹ ∫_{𝔹(x, r)} Δu(y) dy`"): for `u` of class `C²` on an open set `U ⊇ cball(x, R)` and
`0 < r < R`, `d/dr avg_r u(x) = (d ω_d r^{d-1})⁻¹ ∫_{𝔹(x, r)} Δu`. -/
theorem hasDerivAt_sphereAvg_eq_laplacian (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R r : ℝ}
    {U : Set (EucSpace d)} (hU : IsOpen U) (hxU : closedBall x R ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hr : 0 < r) (hrR : r < R) :
    HasDerivAt (fun ρ => sphereAvg u x ρ)
      (((d : ℝ) * unitBallVolume d * r ^ (d - 1))⁻¹ * ∫ z in ball x r, euclLaplacian d u z) r := by
  have hω : unitBallVolume d ≠ 0 := (GreenContinuum.unitBallVolume_pos d).ne'
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  have hrd : r ^ (d - 1) ≠ 0 := (pow_pos hr _).ne'
  convert hasDerivAt_sphereAvg hU hxU (hu.of_le (by norm_num)) hr hrR using 1
  rw [setIntegral_ball_laplacian_eq_sphereAvg hd hU hxU hu hr hrR]
  field_simp

/-- The derivative of the spherical average as a ball average (65beea4 lines 344-353):
`d/dr avg_r u(x) = (r/d) ⨍_{𝔹(x, r)} Δu`, for `u` of class `C²` on an open set `U ⊇ cball(x, R)` and `0 < r < R`. -/
theorem hasDerivAt_sphereAvg_eq_ballAvg_laplacian (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R r : ℝ}
    {U : Set (EucSpace d)} (hU : IsOpen U) (hxU : closedBall x R ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hr : 0 < r) (hrR : r < R) :
    HasDerivAt (fun ρ => sphereAvg u x ρ) (r / d * ⨍ z in ball x r, euclLaplacian d u z) r := by
  convert hasDerivAt_sphereAvg_eq_laplacian hd hU hxU hu hr hrR using 1
  have hω := GreenContinuum.unitBallVolume_pos d
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  rw [setAverage_eq, measureReal_ball_eq x hr, smul_eq_mul]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp

end LaplacianGrowth.Continuum
