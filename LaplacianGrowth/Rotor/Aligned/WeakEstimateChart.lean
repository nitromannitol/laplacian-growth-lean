/-
The weak estimate in the chart, from the weak estimate in the disk, by a change of variables.
-/
import LaplacianGrowth.Rotor.Aligned.ChartEquation

/-!
`WeakEstimateChart_of`.

A test `ψ` in the chart becomes two tests in the disk: `ψ(L x)` times the real and the imaginary part of `L'(x)`, divided by 10,
where `L` is the inverse of the chart.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory Filter Topology Metric Chart
open scoped ComplexConjugate

namespace ChartTest

/-- The derivative of the inverse chart. -/
noncomputable def dL (a : ℝ) (w : ℂ) : ℂ := -Complex.I * a / w

/-- The test function in the disk that belongs to `ψ` and to a coordinate `p`. -/
noncomputable def test (a : ℝ) (y : ℂ) (ψ : ℂ → ℝ) (p : ℂ →L[ℝ] ℝ) (x : ℂ) : ℝ :=
  if ‖x - y‖ < a / 2 then ψ (L a y x) * p (dL a x) / 10 else 0

lemma norm_dL {a : ℝ} (ha : 0 ≤ a) (w : ℂ) : ‖dL a w‖ = a / ‖w‖ := by
  unfold dL
  rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha]

lemma hasDerivAt_L (a : ℝ) {y w : ℂ} (hw : w / y ∈ Complex.slitPlane) : HasDerivAt (L a y) (dL a w) w := by
  have hw0 : w / y ≠ 0 := Complex.slitPlane_ne_zero hw
  have hy : y ≠ 0 := fun h => hw0 (by rw [h, div_zero])
  have h := ((Complex.hasDerivAt_log hw).comp w ((hasDerivAt_id w).div_const y)).const_mul (-Complex.I * a)
  refine h.congr_deriv ?_
  have e : y / w * (1 / y) = w⁻¹ := by
    rw [div_mul_div_comm, mul_one, mul_comm w y, ← div_div, div_self hy, one_div]
  unfold dL
  rw [inv_div, e, div_eq_mul_inv]

lemma contDiffAt_L (a : ℝ) {y w : ℂ} (hw : w / y ∈ Complex.slitPlane) : ContDiffAt ℝ 1 (L a y) w := by
  have h : ContDiffAt ℂ 1 (L a y) w := by
    unfold L
    exact contDiffAt_const.mul ((Complex.contDiffAt_log hw).comp w (contDiffAt_id.div_const y))
  exact h.restrict_scalars ℝ

lemma hasDerivAt_dL (a : ℝ) {w : ℂ} (hw : w ≠ 0) : HasDerivAt (dL a) (Complex.I * a / w ^ 2) w := by
  have h := (hasDerivAt_inv hw).const_mul (-Complex.I * a)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · rw [div_eq_mul_inv]; ring
  · simp only [dL, div_eq_mul_inv]

lemma contDiffAt_dL (a : ℝ) {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ 1 (dL a) w := by
  have h : ContDiffAt ℂ 1 (dL a) w := by
    unfold dL
    exact contDiffAt_const.div contDiffAt_id hw
  exact h.restrict_scalars ℝ

lemma near_slit {a : ℝ} (ha : 0 < a) {y w : ℂ} (hy : ‖y‖ = a) (hw : ‖w - y‖ < a / 2) : w / y ∈ Complex.slitPlane := by
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hy.symm ▸ ha)
  have e : w / y - 1 = (w - y) / y := by rw [sub_div, div_self hy0]
  have n : ‖w / y - 1‖ < 1 / 2 := by
    rw [e, norm_div, hy, div_lt_iff₀ ha]; linarith
  refine Or.inl ?_
  have := (Complex.abs_re_le_norm (w / y - 1)).trans_lt n
  rw [Complex.sub_re, Complex.one_re, abs_lt] at this
  linarith [this.1]

lemma gradC_prod {f g : ℂ → ℝ} {x : ℂ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradC (fun z => f z * g z / 10) x = ((f x / 10 : ℝ) : ℂ) * gradC g x + ((g x / 10 : ℝ) : ℂ) * gradC f x := by
  have e : HasFDerivAt (fun z => f z * g z / 10) ((10 : ℝ)⁻¹ • (f x • fderiv ℝ g x + g x • fderiv ℝ f x)) x := by
    refine ((hf.hasFDerivAt.mul hg.hasFDerivAt).const_mul (10 : ℝ)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply, div_eq_inv_mul]
  apply Complex.ext <;> simp [gradC, e.fderiv] <;> ring

lemma test_props {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (ha50 : 50 * s ≤ a) {y : ℂ} (hy : ‖y‖ = a) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ closedBall 0 (5 * s)) (hψ1 : ∀ ζ, |ψ ζ| ≤ 1)
    (hψg : ∀ ζ, ‖gradC ψ ζ‖ ≤ 1 / s) (p : ℂ →L[ℝ] ℝ) (hp : ∀ z, |p z| ≤ ‖z‖) (hpg : ∀ z, ‖gradC p z‖ ≤ 1) :
    ContDiff ℝ 1 (test a y ψ p) ∧ tsupport (test a y ψ p) ⊆ closedBall y (10 * s) ∧
      (∀ x, |test a y ψ p x| ≤ 1) ∧ ∀ x, ‖gradC (test a y ψ p) x‖ ≤ 1 / s := by
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hy.symm ▸ ha)
  have zero : ∀ x, 10 * s < ‖x - y‖ → test a y ψ p x = 0 := by
    intro x hx
    unfold test
    split_ifs with h
    · have hslit := near_slit ha hy h
      have : ψ (L a y x) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun m => ?_
        have n := mem_closedBall_zero_iff.1 (hsupp m)
        have := norm_X_sub_le ha hy (ζ := L a y x) (by linarith)
        rw [X_L ha hy0 hslit] at this
        linarith
      rw [this, zero_mul, zero_div]
    · rfl
  have hsup : tsupport (test a y ψ p) ⊆ closedBall y (10 * s) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    by_contra c
    exact hx (zero x (not_le.1 c))
  have near : ∀ x, ‖x - y‖ < a / 2 → test a y ψ p =ᶠ[𝓝 x] fun z => ψ (L a y z) * p (dL a z) / 10 := by
    intro x hx
    have : ∀ᶠ z in 𝓝 x, ‖z - y‖ < a / 2 :=
      (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt_const hx
    filter_upwards [this] with z hz
    exact if_pos hz
  have x0 : ∀ x, ‖x - y‖ < a / 2 → x ≠ 0 ∧ a / 2 ≤ ‖x‖ := by
    intro x hx
    have := norm_sub_norm_le y x
    rw [norm_sub_rev, hy] at this
    have h2 : a / 2 ≤ ‖x‖ := by linarith
    exact ⟨norm_pos_iff.1 (by linarith), h2⟩
  have small : ∀ x, ‖x - y‖ < a / 2 → ‖dL a x‖ ≤ 2 := by
    intro x hx
    obtain ⟨h0, h2⟩ := x0 x hx
    rw [norm_dL ha.le, div_le_iff₀ (norm_pos_iff.2 h0)]
    linarith
  have val : ∀ x, ‖x - y‖ < a / 2 → |p (dL a x)| ≤ 2 := fun x hx => (hp _).trans (small x hx)
  refine ⟨?_, hsup, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : ‖x - y‖ < a / 2
    · have c1 : ContDiffAt ℝ 1 (fun z => ψ (L a y z)) x :=
        hψ.contDiffAt.comp x (contDiffAt_L a (near_slit ha hy hx))
      have c2 : ContDiffAt ℝ 1 (fun z => p (dL a z)) x :=
        p.contDiff.contDiffAt.comp x (contDiffAt_dL a (x0 x hx).1)
      exact ((c1.mul c2).div_const 10).congr_of_eventuallyEq (near x hx)
    · have : x ∉ tsupport (test a y ψ p) := fun m => by
        have := hsup m
        rw [mem_closedBall, dist_eq_norm] at this
        exact hx (by linarith)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 this)
  · intro x
    unfold test
    split_ifs with h
    · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), div_le_one (by norm_num)]
      exact (mul_le_mul (hψ1 _) (val x h) (abs_nonneg _) zero_le_one).trans (by norm_num)
    · simp
  · intro x
    by_cases hx : x ∈ tsupport (test a y ψ p)
    · have h10 := hsup hx
      rw [mem_closedBall, dist_eq_norm] at h10
      have h : ‖x - y‖ < a / 2 := by linarith
      have h0 := (x0 x h).1
      have h2 := (x0 x h).2
      have hg : gradC (test a y ψ p) x = gradC (fun z => ψ (L a y z) * p (dL a z) / 10) x := by
        unfold gradC
        rw [(near x h).fderiv_eq]
      have d1 : DifferentiableAt ℝ (fun z => ψ (L a y z)) x :=
        (hψ.differentiable one_ne_zero _).comp x
          ((contDiffAt_L a (near_slit ha hy h)).differentiableAt one_ne_zero)
      have d2 : DifferentiableAt ℝ (fun z => p (dL a z)) x :=
        p.differentiableAt.comp x ((contDiffAt_dL a h0).differentiableAt one_ne_zero)
      have g1 : ‖gradC (fun z => ψ (L a y z)) x‖ ≤ 2 / s := by
        rw [gradC_comp ψ (hasDerivAt_L a (near_slit ha hy h)) (hψ.differentiable one_ne_zero _), norm_mul,
          Complex.norm_conj]
        exact (mul_le_mul (small x h) (hψg _) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      have g2 : ‖gradC (fun z => p (dL a z)) x‖ ≤ 4 / a := by
        rw [gradC_comp p (hasDerivAt_dL a h0) p.differentiableAt, norm_mul, Complex.norm_conj]
        have n : ‖Complex.I * a / x ^ 2‖ ≤ 4 / a := by
          rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, norm_pow,
            div_le_div_iff₀ (pow_pos (norm_pos_iff.2 h0) 2) ha]
          nlinarith
        exact (mul_le_mul n (hpg (dL a x)) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      rw [hg, gradC_prod d1 d2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      have t1 : |ψ (L a y x)| / 10 * ‖gradC (fun z => p (dL a z)) x‖ ≤ 1 / 10 * (4 / a) :=
        mul_le_mul (div_le_div_of_nonneg_right (hψ1 _) (by norm_num)) g2 (norm_nonneg _) (by norm_num)
      have t2 : |p (dL a x)| / 10 * ‖gradC (fun z => ψ (L a y z)) x‖ ≤ 2 / 10 * (2 / s) :=
        mul_le_mul (div_le_div_of_nonneg_right (val x h) (by norm_num)) g1 (norm_nonneg _) (by norm_num)
      have t3 : 4 / a ≤ 4 / (50 * s) := div_le_div_of_nonneg_left (by norm_num) (by positivity) ha50
      have e : 1 / 10 * (4 / (50 * s)) + 2 / 10 * (2 / s) = (51 / 125) * (1 / s) := by
        field_simp
        ring
      have : (0 : ℝ) ≤ 1 / s := by positivity
      linarith
    · rw [gradC_eq_zero hx, norm_zero]
      positivity

lemma bounded_errStar (u : Z2 → ℤ) (M : ℝ) : ∃ B, ∀ z : ℂ, ‖z‖ ≤ M → ‖errStar u z‖ ≤ B := by
  obtain ⟨B, hB⟩ := bounded_curStar u M
  obtain ⟨K, hK⟩ := lipschitz_H (fun y => (u y : ℝ) / 4) (latBall 0 (M + 1 + 2))
  refine ⟨B + 2 * K + ‖(⟨1 / 2, -1 / 2⟩ : ℂ)‖, fun z hz => ?_⟩
  have e : interp (fun y => (u y : ℝ) / 4) =ᶠ[𝓝 z] H (fun y => (u y : ℝ) / 4) (latBall 0 (M + 1 + 2)) := by
    have : ∀ᶠ w in 𝓝 z, ‖w‖ < M + 1 := continuous_norm.continuousAt.eventually_lt_const (by linarith)
    filter_upwards [this] with w hw
    exact interp_eq_H_ball _ (M + 1) w hw.le
  have hf : ‖fderiv ℝ (interp fun y => (u y : ℝ) / 4) z‖ ≤ K := by
    rw [e.fderiv_eq]
    exact norm_fderiv_le_of_lipschitz ℝ hK
  have hg : ‖gradC (interp fun y => (u y : ℝ) / 4) z‖ ≤ 2 * K := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := (fderiv ℝ (interp fun y => (u y : ℝ) / 4) z).le_of_opNorm_le hf 1
    have h2 := (fderiv ℝ (interp fun y => (u y : ℝ) / 4) z).le_of_opNorm_le hf Complex.I
    rw [norm_one, mul_one, Real.norm_eq_abs] at h1
    rw [Complex.norm_I, mul_one, Real.norm_eq_abs] at h2
    simp only [gradC]
    linarith
  unfold errStar
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hB z hz) hg)) le_rfl)

/-- Change of variables to the chart, for a complex valued function. -/
lemma integral_chartC {a : ℝ} (ha : 0 < a) {y : ℂ} (hy : y ≠ 0) {S : Set ℂ} (hS : MeasurableSet S)
    (hre : ∀ ζ ∈ S, |ζ.re| < a) (g : ℂ → ℂ) (hg : ∀ w, w ∉ X a y '' S → g w = 0) :
    ∫ w, g w = ∫ ζ in S, (Complex.normSq (X' a y ζ) : ℂ) * g (X a y ζ) := by
  have inj : InjOn (X a y) S := by
    intro u hu v hv h
    rw [← L_X ha hy (hre u hu), h, L_X ha hy (hre v hv)]
  have der : ∀ ζ ∈ S, HasFDerivWithinAt (X a y) (ContinuousLinearMap.mul ℝ ℂ (X' a y ζ)) S ζ := by
    intro ζ _
    refine (((hasDerivAt_X a y ζ).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [mul_comm]
  have det : ∀ d : ℂ, (ContinuousLinearMap.mul ℝ ℂ d).det = Complex.normSq d := by
    intro d
    change LinearMap.det (Algebra.lmul ℝ ℂ d) = _
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS der inj]
  refine setIntegral_congr_fun hS fun ζ _ => ?_
  simp only [det, abs_of_nonneg (Complex.normSq_nonneg _), Complex.real_smul]

end ChartTest

open ChartTest in
theorem WeakEstimateChart_of (h : WeakEstimate) : WeakEstimateChart := by
  obtain ⟨C, c, D₀, hC, hc, we⟩ := h
  refine ⟨20 * C, min c (1 / 100), D₀, by positivity, lt_min hc (by norm_num),
    fun G hD hDr y s hy hD2 hsc ψ hψ hsupp hψ1 hψg => ?_⟩
  have hn : (0 : ℝ) < G.n := by exact_mod_cast G.one_le
  have hr : 0 < G.r := Real.sqrt_pos.2 (div_pos hn Real.pi_pos)
  have hD100 : 100 ≤ G.D := by
    unfold Agg.D
    exact le_add_of_nonneg_right (le_max_left _ _)
  have hD6 : G.D ≤ G.D ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have hD6r : G.D ^ 6 ≤ 1 / 100 * G.r := hDr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  have har : G.r / 2 ≤ G.a := by
    unfold Agg.a
    linarith
  have ha : 0 < G.a := by linarith
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hD2
  have hsr : s ≤ 1 / 100 * G.r := hsc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  have ha50 : 50 * s ≤ G.a := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hy.symm ▸ ha)
  have hre1 : ∀ z, ‖gradC Complex.reCLM z‖ ≤ 1 := by
    intro z
    have e : gradC Complex.reCLM z = 1 := by
      apply Complex.ext <;> simp [gradC, ContinuousLinearMap.fderiv]
    rw [e, norm_one]
  have him1 : ∀ z, ‖gradC Complex.imCLM z‖ ≤ 1 := by
    intro z
    have e : gradC Complex.imCLM z = Complex.I := by
      apply Complex.ext <;> simp [gradC, ContinuousLinearMap.fderiv]
    rw [e, Complex.norm_I]
  obtain ⟨B, hB⟩ := bounded_errStar G.u G.a
  -- each of the two tests
  have one : ∀ p : ℂ →L[ℝ] ℝ, (∀ z, |p z| ≤ ‖z‖) → (∀ z, ‖gradC p z‖ ≤ 1) →
      IntegrableOn (fun x => (test G.a y ψ p x : ℂ) * errStar G.u x) (ball 0 G.a) ∧
      ‖∫ x in ball (0 : ℂ) G.a, (test G.a y ψ p x : ℂ) * errStar G.u x‖ ≤
        C * s ^ 2 * gain 2 G.r G.D (y / G.a) s ^ (-(1 / 1000) : ℝ) := by
    intro p hp hpg
    obtain ⟨t1, t2, t3, t4⟩ := test_props ha hs ha50 hy hψ hsupp hψ1 hψg p hp hpg
    constructor
    · refine IntegrableOn.of_bound measure_ball_lt_top ?_ B ?_
      · exact ((Complex.continuous_ofReal.comp t1.continuous).measurable.mul
          (Chart.measurable_errStar G.u)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (t3 x) (hB x (mem_ball_zero_iff.1 hx).le) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    · have hν : ‖y / (G.a : ℂ)‖ = 1 := by
        rw [norm_div, hy, Complex.norm_real, Real.norm_of_nonneg ha.le, div_self ha.ne']
      have e : (G.a : ℂ) * (y / G.a) = y := mul_div_cancel₀ _ (by exact_mod_cast ha.ne')
      exact we G hD (hDr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)) (y / G.a) s hν hD2
        (hsc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)) _ t1 (by rw [e]; exact t2) t3 t4
  obtain ⟨i1, b1⟩ := one Complex.reCLM (fun z => Complex.abs_re_le_norm z) hre1
  obtain ⟨i2, b2⟩ := one Complex.imCLM (fun z => Complex.abs_im_le_norm z) him1
  set f : ℂ → ℂ := fun x =>
    10 * ((test G.a y ψ Complex.reCLM x : ℂ) * errStar G.u x)
      + 10 * Complex.I * ((test G.a y ψ Complex.imCLM x : ℂ) * errStar G.u x) with hf
  have feq : ∀ x, ‖x - y‖ < G.a / 2 → f x = (ψ (L G.a y x) : ℂ) * dL G.a x * errStar G.u x := by
    intro x hx
    have e : (10 : ℂ) * (test G.a y ψ Complex.reCLM x : ℂ)
        + 10 * Complex.I * (test G.a y ψ Complex.imCLM x : ℂ) = (ψ (L G.a y x) : ℂ) * dL G.a x := by
      unfold test
      rw [if_pos hx, if_pos hx]
      apply Complex.ext <;> simp <;> ring
    rw [← e]
    simp only [hf]
    ring
  have fzero : ∀ x, ¬‖x - y‖ < G.a / 2 → f x = 0 := by
    intro x hx
    simp only [hf, test, if_neg hx, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
  set S : Set ℂ := {ζ : ℂ | 0 < ζ.im} ∩ ball 0 (6 * s) with hS
  have hH : MeasurableSet {ζ : ℂ | 0 < ζ.im} := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hSm : MeasurableSet S := hH.inter measurableSet_ball
  have hSre : ∀ ζ ∈ S, |ζ.re| < G.a := by
    intro ζ hζ
    have := mem_ball_zero_iff.1 hζ.2
    exact lt_of_le_of_lt (Complex.abs_re_le_norm ζ) (by linarith)
  have supp : ∀ ζ : ℂ, 5 * s < ‖ζ‖ → ψ ζ = 0 := by
    intro ζ hζ
    refine image_eq_zero_of_notMem_tsupport fun m => ?_
    have := mem_closedBall_zero_iff.1 (hsupp m)
    linarith
  have outside : ∀ w, w ∉ X G.a y '' S → (ball (0 : ℂ) G.a).indicator f w = 0 := by
    intro w hw
    by_cases hb : w ∈ ball (0 : ℂ) G.a
    · rw [indicator_of_mem hb]
      by_cases hn : ‖w - y‖ < G.a / 2
      · have hslit := near_slit ha hy hn
        have hX := X_L ha hy0 hslit
        have him : 0 < (L G.a y w).im := by
          have hb' := mem_ball_zero_iff.1 hb
          rw [← hX, norm_X, hy] at hb'
          have h1 : Real.exp (-(L G.a y w).im / G.a) < 1 := by
            by_contra c
            have := mul_le_mul_of_nonneg_left (not_lt.1 c) ha.le
            linarith
          rw [Real.exp_lt_one_iff, div_lt_iff₀ ha, zero_mul] at h1
          linarith
        have far : 5 * s < ‖L G.a y w‖ := by
          by_contra c
          exact hw ⟨L G.a y w, ⟨him, mem_ball_zero_iff.2 (by linarith [not_lt.1 c])⟩, hX⟩
        rw [feq w hn, supp _ far, Complex.ofReal_zero, zero_mul, zero_mul]
      · exact fzero w hn
    · rw [indicator_of_notMem hb]
  have inside : ∀ ζ ∈ S, (Complex.normSq (X' G.a y ζ) : ℂ) * (ball (0 : ℂ) G.a).indicator f (X G.a y ζ)
      = (ψ ζ : ℂ) * G.chartField y ζ := by
    intro ζ hζ
    have hz := mem_ball_zero_iff.1 hζ.2
    have hb : X G.a y ζ ∈ ball (0 : ℂ) G.a := by
      rw [mem_ball_zero_iff, norm_X, hy]
      have h1 : Real.exp (-ζ.im / G.a) < 1 := by
        rw [Real.exp_lt_one_iff, div_lt_iff₀ ha, zero_mul]
        exact neg_lt_zero.2 hζ.1
      exact (mul_lt_mul_of_pos_left h1 ha).trans_eq (mul_one _)
    have hn : ‖X G.a y ζ - y‖ < G.a / 2 :=
      lt_of_le_of_lt (norm_X_sub_le ha hy (by linarith)) (by linarith)
    have hX0 : X G.a y ζ ≠ 0 := mul_ne_zero hy0 (Complex.exp_ne_zero _)
    have one' : X' G.a y ζ * dL G.a (X G.a y ζ) = 1 := by
      have ha' : (G.a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      unfold X' dL
      field_simp
      rw [Complex.I_sq]
      ring
    rw [indicator_of_mem hb, feq _ hn, L_X ha hy0 (hSre ζ hζ), Complex.normSq_eq_conj_mul_self]
    unfold Agg.chartField
    rw [chart_eq]
    change conj (X' G.a y ζ) * X' G.a y ζ * ((ψ ζ : ℂ) * dL G.a (X G.a y ζ) * errStar G.u (X G.a y ζ))
      = (ψ ζ : ℂ) * (conj (X' G.a y ζ) * errStar G.u (X G.a y ζ))
    linear_combination (conj (X' G.a y ζ) * (ψ ζ : ℂ) * errStar G.u (X G.a y ζ)) * one'
  have main : ∫ ζ in {ζ : ℂ | 0 < ζ.im}, (ψ ζ : ℂ) * G.chartField y ζ = ∫ x in ball (0 : ℂ) G.a, f x := by
    have e1 : ∫ ζ in {ζ : ℂ | 0 < ζ.im}, (ψ ζ : ℂ) * G.chartField y ζ = ∫ ζ in S, (ψ ζ : ℂ) * G.chartField y ζ := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hH inter_subset_left fun ζ hζ => ?_
      have far : 6 * s ≤ ‖ζ‖ := by
        by_contra c
        exact hζ.2 ⟨hζ.1, mem_ball_zero_iff.2 (not_le.1 c)⟩
      rw [supp ζ (by linarith), Complex.ofReal_zero, zero_mul]
    rw [e1, ← integral_indicator measurableSet_ball, integral_chartC ha hy0 hSm hSre _ outside]
    exact (setIntegral_congr_fun hSm inside).symm
  rw [main]
  simp only [hf]
  rw [integral_add (i1.const_mul 10) (i2.const_mul (10 * Complex.I)), integral_const_mul, integral_const_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, RCLike.norm_ofNat]
  linarith

end AlignedRotor

