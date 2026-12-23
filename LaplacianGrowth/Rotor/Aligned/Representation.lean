import LaplacianGrowth.Rotor.Aligned.SlopeDefs
import LaplacianGrowth.Rotor.Aligned.Interior
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Potential representation in the chart

`w` minus the real parts of the Cauchy transform of the reflected field and of the Poisson extension of its boundary values
is weakly harmonic in the half disk and vanishes on the diameter, so odd reflection applies to it.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory Filter Topology Metric

namespace Represent

open Interior

theorem isOpen_halfDisk (ρ : ℝ) : IsOpen (halfDisk ρ) :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)

/-- A holomorphic function is annihilated by the adjoint Cauchy–Riemann operator. -/
theorem integral_holomorphic_gradC {S : Set ℂ} {Φ : ℂ → ℂ} {ψ : ℂ → ℝ} (hS : IsOpen S) (hΦ : DifferentiableOn ℂ Φ S)
    (hψ : IsTest S ψ) : ∫ ζ, Φ ζ * gradC ψ ζ = 0 := by
  set F : ℂ → ℂ := fun ζ => (ψ ζ : ℂ) * Φ ζ with hF
  have hsupp : tsupport F ⊆ tsupport ψ := by
    refine closure_mono fun ζ h => ?_
    simp only [Function.mem_support] at h ⊢
    intro h0
    exact h (by simp [hF, h0])
  have hFs : HasCompactSupport F := hψ.compact.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hA : AnalyticOnNhd ℂ Φ S := hΦ.analyticOnNhd hS
  have hFc : ContDiff ℝ 1 F := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ S
    · have h1 : ContDiffAt ℝ 1 (fun ζ => (ψ ζ : ℂ)) x :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp x (hψ.smooth.contDiffAt.of_le (by exact_mod_cast le_top))
      exact h1.mul ((hA x hx).contDiffAt.restrict_scalars ℝ)
    · have : F =ᶠ[𝓝 x] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hψ.support (hsupp h))
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hD : Continuous (fderiv ℝ F) := hFc.continuous_fderiv (by simp)
  have zero : ∀ v : ℂ, Integrable (fun ζ => fderiv ℝ F ζ v) ∧ ∫ ζ, fderiv ℝ F ζ v = 0 := by
    intro v
    have i : Integrable fun ζ => fderiv ℝ F ζ v :=
      (hD.clm_apply continuous_const).integrable_of_hasCompactSupport (hFs.fderiv_apply (𝕜 := ℝ) v)
    refine ⟨i, ?_⟩
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume) (v := v)
      (f := fun _ : ℂ => (1 : ℂ)) (g := F) (by simp) (by simpa using i)
      (by simpa using hFc.continuous.integrable_of_hasCompactSupport hFs)
      (fun x _ => differentiableAt_const _) (fun x _ => (hFc.differentiable (by simp)) x)
    simpa using h
  have pt : ∀ ζ, Φ ζ * gradC ψ ζ = fderiv ℝ F ζ 1 + Complex.I * fderiv ℝ F ζ Complex.I := by
    intro ζ
    by_cases hx : ζ ∈ S
    · have d1 : HasFDerivAt (fun ζ => (ψ ζ : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ψ ζ)) ζ :=
        Complex.ofRealCLM.hasFDerivAt.comp ζ ((hψ.smooth.differentiable (by simp)) ζ).hasFDerivAt
      have d2 := ((hA ζ hx).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have d := d1.mul d2
      have e : fderiv ℝ F ζ = _ := d.fderiv
      rw [e, gradC_eq, Complex.mk_eq_add_mul_I]
      simp only [pd, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, one_mul]
      linear_combination (-(ψ ζ : ℂ) * deriv Φ ζ) * Complex.I_sq
    · have h0 : ψ =ᶠ[𝓝 ζ] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hψ.support h)
      have hF0 : fderiv ℝ F ζ = 0 := by
        refine fderiv_of_notMem_tsupport ℝ fun h => hx (hψ.support (hsupp h))
      have hψ0 : fderiv ℝ ψ ζ = 0 := fderiv_of_notMem_tsupport ℝ fun h => hx (hψ.support h)
      have : gradC ψ ζ = 0 := by
        rw [gradC_eq]
        apply Complex.ext <;> simp [pd, hψ0]
      rw [this, hF0]
      simp
  rw [integral_congr_ae (Eventually.of_forall pt), integral_add (zero 1).1 ((zero Complex.I).1.const_mul _),
    integral_const_mul, (zero 1).2, (zero Complex.I).2, mul_zero, add_zero]

/-- The real part of a holomorphic function is weakly harmonic. -/
theorem integral_re_holomorphic_lapC {S : Set ℂ} {Φ : ℂ → ℂ} {φ : ℂ → ℝ} (hS : IsOpen S) (hΦ : DifferentiableOn ℂ Φ S)
    (hφ : IsTest S φ) : ∫ ζ, (Φ ζ).re * lapC φ ζ = 0 := by
  have h := weak_re (b := fun _ => 0) hS hφ hΦ.continuousOn
    (by rw [integral_holomorphic_gradC hS hΦ (isTest_pd hφ 1)]; simp)
    (by rw [integral_holomorphic_gradC hS hΦ (isTest_pd hφ _)]; simp)
    (by simp) (by simp)
  simpa [dotC] using h

/-- The Cauchy transform of a field reflected in the real axis. -/
theorem cauchy_conj {b : ℂ → ℂ} (hb : ∀ ξ, b (starRingEnd ℂ ξ) = -starRingEnd ℂ (b ξ)) (ζ : ℂ) :
    cauchy b (starRingEnd ℂ ζ) = -starRingEnd ℂ (cauchy b ζ) := by
  have mp : MeasurePreserving (Complex.conjLIE) volume volume := Complex.conjLIE.measurePreserving
  have h : ∫ ξ, b ξ / (starRingEnd ℂ ζ - ξ) = -starRingEnd ℂ (∫ ξ, b ξ / (ζ - ξ)) := by
    rw [← mp.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding (fun ξ => b ξ / (starRingEnd ℂ ζ - ξ)),
      ← integral_conj, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [Complex.conjLIE_apply, hb, map_div₀, map_sub, neg_div]
  unfold cauchy
  rw [h, map_mul, map_inv₀, Complex.conj_ofReal, mul_neg]

theorem cauchy_re_real {b : ℂ → ℂ} (hb : ∀ ξ, b (starRingEnd ℂ ξ) = -starRingEnd ℂ (b ξ)) (t : ℝ) :
    (cauchy b t).re = 0 := by
  have h := congrArg Complex.re (cauchy_conj hb (t : ℂ))
  rw [Complex.conj_ofReal, Complex.neg_re, Complex.conj_re] at h
  linarith

theorem reflected_conj (G : Agg) (y : ℂ) (ρ : ℝ) (ζ : ℂ) :
    G.reflected y ρ (starRingEnd ℂ ζ) = -starRingEnd ℂ (G.reflected y ρ ζ) := by
  unfold Agg.reflected
  rw [Complex.norm_conj, Complex.conj_im]
  by_cases h : ‖ζ‖ < ρ
  · rw [if_pos h, if_pos h]
    rcases lt_trichotomy ζ.im 0 with h1 | h1 | h1
    · rw [if_pos (by linarith : 0 < -ζ.im), if_neg (by linarith : ¬0 < ζ.im), if_pos h1]
      simp
    · simp [h1]
    · rw [if_neg (by linarith : ¬0 < -ζ.im), if_pos (by linarith : -ζ.im < 0), if_pos h1, Complex.conj_conj]
  · simp [h]

theorem reflected_isField (G : Agg) (y : ℂ) {ρ ρ' C : ℝ} (hρ : ρ ≤ ρ') (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable (G.chartField y) volume)
    (hb : ∀ᵐ ζ, ζ ∈ halfDisk ρ' → ‖G.chartField y ζ‖ ≤ C) : IsField C ρ (G.reflected y ρ) := by
  have mp : MeasurePreserving (Complex.conjLIE) volume volume := Complex.conjLIE.measurePreserving
  refine ⟨?_, ?_, ?_⟩
  · have e : G.reflected y ρ = (ball 0 ρ).indicator (fun ζ => {ζ : ℂ | 0 < ζ.im}.indicator (G.chartField y) ζ +
        {ζ : ℂ | ζ.im < 0}.indicator (fun ζ => -starRingEnd ℂ (G.chartField y (starRingEnd ℂ ζ))) ζ) := by
      funext ζ
      unfold Agg.reflected
      by_cases h : ‖ζ‖ < ρ
      · rw [if_pos h, indicator_of_mem (mem_ball_zero_iff.2 h)]
        rcases lt_trichotomy ζ.im 0 with h1 | h1 | h1
        · simp [indicator, h1, not_lt.2 h1.le]
        · simp [indicator, h1]
        · simp [indicator, h1, not_lt.2 h1.le]
      · rw [if_neg h, indicator_of_notMem (by simpa using h)]
    rw [e]
    have m2 : AEStronglyMeasurable (fun ζ => G.chartField y (starRingEnd ℂ ζ)) volume :=
      hm.comp_measurePreserving mp
    refine AEStronglyMeasurable.indicator ?_ measurableSet_ball
    refine (hm.indicator (measurableSet_lt measurable_const Complex.measurable_im)).add
      (AEStronglyMeasurable.indicator ?_ (measurableSet_lt Complex.measurable_im measurable_const))
    exact (Complex.continuous_conj.comp_aestronglyMeasurable m2).neg
  · have hb' : ∀ᵐ ζ, starRingEnd ℂ ζ ∈ halfDisk ρ' → ‖G.chartField y (starRingEnd ℂ ζ)‖ ≤ C :=
      mp.quasiMeasurePreserving.ae hb
    filter_upwards [hb, hb'] with ζ h1 h2
    unfold Agg.reflected
    split_ifs with h h3 h4
    · exact h1 ⟨h.trans_le hρ, h3⟩
    · rw [norm_neg, Complex.norm_conj]
      refine h2 ⟨?_, ?_⟩
      · rw [Complex.norm_conj]; exact h.trans_le hρ
      · rw [Complex.conj_im]; linarith
    · simpa using hC
    · simpa using hC
  · intro ζ h
    unfold Agg.reflected
    rw [if_neg (not_lt.2 h)]

theorem hundred_le_D (G : Agg) : 100 ≤ G.D := by
  unfold Agg.D
  exact le_add_of_nonneg_right (le_max_left _ _)

theorem r_pos (G : Agg) : 0 < G.r := by
  have : (0 : ℝ) < G.n := by exact_mod_cast G.one_le
  exact Real.sqrt_pos.2 (div_pos this Real.pi_pos)

end Represent

open Interior Represent in
theorem Representation_of (h1 : ChartEquation) (h2 : CauchyPotential) (h3 : PoissonHalfPlane) (h4 : OddReflection) :
    Representation := by
  obtain ⟨C', c', D₀, hC', hc', chart_eq⟩ := h1
  obtain ⟨Cp, hCp, pot⟩ := h2
  obtain ⟨CP, hCP, poisson⟩ := h3
  obtain ⟨CO, hCO, odd⟩ := h4
  set c := min (c' / 4) 1 with hc
  have hc0 : 0 < c := lt_min (by linarith) one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcc : 4 * c ≤ c' := by
    have : c ≤ c' / 4 := min_le_left _ _
    linarith
  set E := CO * (C' * (2 + Cp)) with hE
  have hE0 : 0 < E := by positivity
  set C := C' + CP * C' + E / c + E / c ^ 2 with hC
  have p1 : 0 < CP * C' := mul_pos hCP hC'
  have p2 : 0 < E / c := div_pos hE0 hc0
  have p3 : 0 < E / c ^ 2 := div_pos hE0 (pow_pos hc0 2)
  refine ⟨C, c, D₀, by linarith, hc0, fun G hD hDr y hy => ?_⟩
  have hr : 0 < G.r := r_pos G
  have hD1 : (1 : ℝ) ≤ G.D := le_trans (by norm_num) (hundred_le_D G)
  obtain ⟨hwc, hwb, hw0, hβm, hβb, hweak⟩ :=
    chart_eq G hD (hDr.trans (mul_le_mul_of_nonneg_right (by linarith : c ≤ c') hr.le)) y hy
  set ρ := c * G.r with hρ
  have hρ0 : 0 < ρ := mul_pos hc0 hr
  have hρr : ρ ≤ G.r := mul_le_of_le_one_left hr.le hc1
  have h4ρ : 4 * ρ ≤ c' * G.r := by
    rw [hρ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcc hr.le
  have hρρ : ρ ≤ c' * G.r := by linarith
  have hD2 : G.D ^ 2 ≤ G.r :=
    ((pow_le_pow_right₀ hD1 (by norm_num : 2 ≤ 6)).trans hDr).trans hρr
  set b := G.reflected y ρ with hb
  have hfield : IsField C' ρ b := reflected_isField G y hρρ hC'.le hβm hβb
  have hfieldC : IsField C ρ b :=
    ⟨hfield.meas, hfield.bound.mono fun ζ h => h.trans (by linarith), hfield.support⟩
  obtain ⟨hcont, hbound, hcweak⟩ := pot C' ρ b hρ0 hfield
  have hsym : ∀ ξ, b (starRingEnd ℂ ξ) = -starRingEnd ℂ (b ξ) := fun ξ => reflected_conj G y ρ ξ
  -- the boundary values, cut off
  set χ : ℝ → ℝ := fun t => max 0 (min 1 (2 - |t| / ρ)) with hχ
  set q : ℝ → ℝ := fun t => χ t * G.w y (max (-(2 * ρ)) (min (2 * ρ) t)) 0 with hq
  have clamp : ∀ t : ℝ, |max (-(2 * ρ)) (min (2 * ρ) t)| < c' * G.r := by
    intro t
    have : |max (-(2 * ρ)) (min (2 * ρ) t)| ≤ 2 * ρ :=
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    linarith
  have hqc : Continuous q := by
    have hχc : Continuous χ :=
      continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.div_const ρ)))
    refine hχc.mul ?_
    have m : Continuous fun t : ℝ => ((max (-(2 * ρ)) (min (2 * ρ) t) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
    have := hwc.comp_continuous m fun t => by
      refine ⟨?_, by simp⟩
      rw [Complex.norm_real]
      exact clamp t
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.ofReal_im] using this
  have hqs : HasCompactSupport q := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * ρ)) (b := 2 * ρ)) fun t ht => ?_
    have h2ρ : 2 * ρ ≤ |t| := by
      by_contra h
      push Not at h
      exact ht (abs_le.1 h.le)
    have : 2 ≤ |t| / ρ := by rwa [le_div_iff₀ hρ0]
    have h0 : χ t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp only [hq, h0, zero_mul]
  have hqb : ∀ t, |q t| ≤ C' * G.D ^ 2 := by
    intro t
    have a : |χ t| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ χ t from le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    simp only [hq, abs_mul]
    exact (mul_le_mul a (hw0 _ (clamp t)) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  obtain ⟨Φ₁, hΦ₁, hΦ₁b, hΦ₁t⟩ := poisson (C' * G.D ^ 2) q hqc hqs hqb
  set H : ℂ → ℝ := fun ζ => G.w y ζ.re ζ.im - (cauchy b ζ).re - (Φ₁ ζ).re with hH
  have hsub : halfDisk ρ ⊆ {ζ | ‖ζ‖ < c' * G.r ∧ 0 ≤ ζ.im} := fun ζ h => ⟨h.1.trans_le hρρ, h.2.le⟩
  have hsub' : halfDisk ρ ⊆ {ζ | 0 < ζ.im} := fun ζ h => h.2
  have cw : ContinuousOn (fun ζ : ℂ => G.w y ζ.re ζ.im) (halfDisk ρ) := hwc.mono hsub
  have cc : Continuous fun ζ => (cauchy b ζ).re := Complex.continuous_re.comp hcont
  have cΦ : ContinuousOn (fun ζ => (Φ₁ ζ).re) (halfDisk ρ) :=
    Complex.continuous_re.comp_continuousOn (hΦ₁.continuousOn.mono hsub')
  have hHc : ContinuousOn H (halfDisk ρ) := (cw.sub cc.continuousOn).sub cΦ
  set K₂ := C' * (2 + Cp) * G.r with hK₂
  have hHb : ∀ ζ ∈ halfDisk ρ, |H ζ| ≤ K₂ := by
    intro ζ hζ
    have a := hwb ζ (hsub hζ).1 (hsub hζ).2
    have e : |(cauchy b ζ).re| ≤ Cp * C' * G.r :=
      ((Complex.abs_re_le_norm _).trans (hbound ζ)).trans (mul_le_mul_of_nonneg_left hρr (by positivity))
    have f : |(Φ₁ ζ).re| ≤ C' * G.r :=
      (hΦ₁b ζ hζ.2).1.trans (mul_le_mul_of_nonneg_left hD2 hC'.le)
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have : K₂ = C' * G.r + Cp * C' * G.r + C' * G.r := by rw [hK₂]; ring
    linarith
  have hHt : ∀ t : ℝ, |t| < ρ → Tendsto H (𝓝[halfDisk ρ] (t : ℂ)) (𝓝 0) := by
    intro t ht
    have tmem : (t : ℂ) ∈ {ζ : ℂ | ‖ζ‖ < c' * G.r ∧ 0 ≤ ζ.im} := by
      refine ⟨?_, by simp⟩
      rw [Complex.norm_real]
      exact ht.trans_le hρρ
    have a : Tendsto (fun ζ : ℂ => G.w y ζ.re ζ.im) (𝓝[halfDisk ρ] (t : ℂ)) (𝓝 (G.w y t 0)) := by
      have := (hwc (t : ℂ) tmem).mono hsub
      simpa using this.tendsto
    have e : Tendsto (fun ζ => (cauchy b ζ).re) (𝓝[halfDisk ρ] (t : ℂ)) (𝓝 0) := by
      rw [← cauchy_re_real hsym t]
      exact cc.continuousWithinAt
    have f : Tendsto (fun ζ => (Φ₁ ζ).re) (𝓝[halfDisk ρ] (t : ℂ)) (𝓝 (q t)) :=
      (hΦ₁t t).mono_left (nhdsWithin_mono _ hsub')
    have hqt : q t = G.w y t 0 := by
      have h01 : χ t = 1 := by
        have : |t| / ρ ≤ 1 := by rw [div_le_one hρ0]; exact ht.le
        simp only [hχ]
        rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 - |t| / ρ), max_eq_right zero_le_one]
      have h02 : max (-(2 * ρ)) (min (2 * ρ) t) = t := by
        have := abs_lt.1 ht
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      simp only [hq, h01, h02, one_mul]
    have := (a.sub e).sub f
    rwa [hqt, sub_zero, sub_self] at this
  have hHw : ∀ φ, IsTest (halfDisk ρ) φ → ∫ ζ, H ζ * lapC φ ζ = 0 := by
    intro φ hφ
    have hS := isOpen_halfDisk ρ
    have hφ' : IsTest (halfDisk (c' * G.r)) φ :=
      ⟨hφ.smooth, hφ.compact, hφ.support.trans fun ζ h => ⟨h.1.trans_le hρρ, h.2⟩⟩
    have ib : ∀ v, Integrable fun ζ => (pd v φ ζ : ℂ) * b ζ := fun v =>
      have t := isTest_pd hφ v
      integrable_mul_of_bound (S := univ) hfield.meas (hfield.bound.mono fun ζ h _ => h) t.smooth.continuous t.compact
        (subset_univ _)
    have hc2 := weak_re (b := b) hS hφ hcont.continuousOn
      (hcweak _ ⟨(isTest_pd hφ 1).smooth, (isTest_pd hφ 1).compact, subset_univ _⟩)
      (hcweak _ ⟨(isTest_pd hφ _).smooth, (isTest_pd hφ _).compact, subset_univ _⟩) (ib 1) (ib Complex.I)
    have same : ∫ ζ, dotC (b ζ) (gradC φ ζ) = ∫ ζ, dotC (G.chartField y ζ) (gradC φ ζ) := by
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ζ ∈ halfDisk ρ
      · have : b ζ = G.chartField y ζ := by
          simp only [hb, Agg.reflected, if_pos (show ‖ζ‖ < ρ from hζ.1), if_pos (show 0 < ζ.im from hζ.2)]
        simp only [this]
      · have hψ0 : fderiv ℝ φ ζ = 0 := fderiv_of_notMem_tsupport ℝ fun h => hζ (hφ.support h)
        have : gradC φ ζ = 0 := by
          rw [gradC_eq]
          apply Complex.ext <;> simp [pd, hψ0]
        simp only [this, dotC, mul_zero, Complex.zero_re]
    have hh := integral_re_holomorphic_lapC hS (hΦ₁.mono hsub') hφ
    have i1 := integrable_mul_lapC hS hφ cw
    have i2 := integrable_mul_lapC hS hφ cc.continuousOn
    have i3 := integrable_mul_lapC hS hφ cΦ
    have i12 : Integrable fun ζ => G.w y ζ.re ζ.im * lapC φ ζ - (cauchy b ζ).re * lapC φ ζ := i1.sub i2
    have e : ∫ ζ, H ζ * lapC φ ζ = (∫ ζ : ℂ, G.w y ζ.re ζ.im * lapC φ ζ) - (∫ ζ, (cauchy b ζ).re * lapC φ ζ)
        - ∫ ζ, (Φ₁ ζ).re * lapC φ ζ := by
      rw [← integral_sub i1 i2, ← integral_sub i12 i3]
      exact integral_congr_ae (Eventually.of_forall fun ζ => by simp only [hH]; ring)
    rw [e, hweak φ hφ', hc2, hh, same, sub_self, sub_zero]
  obtain ⟨Φ₂, hΦ₂, hΦ₂e, hΦ₂t, hΦ₂b⟩ := odd K₂ ρ H hρ0 hHc hHb hHt hHw
  refine ⟨hfieldC, Φ₁, Φ₂, hΦ₁, fun ζ hζ => ?_, hΦ₂, hΦ₂t, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨a, e⟩ := hΦ₁b ζ hζ
    refine ⟨a.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), e.trans ?_⟩
    refine div_le_div_of_nonneg_right ?_ hζ.le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · obtain ⟨a, e⟩ := hΦ₂b ζ hζ
    have e1 : CO * K₂ / ρ = E / c := by
      rw [hK₂, hρ, hE]; field_simp
    have e2 : CO * K₂ / ρ ^ 2 = E / c ^ 2 / G.r := by
      rw [hK₂, hρ, hE]; field_simp
    refine ⟨a.trans ?_, e.trans ?_⟩
    · rw [e1]; linarith
    · rw [e2]
      exact div_le_div_of_nonneg_right (by linarith) hr.le
  · have := hΦ₂e ζ hζ
    simp only [hH] at this
    simp only [Complex.add_re]
    linarith

end AlignedRotor

