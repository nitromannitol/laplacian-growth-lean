import LaplacianGrowth.Rotor.Aligned.PlaneDefs
import Mathlib

/-!
# Weyl's lemma in a disk, the Poisson extension to a half plane, and odd reflection
-/

namespace AlignedRotor

namespace Reflection

open Set MeasureTheory Filter Topology Metric InnerProductSpace
open scoped Convolution Real ComplexConjugate Laplacian

/-! ## Second derivatives -/

theorem laplacian_eq_lapC (f : ℂ → ℝ) (z : ℂ) : Δ f z = lapC f z := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp [lapC, iteratedFDeriv_two_apply]

theorem contDiff_dir {f : ℂ → ℝ} {n m : WithTop ℕ∞} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) (v : ℂ) :
    ContDiff ℝ m fun z => fderiv ℝ f z v :=
  (hf.fderiv_right h).clm_apply contDiff_const

theorem fderiv_fderiv_apply {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z v w : ℂ) :
    fderiv ℝ (fderiv ℝ f) z w v = fderiv ℝ (fun y => fderiv ℝ f y v) z w := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

theorem lapC_eq_dir {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    lapC f z = fderiv ℝ (fun y => fderiv ℝ f y 1) z 1
      + fderiv ℝ (fun y => fderiv ℝ f y Complex.I) z Complex.I := by
  rw [lapC, fderiv_fderiv_apply hf, fderiv_fderiv_apply hf]

theorem continuous_lapC {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (lapC f) := by
  have h : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  exact ((h.clm_apply continuous_const).clm_apply continuous_const).add
    ((h.clm_apply continuous_const).clm_apply continuous_const)

theorem lapC_of_notMem_tsupport {f : ℂ → ℝ} {z : ℂ} (h : z ∉ tsupport f) : lapC f z = 0 := by
  have h2 : fderiv ℝ (fderiv ℝ f) z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hz => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ hz))
  simp [lapC, h2]

/-! ## Weyl's lemma -/

theorem fderiv_conv {η g : ℂ → ℝ} (hc : HasCompactSupport η) (h1 : ContDiff ℝ 1 η) (hg : Integrable g)
    (w v : ℂ) : fderiv ℝ (fun x => ∫ y, η (x - y) * g y) w v = ∫ y, fderiv ℝ η (w - y) v * g y := by
  set L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) with hL
  have he : (fun x => ∫ y, η (x - y) * g y) = (η ⋆[L, volume] g) := by
    funext x
    rw [convolution_eq_swap]
    rfl
  rw [he, (hc.hasFDerivAt_convolution_left L h1 hg.locallyIntegrable w).fderiv, convolution_eq_swap]
  have hex : Integrable fun t => (L.precompL ℂ) (fderiv ℝ η (w - t)) (g t) :=
    ((hc.fderiv ℝ).convolutionExists_left (L.precompL ℂ) (h1.continuous_fderiv one_ne_zero)
      hg.locallyIntegrable w).integrable_swap
  rw [ContinuousLinearMap.integral_apply hex]
  rfl

theorem integrable_kernel {η g : ℂ → ℝ} (hc : HasCompactSupport η) (h0 : Continuous η) (hg : Integrable g)
    (w : ℂ) : Integrable fun y => η (w - y) * g y := by
  obtain ⟨C, hC⟩ := h0.bounded_above_of_compact_support hc
  exact hg.bdd_mul (h0.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => hC (w - y))

theorem lapC_conv {η g : ℂ → ℝ} (hc : HasCompactSupport η) (h2 : ContDiff ℝ (⊤ : ℕ∞) η) (hg : Integrable g)
    (w : ℂ) : lapC (fun x => ∫ y, η (x - y) * g y) w = ∫ y, lapC η (w - y) * g y := by
  have hη2 : ContDiff ℝ 2 η := h2.of_le (WithTop.coe_le_coe.2 le_top)
  have hdir : ∀ v : ℂ, HasCompactSupport (fun a => fderiv ℝ η a v) ∧ ContDiff ℝ 2 fun a => fderiv ℝ η a v :=
    fun v => ⟨hc.fderiv_apply ℝ v, contDiff_dir (h2.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 3 η)
      (by norm_num) v⟩
  have hsm : ContDiff ℝ 2 fun x => ∫ y, η (x - y) * g y := by
    have he : (fun x => ∫ y, η (x - y) * g y) = (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
      funext x
      rw [convolution_eq_swap]
      rfl
    rw [he]
    exact hc.contDiff_convolution_left _ hη2 hg.locallyIntegrable
  have hD : ∀ v : ℂ, fderiv ℝ (fun x => fderiv ℝ (fun x => ∫ y, η (x - y) * g y) x v) w v
      = ∫ y, fderiv ℝ (fun a => fderiv ℝ η a v) (w - y) v * g y := by
    intro v
    have e : (fun x => fderiv ℝ (fun x => ∫ y, η (x - y) * g y) x v)
        = fun x => ∫ y, fderiv ℝ η (x - y) v * g y := by
      funext x
      exact fderiv_conv hc (hη2.of_le (by norm_num)) hg x v
    rw [e]
    exact fderiv_conv (η := fun a => fderiv ℝ η a v) (hdir v).1 ((hdir v).2.of_le (by norm_num)) hg w v
  have hint : ∀ v : ℂ, Integrable fun y => fderiv ℝ (fun a => fderiv ℝ η a v) (w - y) v * g y := by
    intro v
    exact integrable_kernel ((hdir v).1.fderiv_apply ℝ v)
      (contDiff_dir (hdir v).2 (m := 1) (by norm_num) v).continuous hg w
  rw [lapC_eq_dir hsm, hD, hD, ← integral_add (hint 1) (hint Complex.I)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [lapC_eq_dir hη2]
  ring

theorem lapC_reflect {η : ℂ → ℝ} (h : ContDiff ℝ 2 η) (w y : ℂ) :
    lapC (fun y => η (w - y)) y = lapC η (w - y) := by
  have hd : ∀ (φ : ℂ → ℝ), Differentiable ℝ φ → ∀ y v : ℂ,
      fderiv ℝ (fun y => φ (w - y)) y v = -fderiv ℝ φ (w - y) v := by
    intro φ hφ y v
    have := ((hφ (w - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub w)).fderiv
    rw [show (fun y => φ (w - y)) = φ ∘ HSub.hSub w from rfl, this]
    simp
  have h' : ContDiff ℝ 2 fun y => η (w - y) := h.comp (contDiff_const.sub contDiff_id)
  have hv : ∀ v : ℂ, fderiv ℝ (fun y => fderiv ℝ (fun y => η (w - y)) y v) y v
      = fderiv ℝ (fun a => fderiv ℝ η a v) (w - y) v := by
    intro v
    have hdv : Differentiable ℝ fun a => fderiv ℝ η a v :=
      (contDiff_dir h (m := 1) (by norm_num) v).differentiable one_ne_zero
    have e : (fun y => fderiv ℝ (fun y => η (w - y)) y v) = -fun y => (fun a => fderiv ℝ η a v) (w - y) := by
      funext y
      exact hd η (h.differentiable two_ne_zero) y v
    rw [e, fderiv_neg, neg_apply, hd _ hdv, neg_neg]
  rw [lapC_eq_dir h', lapC_eq_dir h, hv, hv]

/-- The average of the Herglotz kernel against a continuous function on a circle is analytic at the centre. -/
lemma analyticAt_circleAverage_herglotz {x : ℂ} {r : ℝ} {f : ℂ → ℝ} (hr0 : 0 < r)
    (hfS : ContinuousOn f (sphere x r)) :
    AnalyticAt ℂ (fun w => Real.circleAverage (fun ζ => herglotzRieszKernel x w ζ * (f ζ : ℂ)) x r) x := by
  set H : ℂ → ℂ := fun w => Real.circleAverage (fun ζ => herglotzRieszKernel x w ζ * (f ζ : ℂ)) x r with hH
  have hfC : ContinuousOn (fun ζ => (f ζ : ℂ)) (sphere x r) := Complex.continuous_ofReal.comp_continuousOn hfS
  have hne : ∀ w ∈ ball x r, ∀ ζ ∈ sphere x r, ζ - w ≠ 0 := by
    intro w hwx ζ hζ h
    rw [sub_eq_zero.1 h, mem_sphere] at hζ
    exact (mem_ball.1 hwx).ne hζ
  set rr : NNReal := ⟨r, hr0.le⟩ with hrr
  have hci : CircleIntegrable (fun ζ => (f ζ : ℂ)) x r := hfC.circleIntegrable hr0.le
  set G : ℂ → ℂ := fun w => (2 * π * Complex.I : ℂ)⁻¹ • ∮ ζ in C(x, r), (ζ - w)⁻¹ • (f ζ : ℂ) with hG
  have hGa : AnalyticAt ℂ G x :=
    (hasFPowerSeriesOn_cauchy_integral (R := rr) hci (by exact_mod_cast hr0)).analyticAt
  have he : H =ᶠ[𝓝 x] fun w => 2 * G w - Real.circleAverage (fun ζ => (f ζ : ℂ)) x r := by
    filter_upwards [ball_mem_nhds x hr0] with w hwx
    have h1 : ContinuousOn (fun ζ => (ζ - x) * (ζ - w)⁻¹ * (f ζ : ℂ)) (sphere x r) :=
      ((continuousOn_id.sub continuousOn_const).mul
        ((continuousOn_id.sub continuousOn_const).inv₀ (hne w hwx))).mul hfC
    have h2 : Real.circleAverage (fun ζ => (ζ - x) * (ζ - w)⁻¹ * (f ζ : ℂ)) x r = G w := by
      rw [Real.circleAverage_eq_circleIntegral hr0.ne', hG]
      simp only
      refine congrArg _ (circleIntegral.integral_congr hr0.le fun ζ hζ => ?_)
      have : ζ - x ≠ 0 := sub_ne_zero.2 (ne_of_mem_sphere hζ hr0.ne')
      simp only [smul_eq_mul]
      field_simp
    have h3 : H w = Real.circleAverage (fun ζ => (2 : ℂ) • ((ζ - x) * (ζ - w)⁻¹ * (f ζ : ℂ)) - (f ζ : ℂ)) x r := by
      refine Real.circleAverage_congr_sphere fun ζ hζ => ?_
      rw [abs_of_pos hr0] at hζ
      have h4 := hne w hwx ζ hζ
      have h5 : ζ - x - (w - x) = ζ - w := by ring
      simp only [herglotzRieszKernel_def, h5, smul_eq_mul]
      field_simp
      ring
    have h6 : CircleIntegrable (fun ζ => (2 : ℂ) • ((ζ - x) * (ζ - w)⁻¹ * (f ζ : ℂ))) x r :=
      ContinuousOn.circleIntegrable hr0.le (h1.const_smul (2 : ℂ))
    rw [h3, Real.circleAverage_fun_sub h6 hci,
      Real.circleAverage_fun_smul, h2, smul_eq_mul]
  exact ((analyticAt_const.mul hGa).sub analyticAt_const).congr he.symm

/-- A continuous weakly harmonic function is harmonic near each point. -/
theorem harmonicAt_of_weak {z : ℂ} {R : ℝ} {f : ℂ → ℝ} (hf : ContinuousOn f (ball z R))
    (hw : ∀ φ, IsTest (ball z R) φ → ∫ ζ, f ζ * lapC φ ζ = 0) {x : ℂ} (hx : x ∈ ball z R) :
    HarmonicAt f x := by
  set d : ℝ := (R - dist x z) / 4 with hd
  have hd0 : 0 < d := by
    have := mem_ball.1 hx
    rw [hd]
    linarith
  have hsub : closedBall x (3 * d) ⊆ ball z R := fun y hy => by
    rw [mem_ball]
    have h1 := mem_closedBall.1 hy
    have h2 := mem_ball.1 hx
    have h3 := dist_triangle y x z
    rw [hd] at h1
    linarith
  set g : ℂ → ℝ := (closedBall x (3 * d)).indicator f with hg
  have hfK : ContinuousOn f (closedBall x (3 * d)) := hf.mono hsub
  have hgi : Integrable g :=
    (integrable_indicator_iff measurableSet_closedBall).2 (hfK.integrableOn_compact (isCompact_closedBall _ _))
  have hr : ∀ n : ℕ, 0 < d / (n + 1) := fun n => by positivity
  let b : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨d / (n + 1) / 2, d / (n + 1), half_pos (hr n), half_lt_self (hr n)⟩
  set u : ℕ → ℂ → ℝ := fun n x => ∫ y, (b n).normed volume (x - y) * g y with hu
  have hrle : ∀ n : ℕ, (b n).rOut ≤ d := fun n => by
    show d / (n + 1) ≤ d
    exact div_le_self hd0.le (by have := n.cast_nonneg (α := ℝ); linarith)
  have hconv : ∀ n, u n = ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
    intro n
    funext y
    rw [convolution_eq_swap]
    rfl
  -- each mollification is harmonic near the closed disk of radius `d/2`
  have hharm : ∀ n, HarmonicOnNhd (u n) (ball x d) := by
    intro n w hwx
    have hsm : ContDiff ℝ 2 (u n) := by
      rw [hconv n]
      exact (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed
        hgi.locallyIntegrable
    refine ⟨hsm.contDiffAt, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hwx] with v hv
    rw [laplacian_eq_lapC, Pi.zero_apply]
    set η := (b n).normed volume with hη
    have hηs : ContDiff ℝ (⊤ : ℕ∞) η := (b n).contDiff_normed
    have hsupp : tsupport (fun y => η (v - y)) ⊆ closedBall v (b n).rOut := by
      refine closure_minimal (fun y hy => ?_) isClosed_closedBall
      have h1 : v - y ∈ tsupport η := subset_tsupport _ hy
      rw [hη, (b n).tsupport_normed_eq, mem_closedBall, dist_zero_right] at h1
      rwa [mem_closedBall, dist_comm, dist_eq_norm]
    have hsmall : closedBall v (b n).rOut ⊆ closedBall x (3 * d) := by
      refine closedBall_subset_closedBall' ?_
      have := mem_ball.1 hv
      have := hrle n
      linarith
    have htest : IsTest (ball z R) fun y => η (v - y) :=
      ⟨hηs.comp (contDiff_const.sub contDiff_id),
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v (b n).rOut)
          ((subset_tsupport _).trans hsupp), hsupp.trans (hsmall.trans hsub)⟩
    rw [hu]
    simp only
    rw [lapC_conv (b n).hasCompactSupport_normed hηs hgi, ← hw _ htest]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hl : lapC η (v - y) = lapC (fun y => η (v - y)) y :=
      (lapC_reflect (hηs.of_le (WithTop.coe_le_coe.2 le_top)) v y).symm
    show lapC η (v - y) * g y = f y * lapC (fun y => η (v - y)) y
    rw [hl]
    by_cases hy : y ∈ closedBall x (3 * d)
    · rw [hg, indicator_of_mem hy, mul_comm]
    · rw [lapC_of_notMem_tsupport fun h => hy (hsmall (hsupp h))]
      simp
  -- and they converge uniformly to `f`
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ w ∈ closedBall x (d / 2), |u n w - f w| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff_le.1
      ((isCompact_closedBall x (3 * d)).uniformContinuousOn_of_continuous hfK) ε hε
    have hlim : Tendsto (fun n : ℕ => d / (n + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using this.const_mul d
    filter_upwards [hlim.eventually (Iic_mem_nhds hδ)] with n hn w hwx
    have hmem : ∀ y ∈ ball w (b n).rOut, y ∈ closedBall x (3 * d) := by
      intro y hy
      rw [mem_closedBall]
      have h1 := mem_ball.1 hy
      have h2 := mem_closedBall.1 hwx
      have h3 := dist_triangle y w x
      have := hrle n
      linarith
    have hwK : w ∈ closedBall x (3 * d) := closedBall_subset_closedBall (by linarith) hwx
    have hgw : g w = f w := indicator_of_mem hwK f
    have := (b n).dist_normed_convolution_le (μ := volume) (g := g) (x₀ := w) (ε := ε)
      hgi.aestronglyMeasurable fun y hy => by
        rw [hgw, hg, indicator_of_mem (hmem y hy)]
        refine huc y (hmem y hy) w hwK ?_
        exact (mem_ball.1 hy).le.trans hn
    rw [← hconv n, hgw, Real.dist_eq] at this
    exact this
  -- the Poisson formula passes to the limit
  set r : ℝ := d / 2 with hrd
  have hr0 : 0 < r := by positivity
  have hsph : sphere x r ⊆ closedBall x (3 * d) :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (by rw [hrd]; linarith))
  have hfS : ContinuousOn f (sphere x r) := hfK.mono hsph
  have hcl : closedBall x r ⊆ ball x d := closedBall_subset_ball (by rw [hrd]; linarith)
  have hpoisson : ∀ w ∈ ball x r,
      f w = Real.circleAverage ((Complex.re ∘ herglotzRieszKernel x w) • f) x r := by
    intro w hwx
    have hKc : ContinuousOn (Complex.re ∘ herglotzRieszKernel x w) (sphere x r) := by
      refine Complex.continuous_re.comp_continuousOn ?_
      rw [herglotzRieszKernel_fun_def]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun ζ hζ h => ?_
      have h1 : ζ = w := by linear_combination h
      rw [h1, mem_sphere] at hζ
      exact (mem_ball.1 hwx).ne hζ
    have hun : ∀ n, u n w = Real.circleAverage ((Complex.re ∘ herglotzRieszKernel x w) • u n) x r := by
      intro n
      refine (HarmonicContOnCl.circleAverage_re_herglotzRieszKernel_smul ⟨?_, ?_⟩ hwx).symm
      · exact (hharm n).mono (ball_subset_closedBall.trans hcl)
      · rw [closure_ball x hr0.ne']
        exact fun y hy => ((hharm n) y (hcl hy)).1.continuousAt.continuousWithinAt
    have hlimw : Tendsto (fun n => u n w) atTop (𝓝 (f w)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn
      rw [Real.dist_eq]
      exact (hn w (ball_subset_closedBall hwx)).trans_lt (half_lt_self hε)
    have hlimA : Tendsto (fun n => Real.circleAverage ((Complex.re ∘ herglotzRieszKernel x w) • u n) x r) atTop
        (𝓝 (Real.circleAverage ((Complex.re ∘ herglotzRieszKernel x w) • f) x r)) := by
      obtain ⟨A, hA⟩ := (isCompact_sphere x r).exists_bound_of_continuousOn hKc
      obtain ⟨M, hM⟩ := (isCompact_sphere x r).exists_bound_of_continuousOn hfS
      have hmem : ∀ θ, circleMap x r θ ∈ sphere x r := fun θ => circleMap_mem_sphere x hr0.le θ
      refine Tendsto.const_smul ?_ _
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A * (M + 1))
        ?_ ?_ intervalIntegrable_const (Eventually.of_forall fun θ _ => ?_)
      · refine Eventually.of_forall fun n => Continuous.aestronglyMeasurable ?_
        refine Continuous.smul (hKc.comp_continuous (continuous_circleMap x r) hmem) ?_
        refine continuous_iff_continuousAt.2 fun θ => ?_
        exact ((hharm n) _ (hcl (sphere_subset_closedBall (hmem θ)))).1.continuousAt.comp
          (continuous_circleMap x r).continuousAt
      · filter_upwards [hunif 1 one_pos] with n hn
        refine Eventually.of_forall fun θ _ => ?_
        have h1 := hn _ (sphere_subset_closedBall (hmem θ))
        have h2 := hM _ (hmem θ)
        have h3 := hA _ (hmem θ)
        rw [Real.norm_eq_abs] at h2
        rw [Pi.smul_apply', norm_smul]
        refine mul_le_mul h3 ?_ (norm_nonneg _) ((norm_nonneg _).trans h3)
        rw [Real.norm_eq_abs]
        have := abs_sub_abs_le_abs_sub (u n (circleMap x r θ)) (f (circleMap x r θ))
        linarith
      · simp only [Pi.smul_apply']
        refine Tendsto.const_smul ?_ _
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hunif (ε / 2) (half_pos hε)] with n hn
        rw [Real.dist_eq]
        exact (hn _ (sphere_subset_closedBall (hmem θ))).trans_lt (half_lt_self hε)
    exact tendsto_nhds_unique hlimw (hlimA.congr fun n => (hun n).symm)
  -- the integral of the kernel is holomorphic
  set H : ℂ → ℂ := fun w => Real.circleAverage (fun ζ => herglotzRieszKernel x w ζ * (f ζ : ℂ)) x r with hH
  have hfC : ContinuousOn (fun ζ => (f ζ : ℂ)) (sphere x r) := Complex.continuous_ofReal.comp_continuousOn hfS
  have hne : ∀ w ∈ ball x r, ∀ ζ ∈ sphere x r, ζ - w ≠ 0 := by
    intro w hwx ζ hζ h
    rw [sub_eq_zero.1 h, mem_sphere] at hζ
    exact (mem_ball.1 hwx).ne hζ
  have hKC : ∀ w ∈ ball x r, ContinuousOn (fun ζ => herglotzRieszKernel x w ζ * (f ζ : ℂ)) (sphere x r) := by
    intro w hwx
    refine ContinuousOn.mul ?_ hfC
    rw [herglotzRieszKernel_fun_def]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun ζ hζ h => hne w hwx ζ hζ ?_
    linear_combination h
  have hre : ∀ w ∈ ball x r, f w = (H w).re := by
    intro w hwx
    rw [hpoisson w hwx, hH]
    simp only
    have hci : CircleIntegrable (fun ζ => herglotzRieszKernel x w ζ * (f ζ : ℂ)) x r :=
      (hKC w hwx).circleIntegrable hr0.le
    have := Complex.reCLM.circleAverage_comp_comm hci
    rw [Complex.reCLM_apply] at this
    rw [← this]
    refine Real.circleAverage_congr_sphere fun ζ _ => ?_
    simp [Complex.mul_re]
  have hHd : AnalyticAt ℂ H x := analyticAt_circleAverage_herglotz hr0 hfS
  refine (harmonicAt_congr_nhds ?_).1 hHd.harmonicAt_re
  filter_upwards [ball_mem_nhds x hr0] with w hwx
  exact (hre w hwx).symm

end Reflection

open Set MeasureTheory Filter Topology Metric InnerProductSpace
open scoped Real

theorem weakHarmonic_holds : WeakHarmonic := by
  intro z R f hf hw
  obtain ⟨F, hF, he⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := f) (z := z) (R := R) fun x hx => Reflection.harmonicAt_of_weak hf hw hx
  exact ⟨F, hF.differentiableOn, fun ζ hζ => (he hζ).symm⟩

/-! ## The Poisson extension -/

namespace Reflection

theorem integral_poisson_comp (φ : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ t, φ t * (h / ((t - a) ^ 2 + h ^ 2)) = ∫ s, φ (a + h * s) * (1 + s ^ 2)⁻¹ := by
  set F : ℝ → ℝ := fun t => φ t * (h / ((t - a) ^ 2 + h ^ 2)) with hF
  have h1 : ∫ s, F (a + h * s) = h⁻¹ * ∫ t, F t := by
    have h2 := Measure.integral_comp_mul_left (fun y => F (a + y)) h
    rw [h2, integral_add_left_eq_self F a, abs_of_pos (inv_pos.2 hh), smul_eq_mul]
  have h3 : ∀ s, F (a + h * s) = h⁻¹ * (φ (a + h * s) * (1 + s ^ 2)⁻¹) := by
    intro s
    have h4 : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
    simp only [hF, add_sub_cancel_left]
    field_simp
    ring
  simp_rw [h3] at h1
  rw [integral_const_mul] at h1
  exact (mul_left_cancel₀ (inv_ne_zero hh.ne') h1).symm

theorem normSq_ofReal_sub (t : ℝ) (ζ : ℂ) : Complex.normSq ((t : ℂ) - ζ) = (t - ζ.re) ^ 2 + ζ.im ^ 2 := by
  simp [Complex.normSq_apply]
  ring

theorem ofReal_sub_ne_zero {ζ : ℂ} (h : 0 < ζ.im) (t : ℝ) : (t : ℂ) - ζ ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp at this
  linarith

theorem integrable_div_pow {q : ℝ → ℝ} (hq : Continuous q) (hc : HasCompactSupport q) {ζ : ℂ} (h : 0 < ζ.im)
    (n : ℕ) : Integrable fun t : ℝ => (q t : ℂ) / ((t : ℂ) - ζ) ^ n := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (Complex.continuous_ofReal.comp hq).div (by fun_prop) fun t => pow_ne_zero _ (ofReal_sub_ne_zero h t)
  · refine hc.mono fun t ht => ?_
    rw [Function.mem_support] at ht ⊢
    intro h0
    exact ht (by simp [h0])

theorem hasDerivAt_poisson {q : ℝ → ℝ} (hq : Continuous q) (hc : HasCompactSupport q) {ζ : ℂ} (h : 0 < ζ.im) :
    HasDerivAt (fun ζ => ∫ t : ℝ, (q t : ℂ) / ((t : ℂ) - ζ)) (∫ t : ℝ, (q t : ℂ) / ((t : ℂ) - ζ) ^ 2) ζ := by
  set c : ℝ := ζ.im / 2 with hcd
  have hc0 : 0 < c := by positivity
  have hball : ∀ w ∈ ball ζ c, c ≤ w.im := by
    intro w hw
    have h1 : |(w - ζ).im| ≤ ‖w - ζ‖ := Complex.abs_im_le_norm _
    rw [mem_ball, dist_eq_norm] at hw
    rw [Complex.sub_im] at h1
    have := (abs_le.1 (h1.trans hw.le)).1
    linarith
  have hint : ∀ w : ℂ, 0 < w.im → Integrable fun t : ℝ => (q t : ℂ) / ((t : ℂ) - w) := fun w hw => by
    simpa using integrable_div_pow hq hc hw 1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball ζ c)
    (F := fun w (t : ℝ) => (q t : ℂ) / ((t : ℂ) - w)) (F' := fun w (t : ℝ) => (q t : ℂ) / ((t : ℂ) - w) ^ 2)
    (bound := fun t => |q t| / c ^ 2) (ball_mem_nhds ζ hc0) ?_ (hint ζ h)
    (integrable_div_pow hq hc h 2).aestronglyMeasurable (Eventually.of_forall fun t w hw => ?_) ?_
    (Eventually.of_forall fun t w hw => ?_)).2
  · filter_upwards [ball_mem_nhds ζ hc0] with w hw
    exact (hint w (hc0.trans_le (hball w hw))).aestronglyMeasurable
  · have h1 : c ≤ ‖(t : ℂ) - w‖ := by
      have h2 := Complex.abs_im_le_norm ((t : ℂ) - w)
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h2
      exact (hball w hw).trans ((le_abs_self _).trans h2)
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  · exact (hq.abs.integrable_of_hasCompactSupport (hc.comp_left abs_zero)).div_const _
  · have h1 := ((hasDerivAt_id w).const_sub (t : ℂ)).inv (ofReal_sub_ne_zero (hc0.trans_le (hball w hw)) t)
    simp only [id, neg_neg] at h1
    simpa [div_eq_mul_inv] using h1.const_mul (q t : ℂ)

end Reflection

theorem poissonHalfPlane_holds : PoissonHalfPlane := by
  refine ⟨1, one_pos, fun K q hq hc hK => ?_⟩
  set Φ : ℂ → ℂ := fun ζ => ((π : ℂ) * Complex.I)⁻¹ * ∫ t : ℝ, (q t : ℂ) / ((t : ℂ) - ζ) with hΦ
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hD : ∀ ζ : ℂ, 0 < ζ.im → HasDerivAt Φ (((π : ℂ) * Complex.I)⁻¹ * ∫ t : ℝ, (q t : ℂ) / ((t : ℂ) - ζ) ^ 2) ζ :=
    fun ζ h => (Reflection.hasDerivAt_poisson hq hc h).const_mul _
  have hre : ∀ ζ : ℂ, 0 < ζ.im → (Φ ζ).re = π⁻¹ * ∫ s, q (ζ.re + ζ.im * s) * (1 + s ^ 2)⁻¹ := by
    intro ζ h
    have hi : Integrable fun t : ℝ => (q t : ℂ) / ((t : ℂ) - ζ) := by
      simpa using Reflection.integrable_div_pow hq hc h 1
    have h1 : (Φ ζ).re = π⁻¹ * (∫ t : ℝ, (q t : ℂ) / ((t : ℂ) - ζ)).im := by
      have h2 : ((π : ℂ) * Complex.I)⁻¹ = -((π⁻¹ : ℝ) : ℂ) * Complex.I := by
        rw [mul_inv, Complex.inv_I, Complex.ofReal_inv]
        ring
      simp only [hΦ, h2, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have h3 : (∫ t : ℝ, (q t : ℂ) / ((t : ℂ) - ζ)).im = ∫ t, q t * (ζ.im / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) := by
      rw [← RCLike.im_to_complex, ← integral_im hi]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [RCLike.im_to_complex, div_eq_mul_inv, Complex.im_ofReal_mul, Complex.inv_im,
        Reflection.normSq_ofReal_sub, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
    rw [h1, h3, Reflection.integral_poisson_comp q ζ.re h]
  have hdom : ∀ a h : ℝ, ∀ s : ℝ, ‖q (a + h * s) * (1 + s ^ 2)⁻¹‖ ≤ K * (1 + s ^ 2)⁻¹ := by
    intro a h s
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := (1 + s ^ 2)⁻¹) (by positivity)]
    exact mul_le_mul_of_nonneg_right (hK _) (by positivity)
  have hbi : Integrable fun s : ℝ => K * (1 + s ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul K
  refine ⟨Φ, fun ζ h => (hD ζ h).differentiableAt.differentiableWithinAt, fun ζ h => ⟨?_, ?_⟩, fun t => ?_⟩
  · rw [hre ζ h, abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos), inv_mul_le_iff₀ Real.pi_pos, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hbi (Eventually.of_forall (hdom _ _))).trans_eq ?_
    rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]
  · have h1 : ‖∫ t : ℝ, (q t : ℂ) / ((t : ℂ) - ζ) ^ 2‖ ≤ K * π / ζ.im := by
      have hb : ∀ t : ℝ, ‖(q t : ℂ) / ((t : ℂ) - ζ) ^ 2‖
          ≤ K / ζ.im * (ζ.im / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) := by
        intro t
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.sq_norm,
          Reflection.normSq_ofReal_sub]
        have h2 : K / ζ.im * (ζ.im / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) = K / ((t - ζ.re) ^ 2 + ζ.im ^ 2) := by
          field_simp
        rw [h2]
        exact div_le_div_of_nonneg_right (hK t) (by positivity)
      have h3 : Integrable fun t : ℝ => ζ.im / ((t - ζ.re) ^ 2 + ζ.im ^ 2) := by
        have h4 := (integrable_inv_one_add_sq.comp_div h.ne').comp_sub_right ζ.re
        refine (h4.const_mul ζ.im⁻¹).congr (Eventually.of_forall fun t => ?_)
        have h5 : (t - ζ.re) ^ 2 + ζ.im ^ 2 ≠ 0 := by positivity
        have h6 : ζ.im ≠ 0 := h.ne'
        field_simp
        ring
      have h7 : ∫ t : ℝ, ζ.im / ((t - ζ.re) ^ 2 + ζ.im ^ 2) = π := by
        have h8 := Reflection.integral_poisson_comp (fun _ => 1) ζ.re h
        simpa [integral_univ_inv_one_add_sq] using h8
      refine (norm_integral_le_of_norm_le (h3.const_mul _) (Eventually.of_forall hb)).trans_eq ?_
      rw [integral_const_mul, h7]
      ring
    rw [(hD ζ h).deriv, norm_mul, norm_inv, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, inv_mul_le_iff₀ Real.pi_pos]
    exact h1.trans_eq (by ring)
  · have hlim : Tendsto (fun ζ : ℂ => π⁻¹ * ∫ s, q (ζ.re + ζ.im * s) * (1 + s ^ 2)⁻¹)
        (𝓝[{ζ | 0 < ζ.im}] (t : ℂ)) (𝓝 (π⁻¹ * ∫ s, q t * (1 + s ^ 2)⁻¹)) := by
      refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
        (fun s => K * (1 + s ^ 2)⁻¹) (Eventually.of_forall fun ζ => ?_)
        (Eventually.of_forall fun ζ => Eventually.of_forall (hdom _ _)) hbi (Eventually.of_forall fun s => ?_))
      · exact ((hq.comp (by fun_prop)).mul
          ((by fun_prop : Continuous fun s : ℝ => 1 + s ^ 2).inv₀ fun s => by positivity)).aestronglyMeasurable
      · have h1 : Continuous fun ζ : ℂ => q (ζ.re + ζ.im * s) * (1 + s ^ 2)⁻¹ :=
          (hq.comp (by fun_prop)).mul continuous_const
        have h2 := (h1.tendsto (t : ℂ)).mono_left (nhdsWithin_le_nhds (s := {ζ : ℂ | 0 < ζ.im}))
        simpa using h2
    have hval : π⁻¹ * ∫ s, q t * (1 + s ^ 2)⁻¹ = q t := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
      field_simp
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact (hre ζ hζ).symm

/-! ## Odd reflection -/

namespace Reflection

open scoped ComplexConjugate

/-- The odd extension of `f` from the upper half plane. -/
noncomputable def oddExt (f : ℂ → ℝ) (ζ : ℂ) : ℝ :=
  if 0 < ζ.im then f ζ else if ζ.im < 0 then -f (conj ζ) else 0

theorem oddExt_conj (f : ℂ → ℝ) (ζ : ℂ) : oddExt f (conj ζ) = -oddExt f ζ := by
  unfold oddExt
  rcases lt_trichotomy ζ.im 0 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

theorem oddExt_of_pos {f : ℂ → ℝ} {ζ : ℂ} (h : 0 < ζ.im) : oddExt f ζ = f ζ := if_pos h

theorem oddExt_ofReal (f : ℂ → ℝ) (t : ℝ) : oddExt f t = 0 := by simp [oddExt]

theorem halfDisk_isOpen (ρ : ℝ) : IsOpen (halfDisk ρ) :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)

theorem conj_mem_halfDisk {ρ : ℝ} {ζ : ℂ} (h : ‖ζ‖ < ρ) (hi : ζ.im < 0) : conj ζ ∈ halfDisk ρ :=
  ⟨by simpa using h, by simpa using hi⟩

theorem continuousOn_oddExt {ρ : ℝ} {f : ℂ → ℝ} (hf : ContinuousOn f (halfDisk ρ))
    (h0 : ∀ t : ℝ, |t| < ρ → Tendsto f (𝓝[halfDisk ρ] (t : ℂ)) (𝓝 0)) : ContinuousOn (oddExt f) (ball 0 ρ) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  rw [mem_ball_zero_iff] at hz
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : ContinuousAt (fun ζ => -f (conj ζ)) z :=
      ((hf.continuousAt ((halfDisk_isOpen ρ).mem_nhds (conj_mem_halfDisk hz h))).comp
        Complex.continuous_conj.continuousAt).neg
    refine h1.congr ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with ζ hζ
    have hζ' : ζ.im < 0 := hζ
    simp [oddExt, hζ', hζ'.not_gt]
  · have hzt : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h)
    have ht : |z.re| < ρ := (Complex.abs_re_le_norm z).trans_lt hz
    have h1 := h0 z.re ht
    rw [← hzt, Metric.tendsto_nhdsWithin_nhds] at h1
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, h2⟩ := h1 ε hε
    refine ⟨min δ (ρ - ‖z‖), lt_min hδ (sub_pos.2 hz), fun {ζ} hζ => ?_⟩
    have hFz : oddExt f z = 0 := by rw [hzt, oddExt_ofReal]
    have hζn : ‖ζ‖ < ρ := by
      have h3 := hζ.trans_le (min_le_right _ _)
      rw [dist_eq_norm] at h3
      have := norm_le_norm_sub_add ζ z
      linarith
    have hζd := hζ.trans_le (min_le_left _ _)
    rw [hFz]
    rcases lt_trichotomy ζ.im 0 with hi | hi | hi
    · have h3 := h2 (conj_mem_halfDisk hζn hi) (by
        have h4 : conj z = z := Complex.conj_eq_iff_im.2 h
        rw [← h4, Complex.dist_conj_conj]
        exact hζd)
      simpa [oddExt, hi, hi.not_gt] using h3
    · simpa [oddExt, hi] using hε
    · rw [oddExt_of_pos hi]
      exact h2 ⟨hζn, hi⟩ hζd
  · have h1 : ContinuousAt f z := hf.continuousAt ((halfDisk_isOpen ρ).mem_nhds ⟨hz, h⟩)
    refine h1.congr ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with ζ hζ
    exact (oddExt_of_pos hζ).symm

theorem lapC_comp_conj {φ : ℂ → ℝ} (h : ContDiff ℝ 2 φ) (ζ : ℂ) :
    lapC (fun y => φ (conj y)) ζ = lapC φ (conj ζ) := by
  set C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap with hC
  have hC' : ∀ y, C y = conj y := fun y => rfl
  have hd : ∀ (ψ : ℂ → ℝ), Differentiable ℝ ψ → ∀ y v : ℂ,
      fderiv ℝ (fun y => ψ (conj y)) y v = fderiv ℝ ψ (conj y) (conj v) := by
    intro ψ hψ y v
    have := ((hψ (C y)).hasFDerivAt.comp y C.hasFDerivAt).fderiv
    rw [show (fun y => ψ (conj y)) = ψ ∘ C from rfl, this]
    rfl
  have h' : ContDiff ℝ 2 fun y => φ (conj y) := h.comp C.contDiff
  have hv : ∀ v : ℂ, fderiv ℝ (fun y => fderiv ℝ (fun y => φ (conj y)) y v) ζ v
      = fderiv ℝ (fun a => fderiv ℝ φ a (conj v)) (conj ζ) (conj v) := by
    intro v
    have e : (fun y => fderiv ℝ (fun y => φ (conj y)) y v) = fun y => (fun a => fderiv ℝ φ a (conj v)) (conj y) := by
      funext y
      exact hd φ (h.differentiable two_ne_zero) y v
    rw [e, hd _ ((contDiff_dir h (m := 1) (by norm_num) (conj v)).differentiable one_ne_zero)]
  rw [lapC_eq_dir h', lapC_eq_dir h, hv, hv, map_one, Complex.conj_I]
  have hneg : (fun a => fderiv ℝ φ a (-Complex.I)) = -fun a => fderiv ℝ φ a Complex.I := by
    funext a
    simp
  rw [hneg, fderiv_neg, neg_apply, map_neg, neg_neg]

theorem lapC_sub {φ ψ : ℂ → ℝ} (h : ContDiff ℝ 2 φ) (h' : ContDiff ℝ 2 ψ) (ζ : ℂ) :
    lapC (fun y => φ y - ψ y) ζ = lapC φ ζ - lapC ψ ζ := by
  have e : ∀ v : ℂ, (fun y => fderiv ℝ (fun y => φ y - ψ y) y v)
      = fun y => fderiv ℝ φ y v - fderiv ℝ ψ y v := by
    intro v
    funext y
    rw [fderiv_fun_sub (h.differentiable two_ne_zero y) (h'.differentiable two_ne_zero y)]
    rfl
  have hd : ∀ {χ : ℂ → ℝ}, ContDiff ℝ 2 χ → ∀ v : ℂ, DifferentiableAt ℝ (fun y => fderiv ℝ χ y v) ζ :=
    fun hχ v => (contDiff_dir hχ (m := 1) (by norm_num) v).differentiable one_ne_zero ζ
  have hs : ContDiff ℝ 2 fun y => φ y - ψ y := h.sub h'
  rw [lapC_eq_dir hs, lapC_eq_dir h, lapC_eq_dir h', e, e, fderiv_fun_sub (hd h 1) (hd h' 1),
    fderiv_fun_sub (hd h Complex.I) (hd h' Complex.I)]
  simp only [_root_.sub_apply]
  ring

/-- The cut-off in the height. -/
noncomputable def cutS (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

theorem cutS_contDiff {n : ℕ∞} : ContDiff ℝ n cutS :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem deriv_cutS_eq_zero {s : ℝ} (h : s < 1 ∨ 2 < s) : deriv cutS s = 0 ∧ deriv (deriv cutS) s = 0 := by
  have key : ∀ u : ℝ, u < 1 ∨ 2 < u → deriv cutS u = 0 := by
    intro u hu
    rcases hu with hu | hu
    · have e : cutS =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hu] with w hw
        exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hw])
      rw [e.deriv_eq, deriv_const]
    · have e : cutS =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hu] with w hw
        exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hw])
      rw [e.deriv_eq, deriv_const]
  refine ⟨key s h, ?_⟩
  have e : deriv cutS =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    rcases h with h | h
    · filter_upwards [Iio_mem_nhds h] with w hw
      exact key w (Or.inl hw)
    · filter_upwards [Ioi_mem_nhds h] with w hw
      exact key w (Or.inr hw)
  rw [e.deriv_eq, deriv_const]

theorem exists_bound_cutS : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, |deriv cutS s| ≤ A ∧ |deriv (deriv cutS) s| ≤ A := by
  have h2 : ContDiff ℝ 2 cutS := cutS_contDiff
  have h1 : ContDiff ℝ 1 (deriv cutS) := (contDiff_succ_iff_deriv.1 (h2.of_le (by norm_num) : ContDiff ℝ (1 + 1) cutS)).2.2
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn h1.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (h1.continuous_deriv le_rfl).continuousOn
  refine ⟨max (max A B) 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (1 : ℝ) 2
  · exact ⟨(hA s hs).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hB s hs).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · have h : s < 1 ∨ 2 < s := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      exact hs
    obtain ⟨e1, e2⟩ := deriv_cutS_eq_zero h
    simp [e1, e2]

theorem lapC_cut {ψ : ℂ → ℝ} (h : ContDiff ℝ 2 ψ) (ε : ℝ) (ζ : ℂ) :
    lapC (fun y => cutS (y.im / ε) * ψ y) ζ = cutS (ζ.im / ε) * lapC ψ ζ
      + 2 * (deriv cutS (ζ.im / ε) / ε) * fderiv ℝ ψ ζ Complex.I
      + deriv (deriv cutS) (ζ.im / ε) / ε ^ 2 * ψ ζ := by
  have h2 : ContDiff ℝ 2 cutS := cutS_contDiff
  have hS1 : Differentiable ℝ cutS := h2.differentiable two_ne_zero
  have hS2 : Differentiable ℝ (deriv cutS) :=
    (contDiff_succ_iff_deriv.1 (h2.of_le (by norm_num) : ContDiff ℝ (1 + 1) cutS)).2.2.differentiable one_ne_zero
  set L : ℂ →L[ℝ] ℝ := ε⁻¹ • Complex.imCLM with hL
  have hLy : ∀ y : ℂ, L y = y.im / ε := fun y => by
    rw [hL]
    simp [div_eq_inv_mul]
  have hc : ContDiff ℝ 2 fun y : ℂ => cutS (y.im / ε) := by
    have e : (fun y : ℂ => cutS (y.im / ε)) = cutS ∘ L := by
      funext y
      simp [hLy]
    rw [e]
    exact h2.comp L.contDiff
  have hcomp : ∀ (T : ℝ → ℝ), Differentiable ℝ T → ∀ y v : ℂ,
      HasFDerivAt (fun y : ℂ => T (y.im / ε)) (deriv T (y.im / ε) • L) y := by
    intro T hT y _
    have e : (fun y : ℂ => T (y.im / ε)) = T ∘ L := by
      funext y
      simp [hLy]
    rw [e, ← hLy]
    exact (hT (L y)).hasDerivAt.comp_hasFDerivAt y L.hasFDerivAt
  have hd1 : ∀ y v : ℂ, fderiv ℝ (fun y => cutS (y.im / ε) * ψ y) y v
      = cutS (y.im / ε) * fderiv ℝ ψ y v + deriv cutS (y.im / ε) * (v.im / ε) * ψ y := by
    intro y v
    have := ((hcomp cutS hS1 y v).mul (h.differentiable two_ne_zero y).hasFDerivAt).fderiv
    rw [show (fun y => cutS (y.im / ε) * ψ y) = (fun y : ℂ => cutS (y.im / ε)) * ψ from rfl, this]
    simp [hLy]
    ring
  have hv : ∀ v : ℂ, fderiv ℝ (fun y => fderiv ℝ (fun y => cutS (y.im / ε) * ψ y) y v) ζ v
      = cutS (ζ.im / ε) * fderiv ℝ (fun y => fderiv ℝ ψ y v) ζ v
        + 2 * (deriv cutS (ζ.im / ε) * (v.im / ε)) * fderiv ℝ ψ ζ v
        + deriv (deriv cutS) (ζ.im / ε) * (v.im / ε) ^ 2 * ψ ζ := by
    intro v
    have e : (fun y => fderiv ℝ (fun y => cutS (y.im / ε) * ψ y) y v)
        = fun y => cutS (y.im / ε) * fderiv ℝ ψ y v + deriv cutS (y.im / ε) * (v.im / ε) * ψ y := by
      funext y
      exact hd1 y v
    have hA := (hcomp cutS hS1 ζ v).mul
      ((contDiff_dir h (m := 1) (by norm_num) v).differentiable one_ne_zero ζ).hasFDerivAt
    have hB := ((hcomp (deriv cutS) hS2 ζ v).mul_const (v.im / ε)).mul (h.differentiable two_ne_zero ζ).hasFDerivAt
    rw [e, show (fun y => cutS (y.im / ε) * fderiv ℝ ψ y v + deriv cutS (y.im / ε) * (v.im / ε) * ψ y)
        = ((fun y : ℂ => cutS (y.im / ε)) * fun z => fderiv ℝ ψ z v)
          + (fun y : ℂ => deriv cutS (y.im / ε) * (v.im / ε)) * ψ from rfl, (hA.add hB).fderiv]
    simp [hLy]
    ring
  have hp : ContDiff ℝ 2 fun y => cutS (y.im / ε) * ψ y := hc.mul h
  rw [lapC_eq_dir hp, lapC_eq_dir h, hv, hv]
  simp only [Complex.one_im, zero_div, mul_zero, zero_mul, add_zero, Complex.I_im, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  ring

theorem integral_strip (g : ℂ → ℝ) {ε : ℝ} (hε : 0 < ε) (hg : Integrable g) :
    ∫ ζ, g ζ = ∫ p : ℝ × ℝ, ε * g ⟨p.1, ε * p.2⟩ := by
  have hm := Complex.volume_preserving_equiv_real_prod.symm
  have h1 : ∫ ζ, g ζ = ∫ p : ℝ × ℝ, g ⟨p.1, p.2⟩ := by
    rw [← hm.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding]
    rfl
  have hi : Integrable (fun p : ℝ × ℝ => g ⟨p.1, p.2⟩) (volume.prod volume) :=
    (hm.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hg
  have hi2 : Integrable (fun p : ℝ × ℝ => ε * g ⟨p.1, ε * p.2⟩) (volume.prod volume) := by
    refine Integrable.const_mul ?_ ε
    have hmap : Measure.map (Prod.map (id : ℝ → ℝ) fun s : ℝ => ε * s) (volume.prod volume)
        = ENNReal.ofReal |ε⁻¹| • volume.prod volume := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_mul ε), Measure.map_id,
        Real.map_volume_mul_left hε.ne', Measure.prod_smul_right]
    exact (hmap ▸ hi.smul_measure ENNReal.ofReal_ne_top).comp_measurable
      (measurable_id.prodMap (measurable_const_mul ε))
  rw [h1, Measure.volume_eq_prod, integral_prod _ hi, integral_prod _ hi2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  have h2 := Measure.integral_comp_mul_left (fun h => g ⟨t, h⟩) ε
  rw [integral_const_mul, h2, abs_of_pos (inv_pos.2 hε), smul_eq_mul, mul_inv_cancel_left₀ hε.ne']

/-- The difference of a test function and its mirror image grows at most linearly off the real axis. -/
lemma exists_bound_sub_conj {φ : ℂ → ℝ} (hφ2 : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ ζ, |fderiv ℝ (fun ζ => φ ζ - φ (conj ζ)) ζ Complex.I| ≤ 2 * L) ∧
      ∀ t h : ℝ, |φ ⟨t, h⟩ - φ (conj ⟨t, h⟩)| ≤ 2 * L * |h| := by
  set ψ : ℂ → ℝ := fun ζ => φ ζ - φ (conj ζ) with hψ
  obtain ⟨L, hL⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    ((hφ2.of_le (by norm_num) : ContDiff ℝ 1 φ).continuous_fderiv one_ne_zero)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hlip : ∀ a b : ℂ, |φ a - φ b| ≤ L * ‖a - b‖ := by
    intro a b
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (f := φ) (C := L)
      (fun x _ => hφ2.differentiable two_ne_zero x) (fun x _ => hL x) convex_univ (mem_univ b) (mem_univ a)
    simpa using this
  have hψI : ∀ ζ, |fderiv ℝ ψ ζ Complex.I| ≤ 2 * L := by
    intro ζ
    have hlipψ : LipschitzWith (Real.toNNReal (2 * L)) ψ := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
      have h1 := hlip a b
      have h2 := hlip (conj a) (conj b)
      rw [← map_sub, Complex.norm_conj] at h2
      have e : ψ a - ψ b = (φ a - φ b) - (φ (conj a) - φ (conj b)) := by
        simp only [hψ]
        ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      linarith
    have h3 := (fderiv ℝ ψ ζ).le_opNorm Complex.I
    rw [Complex.norm_I, mul_one, Real.norm_eq_abs] at h3
    have h4 := norm_fderiv_le_of_lipschitz ℝ (x₀ := ζ) hlipψ
    rw [Real.coe_toNNReal _ (by positivity)] at h4
    exact h3.trans h4
  have hψh : ∀ t h : ℝ, |ψ ⟨t, h⟩| ≤ 2 * L * |h| := by
    intro t h
    have h1 := hlip ⟨t, h⟩ (conj ⟨t, h⟩)
    have h2 : ‖(⟨t, h⟩ : ℂ) - conj ⟨t, h⟩‖ = 2 * |h| := by
      rw [Complex.sub_conj]
      simp
    rw [h2] at h1
    simp only [hψ]
    linarith
  exact ⟨L, hL0, hψI, hψh⟩

/-- The error term of the cut-off near the diameter tends to zero. -/
lemma tendsto_integral_cut_error {K ρ ρ' A L : ℝ} {f ψ : ℂ → ℝ} (hρ' : ρ' < ρ)
    (hFc : ContinuousOn (oddExt f) (ball 0 ρ)) (hGK : ∀ ζ, |(closedBall (0 : ℂ) ρ').indicator (oddExt f) ζ| ≤ K)
    (hA0 : 0 ≤ A) (hA : ∀ s, |deriv cutS s| ≤ A ∧ |deriv (deriv cutS) s| ≤ A) (hL0 : 0 ≤ L)
    (hψI : ∀ ζ, |fderiv ℝ ψ ζ Complex.I| ≤ 2 * L) (hψh : ∀ t h : ℝ, |ψ ⟨t, h⟩| ≤ 2 * L * |h|)
    (hEi : ∀ ε : ℝ, Integrable fun ζ => (closedBall (0 : ℂ) ρ').indicator (oddExt f) ζ *
      (2 * (deriv cutS (ζ.im / ε) / ε) * fderiv ℝ ψ ζ Complex.I + deriv (deriv cutS) (ζ.im / ε) / ε ^ 2 * ψ ζ)) :
    Tendsto (fun ε : ℝ => ∫ ζ, (closedBall (0 : ℂ) ρ').indicator (oddExt f) ζ *
      (2 * (deriv cutS (ζ.im / ε) / ε) * fderiv ℝ ψ ζ Complex.I + deriv (deriv cutS) (ζ.im / ε) / ε ^ 2 * ψ ζ))
      (𝓝[>] 0) (𝓝 0) := by
  set G : ℂ → ℝ := (closedBall (0 : ℂ) ρ').indicator (oddExt f) with hG
  set E : ℝ → ℂ → ℝ := fun ε ζ => G ζ * (2 * (deriv cutS (ζ.im / ε) / ε) * fderiv ℝ ψ ζ Complex.I
    + deriv (deriv cutS) (ζ.im / ε) / ε ^ 2 * ψ ζ) with hE
  change ∀ ε : ℝ, Integrable (E ε) at hEi
  change Tendsto (fun ε : ℝ => ∫ ζ, E ε ζ) (𝓝[>] 0) (𝓝 0)
  set box : Set (ℝ × ℝ) := Icc (-ρ') ρ' ×ˢ Icc 1 2 with hbox
  have key : ∀ ε : ℝ, 0 < ε → ∀ p : ℝ × ℝ, ‖ε * E ε ⟨p.1, ε * p.2⟩‖
      ≤ box.indicator (fun _ => |G ⟨p.1, ε * p.2⟩| * (8 * A * L)) p := by
    intro ε hε p
    have him : (⟨p.1, ε * p.2⟩ : ℂ).im / ε = p.2 := by
      show ε * p.2 / ε = p.2
      field_simp
    by_cases h2 : p.2 < 1 ∨ 2 < p.2
    · obtain ⟨e1, e2⟩ := deriv_cutS_eq_zero h2
      have : E ε ⟨p.1, ε * p.2⟩ = 0 := by
        simp only [hE, him, e1, e2]
        simp
      rw [this, mul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
    by_cases h1 : p.1 ∈ Icc (-ρ') ρ'
    swap
    · have : G ⟨p.1, ε * p.2⟩ = 0 := by
        rw [hG, indicator_of_notMem]
        intro h
        refine h1 (abs_le.1 ?_)
        exact (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 h)
      have : E ε ⟨p.1, ε * p.2⟩ = 0 := by simp only [hE, this, zero_mul]
      rw [this, mul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
    rw [not_or, not_lt, not_lt] at h2
    rw [indicator_of_mem (show p ∈ box from ⟨h1, h2⟩)]
    have e : ε * E ε ⟨p.1, ε * p.2⟩ = G ⟨p.1, ε * p.2⟩ * (2 * deriv cutS p.2 * fderiv ℝ ψ ⟨p.1, ε * p.2⟩ Complex.I
        + deriv (deriv cutS) p.2 * (ψ ⟨p.1, ε * p.2⟩ / ε)) := by
      simp only [hE, him]
      field_simp
    rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h3 : |ψ ⟨p.1, ε * p.2⟩ / ε| ≤ 4 * L := by
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
      refine (hψh _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg hε.le (zero_le_one.trans h2.1))]
      have := mul_le_mul_of_nonneg_left h2.2 (mul_nonneg hL0 hε.le)
      linarith
    have h4 : |2 * deriv cutS p.2 * fderiv ℝ ψ ⟨p.1, ε * p.2⟩ Complex.I| ≤ 4 * A * L := by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul (hA p.2).1 (hψI ⟨p.1, ε * p.2⟩) (abs_nonneg _) hA0
      linarith
    have h5 : |deriv (deriv cutS) p.2 * (ψ ⟨p.1, ε * p.2⟩ / ε)| ≤ 4 * A * L := by
      rw [abs_mul]
      have := mul_le_mul (hA p.2).2 h3 (abs_nonneg _) hA0
      linarith
    refine (abs_add_le _ _).trans ?_
    linarith
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∫ p : ℝ × ℝ, ε * E ε ⟨p.1, ε * p.2⟩ = ∫ ζ, E ε ζ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integral_strip _ (mem_Ioi.1 hε) (hEi ε)).symm
  refine Tendsto.congr' he ?_
  have hz : Tendsto (fun ε : ℝ => ∫ p : ℝ × ℝ, ε * E ε ⟨p.1, ε * p.2⟩) (𝓝[>] 0) (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (box.indicator fun _ => K * (8 * A * L)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hi := hEi ε
      have h1 : ∀ p : ℝ × ℝ, (⟨p.1, ε * p.2⟩ : ℂ)
          = Complex.measurableEquivRealProd.symm (Prod.map (id : ℝ → ℝ) (fun s => ε * s) p) := fun p => rfl
      have hq : Measure.QuasiMeasurePreserving (Prod.map (id : ℝ → ℝ) fun s : ℝ => ε * s) volume volume := by
        refine ⟨measurable_id.prodMap (measurable_const_mul ε), ?_⟩
        rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul ε),
          Measure.map_id, Real.map_volume_mul_left (mem_Ioi.1 hε).ne', Measure.prod_smul_right]
        exact Measure.smul_absolutelyContinuous
      simp_rw [h1]
      exact ((hi.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp hq))).const_mul ε
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun p => (key ε hε p).trans ?_
      refine indicator_le_indicator (mul_le_mul_of_nonneg_right (hGK _) (by positivity))
    · exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
        (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    · refine Eventually.of_forall fun p => ?_
      have hGl : Tendsto (fun ε : ℝ => |G ⟨p.1, ε * p.2⟩|) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun ε : ℝ => (⟨p.1, ε * p.2⟩ : ℂ) := by
          have e : (fun ε : ℝ => (⟨p.1, ε * p.2⟩ : ℂ)) = fun ε : ℝ => (p.1 : ℂ) + (ε * p.2 : ℝ) * Complex.I := by
            funext ε
            apply Complex.ext <;> simp
          rw [e]
          fun_prop
        have h0 : (⟨p.1, 0 * p.2⟩ : ℂ) = (p.1 : ℂ) := by
          apply Complex.ext <;> simp
        have ht0 : Tendsto (fun ε : ℝ => (⟨p.1, ε * p.2⟩ : ℂ)) (𝓝[>] 0) (𝓝 (p.1 : ℂ)) := by
          rw [← h0]
          exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        by_cases h1 : |p.1| < ρ
        · have h2 : ContinuousAt (oddExt f) (p.1 : ℂ) :=
            hFc.continuousAt (isOpen_ball.mem_nhds (by simpa using h1))
          have h3 := (h2.tendsto.comp ht0).abs
          rw [oddExt_ofReal, abs_zero] at h3
          refine squeeze_zero (fun _ => abs_nonneg _) (fun ε => ?_) h3
          rw [hG, ← Real.norm_eq_abs]
          exact norm_indicator_le_norm_self _ _
        · refine tendsto_const_nhds.congr fun ε => ?_
          rw [hG, indicator_of_notMem, abs_zero]
          intro h
          have h2 := (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 h)
          exact h1 (h2.trans_lt hρ')
      have h4 := hGl.mul_const (8 * A * L)
      rw [zero_mul] at h4
      refine squeeze_zero_norm' ?_ h4
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (key ε hε p).trans (indicator_le_self' (fun _ _ => by positivity) _)
  simpa using hz

/-- The odd extension of a weakly harmonic function that vanishes on the diameter is weakly harmonic. -/
theorem weak_oddExt {K ρ : ℝ} {f : ℂ → ℝ} (hρ : 0 < ρ) (hK0 : 0 ≤ K) (hFc : ContinuousOn (oddExt f) (ball 0 ρ))
    (hFK : ∀ ζ ∈ ball (0 : ℂ) ρ, |oddExt f ζ| ≤ K)
    (hweak : ∀ φ, IsTest (halfDisk ρ) φ → ∫ ζ, f ζ * lapC φ ζ = 0) (φ : ℂ → ℝ) (hφ : IsTest (ball 0 ρ) φ) :
    ∫ ζ, oddExt f ζ * lapC φ ζ = 0 := by
  obtain ⟨ρ', ⟨hρ'0, hρ'⟩, hsub⟩ := exists_pos_lt_subset_ball hρ (isClosed_tsupport φ) hφ.support
  have hsub' : tsupport φ ⊆ closedBall 0 ρ' := hsub.trans ball_subset_closedBall
  set G : ℂ → ℝ := (closedBall (0 : ℂ) ρ').indicator (oddExt f) with hG
  have hcb : closedBall (0 : ℂ) ρ' ⊆ ball 0 ρ := closedBall_subset_ball hρ'
  have hGm : AEStronglyMeasurable G volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_closedBall).2
      ((hFc.mono hcb).aestronglyMeasurable measurableSet_closedBall)
  have hGK : ∀ ζ, |G ζ| ≤ K := fun ζ => by
    by_cases h : ζ ∈ closedBall (0 : ℂ) ρ'
    · rw [hG, indicator_of_mem h]
      exact hFK ζ (hcb h)
    · rw [hG, indicator_of_notMem h]
      simpa using hK0
  have hmemc : ∀ ζ : ℂ, conj ζ ∈ closedBall (0 : ℂ) ρ' ↔ ζ ∈ closedBall (0 : ℂ) ρ' := fun ζ => by
    simp
  have hGc : ∀ ζ, G (conj ζ) = -G ζ := fun ζ => by
    by_cases h : ζ ∈ closedBall (0 : ℂ) ρ'
    · rw [hG, indicator_of_mem h, indicator_of_mem ((hmemc ζ).2 h), oddExt_conj]
    · rw [hG, indicator_of_notMem h, indicator_of_notMem (mt (hmemc ζ).1 h), neg_zero]
  have hφ2 : ContDiff ℝ 2 φ := hφ.smooth.of_le (WithTop.coe_le_coe.2 le_top)
  have hφc : ContDiff ℝ (⊤ : ℕ∞) fun ζ => φ (conj ζ) := hφ.smooth.comp Complex.conjCLE.toContinuousLinearMap.contDiff
  have hφc2 : ContDiff ℝ 2 fun ζ => φ (conj ζ) := hφc.of_le (WithTop.coe_le_coe.2 le_top)
  set ψ : ℂ → ℝ := fun ζ => φ ζ - φ (conj ζ) with hψ
  have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.smooth.sub hφc
  have hψ2 : ContDiff ℝ 2 ψ := hψs.of_le (WithTop.coe_le_coe.2 le_top)
  have hψsupp : tsupport ψ ⊆ closedBall 0 ρ' := by
    refine closure_minimal (fun ζ hζ => ?_) isClosed_closedBall
    by_contra h
    have h1 : φ ζ = 0 := image_eq_zero_of_notMem_tsupport fun hc => h (hsub' hc)
    have h2 : φ (conj ζ) = 0 := image_eq_zero_of_notMem_tsupport fun hc => h ((hmemc ζ).1 (hsub' hc))
    exact hζ (by simp [hψ, h1, h2])
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ')
    ((subset_tsupport _).trans hψsupp)
  have hlψ : ∀ ζ, lapC ψ ζ = lapC φ ζ - lapC φ (conj ζ) := fun ζ => by
    rw [hψ, lapC_sub hφ2 hφc2, lapC_comp_conj hφ2]
  have hlψc : ∀ ζ, lapC ψ (conj ζ) = -lapC ψ ζ := fun ζ => by
    rw [hlψ, hlψ, Complex.conj_conj, neg_sub]
  -- integrability of `G` times a continuous function with compact support
  have hGi : ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g → Integrable fun ζ => G ζ * g ζ := by
    intro g hg hgc
    exact (hg.integrable_of_hasCompactSupport hgc).bdd_mul hGm (Eventually.of_forall fun ζ => hGK ζ)
  have hlc : ∀ {χ : ℂ → ℝ}, ContDiff ℝ 2 χ → HasCompactSupport χ → HasCompactSupport (lapC χ) := by
    intro χ _ hχc
    exact HasCompactSupport.intro hχc fun ζ hζ => lapC_of_notMem_tsupport hζ
  have hconj : ∀ g : ℂ → ℝ, ∫ ζ, g (conj ζ) = ∫ ζ, g ζ := fun g =>
    Complex.conjLIE.measurePreserving.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding g
  set H : ℂ → ℝ := fun ζ => G ζ * lapC ψ ζ with hH
  have hHi : Integrable H := hGi _ (continuous_lapC hψ2) (hlc hψ2 hψc)
  have hHc : ∀ ζ, H (conj ζ) = H ζ := fun ζ => by
    simp only [hH, hGc, hlψc, neg_mul_neg]
  set Up : Set ℂ := {ζ | 0 < ζ.im} with hUp
  have hUm : MeasurableSet Up := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  -- the integral of `H` over the upper half plane vanishes
  have hUp0 : ∫ ζ, Up.indicator H ζ = 0 := by
    obtain ⟨A, hA0, hA⟩ := exists_bound_cutS
    obtain ⟨L, hL0, hψI, hψh⟩ := exists_bound_sub_conj hφ2 hφ.compact
    set E : ℝ → ℂ → ℝ := fun ε ζ => G ζ * (2 * (deriv cutS (ζ.im / ε) / ε) * fderiv ℝ ψ ζ Complex.I
      + deriv (deriv cutS) (ζ.im / ε) / ε ^ 2 * ψ ζ) with hE
    have hcut : ∀ ε : ℝ, Continuous fun ζ : ℂ => cutS (ζ.im / ε) := fun ε =>
      (cutS_contDiff (n := 2)).continuous.comp (Complex.continuous_im.div_const ε)
    have hcutH : ∀ ε : ℝ, Integrable fun ζ => cutS (ζ.im / ε) * H ζ := fun ε =>
      hHi.bdd_mul (c := 1) (hcut ε).aestronglyMeasurable (Eventually.of_forall fun ζ => by
        rw [Real.norm_eq_abs, cutS, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)
    have hEi : ∀ ε : ℝ, Integrable (E ε) := by
      intro ε
      have h2 : ContDiff ℝ 2 cutS := cutS_contDiff
      have h1 : ContDiff ℝ 1 (deriv cutS) :=
        (contDiff_succ_iff_deriv.1 (h2.of_le (by norm_num) : ContDiff ℝ (1 + 1) cutS)).2.2
      refine hGi _ ?_ ?_
      · refine (Continuous.mul ?_ ?_).add (Continuous.mul ?_ hψ2.continuous)
        · exact continuous_const.mul ((h1.continuous.comp (Complex.continuous_im.div_const ε)).div_const ε)
        · exact (contDiff_dir hψ2 (m := 1) (by norm_num) Complex.I).continuous
        · exact ((h1.continuous_deriv le_rfl).comp (Complex.continuous_im.div_const ε)).div_const _
      · refine HasCompactSupport.intro hψc fun ζ hζ => ?_
        have e1 : fderiv ℝ ψ ζ = 0 :=
          image_eq_zero_of_notMem_tsupport fun hc => hζ (tsupport_fderiv_subset ℝ hc)
        have e2 : ψ ζ = 0 := image_eq_zero_of_notMem_tsupport hζ
        simp [e1, e2]
    -- each cut-off is a test function of the half disk
    have hid : ∀ ε : ℝ, 0 < ε → ∫ ζ, cutS (ζ.im / ε) * H ζ = -∫ ζ, E ε ζ := by
      intro ε hε
      set χψ : ℂ → ℝ := fun ζ => cutS (ζ.im / ε) * ψ ζ with hχψ
      have hts : tsupport χψ ⊆ closedBall 0 ρ' ∩ {ζ | ε ≤ ζ.im} := by
        refine closure_minimal (fun ζ hζ => ?_)
          (isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im))
        rw [Function.mem_support, hχψ] at hζ
        refine ⟨hψsupp (subset_tsupport _ (right_ne_zero_of_mul hζ)), ?_⟩
        show ε ≤ ζ.im
        by_contra h
        refine left_ne_zero_of_mul hζ (Real.smoothTransition.zero_of_nonpos ?_)
        have : ζ.im / ε < 1 := (div_lt_one hε).2 (not_le.1 h)
        linarith
      have hmem : ∀ ζ ∈ tsupport χψ, ζ ∈ halfDisk ρ ∧ ζ ∈ closedBall (0 : ℂ) ρ' := by
        intro ζ hζ
        obtain ⟨h1, h2⟩ := hts hζ
        refine ⟨⟨?_, hε.trans_le h2⟩, h1⟩
        exact (mem_closedBall_zero_iff.1 h1).trans_lt hρ'
      have htest : IsTest (halfDisk ρ) χψ := by
        refine ⟨?_, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ')
          ((subset_tsupport _).trans (hts.trans inter_subset_left)), fun ζ hζ => (hmem ζ hζ).1⟩
        exact ((cutS_contDiff (n := ⊤)).comp (Complex.imCLM.contDiff.div_const ε)).mul hψs
      have h0 := hweak χψ htest
      have he : ∀ ζ, f ζ * lapC χψ ζ = cutS (ζ.im / ε) * H ζ + E ε ζ := by
        intro ζ
        have h1 : f ζ * lapC χψ ζ = G ζ * lapC χψ ζ := by
          by_cases hz : ζ ∈ tsupport χψ
          · obtain ⟨⟨_, hi⟩, hb⟩ := hmem ζ hz
            rw [hG, indicator_of_mem hb, oddExt_of_pos hi]
          · rw [lapC_of_notMem_tsupport hz, mul_zero, mul_zero]
        rw [h1, hχψ, lapC_cut hψ2]
        simp only [hH, hE]
        ring
      simp_rw [he] at h0
      rw [integral_add (hcutH ε) (hEi ε)] at h0
      linarith
    have hlim1 : Tendsto (fun ε : ℝ => ∫ ζ, cutS (ζ.im / ε) * H ζ) (𝓝[>] 0) (𝓝 (∫ ζ, Up.indicator H ζ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun ζ => ‖H ζ‖)
        (Eventually.of_forall fun ε => (hcutH ε).aestronglyMeasurable)
        (Eventually.of_forall fun ε => Eventually.of_forall fun ζ => ?_) hHi.norm
        (Eventually.of_forall fun ζ => ?_)
      · rw [norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, cutS, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      · by_cases h : 0 < ζ.im
        · rw [indicator_of_mem (show ζ ∈ Up from h)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (half_pos h))] with ε hε hε2
          have h1 : (2 : ℝ) ≤ ζ.im / ε := by
            rw [le_div_iff₀ (mem_Ioi.1 hε)]
            have := mem_Iio.1 hε2
            linarith
          rw [cutS, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
        · rw [indicator_of_notMem (show ζ ∉ Up from h)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have h1 : ζ.im / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (mem_Ioi.1 hε).le
          rw [cutS, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    have hlim2 : Tendsto (fun ε : ℝ => ∫ ζ, E ε ζ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_integral_cut_error hρ' hFc hGK hA0 hA hL0 hψI hψh hEi
    have h3 : Tendsto (fun ε : ℝ => ∫ ζ, cutS (ζ.im / ε) * H ζ) (𝓝[>] 0) (𝓝 (-0)) := by
      refine hlim2.neg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hid ε hε).symm
    rw [neg_zero] at h3
    exact tendsto_nhds_unique hlim1 h3
  -- hence over the whole plane
  have hH0 : ∫ ζ, H ζ = 0 := by
    have hax : ∀ᵐ ζ : ℂ, ζ.im ≠ 0 := by
      have h1 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
        rw [ae_iff]
        have e : {p : ℝ × ℝ | ¬p.2 ≠ 0} = univ ×ˢ {0} := by
          ext p
          simp
        rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h1
    have hsplit : ∀ᵐ ζ : ℂ, H ζ = Up.indicator H ζ + Up.indicator H (conj ζ) := by
      filter_upwards [hax] with ζ hζ
      rcases lt_or_gt_of_ne hζ with h | h
      · have h1 : ζ ∉ Up := h.not_gt
        have h2 : conj ζ ∈ Up := by simpa [hUp] using h
        rw [indicator_of_notMem h1, indicator_of_mem h2, hHc, zero_add]
      · have h1 : ζ ∈ Up := h
        have h2 : conj ζ ∉ Up := by simpa [hUp] using h.le
        rw [indicator_of_mem h1, indicator_of_notMem h2, add_zero]
    have hi1 : Integrable (Up.indicator H) := hHi.indicator hUm
    have hi2 : Integrable fun ζ => Up.indicator H (conj ζ) :=
      (Complex.conjLIE.measurePreserving.integrable_comp_emb
        Complex.conjLIE.toHomeomorph.measurableEmbedding).2 hi1
    rw [integral_congr_ae hsplit, integral_add hi1 hi2, hconj, hUp0, add_zero]
  -- and the odd extension against `φ`
  have h1 : ∫ ζ, oddExt f ζ * lapC φ ζ = ∫ ζ, G ζ * lapC φ ζ := by
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    by_cases h : ζ ∈ closedBall (0 : ℂ) ρ'
    · simp only [hG, indicator_of_mem h]
    · have : lapC φ ζ = 0 := lapC_of_notMem_tsupport fun hc => h (hsub' hc)
      simp only [this, mul_zero]
  have hi1 : Integrable fun ζ => G ζ * lapC φ ζ := hGi _ (continuous_lapC hφ2) (hlc hφ2 hφ.compact)
  have hi2 : Integrable fun ζ => G ζ * lapC φ (conj ζ) := by
    refine hGi _ ((continuous_lapC hφ2).comp Complex.continuous_conj) ?_
    exact (hlc hφ2 hφ.compact).comp_homeomorph Complex.conjLIE.toHomeomorph
  have h2 : ∫ ζ, G ζ * lapC φ (conj ζ) = -∫ ζ, G ζ * lapC φ ζ := by
    rw [← hconj, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [Complex.conj_conj, hGc, neg_mul]
  have h3 : ∫ ζ, H ζ = (∫ ζ, G ζ * lapC φ ζ) - ∫ ζ, G ζ * lapC φ (conj ζ) := by
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [hH, hlψ, mul_sub]
  rw [h2, hH0] at h3
  rw [h1]
  linarith

end Reflection

open Reflection in
theorem oddReflection_of (hW : WeakHarmonic) : OddReflection := by
  refine ⟨128, by norm_num, fun K ρ f hρ hf hK h0 hweak => ?_⟩
  set F := oddExt f with hF
  have hFc : ContinuousOn F (ball 0 ρ) := continuousOn_oddExt hf h0
  have hK0 : 0 ≤ K := by
    have hmem : (⟨0, ρ / 2⟩ : ℂ) ∈ halfDisk ρ := by
      refine ⟨?_, half_pos hρ⟩
      have e : (⟨0, ρ / 2⟩ : ℂ) = (ρ / 2 : ℝ) * Complex.I := by apply Complex.ext <;> simp
      rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
      linarith
    exact (abs_nonneg _).trans (hK _ hmem)
  have hFK : ∀ ζ ∈ ball (0 : ℂ) ρ, |F ζ| ≤ K := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    simp only [hF, oddExt]
    split_ifs with h1 h2
    · exact hK ζ ⟨hζ, h1⟩
    · rw [abs_neg]
      exact hK _ (conj_mem_halfDisk hζ h2)
    · simpa using hK0
  obtain ⟨Φ, hΦ, hre⟩ := hW 0 ρ F hFc fun φ hφ => weak_oddExt hρ hK0 hFc hFK hweak φ hφ
  refine ⟨Φ, hΦ, fun ζ hζ => ?_, fun t ht => ?_, fun ζ hζ => ?_⟩
  · rw [← hre ζ (mem_ball_zero_iff.2 hζ.1), hF, oddExt_of_pos hζ.2]
  · rw [← hre t (by simpa using ht), hF, oddExt_ofReal]
  rw [mem_ball_zero_iff] at hζ
  have hin : ∀ w : ℂ, ‖w‖ < ρ / 2 → ζ + w ∈ ball (0 : ℂ) ρ := fun w hw => by
    rw [mem_ball_zero_iff]
    have := norm_add_le ζ w
    linarith
  have hcl : closedBall ζ (ρ / 4) ⊆ ball 0 ρ := fun w hw => by
    have h1 : ‖w - ζ‖ < ρ / 2 := by
      rw [mem_closedBall, dist_eq_norm] at hw
      linarith
    simpa using hin _ h1
  have hbound : ∀ η : ℝ, 0 < η → ‖deriv Φ ζ‖ ≤ 8 * (2 * K + η) / ρ ∧
      ‖deriv (deriv Φ) ζ‖ ≤ 64 * (2 * K + η) / ρ ^ 2 := by
    intro η hη
    set M := 2 * K + η with hM
    have hM0 : 0 < M := by positivity
    have hsph : ∀ w ∈ sphere ζ (ρ / 4), ‖Φ w - Φ ζ‖ ≤ 2 * M := by
      intro w hw
      rw [mem_sphere, dist_eq_norm] at hw
      set g : ℂ → ℂ := fun v => Φ (ζ + v) - Φ ζ with hg
      have hgd : DifferentiableOn ℂ g (ball 0 (ρ / 2)) := by
        refine DifferentiableOn.sub_const ?_ _
        exact hΦ.comp (by fun_prop) fun v hv => hin v (by simpa using hv)
      have hgm : MapsTo g (ball 0 (ρ / 2)) {z | z.re ≤ M} := by
        intro v hv
        have h1 := hin v (by simpa using hv)
        have h2 : ζ ∈ ball (0 : ℂ) ρ := by
          rw [mem_ball_zero_iff]
          linarith
        show (Φ (ζ + v) - Φ ζ).re ≤ M
        rw [Complex.sub_re, ← hre _ h1, ← hre _ h2]
        have h3 := (abs_le.1 (hFK _ h1)).2
        have h4 := (abs_le.1 (hFK _ h2)).1
        linarith
      have h5 := Complex.borelCaratheodory_zero hM0 hgd hgm (half_pos hρ) (z := w - ζ)
        (by rw [mem_ball_zero_iff, hw]; linarith) (by simp [hg])
      have e : g (w - ζ) = Φ w - Φ ζ := by simp [hg]
      rw [e, hw] at h5
      refine h5.trans_eq ?_
      field_simp
      ring
    have hd : DiffContOnCl ℂ (fun w => Φ w - Φ ζ) (ball ζ (ρ / 4)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball ζ (by positivity : ρ / 4 ≠ 0)]
      exact (hΦ.mono hcl).sub_const _
    have hderiv : (deriv fun w => Φ w - Φ ζ) = deriv Φ := by
      funext w
      exact deriv_sub_const _
    constructor
    · have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < ρ / 4) hd hsph
      rw [hderiv] at h1
      refine h1.trans_eq ?_
      field_simp
      ring
    · have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by positivity : 0 < ρ / 4) hd hsph
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv] at h2
      refine h2.trans_eq ?_
      rw [Nat.factorial_two]
      push_cast
      field_simp
      ring
  have hlim : ∀ c : ℝ, Tendsto (fun η : ℝ => c * (2 * K + η)) (𝓝[>] 0) (𝓝 (c * (2 * K))) := by
    intro c
    have h1 : Continuous fun η : ℝ => c * (2 * K + η) := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h2
  constructor
  · have h1 : ‖deriv Φ ζ‖ ≤ 8 * (2 * K) / ρ := by
      refine ge_of_tendsto ((hlim 8).div_const ρ) ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact (hbound η hη).1
    refine h1.trans (div_le_div_of_nonneg_right ?_ hρ.le)
    linarith
  · have h1 : ‖deriv (deriv Φ) ζ‖ ≤ 64 * (2 * K) / ρ ^ 2 := by
      refine ge_of_tendsto ((hlim 64).div_const (ρ ^ 2)) ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact (hbound η hη).2
    refine h1.trans_eq ?_
    ring

theorem oddReflection_holds : OddReflection := oddReflection_of weakHarmonic_holds

end AlignedRotor

