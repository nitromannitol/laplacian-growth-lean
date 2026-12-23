import LaplacianGrowth.Rotor.Aligned.PlaneDefs
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Interior affine approximation

The function minus the real part of the Cauchy transform of the field cut off to the disk is weakly harmonic, hence the real
part of a holomorphic function, whose second derivative is small well inside the disk.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory Filter Topology Metric

namespace Interior

/-- The derivative in the direction `v`. -/
noncomputable def pd (v : ℂ) (φ : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ φ z v

theorem gradC_eq (φ : ℂ → ℝ) (z : ℂ) : gradC φ z = ⟨pd 1 φ z, pd Complex.I φ z⟩ := rfl

theorem isTest_pd {S : Set ℂ} {φ : ℂ → ℝ} (h : IsTest S φ) (v : ℂ) : IsTest S (pd v φ) where
  smooth := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := h.smooth.fderiv_right le_rfl
    exact h1.clm_apply contDiff_const
  compact := h.compact.fderiv_apply (𝕜 := ℝ) v
  support := (tsupport_fderiv_apply_subset ℝ v).trans h.support

theorem continuous_pd {S : Set ℂ} {φ : ℂ → ℝ} (h : IsTest S φ) (v : ℂ) : Continuous (pd v φ) :=
  (isTest_pd h v).smooth.continuous

theorem lapC_eq {S : Set ℂ} {φ : ℂ → ℝ} (h : IsTest S φ) (z : ℂ) :
    lapC φ z = pd 1 (pd 1 φ) z + pd Complex.I (pd Complex.I φ) z := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := h.smooth.fderiv_right le_rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) z := (h1.differentiable (by simp)) z
  have e : ∀ v : ℂ, pd v (pd v φ) z = fderiv ℝ (fderiv ℝ φ) z v v := by
    intro v
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [e, e, lapC]

theorem pd_comm {S : Set ℂ} {φ : ℂ → ℝ} (h : IsTest S φ) (v w : ℂ) (z : ℂ) :
    pd v (pd w φ) z = pd w (pd v φ) z := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := h.smooth.fderiv_right le_rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) z := (h1.differentiable (by simp)) z
  have e : ∀ v w : ℂ, pd v (pd w φ) z = fderiv ℝ (fderiv ℝ φ) z v w := by
    intro v w
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  have hs : IsSymmSndFDerivAt ℝ φ z :=
    h.smooth.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  rw [e, e, hs.eq]

/-- A bounded measurable field times a continuous function with compact support in the set where it is bounded. -/
theorem integrable_mul_of_bound {K : ℝ} {S : Set ℂ} {b : ℂ → ℂ} {g : ℂ → ℝ} (hb : AEStronglyMeasurable b volume)
    (hK : ∀ᵐ ζ, ζ ∈ S → ‖b ζ‖ ≤ K) (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ S) :
    Integrable fun ζ => (g ζ : ℂ) * b ζ := by
  have hgc : Continuous fun ζ => (g ζ : ℂ) := Complex.continuous_ofReal.comp hg
  refine Integrable.mono' ((hg.integrable_of_hasCompactSupport hc).norm.mul_const K)
    (hgc.aestronglyMeasurable.mul hb) ?_
  filter_upwards [hK] with ζ h
  rw [norm_mul, Complex.norm_real]
  by_cases hζ : ζ ∈ S
  · exact mul_le_mul_of_nonneg_left (h hζ) (norm_nonneg _)
  · have : g ζ = 0 := image_eq_zero_of_notMem_tsupport fun hh => hζ (hs hh)
    simp [this]

/-- A function continuous on an open set times a continuous function with compact support in it. -/
theorem integrable_mul_of_continuousOn {S : Set ℂ} {f : ℂ → ℂ} {g : ℂ → ℝ} (hS : IsOpen S) (hf : ContinuousOn f S)
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ S) :
    Integrable fun ζ => f ζ * (g ζ : ℂ) := by
  have hgc : Continuous fun ζ => (g ζ : ℂ) := Complex.continuous_ofReal.comp hg
  have hcont : Continuous fun ζ => f ζ * (g ζ : ℂ) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ S
    · exact (hf.continuousAt (hS.mem_nhds hx)).mul hgc.continuousAt
    · have h0 : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)
      have : (fun ζ => f ζ * (g ζ : ℂ)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [h0] with ζ h
        simp [h]
      exact (continuousAt_const.congr this.symm)
  refine hcont.integrable_of_hasCompactSupport (hc.mono ?_)
  intro ζ h
  simp only [Function.mem_support] at h ⊢
  intro h0
  exact h (by simp [h0])

theorem continuous_lapC {S : Set ℂ} {φ : ℂ → ℝ} (hφ : IsTest S φ) : Continuous (lapC φ) := by
  have : lapC φ = fun ζ => pd 1 (pd 1 φ) ζ + pd Complex.I (pd Complex.I φ) ζ := funext (lapC_eq hφ)
  rw [this]
  exact (continuous_pd (isTest_pd hφ 1) 1).add (continuous_pd (isTest_pd hφ _) _)

theorem integrable_mul_lapC {S : Set ℂ} {φ u : ℂ → ℝ} (hS : IsOpen S) (hφ : IsTest S φ) (hu : ContinuousOn u S) :
    Integrable fun ζ => u ζ * lapC φ ζ := by
  have ls : tsupport (lapC φ) ⊆ tsupport φ := by
    refine closure_minimal (fun ζ h => ?_) (isClosed_tsupport _)
    by_contra hn
    have z1 : ∀ v, pd v (pd v φ) ζ = 0 := by
      intro v
      refine image_eq_zero_of_notMem_tsupport (f := pd v (pd v φ)) fun hh => hn ?_
      exact ((tsupport_fderiv_apply_subset ℝ v).trans (tsupport_fderiv_apply_subset ℝ v)) hh
    exact h (by rw [lapC_eq hφ, z1, z1, add_zero])
  have lcs : HasCompactSupport (lapC φ) := hφ.compact.of_isClosed_subset (isClosed_tsupport _) ls
  have := (integrable_mul_of_continuousOn hS (f := fun ζ => (u ζ : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hu) (continuous_lapC hφ) lcs (ls.trans hφ.support)).re
  refine this.congr (Eventually.of_forall fun ζ => ?_)
  simp

/-- From `(∂₁ + i ∂₂) P = b` weakly to `Δ (Re P) = div (Re b, Im b)` weakly. -/
theorem weak_re {S : Set ℂ} {P b : ℂ → ℂ} {φ : ℂ → ℝ} (hS : IsOpen S) (hφ : IsTest S φ) (hP : ContinuousOn P S)
    (h1 : ∫ ζ, P ζ * gradC (pd 1 φ) ζ = -∫ ζ, (pd 1 φ ζ : ℂ) * b ζ)
    (h2 : ∫ ζ, P ζ * gradC (pd Complex.I φ) ζ = -∫ ζ, (pd Complex.I φ ζ : ℂ) * b ζ)
    (i1 : Integrable fun ζ => (pd 1 φ ζ : ℂ) * b ζ) (i2 : Integrable fun ζ => (pd Complex.I φ ζ : ℂ) * b ζ) :
    ∫ ζ, (P ζ).re * lapC φ ζ = -∫ ζ, dotC (b ζ) (gradC φ ζ) := by
  have hg : ∀ v w : ℂ, Integrable fun ζ => P ζ * (pd v (pd w φ) ζ : ℂ) := by
    intro v w
    have t := isTest_pd (isTest_pd hφ w) v
    exact integrable_mul_of_continuousOn hS hP t.smooth.continuous t.compact t.support
  have split : ∀ w : ℂ, ∫ ζ, P ζ * gradC (pd w φ) ζ
      = (∫ ζ, P ζ * (pd 1 (pd w φ) ζ : ℂ)) + Complex.I * ∫ ζ, P ζ * (pd Complex.I (pd w φ) ζ : ℂ) := by
    intro w
    rw [← integral_const_mul, ← integral_add (hg 1 w) ((hg Complex.I w).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [gradC_eq]
    rw [Complex.mk_eq_add_mul_I]
    ring
  rw [split] at h1 h2
  have comm : ∫ ζ, P ζ * (pd 1 (pd Complex.I φ) ζ : ℂ) = ∫ ζ, P ζ * (pd Complex.I (pd 1 φ) ζ : ℂ) :=
    integral_congr_ae (Eventually.of_forall fun ζ => by simp only [pd_comm hφ 1 Complex.I])
  rw [comm] at h2
  have sum : ∫ ζ, P ζ * (lapC φ ζ : ℂ)
      = -(∫ ζ, (pd 1 φ ζ : ℂ) * b ζ) + Complex.I * ∫ ζ, (pd Complex.I φ ζ : ℂ) * b ζ := by
    have : ∫ ζ, P ζ * (lapC φ ζ : ℂ)
        = (∫ ζ, P ζ * (pd 1 (pd 1 φ) ζ : ℂ)) + ∫ ζ, P ζ * (pd Complex.I (pd Complex.I φ) ζ : ℂ) := by
      rw [← integral_add (hg 1 1) (hg Complex.I Complex.I)]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      simp only [lapC_eq hφ]
      push_cast
      ring
    rw [this]
    linear_combination h1 - Complex.I * h2 +
      (∫ ζ, P ζ * (pd Complex.I (pd Complex.I φ) ζ : ℂ)) * Complex.I_sq
  have l : ∫ ζ, (P ζ).re * lapC φ ζ = (∫ ζ, P ζ * (lapC φ ζ : ℂ)).re := by
    have i : Integrable fun ζ => P ζ * (lapC φ ζ : ℂ) := by
      refine ((hg 1 1).add (hg Complex.I Complex.I)).congr (Eventually.of_forall fun ζ => ?_)
      simp only [Pi.add_apply, lapC_eq hφ]
      push_cast
      ring
    refine Eq.trans ?_ (integral_re i)
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp
  have r : ∫ ζ, dotC (b ζ) (gradC φ ζ)
      = (∫ ζ, (pd 1 φ ζ : ℂ) * b ζ).re + (∫ ζ, (pd Complex.I φ ζ : ℂ) * b ζ).im := by
    have a : ∫ ζ, ((pd 1 φ ζ : ℂ) * b ζ).re = (∫ ζ, (pd 1 φ ζ : ℂ) * b ζ).re := integral_re i1
    have c : ∫ ζ, ((pd Complex.I φ ζ : ℂ) * b ζ).im = (∫ ζ, (pd Complex.I φ ζ : ℂ) * b ζ).im := integral_im i2
    have ra : Integrable fun ζ => ((pd 1 φ ζ : ℂ) * b ζ).re := i1.re
    have ic : Integrable fun ζ => ((pd Complex.I φ ζ : ℂ) * b ζ).im := i2.im
    rw [← a, ← c, ← integral_add ra ic]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [dotC, gradC_eq, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [l, sum, r]
  simp [Complex.mul_re]
  ring

/-- **Second derivative of a holomorphic function with bounded real part.** -/
theorem second_deriv_le {Φ : ℂ → ℂ} {z : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M) (hΦ : DifferentiableOn ℂ Φ (ball z R))
    (hre : ∀ ζ ∈ ball z R, |(Φ ζ).re| ≤ M) {w : ℂ} (hw : ‖w - z‖ ≤ R / 4) :
    ‖deriv (deriv Φ) w‖ ≤ 256 * M / R ^ 2 := by
  set G : ℂ → ℂ := fun ξ => Φ (z + ξ) - Φ z with hG
  have hmaps : ∀ ξ ∈ ball (0 : ℂ) R, z + ξ ∈ ball z R := by
    intro ξ hξ
    rw [mem_ball_zero_iff] at hξ
    rw [mem_ball, dist_eq_norm]
    simpa using hξ
  have hGd : DifferentiableOn ℂ G (ball 0 R) :=
    (hΦ.comp (differentiableOn_id.const_add z) hmaps).sub_const _
  have hGre : MapsTo G (ball 0 R) {v | v.re ≤ 2 * M} := by
    intro ξ hξ
    have a := abs_le.1 (hre _ (hmaps ξ hξ))
    have c := abs_le.1 (hre z (mem_ball_self hR))
    simp only [hG, mem_setOf_eq, Complex.sub_re]
    linarith [a.2, c.1]
  have bound : ∀ ζ, ‖ζ - z‖ ≤ R / 2 → ‖Φ ζ - Φ z‖ ≤ 4 * M := by
    intro ζ hζ
    have h := Complex.borelCaratheodory_zero (f := G) (M := 2 * M) (R := R) (z := ζ - z) (by linarith) hGd hGre hR
      (mem_ball_zero_iff.2 (by linarith)) (by simp [hG])
    have e : G (ζ - z) = Φ ζ - Φ z := by simp [hG]
    rw [e] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (ζ - z)]
  have hsub : closedBall w (R / 4) ⊆ ball z R := by
    intro ζ hζ
    rw [mem_closedBall, dist_eq_norm] at hζ
    rw [mem_ball, dist_eq_norm]
    calc ‖ζ - z‖ ≤ ‖ζ - w‖ + ‖w - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < R := by linarith
  have hd : DiffContOnCl ℂ (fun ζ => Φ ζ - Φ z) (ball w (R / 4)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball w (by linarith : R / 4 ≠ 0)]
    exact (hΦ.mono hsub).sub_const _
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := 4 * M) 2 (by linarith : 0 < R / 4) hd
    (fun ζ hζ => bound ζ (by
      rw [mem_sphere, dist_eq_norm] at hζ
      calc ‖ζ - z‖ ≤ ‖ζ - w‖ + ‖w - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ R / 2 := by linarith))
  have e : iteratedDeriv 2 (fun ζ => Φ ζ - Φ z) w = deriv (deriv Φ) w := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have : deriv (fun ζ => Φ ζ - Φ z) = deriv Φ := funext fun ζ => deriv_sub_const _
    rw [this]
  rw [e] at h
  refine h.trans ?_
  have : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have e2 : ((Nat.factorial 2 : ℕ) : ℝ) * (4 * M) / (R / 4) ^ 2 = 128 * (M / R ^ 2) := by
    rw [this]; field_simp; ring
  rw [e2, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **Affine approximation of a holomorphic function** near the centre of a disk. -/
theorem taylor_one {Φ : ℂ → ℂ} {z : ℂ} {R M r : ℝ} (hR : 0 < R) (hM : 0 < M) (hr : 0 ≤ r) (hrR : r ≤ R / 4)
    (hΦ : DifferentiableOn ℂ Φ (ball z R)) (hre : ∀ ζ ∈ ball z R, |(Φ ζ).re| ≤ M) {ζ : ℂ} (hζ : ‖ζ - z‖ ≤ r) :
    ‖Φ ζ - Φ z - deriv Φ z * (ζ - z)‖ ≤ 256 * M / R ^ 2 * r ^ 2 := by
  have hsub : closedBall z r ⊆ ball z R := closedBall_subset_ball (by linarith)
  have hA : AnalyticOnNhd ℂ Φ (ball z R) := hΦ.analyticOnNhd isOpen_ball
  set S := 256 * M / R ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have d1 : ∀ w ∈ closedBall z r, ‖deriv Φ w - deriv Φ z‖ ≤ S * r := by
    intro w hw
    have h := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le (f := deriv Φ) (C := S)
      (fun x hx => (hA.deriv x (hsub hx)).differentiableAt)
      (fun x hx => second_deriv_le hR hM hΦ hre (by
        rw [mem_closedBall, dist_eq_norm] at hx
        linarith)) (mem_closedBall_self hr) hw
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hS0)
    rwa [mem_closedBall, dist_eq_norm] at hw
  have hD : ∀ w ∈ closedBall z r, HasDerivAt (fun x => Φ x - deriv Φ z * (x - z)) (deriv Φ w - deriv Φ z) w := by
    intro w hw
    have a := (hA w (hsub hw)).differentiableAt.hasDerivAt
    have c := ((hasDerivAt_id w).sub_const z).const_mul (deriv Φ z)
    rw [mul_one] at c
    exact a.sub c
  have hζ' : ζ ∈ closedBall z r := by rwa [mem_closedBall, dist_eq_norm]
  have h := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
    (f := fun x => Φ x - deriv Φ z * (x - z)) (C := S * r)
    (fun x hx => (hD x hx).differentiableAt) (fun x hx => by rw [(hD x hx).deriv]; exact d1 x hx)
    (mem_closedBall_self hr) hζ'
  simp only [sub_self, mul_zero, sub_zero] at h
  have e : Φ ζ - Φ z - deriv Φ z * (ζ - z) = Φ ζ - deriv Φ z * (ζ - z) - Φ z := by ring
  rw [e, sq, ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hζ (mul_nonneg hS0 hr))

theorem dotC_conj (p ξ : ℂ) : dotC (starRingEnd ℂ p) ξ = (p * ξ).re := by
  simp [dotC]

theorem dotC_add (p q ξ : ℂ) : dotC (p + q) ξ = dotC p ξ + dotC q ξ := by
  simp only [dotC, map_add, add_mul, Complex.add_re]

end Interior

open Interior in
theorem InteriorAffine_of (h1 : CauchyPotential) (h2 : CauchyLocal) (h3 : WeakHarmonic) : InteriorAffine := by
  obtain ⟨C₁, hC₁, pot⟩ := h1
  obtain ⟨C₂, hC₂, loc⟩ := h2
  refine ⟨C₂ + 36864 * (1 + C₁), by positivity, fun K M R T z f b hT hTR hf hb hbK hfM heq => ?_⟩
  have hR : 0 < R := by linarith
  have hK : 0 ≤ K := by
    by_contra hK
    push Not at hK
    have h0 : ∀ᵐ ζ, ζ ∉ ball z R := by
      filter_upwards [hbK] with ζ h hζ
      linarith [h hζ, norm_nonneg (b ζ)]
    have : volume (ball z R) = 0 := measure_mono_null (fun ζ h => not_not.2 h) (ae_iff.1 h0)
    exact (measure_ball_pos volume z hR).ne' this
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM z (mem_ball_self hR))
  -- the field cut off to the disk, moved to the origin
  set b' : ℂ → ℂ := (ball z R).indicator b with hb'
  set b₀ : ℂ → ℂ := fun ξ => b' (z + ξ) with hb₀
  have hfield : IsField K R b₀ := by
    have mp : MeasurePreserving (fun ξ : ℂ => z + ξ) volume volume := measurePreserving_add_left volume z
    refine ⟨?_, ?_, ?_⟩
    · exact (hb.indicator measurableSet_ball).comp_measurePreserving mp
    · have : ∀ᵐ ζ, ‖b' ζ‖ ≤ K := by
        filter_upwards [hbK] with ζ h
        by_cases hζ : ζ ∈ ball z R
        · rw [hb', indicator_of_mem hζ]; exact h hζ
        · rw [hb', indicator_of_notMem hζ, norm_zero]; exact hK
      exact mp.quasiMeasurePreserving.ae this
    · intro ξ hξ
      have : z + ξ ∉ ball z R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact not_lt.2 hξ
      simp only [hb₀, hb', indicator_of_notMem this]
  obtain ⟨hcont, hbound, hweak⟩ := pot K R b₀ hR hfield
  obtain ⟨pc, qc, -, hloc⟩ := loc K R b₀ hfield T 0 hT (by linarith)
  set P : ℂ → ℂ := fun ζ => cauchy b₀ (ζ - z) with hP
  have hPc : Continuous P := hcont.comp (continuous_id.sub continuous_const)
  have hPweak : ∀ ψ, IsTest (ball z R) ψ → ∫ ζ, P ζ * gradC ψ ζ = -∫ ζ, (ψ ζ : ℂ) * b ζ := by
    intro ψ hψ
    have ht : IsTest univ (fun ξ => ψ (z + ξ)) :=
      { smooth := hψ.smooth.comp (contDiff_const.add contDiff_id)
        compact := hψ.compact.comp_homeomorph (Homeomorph.addLeft z)
        support := subset_univ _ }
    have h := hweak _ ht
    have eg : ∀ ξ, gradC (fun ξ => ψ (z + ξ)) ξ = gradC ψ (z + ξ) := by
      intro ξ
      simp only [gradC, fderiv_comp_add_left]
    have l : ∫ ξ, cauchy b₀ ξ * gradC (fun ξ => ψ (z + ξ)) ξ = ∫ ζ, P ζ * gradC ψ ζ := by
      rw [← integral_add_left_eq_self (fun ζ => P ζ * gradC ψ ζ) z]
      exact integral_congr_ae (Eventually.of_forall fun ξ => by simp only [eg, hP, add_sub_cancel_left])
    have r : ∫ ξ, (ψ (z + ξ) : ℂ) * b₀ ξ = ∫ ζ, (ψ ζ : ℂ) * b ζ := by
      rw [← integral_add_left_eq_self (fun ζ => (ψ ζ : ℂ) * b ζ) z]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [hb₀, hb']
      by_cases hζ : z + ξ ∈ ball z R
      · rw [indicator_of_mem hζ]
      · have : ψ (z + ξ) = 0 := image_eq_zero_of_notMem_tsupport fun hh => hζ (hψ.support hh)
        simp [this]
    rw [l, r] at h
    exact h
  -- the remainder is weakly harmonic
  set g : ℂ → ℝ := fun ζ => f ζ - (P ζ).re with hg
  have hgc : ContinuousOn g (ball z R) := hf.sub (Complex.continuous_re.comp hPc).continuousOn
  have hharm : ∀ φ, IsTest (ball z R) φ → ∫ ζ, g ζ * lapC φ ζ = 0 := by
    intro φ hφ
    have hφu : IsTest univ φ := ⟨hφ.smooth, hφ.compact, subset_univ _⟩
    have ib : ∀ v, Integrable fun ζ => (pd v φ ζ : ℂ) * b ζ := fun v =>
      have t := isTest_pd hφ v
      integrable_mul_of_bound hb hbK t.smooth.continuous t.compact t.support
    have hw := weak_re isOpen_univ hφu hPc.continuousOn (hPweak _ (isTest_pd hφ 1)) (hPweak _ (isTest_pd hφ Complex.I)) (ib 1) (ib Complex.I)
    have i1 : ∀ u : ℂ → ℝ, ContinuousOn u (ball z R) → Integrable fun ζ => u ζ * lapC φ ζ :=
      fun u hu => integrable_mul_lapC isOpen_ball hφ hu
    have e : ∫ ζ, g ζ * lapC φ ζ = (∫ ζ, f ζ * lapC φ ζ) - ∫ ζ, (P ζ).re * lapC φ ζ := by
      have hPr : ContinuousOn (fun ζ => (P ζ).re) (ball z R) := (Complex.continuous_re.comp hPc).continuousOn
      rw [← integral_sub (i1 f hf) (i1 _ hPr)]
      exact integral_congr_ae (Eventually.of_forall fun ζ => by simp only [hg]; ring)
    rw [e, heq φ hφ, hw, sub_self]
  obtain ⟨Φ, hΦ, hΦe⟩ := h3 z R g hgc hharm
  -- the bound on the real part
  set M' := M + C₁ * K * R with hM'
  have hre : ∀ ζ ∈ ball z R, |(Φ ζ).re| ≤ M' := by
    intro ζ hζ
    rw [← hΦe ζ hζ]
    refine (abs_sub _ _).trans (add_le_add (hfM ζ hζ) ?_)
    exact (Complex.abs_re_le_norm _).trans (hbound _)
  refine ⟨starRingEnd ℂ pc + starRingEnd ℂ (deriv Φ z), qc.re + (Φ z).re, fun ζ hζ => ?_⟩
  have hζR : ζ ∈ ball z R := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hp : |(P ζ).re - (pc * (ζ - z) + qc).re| ≤ C₂ * K * T := by
    have h := hloc (ζ - z) (by rw [sub_zero]; linarith)
    rw [sub_zero] at h
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h
  have hfz : f ζ = (P ζ).re + (Φ ζ).re := by
    have := hΦe ζ hζR
    simp only [hg] at this
    linarith
  have split : f ζ - (dotC (starRingEnd ℂ pc + starRingEnd ℂ (deriv Φ z)) (ζ - z) + (qc.re + (Φ z).re))
      = ((P ζ).re - (pc * (ζ - z) + qc).re) + (Φ ζ - Φ z - deriv Φ z * (ζ - z)).re := by
    rw [hfz, dotC_add, dotC_conj, dotC_conj]
    simp only [Complex.add_re, Complex.sub_re]
    ring
  rw [split]
  have hrest : |(Φ ζ - Φ z - deriv Φ z * (ζ - z)).re| ≤ 36864 * (1 + C₁) * (K * T + M * T ^ 2 / R ^ 2) := by
    have hX : 0 ≤ K * T + M * T ^ 2 / R ^ 2 := by positivity
    rcases (show 0 ≤ M' by positivity).lt_or_eq with hpos | h0
    · have h := taylor_one (r := 12 * T) hR hpos (by linarith) (by linarith) hΦ hre hζ
      refine (Complex.abs_re_le_norm _).trans (h.trans ?_)
      have e : 256 * M' / R ^ 2 * (12 * T) ^ 2 = 36864 * (M * T ^ 2 / R ^ 2 + C₁ * (K * T * (T / R))) := by
        rw [hM']; field_simp; ring
      rw [e, mul_assoc (36864 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hTR1 : T / R ≤ 1 := by
        rw [div_le_one hR]; linarith
      have a : K * T * (T / R) ≤ K * T := mul_le_of_le_one_right (by positivity) hTR1
      have c : 0 ≤ M * T ^ 2 / R ^ 2 := by positivity
      have d : 0 ≤ K * T := by positivity
      nlinarith [mul_le_mul_of_nonneg_left a hC₁.le, mul_nonneg hC₁.le c]
    · have hz : ∀ ζ ∈ ball z R, (Φ ζ).re = 0 := fun ζ hζ => by
        have := hre ζ hζ
        rw [← h0] at this
        exact abs_nonpos_iff.1 this
      have hsmall : ∀ ε : ℝ, 0 < ε → ‖Φ ζ - Φ z - deriv Φ z * (ζ - z)‖ ≤ 256 * ε / R ^ 2 * (12 * T) ^ 2 :=
        fun ε hε => taylor_one (r := 12 * T) hR hε (by linarith) (by linarith) hΦ
          (fun w hw => by rw [hz w hw, abs_zero]; exact hε.le) hζ
      have : ‖Φ ζ - Φ z - deriv Φ z * (ζ - z)‖ ≤ 0 := by
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        have h := hsmall (δ * R ^ 2 / (256 * (12 * T) ^ 2)) (by positivity)
        rw [zero_add]
        refine h.trans (le_of_eq ?_)
        field_simp
      refine (Complex.abs_re_le_norm _).trans (this.trans (by positivity))
  refine (abs_add_le _ _).trans ?_
  have c : 0 ≤ M * T ^ 2 / R ^ 2 := by positivity
  nlinarith [mul_nonneg hC₂.le c]

end AlignedRotor

