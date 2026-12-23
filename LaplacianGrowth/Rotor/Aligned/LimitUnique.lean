import LaplacianGrowth.Rotor.Aligned.LimitDefs
import LaplacianGrowth.Rotor.Aligned.Reflection

/-!
# The limit is unique

The difference `w` of a limit and `(d₊)²/2` is bounded, vanishes on a half plane, and `Δ w` has the sign of `w`.
An energy estimate for the mollifications of `w`, with a cut-off in the logarithm of the distance, shows that `w` is constant.
-/

namespace AlignedRotor

open LaplacianGrowth Filter Set MeasureTheory Metric Topology Complex
open scoped Convolution

namespace Limit

open Reflection

/-- The squared length of the gradient. -/
private noncomputable def E (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2

theorem E_nonneg (u : ℂ → ℝ) (z : ℂ) : 0 ≤ E u z := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem continuous_E {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) : Continuous (E u) :=
  (((contDiff_dir hu (m := 1) (by norm_num) 1).continuous).pow 2).add
    (((contDiff_dir hu (m := 1) (by norm_num) I).continuous).pow 2)

/-- Integration by parts in one direction for the energy identity. -/
theorem energy_dir {u χ : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (v : ℂ) :
    ∫ z, χ z ^ 2 * fderiv ℝ u z v ^ 2 ≤
      -2 * (∫ z, χ z ^ 2 * u z * fderiv ℝ (fun y => fderiv ℝ u y v) z v) + 4 * ∫ z, u z ^ 2 * fderiv ℝ χ z v ^ 2 := by
  set u' : ℂ → ℝ := fun z => fderiv ℝ u z v with hu'
  set χ' : ℂ → ℝ := fun z => fderiv ℝ χ z v with hχ'
  have hu'1 : ContDiff ℝ 1 u' := contDiff_dir hu (by norm_num) v
  have hχ'1 : ContDiff ℝ 1 χ' := contDiff_dir hχ (by norm_num) v
  have hχ'c : HasCompactSupport χ' := hc.fderiv_apply ℝ v
  set u'' : ℂ → ℝ := fun z => fderiv ℝ u' z v with hu''
  have hu''c : Continuous u'' := (contDiff_dir hu'1 (m := 0) (by norm_num) v).continuous
  set g : ℂ → ℝ := fun z => χ z * χ z * u z with hg
  have hgd : ∀ z, HasFDerivAt g ((χ z * χ z) • fderiv ℝ u z + u z • (χ z • fderiv ℝ χ z + χ z • fderiv ℝ χ z)) z := by
    intro z
    have h1 := (hχ.differentiable two_ne_zero z).hasFDerivAt
    exact (h1.mul h1).mul (hu.differentiable two_ne_zero z).hasFDerivAt
  have hg' : ∀ z, fderiv ℝ g z v = χ z ^ 2 * u' z + 2 * χ z * χ' z * u z := by
    intro z
    rw [(hgd z).fderiv]
    simp [hu', hχ']
    ring
  have hgc : Continuous g := (hχ.continuous.mul hχ.continuous).mul hu.continuous
  -- compact support gives all integrability
  have hI : ∀ F : ℂ → ℝ, Continuous F → (∀ z, χ z = 0 → χ' z = 0 → F z = 0) → Integrable F := by
    intro F hF h0
    refine hF.integrable_of_hasCompactSupport (HasCompactSupport.intro (hc.isCompact.union hχ'c.isCompact) fun z hz => ?_)
    rw [mem_union, not_or] at hz
    exact h0 z (image_eq_zero_of_notMem_tsupport hz.1) (image_eq_zero_of_notMem_tsupport hz.2)
  have hA : Integrable fun z => χ z ^ 2 * u' z ^ 2 :=
    hI _ ((hχ.continuous.pow 2).mul (hu'1.continuous.pow 2)) fun z h _ => by simp [h]
  have hB : Integrable fun z => 2 * χ z * χ' z * u z * u' z :=
    hI _ ((((continuous_const.mul hχ.continuous).mul hχ'1.continuous).mul hu.continuous).mul hu'1.continuous)
      fun z h _ => by simp [h]
  have hC : Integrable fun z => χ z ^ 2 * u z * u'' z :=
    hI _ (((hχ.continuous.pow 2).mul hu.continuous).mul hu''c) fun z h _ => by simp [h]
  have hD : Integrable fun z => u z ^ 2 * χ' z ^ 2 :=
    hI _ ((hu.continuous.pow 2).mul (hχ'1.continuous.pow 2)) fun z _ h => by simp [h]
  have hgd' : (fun z => fderiv ℝ g z v * u' z) = fun z => χ z ^ 2 * u' z ^ 2 + 2 * χ z * χ' z * u z * u' z := by
    funext z
    rw [hg']
    ring
  have hgu : (fun z => g z * fderiv ℝ u' z v) = fun z => χ z ^ 2 * u z * u'' z := by
    funext z
    simp only [hg, hu'']
    ring
  have hibp : ∫ z, g z * fderiv ℝ u' z v = -∫ z, fderiv ℝ g z v * u' z := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun z _ => (hgd z).differentiableAt) (fun z _ => hu'1.differentiable one_ne_zero z)
    · rw [hgd']
      exact hA.add hB
    · rw [hgu]
      exact hC
    · exact hI _ (hgc.mul hu'1.continuous) fun z h _ => by simp [hg, h]
  rw [hgu, hgd', integral_add hA hB] at hibp
  have hle : -∫ z, 2 * χ z * χ' z * u z * u' z ≤ ∫ z, (χ z ^ 2 * u' z ^ 2 / 2 + 2 * (u z ^ 2 * χ' z ^ 2)) := by
    rw [← integral_neg]
    refine integral_mono hB.neg ((hA.div_const 2).add (hD.const_mul 2)) fun z => ?_
    show -(2 * χ z * χ' z * u z * u' z) ≤ χ z ^ 2 * u' z ^ 2 / 2 + 2 * (u z ^ 2 * χ' z ^ 2)
    nlinarith [sq_nonneg (χ z * u' z + 2 * u z * χ' z)]
  rw [integral_add (hA.div_const 2) (hD.const_mul 2), integral_div, integral_const_mul] at hle
  show ∫ z, χ z ^ 2 * u' z ^ 2 ≤ -2 * (∫ z, χ z ^ 2 * u z * u'' z) + 4 * ∫ z, u z ^ 2 * χ' z ^ 2
  linarith

/-- The energy inequality. -/
theorem energy {u χ : ℂ → ℝ} {M : ℝ} (hu : ContDiff ℝ 2 u) (hb : ∀ z, |u z| ≤ M) (hχ : ContDiff ℝ 2 χ)
    (hc : HasCompactSupport χ) :
    ∫ z, χ z ^ 2 * E u z ≤ -2 * (∫ z, χ z ^ 2 * u z * lapC u z) + 4 * M ^ 2 * ∫ z, E χ z := by
  have hI : ∀ F : ℂ → ℝ, Continuous F → (∀ z, z ∉ tsupport χ → F z = 0) → Integrable F := fun F hF h0 =>
    hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hc.isCompact h0)
  have h0 : ∀ z, z ∉ tsupport χ → χ z = 0 := fun z h => image_eq_zero_of_notMem_tsupport h
  have h0' : ∀ z, z ∉ tsupport χ → fderiv ℝ χ z = 0 := fun z h =>
    image_eq_zero_of_notMem_tsupport fun hz => h (tsupport_fderiv_subset ℝ hz)
  have hχ1 : ∀ v : ℂ, Continuous fun z => fderiv ℝ χ z v := fun v => (contDiff_dir hχ (m := 1) (by norm_num) v).continuous
  have hu1 : ∀ v : ℂ, ContDiff ℝ 1 fun z => fderiv ℝ u z v := fun v => contDiff_dir hu (by norm_num) v
  have hA : ∀ v : ℂ, Integrable fun z => χ z ^ 2 * fderiv ℝ u z v ^ 2 := fun v =>
    hI _ ((hχ.continuous.pow 2).mul ((hu1 v).continuous.pow 2)) fun z h => by simp [h0 z h]
  have hC : ∀ v : ℂ, Integrable fun z => χ z ^ 2 * u z * fderiv ℝ (fun y => fderiv ℝ u y v) z v := fun v =>
    hI _ (((hχ.continuous.pow 2).mul hu.continuous).mul (contDiff_dir (hu1 v) (m := 0) (by norm_num) v).continuous)
      fun z h => by simp [h0 z h]
  have hD : ∀ v : ℂ, Integrable fun z => u z ^ 2 * fderiv ℝ χ z v ^ 2 := fun v =>
    hI _ ((hu.continuous.pow 2).mul ((hχ1 v).pow 2)) fun z h => by simp [h0' z h]
  have hD' : ∀ v : ℂ, Integrable fun z => fderiv ℝ χ z v ^ 2 := fun v =>
    hI _ ((hχ1 v).pow 2) fun z h => by simp [h0' z h]
  have hM : ∀ v : ℂ, ∫ z, u z ^ 2 * fderiv ℝ χ z v ^ 2 ≤ M ^ 2 * ∫ z, fderiv ℝ χ z v ^ 2 := by
    intro v
    rw [← integral_const_mul]
    refine integral_mono (hD v) ((hD' v).const_mul _) fun z => ?_
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hb z)).1 (abs_le.1 (hb z)).2) (sq_nonneg _)
  have e1 : ∫ z, χ z ^ 2 * E u z = (∫ z, χ z ^ 2 * fderiv ℝ u z 1 ^ 2) + ∫ z, χ z ^ 2 * fderiv ℝ u z I ^ 2 := by
    rw [← integral_add (hA 1) (hA I)]
    simp only [E, mul_add]
  have e2 : ∫ z, χ z ^ 2 * u z * lapC u z = (∫ z, χ z ^ 2 * u z * fderiv ℝ (fun y => fderiv ℝ u y 1) z 1)
      + ∫ z, χ z ^ 2 * u z * fderiv ℝ (fun y => fderiv ℝ u y I) z I := by
    rw [← integral_add (hC 1) (hC I)]
    simp only [lapC_eq_dir hu, mul_add]
  have e3 : ∫ z, E χ z = (∫ z, fderiv ℝ χ z 1 ^ 2) + ∫ z, fderiv ℝ χ z I ^ 2 :=
    integral_add (hD' 1) (hD' I)
  have a := energy_dir hu hχ hc 1
  have b := energy_dir hu hχ hc I
  rw [e1, e2, e3]
  linarith [hM 1, hM I]

theorem integral_inv_one_add_sq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ z : ℂ, (closedBall (0 : ℂ) ρ).indicator (fun z => (1 + ‖z‖ ^ 2)⁻¹) z = Real.pi * Real.log (1 + ρ ^ 2) := by
  have h1 : ∀ z : ℂ, (closedBall (0 : ℂ) ρ).indicator (fun z => (1 + ‖z‖ ^ 2)⁻¹) z
      = (Iic ρ).indicator (fun r : ℝ => (1 + r ^ 2)⁻¹) ‖z‖ := by
    intro z
    by_cases h : ‖z‖ ≤ ρ
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 h), indicator_of_mem (mem_Iic.2 h)]
    · rw [indicator_of_notMem (mt mem_closedBall_zero_iff.1 h), indicator_of_notMem (mt mem_Iic.1 h)]
  have h2 : ∫ r in Ioi (0 : ℝ), r • (Iic ρ).indicator (fun r : ℝ => (1 + r ^ 2)⁻¹) r = Real.log (1 + ρ ^ 2) / 2 := by
    have e : (fun r : ℝ => r • (Iic ρ).indicator (fun r : ℝ => (1 + r ^ 2)⁻¹) r)
        = (Iic ρ).indicator fun r => r * (1 + r ^ 2)⁻¹ := by
      funext r
      rw [smul_eq_mul]
      exact (indicator_mul_right (Iic ρ) (fun r : ℝ => r) (fun r => (1 + r ^ 2)⁻¹)).symm
    rw [e, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, ← intervalIntegral.integral_of_le hρ]
    have hd : ∀ r ∈ uIcc 0 ρ, HasDerivAt (fun r : ℝ => Real.log (1 + r ^ 2) / 2) (r * (1 + r ^ 2)⁻¹) r := by
      intro r _
      have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_add 1
      have h2 := (h1.log (by positivity)).div_const 2
      refine h2.congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.mul ((continuous_const.add (continuous_pow 2)).inv₀ fun r => by
        show (1 : ℝ) + r ^ 2 ≠ 0
        positivity)).intervalIntegrable _ _)]
    simp
  simp_rw [h1]
  rw [integral_fun_norm_addHaar volume, Complex.finrank_real_complex]
  have h3 : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]
    simp
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  rw [h2, h3, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Cut-offs equal to `1` on any disk, with arbitrarily small energy. -/
theorem exists_cutoff (r : ℝ) {η : ℝ} (hη : 0 < η) : ∃ χ : ℂ → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
    (∀ z, ‖z‖ ≤ r → χ z = 1) ∧ ∫ z, E χ z ≤ η := by
  obtain ⟨A, hA0, hA⟩ := exists_bound_cutS
  set L : ℝ := max (max (Real.log (1 + r ^ 2)) 1) (16 * Real.pi * A ^ 2 / η) with hL
  have hL1 : 1 ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hL0 : 0 < L := one_pos.trans_le hL1
  set q : ℂ → ℝ := fun z => 1 + ‖z‖ ^ 2 with hq
  have hq0 : ∀ z, 0 < q z := fun z => by positivity
  set s : ℂ → ℝ := fun z => 3 - Real.log (q z) / L with hs
  set χ : ℂ → ℝ := fun z => cutS (s z) with hχ
  have hqs : ContDiff ℝ 2 q := contDiff_const.add (contDiff_norm_sq ℝ)
  have hss : ContDiff ℝ 2 s := contDiff_const.sub ((hqs.log fun z => (hq0 z).ne').div_const L)
  have hχs : ContDiff ℝ 2 χ := (cutS_contDiff (n := 2)).comp hss
  set ρ : ℝ := Real.sqrt (Real.exp (2 * L) - 1) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have he1 : 0 ≤ Real.exp (2 * L) - 1 := by
    have := Real.one_le_exp (by positivity : 0 ≤ 2 * L)
    linarith
  have hρ2 : 1 + ρ ^ 2 = Real.exp (2 * L) := by
    rw [hρ, Real.sq_sqrt he1]
    ring
  have hzero : ∀ z, ρ < ‖z‖ → χ z = 0 := by
    intro z hz
    have h1 : Real.exp (2 * L) < q z := by
      rw [← hρ2]
      have := mul_self_lt_mul_self hρ0 hz
      simp only [hq, sq]
      linarith
    have h2 : 2 * L < Real.log (q z) := (Real.lt_log_iff_exp_lt (hq0 z)).2 h1
    have h3 : 2 < Real.log (q z) / L := (lt_div_iff₀ hL0).2 h2
    refine Real.smoothTransition.zero_of_nonpos ?_
    simp only [hs]
    linarith
  have hsupp : tsupport χ ⊆ closedBall 0 ρ := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hz (hzero z (not_le.1 h))
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ) ((subset_tsupport _).trans hsupp)
  refine ⟨χ, hχs, hχc, fun z hz => ?_, ?_⟩
  · have h1 : q z ≤ 1 + r ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg z) hz 2
      simp only [hq]
      linarith
    have h2 : Real.log (q z) ≤ L :=
      (Real.log_le_log (hq0 z) h1).trans ((le_max_left _ _).trans (le_max_left _ _))
    have h3 : Real.log (q z) / L ≤ 1 := (div_le_one hL0).2 h2
    refine Real.smoothTransition.one_of_one_le ?_
    simp only [hs]
    linarith
  set c : ℝ := 8 * A ^ 2 / L ^ 2 with hc
  have hdir : ∀ z v : ℂ, ‖v‖ = 1 → fderiv ℝ χ z v ^ 2 ≤ 4 * A ^ 2 / L ^ 2 * (q z)⁻¹ := by
    intro z v hv
    have hqd : HasFDerivAt q (2 • innerSL ℝ z) z := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1
    have hsd : HasFDerivAt s (-(L⁻¹ • ((q z)⁻¹ • (2 • innerSL ℝ z)))) z := by
      have h := ((hqd.log (hq0 z).ne').const_mul L⁻¹).const_sub 3
      have e : s = fun y => 3 - L⁻¹ * Real.log (q y) := by
        funext y
        simp only [hs, div_eq_inv_mul]
      rw [e]
      exact h
    have hcd := ((cutS_contDiff (n := 2)).differentiable two_ne_zero (s z)).hasDerivAt
    have h := (hcd.comp_hasFDerivAt z hsd).fderiv
    have e : χ = cutS ∘ s := rfl
    rw [e, h]
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast
    have hin : |Inner.inner ℝ z v| ≤ ‖z‖ := by
      have := abs_real_inner_le_norm z v
      rwa [hv, mul_one] at this
    have h1 : Inner.inner ℝ z v ^ 2 ≤ q z := by
      have h2 := sq_le_sq' (abs_le.1 hin).1 (abs_le.1 hin).2
      simp only [hq]
      linarith
    have h3 : deriv cutS (s z) ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.1 (hA (s z)).1).1 (abs_le.1 (hA (s z)).1).2
    have h4 := mul_le_mul h3 h1 (sq_nonneg _) (sq_nonneg _)
    have hq' := hq0 z
    have e2 : (deriv cutS (s z) * -(L⁻¹ * ((q z)⁻¹ * (2 * Inner.inner ℝ z v)))) ^ 2
        = 4 / L ^ 2 * (q z)⁻¹ ^ 2 * (deriv cutS (s z) ^ 2 * Inner.inner ℝ z v ^ 2) := by ring
    have e3 : 4 * A ^ 2 / L ^ 2 * (q z)⁻¹ = 4 / L ^ 2 * (q z)⁻¹ ^ 2 * (A ^ 2 * q z) := by
      field_simp
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hbound : ∀ z, E χ z ≤ c * (closedBall (0 : ℂ) ρ).indicator (fun z => (1 + ‖z‖ ^ 2)⁻¹) z := by
    intro z
    by_cases hz : z ∈ closedBall (0 : ℂ) ρ
    · rw [indicator_of_mem hz]
      have h1 := hdir z 1 norm_one
      have h2 := hdir z I Complex.norm_I
      have e : c * (1 + ‖z‖ ^ 2)⁻¹ = 4 * A ^ 2 / L ^ 2 * (q z)⁻¹ + 4 * A ^ 2 / L ^ 2 * (q z)⁻¹ := by
        simp only [hc, hq]
        ring
      rw [e]
      exact add_le_add h1 h2
    · rw [indicator_of_notMem hz, mul_zero]
      have : fderiv ℝ χ z = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hz (hsupp (tsupport_fderiv_subset ℝ h))
      simp [E, this]
  have hint : Integrable fun z => c * (closedBall (0 : ℂ) ρ).indicator (fun z => (1 + ‖z‖ ^ 2)⁻¹) z := by
    refine Integrable.const_mul ?_ c
    refine (integrable_indicator_iff measurableSet_closedBall).2 ?_
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 ρ) (Continuous.continuousOn ?_)
    refine (continuous_const.add (continuous_norm.pow 2)).inv₀ fun z => ?_
    show (1 : ℝ) + ‖z‖ ^ 2 ≠ 0
    positivity
  refine (integral_mono_of_nonneg (Eventually.of_forall (E_nonneg χ)) hint (Eventually.of_forall hbound)).trans ?_
  rw [integral_const_mul, integral_inv_one_add_sq hρ0, hρ2, Real.log_exp]
  have e : c * (Real.pi * (2 * L)) = 16 * Real.pi * A ^ 2 / L := by
    rw [hc]
    field_simp
    ring
  rw [e, div_le_iff₀ hL0]
  have h1 : 16 * Real.pi * A ^ 2 / η ≤ L := le_max_right _ _
  rw [div_le_iff₀ hη] at h1
  linarith

/-- The increment of a smooth function, bounded through its energy along the segment. -/
theorem abs_sub_le_energy {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (x h : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    |u (x + h) - u x| ≤ ‖h‖ / 2 * ∫ t in (0 : ℝ)..1, (δ + E u (x + t • h) / δ) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (x + t • h)) (fderiv ℝ u (x + t • h) h) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    exact (hu.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1
  have hp : Continuous fun t : ℝ => x + t • h := by fun_prop
  have hc : Continuous fun t : ℝ => fderiv ℝ u (x + t • h) h :=
    (contDiff_dir hu (m := 1) (by norm_num) h).continuous.comp hp
  have hc2 : Continuous fun t : ℝ => ‖h‖ / 2 * (δ + E u (x + t • h) / δ) :=
    continuous_const.mul (continuous_const.add (((continuous_E hu).comp hp).div_const δ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero] at hftc
  rw [← hftc, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun t _ => ?_)
    (hc2.intervalIntegrable 0 1)
  set y := x + t • h
  have e : h = h.re • (1 : ℂ) + h.im • I := by
    apply Complex.ext <;> simp
  have h1 : fderiv ℝ u y h = h.re * fderiv ℝ u y 1 + h.im * fderiv ℝ u y I := by
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h2 : ‖h‖ ^ 2 = h.re ^ 2 + h.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  set S := Real.sqrt (E u y) with hS
  have hS2 : S ^ 2 = E u y := Real.sq_sqrt (E_nonneg u y)
  have h3 : |fderiv ℝ u y h| ≤ ‖h‖ * S := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, h2, hS2, h1, E]
    nlinarith [sq_nonneg (h.re * fderiv ℝ u y I - h.im * fderiv ℝ u y 1)]
  have h4 : S ≤ (δ + E u y / δ) / 2 := by
    rw [← hS2, le_div_iff₀ two_pos]
    have e2 : δ + S ^ 2 / δ - S * 2 = (S - δ) ^ 2 / δ := by
      field_simp
      ring
    have : 0 ≤ (S - δ) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
    linarith
  rw [Real.norm_eq_abs]
  refine h3.trans ((mul_le_mul_of_nonneg_left h4 (norm_nonneg h)).trans_eq ?_)
  ring

/-- If the energies of smooth functions on the larger disk tend to zero, then so do their increments in `L¹` on the
smaller one. -/
theorem tendsto_increments {u : ℕ → ℂ → ℝ} (hus : ∀ n, ContDiff ℝ 2 (u n)) (h : ℂ) (r : ℝ)
    (hE : ∀ ε > 0, ∀ᶠ n in atTop, ∫ x in closedBall (0 : ℂ) (r + ‖h‖), E (u n) x ≤ ε) :
    Tendsto (fun n => ∫ x in closedBall (0 : ℂ) r, |u n (x + h) - u n x|) atTop (𝓝 0) := by
  set V : ℝ := volume.real (closedBall (0 : ℂ) r) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ : ℝ := ε / (‖h‖ * (V + 1) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hE (δ ^ 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hc : Continuous (E (u n)) := continuous_E (hus n)
  have hunc : Continuous fun p : ℝ × ℂ => E (u n) (p.2 + p.1 • h) := hc.comp (by fun_prop)
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x in closedBall (0 : ℂ) r, E (u n) (x + t • h) ≤ δ ^ 2 := by
    intro t ht
    refine le_trans ?_ hn
    have hmp := measurePreserving_add_right (volume : Measure ℂ) (t • h)
    have he := (MeasurableEquiv.addRight (t • h)).measurableEmbedding
    have h3 := hmp.setIntegral_preimage_emb (by simpa using he) (E (u n)) ((fun x => x + t • h) '' closedBall 0 r)
    rw [preimage_image_eq _ (add_left_injective (t • h))] at h3
    rw [h3]
    refine setIntegral_mono_set (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 (r + ‖h‖)))
      (Eventually.of_forall fun x => E_nonneg _ _) (LE.le.eventuallyLE ?_)
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h4 := norm_add_le x (t • h)
    rw [norm_smul, Real.norm_of_nonneg ht.1] at h4
    have := mul_le_of_le_one_left (norm_nonneg h) ht.2
    linarith
  have hF : Continuous fun x : ℂ => ∫ t in (0 : ℝ)..1, (δ + E (u n) (x + t • h) / δ) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact continuous_const.add ((hc.comp (by fun_prop : Continuous fun p : ℂ × ℝ => p.1 + p.2 • h)).div_const δ)
  have h5 : ∫ x in closedBall (0 : ℂ) r, |u n (x + h) - u n x|
      ≤ ∫ x in closedBall (0 : ℂ) r, ‖h‖ / 2 * ∫ t in (0 : ℝ)..1, (δ + E (u n) (x + t • h) / δ) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_closedBall fun x _ => abs_sub_le_energy (hus n) x h hδ0
    · exact ((((hus n).continuous.comp (continuous_id.add continuous_const)).sub
        (hus n).continuous).abs).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
    · exact (continuous_const.mul hF).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
  have hswap : ∫ x in closedBall (0 : ℂ) r, (∫ t in (0 : ℝ)..1, (δ + E (u n) (x + t • h) / δ))
      = ∫ t in (0 : ℝ)..1, ∫ x in closedBall (0 : ℂ) r, (δ + E (u n) (x + t • h) / δ) := by
    refine (intervalIntegral_integral_swap ?_).symm
    rw [uIoc_of_le zero_le_one, Measure.prod_restrict]
    refine IntegrableOn.mono_set (t := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r) ?_
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
    exact (continuous_const.add (hunc.div_const δ)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall 0 r))
  have h6 : ∫ t in (0 : ℝ)..1, (∫ x in closedBall (0 : ℂ) r, (δ + E (u n) (x + t • h) / δ)) ≤ δ * V + δ := by
    have h7 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x in closedBall (0 : ℂ) r, (δ + E (u n) (x + t • h) / δ) ≤ δ * V + δ := by
      intro t ht
      have hi : IntegrableOn (fun x => E (u n) (x + t • h) / δ) (closedBall (0 : ℂ) r) :=
        ((hc.comp (continuous_id.add continuous_const)).div_const δ).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 r)
      have hδi : IntegrableOn (fun _ : ℂ => δ) (closedBall (0 : ℂ) r) volume :=
        integrableOn_const measure_closedBall_lt_top.ne
      rw [integral_add hδi hi, setIntegral_const, integral_div,
        smul_eq_mul, mul_comm, ← hV]
      have h8 : (∫ x in closedBall (0 : ℂ) r, E (u n) (x + t • h)) / δ ≤ δ := by
        rw [div_le_iff₀ hδ0, ← sq]
        exact hstep t ht
      linarith
    have hcont : Continuous fun t : ℝ => ∫ x in closedBall (0 : ℂ) r, (δ + E (u n) (x + t • h) / δ) :=
      continuous_parametric_integral_of_continuous (continuous_const.add (hunc.div_const δ))
        (isCompact_closedBall 0 r)
    have h9 := intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => δ * V + δ) volume 0 1) h7
    simpa using h9
  rw [integral_const_mul, hswap] at h5
  refine h5.trans_lt ((mul_le_mul_of_nonneg_left h6 (by positivity)).trans_lt ?_)
  have h10 : δ * (‖h‖ * (V + 1) + 1) = ε := by
    rw [hδ]
    field_simp
  have h11 : 0 ≤ ‖h‖ * (V + 1) := mul_nonneg (norm_nonneg _) (by linarith)
  have h12 : ‖h‖ / 2 * (δ * V + δ) = δ * (‖h‖ * (V + 1)) / 2 := by ring
  rw [h12]
  nlinarith [mul_nonneg hδ0.le h11]

/-- The energies of bounded smooth functions on a disk tend to zero if their Laplacians are bounded and converge to a
function with the sign of their limit. -/
theorem tendsto_energy {u S : ℕ → ℂ → ℝ} {w σ : ℂ → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hus : ∀ n, ContDiff ℝ 2 (u n))
    (huM : ∀ n x, |u n x| ≤ M) (hS1 : ∀ n x, |S n x| ≤ 1) (hlap : ∀ n x, lapC (u n) x = S n x)
    (hulim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (w x)))
    (hSlim : ∀ᵐ x, Tendsto (fun n => S n x) atTop (𝓝 (σ x))) (hsign : ∀ᵐ z, 0 ≤ w z * σ z) (R : ℝ) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∫ x in closedBall (0 : ℂ) R, E (u n) x ≤ ε := by
  intro ε hε
  obtain ⟨χ, hχ, hχc, hχ1, hχE⟩ := exists_cutoff R (η := ε / (8 * M ^ 2 + 1)) (by positivity)
  have h0 : ∀ z, z ∉ tsupport χ → χ z = 0 := fun z h => image_eq_zero_of_notMem_tsupport h
  have hχ2 : Integrable fun z => χ z ^ 2 :=
    (hχ.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hχc.isCompact fun z h => by simp [h0 z h])
  have hlim : Tendsto (fun n => ∫ z, χ z ^ 2 * u n z * S n z) atTop (𝓝 (∫ z, χ z ^ 2 * w z * σ z)) := by
    have hSm : ∀ n, AEStronglyMeasurable (S n) volume := by
      intro n
      have e : S n = lapC (u n) := funext fun x => (hlap n x).symm
      rw [e]
      exact (continuous_lapC (hus n)).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun z => χ z ^ 2 * M) (fun n => ?_) (hχ2.mul_const M)
      (fun n => Eventually.of_forall fun z => ?_) ?_
    · exact (((hχ.continuous.pow 2).mul (hus n).continuous).aestronglyMeasurable).mul (hSm n)
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := mul_le_mul (huM n z) (hS1 n z) (abs_nonneg _) hM0
      rw [mul_one] at h1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    · filter_upwards [hSlim] with z hz
      exact ((hulim z).const_mul _).mul hz
  have hpos : 0 ≤ ∫ z, χ z ^ 2 * w z * σ z := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hsign] with z hz
    show 0 ≤ χ z ^ 2 * w z * σ z
    rw [mul_assoc]
    exact mul_nonneg (sq_nonneg _) hz
  have h4 : 4 * M ^ 2 * ∫ z, E χ z ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hχE (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg M]
  filter_upwards [hlim.eventually_const_lt (show -(ε / 4) < ∫ z, χ z ^ 2 * w z * σ z by linarith)] with n hn
  have h1 := energy (hus n) (huM n) hχ hχc
  simp only [hlap] at h1
  have h2 : ∫ x in closedBall (0 : ℂ) R, E (u n) x ≤ ∫ z, χ z ^ 2 * E (u n) z := by
    have hi : Integrable fun z => χ z ^ 2 * E (u n) z :=
      ((hχ.continuous.pow 2).mul (continuous_E (hus n))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hχc.isCompact fun z h => by simp [h0 z h])
    have h3 : ∫ x in closedBall (0 : ℂ) R, E (u n) x = ∫ x in closedBall (0 : ℂ) R, χ x ^ 2 * E (u n) x := by
      refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
      show E (u n) x = χ x ^ 2 * E (u n) x
      rw [hχ1 x (mem_closedBall_zero_iff.1 hx), one_pow, one_mul]
    rw [h3]
    exact setIntegral_le_integral hi (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (E_nonneg _ _))
  linarith

/-- A bounded continuous function whose weak Laplacian is bounded and has the sign of the function is constant. -/
theorem eq_of_sign {w σ : ℂ → ℝ} {M : ℝ} (hw : Continuous w) (hb : ∀ z, |w z| ≤ M) (hσ : Measurable σ)
    (hσb : ∀ z, |σ z| ≤ 1) (hsign : ∀ᵐ z, 0 ≤ w z * σ z)
    (heq : ∀ φ, IsTest univ φ → ∫ z, w z * lapC φ z = ∫ z, σ z * φ z) (a b : ℂ) : w a = w b := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  set h : ℂ := b - a with hh
  set r : ℝ := ‖a‖ + 1 with hr
  have hr0 : 0 < r := by positivity
  set R : ℝ := r + ‖h‖ with hR
  set bmp : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (n + 2), 2 / (n + 2), by positivity, by
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      norm_num⟩ with hbmp
  have hrOut : Tendsto (fun n => (bmp n).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact h1.const_div_atTop 2
  have hrOut1 : ∀ n, (bmp n).rOut ≤ 1 := by
    intro n
    show 2 / ((n : ℝ) + 2) ≤ 1
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set k : ℕ → ℂ → ℝ := fun n => (bmp n).normed volume with hk
  have hks : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (k n) := fun n => (bmp n).contDiff_normed
  have hkc : ∀ n, HasCompactSupport (k n) := fun n => (bmp n).hasCompactSupport_normed
  set u : ℕ → ℂ → ℝ := fun n x => ∫ y, k n (x - y) * w y with hu
  set S : ℕ → ℂ → ℝ := fun n x => ∫ y, k n (x - y) * σ y with hS
  have hconv : ∀ (f : ℂ → ℝ) n x, ∫ y, k n (x - y) * f y = (k n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
    intro f n x
    rw [convolution_eq_swap]
    rfl
  have hus : ∀ n, ContDiff ℝ 2 (u n) := by
    intro n
    have e : u n = (k n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) := funext fun x => hconv w n x
    rw [e]
    exact (hkc n).contDiff_convolution_left _ ((hks n).of_le (WithTop.coe_le_coe.2 le_top)) hw.locallyIntegrable
  have hki : ∀ n, Integrable (k n) := fun n => (bmp n).integrable_normed
  have hk1 : ∀ n x, ∫ y, k n (x - y) = 1 := fun n x => by
    rw [integral_sub_left_eq_self (k n) volume x]
    exact (bmp n).integral_normed
  have hk0 : ∀ n x, 0 ≤ k n x := fun n x => (bmp n).nonneg_normed x
  -- bounds
  have hbound : ∀ (f : ℂ → ℝ) (C : ℝ), (∀ y, |f y| ≤ C) → ∀ n x, |∫ y, k n (x - y) * f y| ≤ C := by
    intro f C hf n x
    have h1 : ∫ y, k n (x - y) * C = C := by rw [integral_mul_const, hk1, one_mul]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (((hki n).comp_sub_left x).mul_const C) (Eventually.of_forall fun y => ?_)).trans_eq h1
    rw [norm_mul, Real.norm_of_nonneg (hk0 _ _)]
    exact mul_le_mul_of_nonneg_left (hf y) (hk0 _ _)
  have huM : ∀ n x, |u n x| ≤ M := fun n x => hbound w M hb n x
  have hS1 : ∀ n x, |S n x| ≤ 1 := fun n x => hbound σ 1 hσb n x
  -- the equation for the mollifications
  have hsupp : ∀ n (x : ℂ), tsupport (fun y => k n (x - y)) ⊆ closedBall x (bmp n).rOut := by
    intro n x
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have h1 : x - y ∈ Function.support (k n) := hy
    rw [hk] at h1
    simp only [(bmp n).support_normed_eq, mem_ball_zero_iff] at h1
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact h1.le
  have hlap : ∀ n x, lapC (u n) x = S n x := by
    intro n x
    set N : ℝ := ‖x‖ + 3 with hN
    set g : ℂ → ℝ := (closedBall (0 : ℂ) N).indicator w with hg
    have hgi : Integrable g := (integrable_indicator_iff measurableSet_closedBall).2
      (hw.continuousOn.integrableOn_compact (isCompact_closedBall 0 N))
    have hmem : ∀ y z : ℂ, ‖y‖ ≤ ‖x‖ + 1 → z ∈ closedBall y (bmp n).rOut → z ∈ closedBall (0 : ℂ) N := by
      intro y z hy hz
      rw [mem_closedBall] at hz
      rw [mem_closedBall_zero_iff]
      have h1 : ‖z‖ ≤ ‖y‖ + dist z y := by
        rw [dist_eq_norm]
        have := norm_add_le y (z - y)
        rwa [add_sub_cancel] at this
      have := hrOut1 n
      linarith
    have hev : u n =ᶠ[𝓝 x] fun y => ∫ z, k n (y - z) * g z := by
      filter_upwards [ball_mem_nhds x one_pos] with y hy
      have hy' : ‖y‖ ≤ ‖x‖ + 1 := by
        rw [mem_ball, dist_eq_norm] at hy
        have := norm_add_le x (y - x)
        rw [add_sub_cancel] at this
        linarith
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show k n (y - z) * w z = k n (y - z) * g z
      by_cases hz : z ∈ tsupport fun z => k n (y - z)
      · rw [hg, indicator_of_mem (hmem y z hy' (hsupp n y hz))]
      · have h0 : k n (y - z) = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => k n (y - z)) hz
        rw [h0, zero_mul, zero_mul]
    have hlc : lapC (u n) x = lapC (fun y => ∫ z, k n (y - z) * g z) x := by
      unfold lapC
      rw [hev.fderiv.fderiv_eq]
    have htest : IsTest univ fun y => k n (x - y) :=
      ⟨(hks n).comp (contDiff_const.sub contDiff_id),
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (bmp n).rOut)
          ((subset_tsupport _).trans (hsupp n x)), subset_univ _⟩
    have h1 : lapC (u n) x = ∫ y, w y * lapC (fun y => k n (x - y)) y := by
      rw [hlc, lapC_conv (hkc n) (hks n) hgi]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hl : lapC (k n) (x - y) = lapC (fun y => k n (x - y)) y :=
        (lapC_reflect ((hks n).of_le (WithTop.coe_le_coe.2 le_top)) x y).symm
      show lapC (k n) (x - y) * g y = w y * lapC (fun y => k n (x - y)) y
      rw [hl]
      by_cases hy : y ∈ tsupport fun y => k n (x - y)
      · rw [hg, indicator_of_mem (hmem x y (by linarith) (hsupp n x hy)), mul_comm]
      · rw [lapC_of_notMem_tsupport hy, zero_mul, mul_zero]
    rw [h1, heq _ htest, hS]
    simp only [mul_comm]
  -- limits
  have hulim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (w x)) := by
    intro x
    have h1 := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) (φ := bmp) hrOut hw x
    exact h1.congr fun n => (hconv w n x).symm
  have hSlim : ∀ᵐ x, Tendsto (fun n => S n x) atTop (𝓝 (σ x)) := by
    have hli : LocallyIntegrable σ volume :=
      (locallyIntegrable_const (1 : ℝ)).mono hσ.aestronglyMeasurable
        (Eventually.of_forall fun z => by simpa using hσb z)
    have h1 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) (φ := bmp) (K := 2) hrOut
      (Eventually.of_forall fun n => by
        show 2 / ((n : ℝ) + 2) ≤ 2 * (1 / ((n : ℝ) + 2))
        rw [mul_one_div]) hli
    filter_upwards [h1] with x hx
    refine hx.congr fun n => ?_
    exact (hconv σ n x).symm
  -- the energy on a disk tends to zero
  have hE : ∀ ε > 0, ∀ᶠ n in atTop, ∫ x in closedBall (0 : ℂ) R, E (u n) x ≤ ε :=
    tendsto_energy hM0 hus huM hS1 hlap hulim hSlim hsign R
  -- hence the increments vanish
  have hinc : ∫ x in closedBall (0 : ℂ) r, |w (x + h) - w x| = 0 := by
    have h1 : Tendsto (fun n => ∫ x in closedBall (0 : ℂ) r, |u n (x + h) - u n x|) atTop
        (𝓝 (∫ x in closedBall (0 : ℂ) r, |w (x + h) - w x|)) := by
      haveI : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) r)) :=
        isFiniteMeasure_restrict.2 (measure_closedBall_lt_top.ne)
      refine tendsto_integral_of_dominated_convergence (fun _ => 2 * M) (fun n => ?_) (integrable_const _)
        (fun n => Eventually.of_forall fun x => ?_) ?_
      · exact ((((hus n).continuous.comp (continuous_id.add continuous_const)).sub (hus n).continuous).abs).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_abs]
        refine (abs_sub _ _).trans ?_
        have := huM n (x + h)
        have := huM n x
        linarith
      · exact Eventually.of_forall fun x => ((hulim _).sub (hulim _)).abs
    have h2 : Tendsto (fun n => ∫ x in closedBall (0 : ℂ) r, |u n (x + h) - u n x|) atTop (𝓝 0) :=
      tendsto_increments hus h r hE
    exact tendsto_nhds_unique h1 h2
  have hae : (fun x => |w (x + h) - w x|) =ᵐ[volume.restrict (ball (0 : ℂ) r)] 0 := by
    have hc : Continuous fun x => |w (x + h) - w x| :=
      ((hw.comp (continuous_id.add continuous_const)).sub hw).abs
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _)
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r))).1 hinc
    exact ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall h1
  have heqon := Measure.eqOn_open_of_ae_eq hae isOpen_ball
    (((hw.comp (continuous_id.add continuous_const)).sub hw).abs).continuousOn continuousOn_const
  have ha : a ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    linarith
  have h1 : |w (a + h) - w a| = 0 := heqon ha
  rw [abs_eq_zero, sub_eq_zero, hh, add_sub_cancel] at h1
  exact h1.symm

end Limit

/-- The weak Laplacian of `(d₊)²/2` is the indicator of the upper half plane. -/
theorem weak_sq_half {φ : ℂ → ℝ} (hφ : IsTest univ φ) :
    ∫ z, max z.im 0 ^ 2 / 2 * lapC φ z = ∫ z, {z : ℂ | 0 < z.im}.indicator 1 z * φ z := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.smooth.of_le (WithTop.coe_le_coe.2 le_top)
  set F : ℂ → ℝ := fun z => max z.im 0 ^ 2 / 2 with hF
  set G : ℂ → ℝ := fun z => max z.im 0 with hG
  have hsq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => max t 0 ^ 2 / 2) (max t 0) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [max_eq_right ht.le]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [max_eq_right (mem_Iio.1 hs).le]
    · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div]
      have h1 : (fun s : ℝ => max s 0 ^ 2 / 2) =O[𝓝 0] fun s : ℝ => s ^ 2 := by
        refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
        rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
        have h2 : max s 0 ^ 2 ≤ s ^ 2 := by
          rcases le_total s 0 with hs | hs
          · rw [max_eq_right hs]
            simpa using sq_nonneg s
          · rw [max_eq_left hs]
        have := sq_nonneg s
        linarith
      exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
    · rw [max_eq_left ht.le]
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_left (mem_Ioi.1 hs).le]
  have hFd : ∀ z, HasFDerivAt F (G z • imCLM) z := fun z => (hsq z.im).comp_hasFDerivAt z imCLM.hasFDerivAt
  have hGlip : LipschitzWith 1 G := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← sub_im]
    exact abs_im_le_norm _
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun z => (hFd z).continuousAt
  have hc1 : ∀ v : ℂ, ContDiff ℝ 1 fun z => fderiv ℝ φ z v := fun v =>
    Reflection.contDiff_dir hφ2 (by norm_num) v
  have hcs : ∀ v : ℂ, HasCompactSupport fun z => fderiv ℝ φ z v := fun v => hφ.compact.fderiv_apply ℝ v
  have hc2 : ∀ v : ℂ, Continuous fun z => fderiv ℝ (fun y => fderiv ℝ φ y v) z v := fun v =>
    (Reflection.contDiff_dir (hc1 v) (m := 0) (by norm_num) v).continuous
  have hI2 : ∀ v : ℂ, Integrable fun z => F z * fderiv ℝ (fun y => fderiv ℝ φ y v) z v := fun v =>
    (hFc.mul (hc2 v)).integrable_of_hasCompactSupport (((hcs v).fderiv_apply ℝ v).mul_left)
  have hI1 : ∀ v : ℂ, Integrable fun z => G z * fderiv ℝ φ z v := fun v =>
    (hGlip.continuous.mul (hc1 v).continuous).integrable_of_hasCompactSupport (hcs v).mul_left
  have step1 : ∀ v : ℂ, ∫ z, F z * fderiv ℝ (fun y => fderiv ℝ φ y v) z v = -∫ z, G z * v.im * fderiv ℝ φ z v := by
    intro v
    have e : (fun z => fderiv ℝ F z v * fderiv ℝ φ z v) = fun z => G z * v.im * fderiv ℝ φ z v := by
      funext z
      rw [(hFd z).fderiv]
      simp
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v) (f := F)
      (g := fun y => fderiv ℝ φ y v) ?_ (hI2 v)
      ((hFc.mul (hc1 v).continuous).integrable_of_hasCompactSupport (hcs v).mul_left)
      (fun z _ => (hFd z).differentiableAt) (fun z _ => (hc1 v).differentiable one_ne_zero z)
    · rw [h, e]
    · rw [e]
      refine ((hI1 v).const_mul v.im).congr (Eventually.of_forall fun z => ?_)
      ring
  have h1 : ∫ z, F z * fderiv ℝ (fun y => fderiv ℝ φ y 1) z 1 = 0 := by
    rw [step1]
    simp
  have h2 : ∫ z, F z * fderiv ℝ (fun y => fderiv ℝ φ y I) z I = ∫ z, {z : ℂ | 0 < z.im}.indicator 1 z * φ z := by
    rw [step1]
    have hφl : ContDiff ℝ 1 φ := hφ2.of_le (by norm_num)
    obtain ⟨D, hD⟩ := hφl.lipschitzWith_of_hasCompactSupport hφ.compact one_ne_zero
    have h := hGlip.integral_lineDeriv_mul_eq (μ := volume) hD hφ.compact I
    have e1 : ∫ z, lineDeriv ℝ G z I * φ z = ∫ z, {z : ℂ | 0 < z.im}.indicator 1 z * φ z := by
      have hax : ∀ᵐ z : ℂ, z.im ≠ 0 := by
        have h1 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
          rw [ae_iff]
          have e : {p : ℝ × ℝ | ¬p.2 ≠ 0} = univ ×ˢ {0} := by
            ext p
            simp
          rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
        exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h1
      refine integral_congr_ae ?_
      filter_upwards [hax] with z hz
      congr 1
      have hline : Continuous fun t : ℝ => z.im + t := by fun_prop
      have hg : ∀ t : ℝ, G (z + t • I) = max (z.im + t) 0 := fun t => by simp [hG]
      unfold lineDeriv
      simp only [hg]
      rcases lt_or_gt_of_ne hz with h | h
      · rw [indicator_of_notMem (show z ∉ {z : ℂ | 0 < z.im} from h.not_gt)]
        refine HasDerivAt.deriv ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
        filter_upwards [(hline.tendsto 0).eventually_lt_const (show z.im + 0 < 0 by linarith)] with t ht
        exact max_eq_right ht.le
      · rw [indicator_of_mem (show z ∈ {z : ℂ | 0 < z.im} from h), Pi.one_apply]
        refine HasDerivAt.deriv (((hasDerivAt_id (0 : ℝ)).const_add z.im).congr_of_eventuallyEq ?_)
        filter_upwards [(hline.tendsto 0).eventually_const_lt (show 0 < z.im + 0 by linarith)] with t ht
        exact max_eq_left ht.le
    have e2 : ∫ z, lineDeriv ℝ φ z (-I) * G z = -∫ z, G z * I.im * fderiv ℝ φ z I := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show lineDeriv ℝ φ z (-I) * G z = -(G z * I.im * fderiv ℝ φ z I)
      rw [(hφ2.differentiable two_ne_zero z).lineDeriv_eq_fderiv, map_neg, I_im]
      ring
    rw [← e2, ← h, e1]
  have e : (fun z => F z * lapC φ z) = fun z => F z * fderiv ℝ (fun y => fderiv ℝ φ y 1) z 1
      + F z * fderiv ℝ (fun y => fderiv ℝ φ y I) z I := by
    funext z
    rw [Reflection.lapC_eq_dir hφ2, mul_add]
  rw [e, integral_add (hI2 1) (hI2 I), h1, h2, zero_add]

theorem LimitUnique_holds : LimitUnique := by
  intro f ρ hl z
  obtain ⟨M, hM⟩ := hl.close
  set H : Set ℂ := {z | 0 < z.im} with hH
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  set w : ℂ → ℝ := fun z => f z - max z.im 0 ^ 2 / 2 with hw
  set σ : ℂ → ℝ := fun z => ρ z - H.indicator 1 z with hσ
  have hF : Continuous fun z : ℂ => max z.im 0 ^ 2 / 2 := by fun_prop
  have hwc : Continuous w := hl.cont.sub hF
  have h01 : ∀ z, (0 : ℝ) ≤ H.indicator 1 z ∧ H.indicator (1 : ℂ → ℝ) z ≤ 1 := by
    intro z
    by_cases h : z ∈ H
    · simp [h]
    · simp [h]
  have key := Limit.eq_of_sign (w := w) (σ := σ) (M := M) hwc hM
    (hl.meas.sub (measurable_const.indicator hHm)) (fun z => by
      rw [abs_le]
      have := hl.density z
      have := h01 z
      constructor <;> simp only [hσ] <;> linarith [this.1, this.2]) ?_ ?_ z (-2 * I)
  · have h0 : w (-2 * I) = 0 := by
      have h1 : (-2 * I : ℂ).im = -2 := by simp
      simp only [hw, hl.zero _ (show (-2 * I : ℂ).im < -1 by rw [h1]; norm_num), h1]
      norm_num
    rw [h0] at key
    simp only [hw] at key
    linarith
  · filter_upwards [hl.full] with y hy
    have hρ := hl.density y
    have hf := hl.nonneg y
    rcases lt_trichotomy (w y) 0 with h | h | h
    · have him : y ∈ H := by
        by_contra hc
        have h1 : max y.im 0 = 0 := max_eq_right (not_lt.1 hc)
        simp only [hw, h1] at h
        linarith
      have : σ y ≤ 0 := by
        simp only [hσ, indicator_of_mem him, Pi.one_apply]
        linarith [hρ.2]
      exact mul_nonneg_of_nonpos_of_nonpos h.le this
    · rw [h, zero_mul]
    · have h1 : ρ y = 1 := by
        refine hy ?_
        simp only [hw] at h
        have := sq_nonneg (max y.im 0)
        linarith
      have : 0 ≤ σ y := by
        simp only [hσ, h1]
        linarith [(h01 y).2]
      exact mul_nonneg h.le this
  · intro φ hφ
    have hφ2 : ContDiff ℝ 2 φ := hφ.smooth.of_le (WithTop.coe_le_coe.2 le_top)
    have hlc : HasCompactSupport (lapC φ) :=
      HasCompactSupport.intro hφ.compact fun y hy => Reflection.lapC_of_notMem_tsupport hy
    have hi1 : Integrable fun y => f y * lapC φ y :=
      (hl.cont.mul (Reflection.continuous_lapC hφ2)).integrable_of_hasCompactSupport hlc.mul_left
    have hi2 : Integrable fun y => max y.im 0 ^ 2 / 2 * lapC φ y :=
      (hF.mul (Reflection.continuous_lapC hφ2)).integrable_of_hasCompactSupport hlc.mul_left
    have hφi : Integrable φ := hφ2.continuous.integrable_of_hasCompactSupport hφ.compact
    have hi3 : Integrable fun y => ρ y * φ y :=
      hφi.bdd_mul (c := 1) hl.meas.aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hl.density y).1]
        exact (hl.density y).2)
    have hi4 : Integrable fun y => H.indicator 1 y * φ y :=
      hφi.bdd_mul (c := 1) (measurable_const.indicator hHm).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h01 y).1]
        exact (h01 y).2)
    simp only [hw, hσ, sub_mul]
    rw [integral_sub hi1 hi2, integral_sub hi3 hi4, hl.equation φ hφ, weak_sq_half hφ]

end AlignedRotor

