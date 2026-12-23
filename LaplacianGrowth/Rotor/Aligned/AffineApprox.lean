import LaplacianGrowth.Rotor.Aligned.Representation
import LaplacianGrowth.Rotor.Aligned.Direction
import LaplacianGrowth.Rotor.Aligned.RootDefs

/-!
# A common affine approximation

In the chart at `y` the function `w` is the real part of `𝒞 b + Φ₁ + Φ₂`. The weak estimate, used at the scale
`R = 20 s m^α`, makes `𝒞 b` affine on the box of side `s`, and the stream function of the chart at one point serves all
base points, since two of them differ by a constant.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory Metric Filter
open scoped Topology

namespace Affine

open Represent

/-! ### The cost and the gain -/

theorem one_le_cost {r s : ℝ} (ν : ℂ) (hr : 0 ≤ r) (hs : 0 ≤ s) : 1 ≤ cost r ν s := by
  refine Direction.le_cost r ν s 1 fun v hv => ?_
  have h1 := Direction.one_le_zdNorm v hv
  have h2 : 0 ≤ s * distZ (proj ν (toC v)) := mul_nonneg hs (Direction.distZ_nonneg _)
  have h3 : 0 ≤ s ^ 2 / r := div_nonneg (sq_nonneg _) hr
  linarith

theorem cost_mono {r s R : ℝ} (ν : ℂ) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : s ≤ R) : cost r ν s ≤ cost r ν R := by
  refine Direction.le_cost r ν R _ fun v hv => (Direction.cost_le r ν s hs v hv).trans ?_
  exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs h 2) hr)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (Direction.distZ_nonneg _)))

theorem one_le_gain {r D s : ℝ} (ν : ℂ) (hD : 1 ≤ D) (hDs : D ^ 2 ≤ s) (hsr : s ≤ r) : 1 ≤ gain 2 r D ν s := by
  have hD2 : 0 < D ^ 2 := by positivity
  have hs : 0 < s := lt_of_lt_of_le hD2 hDs
  refine le_min (one_le_cost ν (by linarith) hs.le) (le_min ?_ ?_)
  · rwa [le_div_iff₀ hD2, one_mul]
  · rwa [le_div_iff₀ hs, one_mul]

theorem gain_scale {r D s R : ℝ} (ν : ℂ) (hD : 1 ≤ D) (hDs : D ^ 2 ≤ s) (hsr : s ≤ r) (h : s ≤ R) :
    gain 2 r D ν s * (s / R) ≤ gain 2 r D ν R := by
  have hD2 : 0 < D ^ 2 := by positivity
  have hs : 0 < s := lt_of_lt_of_le hD2 hDs
  have hR : 0 < R := lt_of_lt_of_le hs h
  have h1 := one_le_gain ν hD hDs hsr
  have h0 : 0 ≤ gain 2 r D ν s := by linarith
  have hq : s / R ≤ 1 := (div_le_one hR).2 h
  have hq0 : 0 ≤ s / R := (div_pos hs hR).le
  have low : gain 2 r D ν s * (s / R) ≤ gain 2 r D ν s := mul_le_of_le_one_right h0 hq
  refine le_min ?_ (le_min ?_ ?_)
  · exact low.trans ((min_le_left _ _).trans (cost_mono ν (by linarith) hs.le h))
  · exact low.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (div_le_div_of_nonneg_right h hD2.le))
  · have a : gain 2 r D ν s ≤ r / s := (min_le_right _ _).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right a hq0
    have e : r / s * (s / R) = r / R := by field_simp
    linarith

/-! ### The Cauchy transform -/

theorem integrable_kernel {K ρ : ℝ} {b : ℂ → ℂ} (hb : IsField K ρ b) (ζ : ℂ) :
    Integrable fun ξ => b ξ / (ζ - ξ) := by
  have loc : LocallyIntegrable (fun η : ℂ => η⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ ?_ ?_
    · rw [Complex.finrank_real_complex]; norm_num
    · rw [Complex.finrank_real_complex]; norm_num
    · exact Eventually.of_forall fun x => by rw [norm_inv, Real.rpow_neg_one, one_mul]
    · exact measurable_inv.aestronglyMeasurable
  have hg : Integrable ((closedBall (0 : ℂ) (‖ζ‖ + ρ)).indicator fun η : ℂ => η⁻¹) :=
    (loc.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
  have h := (hg.comp_sub_left ζ).bdd_mul (c := K) hb.meas hb.bound
  refine h.congr (Eventually.of_forall fun ξ => ?_)
  by_cases hξ : b ξ = 0
  · simp [hξ]
  have hξρ : ‖ξ‖ < ρ := lt_of_not_ge fun hc => hξ (hb.support ξ hc)
  have hm : ζ - ξ ∈ closedBall (0 : ℂ) (‖ζ‖ + ρ) := by
    rw [mem_closedBall_zero_iff]
    exact (norm_sub_le _ _).trans (by linarith)
  simp only [indicator_of_mem hm, div_eq_mul_inv]

theorem cauchy_shift (b : ℂ → ℂ) (ζ τ : ℂ) : cauchy b (ζ + τ) = cauchy (fun ξ => b (ξ + τ)) ζ := by
  unfold cauchy
  congr 1
  rw [← integral_add_right_eq_self (fun ξ => b ξ / (ζ + τ - ξ)) τ]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [add_sub_add_right_eq_sub]

/-- The Cauchy transform of a bounded field which vanishes in a disk is holomorphic there. -/
theorem differentiableOn_cauchy {K ρ₁ ρ₂ r₀ : ℝ} {β : ℂ → ℂ} (hm : AEStronglyMeasurable β volume)
    (hb : ∀ᵐ ξ, ‖β ξ‖ ≤ K) (h0 : ∀ ξ, ‖ξ‖ < ρ₁ → β ξ = 0) (h2 : ∀ ξ, ρ₂ ≤ ‖ξ‖ → β ξ = 0) (hr : r₀ < ρ₁) :
    DifferentiableOn ℂ (cauchy β) (ball 0 r₀) := by
  have hK : 0 ≤ K := by
    obtain ⟨ξ, h⟩ := hb.exists
    exact (norm_nonneg _).trans h
  intro ζ₀ hζ₀
  have gap : ∀ ζ ∈ ball (0 : ℂ) r₀, ∀ ξ, β ξ ≠ 0 → ρ₁ - r₀ ≤ ‖ζ - ξ‖ := by
    intro ζ hζ ξ hξ
    have h1 : ρ₁ ≤ ‖ξ‖ := le_of_not_gt fun h => hξ (h0 ξ h)
    rw [mem_ball_zero_iff] at hζ
    have := norm_sub_norm_le ξ ζ
    rw [norm_sub_rev] at this
    linarith
  set F : ℂ → ℂ → ℂ := fun ζ ξ => β ξ / (ζ - ξ) with hF
  set F' : ℂ → ℂ → ℂ := fun ζ ξ => -β ξ / (ζ - ξ) ^ 2 with hF'
  set B : ℂ → ℝ := (closedBall (0 : ℂ) ρ₂).indicator fun _ => K / (ρ₁ - r₀) ^ 2 with hB
  have gpos : 0 < ρ₁ - r₀ := by linarith
  have supp : ∀ ξ, β ξ ≠ 0 → ξ ∈ closedBall (0 : ℂ) ρ₂ := fun ξ hξ => by
    rw [mem_closedBall_zero_iff]
    exact le_of_lt (lt_of_not_ge fun h => hξ (h2 ξ h))
  have meas : ∀ ζ : ℂ, AEStronglyMeasurable (F ζ) volume := fun ζ => by
    simp only [hF, div_eq_mul_inv]
    exact hm.mul (measurable_const.sub measurable_id).inv.aestronglyMeasurable
  have meas' : AEStronglyMeasurable (F' ζ₀) volume := by
    simp only [hF', div_eq_mul_inv]
    exact hm.neg.mul ((measurable_const.sub measurable_id).pow_const 2).inv.aestronglyMeasurable
  have int0 : Integrable (F ζ₀) := by
    have hg : Integrable ((closedBall (0 : ℂ) ρ₂).indicator fun _ => K / (ρ₁ - r₀)) :=
      (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    refine hg.mono' (meas ζ₀) (hb.mono fun ξ h => ?_)
    by_cases hξ : β ξ = 0
    · simp only [hF, hξ, zero_div, norm_zero]
      exact indicator_nonneg (fun _ _ => div_nonneg hK gpos.le) _
    rw [indicator_of_mem (supp ξ hξ), hF]
    simp only [norm_div]
    exact div_le_div₀ hK h gpos (gap ζ₀ hζ₀ ξ hξ)
  have bound : ∀ᵐ ξ, ∀ ζ ∈ ball (0 : ℂ) r₀, ‖F' ζ ξ‖ ≤ B ξ := by
    refine hb.mono fun ξ h ζ hζ => ?_
    by_cases hξ : β ξ = 0
    · simp only [hF', hξ, neg_zero, zero_div, norm_zero]
      exact indicator_nonneg (fun _ _ => div_nonneg hK (sq_nonneg _)) _
    rw [hB, indicator_of_mem (supp ξ hξ), hF']
    simp only [norm_div, norm_neg, norm_pow]
    exact div_le_div₀ hK h (pow_pos gpos 2) (pow_le_pow_left₀ gpos.le (gap ζ hζ ξ hξ) 2)
  have Bint : Integrable B :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  have diff : ∀ᵐ ξ, ∀ ζ ∈ ball (0 : ℂ) r₀, HasDerivAt (fun z => F z ξ) (F' ζ ξ) ζ := by
    refine Eventually.of_forall fun ξ ζ hζ => ?_
    by_cases hξ : β ξ = 0
    · simp only [hF, hF', hξ, zero_div, neg_zero]
      exact hasDerivAt_const _ _
    have ne : ζ - ξ ≠ 0 := by
      intro h
      have := gap ζ hζ ξ hξ
      rw [h, norm_zero] at this
      linarith
    have d := ((hasDerivAt_id ζ).sub_const ξ).inv ne
    have d' := d.const_mul (β ξ)
    have e : β ξ * (-1 / (id ζ - ξ) ^ 2) = F' ζ ξ := by
      simp only [hF', id]; ring
    rw [e] at d'
    refine d'.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [hF, div_eq_mul_inv]
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := ζ₀) (bound := B)
    (isOpen_ball.mem_nhds hζ₀) (Eventually.of_forall meas) int0 meas' bound Bint diff).2
  refine DifferentiableAt.differentiableWithinAt ?_
  exact (key.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)).differentiableAt

/-- A holomorphic function with vanishing real part on a convex open set is constant. -/
theorem const_of_re_zero {S : Set ℂ} {F : ℂ → ℂ} (hS : IsOpen S) (hc : Convex ℝ S) (hF : DifferentiableOn ℂ F S)
    (hre : ∀ z ∈ S, (F z).re = 0) {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) : F z = F w := by
  refine hS.is_const_of_deriv_eq_zero hc.isPreconnected hF (fun x hx => ?_) hz hw
  have d : HasDerivAt F (deriv F x) x := (hF.differentiableAt (hS.mem_nhds hx)).hasDerivAt
  have along : ∀ v : ℂ, (deriv F x * v).re = 0 := by
    intro v
    have l : HasDerivAt (fun t : ℝ => x + (t : ℂ) * v) v 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add x
      simpa using this
    have d0 : HasDerivAt F (deriv F x) (x + ((0 : ℝ) : ℂ) * v) := by simpa using d
    have c := d0.comp (0 : ℝ) l
    have r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) c
    have ev : ∀ᶠ t : ℝ in 𝓝 0, x + (t : ℂ) * v ∈ S := by
      have cont : Continuous fun t : ℝ => x + (t : ℂ) * v := by fun_prop
      exact cont.continuousAt.preimage_mem_nhds (by simpa using hS.mem_nhds hx)
    have z : HasDerivAt (⇑Complex.reCLM ∘ F ∘ fun t : ℝ => x + (t : ℂ) * v) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (ev.mono fun t ht => ?_)
      exact hre _ ht
    exact r.unique z
  have a := along 1
  have b := along Complex.I
  rw [mul_one] at a
  rw [Complex.mul_I_re, neg_eq_zero] at b
  exact Complex.ext a b

/-! ### The field against tests -/

theorem integrable_test_mul {K ρ : ℝ} {b : ℂ → ℂ} (hb : IsField K ρ b) {φ : ℂ → ℝ} (hφ : Continuous φ) {R : ℝ}
    (hs : tsupport φ ⊆ closedBall 0 R) : Integrable fun ζ => (φ ζ : ℂ) * b ζ := by
  have hc : HasCompactSupport φ := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport _) hs
  have i : Integrable fun ζ => (φ ζ : ℂ) := (hφ.integrable_of_hasCompactSupport hc).ofReal
  exact i.mul_bdd (c := K) hb.meas hb.bound

theorem gradC_conj_norm {φ : ℂ → ℝ} (hφ : Differentiable ℝ φ) (z : ℂ) :
    ‖gradC (fun w => φ (starRingEnd ℂ w)) z‖ = ‖gradC φ (starRingEnd ℂ z)‖ := by
  have d : HasFDerivAt (fun w => φ (starRingEnd ℂ w))
      ((fderiv ℝ φ (starRingEnd ℂ z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
    have a : HasFDerivAt φ (fderiv ℝ φ (starRingEnd ℂ z)) (Complex.conjCLE z) := (hφ _).hasFDerivAt
    exact a.comp z (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  have e : gradC (fun w => φ (starRingEnd ℂ w)) z = starRingEnd ℂ (gradC φ (starRingEnd ℂ z)) := by
    have c1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := by simp
    have cI : (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I = -Complex.I := by simp
    unfold gradC
    rw [d.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, c1, cI, map_neg]
    apply Complex.ext <;> simp
  rw [e, Complex.norm_conj]

/-- The integral of a test against the reflected field is two integrals over the upper half plane. -/
theorem reflected_test {G : Agg} {y : ℂ} {K ρ R δ : ℝ} (hf : IsField K ρ (G.reflected y ρ)) (hR : 2 * R < ρ)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ closedBall 0 (2 * R))
    (w1 : ‖∫ ζ in {ζ : ℂ | 0 < ζ.im}, (φ ζ : ℂ) * G.chartField y ζ‖ ≤ δ)
    (w2 : ‖∫ ζ in {ζ : ℂ | 0 < ζ.im}, (φ (starRingEnd ℂ ζ) : ℂ) * G.chartField y ζ‖ ≤ δ) :
    ‖∫ ζ, (φ ζ : ℂ) * G.reflected y ρ ζ‖ ≤ 2 * δ := by
  set b := G.reflected y ρ with hb
  set U : Set ℂ := {ζ : ℂ | 0 < ζ.im} with hU
  set L : Set ℂ := {ζ : ℂ | ζ.im < 0} with hL
  have mU : MeasurableSet U := measurableSet_lt measurable_const Complex.measurable_im
  have mL : MeasurableSet L := measurableSet_lt Complex.measurable_im measurable_const
  set f : ℂ → ℂ := fun ζ => (φ ζ : ℂ) * b ζ with hfdef
  have hfi : Integrable f := integrable_test_mul hf hφ.continuous hs
  have split : ∫ ζ, f ζ = (∫ ζ, U.indicator f ζ) + ∫ ζ, L.indicator f ζ := by
    rw [← integral_add (hfi.indicator mU) (hfi.indicator mL)]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rcases lt_trichotomy ζ.im 0 with h | h | h
    · rw [indicator_of_notMem (show ζ ∉ U from fun c => lt_asymm h c), indicator_of_mem (show ζ ∈ L from h),
        zero_add]
    · have : b ζ = 0 := by
        simp only [hb, Agg.reflected, h, lt_irrefl, if_false, ite_self]
      rw [indicator_of_notMem (show ζ ∉ U from fun c => by simp [hU, h] at c),
        indicator_of_notMem (show ζ ∉ L from fun c => by simp [hL, h] at c)]
      simp [hfdef, this]
    · rw [indicator_of_mem (show ζ ∈ U from h), indicator_of_notMem (show ζ ∉ L from fun c => lt_asymm h c),
        add_zero]
  have inside : ∀ ζ : ℂ, 0 < ζ.im → ‖ζ‖ ≤ 2 * R → b ζ = G.chartField y ζ := by
    intro ζ h1 h2
    have : ‖ζ‖ < ρ := lt_of_le_of_lt h2 hR
    simp only [hb, Agg.reflected, if_pos this, if_pos h1]
  have zero : ∀ ζ : ℂ, φ ζ ≠ 0 → ‖ζ‖ ≤ 2 * R := fun ζ h => by
    have := hs (subset_tsupport φ h)
    rwa [mem_closedBall_zero_iff] at this
  have up : ∫ ζ, U.indicator f ζ = ∫ ζ in U, (φ ζ : ℂ) * G.chartField y ζ := by
    rw [integral_indicator mU]
    refine setIntegral_congr_fun mU fun ζ hζ => ?_
    by_cases h : φ ζ = 0
    · simp [hfdef, h]
    simp only [hfdef, inside ζ hζ (zero ζ h)]
  have low : ∫ ζ, L.indicator f ζ = -starRingEnd ℂ (∫ ζ in U, (φ (starRingEnd ℂ ζ) : ℂ) * G.chartField y ζ) := by
    have mp := Complex.conjLIE.measurePreserving.integral_comp
      Complex.conjLIE.toHomeomorph.measurableEmbedding (L.indicator f)
    rw [← mp]
    have e : (fun x => L.indicator f (Complex.conjLIE x))
        = U.indicator fun ζ => -starRingEnd ℂ ((φ (starRingEnd ℂ ζ) : ℂ) * G.chartField y ζ) := by
      funext ζ
      have cj : Complex.conjLIE ζ = starRingEnd ℂ ζ := rfl
      rw [cj]
      by_cases h : 0 < ζ.im
      · have hL' : starRingEnd ℂ ζ ∈ L := by
          simp only [hL, mem_setOf_eq, Complex.conj_im]; linarith
        rw [indicator_of_mem hL', indicator_of_mem (show ζ ∈ U from h)]
        simp only [hfdef]
        by_cases h0 : φ (starRingEnd ℂ ζ) = 0
        · simp [h0]
        have hn := zero _ h0
        rw [Complex.norm_conj] at hn
        have rc : b (starRingEnd ℂ ζ) = -starRingEnd ℂ (b ζ) := reflected_conj G y ρ ζ
        rw [rc, inside ζ h hn, map_mul, Complex.conj_ofReal]
        ring
      · have hL' : starRingEnd ℂ ζ ∉ L := by
          simp only [hL, mem_setOf_eq, Complex.conj_im]
          intro c; exact h (by linarith)
        rw [indicator_of_notMem hL', indicator_of_notMem (show ζ ∉ U from h)]
    rw [e, integral_indicator mU, integral_neg, integral_conj]
  have e : ∫ ζ, (φ ζ : ℂ) * b ζ = ∫ ζ, f ζ := rfl
  rw [e, split, up, low]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, Complex.norm_conj]
  linarith

theorem trivial_test {K ρ R : ℝ} {b : ℂ → ℂ} (hb : IsField K ρ b) (hR : 0 ≤ R) {φ : ℂ → ℝ} (_hφ : Continuous φ)
    (hs : tsupport φ ⊆ closedBall 0 (2 * R)) (h1 : ∀ ζ, |φ ζ| ≤ 1) :
    ‖∫ ζ, (φ ζ : ℂ) * b ζ‖ ≤ K * (Real.pi * (2 * R) ^ 2) := by
  have z : ∀ ζ ∉ closedBall (0 : ℂ) (2 * R), (φ ζ : ℂ) * b ζ = 0 := by
    intro ζ h
    have : φ ζ = 0 := image_eq_zero_of_notMem_tsupport fun c => h (hs c)
    simp [this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z]
  have bd : ∀ᵐ ζ, ζ ∈ closedBall (0 : ℂ) (2 * R) → ‖(φ ζ : ℂ) * b ζ‖ ≤ K := by
    refine hb.bound.mono fun ζ h _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h1 ζ)).trans h
  refine (norm_setIntegral_le_of_norm_le_const_ae' measure_closedBall_lt_top bd).trans (le_of_eq ?_)
  have v : volume.real (closedBall (0 : ℂ) (2 * R)) = Real.pi * (2 * R) ^ 2 := by
    rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith), ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  rw [v]

/-! ### Assembly in one chart -/

theorem assemble {C₁ A₁ r D s e ρ : ℝ} {B Φ₁ Φ₂ : ℂ → ℂ} (hC₁ : 0 ≤ C₁) (hA₁ : 0 ≤ A₁) (hr : 0 < r) (hs : 0 < s)
    (he : 0 ≤ e) (hse : s ^ 2 / r ≤ e) (hDe : D ^ 2 ≤ e) (hfit : 6 * s < ρ / 2)
    (hΦ₁ : DifferentiableOn ℂ Φ₁ {ζ | 0 < ζ.im})
    (hΦ₁b : ∀ ζ : ℂ, 0 < ζ.im → |(Φ₁ ζ).re| ≤ C₁ * D ^ 2 ∧ ‖deriv Φ₁ ζ‖ ≤ C₁ * D ^ 2 / ζ.im)
    (hΦ₂ : DifferentiableOn ℂ Φ₂ (ball 0 ρ)) (hre : ∀ t : ℝ, |t| < ρ → (Φ₂ t).re = 0)
    (hΦ₂b : ∀ ζ ∈ ball (0 : ℂ) (ρ / 2), ‖deriv (deriv Φ₂) ζ‖ ≤ C₁ / r)
    (hB : ∃ A κ : ℝ, ∀ ζ, ‖ζ‖ ≤ 6 * s → ‖B ζ - (-Complex.I * A * ζ + Complex.I * κ)‖ ≤ A₁ * e)
    {t h t' h' : ℝ} (ht : |t| ≤ 4 * s) (hh1 : s / 4 ≤ h) (hh2 : h ≤ 4 * s) (ht' : |t'| ≤ 4 * s)
    (hh1' : s / 4 ≤ h') (hh2' : h' ≤ 4 * s) :
    let F : ℂ → ℂ := fun ζ => B ζ + Φ₁ ζ + Φ₂ ζ
    let S : ℝ := (F ⟨0, s⟩).re / s
    |(F ⟨t, h⟩).re - S * h| ≤ 12 * (A₁ + 37 * C₁) * e ∧
      |(-(F ⟨t, h⟩).im - S * t) - (-(F ⟨t', h'⟩).im - S * t')| ≤ 12 * (A₁ + 37 * C₁) * e := by
  intro F S
  obtain ⟨A, κ, hB⟩ := hB
  have hρ : 0 < ρ := by linarith
  have h0ρ : (0 : ℂ) ∈ ball (0 : ℂ) (ρ / 2) := mem_ball_self (by linarith)
  have hsub : closedBall (0 : ℂ) (6 * s) ⊆ ball 0 (ρ / 2) := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_ball_zero_iff]
    linarith
  have hbig : ball (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have hA : AnalyticOnNhd ℂ Φ₂ (ball 0 ρ) := hΦ₂.analyticOnNhd isOpen_ball
  have m0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (6 * s) := mem_closedBall_self (by linarith)
  set p := deriv Φ₂ 0 with hp
  -- the real parts of the value and the derivative at 0 vanish
  have v0 : (Φ₂ 0).re = 0 := by
    simpa using hre 0 (by simpa using hρ)
  have p0 : p.re = 0 := by
    have d : HasDerivAt Φ₂ p ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact (hA 0 (hbig h0ρ)).differentiableAt.hasDerivAt
    have c := d.comp (0 : ℝ) (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
    have r' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) c
    have ev : ∀ᶠ x : ℝ in 𝓝 0, |x| < ρ := by
      have : Continuous fun x : ℝ => |x| := continuous_abs
      exact (this.tendsto' 0 0 abs_zero).eventually (gt_mem_nhds hρ)
    have z : HasDerivAt (⇑Complex.reCLM ∘ Φ₂ ∘ ⇑Complex.ofRealCLM) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (ev.mono fun x hx => ?_)
      exact hre x hx
    have := r'.unique z
    simpa using this
  -- Taylor
  have d1 : ∀ w ∈ closedBall (0 : ℂ) (6 * s), ‖deriv Φ₂ w - p‖ ≤ C₁ / r * (6 * s) := by
    intro w hw
    have h := (convex_closedBall (0 : ℂ) (6 * s)).norm_image_sub_le_of_norm_deriv_le (f := deriv Φ₂) (C := C₁ / r)
      (fun x hx => (hA.deriv x (hbig (hsub hx))).differentiableAt) (fun x hx => hΦ₂b x (hsub hx)) m0 hw
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rwa [mem_closedBall, dist_eq_norm] at hw
  have taylor : ∀ ζ : ℂ, ‖ζ‖ ≤ 6 * s → ‖Φ₂ ζ - Φ₂ 0 - p * ζ‖ ≤ 36 * C₁ * e := by
    intro ζ hζ
    have mζ : ζ ∈ closedBall (0 : ℂ) (6 * s) := by rwa [mem_closedBall_zero_iff]
    have D2 : ∀ w ∈ closedBall (0 : ℂ) (6 * s),
        HasDerivAt (fun x => Φ₂ x - p * x) (deriv Φ₂ w - p) w := by
      intro w hw
      have a := (hA w (hbig (hsub hw))).differentiableAt.hasDerivAt
      have c := (hasDerivAt_id w).const_mul p
      rw [mul_one] at c
      exact a.sub c
    have h := (convex_closedBall (0 : ℂ) (6 * s)).norm_image_sub_le_of_norm_deriv_le
      (f := fun x => Φ₂ x - p * x) (C := C₁ / r * (6 * s))
      (fun x hx => (D2 x hx).differentiableAt) (fun x hx => by rw [(D2 x hx).deriv]; exact d1 x hx) m0 mζ
    simp only [mul_zero, sub_zero] at h
    have er : Φ₂ ζ - Φ₂ 0 - p * ζ = Φ₂ ζ - p * ζ - Φ₂ 0 := by ring
    rw [er]
    refine h.trans ?_
    refine (mul_le_mul_of_nonneg_left hζ (by positivity)).trans ?_
    have : C₁ / r * (6 * s) * (6 * s) = 36 * C₁ * (s ^ 2 / r) := by
      field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hse (by positivity)
  -- the box
  set Q : Set ℂ := {ζ : ℂ | |ζ.re| ≤ 4 * s} ∩ {ζ : ℂ | s / 4 ≤ ζ.im ∧ ζ.im ≤ 4 * s} with hQ
  have Qc : Convex ℝ Q := by
    have e1 : {ζ : ℂ | |ζ.re| ≤ 4 * s} = {ζ : ℂ | -(4 * s) ≤ ζ.re} ∩ {ζ : ℂ | ζ.re ≤ 4 * s} := by
      ext ζ; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, abs_le]
    have e2 : {ζ : ℂ | s / 4 ≤ ζ.im ∧ ζ.im ≤ 4 * s} = {ζ : ℂ | s / 4 ≤ ζ.im} ∩ {ζ : ℂ | ζ.im ≤ 4 * s} := rfl
    rw [hQ, e1, e2]
    exact ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter
      ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
  have Qmem : ∀ a b : ℝ, |a| ≤ 4 * s → s / 4 ≤ b → b ≤ 4 * s → (⟨a, b⟩ : ℂ) ∈ Q := fun a b x y z => ⟨x, y, z⟩
  have Qim : ∀ ζ ∈ Q, 0 < ζ.im := fun ζ h => lt_of_lt_of_le (by linarith) h.2.1
  have Qn : ∀ ζ ∈ Q, ‖ζ‖ ≤ 6 * s := by
    intro ζ h
    have a : ζ.re ^ 2 ≤ (4 * s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.1 2
    have b : ζ.im ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ (Qim ζ h).le h.2.2 2
    have c : ‖ζ‖ ^ 2 ≤ (6 * s) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    exact le_of_sq_le_sq c (by linarith)
  have osc : ∀ ζ ∈ Q, ∀ ζ' ∈ Q, ‖Φ₁ ζ - Φ₁ ζ'‖ ≤ 48 * C₁ * e := by
    intro ζ hζ ζ' hζ'
    have hb : ∀ x ∈ Q, ‖deriv Φ₁ x‖ ≤ 4 * C₁ * D ^ 2 / s := by
      intro x hx
      refine (hΦ₁b x (Qim x hx)).2.trans ?_
      rw [div_le_div_iff₀ (Qim x hx) hs]
      have := mul_le_mul_of_nonneg_left hx.2.1 (show 0 ≤ C₁ * D ^ 2 by positivity)
      nlinarith
    have hd : ∀ x ∈ Q, DifferentiableAt ℂ Φ₁ x := fun x hx =>
      hΦ₁.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (Qim x hx))
    have h := Qc.norm_image_sub_le_of_norm_deriv_le hd hb hζ' hζ
    refine h.trans ?_
    have n : ‖ζ - ζ'‖ ≤ 12 * s := (norm_sub_le _ _).trans (by linarith [Qn ζ hζ, Qn ζ' hζ'])
    refine (mul_le_mul_of_nonneg_left n (by positivity)).trans ?_
    have : 4 * C₁ * D ^ 2 / s * (12 * s) = 48 * C₁ * D ^ 2 := by
      field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hDe (by positivity)
  -- the affine function
  set At : ℝ := A - p.im with hAt
  have pe : p = Complex.I * p.im := by
    apply Complex.ext <;> simp [p0]
  have v0e : Φ₂ 0 = Complex.I * (Φ₂ 0).im := by
    apply Complex.ext <;> simp [v0]
  have pre : ∀ ζ : ℂ, (p * ζ).re = -p.im * ζ.im ∧ (p * ζ).im = p.im * ζ.re := fun ζ => by
    rw [Complex.mul_re, Complex.mul_im, p0]
    constructor <;> ring
  have lre : ∀ ζ : ℂ, (-Complex.I * A * ζ + Complex.I * κ).re = A * ζ.im ∧
      (-Complex.I * A * ζ + Complex.I * κ).im = -A * ζ.re + κ := fun ζ => by
    constructor <;> simp [Complex.mul_re, Complex.mul_im]
  have re_bound : ∀ ζ ∈ Q, |(F ζ).re - At * ζ.im| ≤ (A₁ + 37 * C₁) * e := by
    intro ζ hζ
    have b1 := (Complex.abs_re_le_norm _).trans (hB ζ (Qn ζ hζ))
    have b2 := (hΦ₁b ζ (Qim ζ hζ)).1.trans (mul_le_mul_of_nonneg_left hDe hC₁)
    have b3 := (Complex.abs_re_le_norm _).trans (taylor ζ (Qn ζ hζ))
    have split : (F ζ).re - At * ζ.im = (B ζ - (-Complex.I * A * ζ + Complex.I * κ)).re + (Φ₁ ζ).re
        + (Φ₂ ζ - Φ₂ 0 - p * ζ).re := by
      simp only [F, Complex.add_re, Complex.sub_re, (lre ζ).1, (pre ζ).1, v0, hAt]
      ring
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  set E : ℂ → ℝ := fun ζ => -(F ζ).im - At * ζ.re with hE
  have im_bound : ∀ ζ ∈ Q, ∀ ζ' ∈ Q, |E ζ - E ζ'| ≤ 4 * ((A₁ + 37 * C₁) * e) := by
    intro ζ hζ ζ' hζ'
    have b1 := (Complex.abs_im_le_norm _).trans (hB ζ (Qn ζ hζ))
    have b1' := (Complex.abs_im_le_norm _).trans (hB ζ' (Qn ζ' hζ'))
    have b2 := (Complex.abs_im_le_norm _).trans (osc ζ hζ ζ' hζ')
    have b3 := (Complex.abs_im_le_norm _).trans (taylor ζ (Qn ζ hζ))
    have b3' := (Complex.abs_im_le_norm _).trans (taylor ζ' (Qn ζ' hζ'))
    have split : ∀ x : ℂ, E x = -(B x - (-Complex.I * A * x + Complex.I * κ)).im - (Φ₁ x).im
        - (Φ₂ x - Φ₂ 0 - p * x).im - κ - (Φ₂ 0).im := by
      intro x
      simp only [hE, F, Complex.add_im, Complex.sub_im, (lre x).2, (pre x).2, hAt]
      ring
    rw [split ζ, split ζ']
    rw [Complex.sub_im] at b2
    rw [abs_le] at b1 b1' b2 b3 b3' ⊢
    have p1 : 0 ≤ C₁ * e := mul_nonneg hC₁ he
    have p2 : 0 ≤ A₁ * e := mul_nonneg hA₁ he
    constructor <;> linarith [b1.1, b1.2, b1'.1, b1'.2, b2.1, b2.2, b3.1, b3.2, b3'.1, b3'.2]
  -- the slope at `(0, s)`
  set N := (A₁ + 37 * C₁) * e with hN
  have hN0 : 0 ≤ N := by positivity
  have q0 : (⟨0, s⟩ : ℂ) ∈ Q := Qmem 0 s (by rw [abs_zero]; linarith) (by linarith) (by linarith)
  have hS : |S - At| ≤ N / s := by
    have h := re_bound _ q0
    have e1 : (F ⟨0, s⟩).re - At * s = (S - At) * s := by
      simp only [S]; field_simp
    change |(F ⟨0, s⟩).re - At * s| ≤ N at h
    rw [e1, abs_mul, abs_of_pos hs] at h
    rwa [le_div_iff₀ hs]
  have m1 := Qmem t h ht hh1 hh2
  have m2 := Qmem t' h' ht' hh1' hh2'
  have total : 12 * (A₁ + 37 * C₁) * e = 12 * N := by
    rw [hN]; ring
  rw [total]
  constructor
  · have a := re_bound _ m1
    change |(F ⟨t, h⟩).re - At * h| ≤ N at a
    have hh0 : 0 ≤ h := le_trans (by linarith) hh1
    have b : |(At - S) * h| ≤ 4 * N := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg hh0]
      refine (mul_le_mul hS hh2 hh0 (div_nonneg hN0 hs.le)).trans (le_of_eq ?_)
      field_simp
    have e1 : (F ⟨t, h⟩).re - S * h = ((F ⟨t, h⟩).re - At * h) + (At - S) * h := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith
  · have a := im_bound _ m1 _ m2
    change |(-(F ⟨t, h⟩).im - At * t) - (-(F ⟨t', h'⟩).im - At * t')| ≤ 4 * N at a
    have tt : |t - t'| ≤ 8 * s := (abs_sub _ _).trans (by linarith)
    have b : |(At - S) * (t - t')| ≤ 8 * N := by
      rw [abs_mul, abs_sub_comm At]
      refine (mul_le_mul hS tt (abs_nonneg _) (div_nonneg hN0 hs.le)).trans (le_of_eq ?_)
      field_simp
    have e1 : (-(F ⟨t, h⟩).im - S * t) - (-(F ⟨t', h'⟩).im - S * t')
        = ((-(F ⟨t, h⟩).im - At * t) - (-(F ⟨t', h'⟩).im - At * t')) + (At - S) * (t - t') := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith

/-! ### The choice of the radius -/

/-- With `p = m^α`: the radius `20 s p` is small compared with `r`. -/
theorem radius_small {r s c d m : ℝ} (hr : 0 < r) (hs : 0 < s) (hsc : s ≤ c * r) (hc1 : c ≤ 1) (hd : 0 ≤ d)
    (hcd : c ≤ d ^ 2) (hm : 1 ≤ m) (hmr : m ≤ r / s) : s * m ^ (1 / 20000 : ℝ) ≤ d * r := by
  set u := s / r with hu
  have hu0 : 0 < u := div_pos hs hr
  have huc : u ≤ c := by
    rw [hu, div_le_iff₀ hr]; exact hsc
  have hu1 : u ≤ 1 := huc.trans hc1
  have h1 : m ^ (1 / 20000 : ℝ) ≤ (u ^ (1 / 20000 : ℝ))⁻¹ := by
    rw [← Real.inv_rpow hu0.le, hu, inv_div]
    exact Real.rpow_le_rpow (by linarith) hmr (by norm_num)
  have h2 : u * (u ^ (1 / 20000 : ℝ))⁻¹ ≤ d := by
    have e : u * (u ^ (1 / 20000 : ℝ))⁻¹ = u ^ (1 - 1 / 20000 : ℝ) := by
      rw [Real.rpow_sub hu0, Real.rpow_one, ← div_eq_mul_inv]
    have l : u ^ (1 - 1 / 20000 : ℝ) ≤ u ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
    rw [e]
    refine l.trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left hd]
    exact huc.trans hcd
  have e : s * m ^ (1 / 20000 : ℝ) = r * (u * m ^ (1 / 20000 : ℝ)) := by
    rw [hu]; field_simp
  rw [e, mul_comm d r]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  exact (mul_le_mul_of_nonneg_left h1 hu0.le).trans h2

/-- The three errors at the chosen radius. -/
theorem weak_power {s R m g Cw : ℝ} (hs : 0 < s) (hCw : 0 ≤ Cw) (hm : 1 ≤ m)
    (hR : R = 20 * s * m ^ (1 / 20000 : ℝ)) (hg : m * (s / R) ≤ g) :
    R * (2 * (Cw * R ^ 2 * g ^ (-(1 / 1000) : ℝ))) / (s * (m ^ (1 / 20000 : ℝ))⁻¹) ^ 2
      ≤ 320000 * Cw * (s * (m ^ (1 / 20000 : ℝ))⁻¹) := by
  set p := m ^ (1 / 20000 : ℝ) with hp
  have hm0 : 0 < m := by linarith
  have hp1 : 1 ≤ p := Real.one_le_rpow hm (by norm_num)
  have hp0 : 0 < p := by linarith
  set β : ℝ := 1 / 1000 with hβ
  set q := m ^ (-((1 - 1 / 20000) * β)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hm0 _
  have gq : g ^ (-β) ≤ 20 * q := by
    have e : m * (s / R) = m ^ (1 - 1 / 20000 : ℝ) / 20 := by
      rw [hR, Real.rpow_sub hm0, Real.rpow_one, ← hp]
      field_simp
    have pos : 0 < m ^ (1 - 1 / 20000 : ℝ) := Real.rpow_pos_of_pos hm0 _
    rw [e] at hg
    refine (Real.rpow_le_rpow_of_nonpos (div_pos pos (by norm_num)) hg (by rw [hβ]; norm_num)).trans ?_
    rw [Real.div_rpow pos.le (by norm_num), ← Real.rpow_mul hm0.le, mul_neg, ← hq,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 20), div_inv_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hq0.le
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 20) (show β ≤ 1 by rw [hβ]; norm_num)
    rwa [Real.rpow_one] at this
  have six : p ^ 6 * q ≤ 1 := by
    have e : p ^ 6 = m ^ ((1 / 20000 : ℝ) * 6) := by
      rw [hp, Real.rpow_mul hm0.le]
      norm_cast
    rw [e, hq, ← Real.rpow_add hm0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hm (by rw [hβ]; norm_num)
  have hR0 : 0 < R := by rw [hR]; positivity
  have step : R * (2 * (Cw * R ^ 2 * g ^ (-β))) / (s * p⁻¹) ^ 2
      ≤ R * (2 * (Cw * R ^ 2 * (20 * q))) / (s * p⁻¹) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hR0.le
    exact mul_le_mul_of_nonneg_left gq (by positivity)
  refine step.trans ?_
  have e : R * (2 * (Cw * R ^ 2 * (20 * q))) / (s * p⁻¹) ^ 2 = 320000 * Cw * (s * p⁻¹) * (p ^ 6 * q) := by
    rw [hR]; field_simp; ring
  rw [e]
  exact mul_le_of_le_one_right (by positivity) six

set_option maxHeartbeats 400000 in
/-- The two cases of the affine approximation, according to the size of the box. -/
theorem approx_cases
    (C₁ : ℝ) (c₁ : ℝ) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (Cw : ℝ) (cw : ℝ) (Dw : ℝ) (hCw : 0 < Cw) (hcw : 0 < cw)
    (weak : ∀ (G : Agg),
        Dw ≤ G.D →
          G.D ^ 6 ≤ cw * G.r →
            (fun (C c : ℝ) (G : Agg) =>
                ∀ (y : ℂ) (s : ℝ),
                  ‖y‖ = G.a →
                    G.D ^ 2 ≤ s →
                      s ≤ c * G.r →
                        ∀ (φ : ℂ → ℝ),
                          ContDiff ℝ 1 φ →
                            tsupport φ ⊆ closedBall 0 (5 * s) →
                              (∀ (ζ : ℂ), |φ ζ| ≤ 1) →
                                (∀ (ζ : ℂ), ‖gradC φ ζ‖ ≤ 1 / s) →
                                  ‖∫ (ζ : ℂ) in {ζ : ℂ | 0 < ζ.im}, (↑(φ ζ) : ℂ) * G.chartField y ζ‖ ≤
                                    C * s ^ 2 * gain 2 G.r G.D (y / (↑G.a : ℂ)) s ^ (-(1 / 1000) : ℝ))
              Cw cw G)
    (Ca : ℝ) (hCa : 0 < Ca)
    (aff : ∀ (K ρ : ℝ) (b : ℂ → ℂ),
        IsField K ρ b →
    (∀ (ζ : ℂ), b ((starRingEnd ℂ : ℂ → ℂ) ζ) = -(starRingEnd ℂ : ℂ → ℂ) (b ζ)) →
            ∀ (s R lam δ : ℝ),
              0 < lam →
                lam ≤ s →
                  10 * s ≤ R →
                    (∀ (φ : ℂ → ℝ),
                        ContDiff ℝ 1 φ →
                          tsupport φ ⊆ closedBall 0 (2 * R) →
                            (∀ (ζ : ℂ), |φ ζ| ≤ 1) →
                              (∀ (ζ : ℂ), ‖gradC φ ζ‖ ≤ 1 / R) → ‖∫ (ζ : ℂ), (↑(φ ζ) : ℂ) * b ζ‖ ≤ δ) →
                      ∃ (A : ℝ) (κ : ℝ),
                        ∀ (ζ : ℂ),
                          ‖ζ‖ ≤ 6 * s →
                            ‖cauchy b ζ - (-Complex.I * (↑A : ℂ) * ζ + Complex.I * (↑κ : ℂ))‖ ≤
                              Ca * (K * lam + R * δ / lam ^ 2 + K * s ^ 2 / R))
    (c : ℝ) (hc0 : 0 < c) (hcb : c ≤ (c₁ / 80) ^ 2) (hcd : c ≤ (cw / 20) ^ 2) (hce : c ≤ 1 / 100) (A₁ : ℝ)
    (hA₁ : A₁ = Ca * (128002 * C₁ + 320000 * Cw)) (hA₁0 : 0 < A₁) (G : Agg) (y : ℂ) (hr : 0 < G.r)
    (hD100 : 100 ≤ G.D) (hD1 : 1 ≤ G.D) (hDrw : G.D ^ 6 ≤ cw * G.r) (hcr : c * G.r ≤ c₁ * G.r / 100)
    (hDw' : Dw ≤ G.D) (Φ₁ : ℂ → ℂ) (Φ₂ : ℂ → ℂ) (b : ℂ → ℂ) (t₀ : ℝ) (s : ℝ) (hs1 : 1 ≤ s) (hsc : s ≤ c * G.r)
    (t : ℝ) (h : ℝ) (t' : ℝ) (h' : ℝ) (y' : ℂ) (hy'n : ‖y'‖ = G.a) (b' : ℂ → ℂ) (hfield' : IsField C₁ (c₁ * G.r) b')
    (hs0 : 0 < s) (hsr : s ≤ G.r) (F : ℂ → ℂ)
    (finish : ∀ (e : ℝ),
        affineError (12 * (A₁ + 37 * C₁)) G (y' / (↑G.a : ℂ)) s = 12 * (A₁ + 37 * C₁) * e →
          0 ≤ e →
            s ^ 2 / G.r ≤ e →
              G.D ^ 2 ≤ e →
                (∃ (A : ℝ) (κ : ℝ),
                    ∀ (ζ : ℂ),
                      ‖ζ‖ ≤ 6 * s →
                        ‖cauchy b' ζ - (-Complex.I * (↑A : ℂ) * ζ + Complex.I * (↑κ : ℂ))‖ ≤ A₁ * e) →
                  |G.w y (t₀ + t) h - G.slope y t₀ s * h| ≤
                      affineError (12 * (A₁ + 37 * C₁)) G (y' / (↑G.a : ℂ)) s ∧
                    |-(F { re := t₀ + t, im := h }).im - G.slope y t₀ s * t -
                          (-(F { re := t₀ + t', im := h' }).im - G.slope y t₀ s * t')| ≤
                      affineError (12 * (A₁ + 37 * C₁)) G (y' / (↑G.a : ℂ)) s)
    (sym : ∀ (ζ : ℂ), b' ((starRingEnd ℂ : ℂ → ℂ) ζ) = -(starRingEnd ℂ : ℂ → ℂ) (b' ζ))
    (hc : c = min (min (c₁ / 100) ((c₁ / 80) ^ 2)) (min (min (cw / 20) ((cw / 20) ^ 2)) (1 / 100)))
    (hb : b = G.reflected y (c₁ * G.r)) (hy' : y' = chart G.a y t₀ 0) (hb' : b' = G.reflected y' (c₁ * G.r))
    (hF : F = fun ζ => cauchy b ζ + Φ₁ ζ + Φ₂ ζ) :
    |G.w y (t₀ + t) h - G.slope y t₀ s * h| ≤ affineError (12 * (A₁ + 37 * C₁)) G (y' / (↑G.a : ℂ)) s ∧
  |(fun (t h : ℝ) =>
              -(cauchy b { re := t, im := h } + Φ₁ { re := t, im := h } +
                    Φ₂ { re := t, im := h }).im)
            (t₀ + t) h -
          G.slope y t₀ s * t -
        ((fun (t h : ℝ) =>
              -(cauchy b { re := t, im := h } + Φ₁ { re := t, im := h } +
                    Φ₂ { re := t, im := h }).im)
            (t₀ + t') h' -
          G.slope y t₀ s * t')| ≤
    affineError (12 * (A₁ + 37 * C₁)) G (y' / (↑G.a : ℂ)) s := by
  subst hF
  subst hb'
  subst hy'
  subst hb
  subst hA₁
  subst hc
  set c := min (min (c₁ / 100) ((c₁ / 80) ^ 2)) (min (min (cw / 20) ((cw / 20) ^ 2)) (1 / 100)) with hc
  set A₁ := Ca * (128002 * C₁ + 320000 * Cw) with hA₁
  set b := G.reflected y (c₁ * G.r) with hb
  set y' := chart G.a y t₀ 0 with hy'
  set b' := G.reflected y' (c₁ * G.r) with hb'
  set F : ℂ → ℂ := fun ζ => cauchy b ζ + Φ₁ ζ + Φ₂ ζ with hF
  by_cases hDs : G.D ^ 2 ≤ s
  · set ν := y' / (G.a : ℂ) with hν
    set m := gain 2 G.r G.D ν s with hm
    have hm1 : 1 ≤ m := one_le_gain ν hD1 hDs hsr
    have hm0 : 0 < m := by linarith
    have hmr : m ≤ G.r / s := (min_le_right _ _).trans (min_le_right _ _)
    have hmD : m ≤ s / G.D ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    set p := m ^ (1 / 20000 : ℝ) with hp
    have hp1 : 1 ≤ p := Real.one_le_rpow hm1 (by norm_num)
    have hp0 : 0 < p := by linarith
    have hpm : p ≤ m := by
      have := Real.rpow_le_rpow_of_exponent_le hm1 (show (1 / 20000 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    set R := 20 * s * p with hR
    have hRs : 10 * s ≤ R := by
      have := mul_le_mul_of_nonneg_left hp1 (show 0 ≤ 20 * s by linarith)
      linarith
    have hsR : s ≤ R := by linarith
    have hRρ : R ≤ c₁ * G.r / 4 := by
      have := radius_small (d := c₁ / 80) hr hs0 hsc (by linarith) (by positivity) hcb hm1 hmr
      rw [← hp] at this
      linarith
    have hRw : R ≤ cw * G.r := by
      have := radius_small (d := cw / 20) hr hs0 hsc (by linarith) (by positivity) hcd hm1 hmr
      rw [← hp] at this
      linarith
    have hDR : G.D ^ 2 ≤ R := hDs.trans hsR
    set g := gain 2 G.r G.D ν R with hg
    have hgm : m * (s / R) ≤ g := gain_scale ν hD1 hDs hsr hsR
    have hg0 : 0 ≤ g := le_trans (mul_nonneg hm0.le (div_nonneg hs0.le (by linarith))) hgm
    set δ := 2 * (Cw * R ^ 2 * g ^ (-(1 / 1000) : ℝ)) with hδ
    set lam := s * p⁻¹ with hlam
    have hlam0 : 0 < lam := mul_pos hs0 (inv_pos.2 hp0)
    have hlams : lam ≤ s := mul_le_of_le_one_right hs0.le (inv_le_one_of_one_le₀ hp1)
    have tests : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ closedBall 0 (2 * R) → (∀ ζ, |φ ζ| ≤ 1) →
        (∀ ζ, ‖gradC φ ζ‖ ≤ 1 / R) → ‖∫ ζ, (φ ζ : ℂ) * b' ζ‖ ≤ δ := by
      intro φ hφ hsupp h01 hgrad
      have h5 : closedBall (0 : ℂ) (2 * R) ⊆ closedBall 0 (5 * R) := closedBall_subset_closedBall (by linarith)
      have w1 := weak G hDw' hDrw y' R hy'n hDR hRw φ hφ (hsupp.trans h5) h01 hgrad
      have s2 : tsupport (fun ζ => φ (starRingEnd ℂ ζ)) ⊆ closedBall 0 (2 * R) := by
        refine closure_minimal (fun ζ h => ?_) isClosed_closedBall
        have := hsupp (subset_tsupport φ h)
        rwa [mem_closedBall_zero_iff, Complex.norm_conj, ← mem_closedBall_zero_iff] at this
      have cd2 : ContDiff ℝ 1 fun ζ => φ (starRingEnd ℂ ζ) := hφ.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff
      have w2 := weak G hDw' hDrw y' R hy'n hDR hRw (fun ζ => φ (starRingEnd ℂ ζ)) cd2 (s2.trans h5)
        (fun ζ => h01 _) (fun ζ => by
          rw [gradC_conj_norm (hφ.differentiable (by simp))]; exact hgrad _)
      exact reflected_test hfield' (by linarith) hφ hsupp w1 w2
    obtain ⟨A, κ, hAκ⟩ := aff C₁ (c₁ * G.r) b' hfield' sym s R lam δ hlam0 hlams hRs tests
    have errs : Ca * (C₁ * lam + R * δ / lam ^ 2 + C₁ * s ^ 2 / R) ≤ A₁ * lam := by
      rw [hA₁, mul_assoc Ca]
      refine mul_le_mul_of_nonneg_left ?_ hCa.le
      have e2 : R * δ / lam ^ 2 ≤ 320000 * Cw * lam := weak_power hs0 hCw.le hm1 hR hgm
      have e3 : C₁ * s ^ 2 / R ≤ C₁ * lam := by
        have : C₁ * s ^ 2 / R = C₁ * lam / 20 := by
          rw [hR, hlam]; field_simp
        rw [this]
        have := mul_nonneg hC₁.le hlam0.le
        linarith
      have := mul_nonneg hC₁.le hlam0.le
      linarith
    have he : affineError (12 * (A₁ + 37 * C₁)) G ν s = 12 * (A₁ + 37 * C₁) * lam := by
      have pw : gain 2 G.r G.D ν s ^ (-(1 / 20000) : ℝ) = p⁻¹ := by
        rw [← hm, Real.rpow_neg hm0.le, hp]
      unfold affineError
      rw [if_pos hDs, pw, hlam, mul_assoc]
    have hse : s ^ 2 / G.r ≤ lam := by
      have a : s * m ≤ G.r := by
        rw [le_div_iff₀ hs0] at hmr; linarith
      have b0 : s * p ≤ G.r := (mul_le_mul_of_nonneg_left hpm hs0.le).trans a
      rw [hlam, ← div_eq_mul_inv, div_le_div_iff₀ hr hp0]
      have := mul_le_mul_of_nonneg_left b0 hs0.le
      nlinarith
    have hDe : G.D ^ 2 ≤ lam := by
      have a : m * G.D ^ 2 ≤ s := (le_div_iff₀ (by positivity)).1 hmD
      have b0 : p * G.D ^ 2 ≤ s := (mul_le_mul_of_nonneg_right hpm (sq_nonneg _)).trans a
      rw [hlam, ← div_eq_mul_inv, le_div_iff₀ hp0]
      linarith
    exact finish lam he hlam0.le hse hDe ⟨A, κ, fun ζ hζ => (hAκ ζ hζ).trans errs⟩
  · rw [not_le] at hDs
    have hR0 : 0 < 20 * s := by linarith
    set δ := C₁ * (Real.pi * (2 * (20 * s)) ^ 2) with hδ
    obtain ⟨A, κ, hAκ⟩ := aff C₁ (c₁ * G.r) b' hfield' sym s (20 * s) s δ hs0 le_rfl (by linarith)
      (fun φ hφ hsupp h01 _ => trivial_test hfield' hR0.le hφ.continuous hsupp h01)
    have errs : Ca * (C₁ * s + 20 * s * δ / s ^ 2 + C₁ * s ^ 2 / (20 * s)) ≤ A₁ * (s + G.D ^ 2) := by
      have e2 : 20 * s * δ / s ^ 2 = 32000 * Real.pi * C₁ * s := by
        rw [hδ]; field_simp; ring
      have e3 : C₁ * s ^ 2 / (20 * s) = C₁ * s / 20 := by
        field_simp
      have le : Ca * (C₁ * s + 20 * s * δ / s ^ 2 + C₁ * s ^ 2 / (20 * s)) ≤ A₁ * s := by
        rw [hA₁, mul_assoc Ca, e2, e3]
        refine mul_le_mul_of_nonneg_left ?_ hCa.le
        have cs : 0 ≤ C₁ * s := (mul_pos hC₁ hs0).le
        have pi4 := mul_le_mul_of_nonneg_right Real.pi_le_four cs
        have w : 0 ≤ Cw * s := (mul_pos hCw hs0).le
        nlinarith
      exact le.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg G.D]) hA₁0.le)
    have he : affineError (12 * (A₁ + 37 * C₁)) G (y' / G.a) s = 12 * (A₁ + 37 * C₁) * (s + G.D ^ 2) := by
      unfold affineError
      rw [if_neg (not_le.2 hDs)]
    have hse : s ^ 2 / G.r ≤ s + G.D ^ 2 := by
      have : s ^ 2 / G.r ≤ s := by
        rw [div_le_iff₀ hr, sq]
        exact mul_le_mul_of_nonneg_left hsr hs0.le
      linarith [sq_nonneg G.D]
    exact finish (s + G.D ^ 2) he (by positivity) hse (by linarith) ⟨A, κ, fun ζ hζ => (hAκ ζ hζ).trans errs⟩

/-- The Cauchy integral of the difference of the two reflected fields is holomorphic near the origin. -/
theorem shift_diff
    (C₁ : ℝ) (c₁ : ℝ) (cw : ℝ) (c : ℝ) (G : Agg) (y : ℂ) (hρ0 : 0 < c₁ * G.r) (hcr : c * G.r ≤ c₁ * G.r / 100)
    (b : ℂ → ℂ) (hfield : IsField C₁ (c₁ * G.r) b) (hb : b = G.reflected y (c₁ * G.r)) (t₀ : ℝ)
    (ht₀ : |t₀| ≤ c * G.r) (y' : ℂ) (chart_shift : ∀ (t h : ℝ), chart G.a y' t h = chart G.a y (t₀ + t) h)
    (b' : ℂ → ℂ) (hfield' : IsField C₁ (c₁ * G.r) b') (hb' : b' = G.reflected y' (c₁ * G.r)) (β : ℂ → ℂ)
    (hβ : β = fun (ξ : ℂ) => b (ξ + (↑t₀ : ℂ)) - b' ξ)
    (hc : c = min (min (c₁ / 100) ((c₁ / 80) ^ 2)) (min (min (cw / 20) ((cw / 20) ^ 2)) (1 / 100)))
    (hy' : y' = chart G.a y t₀ 0) :
    DifferentiableOn ℂ (cauchy β) (ball 0 (c₁ * G.r / 4)) := by
  subst hβ
  subst hb'
  subst hy'
  subst hb
  subst hc
  set c := min (min (c₁ / 100) ((c₁ / 80) ^ 2)) (min (min (cw / 20) ((cw / 20) ^ 2)) (1 / 100)) with hc
  set b := G.reflected y (c₁ * G.r) with hb
  set y' := chart G.a y t₀ 0 with hy'
  set b' := G.reflected y' (c₁ * G.r) with hb'
  set β : ℂ → ℂ := fun ξ => b (ξ + t₀) - b' ξ with hβ
  have mp := measurePreserving_add_right (volume : Measure ℂ) (t₀ : ℂ)
  refine differentiableOn_cauchy (K := C₁ + C₁) (ρ₁ := c₁ * G.r / 2) (ρ₂ := 2 * (c₁ * G.r)) ?_ ?_ ?_ ?_
    (by linarith)
  · exact (hfield.meas.comp_measurePreserving mp).sub hfield'.meas
  · have a : ∀ᵐ ξ : ℂ, ‖b (ξ + t₀)‖ ≤ C₁ := mp.quasiMeasurePreserving.ae hfield.bound
    filter_upwards [a, hfield'.bound] with ξ u v
    exact (norm_sub_le _ _).trans (add_le_add u v)
  · intro ξ hξ
    have n1 : ‖ξ + (t₀ : ℂ)‖ < c₁ * G.r := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    have n2 : ‖ξ‖ < c₁ * G.r := by linarith
    have cf : G.chartField y (ξ + t₀) = G.chartField y' ξ := by
      unfold Agg.chartField
      have e : chart G.a y (ξ + t₀).re (ξ + t₀).im = chart G.a y' ξ.re ξ.im := by
        rw [chart_shift]
        congr 1
        · simp [add_comm]
        · simp
      rw [e]
    have cfc : G.chartField y (starRingEnd ℂ (ξ + t₀)) = G.chartField y' (starRingEnd ℂ ξ) := by
      unfold Agg.chartField
      have e : chart G.a y (starRingEnd ℂ (ξ + t₀)).re (starRingEnd ℂ (ξ + t₀)).im
          = chart G.a y' (starRingEnd ℂ ξ).re (starRingEnd ℂ ξ).im := by
        rw [chart_shift]
        congr 1
        · simp [add_comm]
        · simp
      rw [e]
    have im : (ξ + (t₀ : ℂ)).im = ξ.im := by simp
    simp only [hβ, hb, hb', Agg.reflected, if_pos n1, if_pos n2, im, cf, cfc, sub_self]
  · intro ξ hξ
    have a : c₁ * G.r ≤ ‖ξ‖ := by linarith
    have b0 : c₁ * G.r ≤ ‖ξ + (t₀ : ℂ)‖ := by
      have := norm_le_add_norm_add ξ (t₀ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    simp only [hβ, hfield.support _ b0, hfield'.support _ a, sub_self]

end Affine

open Represent Affine in
theorem AffineApprox_of (h1 : Representation) (h2 : WeakEstimateChart) (h3 : CauchyAffine) : AffineApprox := by
  obtain ⟨C₁, c₁, D₁, hC₁, hc₁, rep⟩ := h1
  obtain ⟨Cw, cw, Dw, hCw, hcw, weak⟩ := h2
  obtain ⟨Ca, hCa, aff⟩ := h3
  set c := min (min (c₁ / 100) ((c₁ / 80) ^ 2)) (min (min (cw / 20) ((cw / 20) ^ 2)) (1 / 100)) with hc
  have hc0 : 0 < c := lt_min (lt_min (by linarith) (by positivity))
    (lt_min (lt_min (by linarith) (by positivity)) (by norm_num))
  have hca : c ≤ c₁ / 100 := (min_le_left _ _).trans (min_le_left _ _)
  have hcb : c ≤ (c₁ / 80) ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hcc : c ≤ cw / 20 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcd : c ≤ (cw / 20) ^ 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hce : c ≤ 1 / 100 := (min_le_right _ _).trans (min_le_right _ _)
  set A₁ := Ca * (128002 * C₁ + 320000 * Cw) with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  refine ⟨12 * (A₁ + 37 * C₁), c, max D₁ (max Dw 100), by positivity, hc0, fun G hD hDr y hy => ?_⟩
  have hr : 0 < G.r := r_pos G
  have hD100 : 100 ≤ G.D := hundred_le_D G
  have hD1 : 1 ≤ G.D := by linarith
  have hDr1 : G.D ^ 6 ≤ c₁ * G.r := hDr.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  have hDrw : G.D ^ 6 ≤ cw * G.r := hDr.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  have hsmall : c * G.r ≤ G.r / 100 := by
    have := mul_le_mul_of_nonneg_right hce hr.le
    linarith
  have hDle : G.D ≤ G.r / 100 := by
    refine le_trans ?_ (hDr.trans hsmall)
    exact le_self_pow₀ hD1 (by norm_num)
  have ha0 : 0 < G.a := by unfold Agg.a; linarith
  have hρ0 : 0 < c₁ * G.r := mul_pos hc₁ hr
  have hcr : c * G.r ≤ c₁ * G.r / 100 := by
    have := mul_le_mul_of_nonneg_right hca hr.le
    linarith
  have hD1' : D₁ ≤ G.D := le_trans (le_max_left _ _) hD
  have hDw' : Dw ≤ G.D := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hD
  obtain ⟨hfield, Φ₁, Φ₂, hΦ₁, -, hΦ₂, -, -, hrep⟩ := rep G hD1' hDr1 y hy
  set b := G.reflected y (c₁ * G.r) with hb
  refine ⟨fun t h => -(cauchy b ⟨t, h⟩ + Φ₁ ⟨t, h⟩ + Φ₂ ⟨t, h⟩).im,
    fun t₀ s ht₀ hs1 hsc t h t' h' ht hh1 hh2 ht' hh1' hh2' => ?_⟩
  set y' := chart G.a y t₀ 0 with hy'
  have hy'n : ‖y'‖ = G.a := by
    have e : (Complex.I * (t₀ : ℂ) - ((0 : ℝ) : ℂ)) / (G.a : ℂ) = ((t₀ / G.a : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hy', chart, norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, hy]
  have chart_shift : ∀ t h : ℝ, chart G.a y' t h = chart G.a y (t₀ + t) h := by
    intro t h
    rw [hy']
    unfold chart
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have w_shift : ∀ t h : ℝ, G.w y (t₀ + t) h = G.w y' t h := by
    intro t h
    unfold Agg.w
    rw [chart_shift]
  obtain ⟨hfield', Ψ₁, Ψ₂, hΨ₁, hΨ₁b, hΨ₂, hΨre, hΨ₂b, hrep'⟩ := rep G hD1' hDr1 y' hy'n
  set b' := G.reflected y' (c₁ * G.r) with hb'
  have hs0 : 0 < s := by linarith
  have hsr : s ≤ G.r := by linarith
  have h6 : 6 * s < c₁ * G.r / 4 := by
    have : 0 < c₁ * G.r := hρ0
    linarith
  -- points of the box
  have box : ∀ t h : ℝ, |t| ≤ 4 * s → s / 4 ≤ h → h ≤ 4 * s → (⟨t, h⟩ : ℂ) ∈ halfDisk (c₁ * G.r / 4) := by
    intro t h ht hh1 hh2
    have hh0 : 0 < h := lt_of_lt_of_le (by linarith) hh1
    refine ⟨?_, hh0⟩
    have a : t ^ 2 ≤ (4 * s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have b : h ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ hh0.le hh2 2
    have c : ‖(⟨t, h⟩ : ℂ)‖ ^ 2 ≤ (6 * s) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    exact lt_of_le_of_lt (le_of_sq_le_sq c (by linarith)) h6
  have q0 := box 0 s (by rw [abs_zero]; linarith) (by linarith) (by linarith)
  have m1 := box t h ht hh1 hh2
  have m2 := box t' h' ht' hh1' hh2'
  have half : ∀ ζ ∈ halfDisk (c₁ * G.r / 4), ζ ∈ halfDisk (c₁ * G.r) := fun ζ hζ =>
    ⟨lt_of_lt_of_le hζ.1 (by linarith), hζ.2⟩
  -- the two stream functions differ by a constant
  have shifted : ∀ ζ ∈ halfDisk (c₁ * G.r / 4), ζ + (t₀ : ℂ) ∈ halfDisk (c₁ * G.r) ∧ ζ + (t₀ : ℂ) ∈ ball 0 (c₁ * G.r) := by
    intro ζ hζ
    have n : ‖ζ + (t₀ : ℂ)‖ < c₁ * G.r := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := hζ.1
      linarith
    exact ⟨⟨n, by simpa using hζ.2⟩, by rwa [mem_ball_zero_iff]⟩
  set β : ℂ → ℂ := fun ξ => b (ξ + t₀) - b' ξ with hβ
  have βdiff : DifferentiableOn ℂ (cauchy β) (ball 0 (c₁ * G.r / 4)) := by
    exact shift_diff C₁ c₁ cw c G y hρ0 hcr b hfield hb t₀ ht₀ y' chart_shift b' hfield' hb' β hβ hc hy'
  set F : ℂ → ℂ := fun ζ => cauchy b ζ + Φ₁ ζ + Φ₂ ζ with hF
  set F' : ℂ → ℂ := fun ζ => cauchy b' ζ + Ψ₁ ζ + Ψ₂ ζ with hF'
  have split : ∀ ζ : ℂ, cauchy b (ζ + t₀) = cauchy β ζ + cauchy b' ζ := by
    intro ζ
    have i1 : Integrable fun ξ => b (ξ + t₀) / (ζ - ξ) := by
      have i := (integrable_kernel hfield (ζ + t₀)).comp_add_right (t₀ : ℂ)
      refine i.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [add_sub_add_right_eq_sub]
    have i2 := integrable_kernel hfield' ζ
    rw [cauchy_shift]
    unfold cauchy
    rw [← mul_add, ← integral_add ?_ i2]
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [hβ]; ring
    · refine (i1.sub i2).congr (Eventually.of_forall fun ξ => ?_)
      simp only [hβ, Pi.sub_apply]; ring
  have Ddiff : DifferentiableOn ℂ (fun ζ => F (ζ + t₀) - F' ζ) (halfDisk (c₁ * G.r / 4)) := by
    have d1 : DifferentiableOn ℂ (cauchy β) (halfDisk (c₁ * G.r / 4)) :=
      βdiff.mono fun ζ h => by rw [mem_ball_zero_iff]; exact h.1
    have add : DifferentiableOn ℂ (fun ζ : ℂ => ζ + t₀) (halfDisk (c₁ * G.r / 4)) :=
      (differentiable_id.add_const _).differentiableOn
    have d2 : DifferentiableOn ℂ (fun ζ => Φ₁ (ζ + t₀)) (halfDisk (c₁ * G.r / 4)) :=
      hΦ₁.comp add fun ζ h => (shifted ζ h).1.2
    have d3 : DifferentiableOn ℂ (fun ζ => Φ₂ (ζ + t₀)) (halfDisk (c₁ * G.r / 4)) :=
      hΦ₂.comp add fun ζ h => (shifted ζ h).2
    have d4 : DifferentiableOn ℂ Ψ₁ (halfDisk (c₁ * G.r / 4)) := hΨ₁.mono fun ζ h => h.2
    have d5 : DifferentiableOn ℂ Ψ₂ (halfDisk (c₁ * G.r / 4)) :=
      hΨ₂.mono fun ζ h => by rw [mem_ball_zero_iff]; exact (half ζ h).1
    refine (((d1.add d2).add d3).sub (d4.add d5)).congr fun ζ _ => ?_
    simp only [hF, hF', split, Pi.add_apply, Pi.sub_apply]
    ring
  have Dre : ∀ ζ ∈ halfDisk (c₁ * G.r / 4), (F (ζ + t₀) - F' ζ).re = 0 := by
    intro ζ hζ
    have a := hrep _ (shifted ζ hζ).1
    have c := hrep' ζ (half ζ hζ)
    have e : G.w y (ζ + (t₀ : ℂ)).re (ζ + (t₀ : ℂ)).im = G.w y' ζ.re ζ.im := by
      rw [← w_shift]
      congr 1
      · simp [add_comm]
      · simp
    rw [Complex.sub_re, sub_eq_zero]
    exact a.symm.trans (e.trans c)
  have hconv : Convex ℝ (halfDisk (c₁ * G.r / 4)) := by
    have e : halfDisk (c₁ * G.r / 4) = ball (0 : ℂ) (c₁ * G.r / 4) ∩ {ζ : ℂ | 0 < ζ.im} := by
      ext ζ; simp [halfDisk]
    rw [e]
    exact (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have const := fun ζ (hζ : ζ ∈ halfDisk (c₁ * G.r / 4)) =>
    const_of_re_zero (isOpen_halfDisk _) hconv Ddiff Dre hζ q0
  have stream : ∀ t h : ℝ, (⟨t, h⟩ : ℂ) ∈ halfDisk (c₁ * G.r / 4) →
      (F ⟨t₀ + t, h⟩).im = (F' ⟨t, h⟩).im + (F (⟨0, s⟩ + t₀) - F' ⟨0, s⟩).im := by
    intro t h m
    have e : (⟨t, h⟩ : ℂ) + (t₀ : ℂ) = ⟨t₀ + t, h⟩ := by
      apply Complex.ext <;> simp [add_comm]
    have := congrArg Complex.im (const _ m)
    rw [Complex.sub_im, e] at this
    linarith
  have slope : G.slope y t₀ s = (F' ⟨0, s⟩).re / s := by
    have c0 : G.w y' 0 s = (F' ⟨0, s⟩).re := hrep' ⟨0, s⟩ (half _ q0)
    have e := w_shift 0 s
    rw [add_zero] at e
    unfold Agg.slope
    rw [e]
    rw [c0]
  have wt : G.w y (t₀ + t) h = (F' ⟨t, h⟩).re := by
    rw [w_shift]; exact hrep' ⟨t, h⟩ (half _ m1)
  -- the two cases
  have finish : ∀ e : ℝ, affineError (12 * (A₁ + 37 * C₁)) G (y' / G.a) s = 12 * (A₁ + 37 * C₁) * e → 0 ≤ e →
      s ^ 2 / G.r ≤ e → G.D ^ 2 ≤ e →
      (∃ A κ : ℝ, ∀ ζ, ‖ζ‖ ≤ 6 * s → ‖cauchy b' ζ - (-Complex.I * A * ζ + Complex.I * κ)‖ ≤ A₁ * e) →
      |G.w y (t₀ + t) h - G.slope y t₀ s * h| ≤ affineError (12 * (A₁ + 37 * C₁)) G (y' / G.a) s ∧
        |(-(F ⟨t₀ + t, h⟩).im - G.slope y t₀ s * t) - (-(F ⟨t₀ + t', h'⟩).im - G.slope y t₀ s * t')|
          ≤ affineError (12 * (A₁ + 37 * C₁)) G (y' / G.a) s := by
    intro e he he0 hse hDe hB
    have H := assemble (C₁ := C₁) (A₁ := A₁) (r := G.r) (D := G.D) (s := s) (e := e) (ρ := c₁ * G.r)
      (B := cauchy b') (Φ₁ := Ψ₁) (Φ₂ := Ψ₂) hC₁.le hA₁0.le hr hs0 he0 hse hDe (by linarith) hΨ₁ hΨ₁b hΨ₂ hΨre
      (fun ζ hζ => (hΨ₂b ζ hζ).2) hB ht hh1 hh2 ht' hh1' hh2'
    change |(F' ⟨t, h⟩).re - (F' ⟨0, s⟩).re / s * h| ≤ 12 * (A₁ + 37 * C₁) * e ∧
      |(-(F' ⟨t, h⟩).im - (F' ⟨0, s⟩).re / s * t) - (-(F' ⟨t', h'⟩).im - (F' ⟨0, s⟩).re / s * t')|
        ≤ 12 * (A₁ + 37 * C₁) * e at H
    rw [he, wt, slope]
    refine ⟨H.1, ?_⟩
    rw [stream t _ m1, stream t' _ m2]
    refine le_trans (le_of_eq (congrArg abs ?_)) H.2
    ring
  have sym : ∀ ζ, b' (starRingEnd ℂ ζ) = -starRingEnd ℂ (b' ζ) := fun ζ => reflected_conj G y' _ ζ
  exact approx_cases C₁ c₁ hC₁ hc₁ Cw cw Dw hCw hcw weak Ca hCa aff c hc0 hcb hcd hce A₁ hA₁ hA₁0 G y hr hD100 hD1
    hDrw hcr hDw' Φ₁ Φ₂ b t₀ s hs1 hsc t h t' h' y' hy'n b' hfield' hs0 hsr F finish sym hc hb hy' hb' hF

end AlignedRotor

