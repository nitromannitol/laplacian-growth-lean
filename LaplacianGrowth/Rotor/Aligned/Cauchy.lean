import LaplacianGrowth.Rotor.Aligned.PlaneDefs

/-!
# The Cauchy transform of a bounded field

`CauchyPotential_holds`, `CauchyLog_holds`, `CauchyLocal_holds`, `CauchyAffine_holds`: bounds, modulus of continuity, the
weak equation and the affine approximations of `𝒞 b`. The weak equation is the Cauchy–Pompeiu formula in polar coordinates.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory Filter Topology Metric
open scoped Classical ComplexConjugate

namespace CauchyAux

/-! ### Radial integrals -/

lemma radial (f : ℝ → ℝ) (a : ℂ) : ∫ ξ : ℂ, f ‖ξ - a‖ = 2 * Real.pi * ∫ y in Ioi (0 : ℝ), y * f y := by
  rw [integral_sub_right_eq_self (fun ξ : ℂ => f ‖ξ‖) a, integral_fun_norm_addHaar, Complex.finrank_real_complex]
  have h1 : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]
    simp
  simp only [h1, smul_eq_mul, nsmul_eq_mul, show 2 - 1 = 1 from rfl, pow_one]
  push_cast; ring

lemma radial_integrable (f : ℝ → ℝ) (a : ℂ) (h : IntegrableOn (fun y => y * f y) (Ioi 0)) :
    Integrable (fun ξ : ℂ => f ‖ξ - a‖) := by
  have h1 : Integrable (fun ξ : ℂ => f ‖ξ‖) := by
    rw [integrable_fun_norm_addHaar, Complex.finrank_real_complex]
    simpa using h
  exact h1.comp_sub_right a

/-- A radial function supported on a set of radii. -/
lemma radial_indicator (S : Set ℝ) (hS : MeasurableSet S) (g h : ℝ → ℝ) (a : ℂ)
    (e : ∀ y ∈ S ∩ Ioi 0, y * g y = h y) (hh : IntegrableOn h (S ∩ Ioi 0)) :
    Integrable (fun ξ : ℂ => S.indicator g ‖ξ - a‖) ∧
      ∫ ξ : ℂ, S.indicator g ‖ξ - a‖ = 2 * Real.pi * ∫ y in S ∩ Ioi 0, h y := by
  have h1 : ∀ y, y * S.indicator g y = S.indicator (fun y => y * g y) y := fun y => by
    by_cases hy : y ∈ S <;> simp [hy]
  have h2 : IntegrableOn (fun y => y * g y) (S ∩ Ioi 0) :=
    hh.congr_fun (fun y hy => (e y hy).symm) (hS.inter measurableSet_Ioi)
  constructor
  · refine radial_integrable _ a ?_
    simp only [h1]
    rw [IntegrableOn, integrable_indicator_iff hS, IntegrableOn, Measure.restrict_restrict hS]
    exact h2
  · rw [radial]
    simp only [h1]
    rw [setIntegral_indicator hS, inter_comm]
    congr 1
    exact setIntegral_congr_fun (hS.inter measurableSet_Ioi) e

/-- `∫ 1/|ξ - a|` over the disk of radius `r` about `a`. -/
lemma inv_disk (a : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    Integrable (fun ξ : ℂ => (Iio r).indicator (fun y => y⁻¹) ‖ξ - a‖) ∧
      ∫ ξ : ℂ, (Iio r).indicator (fun y => y⁻¹) ‖ξ - a‖ = 2 * Real.pi * r := by
  have e : Iio r ∩ Ioi 0 = Ioo 0 r := by rw [inter_comm, Ioi_inter_Iio]
  have h := radial_indicator (Iio r) measurableSet_Iio (fun y => y⁻¹) (fun _ => 1) a
    (fun y hy => mul_inv_cancel₀ (ne_of_gt hy.2)) (by rw [e]; exact integrableOn_const (by simp))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [e, setIntegral_const]
  simp [hr]

/-- `∫ 1/|ξ - a|²` over an annulus. -/
lemma inv_sq_annulus (a : ℂ) (r1 r2 : ℝ) (h1 : 0 < r1) (h2 : r1 ≤ r2) :
    Integrable (fun ξ : ℂ => (Icc r1 r2).indicator (fun y => (y ^ 2)⁻¹) ‖ξ - a‖) ∧
      ∫ ξ : ℂ, (Icc r1 r2).indicator (fun y => (y ^ 2)⁻¹) ‖ξ - a‖ = 2 * Real.pi * Real.log (r2 / r1) := by
  have e : Icc r1 r2 ∩ Ioi 0 = Icc r1 r2 := inter_eq_left.2 fun y hy => h1.trans_le hy.1
  have h := radial_indicator (Icc r1 r2) measurableSet_Icc (fun y => (y ^ 2)⁻¹) (fun y => y⁻¹) a
    (fun y hy => by
      have : y ≠ 0 := ne_of_gt hy.2
      field_simp)
    (by
      rw [e]
      exact (continuousOn_inv₀.mono fun y hy => ne_of_gt (h1.trans_le hy.1)).integrableOn_Icc)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2,
    integral_inv_of_pos h1 (h1.trans_le h2)]

/-- `∫ 1/|ξ - a|³` outside a disk. -/
lemma inv_cube_outside (a : ℂ) (r : ℝ) (hr : 0 < r) :
    Integrable (fun ξ : ℂ => (Ici r).indicator (fun y => (y ^ 3)⁻¹) ‖ξ - a‖) ∧
      ∫ ξ : ℂ, (Ici r).indicator (fun y => (y ^ 3)⁻¹) ‖ξ - a‖ = 2 * Real.pi / r := by
  have e : Ici r ∩ Ioi 0 = Ici r := inter_eq_left.2 fun y hy => hr.trans_le hy
  have e2 : EqOn (fun y : ℝ => y ^ (-2 : ℝ)) (fun y => (y ^ 2)⁻¹) (Ici r) := fun y hy => by
    have hy0 : 0 ≤ y := hr.le.trans hy
    simp only [Real.rpow_neg hy0, Real.rpow_two]
  have h := radial_indicator (Ici r) measurableSet_Ici (fun y => (y ^ 3)⁻¹) (fun y => (y ^ 2)⁻¹) a
    (fun y hy => by
      have : y ≠ 0 := ne_of_gt hy.2
      field_simp)
    (by
      rw [e, integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hr).congr_fun (e2.mono Ioi_subset_Ici_self) measurableSet_Ioi)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [e, ← setIntegral_congr_fun measurableSet_Ici e2, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num) hr]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

/-- `∫ 1/|ξ - a|` over any disk of radius `r`. -/
lemma inv_ball (c a : ℂ) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun ξ : ℂ => ‖ξ - a‖⁻¹) (ball c r) ∧ ∫ ξ in ball c r, ‖ξ - a‖⁻¹ ≤ 3 * Real.pi * r := by
  obtain ⟨i1, e1⟩ := inv_disk a r hr.le
  set g : ℂ → ℝ := fun ξ => (Iio r).indicator (fun y => y⁻¹) ‖ξ - a‖ with hg
  have hg0 : ∀ ξ, 0 ≤ g ξ := fun ξ => indicator_nonneg (fun _ _ => inv_nonneg.2 (norm_nonneg _)) _
  have hc : IntegrableOn (fun _ : ℂ => r⁻¹) (ball c r) := integrableOn_const measure_ball_lt_top.ne
  have hsum : IntegrableOn (fun ξ => g ξ + r⁻¹) (ball c r) := i1.integrableOn.add hc
  have hle : ∀ ξ : ℂ, ‖ξ - a‖⁻¹ ≤ g ξ + r⁻¹ := fun ξ => by
    by_cases h : ‖ξ - a‖ < r
    · have : g ξ = ‖ξ - a‖⁻¹ := indicator_of_mem (show ‖ξ - a‖ ∈ Iio r from h) _
      rw [this]; exact le_add_of_nonneg_right (by positivity)
    · exact (inv_anti₀ hr (not_lt.1 h)).trans (le_add_of_nonneg_left (hg0 ξ))
  have hi : IntegrableOn (fun ξ : ℂ => ‖ξ - a‖⁻¹) (ball c r) := by
    refine hsum.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((continuous_id.sub continuous_const).norm.measurable.inv).aestronglyMeasurable
    · rw [norm_inv, norm_norm]; exact hle ξ
  refine ⟨hi, (setIntegral_mono hi hsum hle).trans ?_⟩
  rw [integral_add i1.integrableOn hc, setIntegral_const]
  have h1 : ∫ ξ in ball c r, g ξ ≤ 2 * Real.pi * r :=
    (setIntegral_le_integral i1 (Eventually.of_forall hg0)).trans_eq e1
  have h2 : volume.real (ball c r) = Real.pi * r ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  rw [h2, smul_eq_mul]
  have h3 : Real.pi * r ^ 2 * r⁻¹ = Real.pi * r := by field_simp
  linarith

/-! ### Fields -/

lemma K_nonneg {K ρ : ℝ} {b : ℂ → ℂ} (hb : IsField K ρ b) : 0 ≤ K := by
  obtain ⟨ζ, h⟩ := hb.bound.exists
  exact (norm_nonneg _).trans h

/-- A bound for `∫ b g`, where `g` matters only on the support of `b`. -/
lemma norm_integral_field_le {K ρ : ℝ} {b : ℂ → ℂ} (hb : IsField K ρ b) (g : ℂ → ℂ) (m : ℂ → ℝ)
    (hm : Integrable m) (h : ∀ᵐ ξ, ‖b ξ‖ ≤ K → ‖b ξ * g ξ‖ ≤ m ξ) : ‖∫ ξ, b ξ * g ξ‖ ≤ ∫ ξ, m ξ := by
  refine norm_integral_le_of_norm_le hm ?_
  filter_upwards [h, hb.bound] with ξ h1 h2
  exact h1 h2

lemma integrable_field_mul {K ρ : ℝ} {b : ℂ → ℂ} (hb : IsField K ρ b) (g : ℂ → ℂ) (hg : Measurable g)
    (hi : IntegrableOn (fun ξ => ‖g ξ‖) (ball 0 ρ)) : Integrable (fun ξ => b ξ * g ξ) := by
  have h1 : Integrable ((ball (0 : ℂ) ρ).indicator fun ξ => K * ‖g ξ‖) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact hi.const_mul K
  refine h1.mono' (hb.meas.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hb.bound] with ξ hξ
  by_cases h : ξ ∈ ball (0 : ℂ) ρ
  · rw [indicator_of_mem h, norm_mul]
    exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
  · rw [indicator_of_notMem h, hb.support ξ (by simpa using h), zero_mul, norm_zero]

lemma norm_inv_sub (ζ ξ : ℂ) : ‖(ζ - ξ)⁻¹‖ = ‖ξ - ζ‖⁻¹ := by rw [norm_inv, norm_sub_rev]

lemma integrable_kernel {K ρ : ℝ} {b : ℂ → ℂ} (hb : IsField K ρ b) (hρ : 0 < ρ) (ζ : ℂ) :
    Integrable (fun ξ => b ξ * (ζ - ξ)⁻¹) := by
  refine integrable_field_mul hb _ (measurable_const.sub measurable_id).inv ?_
  simp only [norm_inv_sub]
  exact (inv_ball 0 ζ ρ hρ).1

lemma cauchy_eq (b : ℂ → ℂ) (ζ : ℂ) :
    cauchy b ζ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ξ, b ξ * (ζ - ξ)⁻¹ := by
  simp only [cauchy, div_eq_mul_inv]

lemma norm_two_pi_mul (z : ℂ) : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * z‖ = (2 * Real.pi)⁻¹ * ‖z‖ := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Size of `𝒞 b` for a field supported in a disk. -/
lemma norm_cauchy_le {K ρ : ℝ} {b : ℂ → ℂ} (hb : IsField K ρ b) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hs : ∀ ξ, ξ ∉ ball c r → b ξ = 0) (ζ : ℂ) : ‖cauchy b ζ‖ ≤ 3 / 2 * K * r := by
  have hK := K_nonneg hb
  obtain ⟨i1, h1⟩ := inv_ball c ζ r hr
  have h2 : ‖∫ ξ, b ξ * (ζ - ξ)⁻¹‖ ≤ ∫ ξ, (ball c r).indicator (fun ξ => K * ‖ξ - ζ‖⁻¹) ξ := by
    refine norm_integral_field_le hb _ _ ?_ (Eventually.of_forall fun ξ hξ => ?_)
    · rw [integrable_indicator_iff measurableSet_ball]; exact i1.const_mul K
    by_cases h : ξ ∈ ball c r
    · rw [indicator_of_mem h, norm_mul, norm_inv_sub]
      exact mul_le_mul_of_nonneg_right hξ (inv_nonneg.2 (norm_nonneg _))
    · rw [indicator_of_notMem h, hs ξ h, zero_mul, norm_zero]
  rw [integral_indicator measurableSet_ball, integral_const_mul] at h2
  rw [cauchy_eq, norm_two_pi_mul]
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 hK)
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  field_simp

/-! ### The modulus of continuity -/

lemma kernel_diff_bound (a a' : ℂ) (ρ d : ℝ) (hρ : 0 < ρ) (hd : ‖a - a'‖ = d) (hd0 : 0 < d) (hdρ : d ≤ ρ) :
    IntegrableOn (fun ξ => ‖(a - ξ)⁻¹ - (a' - ξ)⁻¹‖) (ball 0 ρ) ∧
      ∫ ξ in ball 0 ρ, ‖(a - ξ)⁻¹ - (a' - ξ)⁻¹‖ ≤ 21 * Real.pi * d * (1 + Real.log (ρ / d)) := by
  have hint : IntegrableOn (fun ξ => ‖(a - ξ)⁻¹ - (a' - ξ)⁻¹‖) (ball 0 ρ) := by
    have h1 := (inv_ball 0 a ρ hρ).1.add (inv_ball 0 a' ρ hρ).1
    refine h1.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (((measurable_const.sub measurable_id).inv).sub
        ((measurable_const.sub measurable_id).inv)).norm.aestronglyMeasurable
    · rw [norm_norm]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_inv_sub, norm_inv_sub]; rfl
  refine ⟨hint, ?_⟩
  obtain ⟨i1, e1⟩ := inv_disk a (d / 2) (by positivity)
  obtain ⟨i2, e2⟩ := inv_disk a' (d / 2) (by positivity)
  obtain ⟨i3, e3⟩ := inv_sq_annulus a (d / 2) (2 * ρ) (by positivity) (by linarith)
  set g1 : ℂ → ℝ := fun ξ => (Iio (d / 2)).indicator (fun y => y⁻¹) ‖ξ - a‖ with hg1
  set g2 : ℂ → ℝ := fun ξ => (Iio (d / 2)).indicator (fun y => y⁻¹) ‖ξ - a'‖ with hg2
  set g3 : ℂ → ℝ := fun ξ => (Icc (d / 2) (2 * ρ)).indicator (fun y => (y ^ 2)⁻¹) ‖ξ - a‖ with hg3
  set g4 : ℂ → ℝ := (ball (0 : ℂ) ρ).indicator fun _ => d / ρ ^ 2 with hg4
  have i4 : Integrable g4 := by
    rw [hg4, integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  have n1 : ∀ ξ, 0 ≤ g1 ξ := fun ξ => indicator_nonneg (fun _ _ => inv_nonneg.2 (norm_nonneg _)) _
  have n2 : ∀ ξ, 0 ≤ g2 ξ := fun ξ => indicator_nonneg (fun _ _ => inv_nonneg.2 (norm_nonneg _)) _
  have n3 : ∀ ξ, 0 ≤ g3 ξ := fun ξ => indicator_nonneg (fun _ _ => inv_nonneg.2 (sq_nonneg _)) _
  have n4 : ∀ ξ, 0 ≤ g4 ξ := fun ξ => indicator_nonneg (fun _ _ => by positivity) _
  set G : ℂ → ℝ := fun ξ => 2 * g1 ξ + 2 * g2 ξ + 4 * d * g3 ξ + g4 ξ with hG
  have j1 : Integrable (fun ξ => 2 * g1 ξ) := i1.const_mul 2
  have j2 : Integrable (fun ξ => 2 * g2 ξ) := i2.const_mul 2
  have j3 : Integrable (fun ξ => 4 * d * g3 ξ) := i3.const_mul (4 * d)
  have j12 : Integrable (fun ξ => 2 * g1 ξ + 2 * g2 ξ) := j1.add j2
  have j123 : Integrable (fun ξ => 2 * g1 ξ + 2 * g2 ξ + 4 * d * g3 ξ) := j12.add j3
  have iG : Integrable G := j123.add i4
  have hae : ∀ᵐ ξ : ℂ, ξ ≠ a ∧ ξ ≠ a' := by
    have h : ∀ c : ℂ, ∀ᵐ ξ : ℂ, ξ ≠ c := fun c => by
      simp [ae_iff]
    exact (h a).and (h a')
  have hle : ∀ᵐ ξ ∂volume.restrict (ball (0 : ℂ) ρ), ‖(a - ξ)⁻¹ - (a' - ξ)⁻¹‖ ≤ G ξ := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hae] with ξ hξ hb
    have hA : 0 < ‖ξ - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hξ.1)
    have hB : 0 < ‖ξ - a'‖ := norm_pos_iff.2 (sub_ne_zero.2 hξ.2)
    have hF : ‖(a - ξ)⁻¹ - (a' - ξ)⁻¹‖ = d / (‖ξ - a‖ * ‖ξ - a'‖) := by
      have h1 : a - ξ ≠ 0 := sub_ne_zero.2 (Ne.symm hξ.1)
      have h2 : a' - ξ ≠ 0 := sub_ne_zero.2 (Ne.symm hξ.2)
      rw [inv_sub_inv h1 h2, norm_div, norm_mul, show a' - ξ - (a - ξ) = a' - a by ring, norm_sub_rev a', hd,
        norm_sub_rev a, norm_sub_rev a']
    have htri : d ≤ ‖ξ - a‖ + ‖ξ - a'‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub a ξ a'
      rwa [hd, norm_sub_rev a ξ] at this
    have htri' : ‖ξ - a‖ ≤ ‖ξ - a'‖ + d := by
      have := norm_sub_le_norm_sub_add_norm_sub ξ a' a
      rwa [norm_sub_rev a' a, hd] at this
    have m1 := n1 ξ
    have m2 := n2 ξ
    have m3 := mul_nonneg (show 0 ≤ 4 * d by positivity) (n3 ξ)
    have m4 := n4 ξ
    rw [hF]
    simp only [hG]
    rcases lt_or_ge ‖ξ - a‖ (d / 2) with h1 | h1
    · have e : g1 ξ = ‖ξ - a‖⁻¹ := indicator_of_mem (show ‖ξ - a‖ ∈ Iio (d / 2) from h1) _
      have h2 : d / (‖ξ - a‖ * ‖ξ - a'‖) ≤ 2 * ‖ξ - a‖⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hA hB) hA]
        have := mul_le_mul_of_nonneg_left (show d ≤ 2 * ‖ξ - a'‖ by linarith) hA.le
        nlinarith only [this]
      rw [e] at m1 ⊢
      linarith
    rcases lt_or_ge ‖ξ - a'‖ (d / 2) with h2 | h2
    · have e : g2 ξ = ‖ξ - a'‖⁻¹ := indicator_of_mem (show ‖ξ - a'‖ ∈ Iio (d / 2) from h2) _
      have h3 : d / (‖ξ - a‖ * ‖ξ - a'‖) ≤ 2 * ‖ξ - a'‖⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hA hB) hB]
        have := mul_le_mul_of_nonneg_left (show d ≤ 2 * ‖ξ - a‖ by linarith) hB.le
        nlinarith only [this]
      rw [e] at m2 ⊢
      linarith
    have h4 : ‖ξ - a‖ ≤ 4 * ‖ξ - a'‖ := by
      rcases le_or_gt ‖ξ - a‖ (2 * d) with h | h <;> linarith
    have h5 : d / (‖ξ - a‖ * ‖ξ - a'‖) ≤ 4 * d / ‖ξ - a‖ ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hA hB) (by positivity)]
      have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hd0.le hA.le)
      nlinarith only [this]
    rcases le_or_gt ‖ξ - a‖ (2 * ρ) with h6 | h6
    · have e : g3 ξ = (‖ξ - a‖ ^ 2)⁻¹ :=
        indicator_of_mem (show ‖ξ - a‖ ∈ Icc (d / 2) (2 * ρ) from ⟨h1, h6⟩) _
      rw [e, ← div_eq_mul_inv]
      linarith
    · have e : g4 ξ = d / ρ ^ 2 := indicator_of_mem hb _
      have h7 : 4 * d / ‖ξ - a‖ ^ 2 ≤ d / ρ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := pow_le_pow_left₀ (by positivity) h6.le 2
        have := mul_le_mul_of_nonneg_left this hd0.le
        nlinarith only [this]
      rw [e]
      linarith
  refine (integral_mono_ae hint iG.integrableOn hle).trans ?_
  have hG0 : ∀ ξ, 0 ≤ G ξ := fun ξ => by
    have m1 := n1 ξ
    have m2 := n2 ξ
    have m3 := mul_nonneg (show 0 ≤ 4 * d by positivity) (n3 ξ)
    have m4 := n4 ξ
    simp only [hG]; linarith
  refine (setIntegral_le_integral iG (Eventually.of_forall hG0)).trans ?_
  have h4 : ∫ ξ, g4 ξ = Real.pi * d := by
    rw [hg4, integral_indicator measurableSet_ball, setIntegral_const, measureReal_def, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le, ENNReal.coe_toReal, NNReal.coe_real_pi,
      smul_eq_mul]
    field_simp
  have htot : ∫ ξ, G ξ = 2 * (∫ ξ, g1 ξ) + 2 * (∫ ξ, g2 ξ) + 4 * d * (∫ ξ, g3 ξ) + ∫ ξ, g4 ξ := by
    simp only [hG]
    rw [integral_add j123 i4, integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  have e1' : ∫ ξ, g1 ξ = 2 * Real.pi * (d / 2) := e1
  have e2' : ∫ ξ, g2 ξ = 2 * Real.pi * (d / 2) := e2
  have e3' : ∫ ξ, g3 ξ = 2 * Real.pi * Real.log (2 * ρ / (d / 2)) := e3
  rw [htot, e1', e2', e3', h4]
  have h5 : Real.log (2 * ρ / (d / 2)) ≤ 2 + Real.log (ρ / d) := by
    rw [show 2 * ρ / (d / 2) = 4 * (ρ / d) by field_simp; ring, Real.log_mul (by norm_num) (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have h6 : 0 ≤ Real.log (ρ / d) := Real.log_nonneg ((one_le_div hd0).2 hdρ)
  have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 8 * Real.pi * d by positivity)
  have h8 := mul_nonneg (show 0 ≤ Real.pi * d by positivity) h6
  nlinarith only [h7, h8]

lemma cauchy_sub_le {K ρ : ℝ} {b : ℂ → ℂ} (hb : IsField K ρ b) (hρ : 0 < ρ) (a a' : ℂ) (d : ℝ) (hd : ‖a - a'‖ = d)
    (hd0 : 0 < d) (hdρ : d ≤ ρ) : ‖cauchy b a - cauchy b a'‖ ≤ 11 * K * d * (1 + Real.log (ρ / d)) := by
  have hK := K_nonneg hb
  obtain ⟨i1, h1⟩ := kernel_diff_bound a a' ρ d hρ hd hd0 hdρ
  have h2 : ‖∫ ξ, b ξ * ((a - ξ)⁻¹ - (a' - ξ)⁻¹)‖ ≤
      ∫ ξ, (ball (0 : ℂ) ρ).indicator (fun ξ => K * ‖(a - ξ)⁻¹ - (a' - ξ)⁻¹‖) ξ := by
    refine norm_integral_field_le hb _ _ ?_ (Eventually.of_forall fun ξ hξ => ?_)
    · rw [integrable_indicator_iff measurableSet_ball]; exact i1.const_mul K
    by_cases h : ξ ∈ ball (0 : ℂ) ρ
    · rw [indicator_of_mem h, norm_mul]
      exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
    · rw [indicator_of_notMem h, hb.support ξ (by simpa using h), zero_mul, norm_zero]
  rw [integral_indicator measurableSet_ball, integral_const_mul] at h2
  rw [cauchy_eq, cauchy_eq, ← mul_sub, ← integral_sub (integrable_kernel hb hρ a) (integrable_kernel hb hρ a'),
    norm_two_pi_mul]
  have e : (fun ξ => b ξ * (a - ξ)⁻¹ - b ξ * (a' - ξ)⁻¹) = fun ξ => b ξ * ((a - ξ)⁻¹ - (a' - ξ)⁻¹) := by
    funext ξ; ring
  rw [e]
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 hK)
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  have h4 : 0 ≤ K * d * (1 + Real.log (ρ / d)) :=
    mul_nonneg (mul_nonneg hK hd0.le) (add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hd0).2 hdρ)))
  have h5 : (2 * Real.pi)⁻¹ * (K * (21 * Real.pi * d * (1 + Real.log (ρ / d)))) =
      21 / 2 * (K * d * (1 + Real.log (ρ / d))) := by
    field_simp
  rw [h5]
  linarith

lemma continuous_cauchy {K ρ : ℝ} {b : ℂ → ℂ} (hb : IsField K ρ b) (hρ : 0 < ρ) : Continuous (cauchy b) := by
  refine continuous_iff_continuousAt.2 fun a' => ?_
  set g : ℝ → ℝ := fun d => 11 * K * (d * (1 + Real.log ρ) - d * Real.log d) with hg
  have hgc : Continuous g :=
    continuous_const.mul ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)
  have h0 : Tendsto (fun a => g ‖a - a'‖) (𝓝 a') (𝓝 0) := by
    have h1 : Continuous (fun a => g ‖a - a'‖) := hgc.comp (continuous_id.sub continuous_const).norm
    have h2 := h1.tendsto a'
    have h3 : g ‖a' - a'‖ = 0 := by simp [hg]
    rwa [h3] at h2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) ?_ h0
  filter_upwards [ball_mem_nhds a' hρ] with a ha
  rw [mem_ball, dist_eq_norm] at ha
  rcases (norm_nonneg (a - a')).eq_or_lt with h | h
  · have : a = a' := sub_eq_zero.1 (norm_eq_zero.1 h.symm)
    simp [this, hg]
  refine (cauchy_sub_le hb hρ a a' _ rfl h ha.le).trans_eq ?_
  simp only [hg]
  rw [Real.log_div hρ.ne' h.ne']; ring

/-! ### The Cauchy–Pompeiu formula -/

lemma gradC_eq (φ : ℂ → ℝ) (z : ℂ) :
    gradC φ z = (fderiv ℝ φ z 1 : ℂ) + (fderiv ℝ φ z Complex.I : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [gradC]

lemma continuous_gradC (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) : Continuous (gradC φ) := by
  have h := hφ.continuous_fderiv one_ne_zero
  have e : gradC φ = fun z => (fderiv ℝ φ z 1 : ℂ) + (fderiv ℝ φ z Complex.I : ℂ) * Complex.I :=
    funext (gradC_eq φ)
  rw [e]
  exact (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).add
    ((Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).mul continuous_const)

lemma gradC_eq_zero (φ : ℂ → ℝ) (z : ℂ) (h : fderiv ℝ φ z = 0) : gradC φ z = 0 := by
  rw [gradC_eq, h]; simp

lemma pompeiu (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (ξ : ℂ) :
    ∫ ζ, gradC φ ζ * (ζ - ξ)⁻¹ = -((2 * Real.pi : ℝ) : ℂ) * (φ ξ : ℂ) := by
  obtain ⟨M, hM⟩ := hc.isBounded.subset_closedBall 0
  set R : ℝ := |M| + ‖ξ‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  set e : ℝ → ℂ := fun θ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I with he
  set e' : ℝ → ℂ := fun θ => -(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * Complex.I with he'
  have hec : Continuous e := (Complex.continuous_ofReal.comp Real.continuous_cos).add
    ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const)
  have he'c : Continuous e' := (Complex.continuous_ofReal.comp Real.continuous_sin).neg.add
    ((Complex.continuous_ofReal.comp Real.continuous_cos).mul continuous_const)
  have hen : ∀ θ, ‖e θ‖ = 1 := fun θ => by
    simp only [he]
    rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.norm_cos_add_sin_mul_I]
  have hfar : ∀ r θ : ℝ, R ≤ r → ξ + (r : ℂ) * e θ ∉ tsupport φ := by
    intro r θ hr h
    have h1 := hM h
    rw [mem_closedBall, dist_zero_right] at h1
    have h2 := norm_sub_le_norm_add ((r : ℂ) * e θ) ξ
    rw [norm_mul, hen, mul_one, Complex.norm_real, Real.norm_of_nonneg (hR0.le.trans hr), add_comm] at h2
    have h3 := le_abs_self M
    linarith
  set Dr : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ (ξ + (p.1 : ℂ) * e p.2) (e p.2) with hDr
  set Dt : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ (ξ + (p.1 : ℂ) * e p.2) (e' p.2) with hDt
  have hpt : Continuous fun p : ℝ × ℝ => ξ + (p.1 : ℂ) * e p.2 :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul (hec.comp continuous_snd))
  have hfd := hφ.continuous_fderiv one_ne_zero
  have hDrc : Continuous Dr := (hfd.comp hpt).clm_apply (hec.comp continuous_snd)
  have hDtc : Continuous Dt := (hfd.comp hpt).clm_apply (he'c.comp continuous_snd)
  have hzero : ∀ r θ : ℝ, R ≤ r → Dr (r, θ) = 0 ∧ Dt (r, θ) = 0 := by
    intro r θ hr
    have h1 := fderiv_of_notMem_tsupport ℝ (hfar r θ hr)
    constructor
    · simp only [hDr, h1, zero_apply]
    · simp only [hDt, h1, zero_apply]
  set S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi with hS
  have hSm : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  have hint : ∀ D : ℝ × ℝ → ℝ, Continuous D → (∀ r θ : ℝ, R ≤ r → D (r, θ) = 0) → IntegrableOn D S := by
    intro D hD h0
    have h1 : IntegrableOn D (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) :=
      hD.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine h1.of_forall_sdiff_eq_zero hSm fun p hp => h0 p.1 p.2 ?_
    obtain ⟨⟨h2, h3⟩, h4⟩ := hp
    by_contra h
    exact h4 ⟨⟨le_of_lt h2, (not_le.1 h).le⟩, Ioo_subset_Icc_self h3⟩
  have iDr := hint Dr hDrc fun r θ hr => (hzero r θ hr).1
  have iDt := hint Dt hDtc fun r θ hr => (hzero r θ hr).2
  have hvol : (volume.restrict S : Measure (ℝ × ℝ)) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_restrict]
  -- the radial part
  have h1 : ∫ p in S, Dr p = -(2 * Real.pi) * φ ξ := by
    have iDr' := iDr
    rw [IntegrableOn, hvol] at iDr'
    rw [hvol, integral_prod_symm _ iDr']
    have h2 : ∀ θ, ∫ r in Ioi (0 : ℝ), Dr (r, θ) = -φ ξ := by
      intro θ
      have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => φ (ξ + (r : ℂ) * e θ)) (Dr (r, θ)) r := by
        intro r
        have h3 : HasDerivAt (fun r : ℝ => ξ + (r : ℂ) * e θ) (e θ) r := by
          have h4 := ((hasDerivAt_id r).ofReal_comp.mul_const (e θ)).const_add ξ
          simpa using h4
        exact ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt r h3
      have hi : IntegrableOn (fun r => Dr (r, θ)) (Ioi 0) := by
        have h3 : IntegrableOn (fun r => Dr (r, θ)) (Icc 0 R) :=
          (hDrc.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact isCompact_Icc
        refine h3.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => (hzero r θ ?_).1
        by_contra h
        exact hr.2 ⟨le_of_lt hr.1, (not_le.1 h).le⟩
      have ht : Tendsto (fun r : ℝ => φ (ξ + (r : ℂ) * e θ)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop R] with r hr
        exact (image_eq_zero_of_notMem_tsupport (hfar r θ hr)).symm
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hd r) hi ht]
      simp
    simp only [h2]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
    ring
  -- the angular part
  have h2 : ∫ p in S, Dt p = 0 := by
    have iDt' := iDt
    rw [IntegrableOn, hvol] at iDt'
    rw [hvol, integral_prod _ iDt']
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => φ (ξ + (r : ℂ) * e θ)) (r * Dt (r, θ)) θ := by
      intro θ
      have h3 : HasDerivAt e (e' θ) θ := by
        have h4 := (Real.hasDerivAt_cos θ).ofReal_comp.add ((Real.hasDerivAt_sin θ).ofReal_comp.mul_const Complex.I)
        simp only [Complex.ofReal_neg] at h4
        exact h4
      have h4 := ((hφ.differentiable one_ne_zero) (ξ + (r : ℂ) * e θ)).hasFDerivAt.comp_hasDerivAt θ
        ((h3.const_mul (r : ℂ)).const_add ξ)
      have h5 : fderiv ℝ φ (ξ + (r : ℂ) * e θ) ((r : ℂ) * e' θ) = r * Dt (r, θ) := by
        have h7 : (r : ℂ) * e' θ = r • e' θ := Complex.real_smul.symm
        rw [h7, map_smul, smul_eq_mul]
      rw [h5] at h4
      exact h4
    have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
      (fun θ _ => hd θ) ((continuous_const.mul (hDtc.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    have h7 : e Real.pi = e (-Real.pi) := by simp [he]
    rw [h7, sub_self, intervalIntegral.integral_const_mul, mul_eq_zero] at h6
    rcases h6 with h6 | h6
    · exact absurd h6 (ne_of_gt hr)
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo] at h6
    exact h6
  -- polar coordinates
  have h3 : ∫ ζ, gradC φ ζ * (ζ - ξ)⁻¹ = ∫ w, gradC φ (ξ + w) * w⁻¹ := by
    rw [← integral_add_left_eq_self (fun ζ => gradC φ ζ * (ζ - ξ)⁻¹) ξ]
    simp only [add_sub_cancel_left]
  have h4 : ∫ p in S, p.1 • (gradC φ (ξ + Complex.polarCoord.symm p) * (Complex.polarCoord.symm p)⁻¹) =
      ∫ p in S, ((Dr p : ℂ) + (Dt p : ℂ) * Complex.I) := by
    refine setIntegral_congr_fun hSm fun p hp => ?_
    have hp1 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hp.1)
    have hz : Complex.polarCoord.symm p = (p.1 : ℂ) * e p.2 := Complex.polarCoord_symm_apply p
    have hinv : (e p.2)⁻¹ = (Real.cos p.2 : ℂ) - (Real.sin p.2 : ℂ) * Complex.I := by
      refine inv_eq_of_mul_eq_one_right ?_
      have h5 : (Real.cos p.2 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq p.2
      simp only [he]
      linear_combination h5 - (Real.sin p.2 : ℂ) ^ 2 * Complex.I_sq
    have hlin : ∀ (w : ℂ) (c s : ℝ), fderiv ℝ φ w ((c : ℂ) + (s : ℂ) * Complex.I) =
        c * fderiv ℝ φ w 1 + s * fderiv ℝ φ w Complex.I := by
      intro w c s
      have h6 : (c : ℂ) + (s : ℂ) * Complex.I = c • (1 : ℂ) + s • Complex.I := by
        rw [Complex.real_smul, Complex.real_smul, mul_one]
      rw [h6, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hlin' : ∀ (w : ℂ) (c s : ℝ), fderiv ℝ φ w (-(s : ℂ) + (c : ℂ) * Complex.I) =
        -s * fderiv ℝ φ w 1 + c * fderiv ℝ φ w Complex.I := by
      intro w c s
      have := hlin w (-s) c
      rwa [Complex.ofReal_neg] at this
    rw [hz, Complex.real_smul, mul_inv, hinv]
    simp only [hDr, hDt, he, he']
    rw [hlin, hlin', gradC_eq]
    push_cast
    field_simp
    linear_combination (-(fderiv ℝ φ (ξ + (p.1 : ℂ) * (Complex.cos p.2 + Complex.sin p.2 * Complex.I)) Complex.I : ℂ) *
      Complex.sin p.2) * Complex.I_sq
  rw [h3, ← Complex.integral_comp_polarCoord_symm, polarCoord_target, ← hS, h4]
  have iDr2 : Integrable (fun p => (Dr p : ℂ)) (volume.restrict S) := iDr.ofReal
  have iDt2 : Integrable (fun p => (Dt p : ℂ) * Complex.I) (volume.restrict S) := iDt.ofReal.mul_const _
  rw [integral_add iDr2 iDt2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, h1, h2]
  push_cast; ring

/-! ### Cut-offs -/

/-- A smooth radial cut-off: one on the unit disk, zero outside the disk of radius 2. -/
noncomputable def chi (z : ℂ) : ℝ := Real.smoothTransition ((4 - ‖z‖ ^ 2) / 3)

lemma chi_contDiff : ContDiff ℝ 1 chi :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)

lemma chi_nonneg (z : ℂ) : 0 ≤ chi z := Real.smoothTransition.nonneg _

lemma chi_le_one (z : ℂ) : chi z ≤ 1 := Real.smoothTransition.le_one _

lemma chi_one {z : ℂ} (h : ‖z‖ ≤ 1) : chi z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := pow_le_pow_left₀ (norm_nonneg z) h 2
  linarith

lemma chi_zero {z : ℂ} (h : 2 ≤ ‖z‖) : chi z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := pow_le_pow_left₀ (by norm_num) h 2
  linarith

lemma chi_conj (z : ℂ) : chi (conj z) = chi z := by
  unfold chi; rw [Complex.norm_conj]

lemma chi_compact : HasCompactSupport chi := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz => chi_zero ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hz
  exact hz.le

/-- The kernel `1/z` with its singularity cut away. -/
noncomputable def kk (z : ℂ) : ℂ := (1 - (chi z : ℂ)) * z⁻¹

lemma kk_contDiff : ContDiff ℝ 1 kk := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = 0
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    subst hz
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
    rw [mem_ball, dist_zero_right] at hw
    simp [kk, chi_one hw.le]
  · have h1 : ContDiffAt ℝ 1 (fun w => (chi w : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z chi_contDiff.contDiffAt
    exact (contDiffAt_const.sub h1).mul (contDiffAt_inv ℝ hz)

lemma kk_norm (z : ℂ) : ‖kk z‖ ≤ 1 := by
  unfold kk
  rcases le_or_gt ‖z‖ 1 with h | h
  · simp [chi_one h]
  rw [norm_mul, norm_inv]
  have h1 : ‖1 - (chi z : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := chi_nonneg z
    have := chi_le_one z
    constructor <;> linarith
  have h2 : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le
  exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)

lemma kk_fderiv : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖fderiv ℝ kk z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn
    (kk_contDiff.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨|M| + 1, by positivity, fun z => ?_⟩
  rcases le_or_gt ‖z‖ 3 with h | h
  · have := hM z (by simpa using h)
    have := le_abs_self M
    linarith
  have hz : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h; linarith
  have he : kk =ᶠ[𝓝 z] fun w => w⁻¹ := by
    have : {w : ℂ | 2 < ‖w‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (by simp; linarith)
    filter_upwards [this] with w hw
    simp [kk, chi_zero (le_of_lt hw)]
  have hd : HasFDerivAt (fun w : ℂ => w⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ) z :=
    (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  rw [he.fderiv_eq, hd.fderiv, ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton,
    norm_neg, norm_inv, norm_pow]
  have h1 : (‖z‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have := abs_nonneg M
  linarith

lemma chi_fderiv : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖fderiv ℝ chi z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (chi_compact.fderiv ℝ).exists_bound_of_continuous (chi_contDiff.continuous_fderiv one_ne_zero)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

lemma kk_cut (w : ℂ) (lam : ℝ) (hl : 0 < lam) : w⁻¹ - kk (w / lam) / lam = (chi (w / lam) : ℂ) * w⁻¹ := by
  have h : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  unfold kk
  rw [inv_div]
  field_simp
  ring

/-- Adding the part of the kernel cut away near the singularity to the bound for the truncated kernel. -/
theorem near_cut
    (M1 : ℝ) (M0 : ℝ) (N : ℝ) (K : ℝ) (ρ : ℝ) (b : ℂ → ℂ) (hb : IsField K ρ b) (R : ℝ) (lam : ℝ) (δ : ℝ)
    (hl : 0 < lam) (ζ : ℂ) (hK : 0 ≤ K) (Φ : ℂ → ℂ)
    (hΦ : Φ = fun (ξ : ℂ) => (↑(chi (ξ / (↑R : ℂ))) : ℂ) * (kk ((ζ - ξ) / (↑lam : ℂ)) / (↑lam : ℂ)))
    (d1 : ContDiff ℝ 1 fun (ξ : ℂ) => chi (ξ / (↑R : ℂ))) (hΦc : ContDiff ℝ 1 Φ) (hln : ‖(↑lam : ℂ)‖ = lam)
    (hΦn : ∀ (ξ : ℂ), ‖Φ ξ‖ ≤ 1 / lam) (hbρ : Integrable (fun (ξ : ℂ) => b ξ) volume)
    (hmain : ‖∫ (ξ : ℂ), b ξ * Φ ξ‖ ≤ 2 * N * R * δ / lam ^ 2)
    (hN : N = 2 * (M1 + M0) + 1) :
    ‖∫ (ξ : ℂ), (↑(chi (ξ / (↑R : ℂ))) : ℂ) * b ξ * (ζ - ξ)⁻¹‖ ≤
  2 * N * R * δ / lam ^ 2 + 4 * Real.pi * K * lam := by
  subst hΦ
  subst hN
  set N : ℝ := 2 * (M1 + M0) + 1 with hN
  set Φ : ℂ → ℂ := fun ξ => (chi (ξ / R) : ℂ) * (kk ((ζ - ξ) / lam) / lam) with hΦ
  -- the part cut away
  obtain ⟨j1, e1⟩ := inv_disk ζ (2 * lam) (by positivity)
  set g : ℂ → ℂ := fun ξ => (chi (ξ / R) : ℂ) * ((chi ((ζ - ξ) / lam) : ℂ) * (ζ - ξ)⁻¹) with hg
  have hcut : ‖∫ ξ, b ξ * g ξ‖ ≤ ∫ ξ, K * (Iio (2 * lam)).indicator (fun y => y⁻¹) ‖ξ - ζ‖ := by
    refine norm_integral_field_le hb _ _ (j1.const_mul K) (Eventually.of_forall fun ξ hξ => ?_)
    have n0 : 0 ≤ (Iio (2 * lam)).indicator (fun y => y⁻¹) ‖ξ - ζ‖ :=
      indicator_nonneg (fun _ _ => inv_nonneg.2 (norm_nonneg _)) _
    rw [norm_mul]
    refine mul_le_mul hξ ?_ (norm_nonneg _) hK
    simp only [hg]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (chi_nonneg _),
      Real.norm_of_nonneg (chi_nonneg _), norm_inv_sub]
    rcases lt_or_ge ‖ξ - ζ‖ (2 * lam) with h | h
    · rw [indicator_of_mem (show ‖ξ - ζ‖ ∈ Iio (2 * lam) from h)]
      have h1 := mul_le_mul (chi_le_one (ξ / R))
        (mul_le_mul_of_nonneg_right (chi_le_one ((ζ - ξ) / lam)) (inv_nonneg.2 (norm_nonneg (ξ - ζ))))
        (mul_nonneg (chi_nonneg _) (by positivity)) zero_le_one
      rwa [one_mul, one_mul] at h1
    · have h1 : chi ((ζ - ξ) / lam) = 0 := by
        refine chi_zero ?_
        rw [norm_div, hln, le_div_iff₀ hl, norm_sub_rev]; exact h
      rw [h1]; simpa using n0
  rw [integral_const_mul, e1] at hcut
  have hχR : ∀ ξ, ‖(chi (ξ / R) : ℂ)‖ ≤ 1 := fun ξ => by
    rw [Complex.norm_real, Real.norm_of_nonneg (chi_nonneg _)]; exact chi_le_one _
  have iA : Integrable (fun ξ => b ξ * Φ ξ) := by
    refine hbρ.mul_bdd (c := 1 / lam) hΦc.continuous.aestronglyMeasurable (Eventually.of_forall hΦn)
  have hρ' : IsField K ρ (fun ξ => (chi (ξ / R) : ℂ) * b ξ) := by
    refine ⟨(Complex.continuous_ofReal.comp d1.continuous).aestronglyMeasurable.mul hb.meas, ?_, fun ξ h => ?_⟩
    · filter_upwards [hb.bound] with ξ hξ
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχR ξ)).trans hξ
    · rw [hb.support ξ h, mul_zero]
  have iT : Integrable (fun ξ => (chi (ξ / R) : ℂ) * b ξ * (ζ - ξ)⁻¹) := by
    rcases le_or_gt ρ 0 with h | h
    · have : (fun ξ => (chi (ξ / R) : ℂ) * b ξ * (ζ - ξ)⁻¹) = fun _ => 0 := by
        funext ξ
        rw [hb.support ξ (h.trans (norm_nonneg _)), mul_zero, zero_mul]
      rw [this]; exact integrable_zero _ _ _
    · exact integrable_kernel hρ' h ζ
  have hdec : ∀ ξ, (chi (ξ / R) : ℂ) * b ξ * (ζ - ξ)⁻¹ = b ξ * Φ ξ + b ξ * g ξ := by
    intro ξ
    have h1 := kk_cut (ζ - ξ) lam hl
    simp only [hΦ, hg]
    linear_combination (chi (ξ / R) : ℂ) * b ξ * h1
  have iB : Integrable (fun ξ => b ξ * g ξ) := by
    refine (iT.sub iA).congr (Eventually.of_forall fun ξ => ?_)
    simp only [Pi.sub_apply, hdec]; ring
  simp only [hdec]
  rw [integral_add iA iB]
  refine (norm_add_le _ _).trans (add_le_add hmain (hcut.trans_eq ?_))
  ring

/-- **The near part** of `𝒞 b`: truncation of the kernel and the weak estimate. -/
lemma near_bound : ∃ N : ℝ, 0 < N ∧ ∀ (K ρ : ℝ) (b : ℂ → ℂ), IsField K ρ b → ∀ R lam δ : ℝ, 0 < lam → lam ≤ R →
    (∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ closedBall 0 (2 * R) → (∀ ζ, |φ ζ| ≤ 1) → (∀ ζ, ‖gradC φ ζ‖ ≤ 1 / R) →
      ‖∫ ζ, (φ ζ : ℂ) * b ζ‖ ≤ δ) →
    ∀ ζ : ℂ, ‖∫ ξ, ((chi (ξ / R) : ℂ) * b ξ) * (ζ - ξ)⁻¹‖ ≤ 2 * N * R * δ / lam ^ 2 + 4 * Real.pi * K * lam := by
  obtain ⟨M1, hM10, hM1⟩ := kk_fderiv
  obtain ⟨M0, hM00, hM0⟩ := chi_fderiv
  set N : ℝ := 2 * (M1 + M0) + 1 with hN
  have hN0 : 0 < N := by positivity
  refine ⟨N, hN0, ?_⟩
  intro K ρ b hb R lam δ hl hlR htest ζ
  have hK := K_nonneg hb
  have hR0 : 0 < R := hl.trans_le hlR
  set Φ : ℂ → ℂ := fun ξ => (chi (ξ / R) : ℂ) * (kk ((ζ - ξ) / lam) / lam) with hΦ
  have d1 : ContDiff ℝ 1 (fun ξ : ℂ => chi (ξ / R)) := chi_contDiff.comp (contDiff_id.div_const _)
  have d2 : ContDiff ℝ 1 (fun ξ : ℂ => kk ((ζ - ξ) / lam) / lam) :=
    (kk_contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).div_const _
  have hΦc : ContDiff ℝ 1 Φ := (Complex.ofRealCLM.contDiff.comp d1).mul d2
  have hln : ‖(lam : ℂ)‖ = lam := by rw [Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have hΦn : ∀ ξ, ‖Φ ξ‖ ≤ 1 / lam := by
    intro ξ
    simp only [hΦ]
    rw [norm_mul, norm_div, hln, Complex.norm_real, Real.norm_of_nonneg (chi_nonneg _)]
    have h1 := mul_le_mul (chi_le_one (ξ / R)) (div_le_div_of_nonneg_right (kk_norm ((ζ - ξ) / lam)) hl.le)
      (by positivity) zero_le_one
    rwa [one_mul] at h1
  have hΦ0 : ∀ ξ, 2 * R < ‖ξ‖ → Φ ξ = 0 := by
    intro ξ h
    have h1 : chi (ξ / R) = 0 := by
      refine chi_zero ?_
      rw [norm_div, hRn, le_div_iff₀ hR0]
      exact h.le
    simp only [hΦ, h1, Complex.ofReal_zero, zero_mul]
  have hΦd : ∀ ξ, ‖fderiv ℝ Φ ξ‖ ≤ (M1 + M0) / lam ^ 2 := by
    intro ξ
    have a1 : HasFDerivAt (fun ξ : ℂ => chi (ξ / R))
        ((fderiv ℝ chi (ξ / R)).comp ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ)) ξ := by
      have h1 : HasFDerivAt (fun ξ : ℂ => ξ / (R : ℂ)) ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) ξ := by
        have h2 := (R⁻¹ • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := ξ)
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        simp [div_eq_inv_mul]
      exact ((chi_contDiff.differentiable one_ne_zero) _).hasFDerivAt.comp ξ h1
    have a2 : HasFDerivAt (fun ξ : ℂ => kk ((ζ - ξ) / lam))
        ((fderiv ℝ kk ((ζ - ξ) / lam)).comp ((-lam⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ)) ξ := by
      have h1 : HasFDerivAt (fun ξ : ℂ => (ζ - ξ) / (lam : ℂ)) ((-lam⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) ξ := by
        have h2 := (((-lam⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := ξ)).const_add (ζ / (lam : ℂ))
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        simp [div_eq_inv_mul]
        ring
      exact ((kk_contDiff.differentiable one_ne_zero) _).hasFDerivAt.comp ξ h1
    have a3 := (Complex.ofRealCLM.hasFDerivAt.comp ξ a1).mul
      ((ContinuousLinearMap.mul ℝ ℂ (lam : ℂ)⁻¹).hasFDerivAt.comp ξ a2)
    have a4 : HasFDerivAt Φ _ ξ := a3.congr_of_eventuallyEq (Eventually.of_forall fun w => by
      simp [hΦ, div_eq_inv_mul])
    rw [a4.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
      smul_eq_mul]
    have b1 : ‖fderiv ℝ kk ((ζ - ξ) / lam) ((-lam⁻¹ : ℝ) • v)‖ ≤ M1 * (lam⁻¹ * ‖v‖) := by
      refine (ContinuousLinearMap.le_of_opNorm_le _ (hM1 _) _).trans_eq ?_
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hl.le)]
    have b2 : ‖fderiv ℝ chi (ξ / R) ((R⁻¹ : ℝ) • v)‖ ≤ M0 * (R⁻¹ * ‖v‖) := by
      refine (ContinuousLinearMap.le_of_opNorm_le _ (hM0 _) _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, hln, Complex.norm_real, Real.norm_of_nonneg (chi_nonneg _),
      Complex.norm_real]
    have c1 : chi (ξ / R) * (lam⁻¹ * ‖fderiv ℝ kk ((ζ - ξ) / lam) ((-lam⁻¹ : ℝ) • v)‖) ≤
        M1 / lam ^ 2 * ‖v‖ := by
      have h1 := mul_le_mul (chi_le_one (ξ / R)) (mul_le_mul_of_nonneg_left b1 (inv_nonneg.2 hl.le))
        (by positivity) zero_le_one
      refine h1.trans_eq ?_
      field_simp
    have c2 : lam⁻¹ * ‖kk ((ζ - ξ) / lam)‖ * ‖fderiv ℝ chi (ξ / R) ((R⁻¹ : ℝ) • v)‖ ≤ M0 / lam ^ 2 * ‖v‖ := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (kk_norm ((ζ - ξ) / lam)) (inv_nonneg.2 hl.le)) b2
        (norm_nonneg _) (by positivity)
      refine h1.trans ?_
      rw [mul_one]
      have h2 : R⁻¹ ≤ lam⁻¹ := inv_anti₀ hl hlR
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
        hM00) (inv_nonneg.2 hl.le)
      refine h3.trans_eq ?_
      field_simp
    have e : (M1 + M0) / lam ^ 2 * ‖v‖ = M1 / lam ^ 2 * ‖v‖ + M0 / lam ^ 2 * ‖v‖ := by ring
    rw [e]
    exact add_le_add c1 c2
  -- the two real tests
  set c : ℝ := lam ^ 2 / (R * N) with hc
  have hc0 : 0 < c := by positivity
  have hbρ : Integrable (fun ξ => b ξ) := by
    have h1 := integrable_field_mul hb (fun _ => 1) measurable_const
      (by simpa using integrableOn_const (μ := volume) (s := ball (0 : ℂ) ρ) (C := (1 : ℝ)) measure_ball_lt_top.ne)
    simpa using h1
  have htest' : ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 → ‖∫ ξ, (L (Φ ξ) : ℂ) * b ξ‖ ≤ δ / c := by
    intro L hL
    set φ : ℂ → ℝ := fun ξ => c * L (Φ ξ) with hφ
    have hφc : ContDiff ℝ 1 φ := contDiff_const.mul (L.contDiff.comp hΦc)
    have hsupp : tsupport φ ⊆ closedBall 0 (2 * R) := by
      refine closure_minimal (fun ξ hξ => ?_) isClosed_closedBall
      rw [mem_closedBall, dist_zero_right]
      by_contra h
      exact hξ (by simp [hφ, hΦ0 ξ (not_le.1 h)])
    have hsize : ∀ ξ, |φ ξ| ≤ 1 := by
      intro ξ
      have h1 : |L (Φ ξ)| ≤ 1 / lam := by
        rw [← Real.norm_eq_abs]
        refine (L.le_of_opNorm_le hL _).trans ?_
        rw [one_mul]; exact hΦn ξ
      simp only [hφ]
      rw [abs_mul, abs_of_pos hc0]
      refine (mul_le_mul_of_nonneg_left h1 hc0.le).trans ?_
      rw [hc, div_mul_div_comm, mul_one, div_le_one (by positivity)]
      have h2 : 1 ≤ N := by rw [hN]; linarith
      have h3 := mul_le_mul hlR (le_mul_of_one_le_right hl.le h2) hl.le hR0.le
      nlinarith only [h3]
    have hgrad : ∀ ξ, ‖gradC φ ξ‖ ≤ 1 / R := by
      intro ξ
      have h1 : HasFDerivAt φ (c • L.comp (fderiv ℝ Φ ξ)) ξ :=
        (L.hasFDerivAt.comp ξ ((hΦc.differentiable one_ne_zero) ξ).hasFDerivAt).const_mul c
      have h2 : ∀ w : ℂ, ‖w‖ = 1 → |fderiv ℝ φ ξ w| ≤ c * ((M1 + M0) / lam ^ 2) := by
        intro w hw
        rw [h1.fderiv, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul,
          abs_mul, abs_of_pos hc0, ← Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((L.le_of_opNorm_le hL _).trans ?_) hc0.le
        rw [one_mul]
        refine (ContinuousLinearMap.le_of_opNorm_le _ (hΦd ξ) _).trans_eq ?_
        rw [hw, mul_one]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h3 := h2 1 norm_one
      have h4 := h2 Complex.I Complex.norm_I
      have h5 : c * ((M1 + M0) / lam ^ 2) + c * ((M1 + M0) / lam ^ 2) ≤ 1 / R := by
        have e : c * ((M1 + M0) / lam ^ 2) + c * ((M1 + M0) / lam ^ 2) = 2 * (M1 + M0) / N / R := by
          rw [hc]; field_simp; ring
        rw [e]
        refine div_le_div_of_nonneg_right ?_ hR0.le
        rw [div_le_one hN0, hN]; linarith
      exact (add_le_add h3 h4).trans h5
    have h1 := htest φ hφc hsupp hsize hgrad
    have h2 : ∫ ξ, (φ ξ : ℂ) * b ξ = (c : ℂ) * ∫ ξ, (L (Φ ξ) : ℂ) * b ξ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [hφ]; push_cast; ring
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le] at h1
    rw [le_div_iff₀ hc0, mul_comm]; exact h1
  have hre := htest' Complex.reCLM (le_of_eq Complex.reCLM_norm)
  have him := htest' Complex.imCLM (le_of_eq Complex.imCLM_norm)
  have hLi : ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 → Integrable (fun ξ => (L (Φ ξ) : ℂ) * b ξ) := by
    intro L hL
    refine hbρ.bdd_mul (c := 1 / lam) ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (Complex.continuous_ofReal.comp (L.continuous.comp hΦc.continuous)).aestronglyMeasurable
    · rw [Complex.norm_real]
      refine (L.le_of_opNorm_le hL _).trans ?_
      rw [one_mul]; exact hΦn ξ
  have i1 := hLi Complex.reCLM (le_of_eq Complex.reCLM_norm)
  have i2 := hLi Complex.imCLM (le_of_eq Complex.imCLM_norm)
  have hsplit : ∫ ξ, b ξ * Φ ξ = (∫ ξ, (Complex.reCLM (Φ ξ) : ℂ) * b ξ) +
      Complex.I * ∫ ξ, (Complex.imCLM (Φ ξ) : ℂ) * b ξ := by
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    linear_combination (-(b ξ)) * Complex.re_add_im (Φ ξ)
  have hmain : ‖∫ ξ, b ξ * Φ ξ‖ ≤ 2 * N * R * δ / lam ^ 2 := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (add_le_add hre him).trans_eq ?_
    rw [hc]; field_simp; ring
  exact near_cut M1 M0 N K ρ b hb R lam δ hl ζ hK Φ hΦ d1 hΦc hln hΦn hbρ hmain hN

end CauchyAux

open CauchyAux

theorem CauchyPotential_holds : CauchyPotential := by
  refine ⟨2, two_pos, fun K ρ b hρ hb => ?_⟩
  have hK := K_nonneg hb
  refine ⟨continuous_cauchy hb hρ, fun ζ => ?_, fun φ hφ => ?_⟩
  · refine (norm_cauchy_le hb 0 ρ hρ (fun ξ h => hb.support ξ (by simpa using h)) ζ).trans ?_
    have := mul_nonneg hK hρ.le
    linarith
  have hφ1 : ContDiff ℝ 1 φ := hφ.smooth.of_le (by exact_mod_cast le_top)
  have hgc := continuous_gradC φ hφ1
  obtain ⟨r, hr⟩ := hφ.compact.isBounded.subset_closedBall 0
  set R : ℝ := |r| + 1 with hR
  have hR0 : 0 < R := by positivity
  have hg0 : ∀ ζ, ζ ∉ ball (0 : ℂ) R → gradC φ ζ = 0 := by
    intro ζ h
    refine gradC_eq_zero φ ζ (fderiv_of_notMem_tsupport ℝ fun h1 => h ?_)
    have h2 := hr h1
    rw [mem_closedBall, dist_zero_right] at h2
    rw [mem_ball, dist_zero_right]
    have := le_abs_self r
    linarith
  have hgs : HasCompactSupport (gradC φ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun ζ h => hg0 ζ fun h1 => h ?_
    exact ball_subset_closedBall h1
  obtain ⟨M, hM⟩ := hgs.exists_bound_of_continuous hgc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set F : ℂ → ℂ → ℂ := fun ζ ξ => b ξ * (ζ - ξ)⁻¹ * gradC φ ζ with hF
  have hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    refine (hb.meas.comp_snd.mul ?_).mul (hgc.comp continuous_fst).aestronglyMeasurable
    exact ((measurable_fst.sub measurable_snd).inv).aestronglyMeasurable
  have hFn : ∀ ξ ζ, ‖F ζ ξ‖ ≤ ‖b ξ‖ * M * (ball (0 : ℂ) R).indicator (fun ζ => ‖ζ - ξ‖⁻¹) ζ := by
    intro ξ ζ
    by_cases h : ζ ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem h]
      simp only [hF]
      rw [norm_mul, norm_mul, norm_inv]
      have := mul_le_mul_of_nonneg_left (hM ζ) (mul_nonneg (norm_nonneg (b ξ)) (inv_nonneg.2 (norm_nonneg (ζ - ξ))))
      refine this.trans_eq ?_
      ring
    · rw [indicator_of_notMem h]
      simp [hF, hg0 ζ h]
  have hmaj : ∀ ξ : ℂ, Integrable ((ball (0 : ℂ) R).indicator fun ζ => ‖ζ - ξ‖⁻¹) := fun ξ => by
    rw [integrable_indicator_iff measurableSet_ball]; exact (inv_ball 0 ξ R hR0).1
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [integrable_prod_iff' hFm]
    have hsec : ∀ ξ, Integrable (fun ζ => F ζ ξ) := by
      intro ξ
      refine ((hmaj ξ).const_mul (‖b ξ‖ * M)).mono' ?_ (Eventually.of_forall (hFn ξ))
      exact ((((measurable_id.sub measurable_const).inv).const_mul (b ξ)).mul hgc.measurable).aestronglyMeasurable
    refine ⟨Eventually.of_forall hsec, ?_⟩
    have h1 : Integrable ((ball (0 : ℂ) ρ).indicator fun _ => K * M * (3 * Real.pi * R)) := by
      rw [integrable_indicator_iff measurableSet_ball]; exact integrableOn_const measure_ball_lt_top.ne
    refine h1.mono' hFm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hb.bound] with ξ hξ
    simp only [Function.uncurry_apply_pair]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h2 : ∫ ζ, ‖F ζ ξ‖ ≤ ‖b ξ‖ * M * (3 * Real.pi * R) := by
      refine (integral_mono (hsec ξ).norm ((hmaj ξ).const_mul _) (hFn ξ)).trans ?_
      rw [integral_const_mul, integral_indicator measurableSet_ball]
      exact mul_le_mul_of_nonneg_left (inv_ball 0 ξ R hR0).2 (by positivity)
    by_cases h : ξ ∈ ball (0 : ℂ) ρ
    · rw [indicator_of_mem h]
      exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hξ hM0) (by positivity))
    · rw [indicator_of_notMem h]
      refine h2.trans_eq ?_
      rw [hb.support ξ (by simpa using h), norm_zero, zero_mul, zero_mul]
  have h1 : ∫ ζ, cauchy b ζ * gradC φ ζ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ζ, ∫ ξ, F ζ ξ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [hF]
    rw [cauchy_eq, integral_mul_const, mul_assoc]
  have h2 : ∀ ξ, ∫ ζ, F ζ ξ = -((2 * Real.pi : ℝ) : ℂ) * ((φ ξ : ℂ) * b ξ) := by
    intro ξ
    have h3 : ∫ ζ, F ζ ξ = b ξ * ∫ ζ, gradC φ ζ * (ζ - ξ)⁻¹ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
      simp only [hF]; ring
    rw [h3, pompeiu φ hφ1 hφ.compact]
    ring
  rw [h1, integral_integral_swap hFi]
  simp only [h2]
  rw [integral_const_mul, ← mul_assoc]
  have h3 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [mul_neg, inv_mul_cancel₀ h3, neg_one_mul]

theorem CauchyLog_holds : CauchyLog := by
  refine ⟨11, by norm_num, fun K ρ b hb h hh hhρ => ?_⟩
  refine cauchy_sub_le hb (hh.trans_le hhρ) _ _ h ?_ hh hhρ
  rw [sub_zero, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hh.le]

theorem CauchyLocal_holds : CauchyLocal := by
  refine ⟨120, by norm_num, fun K ρ b hb T ζ₀ hT hTρ => ?_⟩
  have hK := K_nonneg hb
  have hρ : 0 < ρ := hT.trans_le hTρ
  have hL : 0 ≤ Real.log (ρ / T) := Real.log_nonneg ((one_le_div hT).2 hTρ)
  set B : Set ℂ := ball ζ₀ (60 * T) with hB
  set b1 : ℂ → ℂ := B.indicator b with hb1
  set b2 : ℂ → ℂ := Bᶜ.indicator b with hb2
  have hfield : ∀ S : Set ℂ, MeasurableSet S → IsField K ρ (S.indicator b) := by
    intro S hS
    refine ⟨hb.meas.indicator hS, ?_, fun ξ h => ?_⟩
    · filter_upwards [hb.bound] with ξ hξ
      exact (norm_indicator_le_norm_self _ _).trans hξ
    · by_cases h1 : ξ ∈ S
      · rw [indicator_of_mem h1, hb.support ξ h]
      · rw [indicator_of_notMem h1]
  have f1 : IsField K ρ b1 := hfield B measurableSet_ball
  have f2 : IsField K ρ b2 := hfield Bᶜ measurableSet_ball.compl
  have hsum : ∀ ζ, cauchy b ζ = cauchy b1 ζ + cauchy b2 ζ := by
    intro ζ
    rw [cauchy_eq, cauchy_eq, cauchy_eq, ← mul_add, ← integral_add (integrable_kernel f1 hρ ζ)
      (integrable_kernel f2 hρ ζ)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← add_mul, hb1, hb2, indicator_self_add_compl_apply]
  have h2z : ∀ ξ, b2 ξ ≠ 0 → 60 * T ≤ ‖ξ - ζ₀‖ ∧ ‖ξ‖ < ρ := by
    intro ξ h
    constructor
    · by_contra h1
      exact h (indicator_of_notMem (by simpa [hB, dist_eq_norm] using h1) _)
    · by_contra h1
      exact h (f2.support ξ (not_lt.1 h1))
  -- integrability for the far part
  have hsq : Integrable (fun ξ => b2 ξ * ((ζ₀ - ξ) ^ 2)⁻¹) := by
    have h1 : Integrable (fun ξ => b2 ξ * (Bᶜ.indicator (fun ξ => ((ζ₀ - ξ) ^ 2)⁻¹) ξ)) := by
      refine integrable_field_mul f2 _ (((measurable_const.sub measurable_id).pow_const 2).inv.indicator
        measurableSet_ball.compl) ?_
      refine (integrableOn_const (μ := volume) (s := ball (0 : ℂ) ρ) (C := ((60 * T) ^ 2)⁻¹)
        measure_ball_lt_top.ne).mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((((measurable_const.sub measurable_id).pow_const 2).inv.indicator
          measurableSet_ball.compl).norm).aestronglyMeasurable
      rw [norm_norm]
      by_cases h : ξ ∈ Bᶜ
      · rw [indicator_of_mem h, norm_inv, norm_pow, norm_sub_rev]
        have h2 : 60 * T ≤ ‖ξ - ζ₀‖ := by simpa [hB, dist_eq_norm] using h
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2 2)
      · rw [indicator_of_notMem h, norm_zero]; positivity
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    by_cases h : ξ ∈ Bᶜ
    · simp only [indicator_of_mem h]
    · simp only [hb2, indicator_of_notMem h, zero_mul]
  set c2 : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ with hc2
  set I1 : ℂ := ∫ ξ, b2 ξ * ((ζ₀ - ξ) ^ 2)⁻¹ with hI1
  refine ⟨-(c2 * I1), cauchy b2 ζ₀, ?_, fun ζ hζ => ?_⟩
  · rw [norm_neg, hc2, norm_two_pi_mul]
    have key : ‖I1‖ ≤ K * (2 * Real.pi * Real.log (ρ / T) + 2 * Real.pi) := by
      rcases le_or_gt ‖ζ₀‖ (2 * ρ) with hz | hz
      · rcases le_or_gt (60 * T) (3 * ρ) with h60 | h60
        · obtain ⟨j, e⟩ := inv_sq_annulus ζ₀ (60 * T) (3 * ρ) (by positivity) h60
          have h1 : ‖I1‖ ≤ ∫ ξ, K * (Icc (60 * T) (3 * ρ)).indicator (fun y => (y ^ 2)⁻¹) ‖ξ - ζ₀‖ := by
            refine norm_integral_field_le f2 _ _ (j.const_mul K) (Eventually.of_forall fun ξ hξ => ?_)
            have n0 : 0 ≤ (Icc (60 * T) (3 * ρ)).indicator (fun y => (y ^ 2)⁻¹) ‖ξ - ζ₀‖ :=
              indicator_nonneg (fun _ _ => inv_nonneg.2 (sq_nonneg _)) _
            by_cases h : b2 ξ = 0
            · rw [h, zero_mul, norm_zero]; exact mul_nonneg hK n0
            obtain ⟨a1, a2⟩ := h2z ξ h
            have a3 : ‖ξ - ζ₀‖ ≤ 3 * ρ := (norm_sub_le _ _).trans (by linarith)
            rw [indicator_of_mem (show ‖ξ - ζ₀‖ ∈ Icc (60 * T) (3 * ρ) from ⟨a1, a3⟩), norm_mul, norm_inv,
              norm_pow, norm_sub_rev]
            exact mul_le_mul_of_nonneg_right hξ (by positivity)
          rw [integral_const_mul, e] at h1
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
          have h2 : Real.log (3 * ρ / (60 * T)) ≤ Real.log (ρ / T) := by
            refine Real.log_le_log (by positivity) ?_
            rw [div_le_div_iff₀ (by positivity) hT]
            have := mul_pos hρ hT
            nlinarith only [this]
          have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Real.pi by positivity)
          have := Real.pi_pos
          linarith
        · have h1 : I1 = 0 := by
            rw [hI1]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
            by_cases h : b2 ξ = 0
            · simp [h]
            obtain ⟨a1, a2⟩ := h2z ξ h
            have a3 : ‖ξ - ζ₀‖ ≤ 3 * ρ := (norm_sub_le _ _).trans (by linarith)
            linarith
          rw [h1, norm_zero]
          have := Real.pi_pos
          exact mul_nonneg hK (add_nonneg (mul_nonneg (by positivity) hL) (by positivity))
      · have h1 : ‖I1‖ ≤ ∫ ξ, (ball (0 : ℂ) ρ).indicator (fun _ => K * (ρ ^ 2)⁻¹) ξ := by
          refine norm_integral_field_le f2 _ _ ?_ (Eventually.of_forall fun ξ hξ => ?_)
          · rw [integrable_indicator_iff measurableSet_ball]; exact integrableOn_const measure_ball_lt_top.ne
          by_cases h : b2 ξ = 0
          · rw [h, zero_mul, norm_zero]
            exact indicator_nonneg (fun _ _ => mul_nonneg hK (by positivity)) _
          obtain ⟨-, a2⟩ := h2z ξ h
          have a3 : ρ ≤ ‖ζ₀ - ξ‖ := by
            have := norm_sub_norm_le ζ₀ ξ
            linarith
          rw [indicator_of_mem (show ξ ∈ ball (0 : ℂ) ρ by simpa using a2), norm_mul, norm_inv, norm_pow]
          exact mul_le_mul hξ (inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le a3 2)) (by positivity) hK
        rw [integral_indicator measurableSet_ball, setIntegral_const, measureReal_def, Complex.volume_ball,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le, ENNReal.coe_toReal,
          NNReal.coe_real_pi, smul_eq_mul] at h1
        refine h1.trans ?_
        have e : ρ ^ 2 * Real.pi * (K * (ρ ^ 2)⁻¹) = K * Real.pi := by field_simp
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ hK
        have := mul_nonneg (show 0 ≤ 2 * Real.pi by positivity) hL
        have := Real.pi_pos
        linarith
    refine (mul_le_mul_of_nonneg_left key (by positivity)).trans ?_
    have e : (2 * Real.pi)⁻¹ * (K * (2 * Real.pi * Real.log (ρ / T) + 2 * Real.pi)) =
        K * (1 + Real.log (ρ / T)) := by
      field_simp; ring
    rw [e]
    have := mul_nonneg hK (add_nonneg zero_le_one hL)
    linarith
  · have hnear : ‖cauchy b1 ζ‖ ≤ 3 / 2 * K * (60 * T) :=
      norm_cauchy_le f1 ζ₀ (60 * T) (by positivity) (fun ξ h => indicator_of_notMem h _) ζ
    have hfar : ‖cauchy b2 ζ - cauchy b2 ζ₀ + c2 * I1 * (ζ - ζ₀)‖ ≤ 30 * K * T := by
      have i0 := integrable_kernel f2 hρ ζ
      have i1 := integrable_kernel f2 hρ ζ₀
      have i2 : Integrable (fun ξ => b2 ξ * (ζ - ξ)⁻¹ - b2 ξ * (ζ₀ - ξ)⁻¹) := i0.sub i1
      have i3 : Integrable (fun ξ => b2 ξ * ((ζ₀ - ξ) ^ 2)⁻¹ * (ζ - ζ₀)) := hsq.mul_const _
      have e : cauchy b2 ζ - cauchy b2 ζ₀ + c2 * I1 * (ζ - ζ₀) = c2 * ∫ ξ, b2 ξ *
          ((ζ - ξ)⁻¹ - (ζ₀ - ξ)⁻¹ + ((ζ₀ - ξ) ^ 2)⁻¹ * (ζ - ζ₀)) := by
        rw [cauchy_eq, cauchy_eq, hI1, ← hc2, mul_assoc, ← integral_mul_const, ← mul_sub, ← mul_add,
          ← integral_sub i0 i1, ← integral_add i2 i3]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only; ring
      obtain ⟨j, ej⟩ := inv_cube_outside ζ₀ (60 * T) (by positivity)
      have h1 : ‖∫ ξ, b2 ξ * ((ζ - ξ)⁻¹ - (ζ₀ - ξ)⁻¹ + ((ζ₀ - ξ) ^ 2)⁻¹ * (ζ - ζ₀))‖ ≤
          ∫ ξ, K * (2 * (30 * T) ^ 2) * (Ici (60 * T)).indicator (fun y => (y ^ 3)⁻¹) ‖ξ - ζ₀‖ := by
        refine norm_integral_field_le f2 _ _ (j.const_mul _) (Eventually.of_forall fun ξ hξ => ?_)
        have n0 : 0 ≤ (Ici (60 * T)).indicator (fun y => (y ^ 3)⁻¹) ‖ξ - ζ₀‖ :=
          indicator_nonneg (fun y hy => inv_nonneg.2 (pow_nonneg ((show (0:ℝ) ≤ 60 * T by positivity).trans hy) _)) _
        by_cases h : b2 ξ = 0
        · rw [h, zero_mul, norm_zero]; exact mul_nonneg (mul_nonneg hK (by positivity)) n0
        obtain ⟨a1, -⟩ := h2z ξ h
        set U : ℂ := ζ₀ - ξ with hU
        have hUn : ‖U‖ = ‖ξ - ζ₀‖ := by rw [hU, norm_sub_rev]
        have hU60 : 60 * T ≤ ‖U‖ := hUn ▸ a1
        have hU0 : U ≠ 0 := by
          rw [← norm_pos_iff]; exact lt_of_lt_of_le (by positivity) hU60
        have hz : ζ - ξ = U + (ζ - ζ₀) := by rw [hU]; ring
        have hzU : ‖U‖ / 2 ≤ ‖ζ - ξ‖ := by
          rw [hz]
          have := norm_sub_le_norm_add U (ζ - ζ₀)
          linarith
        have hz0 : ζ - ξ ≠ 0 := by
          rw [← norm_pos_iff]; exact lt_of_lt_of_le (by positivity) hzU
        have hid : (ζ - ξ)⁻¹ - U⁻¹ + (U ^ 2)⁻¹ * (ζ - ζ₀) = (ζ - ζ₀) ^ 2 / (U ^ 2 * (ζ - ξ)) := by
          have h2 : ζ - ζ₀ = (ζ - ξ) - U := by rw [hU]; ring
          rw [h2]
          field_simp
          ring
        rw [indicator_of_mem (show ‖ξ - ζ₀‖ ∈ Ici (60 * T) from a1), ← hUn, hid, norm_mul, mul_assoc K]
        refine mul_le_mul hξ ?_ (norm_nonneg _) hK
        rw [norm_div, norm_mul, norm_pow, norm_pow]
        have hUp : 0 < ‖U‖ := norm_pos_iff.2 hU0
        have h3 : ‖ζ - ζ₀‖ ^ 2 ≤ (30 * T) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζ 2
        have h4 : ‖U‖ ^ 2 * (‖U‖ / 2) ≤ ‖U‖ ^ 2 * ‖ζ - ξ‖ := mul_le_mul_of_nonneg_left hzU (sq_nonneg _)
        refine (div_le_div₀ (by positivity) h3 (by positivity) h4).trans_eq ?_
        field_simp
      rw [integral_const_mul, ej] at h1
      rw [e, hc2, norm_two_pi_mul]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      field_simp
      ring
    have h : cauchy b ζ - (-(c2 * I1) * (ζ - ζ₀) + cauchy b2 ζ₀) =
        cauchy b1 ζ + (cauchy b2 ζ - cauchy b2 ζ₀ + c2 * I1 * (ζ - ζ₀)) := by
      rw [hsum]; ring
    rw [h]
    refine (norm_add_le _ _).trans ((add_le_add hnear hfar).trans ?_)
    have := mul_nonneg hK hT.le
    linarith

theorem CauchyAffine_holds : CauchyAffine := by
  obtain ⟨N, hN, hnear⟩ := near_bound
  refine ⟨N + 90, by positivity, ?_⟩
  intro K ρ b hb hsym s R lam δ hl hls hsR htest
  have hK := K_nonneg hb
  have hs : 0 < s := hl.trans_le hls
  have hR0 : 0 < R := by linarith
  have hlR : lam ≤ R := by linarith
  have hδ : 0 ≤ δ := by
    have h := htest (fun _ => 0) contDiff_const (by simp) (by simp) fun ζ => by
      rw [gradC_eq_zero _ _ (by simp), norm_zero]; positivity
    simpa using h
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
  set N0 : ℂ → ℂ := fun ξ => (chi (ξ / R) : ℂ) * b ξ with hN0
  set g : ℂ → ℂ := fun ξ => ((1 - chi (ξ / R) : ℝ) : ℂ) * b ξ with hg
  have hχc : Continuous (fun ξ : ℂ => chi (ξ / R)) := chi_contDiff.continuous.comp (continuous_id.div_const _)
  have hfield : ∀ c : ℂ → ℝ, Continuous c → (∀ ξ, 0 ≤ c ξ ∧ c ξ ≤ 1) → IsField K ρ (fun ξ => (c ξ : ℂ) * b ξ) := by
    intro c hc h01
    refine ⟨(Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul hb.meas, ?_, fun ξ h => ?_⟩
    · filter_upwards [hb.bound] with ξ hξ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h01 ξ).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h01 ξ).2).trans hξ
    · rw [hb.support ξ h, mul_zero]
  have fN : IsField K ρ N0 := hfield _ hχc fun ξ => ⟨chi_nonneg _, chi_le_one _⟩
  have fg : IsField K ρ g := hfield _ (continuous_const.sub hχc) fun ξ =>
    ⟨sub_nonneg.2 (chi_le_one _), sub_le_self _ (chi_nonneg _)⟩
  -- the case of an empty support
  rcases le_or_gt ρ 0 with hρ | hρ
  · refine ⟨0, 0, fun ζ _ => ?_⟩
    have h0 : cauchy b ζ = 0 := by
      have : (fun ξ => b ξ / (ζ - ξ)) = fun _ => 0 := by
        funext ξ; rw [hb.support ξ (hρ.trans (norm_nonneg _)), zero_div]
      rw [cauchy, this, integral_zero, mul_zero]
    simp only [h0, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, sub_zero, norm_zero]
    have := hN.le
    positivity
  have hgR : ∀ ξ, g ξ ≠ 0 → R ≤ ‖ξ‖ := by
    intro ξ h
    by_contra h1
    apply h
    have : chi (ξ / R) = 1 := chi_one (by rw [norm_div, hRn, div_le_one hR0]; exact (not_le.1 h1).le)
    simp only [hg, this, sub_self, Complex.ofReal_zero, zero_mul]
  have hgsym : ∀ ξ, g (conj ξ) = -conj (g ξ) := by
    intro ξ
    have h1 : chi (conj ξ / R) = chi (ξ / R) := by
      rw [← chi_conj (ξ / R), map_div₀, Complex.conj_ofReal]
    simp only [hg, h1, hsym, map_mul, Complex.conj_ofReal]
    ring
  have hconj : ∀ F : ℂ → ℂ, ∫ ξ, F (conj ξ) = ∫ ξ, F ξ := fun F =>
    Complex.conjLIE.measurePreserving.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding F
  have hre : ∀ w : ℕ, (∫ ξ, g ξ * (ξ ^ w)⁻¹ * (-1) ^ w).re = 0 := by
    intro w
    set I : ℂ := ∫ ξ, g ξ * (ξ ^ w)⁻¹ * (-1) ^ w with hI
    have h1 : I = -conj I := by
      rw [hI, ← integral_conj, ← integral_neg, ← hconj]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [hgsym, map_mul, map_inv₀, map_pow, map_neg, map_one]
      ring
    have h2 := congrArg Complex.re h1
    rw [Complex.neg_re, Complex.conj_re] at h2
    linarith
  set c2 : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ with hc2
  set I0 : ℂ := ∫ ξ, g ξ * (0 - ξ)⁻¹ with hI0
  set I1 : ℂ := ∫ ξ, g ξ * (ξ ^ 2)⁻¹ with hI1
  have hI0re : I0.re = 0 := by
    have h := hre 1
    have e : (∫ ξ, g ξ * (ξ ^ 1)⁻¹ * (-1) ^ 1) = I0 := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [pow_one, zero_sub, inv_neg]
      ring
    rwa [e] at h
  have hI1re : I1.re = 0 := by
    have h := hre 2
    have e : (∫ ξ, g ξ * (ξ ^ 2)⁻¹ * (-1) ^ 2) = I1 := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [neg_one_sq, mul_one]
    rwa [e] at h
  have hsq : Integrable (fun ξ => g ξ * (ξ ^ 2)⁻¹) := by
    have h1 : Integrable (fun ξ => g ξ * ((ball (0 : ℂ) R)ᶜ.indicator (fun ξ => (ξ ^ 2)⁻¹) ξ)) := by
      refine integrable_field_mul fg _ ((measurable_id.pow_const 2).inv.indicator measurableSet_ball.compl) ?_
      refine (integrableOn_const (μ := volume) (s := ball (0 : ℂ) ρ) (C := (R ^ 2)⁻¹) measure_ball_lt_top.ne).mono'
        ?_ (Eventually.of_forall fun ξ => ?_)
      · exact (((measurable_id.pow_const 2).inv.indicator measurableSet_ball.compl).norm).aestronglyMeasurable
      rw [norm_norm]
      by_cases h : ξ ∈ (ball (0 : ℂ) R)ᶜ
      · rw [indicator_of_mem h, norm_inv, norm_pow]
        have h2 : R ≤ ‖ξ‖ := by simpa using h
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hR0.le h2 2)
      · rw [indicator_of_notMem h, norm_zero]; positivity
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    by_cases h : g ξ = 0
    · simp [h]
    have h2 : ξ ∈ (ball (0 : ℂ) R)ᶜ := by simpa using hgR ξ h
    simp only [indicator_of_mem h2]
  set A : ℝ := (2 * Real.pi)⁻¹ * I1.im with hA
  set κ : ℝ := (2 * Real.pi)⁻¹ * I0.im with hκ
  have hAc : c2 * I1 = Complex.I * A := by
    have h1 : I1 = (I1.im : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im I1, hI1re, Complex.ofReal_zero, zero_add]
    rw [h1, hc2, hA]; push_cast; simp; ring
  have hκc : c2 * I0 = Complex.I * κ := by
    have h1 : I0 = (I0.im : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im I0, hI0re, Complex.ofReal_zero, zero_add]
    rw [h1, hc2, hκ]; push_cast; simp; ring
  refine ⟨A, κ, fun ζ hζ => ?_⟩
  have hsum : cauchy b ζ = cauchy N0 ζ + cauchy g ζ := by
    rw [cauchy_eq, cauchy_eq, cauchy_eq, ← mul_add, ← integral_add (integrable_kernel fN hρ ζ)
      (integrable_kernel fg hρ ζ)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [hN0, hg]; push_cast; ring
  have h1 : ‖cauchy N0 ζ‖ ≤ N * R * δ / lam ^ 2 + 2 * K * lam := by
    rw [cauchy_eq, norm_two_pi_mul]
    have h := hnear K ρ b hb R lam δ hl hlR htest ζ
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    have e : (2 * Real.pi)⁻¹ * (2 * N * R * δ / lam ^ 2 + 4 * Real.pi * K * lam) =
        Real.pi⁻¹ * (N * R * δ / lam ^ 2) + 2 * K * lam := by
      field_simp; ring
    rw [e]
    have h2 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ N * R * δ / lam ^ 2 by
      have := hN.le; positivity)
    linarith
  have h2 : ‖cauchy g ζ - c2 * I0 + c2 * I1 * ζ‖ ≤ 90 * K * s ^ 2 / R := by
    have i0 := integrable_kernel fg hρ ζ
    have i1 := integrable_kernel fg hρ 0
    have i2 : Integrable (fun ξ => g ξ * (ζ - ξ)⁻¹ - g ξ * (0 - ξ)⁻¹) := i0.sub i1
    have i3 : Integrable (fun ξ => g ξ * (ξ ^ 2)⁻¹ * ζ) := hsq.mul_const _
    have e : cauchy g ζ - c2 * I0 + c2 * I1 * ζ = c2 * ∫ ξ, g ξ *
        ((ζ - ξ)⁻¹ - (0 - ξ)⁻¹ + (ξ ^ 2)⁻¹ * ζ) := by
      rw [cauchy_eq, hI0, hI1, ← hc2, mul_assoc, ← integral_mul_const, ← mul_sub, ← mul_add,
        ← integral_sub i0 i1, ← integral_add i2 i3]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only; ring
    obtain ⟨j, ej⟩ := inv_cube_outside 0 R hR0
    have h3 : ‖∫ ξ, g ξ * ((ζ - ξ)⁻¹ - (0 - ξ)⁻¹ + (ξ ^ 2)⁻¹ * ζ)‖ ≤
        ∫ ξ : ℂ, K * (90 * s ^ 2) * (Ici R).indicator (fun y => (y ^ 3)⁻¹) ‖ξ - 0‖ := by
      refine norm_integral_field_le fg _ _ (j.const_mul _) (Eventually.of_forall fun ξ hξ => ?_)
      rw [sub_zero]
      have n0 : 0 ≤ (Ici R).indicator (fun y => (y ^ 3)⁻¹) ‖ξ‖ :=
        indicator_nonneg (fun y hy => inv_nonneg.2 (pow_nonneg (hR0.le.trans hy) _)) _
      by_cases h : g ξ = 0
      · rw [h, zero_mul, norm_zero]; exact mul_nonneg (mul_nonneg hK (by positivity)) n0
      have a1 := hgR ξ h
      have hξ0 : ξ ≠ 0 := by
        rw [← norm_pos_iff]; exact hR0.trans_le a1
      have hzU : 2 / 5 * ‖ξ‖ ≤ ‖ζ - ξ‖ := by
        have := norm_sub_norm_le ξ ζ
        rw [norm_sub_rev] at this
        linarith
      have hξp : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
      have hz0 : ζ - ξ ≠ 0 := by
        rw [← norm_pos_iff]; exact lt_of_lt_of_le (by positivity) hzU
      have hid : (ζ - ξ)⁻¹ - (0 - ξ)⁻¹ + (ξ ^ 2)⁻¹ * ζ = ζ ^ 2 / (ξ ^ 2 * (ζ - ξ)) := by
        rw [zero_sub, inv_neg]
        field_simp
        ring
      rw [indicator_of_mem (show ‖ξ‖ ∈ Ici R from a1), hid, norm_mul, mul_assoc K]
      refine mul_le_mul hξ ?_ (norm_nonneg _) hK
      rw [norm_div, norm_mul, norm_pow, norm_pow]
      have h4 : ‖ζ‖ ^ 2 ≤ (6 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζ 2
      have h5 : ‖ξ‖ ^ 2 * (2 / 5 * ‖ξ‖) ≤ ‖ξ‖ ^ 2 * ‖ζ - ξ‖ := mul_le_mul_of_nonneg_left hzU (sq_nonneg _)
      refine (div_le_div₀ (by positivity) h4 (by positivity) h5).trans_eq ?_
      field_simp
      ring
    rw [integral_const_mul, ej] at h3
    rw [e, hc2, norm_two_pi_mul]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    field_simp
  have h : cauchy b ζ - (-Complex.I * A * ζ + Complex.I * κ) =
      cauchy N0 ζ + (cauchy g ζ - c2 * I0 + c2 * I1 * ζ) := by
    rw [hsum, hAc, hκc]; ring
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have a1 : 0 ≤ K * lam := mul_nonneg hK hl.le
  have a2 : 0 ≤ R * δ / lam ^ 2 := by positivity
  have a3 : 0 ≤ K * s ^ 2 / R := by positivity
  have m1 := mul_nonneg hN.le (add_nonneg a1 a3)
  have e1 : N * R * δ / lam ^ 2 = N * (R * δ / lam ^ 2) := by ring
  have e2 : 90 * K * s ^ 2 / R = 90 * (K * s ^ 2 / R) := by ring
  rw [e1, e2]
  linarith

end AlignedRotor
