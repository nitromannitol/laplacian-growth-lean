import LaplacianGrowth.Rotor.Aligned.SlabOuterDefs
import LaplacianGrowth.Rotor.Aligned.SlabEnergy
import LaplacianGrowth.Rotor.Aligned.Interpolation
import LaplacianGrowth.Rotor.Aligned.ChartEquation
import LaplacianGrowth.Rotor.Aligned.Interp

/-!
# The mean of the slab solution near the boundary

`SlabOuter_holds`: the mean of `I V - Q` over one tangent period at height `h` is at most `C (1 + √((H + 3 - |h|) H))`.
At the heights `±(H + 2)` every corner of the square is prescribed, so the difference is bounded there. From there to `h`
the derivative of the mean is controlled by the lattice differences on the squares that the strip meets, and these by the
energy of one period and the Cauchy–Schwarz inequality.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory

namespace SlabOuter

/-! ### Coordinates: the height and the position along the period -/

/-- The point at height `h` and position `t` along the period. -/
noncomputable def pt (τ : Z2) (x₀ : ℂ) (h t : ℝ) : ℂ := x₀ + h * normal τ + t * toC τ

/-- The height of a displacement. -/
noncomputable def up (τ : Z2) (y : ℂ) : ℝ := (starRingEnd ℂ (normal τ) * y).re

/-- The position of a displacement along the period. -/
noncomputable def al (τ : Z2) (y : ℂ) : ℝ := (starRingEnd ℂ (toC τ) * y).re / ‖toC τ‖ ^ 2

lemma height_eq_up (τ : Z2) (x₀ z : ℂ) : height (normal τ) x₀ z = up τ (z - x₀) := rfl

lemma up_add (τ : Z2) (y y' : ℂ) : up τ (y + y') = up τ y + up τ y' := by
  simp only [up, mul_add, Complex.add_re]

lemma al_add (τ : Z2) (y y' : ℂ) : al τ (y + y') = al τ y + al τ y' := by
  simp only [al, mul_add, Complex.add_re, add_div]

lemma normal_re (τ : Z2) : (normal τ).re = -(toC τ).im / ‖toC τ‖ := by
  simp [normal, Complex.div_ofReal_re]

lemma normal_im (τ : Z2) : (normal τ).im = (toC τ).re / ‖toC τ‖ := by
  simp [normal, Complex.div_ofReal_im]

lemma sq_norm_tau (τ : Z2) : ‖toC τ‖ ^ 2 = (toC τ).re ^ 2 + (toC τ).im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma unit_sq {τ : Z2} (hτ : toC τ ≠ 0) : (normal τ).re ^ 2 + (normal τ).im ^ 2 = 1 := by
  have hp : ‖toC τ‖ ≠ 0 := norm_ne_zero_iff.2 hτ
  rw [normal_re, normal_im, div_pow, div_pow, ← add_div, neg_sq, add_comm, ← sq_norm_tau,
    div_self (pow_ne_zero 2 hp)]

lemma norm_normal {τ : Z2} (hτ : toC τ ≠ 0) : ‖normal τ‖ = 1 := by
  have h : ‖normal τ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, unit_sq hτ]
  nlinarith [norm_nonneg (normal τ)]

lemma abs_up_le {τ : Z2} (hτ : toC τ ≠ 0) (y : ℂ) : |up τ y| ≤ ‖y‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, norm_normal hτ, one_mul]

lemma decomp {τ : Z2} (hτ : toC τ ≠ 0) (y : ℂ) : y = up τ y * normal τ + al τ y * toC τ := by
  have hp : ‖toC τ‖ ≠ 0 := norm_ne_zero_iff.2 hτ
  have hs := sq_norm_tau τ
  apply Complex.ext
  · simp only [up, al, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.conj_re, Complex.conj_im, normal_re, normal_im]
    field_simp
    rw [hs]; ring
  · simp only [up, al, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.conj_re, Complex.conj_im, normal_re, normal_im]
    field_simp
    rw [hs]; ring

lemma up_normal {τ : Z2} (hτ : toC τ ≠ 0) : up τ (normal τ) = 1 := by
  have := unit_sq hτ
  simp only [up, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linear_combination this

lemma up_tau (τ : Z2) : up τ (toC τ) = 0 := by
  simp only [up, Complex.mul_re, Complex.conj_re, Complex.conj_im, normal_re, normal_im]
  ring

lemma al_normal (τ : Z2) : al τ (normal τ) = 0 := by
  have h : (starRingEnd ℂ (toC τ) * normal τ).re = 0 := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, normal_re, normal_im]
    ring
  rw [al, h, zero_div]

lemma al_tau {τ : Z2} (hτ : toC τ ≠ 0) : al τ (toC τ) = 1 := by
  have hp : ‖toC τ‖ ≠ 0 := norm_ne_zero_iff.2 hτ
  have h : (starRingEnd ℂ (toC τ) * toC τ).re = ‖toC τ‖ ^ 2 := by
    rw [sq_norm_tau]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [al, h, div_self (pow_ne_zero 2 hp)]

lemma up_real_mul (τ : Z2) (a : ℝ) (y : ℂ) : up τ (a * y) = a * up τ y := by
  simp only [up, mul_left_comm (starRingEnd ℂ (normal τ)), Complex.re_ofReal_mul]

lemma al_real_mul (τ : Z2) (a : ℝ) (y : ℂ) : al τ (a * y) = a * al τ y := by
  simp only [al, mul_left_comm (starRingEnd ℂ (toC τ)), Complex.re_ofReal_mul, mul_div_assoc]

lemma up_pt {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (h t : ℝ) : up τ (pt τ x₀ h t - x₀) = h := by
  have e : pt τ x₀ h t - x₀ = h * normal τ + t * toC τ := by unfold pt; ring
  rw [e, up_add, up_real_mul, up_real_mul, up_normal hτ, up_tau]
  ring

lemma al_pt {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (h t : ℝ) : al τ (pt τ x₀ h t - x₀) = t := by
  have e : pt τ x₀ h t - x₀ = h * normal τ + t * toC τ := by unfold pt; ring
  rw [e, al_add, al_real_mul, al_real_mul, al_normal, al_tau hτ]
  ring

lemma height_pt {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (h t : ℝ) : height (normal τ) x₀ (pt τ x₀ h t) = h := by
  rw [height_eq_up, up_pt hτ]

lemma continuous_pt (τ : Z2) (x₀ : ℂ) : Continuous fun q : ℝ × ℝ => pt τ x₀ q.1 q.2 := by
  unfold pt
  exact (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

/-- Neither coordinate is an integer. -/
def Off (z : ℂ) : Prop := Int.fract z.re ≠ 0 ∧ Int.fract z.im ≠ 0

lemma countable_fract (c : ℝ) {β : ℝ} (hβ : β ≠ 0) : {t : ℝ | Int.fract (c + t * β) = 0}.Countable := by
  refine (countable_range fun n : ℤ => ((n : ℝ) - c) / β).mono fun t ht => ?_
  refine ⟨⌊c + t * β⌋, ?_⟩
  rw [mem_setOf_eq, Int.fract, sub_eq_zero] at ht
  dsimp only
  rw [← ht]
  field_simp
  ring

lemma countable_line (c α β : ℝ) (h : β ≠ 0 ∨ α ≠ 0) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ s ∉ S, {t : ℝ | Int.fract (c + s * α + t * β) = 0}.Countable := by
  by_cases hβ : β = 0
  · have hα : α ≠ 0 := h.resolve_left (not_not.2 hβ)
    refine ⟨{s | Int.fract (c + s * α) = 0}, countable_fract c hα, fun s hs => ?_⟩
    refine countable_empty.mono fun t ht => ?_
    rw [mem_setOf_eq, hβ, mul_zero, add_zero] at ht
    exact (hs ht).elim
  · exact ⟨∅, countable_empty, fun s _ => countable_fract _ hβ⟩

lemma pt_re (τ : Z2) (x₀ : ℂ) (h t : ℝ) : (pt τ x₀ h t).re = x₀.re + h * (normal τ).re + t * (toC τ).re := by
  simp [pt]

lemma pt_im (τ : Z2) (x₀ : ℂ) (h t : ℝ) : (pt τ x₀ h t).im = x₀.im + h * (normal τ).im + t * (toC τ).im := by
  simp [pt]

lemma ne_or_ne {τ : Z2} (hτ : toC τ ≠ 0) :
    ((toC τ).re ≠ 0 ∨ (normal τ).re ≠ 0) ∧ ((toC τ).im ≠ 0 ∨ (normal τ).im ≠ 0) := by
  have hp : ‖toC τ‖ ≠ 0 := norm_ne_zero_iff.2 hτ
  have h : (toC τ).re ≠ 0 ∨ (toC τ).im ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hτ (Complex.ext h.1 h.2)
  rw [normal_re, normal_im]
  constructor
  · by_cases hr : (toC τ).re = 0
    · exact Or.inr (div_ne_zero (neg_ne_zero.2 (h.resolve_left (not_not.2 hr))) hp)
    · exact Or.inl hr
  · by_cases hi : (toC τ).im = 0
    · exact Or.inr (div_ne_zero (h.resolve_right (not_not.2 hi)) hp)
    · exact Or.inl hi

/-- For all heights but countably many, the line at that height leaves the lattice lines except countably often. -/
lemma off_along {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ h ∉ S, {t : ℝ | ¬Off (pt τ x₀ h t)}.Countable := by
  obtain ⟨S1, h1, k1⟩ := countable_line x₀.re (normal τ).re (toC τ).re (ne_or_ne hτ).1
  obtain ⟨S2, h2, k2⟩ := countable_line x₀.im (normal τ).im (toC τ).im (ne_or_ne hτ).2
  refine ⟨S1 ∪ S2, h1.union h2, fun h hh => ?_⟩
  rw [mem_union, not_or] at hh
  refine ((k1 h hh.1).union (k2 h hh.2)).mono fun t ht => ?_
  rw [mem_setOf_eq, Off, not_and_or, not_not, not_not, pt_re, pt_im] at ht
  exact ht

/-- The same with the two coordinates exchanged. -/
lemma off_across {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ t ∉ S, {h : ℝ | ¬Off (pt τ x₀ h t)}.Countable := by
  obtain ⟨S1, h1, k1⟩ := countable_line x₀.re (toC τ).re (normal τ).re (ne_or_ne hτ).1.symm
  obtain ⟨S2, h2, k2⟩ := countable_line x₀.im (toC τ).im (normal τ).im (ne_or_ne hτ).2.symm
  refine ⟨S1 ∪ S2, h1.union h2, fun t ht => ?_⟩
  rw [mem_union, not_or] at ht
  refine ((k1 t ht.1).union (k2 t ht.2)).mono fun h hh => ?_
  rw [mem_setOf_eq, Off, not_and_or, not_not, not_not, pt_re, pt_im] at hh
  rcases hh with hh | hh
  · exact Or.inl (show Int.fract (x₀.re + t * (toC τ).re + h * (normal τ).re) = 0 by rw [add_right_comm]; exact hh)
  · exact Or.inr (show Int.fract (x₀.im + t * (toC τ).im + h * (normal τ).im) = 0 by rw [add_right_comm]; exact hh)

lemma pt_eq_rot {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (h t : ℝ) :
    pt τ x₀ h t = x₀ + normal τ * Complex.measurableEquivRealProd.symm (h, -‖toC τ‖ * t) := by
  have hp : (‖toC τ‖ : ℂ) ≠ 0 := by simpa using hτ
  have e : Complex.measurableEquivRealProd.symm (h, -‖toC τ‖ * t) = h - ‖toC τ‖ * t * Complex.I := by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  have ht : toC τ = -Complex.I * ‖toC τ‖ * normal τ := by
    unfold normal
    field_simp
    rw [Complex.I_sq]; ring
  rw [e, pt]
  linear_combination (t : ℂ) * ht

/-- Integrals over the plane in the coordinates height and position. -/
lemma integral_pt {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (fun q : ℝ × ℝ => f (pt τ x₀ q.1 q.2)) ∧
      ∫ z, f z = ‖toC τ‖ * ∫ h, ∫ t, f (pt τ x₀ h t) := by
  have hp : 0 < ‖toC τ‖ := norm_pos_iff.2 hτ
  set p := ‖toC τ‖ with hpdef
  let r : Circle := ⟨normal τ, mem_sphere_zero_iff_norm.2 (norm_normal hτ)⟩
  have m1 : MeasurePreserving (fun u => x₀ + normal τ * u) volume volume :=
    (measurePreserving_add_left volume x₀).comp (rotation r).measurePreserving
  have e1 : MeasurableEmbedding (fun u => x₀ + normal τ * u) :=
    (measurableEmbedding_addLeft x₀).comp (rotation r).toHomeomorph.measurableEmbedding
  have m2 : MeasurePreserving Complex.measurableEquivRealProd.symm (volume : Measure (ℝ × ℝ)) volume :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have m := m1.comp m2
  have e := e1.comp Complex.measurableEquivRealProd.symm.measurableEmbedding
  set g : ℝ × ℝ → ℝ := fun q => f (x₀ + normal τ * Complex.measurableEquivRealProd.symm q) with hg
  have ig : Integrable g := (m.integrable_comp_emb e).2 hf
  have hfg : ∫ q, g q = ∫ z, f z := m.integral_comp e f
  have key : ∀ q : ℝ × ℝ, f (pt τ x₀ q.1 q.2) = g (q.1, -p * q.2) := fun q => by
    rw [hg, pt_eq_rot hτ]
  have i2 : Integrable fun q : ℝ × ℝ => g (q.1, -p * q.2) := by
    rw [Measure.volume_eq_prod] at ig ⊢
    refine (integrable_prod_iff ?_).2 ⟨?_, ?_⟩
    · exact ig.aestronglyMeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.QuasiMeasurePreserving.prodMap (Measure.QuasiMeasurePreserving.id volume)
          (Measure.quasiMeasurePreserving_smul volume (neg_ne_zero.2 hp.ne')))
    · filter_upwards [ig.prod_right_ae] with h hh
      exact hh.comp_mul_left' (neg_ne_zero.2 hp.ne')
    · have h := ig.integral_norm_prod_left.const_mul |(-p)⁻¹|
      refine h.congr (Filter.Eventually.of_forall fun h => ?_)
      dsimp only
      rw [Measure.integral_comp_mul_left (fun b => ‖g (h, b)‖), smul_eq_mul]
  refine ⟨i2.congr (Filter.Eventually.of_forall fun q => (key q).symm), ?_⟩
  have h1 : ∀ h, ∫ t, f (pt τ x₀ h t) = p⁻¹ * ∫ b, g (h, b) := fun h => by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun t => key (h, t))]
    dsimp only
    rw [Measure.integral_comp_mul_left (fun b => g (h, b)), smul_eq_mul, abs_inv, abs_neg, abs_of_pos hp]
  simp only [h1]
  rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, ← hfg, Measure.volume_eq_prod,
    integral_prod _ (by rwa [Measure.volume_eq_prod] at ig)]

/-- The interpolant of `u/4`. -/
noncomputable def IV (v : Z2 → ℤ) : ℂ → ℝ := interp fun x => (v x : ℝ) / 4

lemma measurable_gradC (f : ℂ → ℝ) : Measurable (gradC f) := by
  have e : gradC f = fun z => Complex.measurableEquivRealProd.symm (fderiv ℝ f z 1, fderiv ℝ f z Complex.I) := by
    funext z; apply Complex.ext <;> simp [gradC, Complex.measurableEquivRealProd]
  rw [e]
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    ((measurable_fderiv_apply_const ℝ f 1).prodMk (measurable_fderiv_apply_const ℝ f Complex.I))

lemma measurable_up (τ : Z2) : Measurable (up τ) :=
  Complex.measurable_re.comp (measurable_const.mul measurable_id)

lemma measurable_al (τ : Z2) : Measurable (al τ) :=
  (Complex.measurable_re.comp (measurable_const.mul measurable_id)).div_const _

lemma off_cell {z : ℂ} (h : Off z) :
    z.re ∈ Ioo ((⌊z.re⌋ : ℤ) : ℝ) (⌊z.re⌋ + 1) ∧ z.im ∈ Ioo ((⌊z.im⌋ : ℤ) : ℝ) (⌊z.im⌋ + 1) := by
  have key : ∀ r : ℝ, Int.fract r ≠ 0 → r ∈ Ioo ((⌊r⌋ : ℤ) : ℝ) (⌊r⌋ + 1) := fun r hr =>
    ⟨lt_of_le_of_ne (Int.floor_le r) fun c => hr (by rw [Int.fract, c, sub_self]), Int.lt_floor_add_one r⟩
  exact ⟨key _ h.1, key _ h.2⟩

lemma differentiableAt_IV (v : Z2 → ℤ) {z : ℂ} (hz : Off z) : DifferentiableAt ℝ (IV v) z := by
  obtain ⟨hre, him⟩ := off_cell hz
  set x : Z2 := ![⌊z.re⌋, ⌊z.im⌋] with hx
  have x0 : x 0 = ⌊z.re⌋ := rfl
  have x1 : x 1 = ⌊z.im⌋ := rfl
  have hb : DifferentiableAt ℝ (Interp.bilin (fun y => (v y : ℝ) / 4) x) z := by
    have r : DifferentiableAt ℝ (fun w : ℂ => w.re) z := Complex.reCLM.differentiableAt
    have i : DifferentiableAt ℝ (fun w : ℂ => w.im) z := Complex.imCLM.differentiableAt
    unfold Interp.bilin
    fun_prop
  refine hb.congr_of_eventuallyEq ?_
  have o1 : ∀ᶠ w in nhds z, w.re ∈ Ioo ((x 0 : ℤ) : ℝ) (x 0 + 1) :=
    Complex.continuous_re.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [x0]; exact hre))
  have o2 : ∀ᶠ w in nhds z, w.im ∈ Ioo ((x 1 : ℤ) : ℝ) (x 1 + 1) :=
    Complex.continuous_im.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [x1]; exact him))
  filter_upwards [o1, o2] with w h1 h2
  exact Interp.interp_eq_bilin _ x w (Int.floor_eq_iff.2 ⟨h1.1.le, h1.2⟩) (Int.floor_eq_iff.2 ⟨h2.1.le, h2.2⟩)

/-- `e · ∇I(u/4)` at height `h`, position `t`. -/
noncomputable def dfun (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (h t : ℝ) : ℝ := up τ (gradC (IV v) (pt τ x₀ h t))

lemma fderiv_apply_re_im (f : ℂ → ℝ) (y w : ℂ) :
    fderiv ℝ f y w = w.re * fderiv ℝ f y 1 + w.im * fderiv ℝ f y Complex.I := by
  have h : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma up_gradC (τ : Z2) (f : ℂ → ℝ) (z : ℂ) : up τ (gradC f z) = fderiv ℝ f z (normal τ) := by
  rw [fderiv_apply_re_im f z (normal τ)]
  unfold up gradC
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma hasDerivAt_IV_line (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (h t : ℝ) (hz : Off (pt τ x₀ h t)) :
    HasDerivAt (fun h' => IV v (pt τ x₀ h' t)) (dfun τ x₀ v h t) h := by
  have l : HasDerivAt (fun h' : ℝ => pt τ x₀ h' t) (normal τ) h := by
    have h1 : HasDerivAt (fun h' : ℝ => (h' : ℂ)) 1 h := Complex.ofRealCLM.hasDerivAt
    have h2 := ((h1.mul_const (normal τ)).const_add x₀).add_const ((t : ℂ) * toC τ)
    rwa [one_mul] at h2
  have d := (differentiableAt_IV v hz).hasFDerivAt.comp_hasDerivAt h l
  unfold dfun
  rw [up_gradC]
  exact d

lemma measurable_dfun (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) : Measurable (Function.uncurry (dfun τ x₀ v)) :=
  (measurable_up τ).comp ((measurable_gradC (IV v)).comp (continuous_pt τ x₀).measurable)

lemma measurableSet_off : MeasurableSet {z : ℂ | Off z} := by
  have m1 : Measurable fun z : ℂ => Int.fract z.re := measurable_fract.comp Complex.measurable_re
  have m2 : Measurable fun z : ℂ => Int.fract z.im := measurable_fract.comp Complex.measurable_im
  exact (m1 (measurableSet_singleton 0).compl).inter (m2 (measurableSet_singleton 0).compl)

lemma ae_off_pt {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) : ∀ᵐ q : ℝ × ℝ, Off (pt τ x₀ q.1 q.2) := by
  have m : MeasurableSet {q : ℝ × ℝ | Off (pt τ x₀ q.1 q.2)} :=
    (continuous_pt τ x₀).measurable measurableSet_off
  obtain ⟨S, hS, hc⟩ := off_along hτ x₀
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae m]
  filter_upwards [hS.ae_notMem volume] with h hh
  filter_upwards [(hc h hh).ae_notMem volume] with t ht
  exact not_not.1 ht

/-- The integral of the interpolant over one period at height `h`. -/
noncomputable def Phi (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (h : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, IV v (pt τ x₀ h t)

noncomputable def dbar (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (h : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, dfun τ x₀ v h t

lemma continuous_IV (v : Z2 → ℤ) : Continuous (IV v) := Chart.continuous_interp _

lemma intervalIntegrable_IV (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (h : ℝ) :
    IntervalIntegrable (fun t => IV v (pt τ x₀ h t)) volume 0 1 :=
  ((continuous_IV v).comp ((continuous_pt τ x₀).comp (Continuous.prodMk_right h))).intervalIntegrable _ _

/-! ### The energy near the outer heights -/

/-- The lattice square that holds `z`. -/
noncomputable def cell (z : ℂ) : Z2 := ![⌊z.re⌋, ⌊z.im⌋]

/-- The bound for `e · ∇I - (h + σ)` on a square. -/
noncomputable def Mf (f : Z2 → ℝ) (x : Z2) : ℝ :=
  |diff f 0 x| + |diff f 0 (x + unitStep 1)| + |diff f 1 x| + |diff f 1 (x + unitStep 0)| + 4

lemma Mf_nonneg (f : Z2 → ℝ) (x : Z2) : 0 ≤ Mf f x := by
  unfold Mf; positivity

lemma measurable_cell : Measurable cell := by
  refine measurable_pi_lambda _ fun i => ?_
  fin_cases i
  · exact Complex.measurable_re.floor
  · exact Complex.measurable_im.floor

lemma measurable_Mf (f : Z2 → ℝ) : Measurable fun z => Mf f (cell z) :=
  (measurable_of_countable (Mf f)).comp measurable_cell

/-- The algebra of one square: the normal derivative of the interpolant minus the slope of the profile. -/
lemma square_core (a b s t D0 D1 D2 D3 l : ℝ) (ab : a ^ 2 + b ^ 2 = 1) (a1 : |a| ≤ 1) (b1 : |b| ≤ 1)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |a * ((1 - t) * (D0 + (a * l + (a * (a * (0 - s) + b * (0 - t)) + a ^ 2 / 2))) +
          t * (D1 + (a * l + (a * (a * (0 - s) + b * (1 - t)) + a ^ 2 / 2)))) +
        b * ((1 - s) * (D2 + (b * l + (b * (a * (0 - s) + b * (0 - t)) + b ^ 2 / 2))) +
          s * (D3 + (b * l + (b * (a * (1 - s) + b * (0 - t)) + b ^ 2 / 2)))) - l| ≤
      |D0| + |D1| + |D2| + |D3| + 4 := by
  have conv : ∀ (w p q : ℝ), 0 ≤ w → w ≤ 1 → |(1 - w) * p + w * q| ≤ |p| + |q| := by
    intro w p q w0 w1
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - w)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    · rw [abs_mul, abs_of_nonneg w0]
      exact mul_le_of_le_one_left (abs_nonneg _) w1
  have rem : |a * ((1 - t) * (a * (a * (0 - s) + b * (0 - t)) + a ^ 2 / 2) +
        t * (a * (a * (0 - s) + b * (1 - t)) + a ^ 2 / 2)) +
      b * ((1 - s) * (b * (a * (0 - s) + b * (0 - t)) + b ^ 2 / 2) +
        s * (b * (a * (1 - s) + b * (0 - t)) + b ^ 2 / 2))| ≤ 4 := by
    have d : ∀ i j : ℝ, |i - s| ≤ 1 → |j - t| ≤ 1 → |a * (i - s) + b * (j - t)| ≤ 2 := by
      intro i j hi hj
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have p := mul_le_mul a1 hi (abs_nonneg _) zero_le_one
      have q := mul_le_mul b1 hj (abs_nonneg _) zero_le_one
      linarith
    have one : ∀ (c δ : ℝ), |c| ≤ 1 → |δ| ≤ 2 → |c * δ + c ^ 2 / 2| ≤ 3 := by
      intro c δ hc hδ
      refine (abs_add_le _ _).trans ?_
      have p := mul_le_mul hc hδ (abs_nonneg _) zero_le_one
      have q : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one c).2 hc
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c ^ 2 / 2)]
      linarith
    have c0 : |0 - s| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have c1 : |1 - s| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have d0 : |0 - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have d1 : |1 - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    -- each of the two averages is at most `c² · 5 / 2`, and `a² + b² = 1`
    have half : ∀ (c w δ δ' : ℝ), 0 ≤ w → w ≤ 1 → |δ| ≤ 2 → |δ'| ≤ 2 → |c| ≤ 1 →
        |c * ((1 - w) * (c * δ + c ^ 2 / 2) + w * (c * δ' + c ^ 2 / 2))| ≤ c ^ 2 * (5 / 2) := by
      intro c w δ δ' w0 w1 hδ hδ' hc
      have e : c * ((1 - w) * (c * δ + c ^ 2 / 2) + w * (c * δ' + c ^ 2 / 2)) =
          c ^ 2 * (((1 - w) * δ + w * δ') + c / 2) := by ring
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg c)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
      have m : |(1 - w) * δ + w * δ'| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - w), abs_of_nonneg w0]
        have p := mul_le_mul_of_nonneg_left hδ (by linarith : (0 : ℝ) ≤ 1 - w)
        have q := mul_le_mul_of_nonneg_left hδ' w0
        linarith
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two]
      linarith
    have h0 := half a t _ _ t0 t1 (d 0 0 c0 d0) (d 0 1 c0 d1) a1
    have h1 := half b s _ _ s0 s1 (d 0 0 c0 d0) (d 1 0 c1 d0) b1
    exact (abs_add_le _ _).trans (by linarith)
  have main : a * ((1 - t) * (D0 + (a * l + (a * (a * (0 - s) + b * (0 - t)) + a ^ 2 / 2))) +
          t * (D1 + (a * l + (a * (a * (0 - s) + b * (1 - t)) + a ^ 2 / 2)))) +
        b * ((1 - s) * (D2 + (b * l + (b * (a * (0 - s) + b * (0 - t)) + b ^ 2 / 2))) +
          s * (D3 + (b * l + (b * (a * (1 - s) + b * (0 - t)) + b ^ 2 / 2)))) - l =
      (a * ((1 - t) * D0 + t * D1) + b * ((1 - s) * D2 + s * D3)) +
        (a * ((1 - t) * (a * (a * (0 - s) + b * (0 - t)) + a ^ 2 / 2) +
            t * (a * (a * (0 - s) + b * (1 - t)) + a ^ 2 / 2)) +
          b * ((1 - s) * (b * (a * (0 - s) + b * (0 - t)) + b ^ 2 / 2) +
            s * (b * (a * (1 - s) + b * (0 - t)) + b ^ 2 / 2))) := by
    linear_combination l * ab
  rw [main]
  have hE : |a * ((1 - t) * D0 + t * D1) + b * ((1 - s) * D2 + s * D3)| ≤
      |(1 - t) * D0 + t * D1| + |(1 - s) * D2 + s * D3| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) a1
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) b1
  refine (abs_add_le _ _).trans ?_
  have c0 := conv t D0 D1 t0 t1
  have c1 := conv s D2 D3 s0 s1
  linarith

lemma dfun_sub_le {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (σ : ℝ) (v : Z2 → ℤ) (h t : ℝ) (hz : Off (pt τ x₀ h t)) :
    |dfun τ x₀ v h t - (h + σ)| ≤ Mf (slabError τ x₀ σ v) (cell (pt τ x₀ h t)) := by
  set z := pt τ x₀ h t with hzz
  have hzh : height (normal τ) x₀ z = h := by rw [hzz, height_pt hτ]
  obtain ⟨hre, him⟩ := off_cell hz
  obtain ⟨x, hx⟩ : ∃ x : Z2, x = cell z := ⟨_, rfl⟩
  have x0 : x 0 = ⌊z.re⌋ := by rw [hx]; rfl
  have x1 : x 1 = ⌊z.im⌋ := by rw [hx]; rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = z.re - x 0 := ⟨_, rfl⟩
  obtain ⟨t', ht⟩ : ∃ t' : ℝ, t' = z.im - x 1 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs, x0]; linarith [Int.floor_le z.re]
  have s1 : s ≤ 1 := by rw [hs, x0]; linarith [Int.lt_floor_add_one z.re]
  have t0 : 0 ≤ t' := by rw [ht, x1]; linarith [Int.floor_le z.im]
  have t1 : t' ≤ 1 := by rw [ht, x1]; linarith [Int.lt_floor_add_one z.im]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (normal τ).re := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (normal τ).im := ⟨_, rfl⟩
  have ab : a ^ 2 + b ^ 2 = 1 := by
    have h := Complex.sq_norm (normal τ)
    rw [norm_normal hτ, Complex.normSq_apply] at h
    rw [ha, hb]; nlinarith
  have a1 : |a| ≤ 1 := by rw [ha]; exact (Complex.abs_re_le_norm _).trans_eq (norm_normal hτ)
  have b1 : |b| ≤ 1 := by rw [hb]; exact (Complex.abs_im_le_norm _).trans_eq (norm_normal hτ)
  have corner : ∀ y : Z2, ∀ i j : ℝ, (y 0 : ℝ) = x 0 + i → (y 1 : ℝ) = x 1 + j →
      height (normal τ) x₀ (toC y) = h + (a * (i - s) + b * (j - t')) := by
    intro y i j e0 e1
    have r : (toC y).re = y 0 := by simp [toC]
    have m : (toC y).im = y 1 := by simp [toC]
    rw [← hzh, height, height, ha, hb, hs, ht]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, r, m, e0, e1]
    ring
  obtain ⟨f, hf⟩ : ∃ f : Z2 → ℝ, f = slabError τ x₀ σ v := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Z2 → ℝ, g = fun y => (v y : ℝ) / 4 := ⟨_, rfl⟩
  have split : ∀ y (k : Fin 2), diff g k y = diff f k y +
      (quad σ (height (normal τ) x₀ (toC (y + unitStep k))) - quad σ (height (normal τ) x₀ (toC y))) := by
    intro y k
    simp only [diff, hf, hg, slabError]
    ring
  have u00 : (unitStep 0 : Z2) 0 = 1 := by simp [unitStep]
  have u01 : (unitStep 0 : Z2) 1 = 0 := by simp [unitStep]
  have u10 : (unitStep 1 : Z2) 0 = 0 := by simp [unitStep]
  have u11 : (unitStep 1 : Z2) 1 = 1 := by simp [unitStep]
  -- the four differences of the quadratic profile
  have q0 : ∀ y : Z2, ∀ j : ℝ, (y 0 : ℝ) = x 0 + 0 → (y 1 : ℝ) = x 1 + j →
      quad σ (height (normal τ) x₀ (toC (y + unitStep 0))) - quad σ (height (normal τ) x₀ (toC y)) =
        a * (h + σ) + (a * (a * (0 - s) + b * (j - t')) + a ^ 2 / 2) := by
    intro y j e0 e1
    rw [corner y 0 j e0 e1, corner (y + unitStep 0) 1 j (by simp [u00, e0]) (by simp [u01, e1])]
    unfold quad; ring
  have q1 : ∀ y : Z2, ∀ i : ℝ, (y 0 : ℝ) = x 0 + i → (y 1 : ℝ) = x 1 + 0 →
      quad σ (height (normal τ) x₀ (toC (y + unitStep 1))) - quad σ (height (normal τ) x₀ (toC y)) =
        b * (h + σ) + (b * (a * (i - s) + b * (0 - t')) + b ^ 2 / 2) := by
    intro y i e0 e1
    rw [corner y i 0 e0 e1, corner (y + unitStep 1) i 1 (by simp [u10, e0]) (by simp [u11, e1])]
    unfold quad; ring
  have A := q0 x 0 (by simp) (by simp)
  have B := q0 (x + unitStep 1) 1 (by simp [u10]) (by simp [u11])
  have C := q1 x 0 (by simp) (by simp)
  have D := q1 (x + unitStep 0) 1 (by simp [u00]) (by simp [u01])
  have gr := Interp.gradC_interp g x z (by rw [x0]; exact hre) (by rw [x1]; exact him)
  have ed : dfun τ x₀ v h t =
      a * ((1 - t') * diff g 0 x + t' * diff g 0 (x + unitStep 1)) +
        b * ((1 - s) * diff g 1 x + s * diff g 1 (x + unitStep 0)) := by
    change up τ (gradC (interp fun y => (v y : ℝ) / 4) z) = _
    rw [← hg, gr, ← hs, ← ht]
    unfold up
    rw [ha, hb]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [ed, split x 0, split (x + unitStep 1) 0, split x 1, split (x + unitStep 0) 1, A, B, C, D]
  rw [← hx, ← hf]
  unfold Mf
  exact square_core a b s t' _ _ _ _ (h + σ) ab a1 b1 s0 s1 t0 t1

/-! ### One period of squares, and the tiling -/

lemma Mf_periodic {τ : Z2} {x₀ : ℂ} {σ : ℝ} {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) :
    Function.Periodic (slabError τ x₀ σ v) τ := by
  intro x
  have e : toC (x + τ) = toC x + toC τ := by
    apply Complex.ext <;> simp [toC]
  have h : height (normal τ) x₀ (toC (x + τ)) = height (normal τ) x₀ (toC x) := by
    rw [e, height_eq_up, height_eq_up, show toC x + toC τ - x₀ = (toC x - x₀) + toC τ by ring, up_add,
      up_tau τ, add_zero]
  unfold slabError
  rw [hper, h]

lemma diff_periodic {f : Z2 → ℝ} {τ : Z2} (hf : Function.Periodic f τ) (i : Fin 2) :
    Function.Periodic (diff f i) τ := by
  intro x
  unfold diff
  rw [show x + τ + unitStep i = x + unitStep i + τ by abel, hf, hf]

lemma Mf_shift {f : Z2 → ℝ} {τ : Z2} (hf : Function.Periodic f τ) : Function.Periodic (Mf f) τ := by
  intro x
  unfold Mf
  rw [show x + τ + unitStep 1 = x + unitStep 1 + τ by abel, show x + τ + unitStep 0 = x + unitStep 0 + τ by abel]
  simp only [diff_periodic hf _ _]

/-- The index of the period that holds the site `x`. -/
def per (τ x : Z2) : ℤ := (τ 0 * x 0 + τ 1 * x 1) / (τ 0 ^ 2 + τ 1 ^ 2)

/-- The representative of `x` in the first period. -/
def red (τ x : Z2) : Z2 := x - per τ x • τ

lemma red_add_per (τ x : Z2) : red τ x + per τ x • τ = x := sub_add_cancel _ _

lemma red_window {τ : Z2} (hN : 0 < τ 0 ^ 2 + τ 1 ^ 2) (x : Z2) :
    0 ≤ τ 0 * red τ x 0 + τ 1 * red τ x 1 ∧ τ 0 * red τ x 0 + τ 1 * red τ x 1 < τ 0 ^ 2 + τ 1 ^ 2 := by
  have e : τ 0 * red τ x 0 + τ 1 * red τ x 1 = (τ 0 * x 0 + τ 1 * x 1) % (τ 0 ^ 2 + τ 1 ^ 2) := by
    rw [Int.emod_def]
    simp only [red, per, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩

lemma toC_add_zsmul (x τ : Z2) (k : ℤ) : toC (x + k • τ) = toC x + k * toC τ := by
  apply Complex.ext <;> simp [toC, Complex.mul_re, Complex.mul_im]

lemma height_add_period (τ : Z2) (x₀ z : ℂ) (k : ℤ) :
    height (normal τ) x₀ (z + k * toC τ) = height (normal τ) x₀ z := by
  have e : z + k * toC τ - x₀ = (z - x₀) + ((k : ℝ) : ℂ) * toC τ := by push_cast; ring
  rw [height_eq_up, height_eq_up, e, up_add, up_real_mul, up_tau τ, mul_zero, add_zero]

lemma al_add_period {τ : Z2} (hτ : toC τ ≠ 0) (z : ℂ) (k : ℤ) : al τ (z + k * toC τ) = al τ z + k := by
  have e : z + k * toC τ = z + ((k : ℝ) : ℂ) * toC τ := by push_cast; ring
  rw [e, al_add, al_real_mul, al_tau hτ, mul_one]

/-- The sites of one period at heights at most `B`. -/
noncomputable def window (τ : Z2) (x₀ : ℂ) (B : ℝ) : Finset Z2 :=
  (latBall x₀ (B + ‖x₀‖ + ‖toC τ‖ + ‖x₀‖ + 1)).filter fun x =>
    |height (normal τ) x₀ (toC x)| ≤ B ∧ 0 ≤ τ 0 * x 0 + τ 1 * x 1 ∧ τ 0 * x 0 + τ 1 * x 1 < τ 0 ^ 2 + τ 1 ^ 2

lemma sq_norm_int (τ : Z2) : ‖toC τ‖ ^ 2 = ((τ 0 ^ 2 + τ 1 ^ 2 : ℤ) : ℝ) := by
  rw [sq_norm_tau]
  simp [toC]

lemma mem_window {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {B : ℝ} {x : Z2} :
    x ∈ window τ x₀ B ↔ |height (normal τ) x₀ (toC x)| ≤ B ∧ 0 ≤ τ 0 * x 0 + τ 1 * x 1 ∧
      τ 0 * x 0 + τ 1 * x 1 < τ 0 ^ 2 + τ 1 ^ 2 := by
  unfold window
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨h1, h2, h3⟩
  have hp : 0 < ‖toC τ‖ := norm_pos_iff.2 hτ
  set p := ‖toC τ‖ with hpd
  rw [Interpolation.mem_latBall]
  -- the position along the line
  have dot : (starRingEnd ℂ (toC τ) * toC x).re = ((τ 0 * x 0 + τ 1 * x 1 : ℤ) : ℝ) := by
    simp [toC, Complex.mul_re]
  have alx : al τ (toC x) = ((τ 0 * x 0 + τ 1 * x 1 : ℤ) : ℝ) / p ^ 2 := by rw [al, dot]
  have al01 : |al τ (toC x)| ≤ 1 := by
    have hN := sq_norm_int τ
    rw [← hpd] at hN
    have n0 : (0 : ℝ) ≤ ((τ 0 * x 0 + τ 1 * x 1 : ℤ) : ℝ) := by exact_mod_cast h2
    have n1 : ((τ 0 * x 0 + τ 1 * x 1 : ℤ) : ℝ) ≤ p ^ 2 := by rw [hN]; exact_mod_cast h3.le
    rw [alx, abs_of_nonneg (div_nonneg n0 (sq_nonneg _)), div_le_one (pow_pos hp 2)]
    exact n1
  have alx0 : |al τ x₀ * p| ≤ ‖x₀‖ := by
    rw [al, ← hpd, abs_mul, abs_div, abs_of_pos (pow_pos hp 2), abs_of_pos hp]
    have c := Complex.abs_re_le_norm (starRingEnd ℂ (toC τ) * x₀)
    rw [norm_mul, Complex.norm_conj, ← hpd] at c
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hp 2)]
    nlinarith
  have dec : toC x - x₀ = (up τ (toC x - x₀) : ℂ) * normal τ + (al τ (toC x - x₀) : ℂ) * toC τ :=
    decomp hτ _
  have h4 : |up τ (toC x - x₀)| ≤ B := by rw [← height_eq_up]; exact h1
  have h5 : |al τ (toC x - x₀)| * p ≤ p + ‖x₀‖ := by
    have s : al τ (toC x - x₀) = al τ (toC x) - al τ x₀ := by
      have e := al_add τ (toC x - x₀) x₀
      rw [sub_add_cancel] at e
      linarith
    rw [s]
    have t := abs_sub (al τ (toC x)) (al τ x₀)
    have u := mul_le_mul_of_nonneg_right t hp.le
    have w : |al τ x₀| * p = |al τ x₀ * p| := by rw [abs_mul, abs_of_pos hp]
    have y := mul_le_mul_of_nonneg_right al01 hp.le
    nlinarith
  have h6 : ‖toC x - x₀‖ ≤ B + (p + ‖x₀‖) := by
    rw [dec]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_normal hτ, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact h4
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hpd]; exact h5
  linarith [norm_nonneg x₀]

lemma card_window {τ : Z2} (hτ : Int.gcd (τ 0) (τ 1) = 1) (hτ0 : toC τ ≠ 0) (hN : 0 < τ 0 ^ 2 + τ 1 ^ 2)
    (x₀ : ℂ) {B : ℝ} (hB : 0 ≤ B) : ((window τ x₀ B).card : ℝ) ≤ 2 * (B * ‖toC τ‖) + 1 := by
  have hp : 0 < ‖toC τ‖ := norm_pos_iff.2 hτ0
  have inj : Set.InjOn (SlabEnergy.cross τ) (window τ x₀ B) := by
    intro x hx y hy h
    have hx' := (mem_window hτ0 x₀).1 hx
    have hy' := (mem_window hτ0 x₀).1 hy
    obtain ⟨m, hm⟩ := SlabEnergy.eq_add_zsmul hτ h
    have e : τ 0 * x 0 + τ 1 * x 1 = τ 0 * y 0 + τ 1 * y 1 + m * (τ 0 ^ 2 + τ 1 ^ 2) := by
      rw [hm]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have m0 : m = 0 := by
      have u1 : m * (τ 0 ^ 2 + τ 1 ^ 2) < 1 * (τ 0 ^ 2 + τ 1 ^ 2) := by
        linarith [hx'.2.2, hy'.2.1]
      have u2 : (-1) * (τ 0 ^ 2 + τ 1 ^ 2) < m * (τ 0 ^ 2 + τ 1 ^ 2) := by
        linarith [hx'.2.1, hy'.2.2]
      have v1 := lt_of_mul_lt_mul_right u1 hN.le
      have v2 := lt_of_mul_lt_mul_right u2 hN.le
      omega
    rw [hm, m0, zero_smul, add_zero]
  have c := SlabEnergy.card_le_of_abs_le ((window τ x₀ B).image (SlabEnergy.cross τ))
    ((τ 0 : ℝ) * x₀.im - (τ 1 : ℝ) * x₀.re) (B * ‖toC τ‖) (mul_nonneg hB hp.le) (fun k hk => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
      have h := ((mem_window hτ0 x₀).1 hx).1
      rwa [SlabEnergy.height_eq_cross, abs_div, abs_of_pos hp, div_le_iff₀ hp] at h)
  rwa [Finset.card_image_of_injOn inj] at c

/-- A sum over a window of a periodic function shifted by one step is at most the sum over a larger window. -/
lemma sum_shift_le {τ : Z2} (hτ : toC τ ≠ 0) (hN : 0 < τ 0 ^ 2 + τ 1 ^ 2) (x₀ : ℂ) {B B' : ℝ} (w : Z2)
    (hw : ‖toC w‖ ≤ 1) (hB : B + 1 ≤ B') {g : Z2 → ℝ} (hg : Function.Periodic g τ) (g0 : ∀ x, 0 ≤ g x) :
    ∑ x ∈ window τ x₀ B, g (x + w) ≤ ∑ x ∈ window τ x₀ B', g x := by
  have e : ∀ x, g (x + w) = g (red τ (x + w)) := fun x => by
    conv_lhs => rw [← red_add_per τ (x + w)]
    exact (hg.zsmul _) _
  have inj : Set.InjOn (fun x => red τ (x + w)) (window τ x₀ B) := by
    intro x hx y hy h
    have hx' := (mem_window hτ x₀).1 hx
    have hy' := (mem_window hτ x₀).1 hy
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = per τ (x + w) - per τ (y + w) := ⟨_, rfl⟩
    have exy : x = y + m • τ := by
      refine add_right_cancel (b := w) ?_
      dsimp only at h
      calc x + w = red τ (x + w) + per τ (x + w) • τ := (red_add_per _ _).symm
        _ = red τ (y + w) + per τ (y + w) • τ + m • τ := by rw [h, hm, sub_smul]; abel
        _ = y + w + m • τ := by rw [red_add_per]
        _ = y + m • τ + w := by abel
    have e : τ 0 * x 0 + τ 1 * x 1 = τ 0 * y 0 + τ 1 * y 1 + m * (τ 0 ^ 2 + τ 1 ^ 2) := by
      rw [exy]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have m0 : m = 0 := by
      have u1 : m * (τ 0 ^ 2 + τ 1 ^ 2) < 1 * (τ 0 ^ 2 + τ 1 ^ 2) := by
        linarith [hx'.2.2, hy'.2.1]
      have u2 : (-1) * (τ 0 ^ 2 + τ 1 ^ 2) < m * (τ 0 ^ 2 + τ 1 ^ 2) := by
        linarith [hx'.2.1, hy'.2.2]
      have v1 := lt_of_mul_lt_mul_right u1 hN.le
      have v2 := lt_of_mul_lt_mul_right u2 hN.le
      omega
    rw [exy, m0, zero_smul, add_zero]
  rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_image (f := g) inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun x _ _ => g0 x
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  have hx' := (mem_window hτ x₀).1 hx
  refine (mem_window hτ x₀).2 ⟨?_, red_window hN _⟩
  have h1 : height (normal τ) x₀ (toC (red τ (x + w))) = height (normal τ) x₀ (toC (x + w)) := by
    conv_rhs => rw [← red_add_per τ (x + w), toC_add_zsmul, height_add_period τ]
  have h2 : toC (x + w) = toC x + toC w := by apply Complex.ext <;> simp [toC]
  rw [h1, h2, height_eq_up, show toC x + toC w - x₀ = (toC x - x₀) + toC w by ring, up_add, ← height_eq_up]
  refine (abs_add_le _ _).trans ?_
  linarith [hx'.1, (abs_up_le hτ (toC w)).trans hw]

lemma norm_unitStep (i : Fin 2) : ‖toC (unitStep i)‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  fin_cases i <;> simp [toC, unitStep]

/-- The sum of `M²` over one period, from the energy bound. -/
lemma sum_Mf_sq {τ : Z2} (hg : Int.gcd (τ 0) (τ 1) = 1) (hτ : toC τ ≠ 0) (hN : 0 < τ 0 ^ 2 + τ 1 ^ 2)
    (hp1 : 1 ≤ ‖toC τ‖) (x₀ : ℂ) {σ H CE : ℝ} {v : Z2 → ℤ} (hH : 1 ≤ H) (hper : ∀ x, v (x + τ) = v x)
    (hE : ∀ S : Finset Z2, (∀ x ∈ S, |height (normal τ) x₀ (toC x)| ≤ H + 5 ∧ 0 ≤ τ 0 * x 0 + τ 1 * x 1 ∧
      τ 0 * x 0 + τ 1 * x 1 < τ 0 ^ 2 + τ 1 ^ 2) → ∑ x ∈ S, ∑ i, diff (slabError τ x₀ σ v) i x ^ 2 ≤ CE * H * ‖toC τ‖) :
    ∑ x ∈ window τ x₀ (H + 4), Mf (slabError τ x₀ σ v) x ^ 2 ≤ (20 * CE + 880) * H * ‖toC τ‖ := by
  set p := ‖toC τ‖ with hpd
  set f := slabError τ x₀ σ v with hf
  have fper : Function.Periodic f τ := Mf_periodic hper
  set g : Fin 2 → Z2 → ℝ := fun i x => diff f i x ^ 2 with hgd
  have gper : ∀ i, Function.Periodic (g i) τ := fun i x => by
    simp only [hgd, diff_periodic fper i x]
  have big := hE (window τ x₀ (H + 5)) (fun x hx => (mem_window hτ x₀).1 hx)
  have each : ∀ i, ∑ x ∈ window τ x₀ (H + 5), g i x ≤ CE * H * p := fun i =>
    le_trans (Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun j => g j x)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) big
  have sh : ∀ i w, ‖toC w‖ ≤ 1 → ∑ x ∈ window τ x₀ (H + 4), g i (x + w) ≤ CE * H * p := fun i w hw =>
    (sum_shift_le hτ hN x₀ w hw (by linarith) (gper i) fun _ => sq_nonneg _).trans (each i)
  have s00 := sh 0 0 (by simp [toC, Complex.norm_def, Complex.normSq_apply])
  have s10 := sh 1 0 (by simp [toC, Complex.norm_def, Complex.normSq_apply])
  have s01 := sh 0 _ (norm_unitStep 1)
  have s11 := sh 1 _ (norm_unitStep 0)
  simp only [add_zero] at s00 s10
  have pt5 : ∀ x, Mf f x ^ 2 ≤ 5 * (g 0 x + g 0 (x + unitStep 1) + g 1 x + g 1 (x + unitStep 0) + 16) := by
    intro x
    simp only [hgd, Mf]
    rw [← sq_abs (diff f 0 x), ← sq_abs (diff f 0 (x + unitStep 1)), ← sq_abs (diff f 1 x),
      ← sq_abs (diff f 1 (x + unitStep 0))]
    set a := |diff f 0 x|
    set b := |diff f 0 (x + unitStep 1)|
    set c := |diff f 1 x|
    set d := |diff f 1 (x + unitStep 0)|
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - 4), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (b - 4), sq_nonneg (c - d), sq_nonneg (c - 4), sq_nonneg (d - 4)]
  refine (Finset.sum_le_sum fun x _ => pt5 x).trans ?_
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have card := card_window hg hτ hN x₀ (B := H + 4) (by linarith)
  rw [← hpd] at card
  have hp0 : 0 ≤ p := by linarith
  have c3 : ((window τ x₀ (H + 4)).card : ℝ) ≤ 11 * (H * p) := by
    have h1 : p ≤ H * p := le_mul_of_one_le_left hp0 hH
    nlinarith
  nlinarith

/-- The lattice square of `x` as a subset of the plane. -/
def box (x : Z2) : Set ℂ := {z | cell z = x}

lemma measurableSet_box (x : Z2) : MeasurableSet (box x) := measurable_cell (measurableSet_singleton x)

lemma volume_box (x : Z2) : volume (box x) = 1 := by
  have e : box x = Complex.measurableEquivRealProd ⁻¹' (Ico ((x 0 : ℤ) : ℝ) (x 0 + 1) ×ˢ Ico ((x 1 : ℤ) : ℝ) (x 1 + 1)) := by
    ext z
    simp only [box, mem_setOf_eq, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Ico]
    constructor
    · intro h
      have h0 : ⌊z.re⌋ = x 0 := congrFun h 0
      have h1 : ⌊z.im⌋ = x 1 := congrFun h 1
      exact ⟨Int.floor_eq_iff.1 h0, Int.floor_eq_iff.1 h1⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact Int.floor_eq_iff.2 h0
      · exact Int.floor_eq_iff.2 h1
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico]
  simp

/-- One period of the strip of heights in `(a, b]`. -/
def strip (τ : Z2) (x₀ : ℂ) (a b : ℝ) : Set ℂ :=
  {z | height (normal τ) x₀ z ∈ Ioc a b ∧ al τ (z - x₀) ∈ Ioc (0 : ℝ) 1}

lemma measurableSet_strip (τ : Z2) (x₀ : ℂ) (a b : ℝ) : MeasurableSet (strip τ x₀ a b) := by
  have m1 : Measurable fun z => height (normal τ) x₀ z := by
    unfold height
    exact Complex.measurable_re.comp (measurable_const.mul (measurable_id.sub_const x₀))
  have m2 : Measurable fun z => al τ (z - x₀) := (measurable_al τ).comp (measurable_id.sub_const x₀)
  exact (m1 measurableSet_Ioc).inter (m2 measurableSet_Ioc)

/-- **Tiling.** The integral of `M²` over one period of a strip is at most its sum over one period of sites. -/
lemma integral_strip_le {τ : Z2} (hτ : toC τ ≠ 0) (hN : 0 < τ 0 ^ 2 + τ 1 ^ 2) (x₀ : ℂ) {f : Z2 → ℝ}
    (hf : Function.Periodic f τ) {a b H : ℝ} (ha : -(H + 2) ≤ a) (hb : b ≤ H + 2) :
    Integrable ((strip τ x₀ a b).indicator fun z => Mf f (cell z) ^ 2) ∧
      ∫ z, (strip τ x₀ a b).indicator (fun z => Mf f (cell z) ^ 2) z ≤ ∑ w ∈ window τ x₀ (H + 4), Mf f w ^ 2 := by
  have hp : 0 < ‖toC τ‖ := norm_pos_iff.2 hτ
  set D := strip τ x₀ a b with hD
  have mD : MeasurableSet D := measurableSet_strip τ x₀ a b
  set T : Finset Z2 := (latBall x₀ (H + ‖toC τ‖ + 6)).filter fun x => |height (normal τ) x₀ (toC x)| ≤ H + 4 with hT
  have inT : ∀ z ∈ D, cell z ∈ T := by
    intro z hz
    have h1 : |height (normal τ) x₀ z| ≤ H + 2 := by
      have h := hz.1
      exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    have h2 : ‖toC (cell z) - z‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have r : (toC (cell z) - z).re = (⌊z.re⌋ : ℝ) - z.re := by simp [toC, cell]
      have i : (toC (cell z) - z).im = (⌊z.im⌋ : ℝ) - z.im := by simp [toC, cell]
      rw [r, i]
      have r1 : |(⌊z.re⌋ : ℝ) - z.re| ≤ 1 :=
        abs_le.2 ⟨by linarith [Int.lt_floor_add_one z.re], by linarith [Int.floor_le z.re]⟩
      have i1 : |(⌊z.im⌋ : ℝ) - z.im| ≤ 1 :=
        abs_le.2 ⟨by linarith [Int.lt_floor_add_one z.im], by linarith [Int.floor_le z.im]⟩
      linarith
    have h3 : ‖z - x₀‖ ≤ H + 2 + ‖toC τ‖ := by
      have dec := decomp hτ (z - x₀)
      rw [dec]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_normal hτ, mul_one, Complex.norm_real, Real.norm_eq_abs, ← height_eq_up]; exact h1
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz.2.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hz.2.2
    rw [hT, Finset.mem_filter, Interpolation.mem_latBall]
    refine ⟨by linarith [norm_sub_le_norm_sub_add_norm_sub (toC (cell z)) z x₀], ?_⟩
    have e : height (normal τ) x₀ (toC (cell z)) = height (normal τ) x₀ z + up τ (toC (cell z) - z) := by
      rw [height_eq_up, height_eq_up, ← up_add]
      congr 1; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith [(abs_up_le hτ (toC (cell z) - z)).trans h2]
  have dec : (D.indicator fun z => Mf f (cell z) ^ 2) =
      fun z => ∑ x ∈ T, (D ∩ box x).indicator (fun _ => Mf f x ^ 2) z := by
    funext z
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz, Finset.sum_eq_single (cell z)]
      · rw [indicator_of_mem (show z ∈ D ∩ box (cell z) from ⟨hz, rfl⟩)]
      · intro x _ hx
        exact indicator_of_notMem (fun c => hx c.2.symm) _
      · intro h; exact absurd (inT z hz) h
    · rw [indicator_of_notMem hz, Finset.sum_eq_zero]
      intro x _
      exact indicator_of_notMem (fun c => hz c.1) _
  have fin : ∀ x, volume (D ∩ box x) ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top (by rw [volume_box]; exact ENNReal.one_ne_top) (measure_mono inter_subset_right)
  have it : ∀ x ∈ T, Integrable ((D ∩ box x).indicator fun _ => Mf f x ^ 2) := fun x _ =>
    (integrable_indicator_iff (mD.inter (measurableSet_box x))).2 (integrableOn_const (fin x))
  refine ⟨by rw [dec]; exact integrable_finsetSum _ it, ?_⟩
  rw [dec, integral_finsetSum _ it]
  have val : ∀ x, ∫ z, (D ∩ box x).indicator (fun _ => Mf f x ^ 2) z = volume.real (D ∩ box x) * Mf f x ^ 2 :=
    fun x => by rw [integral_indicator_const _ (mD.inter (measurableSet_box x)), smul_eq_mul]
  rw [Finset.sum_congr rfl fun x _ => val x]
  rw [← Finset.sum_fiberwise_of_maps_to (g := red τ) (t := window τ x₀ (H + 4))]
  swap
  · intro x hx
    rw [hT, Finset.mem_filter] at hx
    refine (mem_window hτ x₀).2 ⟨?_, red_window hN x⟩
    have h1 : height (normal τ) x₀ (toC (red τ x)) = height (normal τ) x₀ (toC x) := by
      conv_rhs => rw [← red_add_per τ x, toC_add_zsmul, height_add_period τ]
    rw [h1]; exact hx.2
  refine Finset.sum_le_sum fun w _ => ?_
  set F := T.filter fun x => red τ x = w with hF
  have ex : ∀ x ∈ F, x = w + per τ x • τ := fun x hx => by
    rw [← (Finset.mem_filter.1 hx).2, red_add_per]
  have mf : ∀ x ∈ F, Mf f x = Mf f w := fun x hx => by
    conv_lhs => rw [ex x hx]
    exact ((Mf_shift hf).zsmul _) _
  rw [Finset.sum_congr rfl fun x hx => by rw [mf x hx], ← Finset.sum_mul]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  -- translate every piece into the square of `w`; the translates of the strip are disjoint
  set E : Z2 → Set ℂ := fun x => (fun z => z + (per τ x : ℂ) * toC τ) ⁻¹' D ∩ box w with hE
  have mE : ∀ x, MeasurableSet (E x) := fun x =>
    ((measurable_add_const _) mD).inter (measurableSet_box w)
  have vol : ∀ x ∈ F, volume.real (D ∩ box x) = volume.real (E x) := by
    intro x hx
    have e : (fun z => z + (per τ x : ℂ) * toC τ) ⁻¹' (D ∩ box x) = E x := by
      rw [hE, preimage_inter]
      congr 1
      ext z
      have c : cell (z + (per τ x : ℂ) * toC τ) = cell z + per τ x • τ := by
        have r : (z + (per τ x : ℂ) * toC τ).re = z.re + ((per τ x * τ 0 : ℤ) : ℝ) := by
          simp [toC, Complex.mul_re]
        have i : (z + (per τ x : ℂ) * toC τ).im = z.im + ((per τ x * τ 1 : ℤ) : ℝ) := by
          simp [toC, Complex.mul_im]
        funext k
        fin_cases k
        · simp [cell, r, -Int.cast_mul, Int.floor_add_intCast]
        · simp [cell, i, -Int.cast_mul, Int.floor_add_intCast]
      simp only [box, mem_preimage, mem_setOf_eq, c]
      constructor
      · intro h
        exact add_right_cancel (h.trans (ex x hx))
      · intro h
        rw [h]; exact (ex x hx).symm
    unfold Measure.real
    rw [← e, measure_preimage_add_right]
  rw [Finset.sum_congr rfl vol]
  have inj : ∀ x ∈ F, ∀ y ∈ F, per τ x = per τ y → x = y := fun x hx y hy h => by
    rw [ex x hx, ex y hy, h]
  have disj : Set.PairwiseDisjoint (↑F) E := by
    intro x hx y hy hne
    refine Set.disjoint_left.2 fun z hzx hzy => hne (inj x hx y hy ?_)
    have h1 := hzx.1.2
    have h2 := hzy.1.2
    have e : ∀ k : ℤ, z + (k : ℂ) * toC τ - x₀ = (z - x₀) + (k : ℂ) * toC τ := fun k => by ring
    rw [e, al_add_period hτ] at h1 h2
    have l1 : (per τ x : ℝ) - per τ y < 1 := by linarith [h1.2, h2.1]
    have l2 : (-1 : ℝ) < (per τ x : ℝ) - per τ y := by linarith [h1.1, h2.2]
    have m1 : per τ x - per τ y < 1 := by exact_mod_cast l1
    have m2 : -1 < per τ x - per τ y := by exact_mod_cast l2
    omega
  have finE : ∀ x ∈ F, volume (E x) ≠ ⊤ := fun x _ =>
    ne_top_of_le_ne_top (by rw [volume_box]; exact ENNReal.one_ne_top) (measure_mono inter_subset_right)
  rw [← measureReal_biUnion_finset disj (fun x _ => mE x) finE]
  have sub : (⋃ x ∈ F, E x) ⊆ box w := iUnion₂_subset fun x _ => inter_subset_right
  have := measureReal_mono (μ := volume) sub (by rw [volume_box]; exact ENNReal.one_ne_top)
  refine this.trans_eq ?_
  unfold Measure.real
  rw [volume_box, ENNReal.toReal_one]

/-! ### The values at the outer heights -/

/-- Outside the slab the interpolant is the quadratic profile up to a bounded error. -/
lemma IV_outer {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (σ H : ℝ) (v : Z2 → ℤ)
    (hout : ∀ x, H ≤ |height (normal τ) x₀ (toC x)| → v x = 4 * ⌊quad σ (height (normal τ) x₀ (toC x))⌋)
    (z : ℂ) (hz : H + 2 ≤ |height (normal τ) x₀ z|) :
    |IV v z - quad σ (height (normal τ) x₀ z)| ≤ 2 := by
  obtain ⟨x, hx⟩ : ∃ x : Z2, x = ![⌊z.re⌋, ⌊z.im⌋] := ⟨_, rfl⟩
  have x0 : x 0 = ⌊z.re⌋ := by rw [hx]; rfl
  have x1 : x 1 = ⌊z.im⌋ := by rw [hx]; rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = z.re - x 0 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = z.im - x 1 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs, x0]; linarith [Int.floor_le z.re]
  have s1 : s ≤ 1 := by rw [hs, x0]; linarith [Int.lt_floor_add_one z.re]
  have t0 : 0 ≤ t := by rw [ht, x1]; linarith [Int.floor_le z.im]
  have t1 : t ≤ 1 := by rw [ht, x1]; linarith [Int.lt_floor_add_one z.im]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (normal τ).re := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (normal τ).im := ⟨_, rfl⟩
  have ab : a ^ 2 + b ^ 2 = 1 := by
    have h := Complex.sq_norm (normal τ)
    rw [norm_normal hτ, Complex.normSq_apply] at h
    rw [ha, hb]; nlinarith
  obtain ⟨h0, hh0⟩ : ∃ h0 : ℝ, h0 = height (normal τ) x₀ z := ⟨_, rfl⟩
  rw [← hh0] at hz
  have corner : ∀ y : Z2, ∀ i j : ℝ, (y 0 : ℝ) = x 0 + i → (y 1 : ℝ) = x 1 + j →
      height (normal τ) x₀ (toC y) = h0 + (a * (i - s) + b * (j - t)) := by
    intro y i j e0 e1
    have r : (toC y).re = y 0 := by simp [toC]
    have m : (toC y).im = y 1 := by simp [toC]
    rw [hh0, height, height, ha, hb, hs, ht]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, r, m, e0, e1]
    ring
  have val : ∀ y : Z2, ∀ i j : ℝ, (y 0 : ℝ) = x 0 + i → (y 1 : ℝ) = x 1 + j → |i - s| ≤ 1 → |j - t| ≤ 1 →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (v y : ℝ) / 4 = quad σ (h0 + (a * (i - s) + b * (j - t))) - θ := by
    intro y i j e0 e1 hi hj
    have ey := corner y i j e0 e1
    have far : H ≤ |height (normal τ) x₀ (toC y)| := by
      have a1 : |a| ≤ 1 := by rw [ha]; exact (Complex.abs_re_le_norm _).trans_eq (norm_normal hτ)
      have b1 : |b| ≤ 1 := by rw [hb]; exact (Complex.abs_im_le_norm _).trans_eq (norm_normal hτ)
      have d : |a * (i - s) + b * (j - t)| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have p := mul_le_mul a1 hi (abs_nonneg _) zero_le_one
        have q := mul_le_mul b1 hj (abs_nonneg _) zero_le_one
        linarith
      have tri := abs_sub_abs_le_abs_add h0 (a * (i - s) + b * (j - t))
      rw [ey]
      linarith
    have ev := hout y far
    refine ⟨Int.fract (quad σ (height (normal τ) x₀ (toC y))), Int.fract_nonneg _, (Int.fract_lt_one _).le, ?_⟩
    rw [← ey, ev, Int.fract]
    push_cast
    ring
  have c0 : |0 - s| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have c1 : |1 - s| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have d0 : |0 - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have d1 : |1 - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have u00 : (unitStep 0 : Z2) 0 = 1 := by simp [unitStep]
  have u01 : (unitStep 0 : Z2) 1 = 0 := by simp [unitStep]
  have u10 : (unitStep 1 : Z2) 0 = 0 := by simp [unitStep]
  have u11 : (unitStep 1 : Z2) 1 = 1 := by simp [unitStep]
  obtain ⟨θ1, a1, b1, e1⟩ := val x 0 0 (by simp) (by simp) c0 d0
  obtain ⟨θ2, a2, b2, e2⟩ := val (x + unitStep 0) 1 0 (by simp [u00]) (by simp [u01]) c1 d0
  obtain ⟨θ3, a3, b3, e3⟩ := val (x + unitStep 1) 0 1 (by simp [u10]) (by simp [u11]) c0 d1
  obtain ⟨θ4, a4, b4, e4⟩ := val (x + unitStep 0 + unitStep 1) 1 1 (by simp [u00, u10]) (by simp [u01, u11]) c1 d1
  have eb := Interp.interp_eq_bilin (fun y => (v y : ℝ) / 4) x z x0.symm x1.symm
  set w1 := (1 - s) * (1 - t) with hw1
  set w2 := s * (1 - t) with hw2
  set w3 := (1 - s) * t with hw3
  set w4 := s * t with hw4
  have p1 : 0 ≤ w1 := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ w2 := mul_nonneg s0 (by linarith)
  have p3 : 0 ≤ w3 := mul_nonneg (by linarith) t0
  have p4 : 0 ≤ w4 := mul_nonneg s0 t0
  have key : IV v z = quad σ h0 + (a ^ 2 * (s * (1 - s)) + b ^ 2 * (t * (1 - t))) / 2 -
      (w1 * θ1 + w2 * θ2 + w3 * θ3 + w4 * θ4) := by
    change interp (fun y => (v y : ℝ) / 4) z = _
    rw [eb]
    unfold Interp.bilin
    rw [← hs, ← ht]
    dsimp only
    rw [e1, e2, e3, e4, hw1, hw2, hw3, hw4]
    unfold quad
    ring
  have q1 : s * (1 - s) ≤ 1 := mul_le_one₀ s1 (by linarith) (by linarith)
  have q2 : t * (1 - t) ≤ 1 := mul_le_one₀ t1 (by linarith) (by linarith)
  have q1' : 0 ≤ s * (1 - s) := mul_nonneg s0 (by linarith)
  have q2' : 0 ≤ t * (1 - t) := mul_nonneg t0 (by linarith)
  have m1 : a ^ 2 * (s * (1 - s)) ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg _) q1
  have m2 : b ^ 2 * (t * (1 - t)) ≤ b ^ 2 := mul_le_of_le_one_right (sq_nonneg _) q2
  have m1' : 0 ≤ a ^ 2 * (s * (1 - s)) := mul_nonneg (sq_nonneg _) q1'
  have m2' : 0 ≤ b ^ 2 * (t * (1 - t)) := mul_nonneg (sq_nonneg _) q2'
  have sum : w1 + w2 + w3 + w4 = 1 := by rw [hw1, hw2, hw3, hw4]; ring
  have th : 0 ≤ w1 * θ1 + w2 * θ2 + w3 * θ3 + w4 * θ4 := by
    have := mul_nonneg p1 a1; have := mul_nonneg p2 a2; have := mul_nonneg p3 a3; have := mul_nonneg p4 a4
    linarith
  have th' : w1 * θ1 + w2 * θ2 + w3 * θ3 + w4 * θ4 ≤ 1 := by
    have := mul_le_of_le_one_right p1 b1; have := mul_le_of_le_one_right p2 b2
    have := mul_le_of_le_one_right p3 b3; have := mul_le_of_le_one_right p4 b4
    linarith
  rw [← hh0, key, abs_le]
  constructor <;> linarith

lemma Phi_outer {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (σ H : ℝ) (v : Z2 → ℤ)
    (hout : ∀ x, H ≤ |height (normal τ) x₀ (toC x)| → v x = 4 * ⌊quad σ (height (normal τ) x₀ (toC x))⌋)
    (h : ℝ) (hh : H + 2 ≤ |h|) : |Phi τ x₀ v h - quad σ h| ≤ 2 := by
  have e : Phi τ x₀ v h - quad σ h = ∫ t in (0 : ℝ)..1, (IV v (pt τ x₀ h t) - quad σ h) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_IV τ x₀ v h) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
    rfl
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2)
    (f := fun t => IV v (pt τ x₀ h t) - quad σ h) (fun t _ => by
      have := IV_outer hτ x₀ σ H v hout (pt τ x₀ h t) (by rwa [height_pt hτ])
      rwa [height_pt hτ] at this)
  rw [← e, sub_zero, abs_one, mul_one] at b
  exact b

/-! ### The derivative of the mean -/

lemma norm_cell_sub (z : ℂ) : ‖toC (cell z) - z‖ ≤ 2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have r : (toC (cell z) - z).re = (⌊z.re⌋ : ℝ) - z.re := by simp [toC, cell]
  have i : (toC (cell z) - z).im = (⌊z.im⌋ : ℝ) - z.im := by simp [toC, cell]
  rw [r, i]
  have r1 : |(⌊z.re⌋ : ℝ) - z.re| ≤ 1 :=
    abs_le.2 ⟨by linarith [Int.lt_floor_add_one z.re], by linarith [Int.floor_le z.re]⟩
  have i1 : |(⌊z.im⌋ : ℝ) - z.im| ≤ 1 :=
    abs_le.2 ⟨by linarith [Int.lt_floor_add_one z.im], by linarith [Int.floor_le z.im]⟩
  linarith

/-- `M` is bounded on the squares met by a bounded part of the strip. -/
lemma Mf_pt_bound {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (f : Z2 → ℝ) (A : ℝ) :
    ∃ M : ℝ, ∀ h t : ℝ, |h| ≤ A → |t| ≤ 1 → Mf f (cell (pt τ x₀ h t)) ≤ M := by
  refine ⟨∑ x ∈ latBall x₀ (A + ‖toC τ‖ + 4), Mf f x, fun h t hh ht => ?_⟩
  refine Finset.single_le_sum (fun x _ => Mf_nonneg f x) ?_
  rw [Interpolation.mem_latBall]
  have h1 : ‖pt τ x₀ h t - x₀‖ ≤ A + ‖toC τ‖ := by
    have e : pt τ x₀ h t - x₀ = (h : ℂ) * normal τ + (t : ℂ) * toC τ := by unfold pt; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_normal hτ, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hh
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ht
  linarith [norm_sub_le_norm_sub_add_norm_sub (toC (cell (pt τ x₀ h t))) (pt τ x₀ h t) x₀,
    norm_cell_sub (pt τ x₀ h t)]

lemma dfun_bound {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (σ : ℝ) (v : Z2 → ℤ) (A : ℝ) :
    ∃ M : ℝ, ∀ h t : ℝ, |h| ≤ A → |t| ≤ 1 → Off (pt τ x₀ h t) → |dfun τ x₀ v h t| ≤ M := by
  obtain ⟨M, hM⟩ := Mf_pt_bound hτ x₀ (slabError τ x₀ σ v) A
  refine ⟨M + (A + |σ|), fun h t hh ht hoff => ?_⟩
  have h1 := (dfun_sub_le hτ x₀ σ v h t hoff).trans (hM h t hh ht)
  have h2 := abs_sub_abs_le_abs_sub (dfun τ x₀ v h t) (h + σ)
  linarith [abs_add_le h σ]

lemma abs_le_max_of_mem_uIoc {a b h : ℝ} (hh : h ∈ uIoc a b) : |h| ≤ max |a| |b| := by
  rw [uIoc, mem_Ioc] at hh
  refine abs_le.2 ⟨?_, ?_⟩
  · have h5 : -max |a| |b| ≤ min a b :=
      le_min ((neg_le_neg (le_max_left _ _)).trans (neg_abs_le a))
        ((neg_le_neg (le_max_right _ _)).trans (neg_abs_le b))
    linarith [hh.1]
  · exact hh.2.trans (max_le_max (le_abs_self a) (le_abs_self b))

lemma abs_le_one_of_mem_uIoc {t : ℝ} (ht : t ∈ uIoc (0 : ℝ) 1) : |t| ≤ 1 := by
  rw [uIoc_of_le zero_le_one, mem_Ioc] at ht
  exact abs_le.2 ⟨by linarith [ht.1], ht.2⟩

lemma integrable_dfun {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (σ : ℝ) (v : Z2 → ℤ) (a b : ℝ) :
    Integrable (Function.uncurry (dfun τ x₀ v)) ((volume.restrict (uIoc a b)).prod (volume.restrict (Ioc 0 1))) := by
  obtain ⟨M, hM⟩ := dfun_bound hτ x₀ σ v (max |a| |b|)
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by
    rw [Measure.restrict_apply_univ, uIoc]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine Integrable.of_bound (measurable_dfun τ x₀ v).aestronglyMeasurable M ?_
  have off : ∀ᵐ q ∂((volume.restrict (uIoc a b)).prod (volume.restrict (Ioc (0 : ℝ) 1))),
      Off (pt τ x₀ q.1 q.2) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ae_restrict_of_ae (ae_off_pt hτ x₀)
  have mem : ∀ᵐ q ∂((volume.restrict (uIoc a b)).prod (volume.restrict (Ioc (0 : ℝ) 1))),
      q ∈ uIoc a b ×ˢ Ioc (0 : ℝ) 1 := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_uIoc.prod measurableSet_Ioc)
  filter_upwards [off, mem] with q h1 h2
  exact hM q.1 q.2 (abs_le_max_of_mem_uIoc h2.1)
    (abs_le_one_of_mem_uIoc (by rw [uIoc_of_le zero_le_one]; exact h2.2)) h1

/-- The increment of the integral of the interpolant over one period. -/
lemma Phi_sub {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (σ : ℝ) (v : Z2 → ℤ) (a b : ℝ) :
    IntervalIntegrable (dbar τ x₀ v) volume a b ∧ Phi τ x₀ v b - Phi τ x₀ v a = ∫ h in a..b, dbar τ x₀ v h := by
  have big := integrable_dfun hτ x₀ σ v a b
  have I01 : uIoc (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have db : dbar τ x₀ v = fun h => ∫ t in Ioc (0 : ℝ) 1, dfun τ x₀ v h t := by
    funext h; exact intervalIntegral.integral_of_le zero_le_one
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff, db]
    exact big.integral_prod_left
  have line : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 →
      IV v (pt τ x₀ b t) - IV v (pt τ x₀ a t) = ∫ h in a..b, dfun τ x₀ v h t := by
    obtain ⟨S, hS, hc⟩ := off_across hτ x₀
    obtain ⟨M, hM⟩ := dfun_bound hτ x₀ σ v (max |a| |b|)
    filter_upwards [hS.ae_notMem volume] with t ht ht1
    have cnt := hc t ht
    refine (MeasureTheory.integral_eq_of_hasDerivAt_off_countable (fun h => IV v (pt τ x₀ h t))
      (fun h => dfun τ x₀ v h t) cnt ?_ (fun h hh => hasDerivAt_IV_line τ x₀ v h t (not_not.1 hh.2)) ?_).symm
    · exact ((continuous_IV v).comp ((continuous_pt τ x₀).comp (Continuous.prodMk_left t))).continuousOn
    · refine (intervalIntegrable_const (c := M)).mono_fun' ((measurable_dfun τ x₀ v).comp
        measurable_prodMk_right).aestronglyMeasurable ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [cnt.ae_notMem volume] with h h1 h2
      exact hM h t (abs_le_max_of_mem_uIoc h2) (abs_le_one_of_mem_uIoc ht1) (not_not.1 h1)
  unfold Phi
  rw [← intervalIntegral.integral_sub (intervalIntegrable_IV τ x₀ v b) (intervalIntegrable_IV τ x₀ v a),
    intervalIntegral.integral_congr_ae line]
  have sw := intervalIntegral_integral_swap (μ := volume.restrict (Ioc (0 : ℝ) 1)) (a := a) (b := b)
    (f := dfun τ x₀ v) big
  rw [db, sw, intervalIntegral.integral_of_le zero_le_one]

/-! ### Cauchy–Schwarz between two heights -/

/-- The change of `mean - Q` between two heights, from the energy of one period. -/
lemma mean_sub_le {τ : Z2} (hτ : toC τ ≠ 0) (hN : 0 < τ 0 ^ 2 + τ 1 ^ 2) (x₀ : ℂ) {σ H K : ℝ} {v : Z2 → ℤ}
    (hH : 0 < H) (hK : 0 < K) (hper : ∀ x, v (x + τ) = v x)
    (hE : ∑ x ∈ window τ x₀ (H + 4), Mf (slabError τ x₀ σ v) x ^ 2 ≤ K * H * ‖toC τ‖)
    {a b : ℝ} (hab : a < b) (ha : -(H + 2) ≤ a) (hb : b ≤ H + 2) :
    |(Phi τ x₀ v b - quad σ b) - (Phi τ x₀ v a - quad σ a)| ≤ √((b - a) * (K * H)) := by
  have hp : 0 < ‖toC τ‖ := norm_pos_iff.2 hτ
  set f := slabError τ x₀ σ v with hf
  set g : ℝ × ℝ → ℝ := fun q => Mf f (cell (pt τ x₀ q.1 q.2)) with hg
  set R : Set (ℝ × ℝ) := Ioc a b ×ˢ Ioc (0 : ℝ) 1 with hR
  have mR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have volR : volume R = ENNReal.ofReal (b - a) := by
    rw [hR, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, mul_one]
  have : IsFiniteMeasure (volume.restrict R) := isFiniteMeasure_restrict.2 (by
    rw [volR]; exact ENNReal.ofReal_ne_top)
  have realR : (volume.restrict R).real univ = b - a := by
    rw [measureReal_restrict_apply_univ, Measure.real, volR, ENNReal.toReal_ofReal (by linarith)]
  -- the two functions are bounded on the rectangle
  have mg : Measurable g := (measurable_Mf f).comp (continuous_pt τ x₀).measurable
  have mem : ∀ᵐ q ∂(volume.restrict R), q ∈ R := ae_restrict_mem mR
  have inR : ∀ q ∈ R, |q.1| ≤ max |a| |b| ∧ |q.2| ≤ 1 := fun q hq =>
    ⟨abs_le_max_of_mem_uIoc (by rw [uIoc_of_le hab.le]; exact hq.1),
      abs_le_one_of_mem_uIoc (by rw [uIoc_of_le zero_le_one]; exact hq.2)⟩
  obtain ⟨M, hM⟩ := Mf_pt_bound hτ x₀ f (max |a| |b|)
  have gM : ∀ᵐ q ∂(volume.restrict R), ‖g q‖ ≤ M := by
    filter_upwards [mem] with q hq
    rw [Real.norm_of_nonneg (Mf_nonneg _ _)]
    exact hM q.1 q.2 (inR q hq).1 (inR q hq).2
  have ig : Integrable g (volume.restrict R) := Integrable.of_bound mg.aestronglyMeasurable M gM
  have ig2 : Integrable (fun q => g q ^ 2) (volume.restrict R) := by
    refine Integrable.of_bound (mg.pow_const 2).aestronglyMeasurable (M ^ 2) ?_
    filter_upwards [gM] with q hq
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hq 2
  -- the energy of the rectangle
  obtain ⟨iS, hS⟩ := integral_strip_le hτ hN x₀ (f := f) (Mf_periodic hper) ha hb
  have eg : (fun q : ℝ × ℝ => (strip τ x₀ a b).indicator (fun z => Mf f (cell z) ^ 2) (pt τ x₀ q.1 q.2)) =
      R.indicator fun q => g q ^ 2 := by
    funext q
    have e : pt τ x₀ q.1 q.2 ∈ strip τ x₀ a b ↔ q ∈ R := by
      simp only [strip, mem_setOf_eq, height_pt hτ, al_pt hτ, hR, mem_prod]
    by_cases hq : q ∈ R
    · rw [indicator_of_mem hq, indicator_of_mem (e.2 hq)]
    · rw [indicator_of_notMem hq, indicator_of_notMem (mt e.1 hq)]
  have E : ∫ q in R, g q ^ 2 ≤ K * H := by
    obtain ⟨i2, e2⟩ := integral_pt hτ x₀ iS
    have h1 : ∫ q in R, g q ^ 2 = ∫ h, ∫ t, (strip τ x₀ a b).indicator (fun z => Mf f (cell z) ^ 2) (pt τ x₀ h t) := by
      rw [← integral_indicator mR, ← eg, Measure.volume_eq_prod,
        integral_prod _ (by rwa [Measure.volume_eq_prod] at i2)]
    have h2 := hS.trans hE
    rw [e2, ← h1, mul_comm] at h2
    exact le_of_mul_le_mul_right h2 hp
  -- the derivative
  have big := integrable_dfun hτ x₀ σ v a b
  rw [uIoc_of_le hab.le, Measure.prod_restrict, ← Measure.volume_eq_prod, ← hR] at big
  have iq : Integrable (fun q : ℝ × ℝ => q.1 + σ) (volume.restrict R) := by
    refine Integrable.of_bound (by fun_prop) (max |a| |b| + |σ|) ?_
    filter_upwards [mem] with q hq
    exact (abs_add_le _ _).trans (add_le_add (inR q hq).1 le_rfl)
  have idiff : Integrable (fun q : ℝ × ℝ => dfun τ x₀ v q.1 q.2 - (q.1 + σ)) (volume.restrict R) := big.sub iq
  have eq : (Phi τ x₀ v b - quad σ b) - (Phi τ x₀ v a - quad σ a) =
      ∫ q in R, (dfun τ x₀ v q.1 q.2 - (q.1 + σ)) := by
    have i1 : IntegrableOn (fun q : ℝ × ℝ => dfun τ x₀ v q.1 q.2 - (q.1 + σ)) (Ioc a b ×ˢ Ioc (0 : ℝ) 1)
        (volume.prod volume) := by rw [← Measure.volume_eq_prod]; exact idiff
    rw [hR, Measure.volume_eq_prod, setIntegral_prod _ i1]
    obtain ⟨ib, eb⟩ := Phi_sub hτ x₀ σ v a b
    have eQ : quad σ b - quad σ a = ∫ h in a..b, (h + σ) := by
      rw [intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      unfold quad; ring
    have e1 : (Phi τ x₀ v b - quad σ b) - (Phi τ x₀ v a - quad σ a) = ∫ h in a..b, (dbar τ x₀ v h - (h + σ)) := by
      rw [intervalIntegral.integral_sub ib ((by fun_prop : Continuous fun h : ℝ => h + σ).intervalIntegrable _ _),
        ← eb, ← eQ]
      ring
    rw [e1, intervalIntegral.integral_of_le hab.le]
    refine integral_congr_ae ?_
    have sec : ∀ᵐ h ∂(volume.restrict (Ioc a b)),
        Integrable (fun t => dfun τ x₀ v h t) (volume.restrict (Ioc 0 1)) := by
      have := (integrable_dfun hτ x₀ σ v a b).prod_right_ae
      rwa [uIoc_of_le hab.le] at this
    filter_upwards [sec] with h hh
    have e2 : dbar τ x₀ v h = ∫ t in Ioc (0 : ℝ) 1, dfun τ x₀ v h t := intervalIntegral.integral_of_le zero_le_one
    rw [integral_sub hh (integrable_const _), ← e2, integral_const, measureReal_restrict_apply_univ,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
  have le1 : |(Phi τ x₀ v b - quad σ b) - (Phi τ x₀ v a - quad σ a)| ≤ ∫ q in R, g q := by
    rw [eq, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ig ?_
    filter_upwards [ae_restrict_of_ae (ae_off_pt hτ x₀)] with q hq
    exact dfun_sub_le hτ x₀ σ v q.1 q.2 hq
  -- Cauchy–Schwarz, from `g ≤ λ / 2 + g² / (2 λ)`
  set X : ℝ := (b - a) * (K * H) with hX
  have X0 : 0 < X := mul_pos (sub_pos.2 hab) (mul_pos hK hH)
  have r0 : 0 < √X := Real.sqrt_pos.2 X0
  set lam : ℝ := √X / (b - a) with hlam
  have l0 : 0 < lam := div_pos r0 (sub_pos.2 hab)
  have young : ∫ q in R, g q ≤ ∫ q in R, (lam / 2 + g q ^ 2 / (2 * lam)) := by
    refine integral_mono ig ((integrable_const _).add (ig2.div_const _)) fun q => ?_
    have h1 : lam / 2 + g q ^ 2 / (2 * lam) - g q = (g q - lam) ^ 2 / (2 * lam) := by
      field_simp
      ring
    have h2 : 0 ≤ (g q - lam) ^ 2 / (2 * lam) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  rw [integral_add (integrable_const _) (ig2.div_const _), integral_const, realR, integral_div, smul_eq_mul] at young
  have h3 : (∫ q in R, g q ^ 2) / (2 * lam) ≤ K * H / (2 * lam) := div_le_div_of_nonneg_right E (by linarith)
  have h4 : (b - a) * (lam / 2) + K * H / (2 * lam) = √X := by
    have hs : √X ^ 2 = X := Real.sq_sqrt X0.le
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    rw [hlam]
    field_simp
    rw [hs, hX]
    ring
  linarith

end SlabOuter

open SlabOuter in
/-- **The mean near the boundary.** -/
theorem SlabOuter_holds : SlabOuter := by
  obtain ⟨CE, CEpos, hCE⟩ := SlabEnergy_holds
  set K : ℝ := 20 * CE + 880 with hKdef
  have K0 : 0 < K := by positivity
  refine ⟨2 + √K, by positivity, fun τ hg x₀ σ H v hH hs h hh => ?_⟩
  have hsol := hs
  obtain ⟨hper, -, hout, -⟩ := hs
  have hτ : toC τ ≠ 0 := by
    intro c
    have h0 : τ 0 = 0 := by
      have := congrArg Complex.re c
      simpa [toC] using this
    have h1 : τ 1 = 0 := by
      have := congrArg Complex.im c
      simpa [toC] using this
    rw [h0, h1] at hg
    simp at hg
  have hp : 0 < ‖toC τ‖ := norm_pos_iff.2 hτ
  have hN : 0 < τ 0 ^ 2 + τ 1 ^ 2 := by
    have h1 := sq_norm_int τ
    have h2 : (0 : ℝ) < ((τ 0 ^ 2 + τ 1 ^ 2 : ℤ) : ℝ) := h1 ▸ pow_pos hp 2
    exact_mod_cast h2
  have hp1 : 1 ≤ ‖toC τ‖ := by
    have h1 : (1 : ℝ) ≤ ‖toC τ‖ ^ 2 := by
      rw [sq_norm_int]
      exact_mod_cast (show (1 : ℤ) ≤ τ 0 ^ 2 + τ 1 ^ 2 by omega)
    exact (one_le_sq_iff₀ (norm_nonneg _)).1 h1
  have hzd : zdNorm τ = ‖toC τ‖ := by
    rw [zdNorm, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two]
    congr 1
    simp [toC, sq]
  have E : ∑ x ∈ window τ x₀ (H + 4), Mf (slabError τ x₀ σ v) x ^ 2 ≤ K * H * ‖toC τ‖ := by
    refine sum_Mf_sq hg hτ hN hp1 x₀ hH hper fun S hS => ?_
    rw [← hzd]
    exact hCE τ hg x₀ σ H v hH hsol S hS
  have H0 : 0 < H := by linarith
  have outer : ∀ s : ℝ, H + 2 ≤ |s| → |Phi τ x₀ v s - quad σ s| ≤ 2 := fun s hs =>
    Phi_outer hτ x₀ σ H v hout s hs
  have main : |Phi τ x₀ v h - quad σ h| ≤ 2 + √((H + 2 - |h|) * (K * H)) := by
    have hh' := abs_le.1 hh
    rcases le_total 0 h with h0 | h0
    · have d := mean_sub_le hτ hN x₀ H0 K0 hper E (a := h) (b := H + 2) (by linarith [hh'.2]) (by linarith) le_rfl
      have o := outer (H + 2) (le_abs_self _)
      rw [abs_of_nonneg h0]
      have t := abs_sub_abs_le_abs_sub (Phi τ x₀ v h - quad σ h) (Phi τ x₀ v (H + 2) - quad σ (H + 2))
      rw [abs_sub_comm (Phi τ x₀ v h - quad σ h)] at t
      linarith
    · have d := mean_sub_le hτ hN x₀ H0 K0 hper E (a := -(H + 2)) (b := h) (by linarith [hh'.1]) le_rfl (by linarith)
      have o := outer (-(H + 2)) (by rw [abs_neg]; exact le_abs_self _)
      rw [abs_of_nonpos h0, sub_neg_eq_add]
      have t := abs_sub_abs_le_abs_sub (Phi τ x₀ v h - quad σ h) (Phi τ x₀ v (-(H + 2)) - quad σ (-(H + 2)))
      rw [show h - -(H + 2) = H + 2 + h by ring] at d
      linarith
  have e : slabMean τ x₀ σ v h = Phi τ x₀ v h - quad σ h := by
    unfold slabMean Phi
    rw [intervalIntegral.integral_sub (show IntervalIntegrable (fun t => interp (fun x => (v x : ℝ) / 4)
        (x₀ + h * normal τ + t * toC τ)) volume 0 1 from intervalIntegrable_IV τ x₀ v h) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
    rfl
  rw [e]
  have w : √((H + 2 - |h|) * (K * H)) ≤ √K * √((H + 3 - |h|) * H) := by
    rw [← Real.sqrt_mul K0.le]
    refine Real.sqrt_le_sqrt ?_
    have : 0 ≤ K * H := (mul_pos K0 H0).le
    nlinarith
  have s0 := Real.sqrt_nonneg ((H + 3 - |h|) * H)
  have k0 := Real.sqrt_nonneg K
  nlinarith

end AlignedRotor
