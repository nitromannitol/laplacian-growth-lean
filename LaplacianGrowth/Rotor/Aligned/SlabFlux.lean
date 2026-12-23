import LaplacianGrowth.Rotor.Aligned.SlabDefs
import LaplacianGrowth.Rotor.Aligned.SlabLocal
import LaplacianGrowth.Rotor.Aligned.SlabAverage
import LaplacianGrowth.Rotor.Aligned.SlabEnergy
import LaplacianGrowth.Rotor.Aligned.Interpolation
import LaplacianGrowth.Rotor.Aligned.TranslationTools
import LaplacianGrowth.Rotor.Aligned.SlabOuterDefs

/-!
# The linear part of the periodic solution is fixed by the flux

`SlabFlux_of` derives `SlabFlux` from the bound for the mean near the boundary (`SlabOuter`). It uses the local estimates
and the bound for the averaged error in the middle of the slab.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory

namespace SlabFlux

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

lemma pt_up_al {τ : Z2} (hτ : toC τ ≠ 0) (x₀ z : ℂ) : pt τ x₀ (up τ (z - x₀)) (al τ (z - x₀)) = z := by
  unfold pt
  linear_combination -(decomp hτ (z - x₀))

lemma pt_add {τ : Z2} (hτ : toC τ ≠ 0) (x₀ y : ℂ) (h t : ℝ) :
    pt τ x₀ h t + y = pt τ x₀ (h + up τ y) (t + al τ y) := by
  unfold pt
  push_cast
  linear_combination (decomp hτ y)

lemma pt_period (τ : Z2) (x₀ : ℂ) (h t : ℝ) : pt τ x₀ h (t + 1) = pt τ x₀ h t + toC τ := by
  unfold pt; push_cast; ring

lemma norm_pt_sub {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (h t : ℝ) : ‖pt τ x₀ h t - x₀‖ ≤ |h| + |t| * ‖toC τ‖ := by
  have e : pt τ x₀ h t - x₀ = h * normal τ + t * toC τ := by unfold pt; ring
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_normal hτ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one]

lemma continuous_pt (τ : Z2) (x₀ : ℂ) : Continuous fun q : ℝ × ℝ => pt τ x₀ q.1 q.2 := by
  unfold pt
  exact (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

/-! ### Periodicity -/

lemma vec_shift (τ : Z2) (a b : ℤ) : (![a + τ 0, b + τ 1] : Z2) = ![a, b] + τ := by
  ext i; fin_cases i <;> simp

lemma interp_shift (f : Z2 → ℝ) (τ : Z2) (z : ℂ) : interp f (z + toC τ) = interp (fun x => f (x + τ)) z := by
  have hr : (z + toC τ).re = z.re + (τ 0 : ℝ) := by simp [toC]
  have hi : (z + toC τ).im = z.im + (τ 1 : ℝ) := by simp [toC]
  unfold interp
  simp only [hr, hi, Int.floor_add_intCast, Int.fract_add_intCast]
  simp only [add_right_comm _ (τ 0) (1 : ℤ), add_right_comm _ (τ 1) (1 : ℤ), vec_shift]

lemma curStar_shift (u : Z2 → ℤ) (τ : Z2) (z : ℂ) : curStar u (z + toC τ) = curStar (fun x => u (x + τ)) z := by
  have hr : (z + toC τ).re + 1 / 2 = z.re + 1 / 2 + (τ 0 : ℝ) := by simp [toC]; ring
  have hi : (z + toC τ).im + 1 / 2 = z.im + 1 / 2 + (τ 1 : ℝ) := by simp [toC]; ring
  have hc : ∀ (i : Fin 2) (x : Z2), cur u i (x + τ) = cur (fun y => u (y + τ)) i x := fun i x => by
    simp only [cur, add_right_comm x τ]
  unfold curStar
  simp only [hr, hi, Int.floor_add_intCast, Int.fract_add_intCast, vec_shift, add_sub_right_comm _ τ, hc]

/-! ### Points off the lines of the lattice -/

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

/-! ### Continuity of the interpolant -/

lemma hat_floor (s : ℝ) : Interpolation.hat ⌊s⌋ s = 1 - Int.fract s := by
  unfold Interpolation.hat
  rw [← Int.fract, abs_of_nonneg (Int.fract_nonneg s), max_eq_right (by linarith [Int.fract_lt_one s])]

lemma hat_floor_add (s : ℝ) : Interpolation.hat (⌊s⌋ + 1 : ℤ) s = Int.fract s := by
  unfold Interpolation.hat
  have e : s - ((⌊s⌋ + 1 : ℤ) : ℝ) = Int.fract s - 1 := by rw [Int.fract]; push_cast; ring
  rw [e, abs_of_nonpos (by linarith [Int.fract_lt_one s]), max_eq_right (by linarith [Int.fract_nonneg s])]
  ring

lemma hat_far {n : ℤ} {s : ℝ} (h0 : n ≠ ⌊s⌋) (h1 : n ≠ ⌊s⌋ + 1) : Interpolation.hat n s = 0 := by
  unfold Interpolation.hat
  refine max_eq_left ?_
  have : (1 : ℝ) ≤ |s - n| := by
    rcases lt_or_gt_of_ne h0 with h | h
    · have h2 : (n : ℝ) + 1 ≤ ⌊s⌋ := by exact_mod_cast h
      rw [le_abs]; left; linarith [Int.floor_le s]
    · have h2 : (⌊s⌋ : ℝ) + 2 ≤ n := by
        have : ⌊s⌋ + 2 ≤ n := by omega
        exact_mod_cast this
      rw [le_abs]; right; linarith [Int.lt_floor_add_one s]
  linarith

/-- The four corners of the square of a point. -/
noncomputable def corners (z : ℂ) : Finset Z2 :=
  ({⌊z.re⌋, ⌊z.re⌋ + 1} ×ˢ {⌊z.im⌋, ⌊z.im⌋ + 1} : Finset (ℤ × ℤ)).image fun q => ![q.1, q.2]

lemma sum_corners (z : ℂ) (F : Z2 → ℝ) : ∑ x ∈ corners z, F x =
    F ![⌊z.re⌋, ⌊z.im⌋] + F ![⌊z.re⌋, ⌊z.im⌋ + 1] + (F ![⌊z.re⌋ + 1, ⌊z.im⌋] + F ![⌊z.re⌋ + 1, ⌊z.im⌋ + 1]) := by
  have hinj : Function.Injective fun q : ℤ × ℤ => (![q.1, q.2] : Z2) := fun a b h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1
  unfold corners
  rw [Finset.sum_image hinj.injOn, Finset.sum_product, Finset.sum_pair (by omega),
    Finset.sum_pair (by omega), Finset.sum_pair (by omega)]

lemma interp_eq_sum (f : Z2 → ℝ) (z : ℂ) (S : Finset Z2) (hS : corners z ⊆ S) :
    interp f z = ∑ x ∈ S, f x * (Interpolation.hat (x 0) z.re * Interpolation.hat (x 1) z.im) := by
  rw [← Finset.sum_subset hS, sum_corners]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hat_floor, hat_floor_add, interp]
    ring
  · intro x _ hx
    have h : ¬((x 0 = ⌊z.re⌋ ∨ x 0 = ⌊z.re⌋ + 1) ∧ (x 1 = ⌊z.im⌋ ∨ x 1 = ⌊z.im⌋ + 1)) := by
      intro h
      refine hx (Finset.mem_image.2 ⟨(x 0, x 1), Finset.mem_product.2 ?_, ?_⟩)
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using h
      · ext i; fin_cases i <;> rfl
    rcases not_and_or.1 h with h | h
    · rw [not_or] at h
      rw [hat_far h.1 h.2, zero_mul, mul_zero]
    · rw [not_or] at h
      rw [hat_far h.1 h.2, mul_zero, mul_zero]

lemma corner_near {z : ℂ} {x : Z2} (hx : x ∈ corners z) : |(x 0 : ℝ) - z.re| ≤ 1 ∧ |(x 1 : ℝ) - z.im| ≤ 1 := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
  rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton] at hq
  have key : ∀ (s : ℝ) (n : ℤ), n = ⌊s⌋ ∨ n = ⌊s⌋ + 1 → |(n : ℝ) - s| ≤ 1 := by
    intro s n hn
    have h1 := Int.floor_le s
    have h2 := Int.lt_floor_add_one s
    rcases hn with rfl | rfl <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
  exact ⟨key _ _ hq.1, key _ _ hq.2⟩

lemma corner_dist {z : ℂ} {x : Z2} (hx : x ∈ corners z) : ‖toC x - z‖ ≤ 2 := by
  have h := corner_near hx
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [toC, Complex.sub_re, Complex.sub_im]
  linarith [h.1, h.2]

lemma continuous_interp (f : Z2 → ℝ) : Continuous (interp f) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  set S := latBall z 4 with hS
  have h : (fun w => ∑ x ∈ S, f x * (Interpolation.hat (x 0) w.re * Interpolation.hat (x 1) w.im))
      =ᶠ[nhds z] interp f := by
    filter_upwards [Metric.ball_mem_nhds z one_pos] with w hw
    refine (interp_eq_sum f w S fun x hx => ?_).symm
    rw [hS, Interpolation.mem_latBall]
    rw [Metric.mem_ball, dist_eq_norm] at hw
    linarith [corner_dist hx, norm_sub_le_norm_sub_add_norm_sub (toC x) w z]
  refine ContinuousAt.congr ?_ h
  refine (continuous_finsetSum S fun x _ => continuous_const.mul ?_).continuousAt
  exact ((Interpolation.hat_continuous _).comp Complex.continuous_re).mul
    ((Interpolation.hat_continuous _).comp Complex.continuous_im)

/-! ### A smooth cutoff whose translates by integers add up to one -/

/-- The difference of a smooth step and its translate. -/
noncomputable def rho (t : ℝ) : ℝ := Real.smoothTransition t - Real.smoothTransition (t - 1)

lemma rho_contDiff : ContDiff ℝ (⊤ : ℕ∞) rho :=
  Real.smoothTransition.contDiff.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma rho_zero {t : ℝ} (ht : t ≤ 0 ∨ 2 ≤ t) : rho t = 0 := by
  unfold rho
  rcases ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith), sub_self]

lemma intervalIntegrable_of_bounded {w : ℝ → ℝ} (hm : Measurable w) {M : ℝ} (hb : ∀ t, |w t| ≤ M) (a b : ℝ) :
    IntervalIntegrable w volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  exact hb t

lemma integral_rho_mul {w : ℝ → ℝ} (hw : Function.Periodic w 1) (hm : Measurable w) {M : ℝ} (hb : ∀ t, |w t| ≤ M) :
    ∫ t, rho t * w t = ∫ t in (0 : ℝ)..1, w t := by
  have hs : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have iw := intervalIntegrable_of_bounded hm hb
  have i1 : ∀ a b, IntervalIntegrable (fun t => Real.smoothTransition t * w t) volume a b := fun a b =>
    (iw a b).continuousOn_mul hs.continuousOn
  have i2 : ∀ a b, IntervalIntegrable (fun t => Real.smoothTransition (t - 1) * w t) volume a b := fun a b =>
    (iw a b).continuousOn_mul (hs.comp (continuous_id.sub continuous_const)).continuousOn
  have h0 : ∫ t, rho t * w t = ∫ t in (0 : ℝ)..2, rho t * w t := by
    refine (intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_).symm
    have h : rho t ≠ 0 := fun h => ht (by simp only [h, zero_mul])
    exact ⟨lt_of_not_ge fun c => h (rho_zero (Or.inl c)), le_of_not_ge fun c => h (rho_zero (Or.inr c))⟩
  have h1 : ∫ t in (0 : ℝ)..2, Real.smoothTransition (t - 1) * w t =
      ∫ t in (-1 : ℝ)..1, Real.smoothTransition t * w t := by
    have h := intervalIntegral.integral_comp_sub_right (a := 0) (b := 2)
      (fun u => Real.smoothTransition u * w (u + 1)) (1 : ℝ)
    simp only [sub_add_cancel] at h
    rw [h]
    norm_num only
    exact intervalIntegral.integral_congr fun u _ => by rw [hw u]
  have h2 : ∫ t in (-1 : ℝ)..0, Real.smoothTransition t * w t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos ht.2, zero_mul]
  have h3 : ∫ t in (1 : ℝ)..2, Real.smoothTransition t * w t = ∫ t in (1 : ℝ)..2, w t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    rw [Real.smoothTransition.one_of_one_le ht.1, one_mul]
  have h4 : ∫ t in (1 : ℝ)..2, w t = ∫ t in (0 : ℝ)..1, w t := by
    have h := hw.intervalIntegral_add_eq 1 0
    norm_num only at h
    exact h
  have e : (fun t => rho t * w t) = fun t =>
      Real.smoothTransition t * w t - Real.smoothTransition (t - 1) * w t := by
    funext t; unfold rho; ring
  rw [h0, e, intervalIntegral.integral_sub (i1 0 2) (i2 0 2), h1,
    ← intervalIntegral.integral_add_adjacent_intervals (i1 0 1) (i1 1 2),
    ← intervalIntegral.integral_add_adjacent_intervals (i1 (-1) 0) (i1 0 1), h2, h3, h4]
  ring

lemma deriv_step_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition t = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · have e : Real.smoothTransition =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [e.deriv_eq, deriv_const]
  · have e : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
    rw [e.deriv_eq, deriv_const]

lemma integral_deriv_rho_mul {w : ℝ → ℝ} (hw : Function.Periodic w 1) (hm : Measurable w) {M : ℝ}
    (hb : ∀ t, |w t| ≤ M) : ∫ t, deriv rho t * w t = 0 := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  set d := deriv Real.smoothTransition with hd
  have hdc : Continuous d := hs.continuous_deriv le_rfl
  have hds : HasCompactSupport d := HasCompactSupport.intro isCompact_Icc fun t ht => deriv_step_zero ht
  have i1 : Integrable fun t => d t * w t :=
    (hdc.integrable_of_hasCompactSupport hds).mul_bdd (c := M) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  have i2 : Integrable fun t => d (t - 1) * w t := by
    have h := i1.comp_sub_right 1
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    have := hw (t - 1)
    rw [sub_add_cancel] at this
    dsimp only
    rw [this]
  have e : (fun t => deriv rho t * w t) = fun t => d t * w t - d (t - 1) * w t := by
    funext t
    have h1 : HasDerivAt Real.smoothTransition (d t) t := ((hs.differentiable one_ne_zero) t).hasDerivAt
    have h2 : HasDerivAt (fun s => Real.smoothTransition (s - 1)) (d (t - 1)) t := by
      have h := ((hs.differentiable one_ne_zero) (t - 1)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const 1)
      rw [mul_one] at h
      exact h
    have h : HasDerivAt rho (d t - d (t - 1)) t := h1.sub h2
    rw [h.deriv]
    ring
  have h3 : ∫ t, d (t - 1) * w t = ∫ t, d t * w t := by
    rw [← integral_sub_right_eq_self (fun t => d t * w t) (1 : ℝ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := hw (t - 1)
    rw [sub_add_cancel] at this
    dsimp only
    rw [this]
  rw [e, integral_sub i1 i2, h3, sub_self]

/-! ### Change of variables -/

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

/-! ### The field and the interpolant -/

/-- `c - j*`, which is `∇ I(u/4) - B`. -/
noncomputable def Wf (v : Z2 → ℤ) (z : ℂ) : ℂ := (⟨1 / 2, -1 / 2⟩ : ℂ) - curStar v z

/-- The interpolant of `u/4`. -/
noncomputable def IV (v : Z2 → ℤ) : ℂ → ℝ := interp fun x => (v x : ℝ) / 4

lemma Wf_eq (v : Z2 → ℤ) (z : ℂ) : gradC (IV v) z - errStar v z = Wf v z := by
  unfold errStar Wf IV; ring

lemma IV_add {τ : Z2} {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) (z : ℂ) : IV v (z + toC τ) = IV v z := by
  unfold IV
  rw [interp_shift]
  simp only [hper]

lemma Wf_add {τ : Z2} {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) (z : ℂ) : Wf v (z + toC τ) = Wf v z := by
  unfold Wf
  rw [curStar_shift]
  simp only [hper]

lemma gradC_IV_add {τ : Z2} {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) (z : ℂ) :
    gradC (IV v) (z + toC τ) = gradC (IV v) z := by
  have e : (fun w => IV v (w + toC τ)) = IV v := funext (IV_add hper)
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := IV v) (x := z) (toC τ)
  rw [e] at h
  unfold gradC
  rw [h]

lemma errStar_add {τ : Z2} {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) (z : ℂ) :
    errStar v (z + toC τ) = errStar v z := by
  have h1 : errStar v (z + toC τ) = gradC (IV v) (z + toC τ) - Wf v (z + toC τ) := by
    rw [← Wf_eq]; ring
  have h2 : errStar v z = gradC (IV v) z - Wf v z := by rw [← Wf_eq]; ring
  rw [h1, h2, gradC_IV_add hper, Wf_add hper]

lemma measurable_curStar (u : Z2 → ℤ) : Measurable (curStar u) := by
  have m1 : Measurable fun z : ℂ => z.re + 1 / 2 := Complex.measurable_re.add_const _
  have m2 : Measurable fun z : ℂ => z.im + 1 / 2 := Complex.measurable_im.add_const _
  have mx : Measurable fun z : ℂ => (![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] : Z2) := by
    refine measurable_pi_lambda _ fun i => ?_
    fin_cases i
    · exact m1.floor
    · exact m2.floor
  have mc : ∀ g : Z2 → ℝ, Measurable fun z : ℂ => g ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] := fun g =>
    (measurable_of_countable g).comp mx
  have mr : Measurable fun z : ℂ => (curStar u z).re :=
    ((measurable_const.sub m1.fract).mul (mc fun x => (cur u 0 (x - unitStep 0) : ℝ))).add
      (m1.fract.mul (mc fun x => (cur u 0 x : ℝ)))
  have mi : Measurable fun z : ℂ => (curStar u z).im :=
    ((measurable_const.sub m2.fract).mul (mc fun x => (cur u 1 (x - unitStep 1) : ℝ))).add
      (m2.fract.mul (mc fun x => (cur u 1 x : ℝ)))
  have e : curStar u = fun z => Complex.measurableEquivRealProd.symm ((curStar u z).re, (curStar u z).im) := by
    funext z; apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  rw [e]
  exact Complex.measurableEquivRealProd.symm.measurable.comp (mr.prodMk mi)

lemma measurable_Wf (v : Z2 → ℤ) : Measurable (Wf v) := measurable_const.sub (measurable_curStar v)

lemma measurable_gradC (f : ℂ → ℝ) : Measurable (gradC f) := by
  have e : gradC f = fun z => Complex.measurableEquivRealProd.symm (fderiv ℝ f z 1, fderiv ℝ f z Complex.I) := by
    funext z; apply Complex.ext <;> simp [gradC, Complex.measurableEquivRealProd]
  rw [e]
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    ((measurable_fderiv_apply_const ℝ f 1).prodMk (measurable_fderiv_apply_const ℝ f Complex.I))

lemma measurable_errStar (v : Z2 → ℤ) : Measurable (errStar v) := by
  have e : errStar v = fun z => gradC (IV v) z - Wf v z := by
    funext z; rw [← Wf_eq]; ring
  rw [e]
  exact (measurable_gradC _).sub (measurable_Wf v)

lemma curStar_bound (u : Z2 → ℤ) (x₀ : ℂ) (R : ℝ) : ∃ M : ℝ, ∀ z, ‖z - x₀‖ ≤ R → ‖curStar u z‖ ≤ M := by
  set S := latBall x₀ (R + 10) with hS
  set K : ℝ := ∑ x ∈ S, ∑ i, |(cur u i x : ℝ)| with hK
  refine ⟨K + K + K + K, fun z hz => ?_⟩
  set x : Z2 := ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] with hx
  have near : ∀ y : Z2, |(y 0 : ℝ) - z.re| ≤ 2 → |(y 1 : ℝ) - z.im| ≤ 2 → ∀ i, |(cur u i y : ℝ)| ≤ K := by
    intro y h0 h1 i
    have hy : y ∈ S := by
      rw [hS, Interpolation.mem_latBall]
      have h2 : ‖toC y - z‖ ≤ 4 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [toC, Complex.sub_re, Complex.sub_im]
        linarith
      linarith [norm_sub_le_norm_sub_add_norm_sub (toC y) z x₀]
    refine le_trans ?_ (Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun i _ => abs_nonneg (cur u i y : ℝ)) hy)
    exact Finset.single_le_sum (fun i _ => abs_nonneg (cur u i y : ℝ)) (Finset.mem_univ i)
  have f0 : |(⌊z.re + 1 / 2⌋ : ℝ) - z.re| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (z.re + 1 / 2), Int.lt_floor_add_one (z.re + 1 / 2)]
  have f1 : |(⌊z.im + 1 / 2⌋ : ℝ) - z.im| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (z.im + 1 / 2), Int.lt_floor_add_one (z.im + 1 / 2)]
  have x0 : x 0 = ⌊z.re + 1 / 2⌋ := rfl
  have x1 : x 1 = ⌊z.im + 1 / 2⌋ := rfl
  have a0 := near x (by rw [x0]; linarith) (by rw [x1]; linarith) 0
  have a1 := near x (by rw [x0]; linarith) (by rw [x1]; linarith) 1
  have b0 : |(cur u 0 (x - unitStep 0) : ℝ)| ≤ K := by
    refine near _ ?_ ?_ 0
    · have e : (x - unitStep 0) 0 = x 0 - 1 := by simp [unitStep]
      rw [e, x0]; push_cast
      rw [abs_le] at f0 ⊢; constructor <;> linarith [f0.1, f0.2]
    · have e : (x - unitStep 0) 1 = x 1 := by simp [unitStep]
      rw [e, x1]; linarith
  have b1 : |(cur u 1 (x - unitStep 1) : ℝ)| ≤ K := by
    refine near _ ?_ ?_ 1
    · have e : (x - unitStep 1) 0 = x 0 := by simp [unitStep]
      rw [e, x0]; linarith
    · have e : (x - unitStep 1) 1 = x 1 - 1 := by simp [unitStep]
      rw [e, x1]; push_cast
      rw [abs_le] at f1 ⊢; constructor <;> linarith [f1.1, f1.2]
  have conv : ∀ s a b : ℝ, 0 ≤ s → s ≤ 1 → |a| ≤ K → |b| ≤ K → |(1 - s) * a + s * b| ≤ K + K := by
    intro s a b hs0 hs1 ha hb
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]
      exact (mul_le_mul (by linarith : 1 - s ≤ 1) ha (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [abs_mul, abs_of_nonneg hs0]
      exact (mul_le_mul hs1 hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have r : |(curStar u z).re| ≤ K + K :=
    conv _ _ _ (Int.fract_nonneg _) (Int.fract_lt_one _).le b0 a0
  have i : |(curStar u z).im| ≤ K + K :=
    conv _ _ _ (Int.fract_nonneg _) (Int.fract_lt_one _).le b1 a1
  linarith

lemma Wf_bound {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) (A : ℝ) :
    ∃ M : ℝ, ∀ h t : ℝ, |h| ≤ A → ‖Wf v (pt τ x₀ h t)‖ ≤ M := by
  obtain ⟨M, hM⟩ := curStar_bound v x₀ (A + ‖toC τ‖)
  refine ⟨‖(⟨1 / 2, -1 / 2⟩ : ℂ)‖ + M, fun h t hh => ?_⟩
  have per : Function.Periodic (fun s => Wf v (pt τ x₀ h s)) 1 := fun s => by
    dsimp only
    rw [pt_period, Wf_add hper]
  have e : Wf v (pt τ x₀ h t) = Wf v (pt τ x₀ h (Int.fract t)) := by
    have h1 := per.sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at h1
    exact h1.symm
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl (hM _ ((norm_pt_sub hτ x₀ _ _).trans (add_le_add hh ?_))))
  rw [abs_of_nonneg (Int.fract_nonneg t)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le

/-! ### The weak equation in the height alone -/

/-- `e · (c - j*)` at height `h`, position `t`. -/
noncomputable def wf (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (h t : ℝ) : ℝ :=
  up τ (Wf v (pt τ x₀ h t))

/-- Its mean over one period. -/
noncomputable def wbar (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (h : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, wf τ x₀ v h t

lemma measurable_up (τ : Z2) : Measurable (up τ) :=
  Complex.measurable_re.comp (measurable_const.mul measurable_id)

lemma measurable_al (τ : Z2) : Measurable (al τ) :=
  (Complex.measurable_re.comp (measurable_const.mul measurable_id)).div_const _

lemma measurable_wf (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) : Measurable (Function.uncurry (wf τ x₀ v)) :=
  (measurable_up τ).comp ((measurable_Wf v).comp (continuous_pt τ x₀).measurable)

lemma measurable_wbar (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) : Measurable (wbar τ x₀ v) := by
  have h : wbar τ x₀ v = fun h => ∫ t in Ioc (0 : ℝ) 1, wf τ x₀ v h t := by
    funext h; exact intervalIntegral.integral_of_le zero_le_one
  rw [h]
  exact ((measurable_wf τ x₀ v).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 1))).measurable

/-- The first order du Bois-Reymond lemma. -/
lemma const_of_weak {d : ℝ → ℝ} {A : ℝ} (hA : 1 ≤ A) (hd : Integrable d)
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ Icc (-A) A → ∫ x, deriv g x * d x = 0) :
    ∃ c : ℝ, ∀ᵐ x, x ∈ Ioo (-A) A → d x = c := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set ψ₀ : ℝ → ℝ := b.normed volume with hψ₀
  have c0 : Continuous ψ₀ := b.continuous_normed
  have s0 : HasCompactSupport ψ₀ := b.hasCompactSupport_normed
  have t0 : tsupport ψ₀ = Metric.closedBall 0 (1 / 2) := b.tsupport_normed_eq
  have one : ∫ x, ψ₀ x = 1 := b.integral_normed
  have mul_int : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ → Integrable fun x => ψ x * d x := by
    intro ψ hψ hs
    obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hψ
    exact hd.bdd_mul (c := M) hψ.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  set c : ℝ := ∫ x, ψ₀ x * d x with hc
  refine ⟨c, ?_⟩
  have main := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := fun x => d x - c)
    (U := Ioo (-A) A) ((hd.locallyIntegrable.sub (locallyIntegrable_const c)).locallyIntegrableOn _) ?_
  · filter_upwards [main] with x hx hxU
    exact sub_eq_zero.1 (hx hxU)
  intro ψ hψ hs hsub
  have cψ : Continuous ψ := hψ.continuous
  have iψ : Integrable ψ := cψ.integrable_of_hasCompactSupport hs
  have i0 : Integrable ψ₀ := c0.integrable_of_hasCompactSupport s0
  set χ : ℝ → ℝ := fun x => ψ x - (∫ y, ψ y) * ψ₀ x with hχ
  have cχ : Continuous χ := cψ.sub (continuous_const.mul c0)
  have zero : ∫ x, χ x = 0 := by
    rw [hχ, integral_sub iψ (i0.const_mul _), integral_const_mul, one, mul_one, sub_self]
  -- a compact interval inside that carries `χ`
  set K := tsupport ψ ∪ Metric.closedBall (0 : ℝ) (1 / 2) with hK
  have Kc : IsCompact K := hs.union (isCompact_closedBall _ _)
  have Kne : K.Nonempty := ⟨0, Or.inr (Metric.mem_closedBall_self (by norm_num))⟩
  obtain ⟨m, hm, hmax⟩ := Kc.exists_isMaxOn Kne continuous_abs.continuousOn
  have mA : |m| < A := by
    rcases hm with hm | hm
    · have := hsub hm
      exact abs_lt.2 ⟨this.1, this.2⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
      linarith
  have χ0 : ∀ x, |m| < |x| → χ x = 0 := by
    intro x hx
    have hxK : x ∉ K := fun h => (hmax h).not_gt hx
    rw [hK, mem_union, not_or] at hxK
    have h2 : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport (by rw [t0]; exact hxK.2)
    rw [hχ]
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport hxK.1, h2, mul_zero, sub_zero]
  set g : ℝ → ℝ := fun x => ∫ y in (-A)..x, χ y with hg
  have dg : ∀ x, HasDerivAt g (χ x) x := fun x => (cχ.integral_hasStrictDerivAt (-A) x).hasDerivAt
  have dg' : deriv g = χ := funext fun x => (dg x).deriv
  have g1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.2 ⟨fun x => (dg x).differentiableAt, by rw [dg']; exact cχ⟩
  have m0 := abs_nonneg m
  have gs : Function.support g ⊆ Icc (-|m|) |m| := by
    intro x hx
    by_contra hcon
    rw [mem_Icc, not_and_or, not_le, not_le] at hcon
    refine hx ?_
    rcases hcon with hcon | hcon
    · have e : ∫ y in (-A)..x, χ y = ∫ y in (-A)..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun y hy => χ0 y ?_
        have hy2 : y ≤ -|m| := by
          rcases mem_uIcc.1 hy with h | h <;> linarith [h.1, h.2]
        rw [lt_abs]; right
        rcases mem_uIcc.1 hy with h | h
        · linarith [h.2]
        · linarith [h.2]
      simpa [hg] using e
    · have e : ∫ y in (-A)..x, χ y = ∫ y, χ y := by
        refine intervalIntegral.integral_eq_integral_of_support_subset fun y hy => ?_
        have h1 : |y| ≤ |m| := le_of_not_gt fun h => hy (χ0 y h)
        have h2 := abs_le.1 h1
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      simpa [hg, zero] using e
  have gt : tsupport g ⊆ Icc (-A) A :=
    (closure_minimal gs isClosed_Icc).trans (Icc_subset_Icc (by linarith) mA.le)
  have w := h g g1 gt
  rw [dg'] at w
  have e : (fun x => χ x * d x) = fun x => ψ x * d x - (∫ y, ψ y) * (ψ₀ x * d x) := by
    funext x; rw [hχ]; ring
  rw [e, integral_sub (mul_int ψ cψ hs) ((mul_int ψ₀ c0 s0).const_mul _), integral_const_mul, ← hc] at w
  have e2 : (fun x => ψ x • (d x - c)) = fun x => ψ x * d x - ψ x * c := by
    funext x; rw [smul_eq_mul]; ring
  rw [e2, integral_sub (mul_int ψ cψ hs) (iψ.mul_const c), integral_mul_const]
  exact w

/-- The test function: a function of the height times the periodic cutoff. -/
noncomputable def testfn (τ : Z2) (x₀ : ℂ) (g : ℝ → ℝ) (z : ℂ) : ℝ := g (up τ (z - x₀)) * rho (al τ (z - x₀))

noncomputable def upL (τ : Z2) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (normal τ)))

noncomputable def alL (τ : Z2) : ℂ →L[ℝ] ℝ :=
  (‖toC τ‖ ^ 2)⁻¹ • Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (toC τ)))

lemma upL_apply (τ : Z2) (y : ℂ) : upL τ y = up τ y := by simp [upL, up]

lemma alL_apply (τ : Z2) (y : ℂ) : alL τ y = al τ y := by
  simp only [alL, al, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', Complex.reCLM_apply, smul_eq_mul]
  ring

lemma testfn_eq (τ : Z2) (x₀ : ℂ) (g : ℝ → ℝ) :
    testfn τ x₀ g = fun z => g (upL τ (z - x₀)) * rho (alL τ (z - x₀)) := by
  funext z; simp only [testfn, upL_apply, alL_apply]

lemma rho_contDiff_one : ContDiff ℝ 1 rho := rho_contDiff.of_le (by exact_mod_cast le_top)

lemma testfn_contDiff (τ : Z2) (x₀ : ℂ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (testfn τ x₀ g) := by
  rw [testfn_eq]
  exact (hg.comp ((upL τ).contDiff.comp (contDiff_id.sub contDiff_const))).mul
    (rho_contDiff_one.comp ((alL τ).contDiff.comp (contDiff_id.sub contDiff_const)))

lemma fderiv_testfn (τ : Z2) (x₀ : ℂ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (z w : ℂ) :
    fderiv ℝ (testfn τ x₀ g) z w = deriv g (up τ (z - x₀)) * rho (al τ (z - x₀)) * up τ w +
      g (up τ (z - x₀)) * deriv rho (al τ (z - x₀)) * al τ w := by
  have a1 : HasFDerivAt (fun z => upL τ (z - x₀)) (upL τ) z :=
    (upL τ).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)
  have a2 : HasFDerivAt (fun z => alL τ (z - x₀)) (alL τ) z :=
    (alL τ).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)
  have b1 := ((hg.differentiable one_ne_zero) (upL τ (z - x₀))).hasDerivAt.comp_hasFDerivAt z a1
  have b2 := ((rho_contDiff_one.differentiable one_ne_zero) (alL τ (z - x₀))).hasDerivAt.comp_hasFDerivAt z a2
  have h : HasFDerivAt (fun z => g (upL τ (z - x₀)) * rho (alL τ (z - x₀)))
      (g (upL τ (z - x₀)) • (deriv rho (alL τ (z - x₀)) • alL τ) +
        rho (alL τ (z - x₀)) • (deriv g (upL τ (z - x₀)) • upL τ)) z := b1.mul b2
  rw [testfn_eq, h.fderiv]
  simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    upL_apply, alL_apply]
  ring

lemma tsupport_testfn {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {g : ℝ → ℝ} {A : ℝ} (hgs : tsupport g ⊆ Icc (-A) A) :
    tsupport (testfn τ x₀ g) ⊆ (fun q : ℝ × ℝ => pt τ x₀ q.1 q.2) '' (Icc (-A) A ×ˢ Icc (0 : ℝ) 2) := by
  refine closure_minimal (fun z hz => ?_)
    ((isCompact_Icc.prod isCompact_Icc).image (continuous_pt τ x₀)).isClosed
  have h1 : g (up τ (z - x₀)) ≠ 0 := fun h => hz (by simp only [testfn, h, zero_mul])
  have h2 : rho (al τ (z - x₀)) ≠ 0 := fun h => hz (by simp only [testfn, h, mul_zero])
  have m1 : up τ (z - x₀) ∈ Icc (-A) A := hgs (subset_tsupport _ h1)
  have m2 : al τ (z - x₀) ∈ Icc (0 : ℝ) 2 :=
    ⟨le_of_not_gt fun c => h2 (rho_zero (Or.inl c.le)), le_of_not_gt fun c => h2 (rho_zero (Or.inr c.le))⟩
  exact ⟨(up τ (z - x₀), al τ (z - x₀)), ⟨m1, m2⟩, pt_up_al hτ x₀ z⟩

lemma fderiv_apply_re_im (f : ℂ → ℝ) (y w : ℂ) :
    fderiv ℝ f y w = w.re * fderiv ℝ f y 1 + w.im * fderiv ℝ f y Complex.I := by
  have h : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma integrable_flux {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {A : ℝ} (hgs : tsupport g ⊆ Icc (-A) A) :
    Integrable fun y => fderiv ℝ (testfn τ x₀ g) y (Wf v y) := by
  set K : Set ℂ := (fun q : ℝ × ℝ => pt τ x₀ q.1 q.2) '' (Icc (-A) A ×ˢ Icc (0 : ℝ) 2) with hK
  have Kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (continuous_pt τ x₀)
  have φt : tsupport (testfn τ x₀ g) ⊆ K := tsupport_testfn hτ x₀ hgs
  have φ1 := testfn_contDiff τ x₀ hg
  have φc : HasCompactSupport (testfn τ x₀ g) := Kc.of_isClosed_subset (isClosed_tsupport _) φt
  obtain ⟨M, hM⟩ := Wf_bound hτ x₀ hper A
  have cd : Continuous (fderiv ℝ (testfn τ x₀ g)) := φ1.continuous_fderiv one_ne_zero
  obtain ⟨D, hD⟩ := (φc.fderiv ℝ).exists_bound_of_continuous cd
  have meas : Measurable fun y => fderiv ℝ (testfn τ x₀ g) y (Wf v y) := by
    rw [show (fun y => fderiv ℝ (testfn τ x₀ g) y (Wf v y)) = fun y =>
        (Wf v y).re * fderiv ℝ (testfn τ x₀ g) y 1 + (Wf v y).im * fderiv ℝ (testfn τ x₀ g) y Complex.I from
      funext fun y => fderiv_apply_re_im _ _ _]
    exact ((Complex.measurable_re.comp (measurable_Wf v)).mul (measurable_fderiv_apply_const ℝ _ 1)).add
      ((Complex.measurable_im.comp (measurable_Wf v)).mul (measurable_fderiv_apply_const ℝ _ Complex.I))
  have supp : Function.support (fun y => fderiv ℝ (testfn τ x₀ g) y (Wf v y)) ⊆ K := by
    intro y hy
    refine φt (support_fderiv_subset ℝ fun h => hy ?_)
    show (fderiv ℝ (testfn τ x₀ g) y) (Wf v y) = 0
    rw [h, FunLike.coe_zero, Pi.zero_apply]
  refine (integrableOn_iff_integrable_of_support_subset supp).1 ?_
  refine IntegrableOn.of_bound Kc.measure_lt_top meas.aestronglyMeasurable (D * M) ?_
  filter_upwards [ae_restrict_mem Kc.measurableSet] with y hy
  obtain ⟨⟨h, t⟩, ⟨hh, -⟩, rfl⟩ := hy
  have h1 := hM h t (abs_le.2 ⟨hh.1, hh.2⟩)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hD _) h1 (norm_nonneg _) ((norm_nonneg _).trans (hD x₀)))

/-- The two terms of the derivative of the test function, over the whole line. -/
lemma integral_cut_combo {w q : ℝ → ℝ} (pw : Function.Periodic w 1) (mw : Measurable w) {M : ℝ} (bw : ∀ t, |w t| ≤ M)
    (pq : Function.Periodic q 1) (mq : Measurable q) {N : ℝ} (bq : ∀ t, |q t| ≤ N) (a b : ℝ) :
    ∫ t, (a * (rho t * w t) + b * (deriv rho t * q t)) = a * ∫ t in (0 : ℝ)..1, w t := by
  have rhos : HasCompactSupport rho := HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 2))
    fun t ht => by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      exact rho_zero (ht.imp le_of_lt le_of_lt)
  have j1 : Integrable fun t => rho t * w t :=
    (rho_contDiff_one.continuous.integrable_of_hasCompactSupport rhos).mul_bdd (c := M) mw.aestronglyMeasurable
      (Filter.Eventually.of_forall bw)
  have j2 : Integrable fun t => deriv rho t * q t :=
    ((rho_contDiff_one.continuous_deriv le_rfl).integrable_of_hasCompactSupport rhos.deriv).mul_bdd
      (c := N) mq.aestronglyMeasurable (Filter.Eventually.of_forall bq)
  rw [integral_add (j1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul,
    integral_rho_mul pw mw bw, integral_deriv_rho_mul pq mq bq, mul_zero, add_zero]

lemma measurable_along {τ : Z2} (x₀ : ℂ) {f : ℂ → ℝ} (hf : Measurable f) (h : ℝ) :
    Measurable fun t => f (pt τ x₀ h t) :=
  hf.comp ((continuous_pt τ x₀).measurable.comp measurable_prodMk_left)

/-- One period of the flux through the test function. -/
lemma flux_line {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {A : ℝ} (hgs : tsupport g ⊆ Icc (-A) A) (h : ℝ) :
    ∫ t, fderiv ℝ (testfn τ x₀ g) (pt τ x₀ h t) (Wf v (pt τ x₀ h t)) = deriv g h * wbar τ x₀ v h := by
  have e : (fun t => fderiv ℝ (testfn τ x₀ g) (pt τ x₀ h t) (Wf v (pt τ x₀ h t))) = fun t =>
      deriv g h * (rho t * up τ (Wf v (pt τ x₀ h t))) + g h * (deriv rho t * al τ (Wf v (pt τ x₀ h t))) := by
    funext t
    rw [fderiv_testfn τ x₀ hg, up_pt hτ, al_pt hτ]
    ring
  rw [e]
  by_cases hh : |h| ≤ A
  swap
  · have out : h ∉ tsupport g := fun c => hh (abs_le.2 ⟨(hgs c).1, (hgs c).2⟩)
    have g0 : g h = 0 := image_eq_zero_of_notMem_tsupport out
    have d0 : deriv g h = 0 := image_eq_zero_of_notMem_tsupport fun c => out (tsupport_deriv_subset c)
    simp only [g0, d0, zero_mul, add_zero, integral_zero]
  have hp : 0 < ‖toC τ‖ := norm_pos_iff.2 hτ
  obtain ⟨M, hM⟩ := Wf_bound hτ x₀ hper A
  have per : ∀ t, Wf v (pt τ x₀ h (t + 1)) = Wf v (pt τ x₀ h t) := fun t => by
    rw [pt_period, Wf_add hper]
  refine integral_cut_combo (w := fun t => up τ (Wf v (pt τ x₀ h t))) (q := fun t => al τ (Wf v (pt τ x₀ h t)))
    (M := M) (N := ‖toC τ‖ * M / ‖toC τ‖ ^ 2) (fun t => ?_) ?_ (fun t => ?_) (fun t => ?_) ?_ (fun t => ?_)
    (deriv g h) (g h)
  · exact congrArg (up τ) (per t)
  · exact measurable_along x₀ ((measurable_up τ).comp (measurable_Wf v)) h
  · exact (abs_up_le hτ _).trans (hM h t hh)
  · exact congrArg (al τ) (per t)
  · exact measurable_along x₀ ((measurable_al τ).comp (measurable_Wf v)) h
  · have h1 : |(starRingEnd ℂ (toC τ) * Wf v (pt τ x₀ h t)).re| ≤ ‖toC τ‖ * M := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hM h t hh) hp.le
    unfold al
    rw [abs_div, abs_of_pos (pow_pos hp 2)]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)

/-- The weak equation tested on a function of the height. -/
lemma weak_pre {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (H : ℝ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x)
    (hin : ∀ x, |height (normal τ) x₀ (toC x)| < H → inflow v x = 1) {A : ℝ} (_hA0 : 0 ≤ A)
    (hA : A + ‖toC τ‖ + 6 ≤ H) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hgs : tsupport g ⊆ Icc (-A) A) :
    ∫ h, deriv g h * wbar τ x₀ v h = -∫ h, g h := by
  have hp : 0 < ‖toC τ‖ := norm_pos_iff.2 hτ
  have φt := tsupport_testfn hτ x₀ hgs
  have φ1 := testfn_contDiff τ x₀ hg
  have φc : HasCompactSupport (testfn τ x₀ g) :=
    ((isCompact_Icc.prod isCompact_Icc).image (continuous_pt τ x₀)).of_isClosed_subset (isClosed_tsupport _) φt
  set c : ℂ := pt τ x₀ 0 1 with hc
  have inside : tsupport (testfn τ x₀ g) ⊆ Metric.ball c (A + ‖toC τ‖ + 1) := by
    refine φt.trans ?_
    rintro _ ⟨⟨h, t⟩, ⟨hh, ht⟩, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    show ‖pt τ x₀ h t - c‖ < A + ‖toC τ‖ + 1
    have e : pt τ x₀ h t - c = pt τ x₀ h (t - 1) - x₀ := by rw [hc]; unfold pt; push_cast; ring
    rw [e]
    have h1 : |h| ≤ A := abs_le.2 ⟨hh.1, hh.2⟩
    have h2 : |t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h3 := mul_le_mul_of_nonneg_right h2 hp.le
    have h4 := norm_pt_sub hτ x₀ h (t - 1)
    linarith
  have flow : ∀ x : Z2, ‖toC x - c‖ ≤ A + ‖toC τ‖ + 1 + 4 → inflow v x = 1 := by
    intro x hx
    refine hin x ?_
    rw [height_eq_up]
    have e : toC x - x₀ = (toC x - c) + (c - x₀) := by ring
    have h0 : up τ (c - x₀) = 0 := by rw [hc, up_pt hτ]
    rw [e, up_add, h0, add_zero]
    linarith [abs_up_le hτ (toC x - c)]
  have eq := InterpWeakEquation_holds v c (A + ‖toC τ‖ + 1) flow (testfn τ x₀ g) φ1 φc inside
  have integrand : ∀ y, (starRingEnd ℂ (gradC (interp fun x => (v x : ℝ) / 4) y - errStar v y) *
      gradC (testfn τ x₀ g) y).re = fderiv ℝ (testfn τ x₀ g) y (Wf v y) := by
    intro y
    have e : gradC (interp fun x => (v x : ℝ) / 4) y - errStar v y = Wf v y := Wf_eq v y
    rw [e, fderiv_apply_re_im]
    simp only [gradC, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall integrand)] at eq
  have i1 := integrable_flux hτ x₀ hper hg hgs
  have iφ : Integrable (testfn τ x₀ g) := φ1.continuous.integrable_of_hasCompactSupport φc
  rw [(integral_pt hτ x₀ i1).2, (integral_pt hτ x₀ iφ).2] at eq
  have one : ∫ t, rho t = 1 := by
    have h := integral_rho_mul (w := fun _ => (1 : ℝ)) (fun _ => rfl) measurable_const (M := 1) (fun _ => by simp)
    simpa using h
  have rhs : ∀ h, ∫ t, testfn τ x₀ g (pt τ x₀ h t) = g h := by
    intro h
    have e : (fun t => testfn τ x₀ g (pt τ x₀ h t)) = fun t => g h * rho t := by
      funext t; simp only [testfn, up_pt hτ, al_pt hτ]
    rw [e, integral_const_mul, one, mul_one]
  simp only [flux_line hτ x₀ hper hg hgs, rhs] at eq
  exact mul_left_cancel₀ hp.ne' (by rw [eq]; ring)

lemma integral_deriv_mul_height (σ : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (gc : HasCompactSupport g) :
    ∫ h, deriv g h * (h + σ) = -∫ h, g h := by
  have dgc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun h : ℝ => h + σ) (u' := fun _ => (1 : ℝ))
    (v := g) (v' := deriv g) (fun x _ => (hasDerivAt_id x).add_const σ)
    (fun x _ => ((hg.differentiable one_ne_zero) x).hasDerivAt) ?_ ?_ ?_
  · simp only [one_mul] at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  · exact ((continuous_id.add continuous_const).mul dgc).integrable_of_hasCompactSupport (gc.deriv.mul_left)
  · exact (continuous_const.mul hg.continuous).integrable_of_hasCompactSupport gc.mul_left
  · exact ((continuous_id.add continuous_const).mul hg.continuous).integrable_of_hasCompactSupport gc.mul_left

lemma weak {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (σ H : ℝ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x)
    (hin : ∀ x, |height (normal τ) x₀ (toC x)| < H → inflow v x = 1) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : A + ‖toC τ‖ + 6 ≤ H) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hgs : tsupport g ⊆ Icc (-A) A) :
    ∫ h, deriv g h * (wbar τ x₀ v h - (h + σ)) = 0 := by
  have gc : HasCompactSupport g := HasCompactSupport.intro isCompact_Icc fun x hx =>
    image_eq_zero_of_notMem_tsupport fun c => hx (hgs c)
  have dgc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := Wf_bound hτ x₀ hper A
  have j1 : Integrable fun h => deriv g h * wbar τ x₀ v h := by
    have supp : Function.support (fun h => deriv g h * wbar τ x₀ v h) ⊆ Icc (-A) A := by
      intro x hx
      refine hgs (support_deriv_subset fun c => hx ?_)
      show deriv g x * wbar τ x₀ v x = 0
      rw [c, zero_mul]
    obtain ⟨D, hD⟩ := gc.deriv.exists_bound_of_continuous dgc
    refine (integrableOn_iff_integrable_of_support_subset supp).1 ?_
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
      (dgc.measurable.mul (measurable_wbar τ x₀ v)).aestronglyMeasurable (D * M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul]
    refine mul_le_mul (hD x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hD 0))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
      (f := fun t => wf τ x₀ v x t)
      (fun t _ => (abs_up_le hτ _).trans (hM x t (abs_le.2 ⟨hx.1, hx.2⟩)))
    rwa [sub_zero, abs_one, mul_one] at h
  have j2 : Integrable fun h => deriv g h * (h + σ) :=
    (dgc.mul (continuous_id.add continuous_const)).integrable_of_hasCompactSupport gc.deriv.mul_right
  simp only [mul_sub]
  rw [integral_sub j1 j2, weak_pre hτ x₀ H hper hin hA0 hA g hg hgs, integral_deriv_mul_height σ hg gc, sub_self]

/-- `e · (c - j*)` has mean `h + σ` plus a constant at almost every height. -/
lemma wbar_eq {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (σ H : ℝ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x)
    (hin : ∀ x, |height (normal τ) x₀ (toC x)| < H → inflow v x = 1) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : A + ‖toC τ‖ + 6 ≤ H) :
    ∃ lam : ℝ, ∀ᵐ h, h ∈ Ioo (-A) A → wbar τ x₀ v h - (h + σ) = lam := by
  obtain ⟨M, hM⟩ := Wf_bound hτ x₀ hper A
  set d : ℝ → ℝ := (Icc (-A) A).indicator fun h => wbar τ x₀ v h - (h + σ) with hd
  have di : Integrable d := by
    rw [hd, integrable_indicator_iff measurableSet_Icc]
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
      ((measurable_wbar τ x₀ v).sub (measurable_id.add_const σ)).aestronglyMeasurable (M + (A + |σ|)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
        (f := fun t => wf τ x₀ v x t)
        (fun t _ => (abs_up_le hτ _).trans (hM x t (abs_le.2 ⟨hx.1, hx.2⟩)))
      rwa [sub_zero, abs_one, mul_one] at h
    · exact (norm_add_le _ _).trans (add_le_add (abs_le.2 ⟨hx.1, hx.2⟩) le_rfl)
  obtain ⟨lam, hl⟩ := const_of_weak hA1 di fun g hg hgs => by
    have e : (fun x => deriv g x * d x) = fun x => deriv g x * (wbar τ x₀ v x - (x + σ)) := by
      funext x
      by_cases hx : x ∈ Icc (-A) A
      · rw [hd, indicator_of_mem hx]
      · have : deriv g x = 0 := image_eq_zero_of_notMem_tsupport fun c => hx (hgs (tsupport_deriv_subset c))
        rw [this, zero_mul, zero_mul]
    rw [e]
    exact weak hτ x₀ σ H hper hin (by linarith) hA g hg hgs
  refine ⟨lam, ?_⟩
  filter_upwards [hl] with x hx hxA
  have h := hx hxA
  rwa [hd, indicator_of_mem (Ioo_subset_Icc_self hxA)] at h

/-! ### The interpolant along the normal lines -/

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

lemma gradC_IV_bound (v : Z2 → ℤ) (x₀ : ℂ) (R : ℝ) :
    ∃ M : ℝ, ∀ z, Off z → ‖z - x₀‖ ≤ R → ‖gradC (IV v) z‖ ≤ M := by
  set f : Z2 → ℝ := fun y => (v y : ℝ) / 4 with hf
  set S := latBall x₀ (R + 10) with hS
  set K : ℝ := ∑ x ∈ S, ∑ i, |diff f i x| with hK
  refine ⟨K + K + K + K, fun z hz hzR => ?_⟩
  obtain ⟨hre, him⟩ := off_cell hz
  set x : Z2 := ![⌊z.re⌋, ⌊z.im⌋] with hx
  have x0 : x 0 = ⌊z.re⌋ := rfl
  have x1 : x 1 = ⌊z.im⌋ := rfl
  have near : ∀ y : Z2, |(y 0 : ℝ) - z.re| ≤ 2 → |(y 1 : ℝ) - z.im| ≤ 2 → ∀ i, |diff f i y| ≤ K := by
    intro y h0 h1 i
    have hy : y ∈ S := by
      rw [hS, Interpolation.mem_latBall]
      have h2 : ‖toC y - z‖ ≤ 4 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [toC, Complex.sub_re, Complex.sub_im]
        linarith
      linarith [norm_sub_le_norm_sub_add_norm_sub (toC y) z x₀]
    refine le_trans ?_ (Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun i _ => abs_nonneg (diff f i y)) hy)
    exact Finset.single_le_sum (fun i _ => abs_nonneg (diff f i y)) (Finset.mem_univ i)
  have f0 : |((x 0 : ℤ) : ℝ) - z.re| ≤ 1 := by
    rw [x0, abs_le]; constructor <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]
  have f1 : |((x 1 : ℤ) : ℝ) - z.im| ≤ 1 := by
    rw [x1, abs_le]; constructor <;> linarith [Int.floor_le z.im, Int.lt_floor_add_one z.im]
  have a0 := near x (by linarith) (by linarith) 0
  have a1 := near x (by linarith) (by linarith) 1
  have b0 : |diff f 0 (x + unitStep 1)| ≤ K := by
    refine near _ ?_ ?_ 0
    · have e : (x + unitStep 1) 0 = x 0 := by simp [unitStep]
      rw [e]; linarith
    · have e : (x + unitStep 1) 1 = x 1 + 1 := by simp [unitStep]
      rw [e]; push_cast
      rw [abs_le] at f1 ⊢; constructor <;> linarith [f1.1, f1.2]
  have b1 : |diff f 1 (x + unitStep 0)| ≤ K := by
    refine near _ ?_ ?_ 1
    · have e : (x + unitStep 0) 0 = x 0 + 1 := by simp [unitStep]
      rw [e]; push_cast
      rw [abs_le] at f0 ⊢; constructor <;> linarith [f0.1, f0.2]
    · have e : (x + unitStep 0) 1 = x 1 := by simp [unitStep]
      rw [e]; linarith
  have conv : ∀ s a b : ℝ, 0 ≤ s → s ≤ 1 → |a| ≤ K → |b| ≤ K → |(1 - s) * a + s * b| ≤ K + K := by
    intro s a b hs0 hs1 ha hb
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]
      exact (mul_le_mul (by linarith : 1 - s ≤ 1) ha (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [abs_mul, abs_of_nonneg hs0]
      exact (mul_le_mul hs1 hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have g := Interp.gradC_interp f x z (by rw [x0]; exact hre) (by rw [x1]; exact him)
  change ‖gradC (interp f) z‖ ≤ _
  rw [g]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have s0 : 0 ≤ z.re - x 0 ∧ z.re - x 0 ≤ 1 := by
    rw [x0]; constructor <;> linarith [hre.1, hre.2]
  have t0 : 0 ≤ z.im - x 1 ∧ z.im - x 1 ≤ 1 := by
    rw [x1]; constructor <;> linarith [him.1, him.2]
  have r := conv _ _ _ t0.1 t0.2 a0 b0
  have i := conv _ _ _ s0.1 s0.2 a1 b1
  dsimp only
  linarith

lemma off_add_tau (τ : Z2) (z : ℂ) (n : ℤ) : Off (z + n * toC τ) ↔ Off z := by
  have r : (z + n * toC τ).re = z.re + ((n * τ 0 : ℤ) : ℝ) := by
    simp [toC, Complex.mul_re]
  have i : (z + n * toC τ).im = z.im + ((n * τ 1 : ℤ) : ℝ) := by
    simp [toC, Complex.mul_im]
  unfold Off
  rw [r, i, Int.fract_add_intCast, Int.fract_add_intCast]

lemma dfun_bound {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) (A : ℝ) :
    ∃ M : ℝ, ∀ h t : ℝ, |h| ≤ A → Off (pt τ x₀ h t) → |dfun τ x₀ v h t| ≤ M := by
  obtain ⟨M, hM⟩ := gradC_IV_bound v x₀ (A + ‖toC τ‖)
  refine ⟨M, fun h t hh hoff => ?_⟩
  have per : Function.Periodic (fun s => gradC (IV v) (pt τ x₀ h s)) 1 := fun s => by
    dsimp only
    rw [pt_period, gradC_IV_add hper]
  have e : gradC (IV v) (pt τ x₀ h t) = gradC (IV v) (pt τ x₀ h (Int.fract t)) := by
    have h1 := per.sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at h1
    exact h1.symm
  have eo : pt τ x₀ h t = pt τ x₀ h (Int.fract t) + (⌊t⌋ : ℤ) * toC τ := by
    unfold pt Int.fract; push_cast; ring
  have off' : Off (pt τ x₀ h (Int.fract t)) := by
    rw [eo, off_add_tau] at hoff
    exact hoff
  unfold dfun
  rw [e]
  refine (abs_up_le hτ _).trans (hM _ off' ((norm_pt_sub hτ x₀ _ _).trans (add_le_add hh ?_)))
  rw [abs_of_nonneg (Int.fract_nonneg t)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le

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

lemma integrable_dfun {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) (a b : ℝ) :
    Integrable (Function.uncurry (dfun τ x₀ v)) ((volume.restrict (uIoc a b)).prod (volume.restrict (Ioc 0 1))) := by
  obtain ⟨M, hM⟩ := dfun_bound hτ x₀ hper (max |a| |b|)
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
  have h3 : |q.1| ≤ max |a| |b| := by
    have h4 := h2.1
    rw [uIoc, mem_Ioc] at h4
    refine abs_le.2 ⟨?_, ?_⟩
    · have h5 : -max |a| |b| ≤ min a b :=
        le_min ((neg_le_neg (le_max_left _ _)).trans (neg_abs_le a))
          ((neg_le_neg (le_max_right _ _)).trans (neg_abs_le b))
      linarith [h4.1]
    · exact h4.2.trans (max_le_max (le_abs_self a) (le_abs_self b))
  exact hM q.1 q.2 h3 h1

/-- The integral of the interpolant over one period at height `h`. -/
noncomputable def Phi (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (h : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, IV v (pt τ x₀ h t)

noncomputable def dbar (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (h : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, dfun τ x₀ v h t

lemma continuous_IV (v : Z2 → ℤ) : Continuous (IV v) := continuous_interp _

lemma intervalIntegrable_IV (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (h : ℝ) :
    IntervalIntegrable (fun t => IV v (pt τ x₀ h t)) volume 0 1 :=
  ((continuous_IV v).comp ((continuous_pt τ x₀).comp (Continuous.prodMk_right h))).intervalIntegrable _ _

lemma Phi_sub {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) (a b : ℝ) :
    IntervalIntegrable (dbar τ x₀ v) volume a b ∧ Phi τ x₀ v b - Phi τ x₀ v a = ∫ h in a..b, dbar τ x₀ v h := by
  have big := integrable_dfun hτ x₀ hper a b
  have I01 : uIoc (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have db : dbar τ x₀ v = fun h => ∫ t in Ioc (0 : ℝ) 1, dfun τ x₀ v h t := by
    funext h; exact intervalIntegral.integral_of_le zero_le_one
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff, db]
    exact big.integral_prod_left
  have line : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 →
      IV v (pt τ x₀ b t) - IV v (pt τ x₀ a t) = ∫ h in a..b, dfun τ x₀ v h t := by
    obtain ⟨S, hS, hc⟩ := off_across hτ x₀
    obtain ⟨M, hM⟩ := dfun_bound hτ x₀ hper (max |a| |b|)
    filter_upwards [hS.ae_notMem volume] with t ht _
    have cnt := hc t ht
    refine (MeasureTheory.integral_eq_of_hasDerivAt_off_countable (fun h => IV v (pt τ x₀ h t))
      (fun h => dfun τ x₀ v h t) cnt ?_ (fun h hh => hasDerivAt_IV_line τ x₀ v h t (not_not.1 hh.2)) ?_).symm
    · exact ((continuous_IV v).comp ((continuous_pt τ x₀).comp (Continuous.prodMk_left t))).continuousOn
    · refine (intervalIntegrable_const (c := M)).mono_fun' ((measurable_dfun τ x₀ v).comp
        measurable_prodMk_right).aestronglyMeasurable ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [cnt.ae_notMem volume] with h h1 h2
      refine hM h t ?_ (not_not.1 h1)
      rw [uIoc, mem_Ioc] at h2
      refine abs_le.2 ⟨?_, ?_⟩
      · have h5 : -max |a| |b| ≤ min a b :=
          le_min ((neg_le_neg (le_max_left _ _)).trans (neg_abs_le a))
            ((neg_le_neg (le_max_right _ _)).trans (neg_abs_le b))
        linarith [h2.1]
      · exact h2.2.trans (max_le_max (le_abs_self a) (le_abs_self b))
  unfold Phi
  rw [← intervalIntegral.integral_sub (intervalIntegrable_IV τ x₀ v b) (intervalIntegrable_IV τ x₀ v a),
    intervalIntegral.integral_congr_ae line]
  have sw := intervalIntegral_integral_swap (μ := volume.restrict (Ioc (0 : ℝ) 1)) (a := a) (b := b)
    (f := dfun τ x₀ v) big
  rw [db, sw, intervalIntegral.integral_of_le zero_le_one]

/-! ### Averages of the error field (26) -/

/-- `e · B`, cut at `±C`. -/
noncomputable def beta (τ : Z2) (v : Z2 → ℤ) (C : ℝ) (z : ℂ) : ℝ := max (-C) (min C (up τ (errStar v z)))

noncomputable def bbar (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (C h : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, beta τ v C (pt τ x₀ h t)

lemma measurable_beta (τ : Z2) (v : Z2 → ℤ) (C : ℝ) : Measurable (beta τ v C) :=
  measurable_const.max (measurable_const.min ((measurable_up τ).comp (measurable_errStar v)))

lemma abs_beta_le (τ : Z2) (v : Z2 → ℤ) {C : ℝ} (hC : 0 ≤ C) (z : ℂ) : |beta τ v C z| ≤ C :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma beta_eq (τ : Z2) (v : Z2 → ℤ) {C : ℝ} {z : ℂ} (h : |up τ (errStar v z)| ≤ C) :
    beta τ v C z = up τ (errStar v z) := by
  have h' := abs_le.1 h
  unfold beta
  rw [min_eq_right h'.2, max_eq_right h'.1]

lemma beta_add {τ : Z2} {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) (C : ℝ) (z : ℂ) :
    beta τ v C (z + toC τ) = beta τ v C z := by
  unfold beta
  rw [errStar_add hper]

lemma abs_bbar_le (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) {C : ℝ} (hC : 0 ≤ C) (h : ℝ) : |bbar τ x₀ v C h| ≤ C := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C)
    (f := fun t => beta τ v C (pt τ x₀ h t)) (fun t _ => abs_beta_le τ v hC _)
  rwa [sub_zero, abs_one, mul_one] at this

lemma measurable_bbar (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) (C : ℝ) : Measurable (bbar τ x₀ v C) := by
  have h : bbar τ x₀ v C = fun h => ∫ t in Ioc (0 : ℝ) 1, beta τ v C (pt τ x₀ h t) := by
    funext h; exact intervalIntegral.integral_of_le zero_le_one
  rw [h]
  have m : Measurable (Function.uncurry fun h t => beta τ v C (pt τ x₀ h t)) :=
    (measurable_beta τ v C).comp (continuous_pt τ x₀).measurable
  exact (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 1))).measurable

lemma intervalIntegrable_bbar (τ : Z2) (x₀ : ℂ) (v : Z2 → ℤ) {C : ℝ} (hC : 0 ≤ C) (a b : ℝ) :
    IntervalIntegrable (bbar τ x₀ v C) volume a b :=
  intervalIntegrable_of_bounded (measurable_bbar τ x₀ v C) (abs_bbar_le τ x₀ v hC) a b

/-- At almost every height, `e · ∇I = e · (c - j*) + e · B`. -/
lemma dbar_eq {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) {C A : ℝ}
    (hC : 0 ≤ C) (hB : ∀ z, Off z → |height (normal τ) x₀ z| ≤ A → ‖errStar v z‖ ≤ C) :
    ∀ᵐ h, |h| ≤ A → dbar τ x₀ v h = wbar τ x₀ v h + bbar τ x₀ v C h := by
  obtain ⟨S, hS, hc⟩ := off_along hτ x₀
  obtain ⟨M, hM⟩ := Wf_bound hτ x₀ hper A
  filter_upwards [hS.ae_notMem volume] with h hh hA
  have i1 : IntervalIntegrable (fun t => wf τ x₀ v h t) volume 0 1 :=
    intervalIntegrable_of_bounded ((measurable_wf τ x₀ v).comp measurable_prodMk_left) (M := M)
      (fun t => (abs_up_le hτ _).trans (hM h t hA)) _ _
  have i2 : IntervalIntegrable (fun t => beta τ v C (pt τ x₀ h t)) volume 0 1 :=
    intervalIntegrable_of_bounded (measurable_along x₀ (measurable_beta τ v C) h)
      (fun t => abs_beta_le τ v hC _) _ _
  unfold dbar wbar bbar
  rw [← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(hc h hh).ae_notMem volume] with t ht _
  have off : Off (pt τ x₀ h t) := not_not.1 ht
  have b := hB _ off (by rw [height_pt hτ]; exact hA)
  rw [beta_eq τ v ((abs_up_le hτ _).trans b)]
  unfold dfun wf
  rw [← up_add, ← Wf_eq]
  congr 1
  ring

/-- **The flux identity.** Heights within `a` of the middle line. -/
lemma flux {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (σ : ℝ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) {C A a lam : ℝ}
    (hC : 0 ≤ C) (hB : ∀ z, Off z → |height (normal τ) x₀ z| ≤ A → ‖errStar v z‖ ≤ C)
    (hl : ∀ᵐ h, h ∈ Ioo (-A) A → wbar τ x₀ v h - (h + σ) = lam) (ha : a < A) {h1 h2 : ℝ} (k1 : |h1| ≤ a)
    (k2 : |h2| ≤ a) :
    (Phi τ x₀ v h2 - quad σ h2) - (Phi τ x₀ v h1 - quad σ h1) =
      lam * (h2 - h1) + ∫ h in h1..h2, bbar τ x₀ v C h := by
  obtain ⟨id, eq⟩ := Phi_sub hτ x₀ hper h1 h2
  have q : quad σ h2 - quad σ h1 = ∫ h in h1..h2, (h + σ) := by
    rw [intervalIntegral.integral_add (f := fun h => h) intervalIntegral.intervalIntegrable_id
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    unfold quad; ring
  have key : ∫ h in h1..h2, dbar τ x₀ v h = ∫ h in h1..h2, (h + σ + lam + bbar τ x₀ v C h) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hl, dbar_eq hτ x₀ hper hC hB] with h e1 e2 hmem
    have hh : |h| ≤ a := by
      rw [uIoc, mem_Ioc] at hmem
      rw [abs_le] at k1 k2 ⊢
      exact ⟨(le_min k1.1 k2.1).trans hmem.1.le, hmem.2.trans (max_le k1.2 k2.2)⟩
    have hA : |h| < A := hh.trans_lt ha
    rw [e2 hA.le, ← e1 ⟨(abs_lt.1 hA).1, (abs_lt.1 hA).2⟩]
    ring
  have i0 : IntervalIntegrable (fun h : ℝ => h + σ) volume h1 h2 :=
    (continuous_id.add continuous_const).intervalIntegrable _ _
  have ib := intervalIntegrable_bbar τ x₀ v hC h1 h2
  have split : ∫ h in h1..h2, (h + σ + lam + bbar τ x₀ v C h) =
      (∫ h in h1..h2, (h + σ)) + lam * (h2 - h1) + ∫ h in h1..h2, bbar τ x₀ v C h := by
    rw [intervalIntegral.integral_add (i0.add intervalIntegrable_const) ib,
      intervalIntegral.integral_add i0 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm (h2 - h1)]
  linarith

/-- The average of `e · B` over a disk of radius `T` is what `SlabAverage` bounds. -/
lemma mean_beta {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) (v : Z2 → ℤ) {C A a E T : ℝ} (_hC : 0 ≤ C) (hT : 0 < T)
    (hB : ∀ z, Off z → |height (normal τ) x₀ z| ≤ A → ‖errStar v z‖ ≤ C) (hTA : a + T ≤ A)
    (hav : ∀ z, |height (normal τ) x₀ z| ≤ a → ‖∫ y, psiT T (y - z) • errStar v y‖ ≤ E)
    {h t : ℝ} (hh : |h| ≤ a) : |∫ y, psiT T y * beta τ v C (pt τ x₀ h t + y)| ≤ E := by
  set z := pt τ x₀ h t with hz
  have hzh : |height (normal τ) x₀ z| ≤ a := by rw [hz, height_pt hτ]; exact hh
  have pos : ∀ y, 0 ≤ psiT T y := by
    obtain ⟨_, _, h⟩ := Translation.psiT_facts
    exact (h T hT).1
  have ip : Integrable fun y => psiT T y := by
    simpa using Interpolation.psiT_integrable hT 0
  have offz : ∀ᵐ y : ℂ, Off (z + y) :=
    (measurePreserving_add_left volume z).quasiMeasurePreserving.ae Interpolation.ae_off_grid
  have good : ∀ᵐ y : ℂ, psiT T y ≠ 0 → Off (z + y) ∧ ‖errStar v (z + y)‖ ≤ C := by
    filter_upwards [offz] with y hy h0
    refine ⟨hy, hB _ hy ?_⟩
    have hyT : ‖y‖ ≤ T := le_of_not_gt fun c => h0 (Interpolation.psiT_eq_zero hT c)
    have e : height (normal τ) x₀ (z + y) = height (normal τ) x₀ z + up τ y := by
      rw [height_eq_up, height_eq_up, show z + y - x₀ = (z - x₀) + y by ring, up_add]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith [(abs_up_le hτ y).trans hyT]
  have iv : Integrable fun y => psiT T y • errStar v (z + y) := by
    refine Integrable.mono' (ip.mul_const C) (ip.aestronglyMeasurable.smul
      ((measurable_errStar v).comp (measurable_const_add z)).aestronglyMeasurable) ?_
    filter_upwards [good] with y hy
    rw [norm_smul, Real.norm_of_nonneg (pos y)]
    by_cases h0 : psiT T y = 0
    · rw [h0, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (hy h0).2 (pos y)
  have shift : ∫ y, psiT T (y - z) • errStar v y = ∫ y, psiT T y • errStar v (z + y) := by
    rw [← integral_add_left_eq_self (fun y => psiT T (y - z) • errStar v y) z]
    simp only [add_sub_cancel_left]
  have e : ∫ y, psiT T y * beta τ v C (z + y) = upL τ (∫ y, psiT T y • errStar v (z + y)) := by
    rw [← (upL τ).integral_comp_comm iv]
    refine integral_congr_ae ?_
    filter_upwards [good] with y hy
    rw [upL_apply]
    have s : up τ (psiT T y • errStar v (z + y)) = psiT T y * up τ (errStar v (z + y)) := by
      rw [← upL_apply, map_smul, smul_eq_mul, upL_apply]
    rw [s]
    by_cases h0 : psiT T y = 0
    · rw [h0, zero_mul, zero_mul]
    rw [beta_eq τ v ((abs_up_le hτ _).trans (hy h0).2)]
  rw [e, upL_apply]
  refine (abs_up_le hτ _).trans ?_
  rw [← shift]
  exact hav z hzh

/-- Moving the average to the line: it becomes an average of `bbar` over nearby heights. -/
lemma mean_bbar {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x) {C T : ℝ}
    (hC : 0 ≤ C) (hT : 0 < T) (h : ℝ) :
    Integrable (fun y => psiT T y * bbar τ x₀ v C (h + up τ y)) ∧
      ∫ t in (0 : ℝ)..1, (∫ y, psiT T y * beta τ v C (pt τ x₀ h t + y)) =
        ∫ y, psiT T y * bbar τ x₀ v C (h + up τ y) := by
  have ip : Integrable fun y => psiT T y := by
    simpa using Interpolation.psiT_integrable hT 0
  have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ, uIoc]; exact measure_Ioc_lt_top⟩
  have big : Integrable (Function.uncurry fun (t : ℝ) (y : ℂ) => psiT T y * beta τ v C (pt τ x₀ h t + y))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) := by
    have m : Measurable fun q : ℝ × ℂ => pt τ x₀ h q.1 + q.2 := by
      have c : Continuous fun q : ℝ × ℂ => pt τ x₀ h q.1 + q.2 := by
        unfold pt; fun_prop
      exact c.measurable
    refine Integrable.mono' ((integrable_const (μ := volume.restrict (uIoc (0 : ℝ) 1)) (1 : ℝ)).mul_prod
      (ip.norm.mul_const C)) (((Interpolation.psiT_continuous T).measurable.comp measurable_snd).mul
      ((measurable_beta τ v C).comp m)).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry]
    rw [one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_beta_le τ v hC _) (norm_nonneg _)
  have inner : ∀ y, ∫ t in (0 : ℝ)..1, psiT T y * beta τ v C (pt τ x₀ h t + y) =
      psiT T y * bbar τ x₀ v C (h + up τ y) := by
    intro y
    rw [intervalIntegral.integral_const_mul]
    congr 1
    simp only [pt_add hτ]
    rw [intervalIntegral.integral_comp_add_right (fun s => beta τ v C (pt τ x₀ (h + up τ y) s))]
    have per : Function.Periodic (fun s => beta τ v C (pt τ x₀ (h + up τ y) s)) 1 := fun s => by
      dsimp only
      rw [pt_period, beta_add hper]
    have := per.intervalIntegral_add_eq (al τ y) 0
    rw [zero_add (al τ y), add_comm 1 (al τ y), this, zero_add]
    rfl
  have sw := intervalIntegral_integral_swap (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun (t : ℝ) (y : ℂ) => psiT T y * beta τ v C (pt τ x₀ h t + y)) big
  refine ⟨?_, ?_⟩
  · have h1 := big.integral_prod_right
    refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.uncurry]
    rw [uIoc_of_le (zero_le_one' ℝ), ← intervalIntegral.integral_of_le zero_le_one]
    exact inner y
  · rw [sw]
    simp only [inner]

lemma shift_error {f : ℝ → ℝ} {C : ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) (hb : ∀ x, |f x| ≤ C)
    (b1 b2 u : ℝ) : |(∫ x in b1..b2, f (x + u)) - ∫ x in b1..b2, f x| ≤ 2 * C * |u| := by
  rw [intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm (hf _ _) (hf _ _) (hf _ _)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b2) (b := b2 + u) (C := C) (f := f)
    (fun x _ => hb x)
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b1) (b := b1 + u) (C := C) (f := f)
    (fun x _ => hb x)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h1 h2
  rw [intervalIntegral.integral_symm b2 (b2 + u), intervalIntegral.integral_symm b1 (b1 + u)]
  have h3 := abs_sub (∫ x in b2..b2 + u, f x) (∫ x in b1..b1 + u, f x)
  have e : ∀ p q : ℝ, |-q - -p| = |p - q| := fun p q => by rw [neg_sub_neg]
  have h4 : |(∫ x in b1 + u..b1, f x) - ∫ x in b2 + u..b2, f x| ≤ 2 * C * |u| := by
    rw [intervalIntegral.integral_symm b1 (b1 + u), intervalIntegral.integral_symm b2 (b2 + u), e]
    linarith
  rwa [intervalIntegral.integral_symm b1 (b1 + u), intervalIntegral.integral_symm b2 (b2 + u)] at h4

/-- **Estimate (26).** -/
lemma bbar_integral_le {τ : Z2} (hτ : toC τ ≠ 0) (x₀ : ℂ) {v : Z2 → ℤ} (hper : ∀ x, v (x + τ) = v x)
    {C A a E T : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    (hB : ∀ z, Off z → |height (normal τ) x₀ z| ≤ A → ‖errStar v z‖ ≤ C) (hTA : a + T ≤ A)
    (hav : ∀ z, |height (normal τ) x₀ z| ≤ a → ‖∫ y, psiT T (y - z) • errStar v y‖ ≤ E)
    {b1 b2 : ℝ} (k1 : -a ≤ b1) (k12 : b1 ≤ b2) (k2 : b2 ≤ a) :
    |∫ h in b1..b2, bbar τ x₀ v C h| ≤ E * (b2 - b1) + 2 * C * T := by
  have ip : Integrable fun y => psiT T y := by
    simpa using Interpolation.psiT_integrable hT 0
  have one : ∫ y, psiT T y = 1 := by
    simpa using Interpolation.integral_psiT hT 0
  have pos : ∀ y, 0 ≤ psiT T y := by
    obtain ⟨_, _, h⟩ := Translation.psiT_facts
    exact (h T hT).1
  set I := ∫ h in b1..b2, bbar τ x₀ v C h with hI
  have rho_le : ∀ h ∈ uIoc b1 b2, ‖∫ y, psiT T y * bbar τ x₀ v C (h + up τ y)‖ ≤ E := by
    intro h hh
    rw [uIoc_of_le k12] at hh
    have hha : |h| ≤ a := abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rw [← (mean_bbar hτ x₀ hper hC hT h).2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := E)
      (f := fun t => ∫ y, psiT T y * beta τ v C (pt τ x₀ h t + y))
      (fun t _ => mean_beta hτ x₀ v hC hT hB hTA hav hha)
    rwa [sub_zero, abs_one, mul_one] at this
  have J := intervalIntegral.norm_integral_le_of_norm_le_const rho_le
  rw [abs_of_nonneg (sub_nonneg.2 k12)] at J
  have : IsFiniteMeasure (volume.restrict (uIoc b1 b2)) := ⟨by
    rw [Measure.restrict_apply_univ, uIoc]; exact measure_Ioc_lt_top⟩
  have big : Integrable (Function.uncurry fun (h : ℝ) (y : ℂ) => psiT T y * bbar τ x₀ v C (h + up τ y))
      ((volume.restrict (uIoc b1 b2)).prod volume) := by
    have m : Measurable fun q : ℝ × ℂ => q.1 + up τ q.2 :=
      measurable_fst.add ((measurable_up τ).comp measurable_snd)
    refine Integrable.mono' ((integrable_const (μ := volume.restrict (uIoc b1 b2)) (1 : ℝ)).mul_prod
      (ip.norm.mul_const C)) (((Interpolation.psiT_continuous T).measurable.comp measurable_snd).mul
      ((measurable_bbar τ x₀ v C).comp m)).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry]
    rw [one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_bbar_le τ x₀ v hC _) (norm_nonneg _)
  have sw := intervalIntegral_integral_swap (μ := volume) (a := b1) (b := b2)
    (f := fun (h : ℝ) (y : ℂ) => psiT T y * bbar τ x₀ v C (h + up τ y)) big
  rw [sw] at J
  simp only [intervalIntegral.integral_const_mul] at J
  have iJ : Integrable fun y => psiT T y * ∫ h in b1..b2, bbar τ x₀ v C (h + up τ y) := by
    refine big.integral_prod_right.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.uncurry]
    rw [uIoc_of_le k12, ← intervalIntegral.integral_of_le k12, intervalIntegral.integral_const_mul]
  have diff_le : ‖(∫ y, psiT T y * ∫ h in b1..b2, bbar τ x₀ v C (h + up τ y)) - I‖ ≤ 2 * C * T := by
    have e : I = ∫ y, psiT T y * I := by rw [integral_mul_const, one, one_mul]
    rw [e]
    rw [← integral_sub iJ (ip.mul_const I)]
    have bound : ∀ᵐ y : ℂ, ‖psiT T y * (∫ h in b1..b2, bbar τ x₀ v C (h + up τ y)) - psiT T y * I‖ ≤
        psiT T y * (2 * C * T) := by
      refine Filter.Eventually.of_forall fun y => ?_
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (pos y)]
      by_cases h0 : psiT T y = 0
      · rw [h0, zero_mul, zero_mul]
      have hyT : ‖y‖ ≤ T := le_of_not_gt fun c => h0 (Interpolation.psiT_eq_zero hT c)
      refine mul_le_mul_of_nonneg_left ?_ (pos y)
      refine (shift_error (intervalIntegrable_bbar τ x₀ v hC) (abs_bbar_le τ x₀ v hC) b1 b2 (up τ y)).trans ?_
      exact mul_le_mul_of_nonneg_left ((abs_up_le hτ y).trans hyT) (by linarith)
    refine (norm_integral_le_of_norm_le (ip.mul_const _) bound).trans_eq ?_
    rw [integral_mul_const, one, one_mul]
  rw [Real.norm_eq_abs] at J diff_le
  have t := abs_sub_abs_le_abs_sub I (∫ y, psiT T y * ∫ h in b1..b2, bbar τ x₀ v C (h + up τ y))
  rw [abs_sub_comm] at t
  linarith

end SlabFlux

open SlabFlux in
/-- **The linear part of the periodic solution is fixed by the flux**, given the bound for the mean near the boundary. -/
theorem SlabFlux_of (hO : SlabOuter) : SlabFlux := by
  obtain ⟨CL, hCL, hloc⟩ := SlabLocal_holds
  obtain ⟨CA, hCA, havg⟩ := SlabAverage_holds
  obtain ⟨CO, hCO, hout⟩ := hO
  obtain ⟨CB, hCB, hbd⟩ := ErrStarBound_holds CL hCL
  refine ⟨max (6 * CO + CB + 2 * CA) (200 * CB), lt_max_of_lt_right (by positivity), fun τ hτ L hL0 => ?_⟩
  have hτ0 : toC τ ≠ 0 := by
    intro h
    have h0 : τ 0 = 0 := by simpa [toC] using congrArg Complex.re h
    have h1 : τ 1 = 0 := by simpa [toC] using congrArg Complex.im h
    simp [h0, h1] at hτ
  have hz : zdNorm τ = ‖toC τ‖ := by
    rw [zdNorm, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two]
    congr 1
    simp only [toC]
    ring
  have hp1 : 1 ≤ ‖toC τ‖ := by
    have key : ∀ n : ℤ, n ≠ 0 → (1 : ℝ) ≤ |(n : ℝ)| := fun n hn => by
      exact_mod_cast Int.one_le_abs hn
    by_cases h0 : τ 0 = 0
    · have h1 : τ 1 ≠ 0 := fun h1 => hτ0 (by apply Complex.ext <;> simp [toC, h0, h1])
      exact (key _ h1).trans (Complex.abs_im_le_norm (toC τ))
    · exact (key _ h0).trans (Complex.abs_re_le_norm (toC τ))
  obtain ⟨HL, hloc'⟩ := hloc τ hτ
  obtain ⟨HA, havg'⟩ := havg τ hτ
  set p := ‖toC τ‖ with hpd
  have hp0 : 0 < p := by linarith
  set T : ℝ := 100 * p ^ 6 with hT
  have hp6 : p ≤ p ^ 6 := le_self_pow₀ hp1 (by norm_num)
  have hTp : p ≤ T := by rw [hT]; linarith
  have hT100 : 100 ≤ T := by
    have := one_le_pow₀ (n := 6) hp1
    rw [hT]; linarith
  refine ⟨max HL (max HA (max (200 * p ^ 2 * (T + 20)) (2 * L))), fun x₀ σ H v hH hv h hh => ?_⟩
  simp only [max_le_iff] at hH
  obtain ⟨kL, kA, kT, k2L⟩ := hH
  have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp1
  set d : ℝ := H / (100 * p ^ 2) with hd
  have hHd : H = 100 * p ^ 2 * d := by rw [hd]; field_simp
  have hdT : 2 * (T + 20) ≤ d := by
    rw [hd, le_div_iff₀ (by positivity)]
    linarith
  have hHbig : 200 * (T + 20) ≤ H := le_trans (by nlinarith) kT
  have hdH : d ≤ H / 100 := by
    rw [hd]
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  set a : ℝ := (1 - 1 / (100 * p ^ 2)) * H with ha
  have had : a = H - d := by rw [ha, hd]; ring
  set A : ℝ := a + T + 1 with hAdef
  have haH : H / 2 ≤ a := by linarith
  obtain ⟨hsec, -⟩ := hloc' x₀ σ H v kL hv
  have hper := hv.1
  have hin := hv.2.1
  have hB : ∀ z, Off z → |height (normal τ) x₀ z| ≤ A → ‖errStar v z‖ ≤ CB := by
    intro z hoff hzA
    refine hbd v z hoff.1 hoff.2 fun x hx => hsec x ?_
    have e : height (normal τ) x₀ (toC x) = height (normal τ) x₀ z + up τ (toC x - z) := by
      rw [height_eq_up, height_eq_up, ← up_add]
      congr 1; ring
    have far : (1 - 1 / (200 * zdNorm τ ^ 2)) * H = H - d / 2 := by rw [hz, hd]; ring
    rw [far, e]
    refine (abs_add_le _ _).trans ?_
    linarith [(abs_up_le hτ0 (toC x - z)).trans hx]
  set r : ℝ := p ^ (-(1 / 2) : ℝ) with hr
  have hav : ∀ z, |height (normal τ) x₀ z| ≤ a → ‖∫ y, psiT T (y - z) • errStar v y‖ ≤ CA * r := by
    intro z hza
    have := havg' x₀ σ H v kA hv z (by rw [hz]; exact hza)
    rwa [hz] at this
  obtain ⟨lam, hlam⟩ := wbar_eq hτ0 x₀ σ H hper hin (A := A) (by linarith) (by linarith)
  have aA : a < A := by linarith
  have sm : ∀ h, slabMean τ x₀ σ v h = Phi τ x₀ v h - quad σ h := by
    intro h
    have e : slabMean τ x₀ σ v h = ∫ t in (0 : ℝ)..1, (IV v (pt τ x₀ h t) - quad σ h) := rfl
    rw [e, intervalIntegral.integral_sub (intervalIntegrable_IV τ x₀ v h) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
    rfl
  have fl : ∀ h1 h2, |h1| ≤ a → |h2| ≤ a → slabMean τ x₀ σ v h2 - slabMean τ x₀ σ v h1 =
      lam * (h2 - h1) + ∫ h in h1..h2, bbar τ x₀ v CB h := fun h1 h2 k1 k2 => by
    rw [sm, sm]
    exact flux hτ0 x₀ σ hper hCB.le hB hlam aA k1 k2
  have bb : ∀ b1 b2, -a ≤ b1 → b1 ≤ b2 → b2 ≤ a →
      |∫ h in b1..b2, bbar τ x₀ v CB h| ≤ CA * r * (b2 - b1) + 2 * CB * T := fun b1 b2 k1 k12 k2 =>
    bbar_integral_le hτ0 x₀ hper hCB.le (by linarith) hB (by linarith) hav k1 k12 k2
  have a0 : 0 ≤ a := by linarith
  -- the mean at the heights `±a`
  have outer : ∀ h, |h| = a → |slabMean τ x₀ σ v h| ≤ CO * (1 + 2 * H / p) := by
    intro h hha
    have h1 : |h| ≤ H := by linarith
    have h2 := hout τ hτ x₀ σ H v (by linarith) hv h h1
    refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hCO.le)
    rw [hha, Real.sqrt_le_left (div_nonneg (by linarith) hp0.le), div_pow, le_div_iff₀ (pow_pos hp0 2)]
    have e : H + 3 - a = d + 3 := by rw [had]; ring
    have h3 : 3 * p ^ 2 ≤ H := le_trans (by nlinarith) kT
    have h4 : d * p ^ 2 = H / 100 := by rw [hHd]; ring
    have h5 : (H + 3 - a) * H * p ^ 2 = H * H / 100 + 3 * p ^ 2 * H := by
      rw [e]
      linear_combination H * h4
    have h6 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ H)
    have e2 : (2 * H) ^ 2 = 4 * (H * H) := by ring
    linarith only [h5, h6, e2, mul_self_nonneg H]
  have rp : 1 / p ≤ r := by
    rw [hr, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have r0 : 0 ≤ r := by rw [hr]; exact Real.rpow_nonneg hp0.le _
  have hlamr : |lam| ≤ (6 * CO + CB + CA) * r := by
    have f := fl (-a) a (by rw [abs_neg, abs_of_nonneg a0]) (by rw [abs_of_nonneg a0])
    have b := bb (-a) a le_rfl (by linarith) le_rfl
    have o1 := outer a (abs_of_nonneg a0)
    have o2 := outer (-a) (by rw [abs_neg, abs_of_nonneg a0])
    have s : |lam| * (2 * a) ≤ 2 * (CO * (1 + 2 * H / p)) + CA * r * (2 * a) + 2 * CB * T := by
      have e : lam * (2 * a) = slabMean τ x₀ σ v a - slabMean τ x₀ σ v (-a) -
          ∫ h in (-a)..a, bbar τ x₀ v CB h := by rw [f]; ring
      have n : |lam| * (2 * a) = |lam * (2 * a)| := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * a)]
      rw [n, e]
      refine (abs_sub _ _).trans ?_
      have t := abs_sub (slabMean τ x₀ σ v a) (slabMean τ x₀ σ v (-a))
      have w : CA * r * (a - -a) = CA * r * (2 * a) := by ring
      linarith
    have hpH : p ≤ H := by linarith
    have hTH : 2 * T * p ≤ H := le_trans (by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ T) hp0.le) (by linarith : (0:ℝ) ≤ p - 1)]) kT
    have e1 : CO * (1 + 2 * H / p) ≤ CO * (3 * H / p) := by
      refine mul_le_mul_of_nonneg_left ?_ hCO.le
      have : 1 ≤ H / p := (one_le_div hp0).2 hpH
      have e : 3 * H / p = H / p + 2 * H / p := by ring
      linarith
    have e2 : 2 * CB * T ≤ CB * (H / p) := by
      have : 2 * T ≤ H / p := (le_div_iff₀ hp0).2 hTH
      have := mul_le_mul_of_nonneg_left this hCB.le
      linarith
    have s' : |lam| * (2 * a) ≤ ((6 * CO + CB) * (1 / p) + CA * r) * (2 * a) := by
      have H2a : H ≤ 2 * a := by linarith
      have c0 : 0 ≤ (6 * CO + CB) * (1 / p) := by positivity
      have m := mul_le_mul_of_nonneg_left H2a c0
      have e : (6 * CO + CB) * (1 / p) * H = 2 * (CO * (3 * H / p)) + CB * (H / p) := by ring
      rw [add_mul]
      linarith only [s, e1, e2, m, e]
    have k := le_of_mul_le_mul_right s' (by linarith : (0 : ℝ) < 2 * a)
    have m := mul_le_mul_of_nonneg_left rp (by positivity : (0 : ℝ) ≤ 6 * CO + CB)
    linarith
  -- between `0` and `h`
  have hLa : |h| ≤ a := by linarith
  have f := fl 0 h (by rw [abs_zero]; exact a0) hLa
  have b : |∫ x in (0 : ℝ)..h, bbar τ x₀ v CB x| ≤ CA * r * |h| + 2 * CB * T := by
    have h2 := abs_le.1 hLa
    rcases le_total 0 h with s | s
    · have := bb 0 h (by linarith) s h2.2
      rw [sub_zero] at this
      rwa [abs_of_nonneg s]
    · have := bb h 0 h2.1 s a0
      rw [zero_sub] at this
      rwa [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos s]
  have total : |slabMean τ x₀ σ v h - slabMean τ x₀ σ v 0| ≤ (6 * CO + CB + 2 * CA) * (r * |h|) + 200 * CB * p ^ 6 := by
    rw [f, sub_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have m := mul_le_mul_of_nonneg_right hlamr (abs_nonneg h)
    have e : 2 * CB * T = 200 * CB * p ^ 6 := by rw [hT]; ring
    linarith
  rw [hz]
  refine total.trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg r0 (abs_nonneg _)))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hp0.le _))

end AlignedRotor
