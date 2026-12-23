/-
Differences of lattice harmonic functions, and second differences of a function whose lattice Laplacian is the
divergence of a bounded field.

A harmonic function, cut off outside a square, is the convolution of the potential kernel with its Laplacian. The
Laplacian is supported on a square annulus, so the differences fall on the kernel there.
-/
import LaplacianGrowth.Rotor.Aligned.LocalDefs
import LaplacianGrowth.Rotor.Aligned.Field
import LaplacianGrowth.Rotor.Aligned.KernelDifferences
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace AlignedRotor

open LaplacianGrowth

namespace Harmonic

/-! ### The kernel and the lattice Laplacian -/

theorem lap_kernel (x : Z2) : lap (potentialKernel 2) x = if x = 0 then 1 else 0 := by
  rw [LapEq_holds]
  exact PotentialKernel.laplacian_potentialKernel x

theorem lap_kernel_sub (x y : Z2) :
    ∑ d : Fin 4, (potentialKernel 2 (x - y + step d) - potentialKernel 2 (x - y)) = if x = y then 1 else 0 := by
  have h := lap_kernel (x - y)
  unfold lap at h
  rw [h]
  simp only [sub_eq_zero]

theorem sub_step0 (y : Z2) : y - step 0 = y + step 2 := by
  funext i; fin_cases i <;> simp [step, sub_eq_add_neg]

theorem sub_step1 (y : Z2) : y - step 1 = y + step 3 := by
  funext i; fin_cases i <;> simp [step, sub_eq_add_neg]

theorem sub_step2 (y : Z2) : y - step 2 = y + step 0 := by
  funext i; fin_cases i <;> simp [step, sub_eq_add_neg]

theorem sub_step3 (y : Z2) : y - step 3 = y + step 1 := by
  funext i; fin_cases i <;> simp [step, sub_eq_add_neg]

theorem summable_of_zero_off {F : Z2 → ℝ} (S : Finset Z2) (h : ∀ y ∉ S, F y = 0) : Summable F :=
  summable_of_ne_finset_zero h

theorem tsum_shift (F : Z2 → ℝ) (v : Z2) : ∑' y, F (y + v) = ∑' y, F y :=
  (Equiv.addRight v).tsum_eq F

/-- A finitely supported function is the convolution of the kernel with its Laplacian. -/
theorem kernel_representation (g : Z2 → ℝ) (S : Finset Z2) (hg : ∀ y ∉ S, g y = 0) (x : Z2) :
    ∑' y, potentialKernel 2 (x - y) * lap g y = g x := by
  have hs : ∀ d : Fin 4, Summable fun y => potentialKernel 2 (x - y) * g (y + step d) := fun d =>
    summable_of_zero_off (S.image fun y => y - step d) fun y hy => by
      rw [hg _ (fun h => hy (Finset.mem_image.2 ⟨_, h, add_sub_cancel_right _ _⟩)), mul_zero]
  have hs' : ∀ d : Fin 4, Summable fun y => potentialKernel 2 (x - y + step d) * g y := fun d =>
    summable_of_zero_off S fun y hy => by rw [hg y hy, mul_zero]
  have hs0 : Summable fun y => potentialKernel 2 (x - y) * g y :=
    summable_of_zero_off S fun y hy => by rw [hg y hy, mul_zero]
  have hshift : ∀ d : Fin 4, ∑' y, potentialKernel 2 (x - y) * g (y + step d) =
      ∑' y, potentialKernel 2 (x - y + step d) * g y := by
    intro d
    rw [← tsum_shift (fun y => potentialKernel 2 (x - y + step d) * g y) (step d)]
    refine tsum_congr fun y => ?_
    rw [show x - (y + step d) + step d = x - y by abel]
  calc ∑' y, potentialKernel 2 (x - y) * lap g y
      = ∑' y, ∑ d : Fin 4, (potentialKernel 2 (x - y) * g (y + step d) - potentialKernel 2 (x - y) * g y) := by
        refine tsum_congr fun y => ?_
        rw [lap, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ d : Fin 4, ∑' y, (potentialKernel 2 (x - y) * g (y + step d) - potentialKernel 2 (x - y) * g y) :=
        Summable.tsum_finsetSum fun d _ => (hs d).sub hs0
    _ = ∑ d : Fin 4, ∑' y, (potentialKernel 2 (x - y + step d) * g y - potentialKernel 2 (x - y) * g y) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [(hs d).tsum_sub hs0, (hs' d).tsum_sub hs0, hshift d]
    _ = ∑' y, ∑ d : Fin 4, (potentialKernel 2 (x - y + step d) * g y - potentialKernel 2 (x - y) * g y) :=
        (Summable.tsum_finsetSum fun d _ => (hs' d).sub hs0).symm
    _ = ∑' y, (if x = y then g y else 0) := by
        refine tsum_congr fun y => ?_
        have : ∑ d : Fin 4, (potentialKernel 2 (x - y + step d) * g y - potentialKernel 2 (x - y) * g y) =
            (∑ d : Fin 4, (potentialKernel 2 (x - y + step d) - potentialKernel 2 (x - y))) * g y := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => by ring
        rw [this, lap_kernel_sub]
        split <;> simp
    _ = g x := by
        rw [tsum_eq_single x fun y hy => if_neg (Ne.symm hy), if_pos rfl]

/-! ### Cut-off functions -/

/-- The weight of `f y` in the representation of a cut-off harmonic function, for the kernel `H`. -/
noncomputable def cutWeight (η : Z2 → ℝ) (H : Z2 → ℝ) (x y : Z2) : ℝ :=
  -(H (x - y) * lap η y) + ∑ d : Fin 4, latticeDiff (step d) H (x - y) * (η y - η (y - step d))

/-- If `f` is harmonic where `η` does not vanish, `η f` is a weighted sum of the values of `f`. -/
theorem cut_representation (η f : Z2 → ℝ) (S : Finset Z2) (hη : ∀ y ∉ S, η y = 0)
    (hf : ∀ y, η y ≠ 0 → lap f y = 0) (x : Z2) :
    η x * f x = ∑' y, f y * cutWeight η (potentialKernel 2) x y := by
  set K := potentialKernel 2 with hK
  -- a finite set outside which `η` vanishes together with its neighbours
  set T : Finset Z2 := S ∪ Finset.univ.biUnion fun d : Fin 4 => S.image fun y => y - step d with hT
  have hT0 : ∀ y ∉ T, η y = 0 ∧ ∀ d, η (y + step d) = 0 := by
    intro y hy
    rw [hT, Finset.mem_union, not_or] at hy
    refine ⟨hη y hy.1, fun d => hη _ fun h => hy.2 ?_⟩
    exact Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _, Finset.mem_image.2 ⟨_, h, add_sub_cancel_right _ _⟩⟩
  have hlapη : ∀ y ∉ T, lap η y = 0 := by
    intro y hy
    simp [lap, (hT0 y hy).1, (hT0 y hy).2]
  have hs1 : Summable fun y => K (x - y) * (f y * lap η y) :=
    summable_of_zero_off T fun y hy => by rw [hlapη y hy, mul_zero, mul_zero]
  have hs2 : ∀ d : Fin 4, Summable fun y => K (x - y) * ((η (y + step d) - η y) * f (y + step d)) := fun d =>
    summable_of_zero_off T fun y hy => by
      rw [(hT0 y hy).1, (hT0 y hy).2 d, sub_zero, zero_mul, mul_zero]
  have hs3 : ∀ d : Fin 4, Summable fun y => K (x - y) * ((η (y + step d) - η y) * f y) := fun d =>
    summable_of_zero_off T fun y hy => by
      rw [(hT0 y hy).1, (hT0 y hy).2 d, sub_zero, zero_mul, mul_zero]
  have hs4 : ∀ d : Fin 4, Summable fun y => K (x - y + step d) * ((η y - η (y - step d)) * f y) := by
    intro d
    have := (hs2 d).comp_injective (Equiv.addRight (-(step d))).injective
    refine this.congr fun y => ?_
    simp only [Function.comp, Equiv.coe_addRight]
    rw [show y + -step d + step d = y by abel, show x - (y + -step d) = x - y + step d by abel,
      show y + -step d = y - step d by abel]
  have hshift : ∀ d : Fin 4, ∑' y, K (x - y) * ((η (y + step d) - η y) * f (y + step d)) =
      ∑' y, K (x - y + step d) * ((η y - η (y - step d)) * f y) := by
    intro d
    rw [← tsum_shift (fun y => K (x - y + step d) * ((η y - η (y - step d)) * f y)) (step d)]
    refine tsum_congr fun y => ?_
    rw [show x - (y + step d) + step d = x - y by abel, add_sub_cancel_right]
  have hlap : ∀ y, K (x - y) * lap (fun y => η y * f y) y = K (x - y) * (f y * lap η y) +
      ∑ d : Fin 4, (K (x - y) * ((η (y + step d) - η y) * f (y + step d)) -
        K (x - y) * ((η (y + step d) - η y) * f y)) := by
    intro y
    have h0 : η y * lap f y = 0 := by
      by_cases h : η y = 0
      · rw [h, zero_mul]
      · rw [hf y h, mul_zero]
    have : lap (fun y => η y * f y) y = f y * lap η y + η y * lap f y +
        ∑ d : Fin 4, ((η (y + step d) - η y) * f (y + step d) - (η (y + step d) - η y) * f y) := by
      simp only [lap, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [this, h0, add_zero, mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun d _ => by ring)
  have hrep := kernel_representation (fun y => η y * f y) S (fun y hy => by simp only [hη y hy, zero_mul]) x
  rw [← hK] at hrep
  have hsum : Summable fun y => ∑ d : Fin 4, (K (x - y) * ((η (y + step d) - η y) * f (y + step d)) -
      K (x - y) * ((η (y + step d) - η y) * f y)) :=
    summable_sum fun d _ => (hs2 d).sub (hs3 d)
  have hsum' : Summable fun y => ∑ d : Fin 4, (K (x - y + step d) * ((η y - η (y - step d)) * f y) -
      K (x - y) * ((η (y + step d) - η y) * f y)) :=
    summable_sum fun d _ => (hs4 d).sub (hs3 d)
  rw [← hrep, tsum_congr hlap, hs1.tsum_add hsum, Summable.tsum_finsetSum fun d _ => (hs2 d).sub (hs3 d)]
  have hmove : ∀ d : Fin 4,
      ∑' y, (K (x - y) * ((η (y + step d) - η y) * f (y + step d)) - K (x - y) * ((η (y + step d) - η y) * f y)) =
      ∑' y, (K (x - y + step d) * ((η y - η (y - step d)) * f y) - K (x - y) * ((η (y + step d) - η y) * f y)) := by
    intro d
    rw [(hs2 d).tsum_sub (hs3 d), (hs4 d).tsum_sub (hs3 d), hshift d]
  rw [Finset.sum_congr rfl fun d _ => hmove d, ← Summable.tsum_finsetSum fun d _ => (hs4 d).sub (hs3 d),
    ← hs1.tsum_add hsum']
  refine tsum_congr fun y => ?_
  simp only [cutWeight, latticeDiff, lap, Fin.sum_univ_four, sub_step0, sub_step1, sub_step2, sub_step3]
  ring

theorem cutWeight_step (η H : Z2 → ℝ) (x y : Z2) (e : Fin 4) :
    cutWeight η H (x + step e) y - cutWeight η H x y = cutWeight η (latticeDiff (step e) H) x y := by
  have h1 : x + step e - y = x - y + step e := by abel
  have h2 : ∑ d : Fin 4, latticeDiff (step d) (latticeDiff (step e) H) (x - y) * (η y - η (y - step d)) =
      (∑ d : Fin 4, latticeDiff (step d) H (x - y + step e) * (η y - η (y - step d))) -
        ∑ d : Fin 4, latticeDiff (step d) H (x - y) * (η y - η (y - step d)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [latticeDiff]
    rw [show x - y + step d + step e = x - y + step e + step d by abel]
    ring
  unfold cutWeight
  rw [h1, h2]
  simp only [latticeDiff]
  ring

/-! ### The smooth cut-off -/

noncomputable def cutProfile (t : ℝ) : ℝ := Real.smoothTransition ((1 / 4 - t ^ 2) / (3 / 16))

theorem cutProfile_nonneg (t : ℝ) : 0 ≤ cutProfile t := Real.smoothTransition.nonneg _

theorem cutProfile_le_one (t : ℝ) : cutProfile t ≤ 1 := Real.smoothTransition.le_one _

theorem cutProfile_one {t : ℝ} (h : |t| ≤ 1 / 4) : cutProfile t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : t ^ 2 ≤ (1 / 4) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem cutProfile_zero {t : ℝ} (h : 1 / 2 ≤ |t|) : cutProfile t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : (1 / 2) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (by norm_num) h 2
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

theorem cutProfile_bounds : ∃ M : ℝ, 0 ≤ M ∧ (∀ t h, |cutProfile (t + h) - cutProfile t| ≤ M * |h|) ∧
    ∀ t h, |cutProfile (t + h) + cutProfile (t - h) - 2 * cutProfile t| ≤ M * h ^ 2 := by
  have hc : ContDiff ℝ 2 cutProfile :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hsupp : HasCompactSupport cutProfile := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht => ?_
    refine cutProfile_zero ?_
    by_contra h
    have := abs_le.1 (not_le.1 h).le
    exact ht ⟨by linarith [this.1], by linarith [this.2]⟩
  have hd : Differentiable ℝ cutProfile := hc.differentiable (by norm_num)
  have hc1 : ContDiff ℝ 1 (deriv cutProfile) := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) cutProfile by
    norm_num; exact hc)).2.2
  have hd1 : Differentiable ℝ (deriv cutProfile) := hc1.differentiable (by norm_num)
  obtain ⟨M1, hM1⟩ := hsupp.deriv.exists_bound_of_continuous hc1.continuous
  obtain ⟨M2, hM2⟩ := hsupp.deriv.deriv.exists_bound_of_continuous (hc1.continuous_deriv le_rfl)
  have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
  have hM20 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0)
  have lip1 : ∀ a b : ℝ, |cutProfile b - cutProfile a| ≤ M1 * |b - a| := fun a b => by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (C := M1)
      (fun x _ => hd x) (fun x _ => hM1 x) convex_univ (Set.mem_univ a) (Set.mem_univ b)
  have lip2 : ∀ a b : ℝ, |deriv cutProfile b - deriv cutProfile a| ≤ M2 * |b - a| := fun a b => by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (C := M2)
      (fun x _ => hd1 x) (fun x _ => hM2 x) convex_univ (Set.mem_univ a) (Set.mem_univ b)
  refine ⟨max M1 M2, le_max_of_le_left hM10, fun t h => ?_, fun t h => ?_⟩
  · refine (lip1 t (t + h)).trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · set φ : ℝ → ℝ := fun s => cutProfile (s + h) - cutProfile s with hφ
    have hφd : ∀ s, HasDerivAt φ (deriv cutProfile (s + h) - deriv cutProfile s) s := fun s =>
      ((hd (s + h)).hasDerivAt.comp_add_const s h).sub (hd s).hasDerivAt
    have hφb : ∀ s, ‖deriv φ s‖ ≤ M2 * |h| := by
      intro s
      rw [(hφd s).deriv, Real.norm_eq_abs]
      simpa using lip2 s (s + h)
    have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (C := M2 * |h|)
      (fun x _ => (hφd x).differentiableAt) (fun x _ => hφb x) convex_univ (Set.mem_univ (t - h)) (Set.mem_univ t)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel] at this
    have e : cutProfile (t + h) + cutProfile (t - h) - 2 * cutProfile t = φ t - φ (t - h) := by
      simp only [hφ, sub_add_cancel]
      ring
    rw [e]
    refine this.trans ?_
    rw [mul_assoc, ← sq, sq_abs]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- The cut-off of the square of half side `R/2` about `z`, equal to 1 on the square of half side `R/4`. -/
noncomputable def cutoff (R : ℝ) (z y : Z2) : ℝ :=
  cutProfile (((y 0 : ℝ) - z 0) / R) * cutProfile (((y 1 : ℝ) - z 1) / R)

theorem cutoff_one {R : ℝ} {z y : Z2} (hR : 0 < R) (h : ∀ i, |(y i : ℝ) - z i| ≤ R / 4) : cutoff R z y = 1 := by
  have : ∀ i, cutProfile (((y i : ℝ) - z i) / R) = 1 := by
    intro i
    refine cutProfile_one ?_
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    linarith [h i]
  rw [cutoff, this 0, this 1, one_mul]

theorem cutoff_zero {R : ℝ} {z y : Z2} (hR : 0 < R) (i : Fin 2) (h : R / 2 ≤ |(y i : ℝ) - z i|) :
    cutoff R z y = 0 := by
  have : cutProfile (((y i : ℝ) - z i) / R) = 0 := by
    refine cutProfile_zero ?_
    rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
    linarith
  rw [cutoff]
  fin_cases i
  · rw [show cutProfile (((y 0 : ℝ) - z 0) / R) = 0 from this, zero_mul]
  · rw [show cutProfile (((y 1 : ℝ) - z 1) / R) = 0 from this, mul_zero]

theorem step_coord_abs (d : Fin 4) (i : Fin 2) : |((step d i : ℤ) : ℝ)| ≤ 1 := by
  fin_cases d <;> fin_cases i <;> simp [step]

/-- First differences and Laplacian of the cut-off. -/
theorem cutoff_differences : ∃ M : ℝ, 0 ≤ M ∧ ∀ (R : ℝ) (z y : Z2), 0 < R →
    (∀ d, |cutoff R z y - cutoff R z (y - step d)| ≤ M / R) ∧ |lap (cutoff R z) y| ≤ M / R ^ 2 := by
  obtain ⟨M, hM0, h1, h2⟩ := cutProfile_bounds
  refine ⟨2 * M, by positivity, fun R z y hR => ?_⟩
  set a : ℝ := ((y 0 : ℝ) - z 0) / R with ha
  set b : ℝ := ((y 1 : ℝ) - z 1) / R with hb
  set h : ℝ := 1 / R with hh
  have hh0 : 0 < h := by positivity
  have shift : ∀ d : Fin 4, cutoff R z (y + step d) =
      cutProfile (a + ((step d 0 : ℤ) : ℝ) * h) * cutProfile (b + ((step d 1 : ℤ) : ℝ) * h) := by
    intro d
    unfold cutoff
    congr 2 <;>
    · rw [Pi.add_apply]
      push_cast
      simp only [ha, hb, hh]
      ring
  have e0 : cutoff R z (y + step 0) = cutProfile (a + h) * cutProfile b := by
    rw [shift]
    simp [step]
  have e2 : cutoff R z (y + step 2) = cutProfile (a - h) * cutProfile b := by
    rw [shift]
    simp [step, sub_eq_add_neg]
  have e1 : cutoff R z (y + step 1) = cutProfile a * cutProfile (b + h) := by
    rw [shift]
    simp [step]
  have e3 : cutoff R z (y + step 3) = cutProfile a * cutProfile (b - h) := by
    rw [shift]
    simp [step, sub_eq_add_neg]
  have e : cutoff R z y = cutProfile a * cutProfile b := rfl
  have key : ∀ s t c : ℝ, |c| = h → |cutProfile s * cutProfile t - cutProfile (s + c) * cutProfile t| ≤ M / R ∧
      |cutProfile t * cutProfile s - cutProfile t * cutProfile (s + c)| ≤ M / R := by
    intro s t c hc
    have hb1 : |cutProfile s - cutProfile (s + c)| ≤ M / R := by
      rw [abs_sub_comm]
      refine (h1 s c).trans (le_of_eq ?_)
      rw [hc, hh, mul_one_div]
    have ht : |cutProfile t| ≤ 1 := by
      rw [abs_of_nonneg (cutProfile_nonneg _)]
      exact cutProfile_le_one _
    have : |(cutProfile s - cutProfile (s + c)) * cutProfile t| ≤ M / R := by
      rw [abs_mul]
      exact (mul_le_mul hb1 ht (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    constructor
    · rwa [← sub_mul]
    · rwa [← mul_sub, mul_comm]
  have hle : M / R ≤ 2 * M / R := div_le_div_of_nonneg_right (by linarith) hR.le
  have habs : |h| = h := abs_of_pos hh0
  constructor
  · intro d
    refine le_trans ?_ hle
    fin_cases d
    · show |cutoff R z y - cutoff R z (y - step 0)| ≤ M / R
      rw [sub_step0, e2, e, sub_eq_add_neg a h]
      exact (key a b (-h) (by rw [abs_neg, habs])).1
    · show |cutoff R z y - cutoff R z (y - step 1)| ≤ M / R
      rw [sub_step1, e3, e, sub_eq_add_neg b h]
      exact (key b a (-h) (by rw [abs_neg, habs])).2
    · show |cutoff R z y - cutoff R z (y - step 2)| ≤ M / R
      rw [sub_step2, e0, e]
      exact (key a b h habs).1
    · show |cutoff R z y - cutoff R z (y - step 3)| ≤ M / R
      rw [sub_step3, e1, e]
      exact (key b a h habs).2
  · have hlap : lap (cutoff R z) y =
        (cutProfile (a + h) + cutProfile (a - h) - 2 * cutProfile a) * cutProfile b +
          cutProfile a * (cutProfile (b + h) + cutProfile (b - h) - 2 * cutProfile b) := by
      simp only [lap, Fin.sum_univ_four, e0, e1, e2, e3, e]
      ring
    have hsec : ∀ s : ℝ, |cutProfile (s + h) + cutProfile (s - h) - 2 * cutProfile s| ≤ M / R ^ 2 := by
      intro s
      refine (h2 s h).trans (le_of_eq ?_)
      rw [hh, div_pow, one_pow, mul_one_div]
    have hone : ∀ t : ℝ, |cutProfile t| ≤ 1 := fun t => by
      rw [abs_of_nonneg (cutProfile_nonneg _)]
      exact cutProfile_le_one _
    rw [hlap, show 2 * M / R ^ 2 = M / R ^ 2 + M / R ^ 2 by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul (hsec a) (hone b) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    · rw [abs_mul]
      exact (mul_le_mul (hone a) (hsec b) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-! ### Sites of a disk -/

theorem zdNorm_eq_norm (x : Z2) : zdNorm x = ‖toC x‖ := by
  rw [zdNorm, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two]
  congr 1
  simp only [toC]
  ring

theorem toC_sub' (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

theorem coord_le_norm (x y : Z2) (i : Fin 2) : |(x i : ℝ) - y i| ≤ ‖toC x - toC y‖ := by
  fin_cases i
  · simpa [toC] using Complex.abs_re_le_norm (toC x - toC y)
  · simpa [toC] using Complex.abs_im_le_norm (toC x - toC y)

theorem norm_le_of_coord {x y : Z2} {a : ℝ} (h : ∀ i, |(x i : ℝ) - y i| ≤ a) : ‖toC x - toC y‖ ≤ 3 / 2 * a := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (h 0)
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have hsq : ‖toC x - toC y‖ ^ 2 ≤ (3 / 2 * a) ^ 2 := by
    have e : ‖toC x - toC y‖ ^ 2 = ((x 0 : ℝ) - y 0) ^ 2 + ((x 1 : ℝ) - y 1) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [toC]
      ring
    have s0 : ((x 0 : ℝ) - y 0) ^ 2 ≤ a ^ 2 := by nlinarith [h0.1, h0.2]
    have s1 : ((x 1 : ℝ) - y 1) ^ 2 ≤ a ^ 2 := by nlinarith [h1.1, h1.2]
    rw [e]
    nlinarith [sq_nonneg a]
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

theorem mem_latBall {z : ℂ} {R : ℝ} {x : Z2} : x ∈ latBall z R ↔ ‖toC x - z‖ ≤ R := by
  unfold latBall
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  have h0 := abs_le.1 ((Complex.abs_re_le_norm (toC x - z)).trans h)
  have h1 := abs_le.1 ((Complex.abs_im_le_norm (toC x - z)).trans h)
  simp only [toC, Complex.sub_re, Complex.sub_im] at h0 h1
  rw [Finset.mem_Icc]
  constructor <;> intro i <;> fin_cases i
  · exact Int.floor_le_iff.2 (by simp; linarith [h0.1])
  · exact Int.floor_le_iff.2 (by simp; linarith [h1.1])
  · exact Int.le_ceil_iff.2 (by simp; linarith [h0.2])
  · exact Int.le_ceil_iff.2 (by simp; linarith [h1.2])

/-- The square of half side `N` about `z`. -/
noncomputable def square (z : Z2) (N : ℕ) : Finset Z2 := Finset.Icc (fun i => z i - N) (fun i => z i + N)

theorem mem_square {z x : Z2} {N : ℕ} : x ∈ square z N ↔ ∀ i, |x i - z i| ≤ N := by
  simp only [square, Finset.mem_Icc, Pi.le_def, ← forall_and, abs_le]
  exact forall_congr' fun i => by omega

theorem card_square (z : Z2) (N : ℕ) : (square z N).card = (2 * N + 1) ^ 2 := by
  have : ∀ i : Fin 2, (Finset.Icc (z i - N) (z i + N)).card = 2 * N + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  rw [square, Pi.card_Icc, Fin.prod_univ_two, this 0, this 1, sq]

theorem abs_coord_le_floor {x z : Z2} {i : Fin 2} {a : ℝ} (ha : 0 ≤ a) (h : |(x i : ℝ) - z i| ≤ a) :
    |x i - z i| ≤ (⌊a⌋₊ : ℤ) := by
  rw [Int.natCast_floor_eq_floor ha, Int.le_floor]
  push_cast
  exact h

theorem card_latBall_le (z : Z2) {R : ℝ} (hR : 0 ≤ R) : ((latBall (toC z) R).card : ℝ) ≤ (2 * R + 1) ^ 2 := by
  have hsub : latBall (toC z) R ⊆ square z ⌊R⌋₊ := fun x hx => mem_square.2 fun i =>
    abs_coord_le_floor hR ((coord_le_norm x z i).trans (mem_latBall.1 hx))
  have h := Finset.card_le_card hsub
  rw [card_square] at h
  have h1 : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
  calc ((latBall (toC z) R).card : ℝ) ≤ ((2 * ⌊R⌋₊ + 1) ^ 2 : ℕ) := by exact_mod_cast h
    _ ≤ (2 * R + 1) ^ 2 := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem sq_le_card_latBall (z : Z2) {R : ℝ} (hR : 0 ≤ R) : R ^ 2 ≤ (latBall (toC z) (2 * R)).card := by
  have hsub : square z ⌊R⌋₊ ⊆ latBall (toC z) (2 * R) := by
    intro x hx
    rw [mem_latBall]
    have h1 : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
    refine (norm_le_of_coord (a := R) fun i => ?_).trans (by linarith)
    have h := mem_square.1 hx i
    have : |(x i : ℝ) - z i| ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast h
    linarith
  have h := Finset.card_le_card hsub
  rw [card_square] at h
  have h1 : R < ⌊R⌋₊ + 1 := Nat.lt_floor_add_one R
  have h0 : (0 : ℝ) ≤ ⌊R⌋₊ := Nat.cast_nonneg _
  calc R ^ 2 ≤ (2 * (⌊R⌋₊ : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hR (by linarith) 2
    _ ≤ _ := by exact_mod_cast h

theorem sum_eq_card_mul_latMean (f : Z2 → ℝ) (z : Z2) {R : ℝ} (hR : 0 ≤ R) :
    ∑ x ∈ latBall (toC z) R, f x = (latBall (toC z) R).card * latMean f (toC z) R := by
  have h : z ∈ latBall (toC z) R := mem_latBall.2 (by simpa using hR)
  have : ((latBall (toC z) R).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.2 ⟨z, h⟩)
  unfold latMean
  rw [mul_div_cancel₀ _ this]

theorem latBall_mono (z : ℂ) {R R' : ℝ} (h : R ≤ R') : latBall z R ⊆ latBall z R' := fun _ hx =>
  mem_latBall.2 ((mem_latBall.1 hx).trans h)

/-! ### Harmonic functions -/

/-- The weight of a cut-off difference of order `k` is of size `R^(-k-2)` and lives in the disk of radius `R`. -/
theorem cutWeight_bound {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (R : ℝ) (z y : Z2), 0 < R →
      (∀ d, |cutoff R z y - cutoff R z (y - step d)| ≤ M / R) ∧ |lap (cutoff R z) y| ≤ M / R ^ 2)
    {R : ℝ} (hR : 20 ≤ R) (z y : Z2) (H : Z2 → ℝ) {k : ℕ} {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hH : ∀ u, |H u| ≤ C / (1 + zdNorm u) ^ k)
    (hH' : ∀ d u, |latticeDiff (step d) H u| ≤ C' / (1 + zdNorm u) ^ (k + 1)) :
    |cutWeight (cutoff R z) H z y| ≤ (C * 4 ^ k * M + 4 * (C' * 4 ^ (k + 1) * M)) / R ^ (k + 2) ∧
      (cutWeight (cutoff R z) H z y ≠ 0 → y ∈ latBall (toC z) R) := by
  have hR0 : 0 < R := by linarith
  have hnb : ∀ (d : Fin 4) (i : Fin 2), |(((y - step d) i : ℤ) : ℝ) - z i| ≤ |(y i : ℝ) - z i| + 1 ∧
      |(y i : ℝ) - z i| - 1 ≤ |(((y - step d) i : ℤ) : ℝ) - z i| ∧
      |(((y + step d) i : ℤ) : ℝ) - z i| ≤ |(y i : ℝ) - z i| + 1 ∧
      |(y i : ℝ) - z i| - 1 ≤ |(((y + step d) i : ℤ) : ℝ) - z i| := by
    intro d i
    have hs := step_coord_abs d i
    simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
    set a : ℝ := (y i : ℝ) - z i with ha
    set s : ℝ := ((step d i : ℤ) : ℝ)
    have e1 : (y i : ℝ) - s - z i = a - s := by rw [ha]; ring
    have e2 : (y i : ℝ) + s - z i = a + s := by rw [ha]; ring
    rw [e1, e2]
    have h1 := abs_sub a s
    have h2 := abs_add_le a s
    have h3 := abs_add_le (a - s) s
    have h4 := abs_sub (a + s) s
    rw [sub_add_cancel] at h3
    rw [add_sub_cancel_right] at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hzero : (∀ d, cutoff R z y - cutoff R z (y - step d) = 0) → lap (cutoff R z) y = 0 →
      cutWeight (cutoff R z) H z y = 0 := by
    intro h1 h2
    simp [cutWeight, h1, h2]
  -- outside the square annulus the weight vanishes
  have hin : (∀ i, |(y i : ℝ) - z i| ≤ R / 4 - 1) → cutWeight (cutoff R z) H z y = 0 := by
    intro h
    have h0 : cutoff R z y = 1 := cutoff_one hR0 fun i => by linarith [h i]
    have hm : ∀ d, cutoff R z (y - step d) = 1 := fun d => cutoff_one hR0 fun i => by
      linarith [h i, (hnb d i).1]
    have hp : ∀ d, cutoff R z (y + step d) = 1 := fun d => cutoff_one hR0 fun i => by
      linarith [h i, (hnb d i).2.2.1]
    exact hzero (fun d => by rw [h0, hm d, sub_self]) (by simp [lap, h0, hp])
  have hout : ∀ i, R / 2 + 1 ≤ |(y i : ℝ) - z i| → cutWeight (cutoff R z) H z y = 0 := by
    intro i h
    have h0 : cutoff R z y = 0 := cutoff_zero hR0 i (by linarith)
    have hm : ∀ d, cutoff R z (y - step d) = 0 := fun d => cutoff_zero hR0 i (by linarith [(hnb d i).2.1])
    have hp : ∀ d, cutoff R z (y + step d) = 0 := fun d => cutoff_zero hR0 i (by linarith [(hnb d i).2.2.2])
    exact hzero (fun d => by rw [h0, hm d, sub_self]) (by simp [lap, h0, hp])
  have hbound0 : 0 ≤ (C * 4 ^ k * M + 4 * (C' * 4 ^ (k + 1) * M)) / R ^ (k + 2) := by positivity
  by_cases hw : cutWeight (cutoff R z) H z y = 0
  · exact ⟨by rw [hw, abs_zero]; exact hbound0, fun h => absurd hw h⟩
  have hfar : ∀ i, |(y i : ℝ) - z i| ≤ R / 2 + 1 := fun i => by
    by_contra h
    exact hw (hout i (not_le.1 h).le)
  have hnear : ∃ i, R / 4 - 1 ≤ |(y i : ℝ) - z i| := by
    by_contra h
    push Not at h
    exact hw (hin fun i => (h i).le)
  refine ⟨?_, fun _ => mem_latBall.2 ((norm_le_of_coord hfar).trans (by linarith))⟩
  obtain ⟨i, hi⟩ := hnear
  have hnorm : R / 4 ≤ 1 + zdNorm (z - y) := by
    rw [zdNorm_eq_norm, toC_sub', norm_sub_rev]
    linarith [coord_le_norm y z i]
  have hker : ∀ (c : ℝ) (j : ℕ), 0 ≤ c → c / (1 + zdNorm (z - y)) ^ j ≤ c * 4 ^ j / R ^ j := by
    intro c j hc
    have h1 : (R / 4) ^ j ≤ (1 + zdNorm (z - y)) ^ j := pow_le_pow_left₀ (by positivity) hnorm j
    refine (div_le_div_of_nonneg_left hc (by positivity) h1).trans (le_of_eq ?_)
    rw [div_pow, div_div_eq_mul_div]
  obtain ⟨hD, hL⟩ := hM R z y hR0
  have h1 : |H (z - y) * lap (cutoff R z) y| ≤ C * 4 ^ k * M / R ^ (k + 2) := by
    rw [abs_mul]
    refine (mul_le_mul ((hH _).trans (hker C k hC)) hL (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [pow_add]
    field_simp
  have h2 : ∀ d : Fin 4, |latticeDiff (step d) H (z - y) * (cutoff R z y - cutoff R z (y - step d))| ≤
      C' * 4 ^ (k + 1) * M / R ^ (k + 2) := by
    intro d
    rw [abs_mul]
    refine (mul_le_mul ((hH' d _).trans (hker C' (k + 1) hC')) (hD d) (abs_nonneg _) (by positivity)).trans
      (le_of_eq ?_)
    rw [pow_succ R (k + 1)]
    field_simp
  unfold cutWeight
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, add_div]
  refine add_le_add h1 ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  refine (Finset.sum_le_sum fun d _ => h2 d).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Differences of a harmonic function at the centre of a disk, by the sum of its absolute values over the disk. -/
theorem harmonic_differences_sum : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (z : Z2) (f : Z2 → ℝ), 20 ≤ R →
    (∀ x ∈ latBall (toC z) R, lap f x = 0) →
    (∀ d, |sdiff d f z| ≤ C / R ^ 3 * ∑ x ∈ latBall (toC z) R, |f x|) ∧
    ∀ d e, |sdiff d (sdiff e f) z| ≤ C / R ^ 4 * ∑ x ∈ latBall (toC z) R, |f x| := by
  obtain ⟨M, hM0, hM⟩ := cutoff_differences
  have hker : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ l : List Z2, l.length = k → (∀ e ∈ l, zdNorm e = 1) →
      ∀ x : Z2, |l.foldr latticeDiff (potentialKernel 2) x| ≤ C / (1 + zdNorm x) ^ k := by
    intro k hk
    obtain ⟨C, hC⟩ := kernelDifferences_holds k hk
    refine ⟨max C 0, le_max_right _ _, fun l hl hu x => (hC l hl hu x).trans ?_⟩
    have : 0 ≤ zdNorm x := Real.sqrt_nonneg _
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  obtain ⟨C1, hC1, k1⟩ := hker 1 le_rfl
  obtain ⟨C2, hC2, k2⟩ := hker 2 one_le_two
  obtain ⟨C3, hC3, k3⟩ := hker 3 (by norm_num)
  set A1 : ℝ := C1 * 4 ^ 1 * M + 4 * (C2 * 4 ^ (1 + 1) * M) with hA1
  set A2 : ℝ := C2 * 4 ^ 2 * M + 4 * (C3 * 4 ^ (2 + 1) * M) with hA2
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  refine ⟨A1 + A2 + 1, by positivity, fun R z f hR hf => ?_⟩
  have hR0 : 0 < R := by linarith
  set η := cutoff R z with hη
  have hsupp : ∀ y ∉ latBall (toC z) R, η y = 0 := by
    intro y hy
    by_contra h
    refine hy (mem_latBall.2 ((norm_le_of_coord (a := R / 2) fun i => ?_).trans (by linarith)))
    by_contra hc
    exact h (cutoff_zero hR0 i (not_le.1 hc).le)
  have hharm : ∀ y, η y ≠ 0 → lap f y = 0 := fun y hy => hf y (by
    by_contra h
    exact hy (hsupp y h))
  have rep := cut_representation η f _ hsupp hharm
  have hunit : ∀ d, zdNorm (step d) = 1 := by
    intro d
    rw [zdNorm, Fin.sum_univ_two]
    fin_cases d <;> simp [step]
  have h1 : ∀ x : Z2, (∀ i, |(x i : ℝ) - z i| ≤ 2) → η x * f x = f x := by
    intro x hx
    rw [hη, cutoff_one hR0 fun i => (hx i).trans (by linarith), one_mul]
  have hzz : ∀ i, |(z i : ℝ) - z i| ≤ 2 := fun i => by rw [sub_self, abs_zero]; norm_num
  have hz1 : ∀ d, ∀ i, |(((z + step d) i : ℤ) : ℝ) - z i| ≤ 2 := by
    intro d i
    rw [Pi.add_apply, Int.cast_add, add_sub_cancel_left]
    exact (step_coord_abs d i).trans one_le_two
  have hz2 : ∀ d e, ∀ i, |(((z + step d + step e) i : ℤ) : ℝ) - z i| ≤ 2 := by
    intro d e i
    rw [Pi.add_apply, Pi.add_apply, Int.cast_add, Int.cast_add, add_assoc, add_sub_cancel_left]
    exact (abs_add_le _ _).trans (by linarith [step_coord_abs d i, step_coord_abs e i])
  -- summability of the representation with any kernel
  have hsum : ∀ (H : Z2 → ℝ) (x : Z2), Summable fun y => f y * cutWeight η H x y := by
    intro H x
    set T : Finset Z2 := latBall (toC z) R ∪
      Finset.univ.biUnion fun d : Fin 4 => (latBall (toC z) R).image fun y => y - step d with hT
    have hT' : (Finset.univ.biUnion fun d : Fin 4 => (latBall (toC z) R).image fun y => y + step d) ⊆ T := by
      refine Finset.biUnion_subset.2 fun d _ => ?_
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ?_)
      have : ∃ d', y + step d = y - step d' := by
        fin_cases d
        · exact ⟨2, (sub_step2 y).symm⟩
        · exact ⟨3, (sub_step3 y).symm⟩
        · exact ⟨0, (sub_step0 y).symm⟩
        · exact ⟨1, (sub_step1 y).symm⟩
      obtain ⟨d', hd'⟩ := this
      exact ⟨d', Finset.mem_univ _, Finset.mem_image.2 ⟨y, hy, hd'.symm⟩⟩
    refine summable_of_zero_off (T ∪ Finset.univ.biUnion fun d : Fin 4 => (latBall (toC z) R).image fun y => y + step d)
      fun y hy => ?_
    rw [Finset.union_eq_left.2 hT', hT, Finset.mem_union, not_or] at hy
    have h0 : η y = 0 := hsupp y hy.1
    have hm : ∀ d, η (y - step d) = 0 := fun d => hsupp _ fun h => hy.2 (by
      have : ∃ d', y = (y - step d) - step d' := by
        fin_cases d
        · exact ⟨2, by rw [sub_step2]; exact (sub_add_cancel _ _).symm⟩
        · exact ⟨3, by rw [sub_step3]; exact (sub_add_cancel _ _).symm⟩
        · exact ⟨0, by rw [sub_step0]; exact (sub_add_cancel _ _).symm⟩
        · exact ⟨1, by rw [sub_step1]; exact (sub_add_cancel _ _).symm⟩
      obtain ⟨d', hd'⟩ := this
      exact Finset.mem_biUnion.2 ⟨d', Finset.mem_univ _, Finset.mem_image.2 ⟨_, h, hd'.symm⟩⟩)
    have hp : ∀ d, η (y + step d) = 0 := by
      intro d
      have : ∃ d', y + step d = y - step d' := by
        fin_cases d
        · exact ⟨2, (sub_step2 y).symm⟩
        · exact ⟨3, (sub_step3 y).symm⟩
        · exact ⟨0, (sub_step0 y).symm⟩
        · exact ⟨1, (sub_step1 y).symm⟩
      obtain ⟨d', hd'⟩ := this
      rw [hd']
      exact hm d'
    have : cutWeight η H x y = 0 := by
      simp [cutWeight, lap, h0, hm, hp]
    rw [this, mul_zero]
  -- the bound of a sum against a weight of the stated size
  have hfinal : ∀ (H : Z2 → ℝ) (A : ℝ), (∀ y, |cutWeight η H z y| ≤ A ∧
      (cutWeight η H z y ≠ 0 → y ∈ latBall (toC z) R)) →
      |∑' y, f y * cutWeight η H z y| ≤ A * ∑ x ∈ latBall (toC z) R, |f x| := by
    intro H A hA
    rw [tsum_eq_sum (s := latBall (toC z) R) fun y hy => by
      by_cases h : cutWeight η H z y = 0
      · rw [h, mul_zero]
      · exact absurd ((hA y).2 h) hy]
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hA y).1 (abs_nonneg _)
  have hS0 : 0 ≤ ∑ x ∈ latBall (toC z) R, |f x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdiff1 : ∀ (H : Z2 → ℝ) (x : Z2) (e : Fin 4),
      (∑' y, f y * cutWeight η H (x + step e) y) - ∑' y, f y * cutWeight η H x y =
        ∑' y, f y * cutWeight η (latticeDiff (step e) H) x y := by
    intro H x e
    rw [← (hsum H (x + step e)).tsum_sub (hsum H x)]
    refine tsum_congr fun y => ?_
    rw [← mul_sub, cutWeight_step]
  constructor
  · intro d
    have e : sdiff d f z = ∑' y, f y * cutWeight η (latticeDiff (step d) (potentialKernel 2)) z y := by
      rw [← hdiff1, ← rep, ← rep, h1 _ (hz1 d), h1 _ hzz]
      rfl
    rw [e]
    have hb := fun y => cutWeight_bound hM0 hM hR z y (latticeDiff (step d) (potentialKernel 2)) (k := 1)
      hC1 hC2 (fun u => k1 [step d] rfl (by simp [hunit]) u)
      (fun d' u => k2 [step d', step d] rfl (by simp [hunit]) u)
    refine (hfinal _ _ hb).trans (mul_le_mul_of_nonneg_right ?_ hS0)
    rw [← hA1]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro d e
    have key : sdiff d (sdiff e f) z =
        ∑' y, f y * cutWeight η (latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2))) z y := by
      have c1 : ∀ x, (∑' y, f y * cutWeight η (latticeDiff (step e) (potentialKernel 2)) x y) =
          η (x + step e) * f (x + step e) - η x * f x := by
        intro x
        rw [← hdiff1, ← rep, ← rep]
      rw [← hdiff1, c1, c1, h1 _ (hz2 d e), h1 _ (hz1 d), h1 _ (hz1 e), h1 _ hzz]
      rfl
    rw [key]
    have hb := fun y => cutWeight_bound hM0 hM hR z y
      (latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2))) (k := 2)
      hC2 hC3 (fun u => k2 [step d, step e] rfl (by simp [hunit]) u)
      (fun d' u => k3 [step d', step d, step e] rfl (by simp [hunit]) u)
    refine (hfinal _ _ hb).trans (mul_le_mul_of_nonneg_right ?_ hS0)
    rw [← hA2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Harmonic

open Harmonic

theorem harmonicDifferences_holds : HarmonicDifferences := by
  obtain ⟨C, hC, h⟩ := harmonic_differences_sum
  refine ⟨25 * C, by positivity, fun R z f hR hf => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨h1, h2⟩ := h R z f hR hf
  set m := latMean (fun x => |f x|) (toC z) (2 * R) with hm
  have hm0 : 0 ≤ m := by
    unfold latMean at hm
    rw [hm]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  have hS : ∑ x ∈ latBall (toC z) R, |f x| ≤ 25 * R ^ 2 * m := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (latBall_mono _ (by linarith : R ≤ 2 * R))
      fun _ _ _ => abs_nonneg _).trans ?_
    rw [sum_eq_card_mul_latMean _ _ (by positivity)]
    refine mul_le_mul_of_nonneg_right ((card_latBall_le z (by positivity)).trans ?_) hm0
    nlinarith
  constructor
  · intro d
    refine (h1 d).trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans (le_of_eq ?_))
    field_simp
  · intro d e
    refine (h2 d e).trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans (le_of_eq ?_))
    field_simp

namespace Harmonic

/-! ### Two lattice sums -/

theorem sum_inv_square_le (N : ℕ) : ∑ y ∈ square 0 N, (1 + zdNorm y)⁻¹ ≤ 1 + 8 * N := by
  induction N with
  | zero =>
    have : square 0 0 = {0} := by
      ext x
      simp [mem_square, funext_iff]
    simp [this, zdNorm]
  | succ N ih =>
    have hsub : square 0 N ⊆ square 0 (N + 1) := fun x hx => mem_square.2 fun i => by
      have := mem_square.1 hx i
      push_cast
      omega
    have hcard : ((square 0 (N + 1) \ square 0 N).card : ℝ) = 8 * N + 8 := by
      rw [Finset.card_sdiff_of_subset hsub, card_square, card_square,
        Nat.cast_sub (Nat.pow_le_pow_left (by omega) 2)]
      push_cast
      ring
    have hterm : ∀ y ∈ square 0 (N + 1) \ square 0 N, (1 + zdNorm y)⁻¹ ≤ ((N : ℝ) + 2)⁻¹ := by
      intro y hy
      rw [Finset.mem_sdiff, mem_square, mem_square, not_forall] at hy
      obtain ⟨_, i, hi⟩ := hy
      have hi' : (N : ℤ) + 1 ≤ |y i| := by
        simp only [Pi.zero_apply, sub_zero, not_le] at hi
        omega
      have h1 : (N : ℝ) + 1 ≤ zdNorm y := by
        have h2 := coord_le_norm y 0 i
        rw [← toC_sub', sub_zero, ← zdNorm_eq_norm] at h2
        have h3 : (N : ℝ) + 1 ≤ |(y i : ℝ)| := by exact_mod_cast hi'
        simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h2
        linarith
      exact inv_anti₀ (by positivity) (by linarith)
    have hshell : ∑ y ∈ square 0 (N + 1) \ square 0 N, (1 + zdNorm y)⁻¹ ≤ 8 := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    rw [← Finset.sum_sdiff hsub]
    push_cast
    linarith

theorem summable_inv_cube : Summable fun y : Z2 => ((1 + zdNorm y) ^ 3)⁻¹ := by
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)
  have h0 : Summable fun y : Z2 => if y = 0 then (1 : ℝ) else 0 :=
    summable_of_zero_off {0} fun y hy => if_neg (by simpa using hy)
  have hn : ∀ y : Z2, 0 ≤ zdNorm y := fun y => Real.sqrt_nonneg _
  refine Summable.of_nonneg_of_le (fun y => by have := hn y; positivity) (fun y => ?_) (h.add h0)
  by_cases hy : y = 0
  · subst hy
    have : zdNorm (0 : Z2) = 0 := by simp [zdNorm]
    rw [this, if_pos rfl]
    norm_num [Real.zero_rpow]
  · rw [if_neg hy, add_zero]
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hle : ‖y‖ ≤ zdNorm y := by
      refine (pi_norm_le_iff_of_nonneg (hn y)).2 fun i => ?_
      have := coord_le_norm y 0 i
      rw [← toC_sub', sub_zero, ← zdNorm_eq_norm] at this
      simpa [Int.norm_eq_abs] using this
    rw [Real.rpow_neg hpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le (by linarith) 3)

/-! ### Second differences of a function whose Laplacian is a divergence -/

theorem sdiff_sum_translates {ι : Type*} (s : Finset ι) (H : ι → Z2 → ℝ) (c : ι → Z2) (β : ι → ℝ) (d : Fin 4) :
    sdiff d (fun x => ∑ j ∈ s, H j (x - c j) * β j) =
      fun x => ∑ j ∈ s, latticeDiff (step d) (H j) (x - c j) * β j := by
  funext x
  simp only [sdiff, latticeDiff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_mul, add_sub_right_comm]

end Harmonic

theorem secondDifferences_holds : SecondDifferences := by
  intro K hK
  obtain ⟨C, hC, hharm⟩ := harmonic_differences_sum
  obtain ⟨C1', k1⟩ := kernelDifferences_holds 1 le_rfl
  obtain ⟨C3', k3⟩ := kernelDifferences_holds 3 (by norm_num)
  set C1 := max C1' 0 with hC1d
  set C3 := max C3' 0 with hC3d
  have hC1 : 0 ≤ C1 := le_max_right _ _
  have hC3 : 0 ≤ C3 := le_max_right _ _
  set S3 : ℝ := ∑' y : Z2, ((1 + zdNorm y) ^ 3)⁻¹ with hS3
  have hn : ∀ y : Z2, 0 ≤ zdNorm y := fun y => Real.sqrt_nonneg _
  have hS30 : 0 ≤ S3 := tsum_nonneg fun y => by have := hn y; positivity
  set B : ℝ := C * (450 * C1 * K) + 2 * (C3 * K * S3) with hB
  refine ⟨25 * C + B, by positivity, fun R z f b hR h lam d e => ?_⟩
  have hR0 : 0 < R := by linarith
  have hunit : ∀ d, zdNorm (step d) = 1 := by
    intro d
    rw [zdNorm, Fin.sum_univ_two]
    fin_cases d <;> simp [step]
  have hunit' : ∀ i : Fin 2, zdNorm (unitStep i) = 1 := fun i => PolynomialGrowth.zdNorm_single i
  set T := latBall (toC z) (3 / 2 * R) with hT
  set s : Finset (Fin 2 × Z2) := Finset.univ ×ˢ T with hs
  set H : Fin 2 × Z2 → Z2 → ℝ := fun j => latticeDiff (unitStep j.1) (potentialKernel 2) with hH
  set c : Fin 2 × Z2 → Z2 := fun j => j.2 + unitStep j.1 with hc
  set β : Fin 2 × Z2 → ℝ := fun j => b j.1 j.2 with hβ
  set w : Z2 → ℝ := fun x => ∑ j ∈ s, H j (x - c j) * β j with hw
  have hTR : ∀ j ∈ s, |β j| ≤ K := by
    intro j hj
    rw [hs, Finset.mem_product] at hj
    exact (h j.2 (latBall_mono _ (by linarith) hj.2)).2 j.1
  have hsumj : ∀ F : Fin 2 × Z2 → ℝ, ∑ j ∈ s, F j = ∑ i : Fin 2, ∑ y ∈ T, F (i, y) := fun F => by
    rw [hs, Finset.sum_product]
  -- `w` solves the same equation as `f` in the disk of radius `R`
  have hlapw : ∀ x ∈ latBall (toC z) R, lap w x = divg b x := by
    intro x hx
    have hxT : x ∈ T := latBall_mono _ (by linarith) hx
    have hxmT : ∀ i : Fin 2, x - unitStep i ∈ T := by
      intro i
      rw [hT, mem_latBall]
      have h1 : ‖toC (x - unitStep i) - toC z‖ ≤ ‖toC x - toC z‖ + 1 := by
        rw [toC_sub']
        have : ‖toC (unitStep i)‖ = 1 := by rw [← zdNorm_eq_norm]; exact hunit' i
        rw [sub_right_comm]
        exact (norm_sub_le _ _).trans (by rw [this])
      linarith [mem_latBall.1 hx]
    have h1 : ∀ j : Fin 2 × Z2, ∑ d : Fin 4, (H j (x + step d - c j) - H j (x - c j)) =
        (if x = j.2 then 1 else 0) - if x = j.2 + unitStep j.1 then 1 else 0 := by
      intro j
      rw [← lap_kernel_sub, ← lap_kernel_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [hH, hc, latticeDiff]
      rw [show x + step d - (j.2 + unitStep j.1) + unitStep j.1 = x - j.2 + step d by abel,
        show x - (j.2 + unitStep j.1) + unitStep j.1 = x - j.2 by abel,
        show x + step d - (j.2 + unitStep j.1) = x - (j.2 + unitStep j.1) + step d by abel]
      ring
    have h2 : lap w x = ∑ j ∈ s, β j * ∑ d : Fin 4, (H j (x + step d - c j) - H j (x - c j)) := by
      simp only [lap, hw, ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => by ring
    rw [h2, hsumj]
    unfold divg
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h1, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, hβ]
    have e2 : ∀ y : Z2, (x = y + unitStep i) = (x - unitStep i = y) := fun y => propext
      ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [← h, sub_add_cancel]⟩
    simp only [e2, Finset.sum_ite_eq, if_pos hxT, if_pos (hxmT i)]
  -- the size of `w`
  have hwb : ∀ x ∈ latBall (toC z) R, |w x| ≤ 50 * C1 * K * R := by
    intro x hx
    have hrow : ∀ i : Fin 2, ∑ y ∈ T, (1 + zdNorm (x - (y + unitStep i)))⁻¹ ≤ 25 * R := by
      intro i
      set N := ⌊3 * R⌋₊ with hN
      have hinj : Set.InjOn (fun y => x - (y + unitStep i)) T := fun y _ y' _ hyy =>
        add_right_cancel (sub_right_injective hyy)
      have hsub : T.image (fun y => x - (y + unitStep i)) ⊆ square 0 N := by
        intro u hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
        refine mem_square.2 fun j => abs_coord_le_floor (by positivity) ?_
        have h1 : |(x j : ℝ) - z j| ≤ R := (coord_le_norm x z j).trans (mem_latBall.1 hx)
        have h2 : |(y j : ℝ) - z j| ≤ 3 / 2 * R := (coord_le_norm y z j).trans (mem_latBall.1 hy)
        have h3 : |((unitStep i j : ℤ) : ℝ)| ≤ 1 := by
          unfold unitStep
          rw [Pi.single_apply]
          split <;> simp
        have a1 := abs_le.1 h1
        have a2 := abs_le.1 h2
        have a3 := abs_le.1 h3
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Int.cast_sub, Int.cast_add, Int.cast_zero, sub_zero]
        rw [abs_le]
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
      have := Finset.sum_image (f := fun u => (1 + zdNorm u)⁻¹) hinj
      rw [← this]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => by have := hn u; positivity).trans ?_
      refine (sum_inv_square_le N).trans ?_
      have : (N : ℝ) ≤ 3 * R := Nat.floor_le (by positivity)
      linarith
    have hterm : ∀ j ∈ s, |H j (x - c j) * β j| ≤ C1 * K * (1 + zdNorm (x - c j))⁻¹ := by
      intro j hj
      have h1 : |H j (x - c j)| ≤ C1 * (1 + zdNorm (x - c j))⁻¹ := by
        have := k1 [unitStep j.1] rfl (by simpa using hunit' j.1) (x - c j)
        rw [pow_one] at this
        refine this.trans ?_
        rw [div_eq_mul_inv]
        have := hn (x - c j)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      rw [abs_mul]
      have := hn (x - c j)
      refine (mul_le_mul h1 (hTR j hj) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum, hsumj, Fin.sum_univ_two]
    refine (mul_le_mul_of_nonneg_left (add_le_add (hrow 0) (hrow 1)) (by positivity)).trans (le_of_eq ?_)
    ring
  -- the second differences of `w`
  have hwd : |sdiff d (sdiff e w) z| ≤ 2 * (C3 * K * S3) := by
    rw [hw, sdiff_sum_translates, sdiff_sum_translates]
    have hrow : ∀ i : Fin 2, ∑ y ∈ T, ((1 + zdNorm (z - (y + unitStep i))) ^ 3)⁻¹ ≤ S3 := by
      intro i
      have hinj : Set.InjOn (fun y => z - (y + unitStep i)) T := fun y _ y' _ hyy =>
        add_right_cancel (sub_right_injective hyy)
      have := Finset.sum_image (f := fun u => ((1 + zdNorm u) ^ 3)⁻¹) hinj
      rw [← this]
      exact summable_inv_cube.sum_le_tsum _ fun u _ => by have := hn u; positivity
    have hterm : ∀ j ∈ s, |latticeDiff (step d) (latticeDiff (step e) (H j)) (z - c j) * β j| ≤
        C3 * K * ((1 + zdNorm (z - c j)) ^ 3)⁻¹ := by
      intro j hj
      have h1 : |latticeDiff (step d) (latticeDiff (step e) (H j)) (z - c j)| ≤
          C3 * ((1 + zdNorm (z - c j)) ^ 3)⁻¹ := by
        have := k3 [step d, step e, unitStep j.1] rfl (by simp [hunit, hunit']) (z - c j)
        refine this.trans ?_
        rw [div_eq_mul_inv]
        have := hn (z - c j)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      rw [abs_mul]
      have := hn (z - c j)
      refine (mul_le_mul h1 (hTR j hj) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum, hsumj, Fin.sum_univ_two]
    refine (mul_le_mul_of_nonneg_left (add_le_add (hrow 0) (hrow 1)) (by positivity)).trans (le_of_eq ?_)
    ring
  -- the remainder is harmonic
  set g : Z2 → ℝ := fun x => f x - lam - w x with hg
  have hgh : ∀ x ∈ latBall (toC z) R, lap g x = 0 := by
    intro x hx
    have h1 : lap g x = lap f x - lap w x := by
      simp only [lap, hg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [h1, hlapw x hx, (h x (latBall_mono _ (by linarith) hx)).1, sub_self]
  have hgd := (hharm R z g hR hgh).2 d e
  set m := latMean (fun x => |f x - lam|) (toC z) (2 * R) with hm
  have hm0 : 0 ≤ m := by
    unfold latMean at hm
    rw [hm]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  have hgsum : ∑ x ∈ latBall (toC z) R, |g x| ≤ 25 * R ^ 2 * m + 450 * C1 * K * R ^ 3 := by
    have h1 : ∑ x ∈ latBall (toC z) R, |g x| ≤
        (∑ x ∈ latBall (toC z) R, |f x - lam|) + ∑ x ∈ latBall (toC z) R, |w x| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => abs_sub _ _
    have h2 : ∑ x ∈ latBall (toC z) R, |f x - lam| ≤ 25 * R ^ 2 * m := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (latBall_mono _ (by linarith : R ≤ 2 * R))
        fun _ _ _ => abs_nonneg _).trans ?_
      rw [sum_eq_card_mul_latMean _ _ (by positivity)]
      refine mul_le_mul_of_nonneg_right ((card_latBall_le z (by positivity)).trans ?_) hm0
      nlinarith
    have h3 : ∑ x ∈ latBall (toC z) R, |w x| ≤ 450 * C1 * K * R ^ 3 := by
      refine (Finset.sum_le_sum hwb).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h4 : ((latBall (toC z) R).card : ℝ) ≤ 9 * R ^ 2 := (card_latBall_le z hR0.le).trans (by nlinarith)
      refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
      ring
    linarith
  have hsplit : sdiff d (sdiff e f) z = sdiff d (sdiff e g) z + sdiff d (sdiff e w) z := by
    simp only [sdiff, hg]
    ring
  have h1 : |sdiff d (sdiff e g) z| ≤ 25 * C * (m / R ^ 2) + C * (450 * C1 * K) := by
    refine hgd.trans ((mul_le_mul_of_nonneg_left hgsum (by positivity)).trans ?_)
    have e1 : C / R ^ 4 * (25 * R ^ 2 * m + 450 * C1 * K * R ^ 3) =
        25 * C * (m / R ^ 2) + C * (450 * C1 * K) / R := by
      field_simp
    rw [e1]
    have : C * (450 * C1 * K) / R ≤ C * (450 * C1 * K) := div_le_self (by positivity) (by linarith)
    linarith
  have hq : 0 ≤ m / R ^ 2 := by positivity
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add h1 hwd).trans ?_)
  have h2 : 0 ≤ B * (m / R ^ 2) := by positivity
  have h3 : (25 * C + B) * (1 + m / R ^ 2) = 25 * C * (m / R ^ 2) + B + (25 * C + B * (m / R ^ 2)) := by ring
  rw [h3, hB]
  rw [hB] at h2
  linarith

namespace Harmonic

/-! ### The Poincaré inequality on a square -/

theorem sum_Ico_int_sub (u : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) : ∑ t ∈ Finset.Ico a b, (u (t + 1) - u t) = u b - u a := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    rw [show Finset.Ico a (b + 1) = insert b (Finset.Ico a b) by ext t; simp; omega,
      Finset.sum_insert (by simp), ih]
    ring

theorem sq_sub_le_line (u : ℤ → ℝ) (N : ℕ) {a b : ℤ} (ha : a ∈ Finset.Icc (-(N : ℤ)) N)
    (hb : b ∈ Finset.Icc (-(N : ℤ)) N) :
    (u b - u a) ^ 2 ≤ 2 * N * ∑ t ∈ Finset.Icc (-(N : ℤ)) N, (u (t + 1) - u t) ^ 2 := by
  wlog hab : a ≤ b generalizing a b
  · have := this hb ha (le_of_not_ge hab)
    linarith [show (u b - u a) ^ 2 = (u a - u b) ^ 2 by ring]
  rw [Finset.mem_Icc] at ha hb
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico a b) (f := fun t => u (t + 1) - u t)
  rw [sum_Ico_int_sub u hab] at h1
  refine h1.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  · rw [Int.card_Ico]
    have : (b - a).toNat ≤ 2 * N := by omega
    exact_mod_cast this
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => sq_nonneg _
    rw [Finset.mem_Ico] at ht
    rw [Finset.mem_Icc]
    omega

theorem sum_pair_le (I : Finset ℤ) (G D0 D1 : ℤ → ℤ → ℝ) (L : ℝ)
    (h : ∀ p ∈ I ×ˢ I, ∀ q ∈ I ×ˢ I, (G p.1 p.2 - G q.1 q.2) ^ 2 ≤
      L * ((∑ t ∈ I, D0 t q.2) + ∑ t ∈ I, D1 p.1 t)) :
    ∑ p ∈ I ×ˢ I, ∑ q ∈ I ×ˢ I, (G p.1 p.2 - G q.1 q.2) ^ 2 ≤
      L * (I.card : ℝ) ^ 3 * ((∑ a ∈ I, ∑ b ∈ I, D0 a b) + ∑ a ∈ I, ∑ b ∈ I, D1 a b) := by
  refine (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => h p hp q hq).trans (le_of_eq ?_)
  have hA : ∑ q ∈ I ×ˢ I, ∑ t ∈ I, D0 t q.2 = I.card * ∑ a ∈ I, ∑ b ∈ I, D0 a b := by
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
  have hB : ∑ p ∈ I ×ˢ I, ∑ t ∈ I, D1 p.1 t = I.card * ∑ a ∈ I, ∑ b ∈ I, D1 a b := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
  have hC : ((I ×ˢ I).card : ℝ) = (I.card : ℝ) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, sq]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hA, hB, hC]
  ring

theorem sum_sq_sub_box (g : ℤ → ℤ → ℝ) (N : ℕ) :
    ∑ p ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N,
      ∑ q ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N, (g p.1 p.2 - g q.1 q.2) ^ 2 ≤
    2 * ((2 * N + 1 : ℕ) ^ 2 : ℝ) ^ 2 * ∑ p ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N,
      ((g (p.1 + 1) p.2 - g p.1 p.2) ^ 2 + (g p.1 (p.2 + 1) - g p.1 p.2) ^ 2) := by
  have hcard : ((Finset.Icc (-(N : ℤ)) N).card : ℝ) = 2 * N + 1 := by
    have : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    rw [this]
    push_cast
    ring
  have hterm : ∀ p ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N,
      ∀ q ∈ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N, (g p.1 p.2 - g q.1 q.2) ^ 2 ≤
      4 * N * ((∑ t ∈ Finset.Icc (-(N : ℤ)) N, (g (t + 1) q.2 - g t q.2) ^ 2) +
        ∑ t ∈ Finset.Icc (-(N : ℤ)) N, (g p.1 (t + 1) - g p.1 t) ^ 2) := by
    intro p hp q hq
    rw [Finset.mem_product] at hp hq
    have h1 := sq_sub_le_line (fun t => g t q.2) N hq.1 hp.1
    have h2 := sq_sub_le_line (fun t => g p.1 t) N hq.2 hp.2
    have h3 : (g p.1 p.2 - g q.1 q.2) ^ 2 ≤ 2 * ((g p.1 q.2 - g q.1 q.2) ^ 2 + (g p.1 p.2 - g p.1 q.2) ^ 2) := by
      nlinarith [sq_nonneg ((g p.1 q.2 - g q.1 q.2) - (g p.1 p.2 - g p.1 q.2))]
    linarith
  refine (sum_pair_le _ g (fun a b => (g (a + 1) b - g a b) ^ 2) (fun a b => (g a (b + 1) - g a b) ^ 2) _ hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product, hcard]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h4 : 4 * (N : ℝ) ≤ 2 * (2 * N + 1) := by linarith
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
  push_cast
  ring

/-- The mean oscillation on a square by the energy. -/
theorem poincare_square (f : Z2 → ℝ) (z : Z2) (N : ℕ) :
    ∑ x ∈ square z N, |f x - (∑ y ∈ square z N, f y) / (square z N).card| ≤
      (square z N).card * Real.sqrt (2 * ∑ x ∈ square z N, ∑ i, diff f i x ^ 2) := by
  set Q := square z N with hQ
  set I := Finset.Icc (-(N : ℤ)) N with hI
  set φ : ℤ × ℤ → Z2 := fun p => z + ![p.1, p.2] with hφ
  have hinj : Set.InjOn φ (I ×ˢ I : Finset (ℤ × ℤ)) := by
    intro p _ q _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [hφ, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_right_inj] at h0 h1
    exact Prod.ext h0 h1
  have hφ0 : ∀ p, φ p 0 = z 0 + p.1 := fun _ => rfl
  have hφ1 : ∀ p, φ p 1 = z 1 + p.2 := fun _ => rfl
  have himg : (I ×ˢ I).image φ = Q := by
    ext x
    rw [Finset.mem_image, hQ, mem_square]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [Finset.mem_product, hI, Finset.mem_Icc, Finset.mem_Icc] at hp
      rw [Fin.forall_fin_two, hφ0, hφ1, abs_le, abs_le]
      omega
    · intro h
      refine ⟨(x 0 - z 0, x 1 - z 1), ?_, ?_⟩
      · rw [Finset.mem_product, hI, Finset.mem_Icc, Finset.mem_Icc]
        have h0 := abs_le.1 (h 0)
        have h1 := abs_le.1 (h 1)
        omega
      · exact funext (Fin.forall_fin_two.2 ⟨by rw [hφ0]; ring, by rw [hφ1]; ring⟩)
  have hsum : ∀ F : Z2 → ℝ, ∑ x ∈ Q, F x = ∑ p ∈ I ×ˢ I, F (φ p) := fun F => by
    rw [← himg, Finset.sum_image hinj]
  have hQ0 : (0 : ℝ) < Q.card := by
    rw [hQ, card_square]
    positivity
  have hcard : (Q.card : ℝ) = ((2 * N + 1 : ℕ) ^ 2 : ℝ) := by
    rw [hQ, card_square]
    push_cast
    ring
  set E := ∑ x ∈ Q, ∑ i, diff f i x ^ 2 with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair : ∑ x ∈ Q, ∑ y ∈ Q, (f x - f y) ^ 2 ≤ 2 * (Q.card : ℝ) ^ 2 * E := by
    set g : ℤ → ℤ → ℝ := fun a b => f (z + ![a, b]) with hg
    have h := sum_sq_sub_box g N
    have e1 : ∑ x ∈ Q, ∑ y ∈ Q, (f x - f y) ^ 2 =
        ∑ p ∈ I ×ˢ I, ∑ q ∈ I ×ˢ I, (g p.1 p.2 - g q.1 q.2) ^ 2 := by
      rw [hsum]
      exact Finset.sum_congr rfl fun p _ => by rw [hsum]
    have e2 : E = ∑ p ∈ I ×ˢ I, ((g (p.1 + 1) p.2 - g p.1 p.2) ^ 2 + (g p.1 (p.2 + 1) - g p.1 p.2) ^ 2) := by
      rw [hE, hsum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have s0 : φ p + unitStep 0 = z + ![p.1 + 1, p.2] := by
        funext i
        fin_cases i <;> simp [hφ, unitStep, add_assoc] <;> rfl
      have s1 : φ p + unitStep 1 = z + ![p.1, p.2 + 1] := by
        funext i
        fin_cases i <;> simp [hφ, unitStep, add_assoc] <;> rfl
      rw [Fin.sum_univ_two]
      show (f (φ p + unitStep 0) - f (φ p)) ^ 2 + (f (φ p + unitStep 1) - f (φ p)) ^ 2 = _
      rw [s0, s1]
    rw [e1, e2, hcard]
    rw [← hI] at h
    exact h
  have hdev : ∀ x ∈ Q, |f x - (∑ y ∈ Q, f y) / Q.card| ≤ (∑ y ∈ Q, |f x - f y|) / Q.card := by
    intro x _
    have : f x - (∑ y ∈ Q, f y) / Q.card = (∑ y ∈ Q, (f x - f y)) / Q.card := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hQ0.ne']
    rw [this, abs_div, abs_of_pos hQ0]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hQ0.le
  refine (Finset.sum_le_sum hdev).trans ?_
  rw [← Finset.sum_div, div_le_iff₀ hQ0]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Q ×ˢ Q) (f := fun p => |f p.1 - f p.2|)
  rw [Finset.sum_product, Finset.card_product, Finset.sum_product] at hcs
  simp only [sq_abs] at hcs
  set S := ∑ x ∈ Q, ∑ y ∈ Q, |f x - f y| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : S ^ 2 ≤ ((Q.card : ℝ) * Real.sqrt (2 * E) * Q.card) ^ 2 := by
    have h1 : S ^ 2 ≤ (Q.card : ℝ) ^ 2 * (2 * (Q.card : ℝ) ^ 2 * E) := by
      refine hcs.trans ?_
      rw [Nat.cast_mul, ← sq]
      exact mul_le_mul_of_nonneg_left hpair (sq_nonneg _)
    have h2 : Real.sqrt (2 * E) ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, h2]
    ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end Harmonic

theorem secondDifferencesEnergy_holds : SecondDifferencesEnergy := by
  intro K hK
  obtain ⟨C, hC, h2⟩ := secondDifferences_holds K hK
  refine ⟨325 * C, by positivity, fun R z f b hR h d e => ?_⟩
  have hR0 : 0 < R := by linarith
  set N := ⌈2 * R⌉₊ with hN
  have hNlo : 2 * R ≤ N := Nat.le_ceil _
  have hNhi : (N : ℝ) < 2 * R + 1 := Nat.ceil_lt_add_one (by positivity)
  set Q := square z N with hQ
  set lam := (∑ y ∈ Q, f y) / Q.card with hlam
  have h1 := h2 R z f b hR (fun x hx => h x (latBall_mono _ (by linarith) hx)) lam d e
  set m := latMean (fun x => ∑ i, diff f i x ^ 2) (toC z) (4 * R) with hm
  set q := latMean (fun x => |f x - lam|) (toC z) (2 * R) with hq
  have hm0 : 0 ≤ m := by
    unfold latMean at hm
    rw [hm]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hQsub : Q ⊆ latBall (toC z) (4 * R) := by
    intro x hx
    rw [mem_latBall]
    refine (norm_le_of_coord (a := N) fun i => ?_).trans (by linarith)
    exact_mod_cast mem_square.1 hx i
  have hE : ∑ x ∈ Q, ∑ i, diff f i x ^ 2 ≤ 81 * R ^ 2 * m := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hQsub
      fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans ?_
    rw [sum_eq_card_mul_latMean _ _ (by positivity)]
    refine mul_le_mul_of_nonneg_right ((card_latBall_le z (by positivity)).trans ?_) hm0
    nlinarith
  have hQcard : (Q.card : ℝ) ≤ 25 * R ^ 2 := by
    rw [hQ, card_square]
    push_cast
    have : (2 * (N : ℝ) + 1) ≤ 5 * R := by linarith
    refine (pow_le_pow_left₀ (by positivity) this 2).trans (le_of_eq ?_)
    ring
  have hsqrt : Real.sqrt (2 * ∑ x ∈ Q, ∑ i, diff f i x ^ 2) ≤ 13 * R * Real.sqrt m := by
    have h3 : Real.sqrt (169 * R ^ 2 * m) = 13 * R * Real.sqrt m := by
      rw [show (169 : ℝ) * R ^ 2 * m = (13 * R) ^ 2 * m by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]
    rw [← h3]
    refine Real.sqrt_le_sqrt ?_
    have : 0 ≤ R ^ 2 * m := by positivity
    linarith
  have hsum : ∑ x ∈ latBall (toC z) (2 * R), |f x - lam| ≤ 325 * R ^ 3 * Real.sqrt m := by
    have hsub : latBall (toC z) (2 * R) ⊆ Q := fun x hx => mem_square.2 fun i => by
      have h3 : |(x i : ℝ) - z i| ≤ N := (coord_le_norm x z i).trans ((mem_latBall.1 hx).trans hNlo)
      exact_mod_cast h3
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans ?_
    refine (poincare_square f z N).trans ?_
    rw [← hQ]
    refine (mul_le_mul hQcard hsqrt (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  have hq' : q / R ^ 2 ≤ 325 * (Real.sqrt m / R) := by
    have hc := sq_le_card_latBall z hR0.le
    have hc0 : (0 : ℝ) < (latBall (toC z) (2 * R)).card := lt_of_lt_of_le (by positivity) hc
    have h3 : q ≤ 325 * R * Real.sqrt m := by
      rw [hq]
      unfold latMean
      rw [div_le_iff₀ hc0]
      refine hsum.trans ?_
      have := mul_le_mul_of_nonneg_left hc (show 0 ≤ 325 * R * Real.sqrt m by positivity)
      refine le_trans (le_of_eq ?_) this
      ring
    rw [div_le_iff₀ (by positivity)]
    refine h3.trans (le_of_eq ?_)
    field_simp
  refine h1.trans ?_
  have h4 : 0 ≤ Real.sqrt m / R := by positivity
  have h5 : C * (1 + q / R ^ 2) ≤ C * (325 * (1 + Real.sqrt m / R)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC.le
  refine h5.trans (le_of_eq ?_)
  ring

end AlignedRotor

