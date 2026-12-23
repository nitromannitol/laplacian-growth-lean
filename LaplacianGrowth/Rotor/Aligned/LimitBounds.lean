/-
Bounds and equicontinuity of the rescaled functions. Quadratic growth from a zero just outside the aggregate bounds `U`;
subtracting the kernel applied to the Laplacian of `U` in a disk, and using the estimate for harmonic functions on the
rest, bounds the first differences.
-/
import LaplacianGrowth.Rotor.Aligned.LimitParts
import LaplacianGrowth.Rotor.Aligned.Harmonic
import LaplacianGrowth.Rotor.Aligned.Growth
import LaplacianGrowth.Rotor.Aligned.Process
import LaplacianGrowth.Rotor.Aligned.Field
import LaplacianGrowth.Rotor.Aligned.Comparison
import LaplacianGrowth.Rotor.Aligned.KernelValue
import LaplacianGrowth.Rotor.Aligned.KernelDifferences

namespace AlignedRotor

open LaplacianGrowth Filter Set MeasureTheory Metric

namespace LimitBounds

open Harmonic

/-! ### The kernel on a disk -/

/-- The kernel minus its value at distance `R` has sum `O(R²)` over a disk of radius `2R`. -/
theorem kernel_sum : ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, ∀ R : ℝ, 20 ≤ R →
    ∑ u ∈ latBall 0 (2 * R), |potentialKernel 2 u - (Real.log R / (2 * Real.pi) + κ)| ≤ C * R ^ 2 := by
  obtain ⟨κ, Ca, ha⟩ := kernelAsymptotics_holds
  set K0 := |potentialKernel 2 (0 : Z2)| with hK0
  set Ca' := max Ca 0 with hCa
  have hCa0 : 0 ≤ Ca' := le_max_right _ _
  have hK00 : 0 ≤ K0 := abs_nonneg _
  refine ⟨K0 + |κ| + 1 + 25 * (Ca' + 1) + 34, by positivity, κ, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hlog0 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hlogR : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR0).trans (by linarith)
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hterm : ∀ u ∈ latBall 0 (2 * R), |potentialKernel 2 u - (Real.log R / (2 * Real.pi) + κ)| ≤
      (if u = 0 then K0 + |κ| + R else 0) + (Ca' + 1) + 2 * R * (1 + zdNorm u)⁻¹ := by
    intro u hu
    have hu2 : ‖toC u‖ ≤ 2 * R := by
      have := mem_latBall.1 hu
      rwa [sub_zero] at this
    have hz : zdNorm u = ‖toC u‖ := zdNorm_eq_norm u
    have hzn : 0 ≤ zdNorm u := hz ▸ norm_nonneg _
    have h3 : 0 ≤ 2 * R * (1 + zdNorm u)⁻¹ := by positivity
    by_cases h0 : u = 0
    · subst h0
      rw [if_pos rfl]
      have h1 := abs_sub (potentialKernel 2 (0 : Z2)) (Real.log R / (2 * Real.pi) + κ)
      have h2 := abs_add_le (Real.log R / (2 * Real.pi)) κ
      have h4 : |Real.log R / (2 * Real.pi)| ≤ R := by
        rw [abs_of_nonneg (div_nonneg hlog0 (by linarith))]
        exact (div_le_self hlog0 hpi).trans hlogR
      linarith
    · rw [if_neg h0, zero_add]
      have h1 : 1 ≤ zdNorm u := by
        have : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
          by_contra h
          rw [not_or, not_not, not_not] at h
          exact h0 (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
        rw [hz]
        rcases this with h | h
        · refine le_trans ?_ (Complex.abs_re_le_norm _)
          change (1 : ℝ) ≤ |((u 0 : ℤ) : ℝ)|
          exact_mod_cast Int.one_le_abs h
        · refine le_trans ?_ (Complex.abs_im_le_norm _)
          change (1 : ℝ) ≤ |((u 1 : ℤ) : ℝ)|
          exact_mod_cast Int.one_le_abs h
      have hzpos : 0 < zdNorm u := by linarith
      have hA : |potentialKernel 2 u - (1 / (2 * Real.pi) * Real.log (zdNorm u) + κ)| ≤ Ca' := by
        refine (ha u h0).trans ?_
        refine (div_le_div_of_nonneg_right (le_max_left Ca 0) (sq_nonneg _)).trans ?_
        exact div_le_self hCa0 (one_le_pow₀ h1)
      have hB : |1 / (2 * Real.pi) * Real.log (zdNorm u) - Real.log R / (2 * Real.pi)| ≤
          1 + 2 * R * (1 + zdNorm u)⁻¹ := by
        have e : 1 / (2 * Real.pi) * Real.log (zdNorm u) - Real.log R / (2 * Real.pi) =
            (Real.log (zdNorm u) - Real.log R) / (2 * Real.pi) := by ring
        rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)]
        refine (div_le_self (abs_nonneg _) hpi).trans ?_
        rcases le_total R (zdNorm u) with h | h
        · have h5 : Real.log R ≤ Real.log (zdNorm u) := Real.log_le_log hR0 h
          have h6 : Real.log (zdNorm u) ≤ Real.log (2 * R) := Real.log_le_log hzpos (hz ▸ hu2)
          rw [Real.log_mul two_ne_zero hR0.ne'] at h6
          have h7 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have h5 : Real.log (zdNorm u) ≤ Real.log R := Real.log_le_log hzpos h
          rw [abs_of_nonpos (by linarith), neg_sub, ← Real.log_div hR0.ne' hzpos.ne']
          refine (Real.log_le_sub_one_of_pos (div_pos hR0 hzpos)).trans ?_
          have h6 : R / zdNorm u ≤ 2 * R * (1 + zdNorm u)⁻¹ := by
            rw [← div_eq_mul_inv, div_le_div_iff₀ hzpos (by linarith)]
            nlinarith
          linarith
      have e : potentialKernel 2 u - (Real.log R / (2 * Real.pi) + κ) =
          (potentialKernel 2 u - (1 / (2 * Real.pi) * Real.log (zdNorm u) + κ)) +
            (1 / (2 * Real.pi) * Real.log (zdNorm u) - Real.log R / (2 * Real.pi)) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ u ∈ latBall 0 (2 * R), (if u = 0 then K0 + |κ| + R else 0) ≤ K0 + |κ| + R := by
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  have h2 : ∑ _u ∈ latBall 0 (2 * R), (Ca' + 1) ≤ 25 * R ^ 2 * (Ca' + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have e : (0 : ℂ) = toC 0 := by apply Complex.ext <;> simp [toC]
    rw [e]
    exact (card_latBall_le 0 (by linarith)).trans (by nlinarith)
  have h3 : ∑ u ∈ latBall 0 (2 * R), 2 * R * (1 + zdNorm u)⁻¹ ≤ 34 * R ^ 2 := by
    rw [← Finset.mul_sum]
    set N := ⌊2 * R⌋₊ with hN
    have hsub : latBall 0 (2 * R) ⊆ square 0 N := by
      intro u hu
      rw [mem_square]
      intro i
      have h := coord_le_norm u 0 i
      have e : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
      rw [e, sub_zero, Pi.zero_apply, Int.cast_zero, sub_zero] at h
      have h' := mem_latBall.1 hu
      rw [sub_zero] at h'
      rw [Pi.zero_apply, sub_zero, Int.abs_eq_natAbs, Int.ofNat_le, hN]
      refine Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact h.trans h'
    have h4 : ∑ u ∈ latBall 0 (2 * R), (1 + zdNorm u)⁻¹ ≤ 1 + 8 * N := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => ?_).trans (sum_inv_square_le N)
      have : 0 ≤ zdNorm u := Real.sqrt_nonneg _
      positivity
    have h5 : (N : ℝ) ≤ 2 * R := Nat.floor_le (by linarith)
    have h6 : ∑ u ∈ latBall 0 (2 * R), (1 + zdNorm u)⁻¹ ≤ 17 * R := by linarith
    refine (mul_le_mul_of_nonneg_left h6 (by linarith)).trans (le_of_eq (by ring))
  have hR2 : R ≤ R ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have h12 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ (by linarith)
  have h7 : K0 + |κ| + R ≤ (K0 + |κ| + 1) * R ^ 2 := by
    have := mul_le_mul_of_nonneg_left h12 (add_nonneg hK00 (abs_nonneg κ))
    nlinarith
  nlinarith

/-! ### First differences of a function with bounded Laplacian -/

/-- `|∇f| ≤ C (M/R + K R)` at the centre of a disk on which `|f| ≤ M` and `|Δf| ≤ K`. -/
theorem gradient : ∃ C : ℝ, 0 < C ∧ ∀ (R K M : ℝ) (z : Z2) (f : Z2 → ℝ), 20 ≤ R →
    (∀ x ∈ latBall (toC z) R, |lap f x| ≤ K ∧ |f x| ≤ M) → ∀ d, |sdiff d f z| ≤ C * (M / R + K * R) := by
  obtain ⟨CH, hCH, hH⟩ := harmonic_differences_sum
  obtain ⟨CS, hCS, κ, hS⟩ := kernel_sum
  obtain ⟨C1, hC1⟩ := kernelDifferences_holds 1 le_rfl
  set C1' := max C1 0 with hC1'
  have hC10 : 0 ≤ C1' := le_max_right _ _
  refine ⟨9 * CH + 9 * CH * CS + 17 * C1' + 1, by positivity, fun R K M z f hR hf d => ?_⟩
  have hR0 : 0 < R := by linarith
  set B := latBall (toC z) R with hB
  have hzB : z ∈ B := mem_latBall.2 (by rw [sub_self, norm_zero]; linarith)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hf z hzB).1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hf z hzB).2
  set c : ℝ := Real.log R / (2 * Real.pi) + κ with hc
  set w : Z2 → ℝ := fun x => ∑ y ∈ B, lap f y * (potentialKernel 2 (x - y) - c) with hw
  have hlapw : ∀ x ∈ B, lap w x = lap f x := by
    intro x hx
    have e : lap w x = ∑ y ∈ B, lap f y * (if x = y then 1 else 0) := by
      have e1 : lap w x = ∑ y ∈ B, ∑ d : Fin 4,
          lap f y * (potentialKernel 2 (x - y + step d) - potentialKernel 2 (x - y)) := by
        rw [Finset.sum_comm]
        unfold lap
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [hw]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [show x + step d - y = x - y + step d by abel]
        unfold lap
        ring
      rw [e1]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, lap_kernel_sub]
    rw [e]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos hx]
  have hwb : ∀ x ∈ B, |w x| ≤ K * (CS * R ^ 2) := by
    intro x hx
    have h1 : |w x| ≤ ∑ y ∈ B, K * |potentialKernel 2 (x - y) - c| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hf y hy).1 (abs_nonneg _)
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    have h2 : ∑ y ∈ B, |potentialKernel 2 (x - y) - c| =
        ∑ u ∈ B.image fun y => x - y, |potentialKernel 2 u - c| := by
      rw [Finset.sum_image]
      intro a _ b _ h
      exact sub_right_injective h
    rw [h2]
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _).trans (hS R hR)
    intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
    rw [mem_latBall, sub_zero, toC_sub']
    have a := mem_latBall.1 hx
    have b := mem_latBall.1 hy
    have := norm_sub_le (toC x - toC z) (toC y - toC z)
    rw [show toC x - toC z - (toC y - toC z) = toC x - toC y by ring] at this
    linarith
  set h : Z2 → ℝ := fun x => f x - w x with hh
  have hharm : ∀ x ∈ B, lap h x = 0 := by
    intro x hx
    have e : lap h x = lap f x - lap w x := by
      simp only [lap, hh]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [e, hlapw x hx, sub_self]
  have h1 := (hH R z h hR hharm).1 d
  have hcard : (B.card : ℝ) ≤ 9 * R ^ 2 := (card_latBall_le z hR0.le).trans (by nlinarith)
  have h2 : ∑ x ∈ B, |h x| ≤ 9 * R ^ 2 * (M + K * (CS * R ^ 2)) := by
    have : ∑ x ∈ B, |h x| ≤ ∑ _x ∈ B, (M + K * (CS * R ^ 2)) :=
      Finset.sum_le_sum fun x hx => (abs_sub _ _).trans (add_le_add (hf x hx).2 (hwb x hx))
    refine this.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (add_nonneg hM0 (by positivity))
  have h3 : |sdiff d h z| ≤ 9 * CH * (M / R) + 9 * CH * CS * (K * R) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (div_nonneg hCH.le (pow_nonneg hR0.le 3))).trans (le_of_eq ?_))
    field_simp
  have h4 : |sdiff d w z| ≤ 17 * C1' * (K * R) := by
    have e : sdiff d w z =
        ∑ y ∈ B, lap f y * (potentialKernel 2 (z - y + step d) - potentialKernel 2 (z - y)) := by
      simp only [sdiff, hw]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show z + step d - y = z - y + step d by abel]
      ring
    have hunit : zdNorm (step d) = 1 := by
      rw [zdNorm, Fin.sum_univ_two]
      fin_cases d <;> simp [step]
    have hk : ∀ u : Z2, |potentialKernel 2 (u + step d) - potentialKernel 2 u| ≤ C1' * (1 + zdNorm u)⁻¹ := by
      intro u
      have := hC1 [step d] rfl (by simpa using hunit) u
      simp only [List.foldr_cons, List.foldr_nil, latticeDiff, pow_one] at this
      rw [← div_eq_mul_inv]
      have : 0 ≤ zdNorm u := Real.sqrt_nonneg _
      exact le_trans ‹_› (div_le_div_of_nonneg_right (le_max_left _ _) (by linarith))
    set N := ⌊2 * R⌋₊ with hN
    have hsum : ∑ y ∈ B, (1 + zdNorm (z - y))⁻¹ ≤ 17 * R := by
      have e1 : ∑ y ∈ B, (1 + zdNorm (z - y))⁻¹ = ∑ u ∈ B.image fun y => z - y, (1 + zdNorm u)⁻¹ := by
        rw [Finset.sum_image]
        intro a _ b _ h
        exact sub_right_injective h
      have hsub : (B.image fun y => z - y) ⊆ square 0 N := by
        intro u hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
        rw [mem_square]
        intro i
        have h5 := (coord_le_norm y z i).trans (mem_latBall.1 hy)
        rw [Pi.zero_apply, sub_zero, Int.abs_eq_natAbs, Int.ofNat_le, hN]
        refine Nat.le_floor ?_
        rw [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub, abs_sub_comm]
        linarith
      rw [e1]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => ?_).trans ((sum_inv_square_le N).trans ?_)
      · have : 0 ≤ zdNorm u := Real.sqrt_nonneg _
        positivity
      · have : (N : ℝ) ≤ 2 * R := Nat.floor_le (by linarith)
        linarith
    rw [e]
    have h6 : ∀ y ∈ B, |lap f y * (potentialKernel 2 (z - y + step d) - potentialKernel 2 (z - y))| ≤
        K * C1' * (1 + zdNorm (z - y))⁻¹ := by
      intro y hy
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hf y hy).1 (hk _) (abs_nonneg _) hK0
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h6).trans ?_)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum (mul_nonneg hK0 hC10)).trans (le_of_eq (by ring))
  have e : sdiff d f z = sdiff d h z + sdiff d w z := by
    simp only [sdiff, hh]; ring
  have hMR : 0 ≤ M / R := div_nonneg hM0 hR0.le
  have hKR : 0 ≤ K * R := mul_nonneg hK0 hR0.le
  have h7 : 0 ≤ (9 * CH * CS + 17 * C1' + 1) * (M / R) := mul_nonneg (by positivity) hMR
  have h8 : 0 ≤ (9 * CH + 1) * (K * R) := mul_nonneg (by positivity) hKR
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
  linear_combination h7 + h8

/-! ### Bilinear interpolation -/

/-- Linear interpolation of a sequence. -/
noncomputable def line (g : ℤ → ℝ) (t : ℝ) : ℝ := (1 - Int.fract t) * g ⌊t⌋ + Int.fract t * g (⌊t⌋ + 1)

theorem line_lipschitz (g : ℤ → ℝ) (L s t : ℝ) (hst : s ≤ t)
    (hg : ∀ n : ℤ, ⌊s⌋ ≤ n → n ≤ ⌊t⌋ → |g (n + 1) - g n| ≤ L) : |line g t - line g s| ≤ L * (t - s) := by
  have hfl : ⌊s⌋ ≤ ⌊t⌋ := Int.floor_le_floor hst
  have hL : 0 ≤ L := (abs_nonneg _).trans (hg _ le_rfl hfl)
  have es : Int.fract s = s - ⌊s⌋ := (Int.self_sub_floor s).symm
  have et : Int.fract t = t - ⌊t⌋ := (Int.self_sub_floor t).symm
  rcases eq_or_lt_of_le hfl with h | h
  · have e : line g t - line g s = (t - s) * (g (⌊s⌋ + 1) - g ⌊s⌋) := by
      simp only [line, es, et, ← h]; ring
    rw [e, abs_mul, abs_of_nonneg (by linarith), mul_comm]
    exact mul_le_mul_of_nonneg_right (hg _ le_rfl hfl) (by linarith)
  · have chain : ∀ n : ℤ, ⌊s⌋ + 1 ≤ n → n ≤ ⌊t⌋ → |g n - g (⌊s⌋ + 1)| ≤ L * ((n : ℝ) - (⌊s⌋ + 1 : ℤ)) := by
      intro n hn
      induction n, hn using Int.leInduction with
      | base => intro _; simp
      | succ n hn ih =>
        intro hnt
        have h1 := ih (by omega)
        have h2 := hg n (by omega) (by omega)
        have h3 := abs_sub_le (g (n + 1)) (g n) (g (⌊s⌋ + 1))
        refine h3.trans ((add_le_add h2 h1).trans (le_of_eq ?_))
        push_cast; ring
    have h1 : |line g t - g ⌊t⌋| ≤ L * (t - ⌊t⌋) := by
      have e : line g t - g ⌊t⌋ = Int.fract t * (g (⌊t⌋ + 1) - g ⌊t⌋) := by
        simp only [line]; ring
      rw [e, abs_mul, abs_of_nonneg (Int.fract_nonneg _), mul_comm, ← et]
      exact mul_le_mul_of_nonneg_right (hg _ hfl le_rfl) (Int.fract_nonneg _)
    have h2 : |g (⌊s⌋ + 1) - line g s| ≤ L * ((⌊s⌋ : ℝ) + 1 - s) := by
      have e : g (⌊s⌋ + 1) - line g s = (1 - Int.fract s) * (g (⌊s⌋ + 1) - g ⌊s⌋) := by
        simp only [line]; ring
      have h0 : 0 ≤ 1 - Int.fract s := by linarith [Int.fract_lt_one s]
      rw [e, abs_mul, abs_of_nonneg h0, mul_comm]
      refine (mul_le_mul_of_nonneg_right (hg _ le_rfl hfl) h0).trans (le_of_eq ?_)
      rw [es]; ring
    have h3 := chain ⌊t⌋ (by omega) le_rfl
    have h4 := abs_sub_le (line g t) (g ⌊t⌋) (line g s)
    have h5 := abs_sub_le (g ⌊t⌋) (g (⌊s⌋ + 1)) (line g s)
    push_cast at h3
    refine h4.trans ((add_le_add h1 (h5.trans (add_le_add h3 h2))).trans (le_of_eq (by ring)))

theorem interp_re (f : Z2 → ℝ) (z : ℂ) :
    interp f z = line (fun m => (1 - Int.fract z.im) * f ![m, ⌊z.im⌋] + Int.fract z.im * f ![m, ⌊z.im⌋ + 1]) z.re := by
  unfold interp line; ring

theorem interp_im (f : Z2 → ℝ) (z : ℂ) :
    interp f z = line (fun n => (1 - Int.fract z.re) * f ![⌊z.re⌋, n] + Int.fract z.re * f ![⌊z.re⌋ + 1, n]) z.im := by
  unfold interp line; ring

theorem abs_mix {a x y L : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : |x| ≤ L) (hy : |y| ≤ L) : |(1 - a) * x + a * y| ≤ L := by
  have h1 := abs_le.1 hx
  have h2 := abs_le.1 hy
  have h3 : (0 : ℝ) ≤ 1 - a := by linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1.1 h3, mul_le_mul_of_nonneg_left h2.1 ha]
  · nlinarith [mul_le_mul_of_nonneg_left h1.2 h3, mul_le_mul_of_nonneg_left h2.2 ha]

/-- An integer between the floors of two points of an interval about `c` is within `ρ + 1` of `c`. -/
theorem int_near {c ρ s t : ℝ} (hs : |s - c| ≤ ρ) (ht : |t - c| ≤ ρ) {n : ℤ} (h1 : ⌊s⌋ ≤ n) (h2 : n ≤ ⌊t⌋) :
    |(n : ℝ) - c| ≤ ρ + 1 := by
  have a := abs_le.1 hs
  have b := abs_le.1 ht
  have h3 : (⌊s⌋ : ℝ) ≤ n := by exact_mod_cast h1
  have h4 : (n : ℝ) ≤ ⌊t⌋ := by exact_mod_cast h2
  have h5 := Int.lt_floor_add_one s
  have h6 := Int.floor_le t
  rw [abs_le]; constructor <;> linarith

theorem norm_pair_le {m n : ℤ} {c : ℂ} {a : ℝ} (hm : |(m : ℝ) - c.re| ≤ a) (hn : |(n : ℝ) - c.im| ≤ a) :
    ‖toC ![m, n] - c‖ ≤ 2 * a := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (toC ![m, n] - c).re = (m : ℝ) - c.re := by simp [toC]
  have e2 : (toC ![m, n] - c).im = (n : ℝ) - c.im := by simp [toC]
  rw [e1, e2]; linarith

/-- The interpolant is Lipschitz on a disk on a neighbourhood of which the lattice differences are bounded. -/
theorem interp_lipschitz (f : Z2 → ℝ) (c : ℂ) (ρ L : ℝ)
    (hL : ∀ x : Z2, ‖toC x - c‖ ≤ 2 * ρ + 4 → ∀ i, |diff f i x| ≤ L) (z z' : ℂ) (hz : ‖z - c‖ ≤ ρ)
    (hz' : ‖z' - c‖ ≤ ρ) : |interp f z - interp f z'| ≤ 2 * L * ‖z - z'‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hz
  have re : ∀ w : ℂ, ‖w - c‖ ≤ ρ → |w.re - c.re| ≤ ρ := fun w hw =>
    (by simpa using Complex.abs_re_le_norm (w - c) : |w.re - c.re| ≤ ‖w - c‖).trans hw
  have im : ∀ w : ℂ, ‖w - c‖ ≤ ρ → |w.im - c.im| ≤ ρ := fun w hw =>
    (by simpa using Complex.abs_im_le_norm (w - c) : |w.im - c.im| ≤ ‖w - c‖).trans hw
  have fl : ∀ (t d : ℝ), |t - d| ≤ ρ → |(⌊t⌋ : ℝ) - d| ≤ ρ + 1 ∧ |((⌊t⌋ + 1 : ℤ) : ℝ) - d| ≤ ρ + 1 := by
    intro t d h
    have a := abs_le.1 h
    have b := Int.floor_le t
    have b' := Int.lt_floor_add_one t
    push_cast
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have hd : ∀ m n : ℤ, |(m : ℝ) - c.re| ≤ ρ + 1 → |(n : ℝ) - c.im| ≤ ρ + 1 → ∀ i, |diff f i ![m, n]| ≤ L :=
    fun m n hm hn i => hL _ ((norm_pair_le hm hn).trans (by linarith)) i
  have h0 : ∀ m n : ℤ, diff f 0 ![m, n] = f ![m + 1, n] - f ![m, n] := by
    intro m n
    have : (![m, n] : Z2) + unitStep 0 = ![m + 1, n] := by
      funext i; fin_cases i <;> simp [unitStep]
    rw [diff, this]
  have h1 : ∀ m n : ℤ, diff f 1 ![m, n] = f ![m, n + 1] - f ![m, n] := by
    intro m n
    have : (![m, n] : Z2) + unitStep 1 = ![m, n + 1] := by
      funext i; fin_cases i <;> simp [unitStep]
    rw [diff, this]
  -- first along the real direction, then along the imaginary one
  set w : ℂ := ⟨z'.re, z.im⟩ with hw
  have A : |interp f z - interp f w| ≤ L * |z.re - z'.re| := by
    have hg : ∀ s t : ℝ, |s - c.re| ≤ ρ → |t - c.re| ≤ ρ → ∀ n : ℤ, ⌊s⌋ ≤ n → n ≤ ⌊t⌋ →
        |((1 - Int.fract z.im) * f ![n + 1, ⌊z.im⌋] + Int.fract z.im * f ![n + 1, ⌊z.im⌋ + 1]) -
          ((1 - Int.fract z.im) * f ![n, ⌊z.im⌋] + Int.fract z.im * f ![n, ⌊z.im⌋ + 1])| ≤ L := by
      intro s t hs ht n hn1 hn2
      have hn := int_near hs ht hn1 hn2
      have q := fl z.im c.im (im z hz)
      have e : ((1 - Int.fract z.im) * f ![n + 1, ⌊z.im⌋] + Int.fract z.im * f ![n + 1, ⌊z.im⌋ + 1]) -
          ((1 - Int.fract z.im) * f ![n, ⌊z.im⌋] + Int.fract z.im * f ![n, ⌊z.im⌋ + 1]) =
          (1 - Int.fract z.im) * diff f 0 ![n, ⌊z.im⌋] + Int.fract z.im * diff f 0 ![n, ⌊z.im⌋ + 1] := by
        rw [h0, h0]; ring
      rw [e]
      exact abs_mix (Int.fract_nonneg _) (Int.fract_lt_one _).le (hd _ _ hn q.1 0) (hd _ _ hn q.2 0)
    have ez := interp_re f z
    have ew := interp_re f w
    have ewim : w.im = z.im := rfl
    have ewre : w.re = z'.re := rfl
    rw [ewim, ewre] at ew
    rw [ez, ew]
    rcases le_total z'.re z.re with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ z.re - z'.re)]
      exact line_lipschitz _ L _ _ h (hg _ _ (re z' hz') (re z hz))
    · rw [abs_sub_comm, abs_sub_comm z.re, abs_of_nonneg (by linarith : 0 ≤ z'.re - z.re)]
      exact line_lipschitz _ L _ _ h (hg _ _ (re z hz) (re z' hz'))
  have B : |interp f w - interp f z'| ≤ L * |z.im - z'.im| := by
    have hg : ∀ s t : ℝ, |s - c.im| ≤ ρ → |t - c.im| ≤ ρ → ∀ n : ℤ, ⌊s⌋ ≤ n → n ≤ ⌊t⌋ →
        |((1 - Int.fract z'.re) * f ![⌊z'.re⌋, n + 1] + Int.fract z'.re * f ![⌊z'.re⌋ + 1, n + 1]) -
          ((1 - Int.fract z'.re) * f ![⌊z'.re⌋, n] + Int.fract z'.re * f ![⌊z'.re⌋ + 1, n])| ≤ L := by
      intro s t hs ht n hn1 hn2
      have hn := int_near hs ht hn1 hn2
      have q := fl z'.re c.re (re z' hz')
      have e : ((1 - Int.fract z'.re) * f ![⌊z'.re⌋, n + 1] + Int.fract z'.re * f ![⌊z'.re⌋ + 1, n + 1]) -
          ((1 - Int.fract z'.re) * f ![⌊z'.re⌋, n] + Int.fract z'.re * f ![⌊z'.re⌋ + 1, n]) =
          (1 - Int.fract z'.re) * diff f 1 ![⌊z'.re⌋, n] + Int.fract z'.re * diff f 1 ![⌊z'.re⌋ + 1, n] := by
        rw [h1, h1]; ring
      rw [e]
      exact abs_mix (Int.fract_nonneg _) (Int.fract_lt_one _).le (hd _ _ q.1 hn 1) (hd _ _ q.2 hn 1)
    have ew := interp_im f w
    have ez := interp_im f z'
    have ewim : w.im = z.im := rfl
    have ewre : w.re = z'.re := rfl
    rw [ewim, ewre] at ew
    rw [ew, ez]
    rcases le_total z'.im z.im with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ z.im - z'.im)]
      exact line_lipschitz _ L _ _ h (hg _ _ (im z' hz') (im z hz))
    · rw [abs_sub_comm, abs_sub_comm z.im, abs_of_nonneg (by linarith : 0 ≤ z'.im - z.im)]
      exact line_lipschitz _ L _ _ h (hg _ _ (im z hz) (im z' hz'))
  have hL0 : 0 ≤ L := by
    have q := fl z.re c.re (re z hz)
    have q' := fl z.im c.im (im z hz)
    exact (abs_nonneg _).trans (hd _ _ q.1 q'.1 0)
  have C : |z.re - z'.re| ≤ ‖z - z'‖ := by simpa using Complex.abs_re_le_norm (z - z')
  have D : |z.im - z'.im| ≤ ‖z - z'‖ := by simpa using Complex.abs_im_le_norm (z - z')
  have := abs_sub_le (interp f z) (interp f w) (interp f z')
  have := mul_le_mul_of_nonneg_left C hL0
  have := mul_le_mul_of_nonneg_left D hL0
  linarith

/-- The interpolant stays between bounds that hold at the corners. -/
theorem interp_mem (f : Z2 → ℝ) (z : ℂ) (a b : ℝ) (h : ∀ x : Z2, ‖toC x - z‖ ≤ 4 → a ≤ f x ∧ f x ≤ b) :
    a ≤ interp f z ∧ interp f z ≤ b := by
  have corner : ∀ m n : ℤ, (m = ⌊z.re⌋ ∨ m = ⌊z.re⌋ + 1) → (n = ⌊z.im⌋ ∨ n = ⌊z.im⌋ + 1) →
      a ≤ f ![m, n] ∧ f ![m, n] ≤ b := by
    intro m n hm hn
    have key : ∀ (k : ℤ) (t : ℝ), (k = ⌊t⌋ ∨ k = ⌊t⌋ + 1) → |(k : ℝ) - t| ≤ 1 := by
      intro k t hk
      have p := Int.floor_le t
      have q := Int.lt_floor_add_one t
      rcases hk with rfl | rfl <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
    exact h _ ((norm_pair_le (key m z.re hm) (key n z.im hn)).trans (by norm_num))
  have c00 := corner _ _ (Or.inl rfl : ⌊z.re⌋ = ⌊z.re⌋ ∨ _) (Or.inl rfl : ⌊z.im⌋ = ⌊z.im⌋ ∨ _)
  have c10 := corner (⌊z.re⌋ + 1) ⌊z.im⌋ (Or.inr rfl) (Or.inl rfl)
  have c01 := corner ⌊z.re⌋ (⌊z.im⌋ + 1) (Or.inl rfl) (Or.inr rfl)
  have c11 := corner (⌊z.re⌋ + 1) (⌊z.im⌋ + 1) (Or.inr rfl) (Or.inr rfl)
  have p0 := Int.fract_nonneg z.re
  have p1 := (Int.fract_lt_one z.re).le
  have q0 := Int.fract_nonneg z.im
  have q1 := (Int.fract_lt_one z.im).le
  have e : interp f z = (1 - Int.fract z.im) * ((1 - Int.fract z.re) * f ![⌊z.re⌋, ⌊z.im⌋] +
        Int.fract z.re * f ![⌊z.re⌋ + 1, ⌊z.im⌋]) +
      Int.fract z.im * ((1 - Int.fract z.re) * f ![⌊z.re⌋, ⌊z.im⌋ + 1] +
        Int.fract z.re * f ![⌊z.re⌋ + 1, ⌊z.im⌋ + 1]) := by
    unfold interp; ring
  have mix : ∀ t x y : ℝ, 0 ≤ t → t ≤ 1 → a ≤ x ∧ x ≤ b → a ≤ y ∧ y ≤ b →
      a ≤ (1 - t) * x + t * y ∧ (1 - t) * x + t * y ≤ b := by
    intro t x y t0 t1 hx hy
    have h3 : (0 : ℝ) ≤ 1 - t := by linarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hx.1 h3, mul_le_mul_of_nonneg_left hy.1 t0]
    · nlinarith [mul_le_mul_of_nonneg_left hx.2 h3, mul_le_mul_of_nonneg_left hy.2 t0]
  rw [e]
  exact mix _ _ _ q0 q1 (mix _ _ _ p0 p1 c00 c10) (mix _ _ _ p0 p1 c01 c11)

/-! ### The aggregate near the circle -/

theorem isAggregate (G : Agg) : ∀ x, inflow (fun y => (G.v y : ℤ)) x =
    G.A.indicator (fun _ => (1 : ℤ)) x - if x = 0 then (G.n : ℤ) else 0 :=
  AggregateInflow_holds G.n G.A G.v G.isAgg

/-- Away from the source the Laplacian of `U` is bounded. -/
theorem abs_lap_U (G : Agg) (x : Z2) (hx : x ≠ 0) : |lap G.U x| ≤ 5 := by
  obtain ⟨_, hb, hl⟩ := StackField_holds fun y => (G.v y : ℤ)
  have e : lap G.U x = (inflow (fun y => (G.v y : ℤ)) x : ℝ) +
      divg (errField fun y => (G.v y : ℤ)) x := by
    rw [← hl x]
    rfl
  have h1 : |(inflow (fun y => (G.v y : ℤ)) x : ℝ)| ≤ 1 := by
    rw [isAggregate G x, if_neg hx, sub_zero]
    by_cases h : x ∈ G.A
    · rw [indicator_of_mem h]; simp
    · rw [indicator_of_notMem h]; simp
  have h2 : |divg (errField fun y => (G.v y : ℤ)) x| ≤ 4 := by
    rw [divg, Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    have a := (abs_sub _ _).trans (add_le_add (hb 0 x) (hb 0 (x - unitStep 0)))
    have b := (abs_sub _ _).trans (add_le_add (hb 1 x) (hb 1 (x - unitStep 1)))
    linarith
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

/-- Quadratic growth from a zero just outside the circle: `U ≤ C (S D)²` within `S D` of the point `r ν`. -/
theorem U_bound : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ (G : Agg) (ν : ℂ), ‖ν‖ = 1 → ∀ S : ℝ, 0 ≤ S → n₀ ≤ G.n →
    3 * (S + 4) * G.D ≤ G.r → ∀ x : Z2, ‖toC x - (G.r : ℂ) * ν‖ ≤ S * G.D →
      0 ≤ G.U x ∧ G.U x ≤ C * ((S + 3) * G.D) ^ 2 := by
  obtain ⟨Cq, n₀, hq⟩ := quadraticGrowth_holds alignedStack_isRotorStack_holds
  refine ⟨max Cq 1, lt_max_of_lt_right one_pos, n₀, fun G ν hν S hS hn hr x hx => ?_⟩
  have hD := Limit.hundred_le_D G
  have hD0 : 0 < G.D := by linarith
  have hr0 := Limit.r_pos G
  refine ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩
  set w : ℂ := ((G.r + 2 * G.D : ℝ) : ℂ) * ν with hw
  set y₀ := siteOf w with hy
  have hy₀ : ‖toC y₀ - w‖ ≤ 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have key : ∀ t : ℝ, |((⌊t + 1 / 2⌋ : ℤ) : ℝ) - t| ≤ 1 / 2 := by
      intro t
      have p := Int.floor_le (t + 1 / 2)
      have q := Int.lt_floor_add_one (t + 1 / 2)
      rw [abs_le]; constructor <;> linarith
    have a : |(toC y₀ - w).re| ≤ 1 / 2 := by simpa [toC, hy, siteOf] using key w.re
    have b : |(toC y₀ - w).im| ≤ 1 / 2 := by simpa [toC, hy, siteOf] using key w.im
    linarith
  have hwn : ‖w‖ = G.r + 2 * G.D := by
    rw [hw, norm_mul, Complex.norm_real, hν, mul_one, Real.norm_of_nonneg (by linarith)]
  have hyn : G.r + 2 * G.D - 1 ≤ zdNorm y₀ := by
    rw [zdNorm_eq_norm]
    have := norm_sub_norm_le w (toC y₀)
    rw [norm_sub_rev] at this
    linarith
  have hv : G.v y₀ = 0 := by
    by_contra h
    have hA := (deviationBasic_holds G).2.2.1 y₀ (Nat.pos_of_ne_zero h)
    have := (deviationBasic_holds G).1 y₀ hA
    linarith
  have hdist : zdNorm (x - y₀) ≤ (S + 3) * G.D := by
    rw [zdNorm_eq_norm, toC_sub']
    have e : toC x - toC y₀ = (toC x - (G.r : ℂ) * ν) - ((2 * G.D : ℝ) : ℂ) * ν - (toC y₀ - w) := by
      rw [hw]; push_cast; ring
    have h2 : ‖((2 * G.D : ℝ) : ℂ) * ν‖ = 2 * G.D := by
      rw [norm_mul, Complex.norm_real, hν, mul_one, Real.norm_of_nonneg (by linarith)]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (toC x - (G.r : ℂ) * ν) (((2 * G.D : ℝ) : ℂ) * ν)
    linarith
  have hz0 : 0 ≤ zdNorm (x - y₀) := Real.sqrt_nonneg _
  have hfar : 3 * zdNorm (x - y₀) + 10 < zdNorm y₀ := by
    have e : 3 * (S + 4) * G.D = 3 * ((S + 3) * G.D) + 3 * G.D := by ring
    linarith
  have h := hq G.n hn G.A G.v G.isAgg x y₀ hv hfar
  have e : G.U x = (G.v x : ℝ) / 4 := rfl
  rw [e]
  refine h.trans ?_
  exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hz0 hdist 2) (sq_nonneg _)
    (le_trans zero_le_one (le_max_right _ _))

end LimitBounds

open LimitBounds Harmonic in
/-- **Bounds and equicontinuity** of the rescaled functions. -/
theorem LimitBounds_holds : LimitBounds := by
  intro G ν hB R
  obtain ⟨Cg, hCg, hg⟩ := gradient
  obtain ⟨CU, hCU, n₀, hU⟩ := U_bound
  set R' := max R 0 with hR'
  have hR0 : 0 ≤ R' := le_max_right _ _
  set S : ℝ := 2 * R' + 4 with hS
  have hS0 : 0 ≤ S := by positivity
  set CD : ℝ := Cg * (CU * (S + 3) ^ 2 + 5) with hCD
  refine ⟨2 * CD, CU * (S + 3) ^ 2, ?_⟩
  have hsmall : (0 : ℝ) < 1 / (3 * (S + 4) + 1) := div_pos one_pos (by positivity)
  filter_upwards [hB.small.eventually_lt_const hsmall, hB.large.eventually_ge_atTop (n₀ : ℝ)] with k hk hk2
  set g := G k with hgk
  set n := ν k with hnk
  have hn : ‖n‖ = 1 := hB.unit k
  have hD := Limit.hundred_le_D g
  have hD0 : 0 < g.D := by linarith
  have hr0 := Limit.r_pos g
  have hrD : (3 * (S + 4) + 1) * g.D ≤ g.r := by
    rw [div_lt_iff₀ hr0, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)] at hk
    linarith
  have hr3 : 3 * (S + 4) * g.D ≤ g.r := by nlinarith
  have hnn : n₀ ≤ g.n := by
    have h1 : g.D ≤ g.r := by nlinarith
    have h2 : g.r ^ 2 = g.n / Real.pi := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) Real.pi_pos.le)
    have h3 : g.r ^ 2 ≤ g.n := h2 ▸ div_le_self (Nat.cast_nonneg _) (by linarith [Real.pi_gt_three])
    have h4 : g.r ≤ g.r ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    have : (n₀ : ℝ) ≤ g.n := by linarith
    exact_mod_cast this
  have hUS : ∀ x : Z2, ‖toC x - (g.r : ℂ) * n‖ ≤ S * g.D → 0 ≤ g.U x ∧ g.U x ≤ CU * ((S + 3) * g.D) ^ 2 :=
    hU g n hn S hS0 hnn hr3
  -- first differences
  have hdiff : ∀ x : Z2, ‖toC x - (g.r : ℂ) * n‖ ≤ (2 * R' + 3) * g.D → ∀ i, |diff g.U i x| ≤ CD * g.D := by
    intro x hx i
    have hball : ∀ y ∈ latBall (toC x) g.D, |lap g.U y| ≤ 5 ∧ |g.U y| ≤ CU * ((S + 3) * g.D) ^ 2 := by
      intro y hy
      have hy1 : ‖toC y - (g.r : ℂ) * n‖ ≤ S * g.D := by
        have a := mem_latBall.1 hy
        have b := norm_sub_le_norm_sub_add_norm_sub (toC y) (toC x) ((g.r : ℂ) * n)
        have e : S * g.D = g.D + (2 * R' + 3) * g.D := by rw [hS]; ring
        linarith
      have hy0 : y ≠ 0 := by
        intro h
        have e : toC y = 0 := by rw [h]; apply Complex.ext <;> simp [toC]
        rw [e, zero_sub, norm_neg, norm_mul, Complex.norm_real, hn, mul_one, Real.norm_of_nonneg hr0.le] at hy1
        nlinarith
      refine ⟨abs_lap_U g y hy0, ?_⟩
      rw [abs_of_nonneg (hUS y hy1).1]
      exact (hUS y hy1).2
    have e : diff g.U i x = sdiff (![0, 1] i) g.U x := by
      have : unitStep i = step (![0, 1] i) := by
        fin_cases i <;> funext j <;> fin_cases j <;> simp [unitStep, step]
      rw [diff, sdiff, this]
    rw [e]
    refine (hg g.D 5 _ x g.U (by linarith) hball _).trans (le_of_eq ?_)
    rw [hCD]
    field_simp
  have hframe : ∀ z : ℂ, ‖z‖ ≤ R → ‖frame g.r g.D n z - (g.r : ℂ) * n‖ ≤ R' * g.D := by
    intro z hz
    have e : frame g.r g.D n z - (g.r : ℂ) * n = n * (Complex.I * g.D * z) := by
      rw [frame]; ring
    rw [e, norm_mul, norm_mul, norm_mul, hn, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hD0.le, one_mul,
      one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hz.trans (le_max_left _ _)) hD0.le
  have hD2 : 0 < g.D ^ 2 := pow_pos hD0 2
  refine ⟨fun z hz => ?_, fun z z' hz hz' => ?_⟩
  · have h := interp_mem g.U (frame g.r g.D n z) 0 (CU * ((S + 3) * g.D) ^ 2) fun x hx => by
      refine hUS x ?_
      have a := norm_sub_le_norm_sub_add_norm_sub (toC x) (frame g.r g.D n z) ((g.r : ℂ) * n)
      have b := hframe z hz
      have c : 0 ≤ R' * g.D := mul_nonneg hR0 hD0.le
      have e : S * g.D = R' * g.D + R' * g.D + 4 * g.D := by rw [hS]; ring
      linarith
    refine ⟨div_nonneg h.1 hD2.le, ?_⟩
    rw [rescaled, div_le_iff₀ hD2]
    exact h.2.trans (le_of_eq (by ring))
  · have h := interp_lipschitz g.U ((g.r : ℂ) * n) (R' * g.D) (CD * g.D) (fun x hx i => by
      refine hdiff x (hx.trans ?_) i
      have e : (2 * R' + 3) * g.D = 2 * (R' * g.D) + 3 * g.D := by ring
      linarith) _ _ (hframe z hz) (hframe z' hz')
    have e : ‖frame g.r g.D n z - frame g.r g.D n z'‖ = g.D * ‖z - z'‖ := by
      have : frame g.r g.D n z - frame g.r g.D n z' = n * (Complex.I * g.D * (z - z')) := by
        rw [frame, frame]; ring
      rw [this, norm_mul, norm_mul, norm_mul, hn, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hD0.le,
        one_mul, one_mul]
    rw [e] at h
    rw [rescaled, rescaled, div_sub_div_same, abs_div, abs_of_pos hD2, div_le_iff₀ hD2]
    exact h.trans (le_of_eq (by ring))

end AlignedRotor
