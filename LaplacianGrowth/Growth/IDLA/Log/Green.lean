import LaplacianGrowth.Growth.IDLA.Log.Statements
import LaplacianGrowth.Growth.IDLA.Product
import LaplacianGrowth.Growth.IDLA.InnerBound
import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Potential.Polya
import LaplacianGrowth.Divisible.FiniteVolume

/-!
The Green function of a ball: its maximum and the sum of its squares.

The maximum is the value at the pole, which is compared with the value at the centre of a ball of twice the radius. The
sum of squares is a weighted sum of return probabilities to the pole. A return at time `t` needs survival for `t / 3`
steps at both ends, which gives the factor `(R + 1 - |z|) ^ 2`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

namespace Green

open Digraph KilledGreen

variable {d : ℕ}

lemma kP_ne_top (A : Set (Fin d → ℤ)) (n : ℕ) (x y : Fin d → ℤ) : kP d A n x y ≠ ⊤ := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  exact measure_ne_top _ _

/-- The Markov property of the killed walk. -/
lemma kP_add (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) (j l : ℕ) (x y : Fin d → ℤ) :
    kP d A (j + l) x y = ∑ v ∈ hA.toFinset, kP d A j x v * kP d A l v y := by
  have h := FiniteVolume.killedProb_add (zd d) (zd_isSimple d) (fun _ => show 1 ≤ 2 * d by omega) hA j l x y
  have e : ∀ n a b, FiniteVolume.killedProb (zd d) A n a b = (kP d A n a b).toReal := fun _ _ _ => rfl
  simp only [e, ← ENNReal.toReal_mul] at h
  rw [← ENNReal.toReal_sum fun v _ => ENNReal.mul_ne_top (kP_ne_top _ _ _ _) (kP_ne_top _ _ _ _)] at h
  exact (ENNReal.toReal_eq_toReal_iff' (kP_ne_top _ _ _ _)
    (ENNReal.sum_ne_top.2 fun v _ => ENNReal.mul_ne_top (kP_ne_top _ _ _ _) (kP_ne_top _ _ _ _))).1 h

/-- The sum of squares as a weighted sum of return probabilities. -/
lemma sum_sq_eq (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) (z : Fin d → ℤ) :
    ∑ y ∈ hA.toFinset, zdKilledGreen d A z y ^ 2
      = ((2 * d : ℝ≥0∞)⁻¹) ^ 2 * ∑' n : ℕ, ((n : ℝ≥0∞) + 1) * kP d A n z z := by
  have h1 : ∀ y, zdKilledGreen d A z y ^ 2
      = ((2 * d : ℝ≥0∞)⁻¹) ^ 2 * ∑' p : ℕ × ℕ, kP d A p.1 z y * kP d A p.2 y z := fun y => by
    have e : ∑' n, kP d A n z y = ∑' n, kP d A n y z := tsum_congr fun n => kP_symm hd A n z y
    rw [zdKilledGreen_eq_tsum, mul_pow, sq (∑' n, kP d A n z y)]
    nth_rw 2 [e]
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    simp only [ENNReal.tsum_mul_left]
  simp only [h1]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  congr 1
  have h2 : ∀ p : ℕ × ℕ, ∑ y ∈ hA.toFinset, kP d A p.1 z y * kP d A p.2 y z = kP d A (p.1 + p.2) z z :=
    fun p => (kP_add hd hA _ _ _ _).symm
  simp only [h2]
  rw [← Equiv.tsum_eq Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (fun p : ℕ × ℕ => kP d A (p.1 + p.2) z z),
    ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  have h3 : ∀ p : Finset.HasAntidiagonal.antidiagonal n,
      kP d A ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨n, p⟩).1
        + (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨n, p⟩).2) z z = kP d A n z z := fun p => by
    have e : (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨n, p⟩).1
        + (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨n, p⟩).2 = n :=
      Finset.HasAntidiagonal.mem_antidiagonal.1 p.2
    rw [e]
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.Nat.card_antidiagonal, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

/-- A return at time `t ≥ 3`: survival for `t / 3` steps at both ends and a point mass bound in between. -/
lemma return_le (hd : 1 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ (A : Set (Fin d → ℤ)), A.Finite → ∀ (z : Fin d → ℤ) (t : ℕ),
    3 ≤ t → (kP d A t z z).toReal ≤ K * (t : ℝ) ^ (-(d : ℝ) / 2)
      * (driverLaw {ω | ((t / 3 : ℕ) : ℕ∞) < hitTime Aᶜ ((zd d).walkPath z ω)}).toReal ^ 2 := by
  obtain ⟨C, hC⟩ := Polya.point_mass_bound hd
  refine ⟨(|C| + 1) * (3 : ℝ) ^ ((d : ℝ) / 2), by positivity, fun A hA z t ht => ?_⟩
  set q := t / 3 with hq
  set m := t - 2 * q with hm
  have hm1 : 1 ≤ m := by omega
  have htm : t = q + (m + q) := by omega
  have hm3 : (t : ℝ) / 3 ≤ m := by
    have : t ≤ 3 * m := by omega
    have : (t : ℝ) ≤ 3 * m := by exact_mod_cast this
    linarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  set M : ℝ := (|C| + 1) * (3 : ℝ) ^ ((d : ℝ) / 2) * (t : ℝ) ^ (-(d : ℝ) / 2) with hM
  have hM0 : 0 ≤ M := by positivity
  have hpt : ∀ v w, kP d A m v w ≤ ENNReal.ofReal M := fun v w => by
    haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
    have h1 : kP d A m v w ≤ driverLaw {ω | (zd d).walkPath 0 ω m = w - v} := by
      refine measure_mono fun ω hω => ?_
      have h2 := KilledGreenFacts.walkPath_add 0 v ω m
      rw [zero_add] at h2
      show (zd d).walkPath 0 ω m = w - v
      rw [← hω.1, h2, add_sub_cancel_right]
    refine h1.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hM0).2 ((hC m hm1 _).trans ?_))
    have h3 : (m : ℝ) ^ (-(d : ℝ) / 2) ≤ (3 : ℝ) ^ ((d : ℝ) / 2) * (t : ℝ) ^ (-(d : ℝ) / 2) := by
      have h4 : (m : ℝ) ^ (-(d : ℝ) / 2) ≤ ((t : ℝ) / 3) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hm3
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg d)) zero_le_two)
      refine h4.trans_eq ?_
      rw [Real.div_rpow ht0.le (by norm_num), neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul,
        mul_comm]
    calc C * (m : ℝ) ^ (-(d : ℝ) / 2) ≤ (|C| + 1) * (m : ℝ) ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (|C| + 1) * ((3 : ℝ) ^ ((d : ℝ) / 2) * (t : ℝ) ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = M := by rw [hM, mul_assoc]
  set S : ℝ≥0∞ := driverLaw {ω | (q : ℕ∞) < hitTime Aᶜ ((zd d).walkPath z ω)} with hS
  have hsum : ∑ v ∈ hA.toFinset, kP d A q z v ≤ S := by
    rw [hS, ← KilledGreenFacts.tsum_kP_eq]
    exact ENNReal.sum_le_tsum _
  have hmain : kP d A t z z ≤ ENNReal.ofReal M * S ^ 2 := by
    have e : kP d A t z z = ∑ v ∈ hA.toFinset, kP d A q z v *
        ∑ w ∈ hA.toFinset, kP d A m v w * kP d A q w z := by
      conv_lhs => rw [htm]
      rw [kP_add hd hA]
      exact Finset.sum_congr rfl fun v _ => by rw [kP_add hd hA]
    have hin : ∀ v, ∑ w ∈ hA.toFinset, kP d A m v w * kP d A q w z ≤ ENNReal.ofReal M * S := fun v => by
      calc ∑ w ∈ hA.toFinset, kP d A m v w * kP d A q w z ≤ ∑ w ∈ hA.toFinset, ENNReal.ofReal M * kP d A q z w :=
            Finset.sum_le_sum fun w _ => by
              rw [kP_symm hd A q w z]
              exact mul_le_mul_left (hpt v w) _
        _ = ENNReal.ofReal M * ∑ w ∈ hA.toFinset, kP d A q z w := (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal M * S := mul_le_mul_right hsum _
    rw [e]
    calc ∑ v ∈ hA.toFinset, kP d A q z v * ∑ w ∈ hA.toFinset, kP d A m v w * kP d A q w z
        ≤ ∑ v ∈ hA.toFinset, kP d A q z v * (ENNReal.ofReal M * S) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_right (hin v) _
      _ = (∑ v ∈ hA.toFinset, kP d A q z v) * (ENNReal.ofReal M * S) := (Finset.sum_mul _ _ _).symm
      _ ≤ S * (ENNReal.ofReal M * S) := mul_le_mul_left hsum _
      _ = ENNReal.ofReal M * S ^ 2 := by ring
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hStop : S ≠ ⊤ := measure_ne_top _ _
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hStop)) hmain
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0, ENNReal.toReal_pow] at h

/-- The sum of `t ^ (-d / 2)` up to time `R ^ 2` is at most a constant times the logarithmic factor. -/
lemma sum_rpow_le (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
    ∑ t ∈ Finset.Icc 1 ⌊R ^ 2⌋₊, (t : ℝ) ^ (-(d : ℝ) / 2) ≤ C * idlaLogFactor d R := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · refine ⟨3, by norm_num, fun R hR => ?_⟩
    set M := ⌊R ^ 2⌋₊ with hM
    have hR2 : (4 : ℝ) ≤ R ^ 2 := by nlinarith
    have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
    have hMR : (M : ℝ) ≤ R ^ 2 := Nat.floor_le (by positivity)
    have h1 : ∑ t ∈ Finset.Icc 1 M, (t : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) = (harmonic M : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
    have he := Real.exp_pos 1
    have hlog1 : 1 ≤ Real.log (Real.exp 1 + R) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith
    have hlogM : Real.log M ≤ 2 * Real.log (Real.exp 1 + R) := by
      refine (Real.log_le_log (by exact_mod_cast hM1) hMR).trans ?_
      rw [Real.log_pow]
      push_cast
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) zero_le_two
    have hℓ : idlaLogFactor 2 R = Real.log (Real.exp 1 + R) := if_pos rfl
    rw [h1, hℓ]
    linarith [harmonic_le_one_add_log M]
  · have hs : Summable fun t : ℕ => (t : ℝ) ^ (-(3 / 2) : ℝ) := Real.summable_nat_rpow.2 (by norm_num)
    refine ⟨(∑' t : ℕ, (t : ℝ) ^ (-(3 / 2) : ℝ)) + 1, ?_, fun R _ => ?_⟩
    · have : 0 ≤ ∑' t : ℕ, (t : ℝ) ^ (-(3 / 2) : ℝ) := tsum_nonneg fun t => Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith
    · have hℓ : idlaLogFactor d R = 1 := if_neg (by omega)
      have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      have h1 : ∑ t ∈ Finset.Icc 1 ⌊R ^ 2⌋₊, (t : ℝ) ^ (-(d : ℝ) / 2)
          ≤ ∑ t ∈ Finset.Icc 1 ⌊R ^ 2⌋₊, (t : ℝ) ^ (-(3 / 2) : ℝ) :=
        Finset.sum_le_sum fun t ht => Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (Finset.mem_Icc.1 ht).1) (by linarith)
      have h2 := hs.sum_le_tsum (Finset.Icc 1 ⌊R ^ 2⌋₊) fun t _ => Real.rpow_nonneg (Nat.cast_nonneg t) _
      rw [hℓ, mul_one]
      linarith

/-- The weighted sum of the return probabilities up to a time `N`. -/
lemma sum_return_le (hd : 2 ≤ d) (surv : LogSurvivalStatement) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
    ∀ z ∈ zdBall d R, ∀ N : ℕ, ∑ t ∈ Finset.range N, ((t : ℝ) + 1) * (kP d (zdBall d R) t z z).toReal
      ≤ C * (R + 1 - zdNorm z) ^ 2 * idlaLogFactor d R := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨K, hK, hret⟩ := return_le (d := d) hd1
  obtain ⟨S, hS, hsum⟩ := sum_rpow_le (d := d) hd
  set c : ℝ := 4 * d + 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨6 + 10 * K * c ^ 2 * S + 900 * K, by positivity, fun R hR z hz N => ?_⟩
  set s : ℝ := R + 1 - zdNorm z with hs
  have hzR : zdNorm z < R := hz
  have hs1 : 1 ≤ s := by linarith
  have hℓ1 : 1 ≤ idlaLogFactor d R := one_le_idlaLogFactor d (by linarith)
  set M := ⌊R ^ 2⌋₊ with hM
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  set a : ℕ → ℝ := fun t => if t ∈ Finset.range 3 then (t : ℝ) + 1 else 0 with ha
  set b : ℕ → ℝ := fun t => if t ∈ Finset.Icc 1 M then 10 * K * c ^ 2 * s ^ 2 * (t : ℝ) ^ (-(d : ℝ) / 2) else 0 with hb
  set e : ℕ → ℝ := fun t => if t ∈ Finset.Ioo M N then 450 * K * R ^ 2 * s ^ 2 * ((t : ℝ) ^ 2)⁻¹ else 0 with he
  have ha0 : ∀ t, 0 ≤ a t := fun t => by
    simp only [ha]
    split_ifs
    · positivity
    · exact le_rfl
  have hb0 : ∀ t, 0 ≤ b t := fun t => by
    simp only [hb]
    split_ifs
    · positivity
    · exact le_rfl
  have he0 : ∀ t, 0 ≤ e t := fun t => by
    simp only [he]
    split_ifs
    · positivity
    · exact le_rfl
  have hpt : ∀ t ∈ Finset.range N, ((t : ℝ) + 1) * (kP d (zdBall d R) t z z).toReal ≤ a t + b t + e t := by
    intro t htN
    have hp0 : 0 ≤ (kP d (zdBall d R) t z z).toReal := ENNReal.toReal_nonneg
    rcases lt_or_ge t 3 with ht | ht
    · have hp1 : (kP d (zdBall d R) t z z).toReal ≤ 1 := by
        haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
      have e1 : a t = (t : ℝ) + 1 := if_pos (Finset.mem_range.2 ht)
      have := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1) hp1
      linarith [hb0 t, he0 t]
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    set q := t / 3 with hq
    have hq1 : 1 ≤ q := by omega
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have htq : (t : ℝ) ≤ 5 * q := by exact_mod_cast (by omega : t ≤ 5 * q)
    have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
    obtain ⟨h1, h2⟩ := surv d hd1 R (by linarith) z hz q hq1
    have hr := hret _ (PolynomialGrowth.finite_zdBall (d := d) R) z t ht
    set P := (driverLaw {ω | (q : ℕ∞) < hitTime (zdBall d R)ᶜ ((zd d).walkPath z ω)}).toReal with hP
    have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
    set w : ℝ := (t : ℝ) ^ (-(d : ℝ) / 2) with hw
    have hw0 : 0 ≤ w := Real.rpow_nonneg ht0.le _
    have hmain : ((t : ℝ) + 1) * (kP d (zdBall d R) t z z).toReal ≤ 2 * t * (K * w * P ^ 2) :=
      mul_le_mul (by linarith) hr hp0 (by positivity)
    rcases le_or_gt t M with htM | htM
    · have hsq : P ^ 2 ≤ 5 * c ^ 2 * s ^ 2 / t := by
        have h3 := pow_le_pow_left₀ hP0 h1 2
        rw [div_pow, Real.sq_sqrt hq0.le] at h3
        refine h3.trans ?_
        rw [div_le_div_iff₀ hq0 ht0]
        have := mul_le_mul_of_nonneg_left htq (sq_nonneg (c * s))
        linear_combination this
      have e1 : b t = 10 * K * c ^ 2 * s ^ 2 * w := if_pos (Finset.mem_Icc.2 ⟨by omega, htM⟩)
      have h4 : 2 * t * (K * w * P ^ 2) ≤ 2 * t * (K * w * (5 * c ^ 2 * s ^ 2 / t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (mul_nonneg hK.le hw0)) (by positivity)
      have e2 : 2 * t * (K * w * (5 * c ^ 2 * s ^ 2 / t)) = b t := by
        rw [e1]
        field_simp
        ring
      linarith [ha0 t, he0 t]
    · have hsq : P ^ 2 ≤ 225 * R ^ 2 * s ^ 2 / t ^ 2 := by
        have h3 : P ≤ 15 * R * s / t := by
          refine h2.trans ?_
          rw [div_le_div_iff₀ hq0 ht0]
          have := mul_le_mul_of_nonneg_left htq (show 0 ≤ 3 * R * s from mul_nonneg (by linarith) (by linarith))
          linear_combination this
        refine (pow_le_pow_left₀ hP0 h3 2).trans (le_of_eq ?_)
        ring
      have e1 : e t = 450 * K * R ^ 2 * s ^ 2 * ((t : ℝ) ^ 2)⁻¹ :=
        if_pos (Finset.mem_Ioo.2 ⟨htM, Finset.mem_range.1 htN⟩)
      have hw1 : w ≤ 1 / t := by
        rw [one_div, ← Real.rpow_neg_one]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have h4 : 2 * t * (K * w * P ^ 2) ≤ 2 * t * (K * (1 / t) * (225 * R ^ 2 * s ^ 2 / t ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hw1 hK.le) hsq (sq_nonneg _) ?_)
          (by positivity)
        exact mul_nonneg hK.le (by positivity)
      have e2 : 2 * t * (K * (1 / t) * (225 * R ^ 2 * s ^ 2 / t ^ 2)) = e t := by
        rw [e1]
        field_simp
        ring
      linarith [ha0 t, hb0 t]
  have hres : ∀ (f : ℕ → ℝ) (T : Finset ℕ), (∀ t ∈ T, 0 ≤ f t) →
      ∑ t ∈ Finset.range N, (if t ∈ T then f t else 0) ≤ ∑ t ∈ T, f t := fun f T hf => by
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun t ht _ => hf t ht
  have hA : ∑ t ∈ Finset.range N, a t ≤ 6 := by
    refine (hres _ _ fun t _ => by positivity).trans (le_of_eq ?_)
    norm_num [Finset.sum_range_succ]
  have hB : ∑ t ∈ Finset.range N, b t ≤ 10 * K * c ^ 2 * s ^ 2 * (S * idlaLogFactor d R) := by
    refine (hres _ _ fun t _ => by positivity).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum R hR) (by positivity)
  have hE : ∑ t ∈ Finset.range N, e t ≤ 900 * K * s ^ 2 := by
    refine (hres _ _ fun t _ => by positivity).trans ?_
    rw [← Finset.mul_sum]
    have h1 : ∑ t ∈ Finset.Ioo M N, ((t : ℝ) ^ 2)⁻¹ ≤ 2 / R ^ 2 :=
      (sum_Ioo_inv_sq_le M N).trans (div_le_div_of_nonneg_left zero_le_two hR2 (Nat.lt_floor_add_one _).le)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    have : R ≠ 0 := by positivity
    field_simp
    ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsℓ : 1 ≤ s ^ 2 * idlaLogFactor d R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs1) hℓ1
  have h6 : (6 : ℝ) ≤ 6 * (s ^ 2 * idlaLogFactor d R) := by linarith
  have h9 : 900 * K * s ^ 2 ≤ 900 * K * s ^ 2 * idlaLogFactor d R :=
    le_mul_of_one_le_right (by positivity) hℓ1
  linear_combination hA + hB + hE + h6 + h9

end Green

/-- The Green function of a ball is at most a constant times the logarithmic factor, and the sum of its squares at most
a constant times `(R + 1 - |z|) ^ 2` times that factor. -/
theorem logGreen_of (surv : LogSurvivalStatement) : LogGreenStatement := by
  intro d hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨K, hK, hball⟩ := IDLA.killedGreen_ball_two_mul_le (d := d) hd
  obtain ⟨C, hC, hret⟩ := Green.sum_return_le (d := d) hd surv
  refine ⟨max K C, lt_of_lt_of_le hC (le_max_right _ _), fun R hR z hz => ?_⟩
  have hfin := PolynomialGrowth.finite_zdBall (d := d) R
  have hℓ0 : 0 ≤ idlaLogFactor d R := zero_le_one.trans (one_le_idlaLogFactor d (by linarith))
  refine ⟨fun x => ?_, ?_⟩
  · have h1 := IDLA.killedGreen_toReal_le_pole hd1 hfin.toFinset z x
    rw [hfin.coe_toFinset] at h1
    have hsub : zdBall d R ⊆ {v | v - z ∈ zdBall d (2 * R)} := fun v (hv : zdNorm v < R) => by
      have h : zdNorm (v - z) ≤ zdNorm v + zdNorm z := by
        have e : zdToEuc d (v - z) = zdToEuc d v - zdToEuc d z := by
          ext i
          simp [zdToEuc]
        simp only [DivisibleScaling.AbelianBall.zdNorm_eq_norm_zdToEuc, e]
        exact norm_sub_le _ _
      have hzR : zdNorm z < R := hz
      exact show zdNorm (v - z) < 2 * R by linarith
    have hfin2 : {v : Fin d → ℤ | v - z ∈ zdBall d (2 * R)}.Finite :=
      (PolynomialGrowth.finite_zdBall (d := d) (2 * R)).preimage sub_left_injective.injOn
    have htr := KilledGreenFacts.killedGreen_translate (zdBall d (2 * R)) z 0 0
    rw [zero_add] at htr
    have h2 := KilledGreenFacts.killedGreen_toReal_mono hd1 hsub hfin2 z z
    rw [htr] at h2
    exact (h1.trans (h2.trans (hball R (by linarith)))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ0)
  · set X : ℝ := C * (R + 1 - zdNorm z) ^ 2 * idlaLogFactor d R with hX
    have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) hℓ0
    have htsum : ∑' n : ℕ, ((n : ℝ≥0∞) + 1) * KilledGreen.kP d (zdBall d R) n z z ≤ ENNReal.ofReal X := by
      refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
      have hne : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) * KilledGreen.kP d (zdBall d R) n z z ≠ ⊤ := fun n =>
        ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
          (Green.kP_ne_top _ _ _ _)
      rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.sum_ne_top.2 fun n _ => hne n) hX0,
        ENNReal.toReal_sum fun n _ => hne n]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ => ?_) (hret R hR z hz N)
      rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one]
    have hc1 : ((2 * d : ℝ≥0∞)⁻¹) ^ 2 ≤ 1 := by
      refine pow_le_one₀ zero_le (ENNReal.inv_le_one.2 ?_)
      exact_mod_cast (show 1 ≤ 2 * d by omega)
    have hsq : ∑ y ∈ bF d R, zdKilledGreen d (zdBall d R) z y ^ 2 ≤ ENNReal.ofReal X := by
      rw [show bF d R = hfin.toFinset from rfl, Green.sum_sq_eq hd1 hfin z]
      exact (mul_le_of_le_one_left zero_le hc1).trans htsum
    have htop : ∀ y ∈ bF d R, zdKilledGreen d (zdBall d R) z y ^ 2 ≠ ⊤ := fun y _ =>
      ENNReal.pow_ne_top (KilledGreen.killedGreen_lt_top hd1 _ hfin z y).ne
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq
    rw [ENNReal.toReal_sum htop, ENNReal.toReal_ofReal hX0] at h
    simp only [ENNReal.toReal_pow] at h
    refine h.trans ?_
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hℓ0

end LaplacianGrowth.IDLALog
