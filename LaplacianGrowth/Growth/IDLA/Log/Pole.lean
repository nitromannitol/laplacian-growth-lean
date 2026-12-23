import LaplacianGrowth.Growth.IDLA.Log.Statements
import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Growth.DivisibleScaling.ExercisesSupport

/-!
The Green function of a ball with its pole just beyond a given site `z`.

For `|z|` close to `r + m` the pole `w` is a site next to `z + m z / |z|`, and the ball has radius `r + 5m`. The value
at the origin and the lower bound near `z` come from the estimates of the Green function of a ball, the sum of squares
from the estimate with an arbitrary pole, and the lower bound of the sum over a smaller ball from the mean value
property of the divisible sandpile.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

namespace Pole

open Digraph DivisibleScaling DivisibleScaling.AbelianBall

variable {d : ℕ}

lemma zdToEuc_add (x y : Fin d → ℤ) : zdToEuc d (x + y) = zdToEuc d x + zdToEuc d y := by
  ext i
  simp [zdToEuc]

lemma zdToEuc_sub (x y : Fin d → ℤ) : zdToEuc d (x - y) = zdToEuc d x - zdToEuc d y := by
  ext i
  simp [zdToEuc]

lemma norm_add (x y : Fin d → ℤ) : zdNorm (x + y) ≤ zdNorm x + zdNorm y := by
  simp only [zdNorm_eq_norm_zdToEuc, zdToEuc_add]
  exact norm_add_le _ _

lemma norm_sub (x y : Fin d → ℤ) : zdNorm (x - y) ≤ zdNorm x + zdNorm y := by
  simp only [zdNorm_eq_norm_zdToEuc, zdToEuc_sub]
  exact norm_sub_le _ _

lemma norm_sub_comm' (x y : Fin d → ℤ) : zdNorm (x - y) = zdNorm (y - x) := by
  simp only [zdNorm_eq_norm_zdToEuc, zdToEuc_sub]
  exact norm_sub_rev _ _

lemma norm_zero' : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]

lemma norm_single (j : Fin d) : zdNorm (Pi.single j 1 : Fin d → ℤ) = 1 := by
  unfold zdNorm
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- A neighbour is at distance at most one. -/
lemma norm_le_head (y : Fin d → ℤ) (i : Fin ((zd d).deg y)) : zdNorm y ≤ zdNorm ((zd d).head y i) + 1 := by
  have hi : i.val < 2 * d := i.isLt
  by_cases h : i.val < d
  · have e : (zd d).head y i = y + Pi.single ⟨i.val, h⟩ 1 := dif_pos h
    have := norm_sub (y + Pi.single ⟨i.val, h⟩ 1) (Pi.single ⟨i.val, h⟩ 1)
    rwa [add_sub_cancel_right, norm_single, ← e] at this
  · have e : (zd d).head y i = y - Pi.single ⟨i.val - d, by omega⟩ 1 := dif_neg h
    have := norm_add (y - Pi.single ⟨i.val - d, by omega⟩ 1) (Pi.single ⟨i.val - d, by omega⟩ 1)
    rwa [sub_add_cancel, norm_single, ← e] at this

/-- The choice of the pole: a site next to `z + m z / |z|`. -/
lemma exists_pole (hd : 1 ≤ d) {r m : ℝ} (hm : 4 * Real.sqrt d ≤ m) (hr : 10 * m ≤ r) (z : Fin d → ℤ)
    (hz1 : r + m ≤ zdNorm z) (hz2 : zdNorm z < r + m + 1) :
    ∃ w : Fin d → ℤ, r + 15 * m / 8 ≤ zdNorm w ∧ zdNorm w ≤ r + 3 * m ∧ 7 * m / 8 ≤ zdNorm (w - z) ∧
      zdNorm (w - z) ≤ 9 * m / 8 := by
  have hsd : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hm4 : 4 ≤ m := by linarith
  have hz0 : 0 < zdNorm z := by linarith
  set t : ℝ := 1 + m / zdNorm z with ht
  have ht0 : 0 ≤ t := by have := div_nonneg (by linarith : (0 : ℝ) ≤ m) hz0.le; linarith
  set w : Fin d → ℤ := fun i => round (t * (z i : ℝ)) with hw
  have he : ‖zdToEuc d w - t • zdToEuc d z‖ ≤ Real.sqrt d / 2 := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hi : ∀ i : Fin d, ‖(zdToEuc d w - t • zdToEuc d z) i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun i => by
      have e : (zdToEuc d w - t • zdToEuc d z) i = (round (t * (z i : ℝ)) : ℝ) - t * (z i : ℝ) := by
        simp [zdToEuc, hw]
      rw [e, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_sub_comm]
      exact abs_sub_round _
    refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow (Real.sqrt d),
      Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  have h1 : ‖t • zdToEuc d z‖ = zdNorm z + m := by
    rw [norm_smul, Real.norm_of_nonneg ht0, ← zdNorm_eq_norm_zdToEuc, ht]
    field_simp
  have h2 : ‖(m / zdNorm z) • zdToEuc d z‖ = m := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hz0.le), ← zdNorm_eq_norm_zdToEuc]
    field_simp
  have hA := (abs_norm_sub_norm_le (zdToEuc d w) (t • zdToEuc d z)).trans he
  have hB : |‖zdToEuc d (w - z)‖ - ‖(m / zdNorm z) • zdToEuc d z‖| ≤ Real.sqrt d / 2 := by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq_of_le (congrArg _ ?_) he)
    rw [zdToEuc_sub, ht, add_smul, one_smul, sub_sub]
  rw [h1, ← zdNorm_eq_norm_zdToEuc, abs_le] at hA
  rw [h2, ← zdNorm_eq_norm_zdToEuc, abs_le] at hB
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · linarith [hA.1]
  · linarith [hA.2]
  · linarith [hB.1]
  · linarith [hB.2]

lemma rpow_neg_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

lemma inv_pow_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    (a ^ (n + 1))⁻¹ - (b ^ (n + 1))⁻¹ ≤ (n + 1) * (b - a) * (a ^ (n + 2))⁻¹ := by
  have hb : 0 < b := ha.trans_le hab
  have h : b ^ (n + 1) - a ^ (n + 1) ≤ (b - a) * (n + 1) * b ^ n := by
    have := abs_pow_sub_pow_le b a (n + 1)
    rw [abs_of_nonneg (sub_nonneg.2 hab), abs_of_pos ha, abs_of_pos hb, max_eq_left hab, Nat.add_sub_cancel] at this
    push_cast at this
    exact (le_abs_self _).trans this
  have ha1 := pow_pos ha (n + 1)
  have hb1 := pow_pos hb (n + 1)
  rw [inv_sub_inv ha1.ne' hb1.ne', ← div_eq_mul_inv, div_le_div_iff₀ (mul_pos ha1 hb1) (pow_pos ha _)]
  calc (b ^ (n + 1) - a ^ (n + 1)) * a ^ (n + 2) ≤ ((b - a) * (n + 1) * b ^ n) * a ^ (n + 2) :=
        mul_le_mul_of_nonneg_right h (pow_pos ha _).le
    _ = ((n + 1) * (b - a) * (a ^ (n + 1) * b ^ n)) * a := by ring
    _ ≤ ((n + 1) * (b - a) * (a ^ (n + 1) * b ^ n)) * b := by
        refine mul_le_mul_of_nonneg_left hab (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hab)) ?_)
        exact (mul_pos ha1 (pow_pos hb n)).le
    _ = (n + 1) * (b - a) * (a ^ (n + 1) * b ^ (n + 1)) := by ring

/-- The value at the origin. -/
lemma green_zero_le (hd : 2 ≤ d) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ r m : ℝ, 1 ≤ m → 10 * m ≤ r → ∀ w : Fin d → ℤ,
    r ≤ zdNorm w → zdNorm w < r + 5 * m → r + 5 * m - zdNorm w ≤ 4 * m →
      (zdKilledGreen d (zdBall d (r + 5 * m)) 0 w).toReal ≤ C₁ * m * r ^ (1 - (d : ℝ)) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · obtain ⟨C, hC⟩ := BallGreens.ballgreens_two
    refine ⟨1 + 2 * |C|, by positivity, fun r m hm hr w hw1 hw2 hw3 => ?_⟩
    have hr0 : 0 < r := by linarith
    have hwpos : 0 < zdNorm w := by linarith
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero'] at hwpos
      exact lt_irrefl _ hwpos
    have h := (abs_le.1 ((hC (r + 5 * m) (by linarith)).1 w hw2 hw0)).2
    have hlog : Real.log ((r + 5 * m) / zdNorm w) ≤ 4 * (m / r) := by
      refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hwpos)).trans ?_
      rw [div_sub_one hwpos.ne', ← mul_div_assoc]
      exact div_le_div₀ (by linarith) hw3 hr0 hw1
    have e1 : (r + 5 * m)⁻¹ ≤ m / r := by
      rw [inv_eq_one_div]
      exact div_le_div₀ (by linarith) hm hr0 (by linarith)
    have e2 : zdNorm w ^ (-(2 : ℝ)) ≤ m / r := by
      rw [Real.rpow_neg hwpos.le, Real.rpow_two, inv_eq_one_div]
      exact div_le_div₀ (by linarith) hm hr0 (by nlinarith)
    have e3 : C * ((r + 5 * m)⁻¹ + zdNorm w ^ (-(2 : ℝ))) ≤ |C| * (m / r + m / r) := by
      refine mul_le_mul (le_abs_self C) (add_le_add e1 e2) ?_ (abs_nonneg C)
      exact add_nonneg (inv_nonneg.2 (by linarith)) (Real.rpow_nonneg hwpos.le _)
    have e4 : 1 / (2 * Real.pi) * Real.log ((r + 5 * m) / zdNorm w) ≤ m / r := by
      have hmr : 0 ≤ m / r := div_nonneg (by linarith) hr0.le
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    rw [show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
      show (1 + 2 * |C|) * m * r⁻¹ = m / r + |C| * (m / r + m / r) by ring]
    linarith
  · have hd3' : 3 ≤ d := hd3
    obtain ⟨C, hC⟩ := BallGreens.ballgreens_ge_three hd3'
    have ha := ExternalDLA.HighDimHarmonic.greenConstAd_pos_of_three_le hd3'
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
    refine ⟨4 * (n + 1) * greenConstAd (n + 3) + 2 * |C|, by positivity, fun r m hm hr w hw1 hw2 hw3 => ?_⟩
    have hr0 : 0 < r := by linarith
    have hr1 : 1 ≤ r := by linarith
    have hwpos : 0 < zdNorm w := by linarith
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero'] at hwpos
      exact lt_irrefl _ hwpos
    have h := (abs_le.1 ((hC (r + 5 * m) (by linarith)).1 w hw2 hw0)).2
    have e0 : (1 - ((n + 3 : ℕ) : ℝ)) = -((n + 2 : ℕ) : ℝ) := by push_cast; ring
    have e0' : (2 - ((n + 3 : ℕ) : ℝ)) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have main : zdNorm w ^ (2 - ((n + 3 : ℕ) : ℝ)) - (r + 5 * m) ^ (2 - ((n + 3 : ℕ) : ℝ))
        ≤ 4 * (n + 1) * m * r ^ (1 - ((n + 3 : ℕ) : ℝ)) := by
      rw [e0, e0', rpow_neg_nat hwpos.le, rpow_neg_nat (by linarith), rpow_neg_nat hr0.le]
      refine (inv_pow_sub_le hwpos hw2.le n).trans ?_
      have h1 : (zdNorm w ^ (n + 2))⁻¹ ≤ (r ^ (n + 2))⁻¹ := inv_anti₀ (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le hw1 _)
      calc (n + 1) * (r + 5 * m - zdNorm w) * (zdNorm w ^ (n + 2))⁻¹ ≤ (n + 1) * (4 * m) * (r ^ (n + 2))⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw3 (by positivity)) h1
              (inv_nonneg.2 (pow_pos hwpos _).le) (mul_nonneg (by positivity) (by linarith))
        _ = 4 * (n + 1) * m * (r ^ (n + 2))⁻¹ := by ring
    have e1 : (r + 5 * m) ^ (1 - ((n + 3 : ℕ) : ℝ)) ≤ r ^ (1 - ((n + 3 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by rw [e0]; exact neg_nonpos.2 (Nat.cast_nonneg _))
    have e2 : zdNorm w ^ (-((n + 3 : ℕ) : ℝ)) ≤ r ^ (1 - ((n + 3 : ℕ) : ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos hr0 hw1 (neg_nonpos.2 (Nat.cast_nonneg _))).trans
        (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
    have hp : 0 ≤ r ^ (1 - ((n + 3 : ℕ) : ℝ)) := Real.rpow_nonneg hr0.le _
    have e3 : C * ((r + 5 * m) ^ (1 - ((n + 3 : ℕ) : ℝ)) + zdNorm w ^ (-((n + 3 : ℕ) : ℝ)))
        ≤ |C| * (r ^ (1 - ((n + 3 : ℕ) : ℝ)) + r ^ (1 - ((n + 3 : ℕ) : ℝ))) := by
      refine mul_le_mul (le_abs_self C) (add_le_add e1 e2) ?_ (abs_nonneg C)
      exact add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hwpos.le _)
    have e4 := mul_le_mul_of_nonneg_left main ha.le
    have e5 : |C| * r ^ (1 - ((n + 3 : ℕ) : ℝ)) ≤ |C| * r ^ (1 - ((n + 3 : ℕ) : ℝ)) * m :=
      le_mul_of_one_le_right (mul_nonneg (abs_nonneg C) hp) hm
    linear_combination h + e3 + e4 + 2 * e5

/-- The lower bound for the Green function of the ball of radius `2m` at distance about `m` from its centre. -/
lemma le_green_ball (hd : 2 ≤ d) : ∃ c₃ m₁ : ℝ, 0 < c₃ ∧ 1 ≤ m₁ ∧ ∀ m : ℝ, m₁ ≤ m → ∀ u : Fin d → ℤ,
    3 * m / 4 ≤ zdNorm u → zdNorm u ≤ 5 * m / 4 →
      c₃ * m ^ (2 - (d : ℝ)) ≤ (zdKilledGreen d (zdBall d (2 * m)) 0 u).toReal := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · obtain ⟨C, hC⟩ := BallGreens.ballgreens_two
    have hL : 0 < Real.log (8 / 5) := Real.log_pos (by norm_num)
    have hπ := Real.pi_pos
    have hq : 0 ≤ 12 * Real.pi * |C| / Real.log (8 / 5) := div_nonneg (by positivity) hL.le
    refine ⟨Real.log (8 / 5) / (4 * Real.pi), 1 + 12 * Real.pi * |C| / Real.log (8 / 5),
      div_pos hL (by positivity), by linarith, fun m hm u hu1 hu2 => ?_⟩
    have hm1 : 1 ≤ m := by linarith
    have hm0 : 0 < m := by linarith
    have hupos : 0 < zdNorm u := by linarith
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [norm_zero'] at hupos
      exact lt_irrefl _ hupos
    have hu : u ∈ zdBall 2 (2 * m) := show zdNorm u < 2 * m by linarith
    have h := (abs_le.1 ((hC (2 * m) (by linarith)).1 u hu hu0)).1
    have hlog : Real.log (8 / 5) ≤ Real.log (2 * m / zdNorm u) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ hupos]
      linarith
    have e1 : (2 * m)⁻¹ = (1 / 2) / m := by
      rw [mul_inv]
      ring
    have e2 : zdNorm u ^ (-(2 : ℝ)) ≤ (16 / 9) / m := by
      rw [Real.rpow_neg hupos.le, Real.rpow_two]
      refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hu1 2)).trans ?_
      rw [show ((3 * m / 4) ^ 2)⁻¹ = (16 / 9) / m ^ 2 by field_simp; ring]
      exact div_le_div_of_nonneg_left (by norm_num) hm0 (le_self_pow₀ hm1 two_ne_zero)
    have e3 : C * ((2 * m)⁻¹ + zdNorm u ^ (-(2 : ℝ))) ≤ |C| * (3 / m) := by
      refine mul_le_mul (le_abs_self C) ?_ ?_ (abs_nonneg C)
      · refine (add_le_add e1.le e2).trans ?_
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hm0.le
      · exact add_nonneg (inv_nonneg.2 (by linarith)) (Real.rpow_nonneg hupos.le _)
    have e4 : |C| * (3 / m) ≤ Real.log (8 / 5) / (4 * Real.pi) := by
      have h12 : 12 * Real.pi * |C| / Real.log (8 / 5) ≤ m := by linarith
      rw [div_le_iff₀ hL] at h12
      rw [← mul_div_assoc, div_le_div_iff₀ hm0 (by positivity)]
      linear_combination h12
    have e5 : 1 / (2 * Real.pi) * Real.log (8 / 5) ≤ 1 / (2 * Real.pi) * Real.log (2 * m / zdNorm u) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have e6 : 1 / (2 * Real.pi) * Real.log (8 / 5) = 2 * (Real.log (8 / 5) / (4 * Real.pi)) := by
      field_simp
      ring
    rw [show (2 - ((2 : ℕ) : ℝ)) = 0 by norm_num, Real.rpow_zero, mul_one]
    linarith
  · have hd3' : 3 ≤ d := hd3
    obtain ⟨C, hC⟩ := BallGreens.ballgreens_ge_three hd3'
    have ha := ExternalDLA.HighDimHarmonic.greenConstAd_pos_of_three_le hd3'
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
    have hq : (0 : ℝ) < (4 / 5) ^ (n + 1) - (1 / 2) ^ (n + 1) :=
      sub_pos.2 (pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))
    set A : ℝ := greenConstAd (n + 3) * ((4 / 5) ^ (n + 1) - (1 / 2) ^ (n + 1)) with hAdef
    have hA : 0 < A := mul_pos ha hq
    set E : ℝ := |C| * (1 + (4 / 3) ^ (n + 3)) with hEdef
    have hE : 0 ≤ E := mul_nonneg (abs_nonneg C) (by positivity)
    have hEA : 0 ≤ 2 * E / A := div_nonneg (by linarith) hA.le
    refine ⟨A / 2, 1 + 2 * E / A, by linarith, by linarith, fun m hm u hu1 hu2 => ?_⟩
    have hm1 : 1 ≤ m := by linarith
    have hm0 : 0 < m := by linarith
    have hupos : 0 < zdNorm u := by linarith
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [norm_zero'] at hupos
      exact lt_irrefl _ hupos
    have hu : u ∈ zdBall (n + 3) (2 * m) := show zdNorm u < 2 * m by linarith
    have h := (abs_le.1 ((hC (2 * m) (by linarith)).1 u hu hu0)).1
    have e0 : (1 - ((n + 3 : ℕ) : ℝ)) = -((n + 2 : ℕ) : ℝ) := by push_cast; ring
    have e0' : (2 - ((n + 3 : ℕ) : ℝ)) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    set p : ℝ := (m ^ (n + 1))⁻¹ with hp
    have hp0 : 0 < p := inv_pos.2 (pow_pos hm0 _)
    have main : ((4 / 5) ^ (n + 1) - (1 / 2) ^ (n + 1)) * p
        ≤ zdNorm u ^ (2 - ((n + 3 : ℕ) : ℝ)) - (2 * m) ^ (2 - ((n + 3 : ℕ) : ℝ)) := by
      rw [e0', rpow_neg_nat hupos.le, rpow_neg_nat (by linarith), sub_mul]
      refine sub_le_sub ?_ (le_of_eq ?_)
      · refine le_trans (le_of_eq ?_) (inv_anti₀ (pow_pos hupos _) (pow_le_pow_left₀ hupos.le hu2 _))
        rw [hp, show 5 * m / 4 = (5 / 4) * m by ring, mul_pow (5 / 4 : ℝ), mul_inv, ← inv_pow (5 / 4 : ℝ)]
        norm_num
      · rw [hp, mul_pow, mul_inv, ← inv_pow (2 : ℝ), one_div]
    have e1 : (2 * m) ^ (1 - ((n + 3 : ℕ) : ℝ)) ≤ p / m := by
      rw [e0, rpow_neg_nat (by linarith), hp, div_eq_mul_inv, ← mul_inv, ← pow_succ]
      exact inv_anti₀ (pow_pos hm0 _) (pow_le_pow_left₀ hm0.le (by linarith) _)
    have e2 : zdNorm u ^ (-((n + 3 : ℕ) : ℝ)) ≤ (4 / 3) ^ (n + 3) * (p / m) := by
      rw [rpow_neg_nat hupos.le]
      refine (inv_anti₀ (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) hu1 (n + 3))).trans ?_
      rw [show 3 * m / 4 = (3 / 4) * m by ring, mul_pow (3 / 4 : ℝ), mul_inv, ← inv_pow (3 / 4 : ℝ),
        show ((3 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hp, div_eq_mul_inv, ← mul_inv, ← pow_succ]
      exact inv_anti₀ (pow_pos hm0 _) (pow_le_pow_right₀ hm1 (by omega))
    have e3 : C * ((2 * m) ^ (1 - ((n + 3 : ℕ) : ℝ)) + zdNorm u ^ (-((n + 3 : ℕ) : ℝ))) ≤ E * (p / m) := by
      rw [hEdef, mul_assoc]
      refine mul_le_mul (le_abs_self C) ?_ ?_ (abs_nonneg C)
      · rw [add_mul, one_mul]
        exact add_le_add e1 e2
      · exact add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hupos.le _)
    have e4 : E * (p / m) ≤ A / 2 * p := by
      have h1 : 2 * E / A ≤ m := by linarith
      rw [div_le_iff₀ hA] at h1
      rw [← mul_div_assoc, div_le_iff₀ hm0]
      have := mul_le_mul_of_nonneg_right h1 hp0.le
      linear_combination this / 2
    have e5 := mul_le_mul_of_nonneg_left main ha.le
    rw [e0', rpow_neg_nat hm0.le, ← hp]
    have e6 : greenConstAd (n + 3) * (((4 / 5) ^ (n + 1) - (1 / 2) ^ (n + 1)) * p) = A * p := by
      rw [hAdef, mul_assoc]
    linear_combination h + e3 + e4 + e5 - e6

/-- The mean value property of the divisible sandpile: the sum of the Green function over a ball is at least the volume
times its value at the origin, if the pole is outside the ball. -/
lemma volume_mul_green_le_sum (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ (R q : ℝ) (w : Fin d → ℤ), 0 < q →
    q + c + 1 ≤ R → q + c + 1 ≤ zdNorm w →
      unitBallVolume d * q ^ d * (zdKilledGreen d (zdBall d R) 0 w).toReal
        ≤ ∑ x ∈ bF d (q + c + 1), (zdKilledGreen d (zdBall d R) x w).toReal := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c, hc, C, hds⟩ := divsandcirc hd
  obtain ⟨v, hv⟩ := exists_isThorough (V := Fin d → ℤ)
  refine ⟨c, hc, fun R q w hq hqR hqw => ?_⟩
  set M : ℝ := unitBallVolume d * q ^ d with hMdef
  have hM : 0 < M := mul_pos (GreenContinuum.unitBallVolume_pos d) (pow_pos hq d)
  have hrad : pointSourceRadius d M = q := pointSourceRadius_volume_mul_pow hd1 hq.le
  obtain ⟨h01, ⟨-, hsub1, hsub2⟩, -⟩ := hds M hM v hv
  rw [hrad] at hsub2
  have hpos : ∀ y, 0 < (zd d).divOdometerLim (Pi.single 0 M) v y → zdNorm y < q + c := fun y hy => hsub2 (hsub1 hy)
  have hfar : ∀ y, q + c ≤ zdNorm y → ((zd d).divOdometerLim (Pi.single 0 M) v y).toReal = 0 := fun y hy => by
    have h0 : (zd d).divOdometerLim (Pi.single 0 M) v y = 0 := by
      by_contra h
      exact absurd (hpos y (pos_iff_ne_zero.2 h)) (not_lt.2 hy)
    rw [h0, ENNReal.toReal_zero]
  have hsupp : ∀ y, q + c + 1 ≤ zdNorm y → (zd d).divFinal (Pi.single 0 M) v y = 0 := fun y hy => by
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero'] at hy
      linarith
    simp only [Digraph.divFinal, Pi.add_apply]
    rw [Pi.single_eq_of_ne hy0, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := norm_le_head y i
    beta_reduce
    rw [hfar _ (by linarith), hfar y (by linarith), sub_zero]
  have hfin : (Function.support ((zd d).divFinal (Pi.single 0 M) v)).Finite :=
    (PolynomialGrowth.finite_zdBall (d := d) (q + c + 1)).subset fun y hy =>
      show zdNorm y < q + c + 1 from not_le.1 fun h => hy (hsupp y h)
  set φ : (Fin d → ℤ) → ℝ := fun y => (zdKilledGreen d (zdBall d R) w y).toReal with hφ
  have hsymm : ∀ y, φ y = (zdKilledGreen d (zdBall d R) y w).toReal := fun y =>
    congrArg ENNReal.toReal (KilledGreen.killedGreen_symm hd1 _ w y)
  have hh : ∀ y, 0 < (zd d).divOdometerLim (Pi.single 0 M) v y → (zd d).laplacian φ y = 0 := fun y hy => by
    have h := hpos y hy
    have hyR : y ∈ zdBall d R := show zdNorm y < R by linarith
    have hyw : y ≠ w := by
      rintro rfl
      linarith
    rw [hφ, KilledGreen.killedGreen_poisson hd1 _ (PolynomialGrowth.finite_zdBall R) w y hyR, if_neg hyw, neg_zero]
  have key := finsum_divFinal_single_mul hd1 0 M hv hfin φ hh
  rw [finsum_eq_sum_of_support_subset (s := bF d (q + c + 1)), hsymm 0] at key
  · rw [← key]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← hsymm x]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg (h01 x).2.2
  · intro y hy
    rw [Set.Finite.coe_toFinset]
    exact show zdNorm y < q + c + 1 from not_le.1 fun h => hy (by simp [hsupp y h])

/-- The logarithmic factor at a radius at most `2r`. -/
lemma logFactor_le (d : ℕ) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (h : R ≤ 2 * r) :
    idlaLogFactor d R ≤ 2 * idlaLogFactor d r := by
  unfold idlaLogFactor
  split_ifs with h2
  · have he := Real.exp_pos 1
    have h1 : 1 ≤ Real.log (Real.exp 1 + r) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith
    have hlog : Real.log (Real.exp 1 + R) ≤ Real.log (2 * (Real.exp 1 + r)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul two_ne_zero (by linarith)] at hlog
    have := Real.log_two_lt_d9
    linarith
  · norm_num

/-- The sum of squares of the Green function with the pole `w`. -/
lemma sum_sq_le (hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ R : ℝ, 2 ≤ R → ∀ u ∈ zdBall d R, ∑ y ∈ bF d R, (zdKilledGreen d (zdBall d R) u y).toReal ^ 2
      ≤ C * (R + 1 - zdNorm u) ^ 2 * idlaLogFactor d R)
    {r m : ℝ} (hr : 0 ≤ r) (hm : 4 ≤ m) (hrm : 10 * m ≤ r) (w : Fin d → ℤ) (hw : w ∈ zdBall d (r + 5 * m))
    (hw1 : r + 15 * m / 8 ≤ zdNorm w) :
    ∑ x ∈ bF d (r + 5 * m), (zdKilledGreen d (zdBall d (r + 5 * m)) x w).toReal ^ 2
      ≤ 32 * C * m ^ 2 * idlaLogFactor d r := by
  have hsum : ∑ x ∈ bF d (r + 5 * m), (zdKilledGreen d (zdBall d (r + 5 * m)) x w).toReal ^ 2
      = ∑ x ∈ bF d (r + 5 * m), (zdKilledGreen d (zdBall d (r + 5 * m)) w x).toReal ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [KilledGreen.killedGreen_symm hd]
  have hwR : zdNorm w < r + 5 * m := hw
  have hs : (r + 5 * m + 1 - zdNorm w) ^ 2 ≤ (4 * m) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hℓ := logFactor_le d hr (by linarith : 0 ≤ r + 5 * m) (by linarith)
  have hℓ0 : 0 ≤ idlaLogFactor d (r + 5 * m) := zero_le_one.trans (one_le_idlaLogFactor d (by linarith))
  calc ∑ x ∈ bF d (r + 5 * m), (zdKilledGreen d (zdBall d (r + 5 * m)) x w).toReal ^ 2
      ≤ C * (r + 5 * m + 1 - zdNorm w) ^ 2 * idlaLogFactor d (r + 5 * m) :=
        hsum.le.trans (hG (r + 5 * m) (by linarith) w hw)
    _ ≤ C * (4 * m) ^ 2 * (2 * idlaLogFactor d r) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs hC) hℓ hℓ0 (mul_nonneg hC (sq_nonneg _))
    _ = 32 * C * m ^ 2 * idlaLogFactor d r := by ring

end Pole

/-- The Green function with its pole just beyond `z`: its value at the origin, its sum of squares, its lower bound near
`z` and the lower bound of its sum over a smaller ball. -/
theorem logPole_of (green : LogGreenStatement) : LogPoleStatement := by
  intro d hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, hC, hgreen⟩ := green d hd
  obtain ⟨C₁, hC₁, hup⟩ := Pole.green_zero_le (d := d) hd
  obtain ⟨c₃, m₁, hc₃, hm₁, hlow⟩ := Pole.le_green_ball (d := d) hd
  obtain ⟨c, hc, hmv⟩ := Pole.volume_mul_green_le_sum (d := d) hd
  have hω := GreenContinuum.unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  refine ⟨C₁, 32 * C, c₃, d * unitBallVolume d * C₁ * (c + 1), max m₁ (max (4 * Real.sqrt d) (c + 1)), 10,
    hC₁, by positivity, hc₃, by positivity, le_max_of_le_left hm₁, le_rfl, ?_⟩
  intro r m hm hr z hz1 hz2
  have hmm : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm4 : 4 * Real.sqrt d ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hmc : c + 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm1 : 1 ≤ m := hm₁.trans hmm
  have hm44 : 4 ≤ m := by
    have : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd1)
    linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨w, hw1, hw2, hwz1, hwz2⟩ := Pole.exists_pole hd1 hm4 hr z hz1 hz2
  have hwR : w ∈ zdBall d (r + 5 * m) := show zdNorm w < r + 5 * m by linarith
  have h0 : (zdKilledGreen d (zdBall d (r + 5 * m)) 0 w).toReal ≤ C₁ * m * r ^ (1 - (d : ℝ)) :=
    hup r m hm1 hr w (by linarith) hwR (by linarith)
  refine ⟨w, hwR, by linarith, h0, ?_, fun x hx => ?_, fun ρ hρ hρm => ?_⟩
  · exact Pole.sum_sq_le hd1 hC.le (fun R hR u hu => (hgreen R hR u hu).2) (r := r) (by linarith) hm44 (by linarith)
      w hwR (by linarith)
  · have hxz : zdNorm (x - z) < m / 8 := hx
    have h1 : zdNorm (x - w) ≤ 5 * m / 4 := by
      have h := Pole.norm_sub (x - z) (w - z)
      rw [sub_sub_sub_cancel_right] at h
      linarith
    have h2 : 3 * m / 4 ≤ zdNorm (x - w) := by
      have h := Pole.norm_add (w - x) (x - z)
      rw [sub_add_sub_cancel, Pole.norm_sub_comm' w x] at h
      linarith
    have htr := KilledGreenFacts.killedGreen_translate (zdBall d (2 * m)) w (x - w) 0
    rw [zero_add, sub_add_cancel] at htr
    have hsub : {v | v - w ∈ zdBall d (2 * m)} ⊆ zdBall d (r + 5 * m) := fun v (hv : zdNorm (v - w) < 2 * m) => by
      have h := Pole.norm_add (v - w) w
      rw [sub_add_cancel] at h
      exact show zdNorm v < r + 5 * m by linarith
    refine (hlow m hmm (x - w) h2 h1).trans ?_
    rw [KilledGreen.killedGreen_symm hd1, ← htr]
    exact KilledGreenFacts.killedGreen_toReal_mono hd1 hsub (PolynomialGrowth.finite_zdBall _) x w
  · set q : ℝ := r - ρ - c - 1 with hqdef
    have hq : 0 < q := by linarith
    have hqr : q ≤ r := by linarith
    have hqc : q + c + 1 = r - ρ := by
      rw [hqdef]
      ring
    have hmean := hmv (r + 5 * m) q w hq (by linarith) (by linarith)
    rw [hqc] at hmean
    refine le_trans ?_ hmean
    set φ0 : ℝ := (zdKilledGreen d (zdBall d (r + 5 * m)) 0 w).toReal with hφ0def
    have hφ0 : 0 ≤ φ0 := ENNReal.toReal_nonneg
    have hpow : r ^ d - q ^ d ≤ (r - q) * d * r ^ (d - 1) := by
      have h := abs_pow_sub_pow_le r q d
      rw [abs_of_nonneg (sub_nonneg.2 hqr), abs_of_pos hr0, abs_of_pos hq, max_eq_left hqr] at h
      exact (le_abs_self _).trans h
    have hcancel : r ^ (d - 1) * r ^ (1 - (d : ℝ)) = 1 := by
      rw [show (1 - (d : ℝ)) = -((d - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub hd1]; ring,
        Pole.rpow_neg_nat hr0.le, mul_inv_cancel₀ (pow_pos hr0 _).ne']
    have hrq : r - q ≤ (c + 1) * (ρ + 1) := by
      have := mul_nonneg hc.le hρ
      linear_combination this + hqdef
    have hrq0 : 0 ≤ r - q := sub_nonneg.2 hqr
    have herr : (r ^ d - q ^ d) * φ0 ≤ d * C₁ * (c + 1) * (ρ + 1) * m := by
      calc (r ^ d - q ^ d) * φ0 ≤ ((r - q) * d * r ^ (d - 1)) * (C₁ * m * r ^ (1 - (d : ℝ))) :=
            mul_le_mul hpow h0 hφ0 (mul_nonneg (mul_nonneg hrq0 hd0.le) (pow_nonneg hr0.le _))
        _ = (r - q) * (d * C₁ * m) * (r ^ (d - 1) * r ^ (1 - (d : ℝ))) := by ring
        _ ≤ ((c + 1) * (ρ + 1)) * (d * C₁ * m) := by
            rw [hcancel, mul_one]
            exact mul_le_mul_of_nonneg_right hrq (mul_nonneg (mul_nonneg hd0.le hC₁.le) (by linarith))
        _ = d * C₁ * (c + 1) * (ρ + 1) * m := by ring
    have := mul_le_mul_of_nonneg_left herr hω.le
    linear_combination this

end LaplacianGrowth.IDLALog
