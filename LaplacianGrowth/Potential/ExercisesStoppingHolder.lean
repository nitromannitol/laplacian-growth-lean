import LaplacianGrowth.Potential.ExercisesStoppingMoments
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The first absolute moment of simple random walk on `ℤ`, by Hölder's inequality

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.stoppingtimeintegrable`, the step of its
solution for a deterministic time `n`: by Hölder's inequality with exponents `3/2` and `3`,
`E X_n² = E[|X_n|^{2/3} |X_n|^{4/3}] ≤ (E|X_n|)^{2/3} (E X_n⁴)^{1/3}`; since `E X_n² = n` and `E X_n⁴ ≤ 3n²`, it
follows that `E|X_n| ≥ √(n/3)`.
-/

open MeasureTheory

namespace LaplacianGrowth.ExercisesStopping

/-- FILL: a function of `X_n` belongs to every `L^p` (it takes finitely many values). -/
theorem memLp_srw (g : ℝ → ℝ) (n : ℕ) (p : ENNReal) : MemLp (fun ω => g (srw n ω)) p driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨R, hR, -⟩ := (zd 1).walkPath_finite_measurable_fibers 0 n
  refine MemLp.of_bound
    ((measurable_of_countable (fun y : Fin 1 → ℤ => g (((y 0 : ℤ) : ℝ)))).comp
      (Digraph.measurable_walkPath_apply (zd 1) 0 n)).aestronglyMeasurable
    (∑ y ∈ R, |g (((y 0 : ℤ) : ℝ))|) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun y : Fin 1 → ℤ => |g (((y 0 : ℤ) : ℝ))|) (fun y _ => abs_nonneg _) (hR ω)

/-- Hölder's inequality with exponents `3/2` and `3`:
`E X_n² = E[|X_n|^{2/3} |X_n|^{4/3}] ≤ (E|X_n|)^{2/3} (E X_n⁴)^{1/3}`. -/
theorem holder_srw (n : ℕ) :
    ∫ ω, srw n ω ^ 2 ∂driverLaw ≤
      (∫ ω, |srw n ω| ∂driverLaw) ^ (1 / (3 / 2 : ℝ)) * (∫ ω, srw n ω ^ 4 ∂driverLaw) ^ (1 / (3 : ℝ)) := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := driverLaw) hpq
    (f := fun ω => |srw n ω| ^ (2 / 3 : ℝ)) (g := fun ω => |srw n ω| ^ (4 / 3 : ℝ))
    (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _)
    (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _)
    (memLp_srw (fun x => |x| ^ (2 / 3 : ℝ)) n _) (memLp_srw (fun x => |x| ^ (4 / 3 : ℝ)) n _)
  have e1 : ∀ ω, |srw n ω| ^ (2 / 3 : ℝ) * |srw n ω| ^ (4 / 3 : ℝ) = srw n ω ^ 2 := fun ω => by
    rw [← Real.rpow_add' (abs_nonneg (srw n ω)) (show (2 / 3 : ℝ) + 4 / 3 ≠ 0 by norm_num),
      show (2 / 3 : ℝ) + 4 / 3 = 2 by norm_num, Real.rpow_two, sq_abs]
  have e2 : ∀ ω, (|srw n ω| ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = |srw n ω| := fun ω => by
    rw [← Real.rpow_mul (abs_nonneg (srw n ω)), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have e3 : ∀ ω, (|srw n ω| ^ (4 / 3 : ℝ)) ^ (3 : ℝ) = srw n ω ^ 4 := fun ω => by
    rw [← Real.rpow_mul (abs_nonneg (srw n ω)), show (4 / 3 : ℝ) * 3 = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← abs_pow]
    exact abs_of_nonneg (by positivity)
  simp only [e1, e2, e3] at h
  exact h

/-- "Since `E X_n² = n` and `E X_n⁴ ≤ 3n²`, it follows that `E|X_n| ≥ √(n/3)`", written `n / √(3n)`. FILL for the
algebra: cubing `n ≤ (E|X_n|)^{2/3} (E X_n⁴)^{1/3}` gives `n³ ≤ (E|X_n|)² · 3n²`. -/
theorem abs_srw_mean_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / Real.sqrt (3 * n) ≤ ∫ ω, |srw n ω| ∂driverLaw := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3n : (0 : ℝ) < 3 * n := by linarith
  have hH := holder_srw n
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∫ ω, |srw n ω| ∂driverLaw := ⟨_, rfl⟩
  rw [integral_srw_sq, integral_srw_pow_four, ← ha] at hH
  rw [← ha]
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact integral_nonneg fun ω => abs_nonneg _
  have h4 : (0 : ℝ) ≤ 3 * (n : ℝ) ^ 2 - 2 * n := by nlinarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = a ^ (1 / (3 / 2 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (3 * (n : ℝ) ^ 2 - 2 * n) ^ (1 / (3 : ℝ)) := ⟨_, rfl⟩
  rw [← hP, ← hQ] at hH
  have hP3 : P ^ 3 = a ^ 2 := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul ha0, show 1 / (3 / 2 : ℝ) * ((3 : ℕ) : ℝ) = 2 by norm_num,
      Real.rpow_two]
  have hQ3 : Q ^ 3 = 3 * (n : ℝ) ^ 2 - 2 * n := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul h4, show 1 / (3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have hcube : (n : ℝ) ^ 3 ≤ (P * Q) ^ 3 := pow_le_pow_left₀ (by linarith) hH 3
  rw [mul_pow, hP3, hQ3] at hcube
  -- `E X_n⁴ ≤ 3n²`
  have h5 : (n : ℝ) ^ 3 ≤ a ^ 2 * (3 * (n : ℝ) ^ 2) :=
    le_trans hcube (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a))
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have e3 : (n : ℝ) ^ 3 = n * (n : ℝ) ^ 2 := by ring
  have h6 : (n : ℝ) * (n : ℝ) ^ 2 ≤ 3 * a ^ 2 * (n : ℝ) ^ 2 := by linarith
  have ha2 : (n : ℝ) ≤ 3 * a ^ 2 := le_of_mul_le_mul_right h6 hn2
  have hc : 0 < Real.sqrt (3 * n) := Real.sqrt_pos.2 h3n
  have hc2 : Real.sqrt (3 * n) ^ 2 = 3 * n := Real.sq_sqrt h3n.le
  rw [div_le_iff₀ hc]
  by_contra hlt
  have hlt' : a * Real.sqrt (3 * n) < n := not_le.1 hlt
  have h7 : a * Real.sqrt (3 * n) * (a * Real.sqrt (3 * n)) < (n : ℝ) * n :=
    mul_self_lt_mul_self (mul_nonneg ha0 hc.le) hlt'
  have h8 : a * Real.sqrt (3 * n) * (a * Real.sqrt (3 * n)) = a ^ 2 * (3 * n) := by
    rw [show a * Real.sqrt (3 * n) * (a * Real.sqrt (3 * n)) = a ^ 2 * Real.sqrt (3 * n) ^ 2 by ring, hc2]
  rw [h8] at h7
  have h9 := mul_le_mul_of_nonneg_right ha2 (by linarith : (0 : ℝ) ≤ n)
  linarith

end LaplacianGrowth.ExercisesStopping
