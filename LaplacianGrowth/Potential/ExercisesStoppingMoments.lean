import LaplacianGrowth.Potential.BallExit

/-!
# Moments of simple random walk on `ℤ`

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.stoppingtimeintegrable`, the part of its
solution on a deterministic time `n`: `E X_n² = n` and `E X_n⁴ ≤ 3 n²` (FILL: both by one step of the walk,
`E f(X_{n+1}) = E[(f(X_n + 1) + f(X_n - 1)) / 2]`).
-/

open MeasureTheory

namespace LaplacianGrowth.ExercisesStopping

/-- A function of the position of the walk at a fixed time is integrable (it takes finitely many values). -/
theorem integrable_comp_walk (f : (Fin 1 → ℤ) → ℝ) (x : Fin 1 → ℤ) (n : ℕ) :
    Integrable (fun ω => f ((zd 1).walkPath x ω n)) driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨R, hR, -⟩ := (zd 1).walkPath_finite_measurable_fibers x n
  refine Integrable.of_bound
    ((measurable_of_countable f).comp (Digraph.measurable_walkPath_apply (zd 1) x n)).aestronglyMeasurable
    (∑ y ∈ R, |f y|) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun y => |f y|) (fun y _ => abs_nonneg _) (hR ω)

/-- One step of the walk: `E f(X_{n+1}) = E[(f(X_n + 1) + f(X_n - 1)) / 2]`. -/
theorem integral_comp_walk_succ (f : (Fin 1 → ℤ) → ℝ) (n : ℕ) :
    ∫ ω, f ((zd 1).walkPath 0 ω (n + 1)) ∂driverLaw =
      ∫ ω, (f ((zd 1).walkPath 0 ω n + Pi.single 0 1) + f ((zd 1).walkPath 0 ω n - Pi.single 0 1)) / 2
        ∂driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd : 1 ≤ 1 := le_rfl
  obtain ⟨F, hF⟩ : ∃ F : Fin (2 * 1) → (ℕ → ℝ) → ℝ,
      ∀ k ω, F k ω = f ((zd 1).head ((zd 1).walkPath 0 ω n) k) := ⟨_, fun _ _ => rfl⟩
  have hFk : ∀ k, F k = fun ω => f ((zd 1).head ((zd 1).walkPath 0 ω n) k) := fun k => funext (hF k)
  have hFm : ∀ k, Measurable[driverSigma n] (F k) := fun k => by
    rw [hFk k]
    exact (measurable_of_countable (fun y => f ((zd 1).head y k))).comp
      (Digraph.measurable_walkPath_driverSigma (zd 1) 0 n)
  have hFi : ∀ k, Integrable (F k) driverLaw := fun k => by
    rw [hFk k]
    exact integrable_comp_walk (fun y => f ((zd 1).head y k)) 0 n
  have hdec : ∀ ω, f ((zd 1).walkPath 0 ω (n + 1)) = ∑ k, F k ω * BallExit.sel hd n k ω := by
    intro ω
    rw [BallExit.walkPath_succ_zd hd]
    rw [Finset.sum_eq_single (BallExit.idx hd (ω n))]
    · simp [BallExit.sel, hF]
    · intro k _ hk
      have : BallExit.sel hd n k ω = 0 := by
        unfold BallExit.sel
        have : ω n ∉ {u : ℝ | BallExit.idx hd u = k} := fun h => hk (h.symm)
        simp [Set.indicator_of_notMem this]
      simp [this]
    · simp
  have hFs : ∀ k, Integrable (fun ω => F k ω * BallExit.sel hd n k ω) driverLaw := fun k => by
    have hfun : (fun ω => F k ω * BallExit.sel hd n k ω) =
        Set.indicator {ω : ℕ → ℝ | BallExit.idx hd (ω n) = k} (F k) := by
      funext ω
      by_cases h : BallExit.idx hd (ω n) = k <;> simp [BallExit.sel, Set.indicator, h]
    rw [hfun]
    exact (hFi k).indicator (show MeasurableSet ((fun ω : ℕ → ℝ => ω n) ⁻¹' {u : ℝ | BallExit.idx hd u = k}) from
      measurable_pi_apply n (BallExit.measurableSet_idx hd k))
  have hstep : ∀ k, ∫ ω, F k ω * BallExit.sel hd n k ω ∂driverLaw =
      (2 * ((1 : ℕ) : ℝ))⁻¹ * ∫ ω, F k ω ∂driverLaw := fun k => by
    have h := BallExit.setIntegral_sel_mul hd n k (F k) (hFm k) Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    exact h
  have hsum : ∀ ω, ∑ k, F k ω =
      f ((zd 1).walkPath 0 ω n + Pi.single 0 1) + f ((zd 1).walkPath 0 ω n - Pi.single 0 1) := by
    intro ω
    rw [zdAux_sum_two 1 (2 * 1) rfl, Fin.sum_univ_one]
    have e0 : (zd 1).head ((zd 1).walkPath 0 ω n) ⟨0, show 0 < 2 * 1 by norm_num⟩ =
        (zd 1).walkPath 0 ω n + Pi.single 0 1 :=
      zdAux_head_lt ((zd 1).walkPath 0 ω n) 0 (show 0 < 2 * 1 by norm_num) (by norm_num)
    have e1 : (zd 1).head ((zd 1).walkPath 0 ω n) ⟨1, show 1 < 2 * 1 by norm_num⟩ =
        (zd 1).walkPath 0 ω n - Pi.single 0 1 :=
      zdAux_head_ge ((zd 1).walkPath 0 ω n) 1 (show 1 < 2 * 1 by norm_num) (by norm_num)
    rw [← e0, ← e1, hF, hF]
    rfl
  simp_rw [hdec]
  rw [integral_finsetSum _ (fun k _ => hFs k)]
  simp_rw [hstep]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun k _ => hFi k), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show (2 * ((1 : ℕ) : ℝ))⁻¹ * ∑ k, F k ω = _
  rw [hsum ω]
  push_cast
  ring

/-- The position `X_n` of simple random walk on `ℤ` from zero, as a real number. -/
noncomputable def srw (n : ℕ) (ω : ℕ → ℝ) : ℝ := (((zd 1).walkPath 0 ω n 0 : ℤ) : ℝ)

theorem integrable_srw (g : ℝ → ℝ) (n : ℕ) : Integrable (fun ω => g (srw n ω)) driverLaw :=
  integrable_comp_walk (fun y => g (((y 0 : ℤ) : ℝ))) 0 n

theorem integral_srw_succ (g : ℝ → ℝ) (n : ℕ) :
    ∫ ω, g (srw (n + 1) ω) ∂driverLaw = ∫ ω, (g (srw n ω + 1) + g (srw n ω - 1)) / 2 ∂driverLaw := by
  have h := integral_comp_walk_succ (fun y => g (((y 0 : ℤ) : ℝ))) n
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Int.cast_add, Int.cast_sub, Int.cast_one] at h
  exact h

theorem srw_zero (ω : ℕ → ℝ) : srw 0 ω = 0 := by
  show (((0 : Fin 1 → ℤ) 0 : ℤ) : ℝ) = 0
  simp

/-- `E X_n² = n`. -/
theorem integral_srw_sq (n : ℕ) : ∫ ω, srw n ω ^ 2 ∂driverLaw = n := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  induction n with
  | zero => simp [srw_zero]
  | succ n ih =>
    rw [integral_srw_succ (fun x => x ^ 2) n]
    have e : ∀ ω : ℕ → ℝ, ((srw n ω + 1) ^ 2 + (srw n ω - 1) ^ 2) / 2 = srw n ω ^ 2 + 1 := fun ω => by ring
    simp_rw [e]
    rw [integral_add (integrable_srw (fun x => x ^ 2) n) (integrable_const _), ih, integral_const]
    simp

/-- `E X_n⁴ = 3 n² - 2 n ≤ 3 n²`. -/
theorem integral_srw_pow_four (n : ℕ) : ∫ ω, srw n ω ^ 4 ∂driverLaw = 3 * (n : ℝ) ^ 2 - 2 * n := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  induction n with
  | zero => simp [srw_zero]
  | succ n ih =>
    rw [integral_srw_succ (fun x => x ^ 4) n]
    have e : ∀ ω : ℕ → ℝ, ((srw n ω + 1) ^ 4 + (srw n ω - 1) ^ 4) / 2 = srw n ω ^ 4 + (6 * srw n ω ^ 2 + 1) :=
      fun ω => by ring
    simp_rw [e]
    have hI2 : Integrable (fun ω => 6 * srw n ω ^ 2 + 1) driverLaw :=
      ((integrable_srw (fun x => x ^ 2) n).const_mul 6).add (integrable_const _)
    rw [integral_add (integrable_srw (fun x => x ^ 4) n) hI2,
      integral_add ((integrable_srw (fun x => x ^ 2) n).const_mul 6) (integrable_const _),
      integral_const_mul, ih, integral_srw_sq, integral_const]
    simp only [probReal_univ, smul_eq_mul, mul_one]
    push_cast
    ring

end LaplacianGrowth.ExercisesStopping
