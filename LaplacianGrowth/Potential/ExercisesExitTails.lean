import LaplacianGrowth.Potential.BallExit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# The lower tail of the exit time of a ball (`chapter-discrete-potential-theory.tex`, book pin `65beea4`)

Library lemmas for the first bound of Exercise `x.ball-exit-tails` (line 2671), following its solution
(`chapter-solutions.tex`, lines 1832-1844):

* Line 1833, "Let `m = ⌊rR²⌋`; the case `m = 0` is trivial": `prob_le_of_floor_eq_zero`.
* Lines 1834-1835, "`E e^{λξ} ≤ cosh λ ≤ e^{λ²/2}` for a coordinate increment `ξ`": `sum_exp_head_le` (the average of
  `e^{λ s ξ}` over the `2d` steps is at most `cosh λ`), with Mathlib's `Real.cosh_le_exp_half_sq`.
* Lines 1835-1836, "the supermartingale `e^{λ X_n·𝐞_1 - nλ²/2}`": `expMart`, `supermartingale_expMart` (for a coordinate
  `i` and a sign `s = ±1`, the `2d` directions of line 1839).
* Lines 1836-1839, "stopping [it] at time `m` or when `X_n·𝐞_1 ≥ R/√d`, with `λ = R/(m√d)`, shows that this happens by time
  `m` with probability at most `e^{-R²/(2dm)}`": `prob_hit_le` (optional stopping at the bounded time, then Markov's
  inequality), `prob_hit_le_exp` (the choice of `λ`).
* Line 1839, "A union bound over the `2d` directions gives the first bound": `prob_exit_le` (FILL: a site outside
  `𝔹^∙_R` has a coordinate `x_i` with `s x_i ≥ R/√d` for a sign `s`).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace LaplacianGrowth.ExercisesExit

open BallExit

variable {d : ℕ}

/-! ### One step of a coordinate -/

/-- One step of the walk changes a coordinate by at most one. -/
theorem abs_coord_head_sub_le (y : Fin d → ℤ) (k : Fin (2 * d)) (i : Fin d) :
    |(((zd d).head y k i : ℤ) : ℝ) - (y i : ℝ)| ≤ 1 := by
  obtain ⟨j, h | h⟩ := head_cases y k
  · rw [h]
    by_cases hji : i = j
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  · rw [h]
    by_cases hji : i = j
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]

/-- After `n` steps a coordinate has moved by at most `n`. -/
theorem abs_coord_walkPath_sub_le (hd : 1 ≤ d) (x : Fin d → ℤ) (ω : ℕ → ℝ) (i : Fin d) (n : ℕ) :
    |(((zd d).walkPath x ω n i : ℤ) : ℝ) - (x i : ℝ)| ≤ n := by
  induction n with
  | zero => simp [Digraph.walkPath]
  | succ n ih =>
    rw [walkPath_succ_zd hd]
    have h1 := abs_coord_head_sub_le ((zd d).walkPath x ω n) (idx hd (ω n)) i
    have h2 := abs_sub_le ((((zd d).head ((zd d).walkPath x ω n) (idx hd (ω n)) i : ℤ) : ℝ))
      ((((zd d).walkPath x ω n i : ℤ) : ℝ)) (x i : ℝ)
    push_cast
    linarith

/-- Solution of `x.ball-exit-tails`, lines 1834-1835: "`E e^{λξ} ≤ cosh λ`" for the increment `ξ` of `s X·𝐞_i`
(`s = ±1`) in one step: summed over the `2d` out-edges, `∑_k e^{λ s (y + step_k)_i} ≤ 2d cosh λ · e^{λ s y_i}`. -/
theorem sum_exp_head_le (y : Fin d → ℤ) (i : Fin d) {s : ℝ} (hs : s = 1 ∨ s = -1) (lam : ℝ) :
    ∑ k : Fin ((zd d).deg y), Real.exp (lam * s * (((zd d).head y k i : ℤ) : ℝ)) ≤
      2 * d * Real.cosh lam * Real.exp (lam * s * (y i : ℝ)) := by
  rw [zdAux_sum_two d ((zd d).deg y) rfl (fun k => Real.exp (lam * s * (((zd d).head y k i : ℤ) : ℝ)))]
  simp only [zdAux_head_castAdd, zdAux_head_natAdd]
  have hcosh : Real.cosh (lam * s) = Real.cosh lam := by
    rcases hs with rfl | rfl
    · simp
    · simp [Real.cosh_neg]
  have key : ∀ j : Fin d, Real.exp (lam * s * (((y + Pi.single j 1 : Fin d → ℤ) i : ℤ) : ℝ)) +
      Real.exp (lam * s * (((y - Pi.single j 1 : Fin d → ℤ) i : ℤ) : ℝ)) ≤ 2 * Real.cosh lam * Real.exp (lam * s * (y i : ℝ)) := by
    intro j
    have hE := Real.exp_pos (lam * s * (y i : ℝ))
    by_cases hji : i = j
    · subst hji
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Int.cast_add, Int.cast_sub, Int.cast_one]
      rw [← hcosh, Real.cosh_eq, show lam * s * ((y i : ℝ) + 1) = lam * s * (y i : ℝ) + lam * s by ring,
        show lam * s * ((y i : ℝ) - 1) = lam * s * (y i : ℝ) + -(lam * s) by ring, Real.exp_add, Real.exp_add]
      apply le_of_eq
      ring
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hji, add_zero, sub_zero]
      nlinarith [Real.one_le_cosh lam]
  calc ∑ j : Fin d, (Real.exp (lam * s * (((y + Pi.single j 1 : Fin d → ℤ) i : ℤ) : ℝ)) +
        Real.exp (lam * s * (((y - Pi.single j 1 : Fin d → ℤ) i : ℤ) : ℝ)))
      ≤ ∑ _j : Fin d, 2 * Real.cosh lam * Real.exp (lam * s * (y i : ℝ)) := Finset.sum_le_sum fun j _ => key j
    _ = 2 * d * Real.cosh lam * Real.exp (lam * s * (y i : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-! ### The supermartingale -/

/-- Solution of `x.ball-exit-tails`, lines 1835-1836: the process `M_n = e^{λ s X_n·𝐞_i - nλ²/2}` (`s = ±1`). -/
noncomputable def expMart (d : ℕ) (x : Fin d → ℤ) (i : Fin d) (s lam : ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  Real.exp (lam * s * (((zd d).walkPath x ω n i : ℤ) : ℝ) - n * lam ^ 2 / 2)

theorem measurable_expMart (x : Fin d → ℤ) (i : Fin d) (s lam : ℝ) (n : ℕ) :
    Measurable[driverSigma n] (expMart d x i s lam n) :=
  (measurable_of_countable (fun y : Fin d → ℤ => Real.exp (lam * s * ((y i : ℤ) : ℝ) - n * lam ^ 2 / 2))).comp
    (Digraph.measurable_walkPath_driverSigma (zd d) x n)

/-- `|λ s v| ≤ |λ| (|x_i| + n + 1)` along the first `n + 1` steps, for `s = ±1`. -/
theorem abs_mul_coord_le (hd : 1 ≤ d) (x : Fin d → ℤ) (i : Fin d) {s : ℝ} (hs : s = 1 ∨ s = -1) (lam : ℝ)
    (n : ℕ) (ω : ℕ → ℝ) (k : Fin (2 * d)) :
    |lam * s * (((zd d).head ((zd d).walkPath x ω n) k i : ℤ) : ℝ)| ≤ |lam| * (|(x i : ℝ)| + n + 1) := by
  have h1 := abs_coord_head_sub_le ((zd d).walkPath x ω n) k i
  have h2 := abs_coord_walkPath_sub_le hd x ω i n
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  rw [abs_mul, abs_mul, hs1, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h3 := abs_sub_abs_le_abs_sub ((((zd d).head ((zd d).walkPath x ω n) k i : ℤ) : ℝ))
    ((((zd d).walkPath x ω n i : ℤ) : ℝ))
  have h4 := abs_sub_abs_le_abs_sub ((((zd d).walkPath x ω n i : ℤ) : ℝ)) (x i : ℝ)
  linarith

theorem expMart_le (hd : 1 ≤ d) (x : Fin d → ℤ) (i : Fin d) {s : ℝ} (hs : s = 1 ∨ s = -1) (lam : ℝ) (n : ℕ)
    (ω : ℕ → ℝ) : expMart d x i s lam n ω ≤ Real.exp (|lam| * (|(x i : ℝ)| + n + 1)) := by
  unfold expMart
  refine Real.exp_le_exp.2 ?_
  cases n with
  | zero =>
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have h := le_abs_self (lam * s * (((zd d).walkPath x ω 0 i : ℤ) : ℝ))
    rw [abs_mul, abs_mul, hs1, mul_one] at h
    simp only [Digraph.walkPath, CharP.cast_eq_zero, zero_mul, zero_div, sub_zero] at h ⊢
    nlinarith [abs_nonneg lam, abs_nonneg ((x i : ℤ) : ℝ)]
  | succ n =>
    have h := le_abs_self (lam * s * (((zd d).walkPath x ω (n + 1) i : ℤ) : ℝ))
    rw [walkPath_succ_zd hd] at h ⊢
    have h2 := abs_mul_coord_le hd x i hs lam n ω (idx hd (ω n))
    have h3 : 0 ≤ ((n + 1 : ℕ) : ℝ) * lam ^ 2 / 2 := by positivity
    have h4 : |lam| * (|(x i : ℝ)| + n + 1) ≤ |lam| * (|(x i : ℝ)| + ((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      nlinarith [abs_nonneg lam]
    linarith

theorem integrable_expMart (hd : 1 ≤ d) (x : Fin d → ℤ) (i : Fin d) {s : ℝ} (hs : s = 1 ∨ s = -1) (lam : ℝ)
    (n : ℕ) : Integrable (expMart d x i s lam n) driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine Integrable.of_bound ((measurable_expMart x i s lam n).mono (walkSM_driverSigma_le n)
    le_rfl).aestronglyMeasurable (Real.exp (|lam| * (|(x i : ℝ)| + n + 1))) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < expMart d x i s lam n ω from Real.exp_pos _)]
  exact expMart_le hd x i hs lam n ω

/-- Lines 1834-1836, the step of the supermartingale: the average of `M_{n+1}` over the `2d` steps from `y = X_n` is at
most `M_n`, since the average of `e^{λ s ξ}` is at most `cosh λ ≤ e^{λ²/2}` (`sum_exp_head_le`,
`Real.cosh_le_exp_half_sq`). -/
theorem sum_exp_step_le (y : Fin d → ℤ) (i : Fin d) {s : ℝ} (hs : s = 1 ∨ s = -1) (lam : ℝ) (n : ℕ) :
    ∑ k : Fin (2 * d), Real.exp (lam * s * (((zd d).head y k i : ℤ) : ℝ) - ((n + 1 : ℕ) : ℝ) * lam ^ 2 / 2) ≤
      2 * d * Real.exp (lam * s * ((y i : ℤ) : ℝ) - n * lam ^ 2 / 2) := by
  have h1 := sum_exp_head_le y i hs lam
  have h2 : Real.cosh lam * Real.exp (-(lam ^ 2 / 2)) ≤ 1 := by
    have := Real.cosh_le_exp_half_sq lam
    calc Real.cosh lam * Real.exp (-(lam ^ 2 / 2)) ≤ Real.exp (lam ^ 2 / 2) * Real.exp (-(lam ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have e : ∀ k : Fin (2 * d),
      Real.exp (lam * s * (((zd d).head y k i : ℤ) : ℝ) - ((n + 1 : ℕ) : ℝ) * lam ^ 2 / 2) =
        Real.exp (lam * s * (((zd d).head y k i : ℤ) : ℝ)) * Real.exp (-(lam ^ 2 / 2)) *
          Real.exp (-(n * lam ^ 2 / 2)) := fun k => by
    simp only [← Real.exp_add]
    congr 1
    push_cast
    ring
  have eM : Real.exp (lam * s * ((y i : ℤ) : ℝ) - n * lam ^ 2 / 2) =
      Real.exp (lam * s * ((y i : ℤ) : ℝ)) * Real.exp (-(n * lam ^ 2 / 2)) := by
    rw [← Real.exp_add]
    congr 1
  simp only [e, ← Finset.sum_mul]
  rw [eM]
  have hE1 := Real.exp_pos (-(n * lam ^ 2 / 2))
  have hE2 := Real.exp_pos (lam * s * ((y i : ℤ) : ℝ))
  have hE3 := Real.exp_pos (-(lam ^ 2 / 2))
  have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
  have h1' : (∑ k : Fin (2 * d), Real.exp (lam * s * (((zd d).head y k i : ℤ) : ℝ))) *
      Real.exp (-(lam ^ 2 / 2)) ≤ 2 * d * Real.exp (lam * s * ((y i : ℤ) : ℝ)) := by
    calc (∑ k : Fin (2 * d), Real.exp (lam * s * (((zd d).head y k i : ℤ) : ℝ))) *
          Real.exp (-(lam ^ 2 / 2))
        ≤ 2 * d * Real.cosh lam * Real.exp (lam * s * ((y i : ℤ) : ℝ)) *
          Real.exp (-(lam ^ 2 / 2)) := mul_le_mul_of_nonneg_right h1 hE3.le
      _ = 2 * d * Real.exp (lam * s * ((y i : ℤ) : ℝ)) *
          (Real.cosh lam * Real.exp (-(lam ^ 2 / 2))) := by ring
      _ ≤ 2 * d * Real.exp (lam * s * ((y i : ℤ) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := mul_one _
  calc (∑ k : Fin (2 * d), Real.exp (lam * s * (((zd d).head y k i : ℤ) : ℝ))) *
        Real.exp (-(lam ^ 2 / 2)) * Real.exp (-(n * lam ^ 2 / 2))
      ≤ 2 * d * Real.exp (lam * s * ((y i : ℤ) : ℝ)) * Real.exp (-(n * lam ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right h1' hE1.le
    _ = _ := by ring

/-- Solution of `x.ball-exit-tails`, lines 1834-1836: `M_n = e^{λ s X_n·𝐞_i - nλ²/2}` is a supermartingale for the
instruction filtration: on an event `A` decided by the first `n` steps, `∫_A M_{n+1} ≤ ∫_A M_n`, since the average of
`e^{λ s ξ}` over the next step is at most `cosh λ ≤ e^{λ²/2}` (`sum_exp_step_le`). -/
theorem supermartingale_expMart (hd : 1 ≤ d) (x : Fin d → ℤ) (i : Fin d) {s : ℝ} (hs : s = 1 ∨ s = -1) (lam : ℝ) :
    Supermartingale (expMart d x i s lam) driverFiltration driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine supermartingale_of_setIntegral_succ_le (fun n => (measurable_expMart x i s lam n).stronglyMeasurable)
    (integrable_expMart hd x i hs lam) (fun n A hA => ?_)
  have hA' : MeasurableSet[driverSigma n] A := hA
  have hAm : MeasurableSet A := walkSM_driverSigma_le n _ hA'
  -- the functions `f_k`: the value of `M_{n+1}` if the step `k` is taken
  set f : Fin (2 * d) → (ℕ → ℝ) → ℝ := fun k ω =>
    Real.exp (lam * s * (((zd d).head ((zd d).walkPath x ω n) k i : ℤ) : ℝ) - ((n + 1 : ℕ) : ℝ) * lam ^ 2 / 2)
    with hf
  have hfm : ∀ k, Measurable[driverSigma n] (f k) := fun k =>
    (measurable_of_countable (fun y : Fin d → ℤ =>
      Real.exp (lam * s * (((zd d).head y k i : ℤ) : ℝ) - ((n + 1 : ℕ) : ℝ) * lam ^ 2 / 2))).comp
      (Digraph.measurable_walkPath_driverSigma (zd d) x n)
  have hfm' : ∀ k, Measurable (f k) := fun k => (hfm k).mono (walkSM_driverSigma_le n) le_rfl
  set C : ℝ := Real.exp (|lam| * (|(x i : ℝ)| + n + 1)) with hC
  have hfb : ∀ k ω, |f k ω| ≤ C := fun k ω => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have h1 := le_abs_self (lam * s * (((zd d).head ((zd d).walkPath x ω n) k i : ℤ) : ℝ))
    have h2 := abs_mul_coord_le hd x i hs lam n ω k
    have h3 : 0 ≤ ((n + 1 : ℕ) : ℝ) * lam ^ 2 / 2 := by positivity
    linarith
  have hint : ∀ k, Integrable (f k) driverLaw := fun k =>
    Integrable.of_bound (hfm' k).aestronglyMeasurable C (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hfb k ω)
  have hsel : ∀ k ω, |sel hd n k ω| ≤ 1 := fun k ω => by
    unfold sel; by_cases h : ω n ∈ {u : ℝ | idx hd u = k} <;> simp [Set.indicator, h]
  have hint2 : ∀ k, Integrable (fun ω => f k ω * sel hd n k ω) driverLaw := fun k =>
    Integrable.of_bound ((hfm' k).mul (measurable_sel hd n k)).aestronglyMeasurable C (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |f k ω| * |sel hd n k ω| ≤ C * 1 :=
            mul_le_mul (hfb k ω) (hsel k ω) (abs_nonneg _) ((abs_nonneg _).trans (hfb k ω))
        _ = C := mul_one _)
  -- `M_{n+1}` is `f_k` for the step `k` taken
  have hdec : ∀ ω, expMart d x i s lam (n + 1) ω = ∑ k, f k ω * sel hd n k ω := by
    intro ω
    unfold expMart
    rw [walkPath_succ_zd hd, Finset.sum_eq_single (idx hd (ω n))]
    · simp [sel, f]
    · intro k _ hk
      have : sel hd n k ω = 0 := by
        unfold sel
        have : ω n ∉ {u : ℝ | idx hd u = k} := fun h => hk h.symm
        simp [Set.indicator_of_notMem this]
      simp [this]
    · simp
  -- the average over the step is at most `M_n` (`sum_exp_step_le`)
  have hsum : ∀ ω, ∑ k, f k ω ≤ 2 * d * expMart d x i s lam n ω := fun ω =>
    sum_exp_step_le ((zd d).walkPath x ω n) i hs lam n
  have hd0 : (2 * d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  simp_rw [hdec]
  rw [integral_finsetSum _ (fun k _ => (hint2 k).integrableOn)]
  simp_rw [setIntegral_sel_mul hd n _ _ (hfm _) A hA']
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun k _ => (hint k).integrableOn)]
  have hle : ∫ ω in A, ∑ k, f k ω ∂driverLaw ≤ ∫ ω in A, 2 * d * expMart d x i s lam n ω ∂driverLaw :=
    setIntegral_mono_on (integrable_finsetSum _ fun k _ => hint k).integrableOn
      ((integrable_expMart hd x i hs lam n).const_mul _).integrableOn hAm fun ω _ => hsum ω
  rw [integral_const_mul] at hle
  have hpos : (0 : ℝ) < (2 * d : ℝ)⁻¹ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  calc (2 * d : ℝ)⁻¹ * ∫ ω in A, ∑ k, f k ω ∂driverLaw
      ≤ (2 * d : ℝ)⁻¹ * (2 * d * ∫ ω in A, expMart d x i s lam n ω ∂driverLaw) :=
        mul_le_mul_of_nonneg_left hle hpos.le
    _ = ∫ ω in A, expMart d x i s lam n ω ∂driverLaw := by
      rw [← mul_assoc, inv_mul_cancel₀ hd0, one_mul]

/-! ### Stopping the supermartingale -/

/-- The first time `σ` at which `s X·𝐞_i ≥ a`. -/
noncomputable def levelT (d : ℕ) (x : Fin d → ℤ) (i : Fin d) (s a : ℝ) (ω : ℕ → ℝ) : ℕ∞ :=
  Digraph.hitTime {y : Fin d → ℤ | a ≤ s * ((y i : ℤ) : ℝ)} ((zd d).walkPath x ω)

/-- Solution of `x.ball-exit-tails`, lines 1835-1839: stopping `M` at time `m` or when `s X_n·𝐞_i ≥ a` (`λ ≥ 0`), the
probability that this level is reached by time `m` is at most `e^{λ s x_i} e^{-λa + mλ²/2}`: optional stopping at the
bounded time `σ ∧ m` gives `E M_{σ ∧ m} ≤ M_0`, and on `{σ ≤ m}`, `M_{σ ∧ m} ≥ e^{λa - mλ²/2}` (Markov's inequality). -/
theorem prob_hit_le (hd : 1 ≤ d) (x : Fin d → ℤ) (i : Fin d) {s : ℝ} (hs : s = 1 ∨ s = -1) {lam : ℝ}
    (hlam : 0 ≤ lam) (a : ℝ) (m : ℕ) :
    Real.exp (lam * a - m * lam ^ 2 / 2) * driverLaw.real {ω | levelT d x i s a ω ≤ m} ≤
      Real.exp (lam * s * (x i : ℝ)) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set M := expMart d x i s lam with hMdef
  have hsup := supermartingale_expMart hd x i hs lam
  have hσ : IsStoppingTime driverFiltration (levelT d x i s a) :=
    isStoppingTime_hitTime x {y : Fin d → ℤ | a ≤ s * ((y i : ℤ) : ℝ)}
  have hπ : IsStoppingTime driverFiltration (fun ω => min (m : ℕ∞) (levelT d x i s a ω)) :=
    (isStoppingTime_const driverFiltration m).min hσ
  have h0 : IsStoppingTime driverFiltration (fun _ : ℕ → ℝ => ((0 : ℕ) : ℕ∞)) :=
    isStoppingTime_const driverFiltration 0
  have hmono := hsup.neg.expected_stoppedValue_mono h0 hπ (fun ω => by simp) (N := m)
    (fun ω => min_le_left _ _)
  -- `E M_{σ ∧ m} ≤ E M_0 = M_0`
  have hstop : ∫ ω, stoppedProcess M (levelT d x i s a) m ω ∂driverLaw ≤ Real.exp (lam * s * (x i : ℝ)) := by
    have e1 : stoppedValue (-M) (fun _ : ℕ → ℝ => ((0 : ℕ) : ℕ∞)) = fun ω => -M 0 ω := rfl
    have e2 : stoppedValue (-M) (fun ω => min (m : ℕ∞) (levelT d x i s a ω)) =
        fun ω => -stoppedProcess M (levelT d x i s a) m ω := rfl
    rw [e1, e2, integral_neg, integral_neg, neg_le_neg_iff] at hmono
    refine hmono.trans (le_of_eq ?_)
    have : (fun ω => M 0 ω) = fun _ => Real.exp (lam * s * (x i : ℝ)) := by
      funext ω
      simp [hMdef, expMart, Digraph.walkPath]
    rw [this, integral_const]
    simp
  -- the stopped value is nonnegative and integrable
  have hval : ∀ ω, stoppedProcess M (levelT d x i s a) m ω = M (min (m : ℕ∞) (levelT d x i s a ω)).toNat ω :=
    fun ω => stoppedProcess_eq_toNat M _ m ω
  have hnn : ∀ ω, 0 ≤ stoppedProcess M (levelT d x i s a) m ω := fun ω => by
    rw [hval]; exact (Real.exp_pos _).le
  have hint : Integrable (stoppedProcess M (levelT d x i s a) m) driverLaw := by
    refine Integrable.of_bound ?_ (Real.exp (|lam| * (|(x i : ℝ)| + m + 1))) (ae_of_all _ fun ω => ?_)
    · have hmeas : Measurable fun ω => stoppedProcess M (levelT d x i s a) m ω := by
        have : (fun ω => stoppedProcess M (levelT d x i s a) m ω) = fun ω =>
            ∑ j ∈ Finset.range (m + 1),
              ({ω | (min (m : ℕ∞) (levelT d x i s a ω)).toNat = j}.indicator (M j) ω) := by
          funext ω
          rw [hval, Finset.sum_eq_single (min (m : ℕ∞) (levelT d x i s a ω)).toNat]
          · simp
          · intro j _ hj
            exact Set.indicator_of_notMem (fun h => hj h.symm) _
          · intro hj
            exfalso
            apply hj
            rw [Finset.mem_range]
            have : (min (m : ℕ∞) (levelT d x i s a ω)).toNat ≤ m := by
              have h1 : min (m : ℕ∞) (levelT d x i s a ω) ≤ m := min_le_left _ _
              have h2 := ENat.toNat_le_toNat h1 (ENat.coe_ne_top m)
              simpa using h2
            omega
        rw [this]
        refine Finset.measurable_sum _ fun j _ => Measurable.indicator
          ((measurable_expMart x i s lam j).mono (walkSM_driverSigma_le j) le_rfl) ?_
        have hσm : Measurable (levelT d x i s a) :=
          (Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) x)
        exact (measurable_of_countable (fun t : ℕ∞ => (min (m : ℕ∞) t).toNat)).comp hσm
          (measurableSet_singleton j)
      exact hmeas.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω), hval]
      refine (expMart_le hd x i hs lam _ ω).trans (Real.exp_le_exp.2 ?_)
      have : ((min (m : ℕ∞) (levelT d x i s a ω)).toNat : ℝ) ≤ m := by
        have h1 : min (m : ℕ∞) (levelT d x i s a ω) ≤ m := min_le_left _ _
        have h2 := ENat.toNat_le_toNat h1 (ENat.coe_ne_top m)
        exact_mod_cast (by simpa using h2)
      nlinarith [abs_nonneg lam]
  -- Markov's inequality
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnn) hint (Real.exp (lam * a - m * lam ^ 2 / 2))
  have hsub : {ω | levelT d x i s a ω ≤ m} ⊆
      {ω | Real.exp (lam * a - m * lam ^ 2 / 2) ≤ stoppedProcess M (levelT d x i s a) m ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hne : levelT d x i s a ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top m) hω
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hne
    have hjm : j ≤ m := by
      have : (j : ℕ∞) ≤ m := hjeq ▸ hω
      exact_mod_cast this
    have hmin : (min (m : ℕ∞) (levelT d x i s a ω)).toNat = j := by
      rw [show levelT d x i s a ω = j from hjeq, min_eq_right (by exact_mod_cast hjm)]
      simp
    rw [hval, hmin]
    simp only [hMdef, expMart]
    refine Real.exp_le_exp.2 ?_
    have hj' : a ≤ s * (((zd d).walkPath x ω j i : ℤ) : ℝ) := hj
    have h1 : lam * a ≤ lam * s * (((zd d).walkPath x ω j i : ℤ) : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hj' hlam
    have h2 : (j : ℝ) * lam ^ 2 / 2 ≤ m * lam ^ 2 / 2 := by
      have : (j : ℝ) ≤ m := by exact_mod_cast hjm
      have := sq_nonneg lam
      nlinarith
    linarith
  have hmeas_le : driverLaw.real {ω | levelT d x i s a ω ≤ m} ≤
      driverLaw.real {ω | Real.exp (lam * a - m * lam ^ 2 / 2) ≤ stoppedProcess M (levelT d x i s a) m ω} :=
    measureReal_mono hsub
  calc Real.exp (lam * a - m * lam ^ 2 / 2) * driverLaw.real {ω | levelT d x i s a ω ≤ m}
      ≤ Real.exp (lam * a - m * lam ^ 2 / 2) *
          driverLaw.real {ω | Real.exp (lam * a - m * lam ^ 2 / 2) ≤ stoppedProcess M (levelT d x i s a) m ω} :=
        mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le
    _ ≤ _ := hmark.trans hstop

/-- Solution of `x.ball-exit-tails`, lines 1836-1839, the choice `λ = a/m` (with `a = R/√d`): from the origin, the level
`s X·𝐞_i ≥ a` is reached by time `m ≥ 1` with probability at most `e^{-a²/(2m)}`. -/
theorem prob_hit_le_exp (hd : 1 ≤ d) (i : Fin d) {s : ℝ} (hs : s = 1 ∨ s = -1) {a : ℝ} (ha : 0 ≤ a) {m : ℕ}
    (hm : 1 ≤ m) : driverLaw.real {ω | levelT d 0 i s a ω ≤ m} ≤ Real.exp (-(a ^ 2 / (2 * m))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := prob_hit_le hd 0 i hs (div_nonneg ha hm'.le) a m
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Real.exp_zero] at h
  have e : a / m * a - m * (a / m) ^ 2 / 2 = a ^ 2 / (2 * m) := by
    field_simp
    ring
  rw [e] at h
  have hE := Real.exp_pos (a ^ 2 / (2 * m))
  rw [Real.exp_neg]
  calc driverLaw.real {ω | levelT d 0 i s a ω ≤ m}
      = (Real.exp (a ^ 2 / (2 * m)))⁻¹ * (Real.exp (a ^ 2 / (2 * m)) * driverLaw.real {ω | levelT d 0 i s a ω ≤ m}) := by
        rw [← mul_assoc, inv_mul_cancel₀ hE.ne', one_mul]
    _ ≤ (Real.exp (a ^ 2 / (2 * m)))⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hE.le)
    _ = _ := mul_one _

/-! ### The first bound -/

/-- Solution of `x.ball-exit-tails`, line 1839 (FILL): a site outside `𝔹^∙_R` has a coordinate `y_i` and a sign
`s = ±1` with `s y_i ≥ R/√d`. -/
theorem exists_coord_ge (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) {y : Fin d → ℤ} (hy : y ∉ zdBall d R) :
    ∃ i : Fin d, ∃ b : Bool, R / Real.sqrt d ≤ (if b then (1 : ℝ) else -1) * ((y i : ℤ) : ℝ) := by
  have hyR : R ≤ zdNorm y := not_lt.1 hy
  have hsq : R ^ 2 ≤ nsq y := by rw [← zdNorm_sq]; nlinarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨i, hi⟩ : ∃ i : Fin d, R ^ 2 / d ≤ ((y i : ℤ) : ℝ) ^ 2 := by
    by_contra h
    push Not at h
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hlt : nsq y < ∑ _i : Fin d, R ^ 2 / d := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun i _ => h i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    rw [mul_div_cancel₀ _ hd0.ne'] at hlt
    linarith
  have ha : (R / Real.sqrt d) ^ 2 = R ^ 2 / d := by rw [div_pow, Real.sq_sqrt hd0.le]
  have habs : R / Real.sqrt d ≤ |((y i : ℤ) : ℝ)| := by
    have h1 := Real.sqrt_le_sqrt (ha ▸ hi : (R / Real.sqrt d) ^ 2 ≤ ((y i : ℤ) : ℝ) ^ 2)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at h1
    exact (le_abs_self _).trans h1
  refine ⟨i, decide (0 ≤ ((y i : ℤ) : ℝ)), ?_⟩
  by_cases h0 : 0 ≤ ((y i : ℤ) : ℝ)
  · simp only [h0, decide_true, if_true, one_mul]
    rwa [abs_of_nonneg h0] at habs
  · simp only [h0, decide_false]
    rw [abs_of_neg (not_le.1 h0)] at habs
    simpa using habs

/-- Solution of `x.ball-exit-tails`, line 1833: "Let `m = ⌊rR²⌋`; the case `m = 0` is trivial": from `0 ∈ 𝔹^∙_R` the
exit time is at least one, so `τ ≤ rR² < 1` does not happen. -/
theorem prob_le_of_floor_eq_zero {R r : ℝ} (hR : 0 < R) (hm : ⌊r * R ^ 2⌋₊ = 0) :
    driverLaw {ω | ∃ n : ℕ, Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath 0 ω) = n ∧
      (n : ℝ) ≤ r * R ^ 2} = 0 := by
  have h0 : (0 : Fin d → ℤ) ∈ zdBall d R := by
    show zdNorm (0 : Fin d → ℤ) < R
    simp [zdNorm, hR]
  convert measure_empty (μ := driverLaw)
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro n hn hnr
  have hn0 : n = 0 := by
    have := Nat.le_floor hnr
    omega
  subst hn0
  obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ (hn ▸ ENat.coe_ne_top 0)
  have : j = 0 := by exact_mod_cast hjeq.symm.trans hn
  subst this
  exact hj.1 h0

/-- Solution of `x.ball-exit-tails`, lines 1833-1839, the first bound: `P_0{τ_{∂𝔹^∙_R} ≤ rR²} ≤ 2d e^{-1/(2dr)}`. With
`m = ⌊rR²⌋ ≥ 1`, the exit by time `m` forces one of the `2d` levels `s X·𝐞_i ≥ R/√d` (`exists_coord_ge`) to be reached by
time `m`, each with probability at most `e^{-R²/(2dm)} ≤ e^{-1/(2dr)}` (`prob_hit_le_exp`); a union bound. -/
theorem prob_exit_le (hd : 1 ≤ d) {R r : ℝ} (hR : 1 ≤ R) (hr : 0 < r) :
    (driverLaw {ω | ∃ n : ℕ, Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath 0 ω) = n ∧
      (n : ℝ) ≤ r * R ^ 2}).toReal ≤ 2 * d * Real.exp (-1 / (2 * d * r)) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hR0 : 0 < R := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hrhs : 0 ≤ 2 * d * Real.exp (-1 / (2 * d * r)) := by positivity
  set m := ⌊r * R ^ 2⌋₊ with hmdef
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [prob_le_of_floor_eq_zero hR0 hm]
    simpa using hrhs
  set a := R / Real.sqrt d with hadef
  have ha0 : 0 ≤ a := div_nonneg hR0.le (Real.sqrt_nonneg _)
  set sgn : Bool → ℝ := fun b => if b then (1 : ℝ) else -1 with hsgn
  have hsgn1 : ∀ b, sgn b = 1 ∨ sgn b = -1 := fun b => by cases b <;> simp [sgn]
  -- the exit by time `m` forces one of the `2d` levels to be reached by time `m`
  have hsub : {ω | ∃ n : ℕ, Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath 0 ω) = n ∧
      (n : ℝ) ≤ r * R ^ 2} ⊆ ⋃ p : Fin d × Bool, {ω | levelT d 0 p.1 (sgn p.2) a ω ≤ m} := by
    rintro ω ⟨n, hn, hnr⟩
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ (hn ▸ ENat.coe_ne_top n)
    have hjn : j = n := by exact_mod_cast hjeq.symm.trans hn
    subst hjn
    obtain ⟨i, b, hib⟩ := exists_coord_ge hd hR0.le hj.1
    refine Set.mem_iUnion.2 ⟨(i, b), ?_⟩
    have h1 : levelT d 0 i (sgn b) a ω ≤ j := Digraph.hitT_le_of_mem _ _ j hib
    exact h1.trans (by exact_mod_cast Nat.le_floor hnr)
  have hbound : ∀ p : Fin d × Bool, driverLaw {ω | levelT d 0 p.1 (sgn p.2) a ω ≤ m} ≤
      ENNReal.ofReal (Real.exp (-1 / (2 * d * r))) := by
    intro p
    have h1 := prob_hit_le_exp hd p.1 (hsgn1 p.2) ha0 hm
    have hexp : Real.exp (-(a ^ 2 / (2 * m))) ≤ Real.exp (-1 / (2 * d * r)) := by
      refine Real.exp_le_exp.2 ?_
      have ha2 : a ^ 2 = R ^ 2 / d := by rw [hadef, div_pow, Real.sq_sqrt hd0.le]
      have hmr : (m : ℝ) ≤ r * R ^ 2 := Nat.floor_le (by positivity)
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      rw [ha2, neg_div, neg_le_neg_iff, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top driverLaw _)]
    exact ENNReal.ofReal_le_ofReal ((show (driverLaw {ω | levelT d 0 p.1 (sgn p.2) a ω ≤ m}).toReal =
      driverLaw.real {ω | levelT d 0 p.1 (sgn p.2) a ω ≤ m} from rfl) ▸ h1.trans hexp)
  have htot : driverLaw {ω | ∃ n : ℕ, Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath 0 ω) = n ∧
      (n : ℝ) ≤ r * R ^ 2} ≤ ENNReal.ofReal (2 * d * Real.exp (-1 / (2 * d * r))) := by
    calc _ ≤ driverLaw (⋃ p : Fin d × Bool, {ω | levelT d 0 p.1 (sgn p.2) a ω ≤ m}) := measure_mono hsub
      _ ≤ ∑ p : Fin d × Bool, driverLaw {ω | levelT d 0 p.1 (sgn p.2) a ω ≤ m} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _p : Fin d × Bool, ENNReal.ofReal (Real.exp (-1 / (2 * d * r))) := Finset.sum_le_sum fun p _ => hbound p
      _ = ENNReal.ofReal (2 * d * Real.exp (-1 / (2 * d * r))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring
  exact ENNReal.toReal_le_of_le_ofReal hrhs htot

end LaplacianGrowth.ExercisesExit
