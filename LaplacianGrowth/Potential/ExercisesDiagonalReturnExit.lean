import LaplacianGrowth.Potential.ExercisesDiagonalReflection
import LaplacianGrowth.Potential.ExitDistribution

/-!
# Exercise `x.2dreturn`, part (c): the exit time of the ball and the visits at time `2n`

`chapter-discrete-potential-theory.tex` line 2903; solution `chapter-solutions.tex`, lines 2143-2208. Here `X` is
simple random walk on `ℤ²` from `0`, `τ_r = inf{n ≥ 0 : |X_n| ≥ r}` is the hitting time of the complement of
`𝔹^∙(0, r)`, and `p_n(x) = P_0{X_n = x}`. The steps of the solution, in order:

* lines 2143-2150: optional stopping of the martingale `|X_n|² - n` at `τ_r ∧ ⌊m⌋` (the library's
  `BallExit.integral_tau_eq`) gives `r² P{τ_r ≤ m} ≤ E|X_{τ_r ∧ ⌊m⌋}|² = E[τ_r ∧ ⌊m⌋] ≤ m`: `sq_mul_prob_le`,
  `prob_le_real`;
* lines 2151-2164: by `l.ballexittime` (`BallExit.ballexittime`) and Markov's inequality, `P{τ_r > m} ≤ (r+1)²/m`:
  `prob_gt_real`, `prob_gt_nat` (with the first bound, this is `eq:2dreturn-exit`);
* lines 2165-2168: with `m = r^{2-ε}` and `m = r^{2+ε}`, both bounds tend to `0`: `concentration`;
* lines 2170-2176: the largest point mass of `U_n` is at most `b_{⌊n/2⌋}` (by conditioning on the last step if `n` is
  odd), and `b_0 = 1`, `b_k² ≤ 1/(πk) ≤ 1/(2k+1)` for `k ≥ 1`, so by independence `sup_x p_n(x) ≤ 1/n`:
  `srw_even_le`, `srw_le_bb`, `bb_sq_le_inv`, `walk_prob_le`;
* lines 2176-2178: by the Markov property at time `n`, `P(E ∩ {X_{2n} = 0}) ≤ (1/n) P(E)` for an event `E` of the first
  `n` steps: `markov_le`;
* lines 2180-2183: reversing the paths from `0` to `0` of length `2n` maps those with `n < τ_r ≤ 2n` into those with
  `τ_r < n`: `revSteps`, `pathOfSteps_revSteps`, `card_rev_le`, `prob_rev_le`;
* lines 2183-2208: `0 ≤ p_{2n}(0) - q_{2n} ≤ 2 P{X_{2n} = 0, τ_r ≤ n} ≤ (2/n) P{τ_r ≤ n} ≤ 2/r²` and
  `q_{2n} ≤ P{X_{2n} = 0, τ_r > n} ≤ (1/n) P{τ_r > n} ≤ (r+1)²/n²`: `diff_le`, `q_le`.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace LaplacianGrowth.ExercisesDiagonalReturnExit

open LaplacianGrowth BallExit IDLA DiagonalPotential ExercisesDiagonalReturn ExercisesDiagonalReflection

/-! ### Hitting times of a path -/

theorem hitTime_le_iff {V : Type*} (A : Set V) (p : ℕ → V) (n : ℕ) :
    Digraph.hitTime A p ≤ n ↔ ∃ j ≤ n, p j ∈ A := by
  rw [← not_lt, RotorAggregate.lt_hitTime_iff]
  constructor
  · intro h
    by_contra hc
    exact h fun j hj hm => hc ⟨j, hj, hm⟩
  · rintro ⟨j, hj, hm⟩ h
    exact h j hj hm

theorem hitTime_lt_iff {V : Type*} (A : Set V) (p : ℕ → V) (n : ℕ) :
    Digraph.hitTime A p < n ↔ ∃ j < n, p j ∈ A := by
  constructor
  · intro h
    obtain ⟨j, hj, hjT⟩ := Digraph.hitT_attain A p (ne_top_of_lt h)
    rw [hjT] at h
    exact ⟨j, by exact_mod_cast h, hj⟩
  · rintro ⟨j, hj, hmem⟩
    exact lt_of_le_of_lt (Digraph.hitT_le_of_mem A p j hmem) (by exact_mod_cast hj)

/-! ### `eq:2dreturn-exit` (solution lines 2143-2164) -/

theorem zero_mem_ball {r : ℝ} (hr : 0 < r) : (0 : Fin 2 → ℤ) ∈ zdBall 2 r := by
  simp [zdBall, zdNorm, hr]

/-- `τ_r` is the exit time of the library (the hitting time of the outer boundary of the ball). FILL (minimal): the
identification of the book's `τ_r` with the library's exit time, needed to apply `l.ballexittime`. -/
theorem exitT_eq {r : ℝ} (hr : 0 < r) (ω : ℕ → ℝ) :
    exitT 2 r 0 ω = Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) :=
  ExitDistribution.hitTime_bdry_eq_compl (by norm_num) _ (zero_mem_ball hr) ω

theorem measurable_tau (r : ℝ) : Measurable fun ω => Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) :=
  (Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd 2) 0)

/-- Solution lines 2143-2150: optional stopping of `|X_n|² - n` at the bounded time `τ_r ∧ n` gives
`r² P{τ_r ≤ n} ≤ E|X_{τ_r ∧ n}|² = E[τ_r ∧ n] ≤ n`. -/
theorem sq_mul_prob_le {r : ℝ} (hr : 0 < r) (n : ℕ) :
    r ^ 2 * (driverLaw {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n}).toReal ≤ n := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨hN, e⟩ := integral_tau_eq (d := 2) (r := r) (x := 0) (by norm_num) n
  have hS : MeasurableSet {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n} :=
    measurable_tau r (Set.to_countable _).measurableSet
  have h1 : r ^ 2 * (driverLaw {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n}).toReal =
      ∫ ω, Set.indicator {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n} (fun _ => r ^ 2) ω
        ∂driverLaw := by
    rw [integral_indicator_const _ hS, smul_eq_mul, measureReal_def, mul_comm]
  have h2 : ∫ ω, Set.indicator {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n} (fun _ => r ^ 2) ω
      ∂driverLaw ≤ ∫ ω, nsq ((zd 2).walkPath 0 ω (tau 2 r 0 n ω)) ∂driverLaw := by
    refine integral_mono ((integrable_const _).indicator hS) hN fun ω => ?_
    by_cases h : Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, h, ↓reduceIte]
      obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top n) h)
      have hj' : exitT 2 r 0 ω = j := by rw [exitT_eq hr]; exact hj.symm
      have hjn : j ≤ n := by rw [← hj] at h; exact_mod_cast h
      rw [tau_eq_min hj', min_eq_right hjn]
      exact sq_le_nsq_of_mem_bdry r hr _ ((Digraph.hitT_eq_nat_iff _ _ _).1 hj').1
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, h, ↓reduceIte]
      exact nsq_nonneg _
  have h3 : ∫ ω, (tau 2 r 0 n ω : ℝ) ∂driverLaw ≤ n := by
    calc _ ≤ ∫ _ω, (n : ℝ) ∂driverLaw :=
          integral_mono (integrable_tau n) (integrable_const _) fun ω => by
            exact Nat.cast_le.2 (tau_le_n (d := 2) (r := r) (x := 0) n ω)
      _ = n := by simp
  have h0 : nsq (0 : Fin 2 → ℤ) = 0 := by simp [nsq]
  rw [h0, sub_zero] at e
  linarith

theorem cast_le_ofReal_iff {m : ℝ} (hm : 0 ≤ m) (t : ℕ∞) :
    (t : ℝ≥0∞) ≤ ENNReal.ofReal m ↔ t ≤ (⌊m⌋₊ : ℕ∞) := by
  induction t using ENat.recTopCoe with
  | top => simp
  | coe j =>
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hm, ENat.coe_le_coe,
      Nat.le_floor_iff hm]

/-- `eq:2dreturn-exit`, first bound (solution lines 2143-2150, 2156-2158): `P{τ_r ≤ m} ≤ m/r²` for real `m ≥ 0`. -/
theorem prob_le_real {r : ℝ} (hr : 0 < r) {m : ℝ} (hm : 0 ≤ m) :
    (driverLaw {ω | ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞) ≤
      ENNReal.ofReal m}).toReal ≤ m / r ^ 2 := by
  have e : {ω | ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal m} =
      {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ (⌊m⌋₊ : ℕ∞)} := by
    ext ω
    exact cast_le_ofReal_iff hm _
  rw [e, le_div_iff₀ (by positivity), mul_comm]
  exact (sq_mul_prob_le hr ⌊m⌋₊).trans (Nat.floor_le hm)

/-- `eq:2dreturn-exit`, second bound (solution lines 2151-2153, 2160-2162): by `l.ballexittime` and Markov's inequality,
`P{τ_r > m} ≤ (r+1)²/m` for real `m > 0`. -/
theorem prob_gt_real {r : ℝ} (hr : 0 < r) {m : ℝ} (hm : 0 < m) :
    (driverLaw {ω | ENNReal.ofReal m <
      ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞)}).toReal ≤ (r + 1) ^ 2 / m := by
  have hexp := (ballexittime 2 (by norm_num) r hr 0 (zero_mem_ball hr)).2
  have hz : zdNorm (0 : Fin 2 → ℤ) = 0 := by simp [zdNorm]
  rw [hz, zero_pow two_ne_zero, sub_zero] at hexp
  have hE : (zd 2).expHitTime ((zd 2).outerBoundary (zdBall 2 r)) 0 =
      ∫⁻ ω, ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞) ∂driverLaw := by
    unfold Digraph.expHitTime
    refine lintegral_congr fun ω => ?_
    rw [← exitT_eq hr ω]
    rfl
  have hmeas : AEMeasurable (fun ω => ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞))
      driverLaw := ((measurable_of_countable _).comp (measurable_tau r)).aemeasurable
  have hexp' : ∫⁻ ω, ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞) ∂driverLaw ≤
      ENNReal.ofReal ((r + 1) ^ 2) := by
    rw [← hE]
    exact hexp.le
  have h1 := (mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal m)).trans hexp'
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le, ENNReal.toReal_ofReal (sq_nonneg _)] at h2
  have hsub := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := driverLaw)
    (s := {ω | ENNReal.ofReal m < ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞)})
    (t := {ω | ENNReal.ofReal m ≤ ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞)})
    fun ω (h : ENNReal.ofReal m < _) => show ENNReal.ofReal m ≤ _ from le_of_lt h)
  rw [le_div_iff₀ hm]
  nlinarith

/-- The second bound of `eq:2dreturn-exit` at an integer time `n ≥ 1`. -/
theorem prob_gt_nat {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    (driverLaw {ω | (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω)}).toReal ≤ (r + 1) ^ 2 / n := by
  have e : {ω | (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω)} =
      {ω | ENNReal.ofReal (n : ℝ) < ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, ENat.toENNReal_lt]
  rw [e]
  exact prob_gt_real hr (by exact_mod_cast hn)

/-- For a random variable `T` with values in `[0, ∞]`: `1 ≤ P{a ≤ T ≤ b} + P{T ≤ a} + P{b < T}`. -/
theorem one_le_sum_three {T : (ℕ → ℝ) → ℝ≥0∞} (a b : ℝ≥0∞) :
    1 ≤ (driverLaw {ω | a ≤ T ω ∧ T ω ≤ b}).toReal + (driverLaw {ω | T ω ≤ a}).toReal +
      (driverLaw {ω | b < T ω}).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hcov : Set.univ ⊆ {ω | a ≤ T ω ∧ T ω ≤ b} ∪ {ω | T ω ≤ a} ∪ {ω | b < T ω} := by
    intro ω _
    by_cases h1 : a ≤ T ω
    · by_cases h2 : T ω ≤ b
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (not_le.1 h2)
    · exact Or.inl (Or.inr (not_le.1 h1).le)
  have hle := (measure_mono (μ := driverLaw) hcov).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  rw [measure_univ] at hle
  have hfin1 : driverLaw {ω | a ≤ T ω ∧ T ω ≤ b} + driverLaw {ω | T ω ≤ a} ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, measure_ne_top _ _⟩) hle
  rw [ENNReal.toReal_one, ENNReal.toReal_add hfin1 (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  exact hreal

/-- Solution lines 2165-2168: with `m = r^{2-ε}` in the first bound and `m = r^{2+ε}` in the second,
`P{τ_r < r^{2-ε}} ≤ r^{-ε}` and `P{τ_r > r^{2+ε}} ≤ (r+1)² r^{-2-ε}`, which both tend to `0`. -/
theorem concentration (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r : ℝ => (driverLaw {ω |
      ENNReal.ofReal (r ^ (2 - ε)) ≤ ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞) ∧
        ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (2 + ε))}).toReal)
      atTop (𝓝 1) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hf : Tendsto (fun r : ℝ => r ^ (-ε) + (r + 1) ^ 2 / r ^ (2 + ε)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (1 + r⁻¹) ^ 2 * r ^ (-ε)) atTop (𝓝 ((1 + 0) ^ 2 * 0)) :=
      ((tendsto_const_nhds.add tendsto_inv_atTop_zero).pow 2).mul (tendsto_rpow_neg_atTop hε)
    rw [show ((1 + 0 : ℝ) ^ 2 * 0) = 0 by ring] at h1
    have h2 := (tendsto_rpow_neg_atTop hε).add h1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_two]
    have : 0 < r ^ ε := Real.rpow_pos_of_pos hr ε
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun r : ℝ => 1 - (r ^ (-ε) + (r + 1) ^ 2 / r ^ (2 + ε))) (h := fun _ => 1) ?_ tendsto_const_nhds ?_ ?_
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hf
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h3 := one_le_sum_three (T := fun ω => ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞))
      (ENNReal.ofReal (r ^ (2 - ε))) (ENNReal.ofReal (r ^ (2 + ε)))
    beta_reduce at h3
    have hA := prob_le_real hr (Real.rpow_nonneg hr.le (2 - ε))
    have hB := prob_gt_real hr (Real.rpow_pos_of_pos hr (2 + ε))
    have hval : r ^ (2 - ε) / r ^ 2 = r ^ (-ε) := by
      rw [Real.rpow_sub hr, Real.rpow_neg hr.le, Real.rpow_two]
      have : 0 < r ^ ε := Real.rpow_pos_of_pos hr ε
      field_simp
    rw [hval] at hA
    linarith
  · exact Eventually.of_forall fun r => by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-! ### `sup_x p_n(x) ≤ 1/n` (solution lines 2170-2176) -/

/-- The largest point mass of the one-dimensional walk at an even time `2k` is `b_k`. -/
theorem srw_even_le (k : ℕ) (u : ℤ) : srw (2 * k) u ≤ bb k := by
  by_cases hu : u % 2 = 0
  · obtain ⟨j, rfl⟩ : ∃ j, u = 2 * j := ⟨u / 2, by omega⟩
    exact PotentialKernel.pp_le_bb_int k j
  · rw [srw_parity (2 * k) u (by push_cast; omega)]
    exact bb_nonneg k

/-- Solution lines 2172-2175: the largest point mass of `U_n` is at most `b_{⌊n/2⌋}`, by conditioning on the last step
if `n` is odd. -/
theorem srw_le_bb (n : ℕ) (u : ℤ) : srw n u ≤ bb (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [Nat.mul_div_cancel_left k two_pos]
    exact srw_even_le k u
  · have hk : (2 * k + 1) / 2 = k := by omega
    rw [hk]
    simp only [srw]
    have := srw_even_le k (u - 1)
    have := srw_even_le k (u + 1)
    linarith

/-- Solution lines 2175-2176: `b_0 = 1` and `b_k² ≤ 1/(πk) ≤ 1/(2k+1)` for `k ≥ 1`. -/
theorem bb_sq_le_inv (k : ℕ) : bb k ^ 2 ≤ 1 / (2 * k + 1) := by
  rcases k with _ | j
  · simp [bb_zero]
  · refine (bb_sq_le j).2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [Real.pi_gt_three, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- Solution lines 2175-2176: by independence of `U` and `V` (`eq:rotated-walks`), `sup_x p_n(x) ≤ 1/n` for `n ≥ 1`
(here from any starting point). -/
theorem walk_prob_le (n : ℕ) (hn : 1 ≤ n) (y x : Fin 2 → ℤ) :
    (driverLaw {ω | (zd 2).walkPath y ω n = x}).toReal ≤ 1 / n := by
  rw [walk_prob]
  unfold rot
  have h1 := srw_le_bb n ((x - y) 0 + (x - y) 1)
  have h2 := srw_le_bb n ((x - y) 0 - (x - y) 1)
  have hp2 := srw_nonneg n ((x - y) 0 - (x - y) 1)
  have h3 := bb_sq_le_inv (n / 2)
  have hn' : n ≤ 2 * (n / 2) + 1 := by omega
  have hn'' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hn'
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc srw n ((x - y) 0 + (x - y) 1) * srw n ((x - y) 0 - (x - y) 1) ≤ bb (n / 2) * bb (n / 2) :=
        mul_le_mul h1 h2 hp2 (bb_nonneg _)
    _ = bb (n / 2) ^ 2 := by ring
    _ ≤ 1 / (2 * ((n / 2 : ℕ) : ℝ) + 1) := h3
    _ ≤ 1 / n := one_div_le_one_div_of_le hpos hn''

/-! ### The Markov property at time `n` (solution lines 2176-2178) -/

/-- Solution lines 2176-2178: for an event `E` of the first `n` steps, `P(E ∩ {X_{2n} = 0}) ≤ (1/n) P(E)`: by the Markov
property at time `n`, the conditional probability of `{X_{2n} = 0}` given the first `n` steps is `p_n(-X_n) ≤ 1/n`. -/
theorem markov_le (n : ℕ) (hn : 1 ≤ n) (E : Set (ℕ → ℝ)) (hE : MeasurableSet[driverSigma n] E) :
    driverLaw (E ∩ {ω | (zd 2).walkPath 0 ω (2 * n) = 0}) ≤ ENNReal.ofReal (1 / n) * driverLaw E := by
  have hE' : MeasurableSet E := walkSM_driverSigma_le n E hE
  have hX : ∀ x : Fin 2 → ℤ, MeasurableSet[driverSigma n] {ω | (zd 2).walkPath 0 ω n = x} := fun x =>
    (Digraph.measurable_walkPath_driverSigma (zd 2) 0 n) (measurableSet_singleton x)
  have hcover : E ∩ {ω | (zd 2).walkPath 0 ω (2 * n) = 0} ⊆ ⋃ x : Fin 2 → ℤ,
      (E ∩ {ω | (zd 2).walkPath 0 ω n = x}) ∩ shiftDrivers n ⁻¹' {ω | (zd 2).walkPath x ω n = 0} := by
    rintro ω ⟨hω, h0⟩
    refine Set.mem_iUnion.2 ⟨(zd 2).walkPath 0 ω n, ⟨hω, rfl⟩, ?_⟩
    show (zd 2).walkPath ((zd 2).walkPath 0 ω n) (shiftDrivers n ω) n = 0
    rw [← Digraph.walkPath_add, ← two_mul]
    exact h0
  have hterm : ∀ x : Fin 2 → ℤ, driverLaw ((E ∩ {ω | (zd 2).walkPath 0 ω n = x}) ∩
      shiftDrivers n ⁻¹' {ω | (zd 2).walkPath x ω n = 0}) ≤
        driverLaw (E ∩ {ω | (zd 2).walkPath 0 ω n = x}) * ENNReal.ofReal (1 / n) := by
    intro x
    rw [driverLaw_inter_preimage_shiftDrivers n _ (hE.inter (hX x)) _ (measurableSet_walk_eq x 0 n)]
    gcongr
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
    exact walk_prob_le n hn x 0
  have hsum : ∑' x : Fin 2 → ℤ, driverLaw (E ∩ {ω | (zd 2).walkPath 0 ω n = x}) = driverLaw E := by
    rw [← measure_iUnion]
    · congr 1
      ext ω
      simp
    · intro x x' hxx'
      exact Set.disjoint_left.2 fun ω h h' => hxx' (h.2.symm.trans h'.2)
    · intro x
      exact hE'.inter (measurableSet_walk_eq 0 x n)
  refine (measure_mono hcover).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hterm).trans ?_))
  rw [ENNReal.tsum_mul_right, hsum, mul_comm]

/-- `{τ_r ≤ n}` is an event of the first `n` steps. -/
theorem measurableSet_tau_le (r : ℝ) (n : ℕ) :
    MeasurableSet[driverSigma n] {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n} := by
  have e : {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n} =
      ⋃ j ∈ Finset.range (n + 1), {ω | (zd 2).walkPath 0 ω j ∈ (zdBall 2 r)ᶜ} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    rw [hitTime_le_iff]
    constructor <;> rintro ⟨j, hj, h⟩ <;> exact ⟨j, by omega, h⟩
  rw [e]
  refine Finset.measurableSet_biUnion _ fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact Digraph.schr_driverSigma_mono (by omega) _
    ((Digraph.measurable_walkPath_driverSigma (zd 2) 0 j) (Set.to_countable _).measurableSet)

/-! ### Reversal of paths (solution lines 2180-2183) -/

/-- The opposite step: `±𝐞_i ↦ ∓𝐞_i` (index `k ↦ k + 2 mod 4`). -/
def negStep2 (k : Fin (2 * 2)) : Fin (2 * 2) := ⟨(k.val + 2) % 4, by omega⟩

theorem head_eq_add (x : Fin 2 → ℤ) (k : Fin (2 * 2)) : (zd 2).head x k = x + (zd 2).head 0 k := by
  funext j
  rw [Pi.add_apply, head_apply, head_apply]
  simp only [Pi.zero_apply]
  ring

theorem head_negStep2 (x : Fin 2 → ℤ) (k : Fin (2 * 2)) : (zd 2).head x (negStep2 k) = x - (zd 2).head 0 k := by
  funext j
  rw [Pi.sub_apply, head_apply, head_apply]
  obtain ⟨k, hk⟩ := k
  simp only [negStep2, Pi.zero_apply]
  fin_cases j <;> interval_cases k <;> simp

/-- The reversed path, read backwards with opposite steps: `t'_j = -t_{n-1-j}`. -/
def revSteps {n : ℕ} (t : Fin n → Fin (2 * 2)) : Fin n → Fin (2 * 2) := fun j => negStep2 (t (Fin.rev j))

theorem revSteps_revSteps {n : ℕ} (t : Fin n → Fin (2 * 2)) : revSteps (revSteps t) = t := by
  funext j
  simp only [revSteps, Fin.rev_rev]
  apply Fin.ext
  simp only [negStep2]
  have := (t j).isLt
  omega

/-- The reversed path at time `j` is `X_{n-j} - X_n`. -/
theorem pathOfSteps_revSteps {n : ℕ} (t : Fin n → Fin (2 * 2)) :
    ∀ j ≤ n, pathOfSteps 0 (revSteps t) j = pathOfSteps 0 t (n - j) - pathOfSteps 0 t n := by
  intro j
  induction j with
  | zero => intro _; simp [pathOfSteps_zero]
  | succ j ih =>
    intro hj
    rw [pathOfSteps_succ _ _ (by omega : j < n), ih (by omega)]
    simp only [revSteps]
    rw [head_negStep2]
    have hk : n - j = (n - (j + 1)) + 1 := by omega
    rw [hk, pathOfSteps_succ _ _ (by omega : n - (j + 1) < n), head_eq_add,
      show (Fin.rev ⟨j, (by omega : j < n)⟩ : Fin n) = ⟨n - (j + 1), by omega⟩ from Fin.ext (by simp [Fin.val_rev])]
    abel

/-- Solution lines 2180-2183: reversing the paths from `0` to `0` of length `2n` maps those with `n < τ_r ≤ 2n` into
those with `τ_r < n` (a path outside the ball at a time `j > n` is, reversed, outside at time `2n - j < n`). FILL
(minimal): the reversal is written as an injection of step sequences (`revSteps`), so the counting of paths is explicit. -/
theorem card_rev_le (r : ℝ) (n : ℕ) :
    (univ.filter fun t : Fin (2 * n) → Fin (2 * 2) => pathOfSteps 0 t (2 * n) = 0 ∧
        (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ (pathOfSteps 0 t) ∧
        Digraph.hitTime (zdBall 2 r)ᶜ (pathOfSteps 0 t) ≤ ((2 * n : ℕ) : ℕ∞)).card ≤
      (univ.filter fun t : Fin (2 * n) → Fin (2 * 2) => pathOfSteps 0 t (2 * n) = 0 ∧
        Digraph.hitTime (zdBall 2 r)ᶜ (pathOfSteps 0 t) < n).card := by
  refine Finset.card_le_card_of_injOn revSteps ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    obtain ⟨h0, hlt, hle⟩ := ht
    have hq := pathOfSteps_revSteps t
    refine ⟨by rw [hq _ le_rfl, h0, Nat.sub_self, pathOfSteps_zero, sub_zero], ?_⟩
    obtain ⟨j0, hj0, hτ⟩ := Digraph.hitT_attain _ _ (ne_top_of_le_ne_top (ENat.coe_ne_top _) hle)
    rw [hτ] at hlt hle
    have h1 : n < j0 := by exact_mod_cast hlt
    have h2 : j0 ≤ 2 * n := by exact_mod_cast hle
    have hmem : pathOfSteps 0 (revSteps t) (2 * n - j0) ∈ (zdBall 2 r)ᶜ := by
      rw [hq _ (by omega), show 2 * n - (2 * n - j0) = j0 by omega, h0, sub_zero]
      exact hj0
    exact lt_of_le_of_lt (Digraph.hitT_le_of_mem _ _ _ hmem) (by exact_mod_cast (show 2 * n - j0 < n by omega))
  · intro t _ t' _ h
    rw [← revSteps_revSteps t, h, revSteps_revSteps]

/-- Solution lines 2180-2183, in probabilities: `P{X_{2n} = 0, n < τ_r ≤ 2n} ≤ P{X_{2n} = 0, τ_r < n}`, since reversal
preserves the probabilities of paths (each path of length `2n` has probability `4^{-2n}`). -/
theorem prob_rev_le (r : ℝ) (n : ℕ) :
    driverLaw {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧
        (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ∧
        Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ ((2 * n : ℕ) : ℕ∞)} ≤
      driverLaw {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧ Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) < n} := by
  have h1 : driverLaw {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧
      (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ∧
      Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ ((2 * n : ℕ) : ℕ∞)} =
      (univ.filter fun t : Fin (2 * n) → Fin (2 * 2) => pathOfSteps 0 t (2 * n) = 0 ∧
        (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ (pathOfSteps 0 t) ∧
        Digraph.hitTime (zdBall 2 r)ᶜ (pathOfSteps 0 t) ≤ ((2 * n : ℕ) : ℕ∞)).card *
        (2 * ((2 : ℕ) : ℝ≥0∞))⁻¹ ^ (2 * n) :=
    driverLaw_walk_event (by norm_num) 0 (2 * n)
      (fun p => p (2 * n) = 0 ∧ (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ p ∧
        Digraph.hitTime (zdBall 2 r)ᶜ p ≤ ((2 * n : ℕ) : ℕ∞))
      (fun p p' h => by
        show (p (2 * n) = 0 ∧ (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ p ∧
          Digraph.hitTime (zdBall 2 r)ᶜ p ≤ ((2 * n : ℕ) : ℕ∞)) ↔ (p' (2 * n) = 0 ∧
          (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ p' ∧ Digraph.hitTime (zdBall 2 r)ᶜ p' ≤ ((2 * n : ℕ) : ℕ∞))
        rw [RotorAggregate.lt_hitTime_iff, RotorAggregate.lt_hitTime_iff, hitTime_le_iff, hitTime_le_iff, h (2 * n) le_rfl]
        exact and_congr_right fun _ => and_congr (forall₂_congr fun j hj => by rw [h j (by omega)])
          (exists_congr fun j => and_congr_right fun hj => by rw [h j hj]))
      _ (fun t => by simp)
  have h2 : driverLaw {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧
      Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) < n} =
      (univ.filter fun t : Fin (2 * n) → Fin (2 * 2) => pathOfSteps 0 t (2 * n) = 0 ∧
        Digraph.hitTime (zdBall 2 r)ᶜ (pathOfSteps 0 t) < n).card * (2 * ((2 : ℕ) : ℝ≥0∞))⁻¹ ^ (2 * n) :=
    driverLaw_walk_event (by norm_num) 0 (2 * n)
      (fun p => p (2 * n) = 0 ∧ Digraph.hitTime (zdBall 2 r)ᶜ p < n)
      (fun p p' h => by
        show (p (2 * n) = 0 ∧ Digraph.hitTime (zdBall 2 r)ᶜ p < n) ↔
          (p' (2 * n) = 0 ∧ Digraph.hitTime (zdBall 2 r)ᶜ p' < n)
        rw [hitTime_lt_iff, hitTime_lt_iff, h (2 * n) le_rfl]
        exact and_congr_right fun _ => exists_congr fun j => and_congr_right fun hj => by rw [h j (by omega)])
      _ (fun t => by simp)
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_rev_le r n)) zero_le

/-! ### The two estimates of solution lines 2183-2208 -/

/-- Solution lines 2183-2197: `0 ≤ p_{2n}(0) - q_{2n} = P{X_{2n} = 0, τ_r ≤ 2n} ≤ 2 P{X_{2n} = 0, τ_r ≤ n}
≤ (2/n) P{τ_r ≤ n} ≤ 2/r²` for `n ≥ 1`. -/
theorem diff_le {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n) :
    (driverLaw {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧
      Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ ((2 * n : ℕ) : ℕ∞)}).toReal ≤ 2 / r ^ 2 := by
  have hsplit : {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧ Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ ((2 * n : ℕ) : ℕ∞)} ⊆
      {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n} ∩ {ω | (zd 2).walkPath 0 ω (2 * n) = 0} ∪
        {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧ (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ∧ Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ ((2 * n : ℕ) : ℕ∞)} := by
    rintro ω ⟨h0, h2⟩
    by_cases h : Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h0, not_le.1 h, h2⟩
  have hrev := prob_rev_le r n
  have hsub : {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧ Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) < n} ⊆
      {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n} ∩ {ω | (zd 2).walkPath 0 ω (2 * n) = 0} := fun ω h => ⟨h.2.le, h.1⟩
  have hmk := markov_le n hn _ (measurableSet_tau_le r n)
  have hle : driverLaw {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧ Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ ((2 * n : ℕ) : ℕ∞)} ≤
      2 * (ENNReal.ofReal (1 / n) * driverLaw {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n}) := by
    refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
    exact (add_le_add hmk ((hrev.trans (measure_mono hsub)).trans hmk)).trans (le_of_eq (two_mul _).symm)
  have hfin : 2 * (ENNReal.ofReal (1 / n) * driverLaw {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n}) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hP := sq_mul_prob_le hr n
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hr2 : 0 < r ^ 2 := by positivity
  have hPn : (driverLaw {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n}).toReal ≤ n / r ^ 2 := by
    rw [le_div_iff₀ hr2]
    linarith
  calc _ ≤ (2 : ℝ≥0∞).toReal * (1 / n * (driverLaw {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n}).toReal) := hreal
    _ ≤ 2 * (1 / n * (n / r ^ 2)) := by
        rw [ENNReal.toReal_ofNat]
        gcongr
    _ = 2 / r ^ 2 := by field_simp

/-- Solution lines 2199-2206: `q_{2n} ≤ P{X_{2n} = 0, τ_r > n} ≤ (1/n) P{τ_r > n} ≤ (r+1)²/n²` for `n ≥ 1`. -/
theorem q_le {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n) :
    (driverLaw {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧
      ((2 * n : ℕ) : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω)}).toReal ≤ (r + 1) ^ 2 / n ^ 2 := by
  have hsub : {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧ ((2 * n : ℕ) : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω)} ⊆
      {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n}ᶜ ∩ {ω | (zd 2).walkPath 0 ω (2 * n) = 0} := by
    rintro ω ⟨h0, h⟩
    refine ⟨fun hle => ?_, h0⟩
    have : ((2 * n : ℕ) : ℕ∞) < n := lt_of_lt_of_le h hle
    have : 2 * n < n := by exact_mod_cast this
    omega
  have hmk := markov_le n hn _ (measurableSet_tau_le r n).compl
  have hle := (measure_mono hsub).trans hmk
  have hfin : ENNReal.ofReal (1 / n) * driverLaw {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n}ᶜ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hc : {ω | Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ n}ᶜ = {ω | (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω)} := by
    ext ω
    simp
  rw [hc] at hreal
  have hP := prob_gt_nat hr hn
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc _ ≤ 1 / n * (driverLaw {ω | (n : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω)}).toReal := hreal
    _ ≤ 1 / n * ((r + 1) ^ 2 / n) := by gcongr
    _ = (r + 1) ^ 2 / n ^ 2 := by field_simp

end LaplacianGrowth.ExercisesDiagonalReturnExit
