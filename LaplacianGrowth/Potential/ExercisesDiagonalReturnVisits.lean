import LaplacianGrowth.Potential.ExercisesDiagonalReturnExit

/-!
# Exercise `x.2dreturn`, part (c): the visits to `0` before leaving the ball

Solution `chapter-solutions.tex`, lines 2210-2235. With `p_j = P_0{X_j = 0}` and `q_j = P_0{X_j = 0, j < τ_r}`
(lines 2171-2172):

* lines 2210-2212: for `r ≥ 2` and `M = ⌊r²⌋`, so that `M ≤ r²`, summing the bound `p_{2n}(0) - q_{2n} ≤ 2/r²`
  (`pq_sub_le`, for `n ≥ 1`) over `1 ≤ n ≤ M` gives at most `M · 2/r² ≤ 2`;
* lines 2212-2214: summing the bound `q_{2n} ≤ (r+1)²/n²` over `n > M`, with `∑_{n>M} n^{-2} ≤ 1/M`, gives at most
  `(r+1)²/M ≤ 3` (`sum_tail_le`, `tail_le`);
* lines 2214-2231: since `q_0 = p_0(0)` (`qv_zero`) and the walk is at `0` only at even times (`qv_odd`,
  `tsum_qv_even`), by Tonelli's theorem (`visits_eq`) and `eq:2dreturn` with `n = M`, the expected number of visits is
  `∑_{n ≥ 0} q_{2n} = ∑_{n=0}^M p_{2n}(0) + O(1) = (1/π) log M + O(1) = (2/π) log r + O(1)` (`visits_bound`), so the
  visits divided by `log r` tend to `2/π` (`visits_limit`);
* lines 2232-2235: by `eq:thegreenkernel`, the Green function is a quarter of the visits (`green_limit`).
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace LaplacianGrowth.ExercisesDiagonalReturnVisits

open LaplacianGrowth DiagonalPotential ExercisesDiagonalReturn ExercisesDiagonalReturnExit

/-- `q_j = P_0{X_j = 0, j < τ_r}` (solution line 2172). -/
noncomputable def qv (r : ℝ) (j : ℕ) : ℝ :=
  (driverLaw {ω | (zd 2).walkPath 0 ω j = 0 ∧
    (j : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω)}).toReal

/-- `p_j = p_j(0) = P_0{X_j = 0}` (solution line 2171). -/
noncomputable def pv (j : ℕ) : ℝ := (driverLaw {ω | (zd 2).walkPath 0 ω j = 0}).toReal

theorem qv_nonneg (r : ℝ) (j : ℕ) : 0 ≤ qv r j := ENNReal.toReal_nonneg

theorem qv_le_pv (r : ℝ) (j : ℕ) : qv r j ≤ pv j :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ h => h.1)

theorem qv_odd (r : ℝ) (n : ℕ) : qv r (2 * n + 1) = 0 :=
  le_antisymm ((qv_le_pv r _).trans (walk_odd (2 * n + 1) (by omega)).le) (qv_nonneg r _)

/-- Solution line 2214: `q_0 = p_0(0)`. On `{X_0 = 0}` the walk starts inside `𝔹^∙(0, r)`, so `0 < τ_r`; the two
events are equal. -/
theorem qv_zero {r : ℝ} (hr : 0 < r) : qv r 0 = pv 0 := by
  have e : {ω | (zd 2).walkPath 0 ω 0 = 0 ∧ ((0 : ℕ) : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω)} =
      {ω : ℕ → ℝ | (zd 2).walkPath 0 ω 0 = 0} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    refine ⟨fun h => h.1, fun h => ⟨h, (RotorAggregate.lt_hitTime_iff _ _ 0).2 fun j hj hm => ?_⟩⟩
    obtain rfl : j = 0 := by omega
    rw [h] at hm
    exact hm (zero_mem_ball hr)
  exact congrArg (fun S => (driverLaw S).toReal) e

/-- Solution lines 2180-2197, for `n ≥ 1`: `p_{2n}(0) - q_{2n} ≤ P{X_{2n} = 0, τ_r ≤ 2n} ≤ 2/r²` (`diff_le`). -/
theorem pq_sub_le {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n) : pv (2 * n) - qv r (2 * n) ≤ 2 / r ^ 2 := by
  have hcov : {ω | (zd 2).walkPath 0 ω (2 * n) = 0} ⊆
      {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧
        ((2 * n : ℕ) : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω)} ∪
      {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧
        Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ ((2 * n : ℕ) : ℕ∞)} := by
    intro ω h
    by_cases h' : ((2 * n : ℕ) : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω)
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, not_lt.1 h'⟩
  have hle := (measure_mono (μ := driverLaw) hcov).trans (measure_union_le _ _)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  have hd : (driverLaw {ω | (zd 2).walkPath 0 ω (2 * n) = 0 ∧
      Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) ≤ ((2 * n : ℕ) : ℕ∞)}).toReal ≤ 2 / r ^ 2 :=
    diff_le hr n hn
  unfold pv qv
  linarith

theorem summable_qv_even {r : ℝ} (hr : 0 < r) : Summable fun n => qv r (2 * n) := by
  refine (summable_nat_add_iff 1).1 ?_
  have hs : Summable fun n : ℕ => (r + 1) ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => qv_nonneg r _) (fun n => ?_) hs
  rw [mul_one_div]
  exact q_le hr (n + 1) (by omega)

/-- Solution lines 2214-2215: the walk is at `0` only at even times, so `∑_j q_j = ∑_n q_{2n}`. -/
theorem tsum_qv_even {r : ℝ} (hr : 0 < r) : ∑' j, qv r j = ∑' n, qv r (2 * n) := by
  have hodd : Summable fun n => qv r (2 * n + 1) := by
    simp only [qv_odd]
    exact summable_zero
  rw [← tsum_even_add_odd (summable_qv_even hr) hodd]
  simp only [qv_odd, tsum_zero, add_zero]

/-- Solution lines 2212-2213: `∑_{n > M} n^{-2} ≤ 1/M`, in the telescoping form. FILL (minimal): the solution states
the bound; here it is proved by telescoping `1/(n-1) - 1/n ≥ 1/n²`. -/
theorem sum_tail_le (M : ℕ) (hM : 1 ≤ M) (N : ℕ) :
    ∑ i ∈ range N, 1 / ((i : ℝ) + M + 1) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((N : ℝ) + M) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have key : 1 / ((N : ℝ) + M + 1) ^ 2 ≤ 1 / ((N : ℝ) + M) - 1 / (((N + 1 : ℕ) : ℝ) + M) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- Solution lines 2212-2214: summing `q_{2n} ≤ (r+1)²/n²` over `n > M` gives `∑_{n > M} q_{2n} ≤ (r+1)²/M`. -/
theorem tail_le {r : ℝ} (hr : 0 < r) (M : ℕ) (hM : 1 ≤ M) :
    ∑' i, qv r (2 * (i + (M + 1))) ≤ (r + 1) ^ 2 / M := by
  refine Real.tsum_le_of_sum_range_le (fun i => qv_nonneg r _) fun N => ?_
  have hb : ∀ i, qv r (2 * (i + (M + 1))) ≤ (r + 1) ^ 2 * (1 / ((i : ℝ) + M + 1) ^ 2) := by
    intro i
    refine (q_le hr (i + (M + 1)) (by omega)).trans (le_of_eq ?_)
    rw [mul_one_div]
    push_cast
    ring
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc ∑ i ∈ range N, qv r (2 * (i + (M + 1))) ≤ ∑ i ∈ range N, (r + 1) ^ 2 * (1 / ((i : ℝ) + M + 1) ^ 2) :=
        Finset.sum_le_sum fun i _ => hb i
    _ = (r + 1) ^ 2 * ∑ i ∈ range N, 1 / ((i : ℝ) + M + 1) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (r + 1) ^ 2 * (1 / M - 1 / (N + M)) := by gcongr; exact sum_tail_le M hM N
    _ ≤ (r + 1) ^ 2 * (1 / M) := by
        gcongr
        have : 0 ≤ 1 / ((N : ℝ) + M) := by positivity
        linarith
    _ = (r + 1) ^ 2 / M := mul_one_div _ _

/-- Solution lines 2215-2221, Tonelli's theorem: the expected number of visits to `0` before `τ_r` is `∑_j q_j`. -/
theorem visits_eq (r : ℝ) :
    (∫⁻ ω, ∑' j : ℕ, Set.indicator
      {ω' | (zd 2).walkPath 0 ω' j = 0 ∧ (j : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω')}
      (fun _ => (1 : ℝ≥0∞)) ω ∂driverLaw).toReal = ∑' j, qv r j := by
  have hS : ∀ j : ℕ, MeasurableSet {ω' | (zd 2).walkPath 0 ω' j = 0 ∧
      (j : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω')} := fun j =>
    (measurableSet_walk_eq 0 0 j).inter
      (measurable_tau r (Set.to_countable {t : ℕ∞ | (j : ℕ∞) < t}).measurableSet)
  rw [lintegral_tsum fun j => (measurable_const.indicator (hS j)).aemeasurable]
  simp only [lintegral_indicator_const (hS _), one_mul]
  exact ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _

/-- Solution lines 2210-2231: `|E[visits] - (2/π) log r| ≤ C + 2 + 3 + 1` for `r ≥ 2`, where `C` is the constant of
`eq:2dreturn`, `2` bounds the head `∑_{n=1}^M (p_{2n}(0) - q_{2n})` (the term `n = 0` is `p_0(0) - q_0 = 0`), `3` bounds
the tail `∑_{n>M} q_{2n}`, and `1` bounds `(1/π)|log M - 2 log r|`. -/
theorem visits_bound : ∃ K : ℝ, ∀ r : ℝ, 2 ≤ r → |∑' j, qv r j - 2 / Real.pi * Real.log r| ≤ K := by
  obtain ⟨C, hC⟩ := return_sum_estimate
  refine ⟨C + 2 + 3 + 1, fun r hr2 => ?_⟩
  have hr : 0 < r := by linarith
  set M := ⌊r ^ 2⌋₊ with hMdef
  have hr2' : 0 ≤ r ^ 2 := sq_nonneg r
  have hMle : (M : ℝ) ≤ r ^ 2 := Nat.floor_le hr2'
  have hMlt : r ^ 2 < M + 1 := Nat.lt_floor_add_one _
  have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; nlinarith)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  -- the head and the tail
  rw [tsum_qv_even hr, ← (summable_qv_even hr).sum_add_tsum_nat_add (M + 1)]
  have htail := tail_le hr M hM1
  have htail0 : 0 ≤ ∑' i, qv r (2 * (i + (M + 1))) := tsum_nonneg fun i => qv_nonneg r _
  have hhead1 : ∑ n ∈ range (M + 1), qv r (2 * n) ≤ ∑ n ∈ range (M + 1), pv (2 * n) :=
    Finset.sum_le_sum fun n _ => qv_le_pv r _
  -- the term `n = 0` is `p_0(0) - q_0 = 0`; the bound `2/r²` summed over `1 ≤ n ≤ M` is at most `2`
  have hhead2 : ∑ n ∈ range (M + 1), pv (2 * n) - ∑ n ∈ range (M + 1), qv r (2 * n) ≤
      M * (2 / r ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', mul_zero, qv_zero hr, sub_self, add_zero]
    refine (Finset.sum_le_sum fun n _ => pq_sub_le hr (n + 1) (by omega)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hhead3 : (M : ℝ) * (2 / r ^ 2) ≤ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have htail3 : (r + 1) ^ 2 / M ≤ 3 := by
    rw [div_le_iff₀ hMpos]
    nlinarith
  -- `eq:2dreturn` at `n = M`
  have hS := hC M hM1
  rw [sum_range_even (fun k => (driverLaw {ω : ℕ → ℝ | (zd 2).walkPath 0 ω k = 0}).toReal)
    (fun k hk => walk_odd k hk) M] at hS
  change |∑ m ∈ range (M + 1), pv (2 * m) - 1 / Real.pi * Real.log M| ≤ C at hS
  -- `log M = 2 log r + O(1)`
  have hl : Real.log (r ^ 2) = 2 * Real.log r := by
    rw [Real.log_pow]
    norm_num
  have hlog1 : Real.log M ≤ 2 * Real.log r := by
    rw [← hl]
    exact Real.log_le_log hMpos hMle
  have hlog2 : 2 * Real.log r - Real.log 2 ≤ Real.log M := by
    rw [← hl, ← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by norm_num)]; nlinarith)
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hpi : 0 < 1 / Real.pi := by positivity
  have hpi1 : 1 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have h4a : 1 / Real.pi * Real.log M ≤ 1 / Real.pi * (2 * Real.log r) :=
    mul_le_mul_of_nonneg_left hlog1 hpi.le
  have h4b : 1 / Real.pi * (2 * Real.log r) - 1 ≤ 1 / Real.pi * Real.log M := by
    have := mul_le_mul_of_nonneg_left hlog2 hpi.le
    have h5 : 1 / Real.pi * Real.log 2 ≤ 1 := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    nlinarith
  have e2 : 2 / Real.pi * Real.log r = 1 / Real.pi * (2 * Real.log r) := by ring
  rw [e2]
  rw [abs_le] at hS ⊢
  constructor <;> nlinarith

/-- A function within `K` of `a log r` is `a log r (1 + o(1))`. FILL (minimal): the passage from `a log r + O(1)` to
`(a + o(1)) log r` that the solution makes without comment, by dividing by `log r → ∞`. -/
theorem tendsto_div_log {f : ℝ → ℝ} {a K : ℝ} (h : ∀ᶠ r in atTop, |f r - a * Real.log r| ≤ K) :
    Tendsto (fun r => f r / Real.log r) atTop (𝓝 a) := by
  have hK : Tendsto (fun r => K / Real.log r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun r => a - K / Real.log r)
    (h := fun r => a + K / Real.log r) (by simpa using (tendsto_const_nhds (x := a)).sub hK)
    (by simpa using (tendsto_const_nhds (x := a)).add hK) ?_ ?_
  all_goals
    filter_upwards [h, eventually_gt_atTop 1] with r hr h1
    have hl : 0 < Real.log r := Real.log_pos h1
    obtain ⟨h1', h2'⟩ := abs_le.1 hr
    have e' : (f r - a * Real.log r) / Real.log r = f r / Real.log r - a := by
      rw [sub_div, mul_div_cancel_right₀ _ hl.ne']
    have b1 : (f r - a * Real.log r) / Real.log r ≤ K / Real.log r := by gcongr
    have b2 : -K / Real.log r ≤ (f r - a * Real.log r) / Real.log r := by gcongr
    rw [neg_div] at b2
    linarith

/-- Solution lines 2214-2231: the expected number of visits to `0` before `τ_r`, divided by `log r`, tends to `2/π`. -/
theorem visits_limit :
    Tendsto (fun r : ℝ => (∫⁻ ω, ∑' j : ℕ, Set.indicator
      {ω' | (zd 2).walkPath 0 ω' j = 0 ∧ (j : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω')}
      (fun _ => (1 : ℝ≥0∞)) ω ∂driverLaw).toReal / Real.log r) atTop (𝓝 (2 / Real.pi)) := by
  obtain ⟨K, hK⟩ := visits_bound
  refine tendsto_div_log (K := K) ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  rw [visits_eq]
  exact hK r hr

/-- Solution lines 2232-2235: by `eq:thegreenkernel`, `G_{𝔹(0,r)}(0,0) = (1/4) E[visits] = (1/(2π)) log r + O(1)`. -/
theorem green_limit :
    Tendsto (fun r : ℝ => (zdKilledGreen 2 (zdBall 2 r) 0 0).toReal / Real.log r) atTop
      (𝓝 (1 / (2 * Real.pi))) := by
  obtain ⟨K, hK⟩ := visits_bound
  refine tendsto_div_log (K := K / 4) ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hg : (zdKilledGreen 2 (zdBall 2 r) 0 0).toReal = 1 / 4 * ∑' j, qv r j := by
    unfold zdKilledGreen qv
    rw [ENNReal.toReal_mul, ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _]
    congr 1
    rw [ENNReal.toReal_inv]
    norm_num
  rw [hg]
  have := hK r hr
  rw [abs_le] at this ⊢
  have e : 1 / (2 * Real.pi) * Real.log r = 1 / 4 * (2 / Real.pi * Real.log r) := by
    field_simp
    ring
  rw [e]
  constructor <;> linarith [this.1, this.2]

end LaplacianGrowth.ExercisesDiagonalReturnVisits
