import LaplacianGrowth.Divisible.BoundedDegreeCChernoff

/-!
# Part (c) of `t.divsand-bounded-degree` (`chapter-divisible-sandpile.tex`, lines 1229-1312)

If `μ < 1`, the divisible sandpile of i.i.d. bounded masses stabilizes almost surely. Step 1 (visit counts, strong Markov property at successive
visits), Step 2 (Chernoff bound for the payoff at a fixed time, conditionally on the path), Step 3 (the odometer).
-/

open MeasureTheory
open scoped ENNReal
universe u

namespace LaplacianGrowth.BoundedDegreeC
open Digraph DiracPlusOne BoundedDegree
variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-! ### Step 2 (continued): the conditional probability that the payoff is positive -/

section Payoff

open ProbabilityTheory

/-- The payoff `𝖡_n` of the path `p` for the masses `σ` (book lines 677-678, `eq:walkpayoff`):
`∑_{k<n} (σ(p_k) - 1) / deg p_k`. -/
noncomputable def pay (σ : V → ℝ) (n : ℕ) (p : ℕ → V) : ℝ :=
  ∑ k ∈ Finset.range n, (σ (p k) - 1) / G.deg (p k)

theorem cnt_eq_card (v : V) (n : ℕ) (p : ℕ → V) : cnt v n p = ((Finset.range n).filter (fun k => p k = v)).card := by
  unfold cnt
  exact (Finset.card_filter _ _).symm

/-- The payoff as a sum over sites, weighted by visit counts (book lines 1282-1289: `𝖡_n = ∑_v a_v (σ(v) - 1)`). -/
theorem pay_eq (σ : V → ℝ) (n : ℕ) (p : ℕ → V) :
    pay G σ n p = ∑ v ∈ (Finset.range n).image p, (cnt v n p : ℝ) / G.deg v * (σ v - 1) := by
  unfold pay
  rw [Finset.sum_comp (fun v => (σ v - 1) / (G.deg v : ℝ)) p]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, cnt_eq_card]
  ring

theorem sum_cnt_eq (n : ℕ) (p : ℕ → V) : ∑ v ∈ (Finset.range n).image p, (cnt v n p : ℝ) = n := by
  have := Finset.sum_comp (fun _ : V => (1 : ℝ)) p (s := Finset.range n)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [cnt_eq_card]

/-- Conditional on the path, the payoff is positive with probability at most `exp(-c n^{1/4})` when no site is visited
more than `n^{3/4}` times (book lines 1282-1292). -/
theorem path_prob [Infinite V] (hc : G.IsStronglyConnected) (D : ℕ) (hD : ∀ v, G.deg v ≤ D) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {K μ : ℝ} (hK0 : 0 < K) (hK : ∀ᵐ s ∂ν, |s - μ| ≤ K) (hμ : ∫ s, s ∂ν = μ) (h1 : μ < 1)
    (n : ℕ) (hn : 1 ≤ n) (p : ℕ → V) (hmax : ∀ v, (cnt v n p : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 3) :
    iidLaw V ν {σ | 0 < pay G σ n p} ≤
      ENNReal.ofReal (Real.exp (-((1 - μ) ^ 2 / (2 * (D : ℝ) ^ 2 * K ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 4)))) := by
  haveI : Nontrivial V := inferInstance
  have hdeg1 : ∀ v, (1 : ℝ) ≤ G.deg v := fun v => by exact_mod_cast one_le_deg_of_isStronglyConnected G hc v
  have hdegD : ∀ v, (G.deg v : ℝ) ≤ D := fun v => by exact_mod_cast hD v
  have hD1 : (1 : ℝ) ≤ D := (hdeg1 (p 0)).trans (hdegD _)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set a : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow hnR (by norm_num)
  have ha4 : a ^ 4 = n := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  set T := (Finset.range n).image p with hT
  set w : V → ℝ := fun v => (cnt v n p : ℝ) / G.deg v with hw
  have hw0 : ∀ v, 0 ≤ w v := fun v => div_nonneg (Nat.cast_nonneg _) (by linarith [hdeg1 v])
  have hwle : ∀ v, w v ≤ cnt v n p := fun v => by
    simp only [hw]; exact div_le_self (Nat.cast_nonneg _) (hdeg1 v)
  have hwD : ∀ v, (cnt v n p : ℝ) / D ≤ w v := fun v => by
    simp only [hw]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith [hdeg1 v]) (hdegD v)
  have hsumw : (n : ℝ) / D ≤ ∑ v ∈ T, w v := by
    calc (n : ℝ) / D = ∑ v ∈ T, (cnt v n p : ℝ) / D := by rw [← Finset.sum_div, sum_cnt_eq]
      _ ≤ ∑ v ∈ T, w v := Finset.sum_le_sum fun v _ => hwD v
  set A := ∑ v ∈ T, w v ^ 2 with hA
  have hAle : A ≤ a ^ 7 := by
    calc A ≤ ∑ v ∈ T, (cnt v n p : ℝ) * a ^ 3 := by
          refine Finset.sum_le_sum fun v _ => ?_
          calc w v ^ 2 = w v * w v := sq _
            _ ≤ cnt v n p * a ^ 3 :=
              mul_le_mul (hwle v) ((hwle v).trans (hmax v)) (hw0 v) (Nat.cast_nonneg _)
      _ = a ^ 7 := by
          rw [← Finset.sum_mul, sum_cnt_eq, ← ha4]; ring
  have hApos : 0 < A := by
    by_contra hneg
    have h0 : A = 0 := le_antisymm (not_lt.1 hneg) (Finset.sum_nonneg fun v _ => sq_nonneg _)
    have : ∀ v ∈ T, w v = 0 := fun v hv =>
      pow_eq_zero_iff (two_ne_zero) |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg _).1 h0 v hv)
    have hz : ∑ v ∈ T, w v = 0 := Finset.sum_eq_zero this
    have : (0 : ℝ) < n / D := by positivity
    linarith
  set δ := 1 - μ with hδ
  have hδ0 : 0 < δ := by linarith
  set b := δ * n / D with hb
  have hb0 : 0 ≤ b := by positivity
  have hsub : {σ : V → ℝ | 0 < pay G σ n p} ⊆ {σ | b ≤ ∑ v ∈ T, w v * (σ v - μ)} := by
    intro σ hσ
    simp only [Set.mem_setOf_eq] at hσ ⊢
    rw [pay_eq] at hσ
    have h1 : ∑ v ∈ T, (cnt v n p : ℝ) / G.deg v * (σ v - 1) =
        ∑ v ∈ T, w v * (σ v - μ) - δ * ∑ v ∈ T, w v := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [hw, hδ]; ring
    have h2 : b ≤ δ * ∑ v ∈ T, w v := by
      calc b = δ * ((n : ℝ) / D) := by simp only [hb]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsumw hδ0.le
    linarith
  have hch := chernoff (V := V) ν hK0 hK hμ T w hb0
  have hexp : Real.exp (-b ^ 2 / (2 * (K ^ 2 * A))) ≤
      Real.exp (-((1 - μ) ^ 2 / (2 * (D : ℝ) ^ 2 * K ^ 2) * a)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_le_neg_iff]
    have hDpos : (0 : ℝ) < D := by linarith
    have hKA : 0 < 2 * (K ^ 2 * A) := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hKA]
    have hb2 : b ^ 2 = δ ^ 2 * a ^ 8 / D ^ 2 := by
      simp only [hb]; rw [show (n : ℝ) = a ^ 4 from ha4.symm]; field_simp
    rw [hb2]
    have : δ ^ 2 * a * (2 * (K ^ 2 * A)) ≤ δ ^ 2 * a * (2 * (K ^ 2 * a ^ 7)) := by
      gcongr
    calc (1 - μ) ^ 2 * a * (2 * (K ^ 2 * A)) ≤ δ ^ 2 * a * (2 * (K ^ 2 * a ^ 7)) := this
      _ = δ ^ 2 * a ^ 8 / D ^ 2 * (2 * D ^ 2 * K ^ 2) := by field_simp
  calc iidLaw V ν {σ | 0 < pay G σ n p} ≤ iidLaw V ν {σ | b ≤ ∑ v ∈ T, w v * (σ v - μ)} := measure_mono hsub
    _ = ENNReal.ofReal ((iidLaw V ν).real {σ | b ≤ ∑ v ∈ T, w v * (σ v - μ)}) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hch.trans hexp)

omit [DecidableEq V] in
/-- Step 2, averaging over the walk (book lines 1292-1293): if, off a measurable event `E` of the driver sequence, the conditional
probability given the path that `𝖡_n > 0` is at most `ε`, then its average over the masses is at most `P(E) + ε` (Tonelli over the
masses and the driver sequence; the joint measurability of the payoff is a FILL). -/
theorem lintegral_pay_pos_le (hc : G.IsStronglyConnected) [Nontrivial V] (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : V) (n : ℕ)
    {E : Set (ℕ → ℝ)} (hEm : MeasurableSet E) {ε : ℝ≥0∞}
    (hpath : ∀ ω, ω ∉ E → iidLaw V ν {σ | 0 < pay G σ n (G.walkPath x ω)} ≤ ε) :
    ∫⁻ σ, driverLaw {ω | 0 < pay G σ n (G.walkPath x ω)} ∂(iidLaw V ν) ≤ driverLaw E + ε := by
  haveI := G.countable_of_isStronglyConnected hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  -- joint measurability (FILL)
  have hF : Measurable fun q : (V → ℝ) × V => (q.1 q.2 - 1) / (G.deg q.2 : ℝ) :=
    measurable_from_prod_countable_left fun y => by
      show Measurable fun x : V → ℝ => (x y - 1) / (G.deg y : ℝ)
      exact ((measurable_pi_apply y).sub_const 1).div_const _
  have hpay : Measurable fun q : (V → ℝ) × (ℕ → ℝ) => pay G q.1 n (G.walkPath x q.2) := by
    unfold pay
    refine Finset.measurable_sum _ fun k _ => ?_
    exact hF.comp (measurable_fst.prodMk ((measurable_walkPath_apply G x k).comp measurable_snd))
  set W : Set ((V → ℝ) × (ℕ → ℝ)) :=
    {q | 0 < pay G q.1 n (G.walkPath x q.2)} ∩ {q | q.2 ∉ E} with hW
  have hWm : MeasurableSet W :=
    (measurableSet_lt measurable_const hpay).inter (hEm.compl.preimage measurable_snd)
  have hslice : ∀ σ : V → ℝ, {ω | 0 < pay G σ n (G.walkPath x ω)} ⊆ E ∪ Prod.mk σ ⁻¹' W := by
    intro σ ω hω
    by_cases h : ω ∈ E
    · exact Or.inl h
    · exact Or.inr ⟨hω, h⟩
  haveI : IsProbabilityMeasure (iidLaw V ν) := by unfold iidLaw; infer_instance
  have hprod : (iidLaw V ν).prod driverLaw W ≤ ε := by
    rw [Measure.prod_apply_symm hWm]
    calc ∫⁻ ω, iidLaw V ν ((fun σ => (σ, ω)) ⁻¹' W) ∂driverLaw
        ≤ ∫⁻ ω, ε ∂driverLaw := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ E
          · have : (fun σ : V → ℝ => (σ, ω)) ⁻¹' W = ∅ := by
              ext σ; simp [hW, hω]
            rw [this, measure_empty]; exact zero_le
          · refine le_trans (measure_mono ?_) (hpath ω hω)
            intro σ hσ
            exact hσ.1
      _ = ε := by rw [lintegral_const, measure_univ, mul_one]
  calc ∫⁻ σ, driverLaw {ω | 0 < pay G σ n (G.walkPath x ω)} ∂(iidLaw V ν)
      ≤ ∫⁻ σ, (driverLaw E + driverLaw (Prod.mk σ ⁻¹' W)) ∂(iidLaw V ν) :=
        lintegral_mono fun σ => (measure_mono (hslice σ)).trans (measure_union_le _ _)
    _ = driverLaw E + (iidLaw V ν).prod driverLaw W := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, Measure.prod_apply hWm]
    _ ≤ driverLaw E + ε := add_le_add le_rfl hprod

/-- Step 2, conclusion (book lines 1292-1295): `E P_x{𝖡_n > 0} ≤ C n e^{-c n^{1/4}}`. Tonelli over the masses and the driver
sequence, `chernoff` conditionally on the path (`path_prob`) off the event `max_v ℓ_n(v) > n^{3/4}`, and Step 1 on that event.
Assembly: Step 1 on the event (`max_visits_bound`), the conditional bound off it (`path_prob`), and the averaging over the walk
(`lintegral_pay_pos_le`). -/
theorem avg_bound [Infinite V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (D : ℕ) (hD : ∀ v, G.deg v ≤ D) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hb : ∃ C : ℝ, ∀ᵐ s ∂ν, |s| ≤ C)
    (μ : ℝ) (hμ : ∫ s, s ∂ν = μ) (h1 : μ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : V) (n : ℕ), 1 ≤ n →
      ∫⁻ σ, driverLaw {ω | 0 < pay G σ n (G.walkPath x ω)} ∂(iidLaw V ν) ≤
        ENNReal.ofReal (3 * n * Real.exp (-(c * (n : ℝ) ^ ((1 : ℝ) / 4)))) := by
  haveI : Nontrivial V := inferInstance
  haveI := G.countable_of_isStronglyConnected hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨C, hC⟩ := hb
  set K : ℝ := C + |μ| + 1 with hKdef
  have hC0 : 0 ≤ C := by
    obtain ⟨s, hs⟩ := hC.exists
    exact (abs_nonneg s).trans hs
  have hK0 : 0 < K := by positivity
  have hK : ∀ᵐ s ∂ν, |s - μ| ≤ K := by
    filter_upwards [hC] with s hs
    calc |s - μ| ≤ |s| + |μ| := abs_sub _ _
      _ ≤ K := by rw [hKdef]; linarith
  have hD1 : (1 : ℝ) ≤ D := by
    obtain ⟨o⟩ := Infinite.nonempty V
    exact (by exact_mod_cast one_le_deg_of_isStronglyConnected G hc o : (1 : ℝ) ≤ G.deg o).trans
      (by exact_mod_cast hD o)
  set c1 : ℝ := (1 - μ) ^ 2 / (2 * (D : ℝ) ^ 2 * K ^ 2) with hc1
  set c2 : ℝ := Real.log 2 / (4 * D + 1) with hc2
  have hc1pos : 0 < c1 := by
    have : 0 < 1 - μ := by linarith
    positivity
  have hc2pos : 0 < c2 := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    positivity
  refine ⟨min c1 c2, lt_min hc1pos hc2pos, fun x n hn => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set a : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow hnR (by norm_num)
  set c := min c1 c2 with hcdef
  set E : Set (ℕ → ℝ) := {ω | ∃ v, a ^ 3 < (cnt v n (G.walkPath x ω) : ℝ)} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋃ v : V, {ω | a ^ 3 < (cnt v n (G.walkPath x ω) : ℝ)} := by ext ω; simp [hE]
    rw [this]
    exact MeasurableSet.iUnion fun v =>
      measurableSet_lt measurable_const (measurable_from_nat.comp (measurable_cnt G x v n))
  -- Step 1 (visit counts)
  have hE1 : driverLaw E ≤ ENNReal.ofReal (2 * n * Real.exp (-(c * a))) := by
    refine (max_visits_bound G hs hsym hc D hD x n hn).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : (1 / 2 : ℝ) ^ (a / (4 * D + 1)) = Real.exp (-(c2 * a)) := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, hc2]
      congr 1; ring
    rw [hexp]
    have : Real.exp (-(c2 * a)) ≤ Real.exp (-(c * a)) := by
      refine Real.exp_le_exp.2 ?_
      have : c ≤ c2 := min_le_right _ _
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  -- Step 2 (conditional on the path)
  have hpath : ∀ ω, ω ∉ E → iidLaw V ν {σ | 0 < pay G σ n (G.walkPath x ω)} ≤ ENNReal.ofReal (Real.exp (-(c * a))) := by
    intro ω hω
    refine (path_prob G hc D hD ν hK0 hK hμ h1 n hn (G.walkPath x ω) fun v => ?_).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    · by_contra h
      exact hω ⟨v, not_le.1 h⟩
    · have : c ≤ c1 := min_le_left _ _
      nlinarith
  calc ∫⁻ σ, driverLaw {ω | 0 < pay G σ n (G.walkPath x ω)} ∂(iidLaw V ν)
      ≤ driverLaw E + ENNReal.ofReal (Real.exp (-(c * a))) := lintegral_pay_pos_le G hc ν x n hEm hpath
    _ ≤ ENNReal.ofReal (2 * n * Real.exp (-(c * a))) + ENNReal.ofReal (Real.exp (-(c * a))) := add_le_add hE1 le_rfl
    _ = ENNReal.ofReal (2 * n * Real.exp (-(c * a)) + Real.exp (-(c * a))) :=
        (ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [Real.exp_pos (-(c * a))]

end Payoff

/-! ### Step 3: the odometer -/

section Odometer

/-- The indicator `1{𝖡_n > 0}` of a path. -/
noncomputable def posInd (σ : V → ℝ) (n : ℕ) (p : ℕ → V) : ℝ := if 0 < pay G σ n p then 1 else 0

omit [DecidableEq V] in
theorem posInd_nonneg (σ : V → ℝ) (n : ℕ) (p : ℕ → V) : 0 ≤ posInd G σ n p := by
  unfold posInd; split_ifs <;> norm_num

omit [DecidableEq V] in
/-- `𝖡_0 = 0`. -/
theorem pay_zero (σ : V → ℝ) (p : ℕ → V) : pay G σ 0 p = 0 := by simp [pay]

/-- The running maximum `max_{k ≤ m} 𝖡_k` of the payoff (book line 1298). -/
noncomputable def runMax (σ : V → ℝ) (p : ℕ → V) : ℕ → ℝ
  | 0 => pay G σ 0 p
  | m + 1 => max (runMax σ p m) (pay G σ (m + 1) p)

omit [DecidableEq V] in
/-- The defining recursion of `max_{k ≤ m} 𝖡_k`. -/
theorem runMax_succ (σ : V → ℝ) (p : ℕ → V) (m : ℕ) :
    runMax G σ p (m + 1) = max (runMax G σ p m) (pay G σ (m + 1) p) := rfl

omit [DecidableEq V] in
/-- FILL (book line 1298): the running maximum is one of the values `𝖡_k`, `k ≤ m`. -/
theorem exists_eq_runMax (σ : V → ℝ) (p : ℕ → V) (m : ℕ) : ∃ k ≤ m, runMax G σ p m = pay G σ k p := by
  induction m with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ m ih =>
    obtain ⟨k, hk, he⟩ := ih
    rcases max_choice (runMax G σ p m) (pay G σ (m + 1) p) with h | h
    · exact ⟨k, by omega, by rw [runMax_succ, h, he]⟩
    · exact ⟨m + 1, le_rfl, by rw [runMax_succ, h]⟩

omit [DecidableEq V] in
/-- FILL (book line 1298): `𝖡_k ≤ max_{j ≤ m} 𝖡_j` for `k ≤ m`. -/
theorem pay_le_runMax (σ : V → ℝ) (p : ℕ → V) {k m : ℕ} (h : k ≤ m) : pay G σ k p ≤ runMax G σ p m := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact le_rfl
  | succ m ih =>
    rw [runMax_succ]
    rcases Nat.lt_or_ge k (m + 1) with hk | hk
    · exact (ih (by omega)).trans (le_max_left _ _)
    · obtain rfl : k = m + 1 := by omega
      exact le_max_right _ _

omit [DecidableEq V] in
/-- FILL (book line 1298): `max_{k ≤ m} 𝖡_k ≥ 𝖡_0 = 0`. -/
theorem runMax_nonneg (σ : V → ℝ) (p : ℕ → V) (m : ℕ) : 0 ≤ runMax G σ p m := by
  have := pay_le_runMax G σ p (Nat.zero_le m)
  rwa [pay_zero] at this

omit [DecidableEq V] in
/-- Book lines 1297-1299: "Each increment of the payoff is at most `C_0` and `𝖡_0 = 0`, so `max_{k ≤ n} 𝖡_k` increases in `n` only
at times `n` with `𝖡_n > 0`, and then by at most `C_0`." -/
theorem runMax_succ_le (σ : V → ℝ) {C0 : ℝ} (hC0 : 0 ≤ C0) (hζ : ∀ v, (σ v - 1) / G.deg v ≤ C0) (p : ℕ → V) (m : ℕ) :
    runMax G σ p (m + 1) ≤ runMax G σ p m + C0 * posInd G σ (m + 1) p := by
  rw [runMax_succ]
  by_cases h : 0 < pay G σ (m + 1) p
  · have hi : posInd G σ (m + 1) p = 1 := by simp [posInd, h]
    have hstep : pay G σ (m + 1) p = pay G σ m p + (σ (p m) - 1) / G.deg (p m) := by
      unfold pay; rw [Finset.sum_range_succ]
    have hm := pay_le_runMax G σ p (le_refl m)
    rw [hi, mul_one]
    exact max_le (by linarith) (by linarith [hζ (p m)])
  · have hi : posInd G σ (m + 1) p = 0 := by simp [posInd, h]
    rw [hi, mul_zero, add_zero]
    exact max_le le_rfl ((not_lt.1 h).trans (runMax_nonneg G σ p m))

omit [DecidableEq V] in
/-- Hence `max_{k ≤ m} 𝖡_k ≤ C_0 ∑_{1 ≤ n ≤ m} 1{𝖡_n > 0}` (book lines 1297-1300; `max_{k ≤ 0} 𝖡_k = 𝖡_0 = 0`). -/
theorem runMax_le_count (σ : V → ℝ) {C0 : ℝ} (hC0 : 0 ≤ C0) (hζ : ∀ v, (σ v - 1) / G.deg v ≤ C0) (p : ℕ → V) (m : ℕ) :
    runMax G σ p m ≤ C0 * ∑ n ∈ Finset.range m, posInd G σ (n + 1) p := by
  induction m with
  | zero => show pay G σ 0 p ≤ _; simp [pay_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [runMax_succ_le G σ hC0 hζ p m]

omit [DecidableEq V] in
/-- Book line 1300: "Hence `sup_n 𝖡_n ≤ C_0 ∑_{n ≥ 1} 1{𝖡_n > 0}`", the supremum taken in `[0, ∞]` (it is `≥ 𝖡_0 = 0`). -/
theorem sup_pay_le (σ : V → ℝ) {C0 : ℝ} (hC0 : 0 ≤ C0) (hζ : ∀ v, (σ v - 1) / G.deg v ≤ C0) (p : ℕ → V) :
    ⨆ n, ENNReal.ofReal (pay G σ n p) ≤ ENNReal.ofReal C0 * ∑' n : ℕ, ENNReal.ofReal (posInd G σ (n + 1) p) := by
  refine iSup_le fun n => ?_
  calc ENNReal.ofReal (pay G σ n p) ≤ ENNReal.ofReal (C0 * ∑ k ∈ Finset.range n, posInd G σ (k + 1) p) :=
        ENNReal.ofReal_le_ofReal ((pay_le_runMax G σ p le_rfl).trans (runMax_le_count G σ hC0 hζ p n))
    _ = ENNReal.ofReal C0 * ∑ k ∈ Finset.range n, ENNReal.ofReal (posInd G σ (k + 1) p) := by
        rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_sum_of_nonneg fun k _ => posInd_nonneg G σ _ p]
    _ ≤ _ := mul_le_mul' le_rfl (ENNReal.sum_le_tsum _)

omit [DecidableEq V] in
/-- FILL (measurability): `ω ↦ 𝖡_n` along the walk driven by `ω`. -/
theorem measurable_pay [Countable V] (σ : V → ℝ) (x : V) (n : ℕ) :
    Measurable fun ω : ℕ → ℝ => pay G σ n (G.walkPath x ω) := by
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  unfold pay
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_of_countable fun v : V => (σ v - 1) / (G.deg v : ℝ)).comp (measurable_walkPath_apply G x k)

omit [DecidableEq V] in
/-- FILL (measurability): the event `{𝖡_n > 0}`. -/
theorem measurableSet_pos [Countable V] (σ : V → ℝ) (x : V) (n : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | 0 < pay G σ n (G.walkPath x ω)} :=
  measurableSet_lt measurable_const (measurable_pay G σ x n)

omit [DecidableEq V] in
/-- FILL (measurability): `ω ↦ max_{k ≤ m} 𝖡_k`. -/
theorem measurable_runMax [Countable V] (σ : V → ℝ) (x : V) (m : ℕ) :
    Measurable fun ω : ℕ → ℝ => runMax G σ (G.walkPath x ω) m := by
  induction m with
  | zero => exact measurable_pay G σ x 0
  | succ m ih => exact ih.max (measurable_pay G σ x (m + 1))

omit [DecidableEq V] in
/-- FILL: `1{𝖡_n > 0}` as an indicator of an event of the driver, so that its integral is `P_x{𝖡_n > 0}`. -/
theorem ofReal_posInd_eq (σ : V → ℝ) (n : ℕ) (x : V) :
    (fun ω : ℕ → ℝ => ENNReal.ofReal (posInd G σ n (G.walkPath x ω))) =
      {ω : ℕ → ℝ | 0 < pay G σ n (G.walkPath x ω)}.indicator 1 := by
  funext ω
  by_cases h : 0 < pay G σ n (G.walkPath x ω) <;> simp [posInd, h, Set.indicator]

omit [DecidableEq V] in
/-- Book lines 1300-1302: by `c.rwrep-infinite` (`divOdometerInf_eq_iSup_walkExp`), `u_∞(x)` is the supremum of `E_x[𝖡_T]` over
bounded stopping times `T`, and each such expectation is at most `E_x[sup_n 𝖡_n]` (for `T ≤ N`, `𝖡_T ≤ max_{k ≤ N} 𝖡_k ≤ sup_n 𝖡_n`). FILL: integrability of `𝖡_T`
and of `max_{k ≤ N} 𝖡_k`, both bounded by `N (C + 1)`. -/
theorem odometer_le_expected_sup (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Nontrivial V]
    (σ : V → ℝ) {C : ℝ} (hσ : ∀ v, |σ v| ≤ C) (x : V) :
    G.divOdometerInf σ x ≤ ∫⁻ ω, ⨆ n, ENNReal.ofReal (pay G σ n (G.walkPath x ω)) ∂driverLaw := by
  haveI := G.countable_of_isStronglyConnected hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hdeg1 : ∀ v, (1 : ℝ) ≤ G.deg v := fun v => by exact_mod_cast one_le_deg_of_isStronglyConnected G hc v
  have hζ : ∀ v, |(σ v - 1) / G.deg v| ≤ C + 1 := by
    intro v
    rw [abs_div, abs_of_pos (by linarith [hdeg1 v] : (0 : ℝ) < G.deg v)]
    calc |σ v - 1| / G.deg v ≤ |σ v - 1| := div_le_self (abs_nonneg _) (hdeg1 v)
      _ ≤ |σ v| + 1 := by simpa using abs_sub (σ v) 1
      _ ≤ C + 1 := by linarith [hσ v]
  rw [G.divOdometerInf_eq_iSup_walkExp hs hsym hc σ x]
  refine iSup_le fun T => iSup_le fun hT => iSup_le fun hb => ?_
  obtain ⟨N, hN⟩ := hb
  set ζ : V → ℝ := fun v => (σ v - 1) / G.deg v with hζdef
  have hm : Measurable fun ω => rwRepPayoff ζ T (G.walkPath x ω) :=
    (rwRep_measurable_payoff ζ hT hN).comp (measurable_walkPath G x)
  have hint : Integrable (fun ω => rwRepPayoff ζ T (G.walkPath x ω)) driverLaw :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact rwRep_payoff_bound ζ hζ T hN _)
  have hMi : Integrable (fun ω => runMax G σ (G.walkPath x ω) N) driverLaw :=
    Integrable.of_bound (measurable_runMax G σ x N).aestronglyMeasurable (N * (C + 1)) (ae_of_all _ fun ω => by
      obtain ⟨k, hk, he⟩ := exists_eq_runMax G σ (G.walkPath x ω) N
      rw [Real.norm_eq_abs, he]
      exact rwRep_payoff_bound ζ hζ (fun _ => k) (fun _ => hk) (G.walkPath x ω))
  have hle : ∀ ω, rwRepPayoff ζ T (G.walkPath x ω) ≤ runMax G σ (G.walkPath x ω) N := fun ω =>
    pay_le_runMax G σ (G.walkPath x ω) (hN (G.walkPath x ω))
  have hsup : ∀ ω, ENNReal.ofReal (runMax G σ (G.walkPath x ω) N) ≤
      ⨆ n, ENNReal.ofReal (pay G σ n (G.walkPath x ω)) := fun ω => by
    obtain ⟨k, -, he⟩ := exists_eq_runMax G σ (G.walkPath x ω) N
    rw [he]
    exact le_iSup (fun n => ENNReal.ofReal (pay G σ n (G.walkPath x ω))) k
  calc ENNReal.ofReal (G.walkExp x fun p => ∑ k ∈ Finset.range (T p), (σ (p k) - 1) / G.deg (p k))
      ≤ ENNReal.ofReal (∫ ω, runMax G σ (G.walkPath x ω) N ∂driverLaw) :=
        ENNReal.ofReal_le_ofReal (integral_mono hint hMi hle)
    _ = ∫⁻ ω, ENNReal.ofReal (runMax G σ (G.walkPath x ω) N) ∂driverLaw :=
        ofReal_integral_eq_lintegral_ofReal hMi (ae_of_all _ fun ω => runMax_nonneg G σ _ N)
    _ ≤ _ := lintegral_mono hsup

omit [DecidableEq V] in
/-- Book lines 1300-1304 (Tonelli for the sum over `n`): `E_x[sup_n 𝖡_n] ≤ C_0 ∑_{n ≥ 1} P_x{𝖡_n > 0}`. -/
theorem expected_sup_le [Countable V] (σ : V → ℝ) {C0 : ℝ} (hC0 : 0 ≤ C0) (hζ : ∀ v, (σ v - 1) / G.deg v ≤ C0) (x : V) :
    ∫⁻ ω, ⨆ n, ENNReal.ofReal (pay G σ n (G.walkPath x ω)) ∂driverLaw ≤
      ENNReal.ofReal C0 * ∑' n : ℕ, driverLaw {ω | 0 < pay G σ (n + 1) (G.walkPath x ω)} := by
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (posInd G σ (n + 1) (G.walkPath x ω))) driverLaw := fun n => by
    rw [ofReal_posInd_eq G σ (n + 1) x]
    exact (measurable_one.indicator (measurableSet_pos G σ x (n + 1))).aemeasurable
  calc ∫⁻ ω, ⨆ n, ENNReal.ofReal (pay G σ n (G.walkPath x ω)) ∂driverLaw
      ≤ ∫⁻ ω, ENNReal.ofReal C0 * ∑' n : ℕ, ENNReal.ofReal (posInd G σ (n + 1) (G.walkPath x ω)) ∂driverLaw :=
        lintegral_mono fun ω => sup_pay_le G σ hC0 hζ _
    _ = ENNReal.ofReal C0 * ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (posInd G σ (n + 1) (G.walkPath x ω)) ∂driverLaw := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hm]
    _ = _ := by
        congr 1
        refine tsum_congr fun n => ?_
        rw [ofReal_posInd_eq G σ (n + 1) x, lintegral_indicator_one (measurableSet_pos G σ x (n + 1))]

omit [DecidableEq V] in
/-- Book lines 1297-1304 at one starting point: `u_∞(x) ≤ E_x[sup_n 𝖡_n] ≤ C_0 ∑_{n ≥ 1} P_x{𝖡_n > 0}` (`C_0 = C + 1`). -/
theorem odometer_le_count (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Nontrivial V]
    (σ : V → ℝ) {C : ℝ} (hσ : ∀ v, |σ v| ≤ C) (x : V) :
    G.divOdometerInf σ x ≤ ENNReal.ofReal (C + 1) * ∑' n : ℕ, driverLaw {ω | 0 < pay G σ (n + 1) (G.walkPath x ω)} := by
  haveI := G.countable_of_isStronglyConnected hc
  have hdeg1 : ∀ v, (1 : ℝ) ≤ G.deg v := fun v => by exact_mod_cast one_le_deg_of_isStronglyConnected G hc v
  have hC0 : 0 ≤ C + 1 := by
    obtain ⟨o⟩ : Nonempty V := inferInstance
    linarith [(abs_nonneg (σ o)).trans (hσ o)]
  have hζ : ∀ v, (σ v - 1) / G.deg v ≤ C + 1 := fun v => by
    calc (σ v - 1) / G.deg v ≤ |σ v - 1| / G.deg v := div_le_div_of_nonneg_right (le_abs_self _) (by linarith [hdeg1 v])
      _ ≤ |σ v - 1| := div_le_self (abs_nonneg _) (hdeg1 v)
      _ ≤ |σ v| + 1 := by simpa using abs_sub (σ v) 1
      _ ≤ C + 1 := by linarith [hσ v]
  exact (odometer_le_expected_sup G hs hsym hc σ hσ x).trans (expected_sup_le G σ hC0 hζ x)

theorem summable_poly_exp {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => 3 * (n : ℝ) * Real.exp (-(c * (n : ℝ) ^ ((1 : ℝ) / 4)))) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      3 * (n : ℝ) * Real.exp (-(c * (n : ℝ) ^ ((1 : ℝ) / 4))) ≤ 3 * (Nat.factorial 12 : ℝ) / c ^ 12 * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    set a : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos hnR _
    have ha4 : a ^ 4 = n := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
    have h12 := Real.pow_div_factorial_le_exp (c * a) (by positivity) 12
    have hpow : (c * a) ^ 12 = c ^ 12 * (n : ℝ) ^ 3 := by
      rw [mul_pow, show a ^ 12 = (a ^ 4) ^ 3 by ring, ha4]
    rw [hpow] at h12
    have hfac : (0 : ℝ) < (Nat.factorial 12 : ℝ) := by exact_mod_cast Nat.factorial_pos 12
    have hexp : Real.exp (-(c * a)) = (Real.exp (c * a))⁻¹ := Real.exp_neg _
    rw [hexp]
    have hc12 : 0 < c ^ 12 := by positivity
    have hexpos : 0 < Real.exp (c * a) := Real.exp_pos _
    rw [div_le_iff₀ hfac] at h12
    rw [show 3 * (n : ℝ) * (Real.exp (c * a))⁻¹ = 3 * n / Real.exp (c * a) by ring,
      show 3 * (Nat.factorial 12 : ℝ) / c ^ 12 * (1 / (n : ℝ) ^ 2) = 3 * (Nat.factorial 12 : ℝ) / (c ^ 12 * (n : ℝ) ^ 2) by
        field_simp]
    rw [div_le_div_iff₀ hexpos (by positivity)]
    nlinarith [h12, hnR, pow_pos hnR 2, pow_pos hnR 3]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).mul_left (3 * (Nat.factorial 12 : ℝ) / c ^ 12))
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact hbound n h

omit [DecidableEq V] in
theorem measurableSet_joint [Countable V] (x : V) (n : ℕ) :
    MeasurableSet {q : (V → ℝ) × (ℕ → ℝ) | 0 < pay G q.1 n (G.walkPath x q.2)} := by
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hF : Measurable fun q : (V → ℝ) × V => (q.1 q.2 - 1) / (G.deg q.2 : ℝ) :=
    measurable_from_prod_countable_left fun y => by
      show Measurable fun x : V → ℝ => (x y - 1) / (G.deg y : ℝ)
      exact ((measurable_pi_apply y).sub_const 1).div_const _
  have hpay : Measurable fun q : (V → ℝ) × (ℕ → ℝ) => pay G q.1 n (G.walkPath x q.2) := by
    unfold pay
    refine Finset.measurable_sum _ fun k _ => ?_
    exact hF.comp (measurable_fst.prodMk ((measurable_walkPath_apply G x k).comp measurable_snd))
  exact measurableSet_lt measurable_const hpay

/-- Part (c) of `t.divsand-bounded-degree` (book lines 1229-1311): if `μ < 1`, the divisible sandpile with i.i.d. bounded masses
stabilizes almost surely. -/
theorem stabilizes_of_lt_one (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (D : ℕ) (hD : ∀ v, G.deg v ≤ D) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hb : ∃ C : ℝ, ∀ᵐ s ∂ν, |s| ≤ C)
    (μ : ℝ) (hμ : ∫ s, s ∂ν = μ) (h1 : μ < 1) : ∀ᵐ σ ∂(iidLaw V ν), G.DivStabilizes σ := by
  haveI : Nontrivial V := inferInstance
  haveI := G.countable_of_isStronglyConnected hc
  haveI : IsProbabilityMeasure (iidLaw V ν) := by unfold iidLaw; infer_instance
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨c, hc0, havg⟩ := avg_bound G hs hsym hc D hD ν hb μ hμ h1
  obtain ⟨C, hC⟩ := hb
  obtain ⟨o⟩ := Infinite.nonempty V
  -- the bound `C_0 ∑_{n ≥ 1} C n e^{-c n^{1/4}} < ∞` of Step 2, the same for every starting point
  set K : ℝ≥0∞ := ENNReal.ofReal (C + 1) *
    ∑' n : ℕ, ENNReal.ofReal (3 * ((n + 1 : ℕ) : ℝ) * Real.exp (-(c * ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)))) with hKdef
  have hsum : Summable (fun n : ℕ => 3 * ((n + 1 : ℕ) : ℝ) * Real.exp (-(c * ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)))) :=
    (summable_nat_add_iff 1).2 (summable_poly_exp hc0)
  have hK : K ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  -- Tonelli and Step 2: `E [C_0 ∑_{n ≥ 1} P_x{𝖡_n > 0}] ≤ K` for every `x`
  have hR : ∀ x, ∫⁻ σ, ENNReal.ofReal (C + 1) * ∑' n : ℕ, driverLaw {ω | 0 < pay G σ (n + 1) (G.walkPath x ω)} ∂(iidLaw V ν) ≤ K := by
    intro x
    have hqm : ∀ n : ℕ, Measurable fun σ => driverLaw {ω | 0 < pay G σ (n + 1) (G.walkPath x ω)} := fun n =>
      measurable_measure_prodMk_left (ν := driverLaw) (measurableSet_joint G x (n + 1))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum fun n => (hqm n).aemeasurable]
    exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun n => havg x (n + 1) (by omega))
  -- the display of book lines 1304-1309: `sup_x E u_∞(x) ≤ C_0 sup_x ∑_{n ≥ 1} E P_x{𝖡_n > 0} < ∞`
  have hbd : ∀ᵐ σ ∂(iidLaw V ν), ∀ v, |σ v| ≤ C := ae_all_iff.2 fun v => coord_ae_bound ν hC v
  have hE : ∀ x, ∫⁻ σ, G.divOdometerInf σ x ∂(iidLaw V ν) ≤ K := fun x =>
    (lintegral_mono_ae (hbd.mono fun σ hσ => odometer_le_count G hs hsym hc σ hσ x)).trans (hR x)
  -- "In particular, the odometer is finite almost surely": `u_∞(o) = sup_k U_k(o)` is measurable with finite mean
  have hmeas : Measurable fun σ => G.divOdometerInf σ o := by
    have e : (fun σ => G.divOdometerInf σ o) = fun σ => ⨆ k, ENNReal.ofReal (G.parallelOdometer σ k o) := by
      funext σ
      rw [← G.procOdometer_parallelProc_eq_divOdometerInf hs hsym hc σ o, G.procOdometer_parallelProc]
    rw [e]
    exact Measurable.iSup fun k => ENNReal.measurable_ofReal.comp (G.measurable_parallelOdometer k o)
  have hfin : ∀ᵐ σ ∂(iidLaw V ν), G.divOdometerInf σ o < ⊤ := ae_lt_top hmeas ((hE o).trans_lt hK.lt_top).ne
  -- "and the sandpile stabilizes almost surely"
  filter_upwards [hfin] with σ hσ
  rw [G.divStabilizes_iff_nonempty hs hc]
  by_contra hne
  have hemp : G.divF σ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
  have htop : G.divOdometerInf σ o = ⊤ := by
    unfold Digraph.divOdometerInf
    simp [hemp]
  rw [htop] at hσ
  exact lt_irrefl _ hσ

end Odometer

end LaplacianGrowth.BoundedDegreeC
