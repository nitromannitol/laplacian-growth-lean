import LaplacianGrowth.Divisible.PoissonClocksRings
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Poisson clocks (`E.poisson2`): chains of rings backwards in time

`chapter-divisible-sandpile.tex` at pin 65beea4, lines 479-488: for `v₀ ∈ V`, `t₀ > 0` and `N ≥ 1`, the event
`A_N(v₀, t₀)` that there are clock rings `t₀ > t_1 > ⋯ > t_N > 0` at vertices `v_1, …, v_N` with `v_j = v_{j-1}` or
`v_j ∼ v_{j-1}` has probability at most `(deg_max + 1)^N t₀^N / N!`.

This file holds the bound for one sequence of vertices: the expected number of chains of rings
`t₀ > t_1 > ⋯ > t_N > 0` at given vertices `v_1, …, v_N` is at most `t₀^N / N!` (`measure_chainEvent_nil_le`). FILL:
the book states this bound without computation. The rings are removed one at a time, the latest first
(`tsum_lintegral_chainWeight_cons_le`): given the other rings of the chain, the expected number of choices of the
latest ring, with weight `(t₀ - t_1)^m / m!`, is at most `(t₀ - t_2)^{m+1} / (m+1)!`.
-/

namespace LaplacianGrowth.PoissonClocks

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

variable {V : Type u}

/-! ### Chains of rings -/

/-- The time of the latest ring of a chain of rings (a list of pairs (vertex, index of the ring), the latest ring
first); `0` for the empty chain. -/
def chainTop (ω : V × ℕ → ℝ) : List (V × ℕ) → ℝ
  | [] => 0
  | e :: _ => ringTime ω e.1 e.2

/-- The rings of the list are at decreasing positive times: `t_1 > t_2 > ⋯ > t_N > 0` (`E.poisson2`, 65beea4 line 480). -/
def IsRingChain (ω : V × ℕ → ℝ) : List (V × ℕ) → Prop
  | [] => True
  | e :: c => chainTop ω c < ringTime ω e.1 e.2 ∧ IsRingChain ω c

/-- The coordinates (increments of the clocks) that the ring times of a chain depend on. -/
def chainSupport [DecidableEq V] : List (V × ℕ) → Finset (V × ℕ)
  | [] => ∅
  | e :: c => ((Finset.range e.2).image fun j => (e.1, j)) ∪ chainSupport c

/-- The largest index of a ring of the chain at the vertex `u` (`0` if there is none). -/
def chainIndex [DecidableEq V] (u : V) : List (V × ℕ) → ℕ
  | [] => 0
  | e :: c => if e.1 = u then max e.2 (chainIndex u c) else chainIndex u c

lemma measurable_chainTop (c : List (V × ℕ)) : Measurable fun ω : V × ℕ → ℝ => chainTop ω c := by
  cases c with
  | nil => exact measurable_const
  | cons e c => exact measurable_ringTime e.1 e.2

lemma measurableSet_isRingChain (c : List (V × ℕ)) : MeasurableSet {ω : V × ℕ → ℝ | IsRingChain ω c} := by
  induction c with
  | nil => exact MeasurableSet.univ
  | cons e c ih => exact (measurableSet_lt (measurable_chainTop c) (measurable_ringTime e.1 e.2)).inter ih

lemma chainTop_nonneg {ω : V × ℕ → ℝ} : ∀ {c : List (V × ℕ)}, IsRingChain ω c → 0 ≤ chainTop ω c
  | [], _ => le_rfl
  | _ :: c, h => (chainTop_nonneg (c := c) h.2).trans h.1.le

lemma ringTime_le_chainTop {ω : V × ℕ → ℝ} :
    ∀ {c : List (V × ℕ)}, IsRingChain ω c → ∀ e ∈ c, ringTime ω e.1 e.2 ≤ chainTop ω c
  | [], _, e, he => by simp at he
  | e' :: c, h, e, he => by
    rcases List.mem_cons.1 he with rfl | he'
    · exact le_rfl
    · exact (ringTime_le_chainTop (c := c) h.2 e he').trans h.1.le

lemma ringTime_mono {ω : V × ℕ → ℝ} {u : V} (hω : ∀ j, 0 ≤ ω (u, j)) {k K : ℕ} (hk : k ≤ K) :
    ringTime ω u k ≤ ringTime ω u K :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ => hω j

variable [DecidableEq V]

lemma lt_chainIndex_of_mem_chainSupport {u : V} {j : ℕ} :
    ∀ {c : List (V × ℕ)}, (u, j) ∈ chainSupport c → j < chainIndex u c
  | [], h => by simp [chainSupport] at h
  | e :: c, h => by
    rcases Finset.mem_union.1 h with h1 | h2
    · obtain ⟨j', hj', hj⟩ := Finset.mem_image.1 h1
      have h1 : e.1 = u := (Prod.ext_iff.1 hj).1
      have h2 : j' = j := (Prod.ext_iff.1 hj).2
      have h3 := Finset.mem_range.1 hj'
      simp only [chainIndex, if_pos h1]
      omega
    · have := lt_chainIndex_of_mem_chainSupport (c := c) h2
      simp only [chainIndex]
      split_ifs <;> omega

lemma chainIndex_eq_zero_or_mem (u : V) : ∀ c : List (V × ℕ), chainIndex u c = 0 ∨ (u, chainIndex u c) ∈ c
  | [] => Or.inl rfl
  | e :: c => by
    by_cases h : e.1 = u
    · simp only [chainIndex, if_pos h]
      rcases le_total e.2 (chainIndex u c) with h1 | h1
      · rw [max_eq_right h1]
        exact (chainIndex_eq_zero_or_mem u c).imp id fun h => List.mem_cons_of_mem _ h
      · rw [max_eq_left h1]
        exact Or.inr (List.mem_cons.2 (Or.inl (Prod.ext h.symm rfl)))
    · simp only [chainIndex, if_neg h]
      exact (chainIndex_eq_zero_or_mem u c).imp id fun h => List.mem_cons_of_mem _ h

lemma chainTop_congr {a b : V × ℕ → ℝ} :
    ∀ {c : List (V × ℕ)}, (∀ i ∈ chainSupport c, a i = b i) → chainTop a c = chainTop b c
  | [], _ => rfl
  | e :: _, h => dependsOn_ringTime e.1 e.2 fun i hi =>
      h i (Finset.mem_union_left _ (Finset.mem_coe.1 hi))

lemma isRingChain_congr {a b : V × ℕ → ℝ} :
    ∀ {c : List (V × ℕ)}, (∀ i ∈ chainSupport c, a i = b i) → (IsRingChain a c ↔ IsRingChain b c)
  | [], _ => Iff.rfl
  | e :: c, h => by
    have h1 : ringTime a e.1 e.2 = ringTime b e.1 e.2 :=
      dependsOn_ringTime e.1 e.2 fun i hi => h i (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    have h2 : ∀ i ∈ chainSupport c, a i = b i := fun i hi => h i (Finset.mem_union_right _ hi)
    simp only [IsRingChain, h1, chainTop_congr h2, isRingChain_congr h2]

/-! ### The weights `(t₀ - t)^m / m!` -/

/-- The weight `(t₀ - t)^m / m!` for `t < t₀`, and `0` for `t ≥ t₀`. -/
noncomputable def ringWeight (t₀ : ℝ) (m : ℕ) (t : ℝ) : ℝ≥0∞ :=
  if t < t₀ then ENNReal.ofReal ((t₀ - t) ^ m / (m.factorial : ℝ)) else 0

lemma measurable_ringWeight (t₀ : ℝ) (m : ℕ) : Measurable (ringWeight t₀ m) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (ENNReal.measurable_ofReal.comp (((measurable_const.sub measurable_id).pow_const m).div_const _))
    measurable_const

/-- `∫_t^∞ (t₀ - r)_+^m / m! dr = (t₀ - t)_+^{m+1} / (m+1)!`. -/
lemma setLIntegral_Ioi_ringWeight (t₀ : ℝ) (m : ℕ) (t : ℝ) :
    ∫⁻ r in Ioi t, ringWeight t₀ m r = ringWeight t₀ (m + 1) t := by
  by_cases ht : t < t₀
  · have h1 : ∫⁻ r in Ioi t, ringWeight t₀ m r =
        ∫⁻ r in Ioc t t₀, ENNReal.ofReal ((t₀ - r) ^ m / (m.factorial : ℝ)) := by
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun r => ?_
      by_cases h1 : t < r <;> by_cases h2 : r < t₀ <;> simp [indicator, ringWeight, h1, h2]
    have hint : ∫ r in t..t₀, (t₀ - r) ^ m / (m.factorial : ℝ) =
        (t₀ - t) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ m / (m.factorial : ℝ)) t₀,
        intervalIntegral.integral_div, integral_pow, sub_self, zero_pow (Nat.succ_ne_zero m), sub_zero,
        Nat.factorial_succ]
      have : (m.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc t t₀)] fun r => (t₀ - r) ^ m / (m.factorial : ℝ) :=
      (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr =>
        div_nonneg (pow_nonneg (sub_nonneg.2 hr.2) _) (Nat.cast_nonneg _))
    have hcont : Continuous fun r : ℝ => (t₀ - r) ^ m / (m.factorial : ℝ) := by fun_prop
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc hnn,
      ← intervalIntegral.integral_of_le ht.le, hint, ringWeight, if_pos ht]
  · have h0 : (Ioi t).indicator (ringWeight t₀ m) = 0 := by
      funext r
      by_cases hr : t < r
      · have : ¬ r < t₀ := not_lt.2 ((not_lt.1 ht).trans hr.le)
        simp [indicator, hr, ringWeight, this]
      · simp [indicator, hr]
    rw [← lintegral_indicator measurableSet_Ioi, h0, ringWeight, if_neg ht]
    simp

/-- The weight `(t₀ - t_1)^m / m!` of a chain of rings `t₀ > t_1 > ⋯ > t_n > 0` (`t_1 = 0` for the empty chain), and
`0` if the rings of the list are not such a chain. -/
noncomputable def chainWeight (t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (ω : V × ℕ → ℝ) : ℝ≥0∞ :=
  {ω | IsRingChain ω c}.indicator (fun ω => ringWeight t₀ m (chainTop ω c)) ω

/-- The pairs `(s, ω)` such that the chain `c` with one more ring, at `u`, at the time `t_K^u + s`, is a chain of
rings. -/
def chainGapSet (c : List (V × ℕ)) (u : V) (K : ℕ) : Set (ℝ × (V × ℕ → ℝ)) :=
  {p | chainTop p.2 c < ringTime p.2 u K + p.1 ∧ IsRingChain p.2 c}

/-- The weight of the chain `c` with one more ring, at `u`, at the time `t_K^u + s`: as a function of `s` and of the
clocks. -/
noncomputable def chainGapWeight (t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V) (K : ℕ)
    (p : ℝ × (V × ℕ → ℝ)) : ℝ≥0∞ :=
  (chainGapSet c u K).indicator (fun p => ringWeight t₀ m (ringTime p.2 u K + p.1)) p

omit [DecidableEq V] in
lemma measurable_chainGapWeight (t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V) (K : ℕ) :
    Measurable (chainGapWeight t₀ m c u K) := by
  have h1 : Measurable fun p : ℝ × (V × ℕ → ℝ) => ringTime p.2 u K + p.1 :=
    ((measurable_ringTime u K).comp measurable_snd).add measurable_fst
  exact ((measurable_ringWeight t₀ m).comp h1).indicator
    ((measurableSet_lt ((measurable_chainTop c).comp measurable_snd) h1).inter
      (measurable_snd (measurableSet_isRingChain c)))

omit [DecidableEq V] in
lemma chainWeight_cons_eq (t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V) (K j : ℕ) (ω : V × ℕ → ℝ) :
    chainWeight t₀ m ((u, K + j) :: c) ω = chainGapWeight t₀ m c u K (ringGap ω u K j, ω) := by
  by_cases h : chainTop ω c < ringTime ω u K + ringGap ω u K j ∧ IsRingChain ω c
  · have h' : IsRingChain ω ((u, K + j) :: c) := by
      show chainTop ω c < ringTime ω u (K + j) ∧ IsRingChain ω c
      rw [ringTime_add]
      exact h
    rw [chainWeight, chainGapWeight, indicator_of_mem (show ω ∈ {ω | IsRingChain ω ((u, K + j) :: c)} from h'),
      indicator_of_mem (show (ringGap ω u K j, ω) ∈ chainGapSet c u K from h)]
    show ringWeight t₀ m (ringTime ω u (K + j)) = ringWeight t₀ m (ringTime ω u K + ringGap ω u K j)
    rw [ringTime_add]
  · have h' : ¬ IsRingChain ω ((u, K + j) :: c) := fun h1 => h (by
      have h2 : chainTop ω c < ringTime ω u (K + j) ∧ IsRingChain ω c := h1
      rwa [ringTime_add] at h2)
    rw [chainWeight, chainGapWeight, indicator_of_notMem (show ω ∉ {ω | IsRingChain ω ((u, K + j) :: c)} from h'),
      indicator_of_notMem (show (ringGap ω u K j, ω) ∉ chainGapSet c u K from h)]

omit [DecidableEq V] in
/-- Given the other rings of the chain, the weights `(t₀ - t)^m / m!` of the times `t = t_K^u + s > t_2` of one more
ring integrate to at most `(t₀ - t_2)^{m+1} / (m+1)!`. -/
lemma setLIntegral_chainGapWeight_le (t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V) (K : ℕ) (ω : V × ℕ → ℝ) :
    ∫⁻ s in Ioi (0 : ℝ), chainGapWeight t₀ m c u K (s, ω) ≤ chainWeight t₀ (m + 1) c ω := by
  by_cases h : IsRingChain ω c
  · calc ∫⁻ s in Ioi (0 : ℝ), chainGapWeight t₀ m c u K (s, ω)
        ≤ ∫⁻ s, (Ioi (chainTop ω c)).indicator (ringWeight t₀ m) (ringTime ω u K + s) := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun s => ?_)
          by_cases h2 : chainTop ω c < ringTime ω u K + s
          · simp [chainGapWeight, chainGapSet, indicator, h, h2]
          · simp [chainGapWeight, chainGapSet, indicator, h2]
      _ = ∫⁻ r in Ioi (chainTop ω c), ringWeight t₀ m r := by
          rw [lintegral_add_left_eq_self (fun r => (Ioi (chainTop ω c)).indicator (ringWeight t₀ m) r),
            lintegral_indicator measurableSet_Ioi]
      _ = chainWeight t₀ (m + 1) c ω := by
          rw [setLIntegral_Ioi_ringWeight, chainWeight, indicator_of_mem (show ω ∈ {ω | IsRingChain ω c} from h)]
  · have h0 : ∀ s, chainGapWeight t₀ m c u K (s, ω) = 0 := fun s => by simp [chainGapWeight, chainGapSet, indicator, h]
    simp [h0]

/-! ### Removing the latest ring -/

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

omit [DecidableEq V] in
/-- Almost surely the increments of a clock are nonnegative. -/
lemma ae_increment_nonneg (hν : ν = expMeasure 1) (u : V) :
    ∀ᵐ ω ∂(iidLaw (V × ℕ) ν), ∀ j, 0 ≤ ω (u, j) := by
  subst hν
  have h0 : ∀ᵐ x ∂(expMeasure 1), (0 : ℝ) ≤ x := by
    rw [ae_iff]
    refine measure_mono_null (t := Iic (0 : ℝ)) (fun x hx => (not_le.1 hx).le) ?_
    rw [← ofReal_cdf, cdf_expMeasure_eq one_pos]
    simp
  rw [ae_all_iff]
  intro j
  exact (measurePreserving_eval_infinitePi (fun _ : V × ℕ => expMeasure 1) (u, j)).quasiMeasurePreserving.ae h0

/-- A ring at `u` later than the chain `c` is, almost surely, a ring of index larger than the indices of the rings of
`c` at `u`: the other terms vanish. -/
lemma lintegral_chainWeight_cons_eq_zero (hν : ν = expMeasure 1) (t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V)
    {k : ℕ} (hk : k ≤ chainIndex u c) :
    ∫⁻ ω, chainWeight t₀ m ((u, k) :: c) ω ∂(iidLaw (V × ℕ) ν) = 0 := by
  have h0 : (fun ω => chainWeight t₀ m ((u, k) :: c) ω) =ᵐ[iidLaw (V × ℕ) ν] 0 := by
    filter_upwards [ae_increment_nonneg ν hν u] with ω hω
    refine indicator_of_notMem ?_ _
    intro h
    have h12 : chainTop ω c < ringTime ω u k ∧ IsRingChain ω c := h
    rcases chainIndex_eq_zero_or_mem u c with h0 | hmem
    · have hk0 : k = 0 := by omega
      have h3 := chainTop_nonneg h12.2
      have h4 := h12.1
      rw [hk0] at h4
      simp only [ringTime, Finset.range_zero, Finset.sum_empty] at h4
      linarith
    · have h3 := ringTime_le_chainTop h12.2 _ hmem
      have h4 := ringTime_mono hω hk
      have h5 := h12.1
      simp only at h3
      linarith
  rw [lintegral_congr_ae h0]
  simp

/-- The ring of index `K + j + 1` at `u`, for `K` the largest index of a ring of `c` at `u`: its time after the `K`-th
ring is independent of the rings of `c` and of the `K`-th ring at `u`. -/
lemma lintegral_chainWeight_cons_eq (t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V) (j : ℕ) :
    ∫⁻ ω, chainWeight t₀ m ((u, chainIndex u c + (j + 1)) :: c) ω ∂(iidLaw (V × ℕ) ν) =
      ∫⁻ ω, ∫⁻ ω', chainGapWeight t₀ m c u (chainIndex u c) (ringGap ω' u (chainIndex u c) (j + 1), ω)
        ∂(iidLaw (V × ℕ) ν) ∂(iidLaw (V × ℕ) ν) := by
  simp_rw [chainWeight_cons_eq]
  set K := chainIndex u c with hK
  refine lintegral_infinitePi_of_dependsOn ν (X := fun ω => ringGap ω u K (j + 1))
    (Ψ := fun s ω => chainGapWeight t₀ m c u K (s, ω)) (measurable_ringGap u K (j + 1))
    (measurable_chainGapWeight t₀ m c u K)
    (S := (Finset.range (j + 1)).image fun i => (u, K + i))
    (T := chainSupport c ∪ (Finset.range K).image fun i => (u, i))
    (dependsOn_ringGap u K (j + 1)) ?_ ?_
  · intro s a b hab
    have h1 : ∀ i ∈ chainSupport c, a i = b i := fun i hi => hab i (Finset.mem_coe.2 (Finset.mem_union_left _ hi))
    have h2 : ringTime a u K = ringTime b u K :=
      dependsOn_ringTime u K fun i hi => hab i (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi)))
    have hiff : (s, a) ∈ chainGapSet c u K ↔ (s, b) ∈ chainGapSet c u K := by
      show (chainTop a c < ringTime a u K + s ∧ IsRingChain a c) ↔
        (chainTop b c < ringTime b u K + s ∧ IsRingChain b c)
      rw [h2, chainTop_congr h1, isRingChain_congr h1]
    show chainGapWeight t₀ m c u K (s, a) = chainGapWeight t₀ m c u K (s, b)
    unfold chainGapWeight
    by_cases hb : (s, b) ∈ chainGapSet c u K
    · rw [indicator_of_mem (hiff.2 hb), indicator_of_mem hb]
      show ringWeight t₀ m (ringTime a u K + s) = ringWeight t₀ m (ringTime b u K + s)
      rw [h2]
    · rw [indicator_of_notMem (fun h => hb (hiff.1 h)), indicator_of_notMem hb]
  · rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    rcases Finset.mem_union.1 hp' with h1 | h1
    · have := lt_chainIndex_of_mem_chainSupport h1
      omega
    · obtain ⟨i', hi', h2⟩ := Finset.mem_image.1 h1
      have h3 : i' = K + i := (Prod.ext_iff.1 h2).2
      have := Finset.mem_range.1 hi'
      omega

/-- FILL (the computation behind `t₀^N / N!`, `E.poisson2`, 65beea4 lines 483-488), removing the latest ring: given the other rings
of the chain, the expected number of choices of the latest ring, at `u`, with weight `(t₀ - t_1)^m / m!`, is at most
`(t₀ - t_2)^{m+1} / (m+1)!`. -/
theorem tsum_lintegral_chainWeight_cons_le (hν : ν = expMeasure 1) (t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V) :
    ∑' k, ∫⁻ ω, chainWeight t₀ m ((u, k) :: c) ω ∂(iidLaw (V × ℕ) ν) ≤
      ∫⁻ ω, chainWeight t₀ (m + 1) c ω ∂(iidLaw (V × ℕ) ν) := by
  haveI := BoundedDegree.iidLaw_isProbabilityMeasure (V := V × ℕ) ν
  set K := chainIndex u c with hK
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have hGm : ∀ j, Measurable fun ω : V × ℕ → ℝ =>
      ∫⁻ ω', chainGapWeight t₀ m c u K (ringGap ω' u K (j + 1), ω) ∂(iidLaw (V × ℕ) ν) := fun j =>
    Measurable.lintegral_prod_right'
      (f := fun p : (V × ℕ → ℝ) × (V × ℕ → ℝ) => chainGapWeight t₀ m c u K (ringGap p.2 u K (j + 1), p.1))
      ((measurable_chainGapWeight t₀ m c u K).comp
        (((measurable_ringGap u K (j + 1)).comp measurable_snd).prodMk measurable_fst))
  calc ∑ k ∈ Finset.range n, ∫⁻ ω, chainWeight t₀ m ((u, k) :: c) ω ∂(iidLaw (V × ℕ) ν)
      ≤ ∑ k ∈ Finset.range (K + 1 + n), ∫⁻ ω, chainWeight t₀ m ((u, k) :: c) ω ∂(iidLaw (V × ℕ) ν) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = ∑ j ∈ Finset.range n, ∫⁻ ω, ∫⁻ ω', chainGapWeight t₀ m c u K (ringGap ω' u K (j + 1), ω)
          ∂(iidLaw (V × ℕ) ν) ∂(iidLaw (V × ℕ) ν) := by
        rw [Finset.sum_range_add, Finset.sum_eq_zero fun k hk =>
          lintegral_chainWeight_cons_eq_zero ν hν t₀ m c u (by have := Finset.mem_range.1 hk; omega), zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show K + 1 + j = K + (j + 1) by omega]
        exact lintegral_chainWeight_cons_eq ν t₀ m c u j
    _ = ∫⁻ ω, ∑ j ∈ Finset.range n, ∫⁻ ω', chainGapWeight t₀ m c u K (ringGap ω' u K (j + 1), ω)
          ∂(iidLaw (V × ℕ) ν) ∂(iidLaw (V × ℕ) ν) :=
        (lintegral_finsetSum _ fun j _ => hGm j).symm
    _ ≤ ∫⁻ ω, (∫⁻ s in Ioi (0 : ℝ), chainGapWeight t₀ m c u K (s, ω)) ∂(iidLaw (V × ℕ) ν) :=
        lintegral_mono fun ω => sum_lintegral_ringGap_le ν hν u n K (fun s => chainGapWeight t₀ m c u K (s, ω))
          ((measurable_chainGapWeight t₀ m c u K).comp measurable_prodMk_right)
    _ ≤ ∫⁻ ω, chainWeight t₀ (m + 1) c ω ∂(iidLaw (V × ℕ) ν) :=
        lintegral_mono fun ω => setLIntegral_chainGapWeight_le t₀ m c u K ω

/-! ### The expected number of chains of rings at given vertices -/

/-- The expected number of chains of rings, with weight `(t₀ - t_1)^m / m!`, that extend the chain `c` by later rings
at the vertices of the list `us` (the earliest first). -/
noncomputable def chainCount (t₀ : ℝ) (m : ℕ) : List V → List (V × ℕ) → ℝ≥0∞
  | [], c => ∫⁻ ω, chainWeight t₀ m c ω ∂(iidLaw (V × ℕ) ν)
  | u :: us, c => ∑' k, chainCount t₀ m us ((u, k) :: c)

/-- The event that the chain `c` extends by later rings at the vertices of the list `us` (the earliest first) to a
chain of rings before the time `t₀`. -/
def chainEvent (t₀ : ℝ) : List V → List (V × ℕ) → Set (V × ℕ → ℝ)
  | [], c => {ω | IsRingChain ω c ∧ chainTop ω c < t₀}
  | u :: us, c => ⋃ k, chainEvent t₀ us ((u, k) :: c)

/-- FILL (`E.poisson2`, 65beea4 lines 483-488): removing the rings at the vertices of `us` one at a time, the latest first. -/
theorem chainCount_le (hν : ν = expMeasure 1) (t₀ : ℝ) (m : ℕ) : ∀ (us : List V) (c : List (V × ℕ)),
    chainCount ν t₀ m us c ≤ ∫⁻ ω, chainWeight t₀ (m + us.length) c ω ∂(iidLaw (V × ℕ) ν)
  | [], c => le_rfl
  | u :: us, c => by
    calc chainCount ν t₀ m (u :: us) c
        ≤ ∑' k, ∫⁻ ω, chainWeight t₀ (m + us.length) ((u, k) :: c) ω ∂(iidLaw (V × ℕ) ν) :=
          ENNReal.tsum_le_tsum fun k => chainCount_le hν t₀ m us ((u, k) :: c)
      _ ≤ ∫⁻ ω, chainWeight t₀ (m + us.length + 1) c ω ∂(iidLaw (V × ℕ) ν) :=
          tsum_lintegral_chainWeight_cons_le ν hν t₀ (m + us.length) c u
      _ = ∫⁻ ω, chainWeight t₀ (m + (u :: us).length) c ω ∂(iidLaw (V × ℕ) ν) := by
          rw [List.length_cons, Nat.add_assoc]

omit [DecidableEq V] in
/-- FILL (`E.poisson2`, 65beea4 lines 483-488): the union bound over the indices of the rings: the probability of a
chain is at most the expected number of chains. -/
theorem measure_chainEvent_le (t₀ : ℝ) : ∀ (us : List V) (c : List (V × ℕ)),
    iidLaw (V × ℕ) ν (chainEvent t₀ us c) ≤ chainCount ν t₀ 0 us c
  | [], c => by
    have h : chainWeight t₀ 0 c = {ω | IsRingChain ω c ∧ chainTop ω c < t₀}.indicator 1 := by
      funext ω
      by_cases h1 : IsRingChain ω c <;> by_cases h2 : chainTop ω c < t₀ <;>
        simp [chainWeight, indicator, ringWeight, h1, h2]
    have hm : MeasurableSet {ω : V × ℕ → ℝ | IsRingChain ω c ∧ chainTop ω c < t₀} :=
      (measurableSet_isRingChain c).inter (measurableSet_lt (measurable_chainTop c) measurable_const)
    simp only [chainEvent, chainCount, h]
    rw [lintegral_indicator_one hm]
  | u :: us, c => by
    simp only [chainEvent, chainCount]
    exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => measure_chainEvent_le t₀ us ((u, k) :: c))

/-- FILL (`E.poisson2`, 65beea4 lines 483-488): the probability that there are rings `t₀ > t_1 > ⋯ > t_N > 0` at given vertices
`v_1, …, v_N` (the list `us`, the earliest ring first) is at most `t₀^N / N!`. -/
theorem measure_chainEvent_nil_le (hν : ν = expMeasure 1) {t₀ : ℝ} (ht₀ : 0 < t₀) (us : List V) :
    iidLaw (V × ℕ) ν (chainEvent t₀ us []) ≤
      ENNReal.ofReal (t₀ ^ us.length / (us.length.factorial : ℝ)) := by
  haveI := BoundedDegree.iidLaw_isProbabilityMeasure (V := V × ℕ) ν
  refine (measure_chainEvent_le ν t₀ us []).trans ((chainCount_le ν hν t₀ 0 us []).trans ?_)
  have h : ∀ ω : V × ℕ → ℝ, chainWeight t₀ us.length [] ω =
      ENNReal.ofReal (t₀ ^ us.length / (us.length.factorial : ℝ)) := fun ω => by
    simp [chainWeight, IsRingChain, chainTop, ringWeight, ht₀]
  simp only [Nat.zero_add, h, lintegral_const, measure_univ, mul_one, le_refl]

end LaplacianGrowth.PoissonClocks
