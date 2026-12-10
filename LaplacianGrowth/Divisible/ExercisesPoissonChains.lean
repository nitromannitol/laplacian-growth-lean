import LaplacianGrowth.Divisible.PoissonClocksChains

/-!
# Poisson clocks without bounded degree (`x.poisson3`): chains of rings in a time interval

`chapter-solutions.tex` at pin 65beea4, solution of `x.poisson3`, lines 4774-4777: "Let `I` be an interval of length
`a < 1/C_o`. For a fixed such sequence `w = v_0, …, v_N`, the expected number of times `t_1 > ⋯ > t_N` in `I` with
`t_j` a ring of the clock at `v_{j-1}` is `a^N/N!`, by the factorial moment formula for Poisson processes."

The library proves this for the intervals `(0, t₀)` (`measure_chainEvent_nil_le`, file `PoissonClocksChains`); here
the same computation is written for the intervals `(s, t₀)` with `s ≥ 0`: the chains of rings end above `s` instead
of above `0` (`chainTopAbove s` of the empty chain is `s`). Only the base of the chains changes; the generic
lemmas of the library (`ringWeight`, `setLIntegral_Ioi_ringWeight`, `chainSupport`, `chainIndex`,
`sum_lintegral_ringGap_le`, `lintegral_infinitePi_of_dependsOn`) are used as they are. FILL: the book cites the
factorial moment formula without computation.
-/

namespace LaplacianGrowth.PoissonClocks

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

variable {V : Type u}

/-! ### Chains of rings above a time `s` -/

/-- The time of the latest ring of a chain of rings (the latest ring first); `s` for the empty chain. -/
def chainTopAbove (s : ℝ) (ω : V × ℕ → ℝ) : List (V × ℕ) → ℝ
  | [] => s
  | e :: _ => ringTime ω e.1 e.2

/-- The rings of the list are at decreasing times above `s`: `t_1 > t_2 > ⋯ > t_N > s`. -/
def IsRingChainAbove (s : ℝ) (ω : V × ℕ → ℝ) : List (V × ℕ) → Prop
  | [] => True
  | e :: c => chainTopAbove s ω c < ringTime ω e.1 e.2 ∧ IsRingChainAbove s ω c

lemma measurable_chainTopAbove (s : ℝ) (c : List (V × ℕ)) :
    Measurable fun ω : V × ℕ → ℝ => chainTopAbove s ω c := by
  cases c with
  | nil => exact measurable_const
  | cons e c => exact measurable_ringTime e.1 e.2

lemma measurableSet_isRingChainAbove (s : ℝ) (c : List (V × ℕ)) :
    MeasurableSet {ω : V × ℕ → ℝ | IsRingChainAbove s ω c} := by
  induction c with
  | nil => exact MeasurableSet.univ
  | cons e c ih => exact (measurableSet_lt (measurable_chainTopAbove s c) (measurable_ringTime e.1 e.2)).inter ih

lemma le_chainTopAbove {s : ℝ} {ω : V × ℕ → ℝ} :
    ∀ {c : List (V × ℕ)}, IsRingChainAbove s ω c → s ≤ chainTopAbove s ω c
  | [], _ => le_rfl
  | _ :: c, h => (le_chainTopAbove (c := c) h.2).trans h.1.le

lemma ringTime_le_chainTopAbove {s : ℝ} {ω : V × ℕ → ℝ} :
    ∀ {c : List (V × ℕ)}, IsRingChainAbove s ω c → ∀ e ∈ c, ringTime ω e.1 e.2 ≤ chainTopAbove s ω c
  | [], _, e, he => by simp at he
  | e' :: c, h, e, he => by
    rcases List.mem_cons.1 he with rfl | he'
    · exact le_rfl
    · exact (ringTime_le_chainTopAbove (c := c) h.2 e he').trans h.1.le

section DecEq

variable [DecidableEq V]

lemma chainTopAbove_congr {s : ℝ} {a b : V × ℕ → ℝ} :
    ∀ {c : List (V × ℕ)}, (∀ i ∈ chainSupport c, a i = b i) → chainTopAbove s a c = chainTopAbove s b c
  | [], _ => rfl
  | e :: _, h => dependsOn_ringTime e.1 e.2 fun i hi =>
      h i (Finset.mem_union_left _ (Finset.mem_coe.1 hi))

lemma isRingChainAbove_congr {s : ℝ} {a b : V × ℕ → ℝ} :
    ∀ {c : List (V × ℕ)}, (∀ i ∈ chainSupport c, a i = b i) → (IsRingChainAbove s a c ↔ IsRingChainAbove s b c)
  | [], _ => Iff.rfl
  | e :: c, h => by
    have h1 : ringTime a e.1 e.2 = ringTime b e.1 e.2 :=
      dependsOn_ringTime e.1 e.2 fun i hi => h i (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    have h2 : ∀ i ∈ chainSupport c, a i = b i := fun i hi => h i (Finset.mem_union_right _ hi)
    simp only [IsRingChainAbove, h1, chainTopAbove_congr h2, isRingChainAbove_congr h2]

end DecEq

/-! ### The weights -/

/-- The weight `(t₀ - t_1)^m / m!` of a chain of rings `t₀ > t_1 > ⋯ > t_n > s` (`t_1 = s` for the empty chain),
and `0` if the rings of the list are not such a chain. -/
noncomputable def chainWeightAbove (s t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (ω : V × ℕ → ℝ) : ℝ≥0∞ :=
  {ω | IsRingChainAbove s ω c}.indicator (fun ω => ringWeight t₀ m (chainTopAbove s ω c)) ω

/-- The pairs `(r, ω)` such that the chain `c` with one more ring, at `u`, at the time `t_K^u + r`, is a chain of
rings above `s`. -/
def chainGapSetAbove (s : ℝ) (c : List (V × ℕ)) (u : V) (K : ℕ) : Set (ℝ × (V × ℕ → ℝ)) :=
  {p | chainTopAbove s p.2 c < ringTime p.2 u K + p.1 ∧ IsRingChainAbove s p.2 c}

/-- The weight of the chain `c` with one more ring, at `u`, at the time `t_K^u + r`. -/
noncomputable def chainGapWeightAbove (s t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V) (K : ℕ)
    (p : ℝ × (V × ℕ → ℝ)) : ℝ≥0∞ :=
  (chainGapSetAbove s c u K).indicator (fun p => ringWeight t₀ m (ringTime p.2 u K + p.1)) p

lemma measurable_chainGapWeightAbove (s t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V) (K : ℕ) :
    Measurable (chainGapWeightAbove s t₀ m c u K) := by
  have h1 : Measurable fun p : ℝ × (V × ℕ → ℝ) => ringTime p.2 u K + p.1 :=
    ((measurable_ringTime u K).comp measurable_snd).add measurable_fst
  exact ((measurable_ringWeight t₀ m).comp h1).indicator
    ((measurableSet_lt ((measurable_chainTopAbove s c).comp measurable_snd) h1).inter
      (measurable_snd (measurableSet_isRingChainAbove s c)))

lemma chainWeightAbove_cons_eq (s t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V) (K j : ℕ) (ω : V × ℕ → ℝ) :
    chainWeightAbove s t₀ m ((u, K + j) :: c) ω = chainGapWeightAbove s t₀ m c u K (ringGap ω u K j, ω) := by
  by_cases h : chainTopAbove s ω c < ringTime ω u K + ringGap ω u K j ∧ IsRingChainAbove s ω c
  · have h' : IsRingChainAbove s ω ((u, K + j) :: c) := by
      show chainTopAbove s ω c < ringTime ω u (K + j) ∧ IsRingChainAbove s ω c
      rw [ringTime_add]
      exact h
    rw [chainWeightAbove, chainGapWeightAbove,
      indicator_of_mem (show ω ∈ {ω | IsRingChainAbove s ω ((u, K + j) :: c)} from h'),
      indicator_of_mem (show (ringGap ω u K j, ω) ∈ chainGapSetAbove s c u K from h)]
    show ringWeight t₀ m (ringTime ω u (K + j)) = ringWeight t₀ m (ringTime ω u K + ringGap ω u K j)
    rw [ringTime_add]
  · have h' : ¬ IsRingChainAbove s ω ((u, K + j) :: c) := fun h1 => h (by
      have h2 : chainTopAbove s ω c < ringTime ω u (K + j) ∧ IsRingChainAbove s ω c := h1
      rwa [ringTime_add] at h2)
    rw [chainWeightAbove, chainGapWeightAbove,
      indicator_of_notMem (show ω ∉ {ω | IsRingChainAbove s ω ((u, K + j) :: c)} from h'),
      indicator_of_notMem (show (ringGap ω u K j, ω) ∉ chainGapSetAbove s c u K from h)]

/-- Given the other rings of the chain, the weights `(t₀ - t)^m / m!` of the times `t = t_K^u + r > t_2` of one more
ring integrate to at most `(t₀ - t_2)^{m+1} / (m+1)!`. -/
lemma setLIntegral_chainGapWeightAbove_le (s t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V) (K : ℕ)
    (ω : V × ℕ → ℝ) :
    ∫⁻ r in Ioi (0 : ℝ), chainGapWeightAbove s t₀ m c u K (r, ω) ≤ chainWeightAbove s t₀ (m + 1) c ω := by
  by_cases h : IsRingChainAbove s ω c
  · calc ∫⁻ r in Ioi (0 : ℝ), chainGapWeightAbove s t₀ m c u K (r, ω)
        ≤ ∫⁻ r, (Ioi (chainTopAbove s ω c)).indicator (ringWeight t₀ m) (ringTime ω u K + r) := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun r => ?_)
          by_cases h2 : chainTopAbove s ω c < ringTime ω u K + r
          · simp [chainGapWeightAbove, chainGapSetAbove, indicator, h, h2]
          · simp [chainGapWeightAbove, chainGapSetAbove, indicator, h2]
      _ = ∫⁻ r in Ioi (chainTopAbove s ω c), ringWeight t₀ m r := by
          rw [lintegral_add_left_eq_self (fun r => (Ioi (chainTopAbove s ω c)).indicator (ringWeight t₀ m) r),
            lintegral_indicator measurableSet_Ioi]
      _ = chainWeightAbove s t₀ (m + 1) c ω := by
          rw [setLIntegral_Ioi_ringWeight, chainWeightAbove,
            indicator_of_mem (show ω ∈ {ω | IsRingChainAbove s ω c} from h)]
  · have h0 : ∀ r, chainGapWeightAbove s t₀ m c u K (r, ω) = 0 := fun r => by
      simp [chainGapWeightAbove, chainGapSetAbove, indicator, h]
    simp [h0]

/-! ### Removing the latest ring -/

variable [DecidableEq V] (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- A ring at `u` later than the chain `c` is, almost surely, a ring of index larger than the indices of the rings of
`c` at `u` (for `s ≥ 0`: the ring of index `0` is at the time `0`). -/
lemma lintegral_chainWeightAbove_cons_eq_zero (hν : ν = expMeasure 1) {s : ℝ} (hs : 0 ≤ s) (t₀ : ℝ) (m : ℕ)
    (c : List (V × ℕ)) (u : V) {k : ℕ} (hk : k ≤ chainIndex u c) :
    ∫⁻ ω, chainWeightAbove s t₀ m ((u, k) :: c) ω ∂(iidLaw (V × ℕ) ν) = 0 := by
  have h0 : (fun ω => chainWeightAbove s t₀ m ((u, k) :: c) ω) =ᵐ[iidLaw (V × ℕ) ν] 0 := by
    filter_upwards [ae_increment_nonneg ν hν u] with ω hω
    refine indicator_of_notMem ?_ _
    intro h
    have h12 : chainTopAbove s ω c < ringTime ω u k ∧ IsRingChainAbove s ω c := h
    rcases chainIndex_eq_zero_or_mem u c with h0 | hmem
    · have hk0 : k = 0 := by omega
      have h3 := le_chainTopAbove h12.2
      have h4 := h12.1
      rw [hk0] at h4
      simp only [ringTime, Finset.range_zero, Finset.sum_empty] at h4
      linarith
    · have h3 := ringTime_le_chainTopAbove h12.2 _ hmem
      have h4 := ringTime_mono hω hk
      have h5 := h12.1
      simp only at h3
      linarith
  rw [lintegral_congr_ae h0]
  simp

/-- The ring of index `K + j + 1` at `u`, for `K` the largest index of a ring of `c` at `u`: its time after the `K`-th
ring is independent of the rings of `c` and of the `K`-th ring at `u`. -/
lemma lintegral_chainWeightAbove_cons_eq (s t₀ : ℝ) (m : ℕ) (c : List (V × ℕ)) (u : V) (j : ℕ) :
    ∫⁻ ω, chainWeightAbove s t₀ m ((u, chainIndex u c + (j + 1)) :: c) ω ∂(iidLaw (V × ℕ) ν) =
      ∫⁻ ω, ∫⁻ ω', chainGapWeightAbove s t₀ m c u (chainIndex u c) (ringGap ω' u (chainIndex u c) (j + 1), ω)
        ∂(iidLaw (V × ℕ) ν) ∂(iidLaw (V × ℕ) ν) := by
  simp_rw [chainWeightAbove_cons_eq]
  set K := chainIndex u c with hK
  refine lintegral_infinitePi_of_dependsOn ν (X := fun ω => ringGap ω u K (j + 1))
    (Ψ := fun r ω => chainGapWeightAbove s t₀ m c u K (r, ω)) (measurable_ringGap u K (j + 1))
    (measurable_chainGapWeightAbove s t₀ m c u K)
    (S := (Finset.range (j + 1)).image fun i => (u, K + i))
    (T := chainSupport c ∪ (Finset.range K).image fun i => (u, i))
    (dependsOn_ringGap u K (j + 1)) ?_ ?_
  · intro r a b hab
    have h1 : ∀ i ∈ chainSupport c, a i = b i := fun i hi => hab i (Finset.mem_coe.2 (Finset.mem_union_left _ hi))
    have h2 : ringTime a u K = ringTime b u K :=
      dependsOn_ringTime u K fun i hi => hab i (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi)))
    have hiff : (r, a) ∈ chainGapSetAbove s c u K ↔ (r, b) ∈ chainGapSetAbove s c u K := by
      show (chainTopAbove s a c < ringTime a u K + r ∧ IsRingChainAbove s a c) ↔
        (chainTopAbove s b c < ringTime b u K + r ∧ IsRingChainAbove s b c)
      rw [h2, chainTopAbove_congr h1, isRingChainAbove_congr h1]
    show chainGapWeightAbove s t₀ m c u K (r, a) = chainGapWeightAbove s t₀ m c u K (r, b)
    unfold chainGapWeightAbove
    by_cases hb : (r, b) ∈ chainGapSetAbove s c u K
    · rw [indicator_of_mem (hiff.2 hb), indicator_of_mem hb]
      show ringWeight t₀ m (ringTime a u K + r) = ringWeight t₀ m (ringTime b u K + r)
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

/-- FILL (the factorial moment formula, solution lines 4775-4777), removing the latest ring: given the other rings of
the chain, the expected number of choices of the latest ring, at `u`, with weight `(t₀ - t_1)^m / m!`, is at most
`(t₀ - t_2)^{m+1} / (m+1)!`. -/
theorem tsum_lintegral_chainWeightAbove_cons_le (hν : ν = expMeasure 1) {s : ℝ} (hs : 0 ≤ s) (t₀ : ℝ) (m : ℕ)
    (c : List (V × ℕ)) (u : V) :
    ∑' k, ∫⁻ ω, chainWeightAbove s t₀ m ((u, k) :: c) ω ∂(iidLaw (V × ℕ) ν) ≤
      ∫⁻ ω, chainWeightAbove s t₀ (m + 1) c ω ∂(iidLaw (V × ℕ) ν) := by
  haveI := BoundedDegree.iidLaw_isProbabilityMeasure (V := V × ℕ) ν
  set K := chainIndex u c with hK
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have hGm : ∀ j, Measurable fun ω : V × ℕ → ℝ =>
      ∫⁻ ω', chainGapWeightAbove s t₀ m c u K (ringGap ω' u K (j + 1), ω) ∂(iidLaw (V × ℕ) ν) := fun j =>
    Measurable.lintegral_prod_right'
      (f := fun p : (V × ℕ → ℝ) × (V × ℕ → ℝ) => chainGapWeightAbove s t₀ m c u K (ringGap p.2 u K (j + 1), p.1))
      ((measurable_chainGapWeightAbove s t₀ m c u K).comp
        (((measurable_ringGap u K (j + 1)).comp measurable_snd).prodMk measurable_fst))
  calc ∑ k ∈ Finset.range n, ∫⁻ ω, chainWeightAbove s t₀ m ((u, k) :: c) ω ∂(iidLaw (V × ℕ) ν)
      ≤ ∑ k ∈ Finset.range (K + 1 + n), ∫⁻ ω, chainWeightAbove s t₀ m ((u, k) :: c) ω ∂(iidLaw (V × ℕ) ν) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = ∑ j ∈ Finset.range n, ∫⁻ ω, ∫⁻ ω', chainGapWeightAbove s t₀ m c u K (ringGap ω' u K (j + 1), ω)
          ∂(iidLaw (V × ℕ) ν) ∂(iidLaw (V × ℕ) ν) := by
        rw [Finset.sum_range_add, Finset.sum_eq_zero fun k hk =>
          lintegral_chainWeightAbove_cons_eq_zero ν hν hs t₀ m c u (by have := Finset.mem_range.1 hk; omega),
          zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show K + 1 + j = K + (j + 1) by omega]
        exact lintegral_chainWeightAbove_cons_eq ν s t₀ m c u j
    _ = ∫⁻ ω, ∑ j ∈ Finset.range n, ∫⁻ ω', chainGapWeightAbove s t₀ m c u K (ringGap ω' u K (j + 1), ω)
          ∂(iidLaw (V × ℕ) ν) ∂(iidLaw (V × ℕ) ν) :=
        (lintegral_finsetSum _ fun j _ => hGm j).symm
    _ ≤ ∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), chainGapWeightAbove s t₀ m c u K (r, ω)) ∂(iidLaw (V × ℕ) ν) :=
        lintegral_mono fun ω => sum_lintegral_ringGap_le ν hν u n K
          (fun r => chainGapWeightAbove s t₀ m c u K (r, ω))
          ((measurable_chainGapWeightAbove s t₀ m c u K).comp measurable_prodMk_right)
    _ ≤ ∫⁻ ω, chainWeightAbove s t₀ (m + 1) c ω ∂(iidLaw (V × ℕ) ν) :=
        lintegral_mono fun ω => setLIntegral_chainGapWeightAbove_le s t₀ m c u K ω

/-! ### The expected number of chains of rings at given vertices -/

/-- The expected number of chains of rings above `s`, with weight `(t₀ - t_1)^m / m!`, that extend the chain `c` by
later rings at the vertices of the list `us` (the earliest first). -/
noncomputable def chainCountAbove (s t₀ : ℝ) (m : ℕ) : List V → List (V × ℕ) → ℝ≥0∞
  | [], c => ∫⁻ ω, chainWeightAbove s t₀ m c ω ∂(iidLaw (V × ℕ) ν)
  | u :: us, c => ∑' k, chainCountAbove s t₀ m us ((u, k) :: c)

/-- The event that the chain `c` extends by later rings at the vertices of the list `us` (the earliest first) to a
chain of rings above `s` before the time `t₀`. -/
def chainEventAbove (s t₀ : ℝ) : List V → List (V × ℕ) → Set (V × ℕ → ℝ)
  | [], c => {ω | IsRingChainAbove s ω c ∧ chainTopAbove s ω c < t₀}
  | u :: us, c => ⋃ k, chainEventAbove s t₀ us ((u, k) :: c)

/-- FILL (solution lines 4775-4777): removing the rings at the vertices of `us` one at a time, the latest first. -/
theorem chainCountAbove_le (hν : ν = expMeasure 1) {s : ℝ} (hs : 0 ≤ s) (t₀ : ℝ) (m : ℕ) :
    ∀ (us : List V) (c : List (V × ℕ)),
      chainCountAbove ν s t₀ m us c ≤ ∫⁻ ω, chainWeightAbove s t₀ (m + us.length) c ω ∂(iidLaw (V × ℕ) ν)
  | [], c => le_rfl
  | u :: us, c => by
    calc chainCountAbove ν s t₀ m (u :: us) c
        ≤ ∑' k, ∫⁻ ω, chainWeightAbove s t₀ (m + us.length) ((u, k) :: c) ω ∂(iidLaw (V × ℕ) ν) :=
          ENNReal.tsum_le_tsum fun k => chainCountAbove_le hν hs t₀ m us ((u, k) :: c)
      _ ≤ ∫⁻ ω, chainWeightAbove s t₀ (m + us.length + 1) c ω ∂(iidLaw (V × ℕ) ν) :=
          tsum_lintegral_chainWeightAbove_cons_le ν hν hs t₀ (m + us.length) c u
      _ = ∫⁻ ω, chainWeightAbove s t₀ (m + (u :: us).length) c ω ∂(iidLaw (V × ℕ) ν) := by
          rw [List.length_cons, Nat.add_assoc]

omit [DecidableEq V] in
/-- FILL (solution lines 4775-4777): the probability of a chain is at most the expected number of chains. -/
theorem measure_chainEventAbove_le (s t₀ : ℝ) : ∀ (us : List V) (c : List (V × ℕ)),
    iidLaw (V × ℕ) ν (chainEventAbove s t₀ us c) ≤ chainCountAbove ν s t₀ 0 us c
  | [], c => by
    have h : chainWeightAbove s t₀ 0 c =
        {ω | IsRingChainAbove s ω c ∧ chainTopAbove s ω c < t₀}.indicator 1 := by
      funext ω
      by_cases h1 : IsRingChainAbove s ω c <;> by_cases h2 : chainTopAbove s ω c < t₀ <;>
        simp [chainWeightAbove, indicator, ringWeight, h1, h2]
    have hm : MeasurableSet {ω : V × ℕ → ℝ | IsRingChainAbove s ω c ∧ chainTopAbove s ω c < t₀} :=
      (measurableSet_isRingChainAbove s c).inter (measurableSet_lt (measurable_chainTopAbove s c) measurable_const)
    simp only [chainEventAbove, chainCountAbove, h]
    rw [lintegral_indicator_one hm]
  | u :: us, c => by
    simp only [chainEventAbove, chainCountAbove]
    exact (measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun k => measure_chainEventAbove_le s t₀ us ((u, k) :: c))

/-- Solution lines 4774-4777 ("the expected number of times `t_1 > ⋯ > t_N` in `I` with `t_j` a ring of the clock
at `v_{j-1}` is `a^N/N!`"), for `I = (s, t₀)`, `0 ≤ s < t₀`: the probability that there are rings
`t₀ > t_1 > ⋯ > t_N > s` at given vertices (the list `us`, the earliest ring first) is at most `(t₀ - s)^N / N!`. -/
theorem measure_chainEventAbove_nil_le (hν : ν = expMeasure 1) {s t₀ : ℝ} (hs : 0 ≤ s) (hst : s < t₀)
    (us : List V) :
    iidLaw (V × ℕ) ν (chainEventAbove s t₀ us []) ≤
      ENNReal.ofReal ((t₀ - s) ^ us.length / (us.length.factorial : ℝ)) := by
  haveI := BoundedDegree.iidLaw_isProbabilityMeasure (V := V × ℕ) ν
  refine (measure_chainEventAbove_le ν s t₀ us []).trans ((chainCountAbove_le ν hν hs t₀ 0 us []).trans ?_)
  have h : ∀ ω : V × ℕ → ℝ, chainWeightAbove s t₀ us.length [] ω =
      ENNReal.ofReal ((t₀ - s) ^ us.length / (us.length.factorial : ℝ)) := fun ω => by
    simp [chainWeightAbove, IsRingChainAbove, chainTopAbove, ringWeight, hst]
  simp only [Nat.zero_add, h, lintegral_const, measure_univ, mul_one, le_refl]

end LaplacianGrowth.PoissonClocks
