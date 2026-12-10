import LaplacianGrowth.Growth.IDLA.ExercisesDiscrepancyCoupling
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.Basic

/-!
# The binomial coupling (`x.binomial-coupling`): independence and the binomial domination

Continuation of `ExercisesDiscrepancyCoupling.lean` (solution of `x.binomial-coupling`, `chapter-solutions.tex` at
`65beea4`, lines 3357-3395).

* line 3358: for `p = 1`, `Y_j = 1` (`prod_couplingVar_eq_one`); with the iterated identity for `p < 1`, the joint law
  `P{Y_i = ε_i for i ∈ S} = ∏_{i ∈ S} P{Bernoulli(p) = ε_i}` for every `p ∈ [0, 1]` (`prod_couplingVar_eq`);
* lines 3387-3388: `Y_1, …, Y_n` are independent Bernoulli(`p`) variables (`map_couplingVar`, `iIndepFun_couplingVar`);
* lines 3388-3394: the stochastic domination follows from `∑_j 1_{E_j} ≤ ∑_j Y_j` (`indicator_le_couplingVar`), the sum
  of the `Y_j` having the law `Bin(n, p)` (`map_sum_couplingVar`; FILL: the law of a sum of `n` independent
  Bernoulli(`p`) variables is `Bin(n, p)`, by counting the patterns of values, `P{∑_j Y_j = k} = C(n, k) p^k (1-p)^{n-k}`);
* `binomial_coupling`: the exercise.
-/

universe u

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace LaplacianGrowth.IDLA.BinomialCoupling

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℕ m0} {E : ℕ → Set Ω} {p : ℝ}

theorem measurableSet_couplingVar_eq {n : ℕ} (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j))
    (S : Finset ℕ) (ε : ℕ → ℕ) :
    MeasurableSet {z : Ω × (ℕ → ℝ) | ∀ i ∈ S, couplingVar μ 𝓕 E p n i z = ε i} := by
  simp only [Set.setOf_forall]
  exact Finset.measurableSet_biInter _ fun i _ => (measurable_couplingVar hE i) (measurableSet_singleton (ε i))

/-- Line 3358: for `p = 1`, `Y_j = 1`, and `P{Y_i = ε_i for i ∈ S} = ∏_{i ∈ S} P{Bernoulli(1) = ε_i}`. -/
theorem prod_couplingVar_eq_one [IsProbabilityMeasure μ] {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (ε : ℕ → ℕ) :
    (μ.prod driverLaw) {z | ∀ i ∈ S, couplingVar μ 𝓕 E 1 n i z = ε i} =
      ENNReal.ofReal (∏ i ∈ S, berProb 1 (ε i)) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hY : ∀ i ∈ S, ∀ z, couplingVar μ 𝓕 E 1 n i z = 1 := fun i hi z => by simp [couplingVar, hS hi]
  have hber : ∏ i ∈ S, berProb 1 (ε i) = if ∀ i ∈ S, ε i = 1 then 1 else 0 := by
    rw [← Finset.prod_boole]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold berProb
    split_ifs <;> simp_all
  rw [hber]
  by_cases h : ∀ i ∈ S, ε i = 1
  · have hset : {z : Ω × (ℕ → ℝ) | ∀ i ∈ S, couplingVar μ 𝓕 E 1 n i z = ε i} = Set.univ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact fun i hi => (hY i hi z).trans (h i hi).symm
    rw [hset, measure_univ, if_pos h, ENNReal.ofReal_one]
  · have hset : {z : Ω × (ℕ → ℝ) | ∀ i ∈ S, couplingVar μ 𝓕 E 1 n i z = ε i} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      exact h fun i hi => (hz i hi).symm.trans (hY i hi z)
    rw [hset, measure_empty, if_neg h, ENNReal.ofReal_zero]

/-- The joint law of the `Y_i`, `i ∈ S ⊂ {1, …, n}`, for every `p ∈ [0, 1]` (lines 3358 and 3377-3387). -/
theorem prod_couplingVar_eq [IsProbabilityMeasure μ] (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j))
    (hcond : ∀ j ∈ Finset.Icc 1 n, μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) (ε : ℕ → ℕ) :
    (μ.prod driverLaw) {z | ∀ i ∈ S, couplingVar μ 𝓕 E p n i z = ε i} =
      ENNReal.ofReal (∏ i ∈ S, berProb p (ε i)) := by
  rcases hp1.lt_or_eq with h | h
  · exact prod_couplingVar_eq_of_lt hp0 h hE hcond hS ε
  · subst h
    exact prod_couplingVar_eq_one hS ε

theorem berProb_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) : 0 ≤ berProb p k := by
  unfold berProb; split_ifs <;> linarith

/-- The law of `Y_j` (line 3387): `P{Y_j = k} = P{Bernoulli(p) = k}`. -/
theorem couplingVar_eq_singleton [IsProbabilityMeasure μ] (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j))
    (hcond : ∀ j ∈ Finset.Icc 1 n, μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => p)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 n) (k : ℕ) :
    ((μ.prod driverLaw).map (couplingVar μ 𝓕 E p n j)) {k} = ENNReal.ofReal (berProb p k) := by
  rw [Measure.map_apply (measurable_couplingVar hE j) (measurableSet_singleton k)]
  have hset : couplingVar μ 𝓕 E p n j ⁻¹' {k} = {z | ∀ i ∈ ({j} : Finset ℕ), couplingVar μ 𝓕 E p n i z = k} := by
    ext z; simp
  rw [hset, prod_couplingVar_eq hp0 hp1 hE hcond (Finset.singleton_subset_iff.2 hj) (fun _ => k),
    Finset.prod_singleton]

/-- Line 3387: each `Y_j`, `1 ≤ j ≤ n`, has the law `Ber(1, 0, p)` (value `1` with probability `p`, `0` with
probability `1 - p`). -/
theorem map_couplingVar [IsProbabilityMeasure μ] {n : ℕ} (q : I)
    (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j))
    (hcond : ∀ j ∈ Finset.Icc 1 n, μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => (q : ℝ))
    {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    (μ.prod driverLaw).map (couplingVar μ 𝓕 E q n j) = Ber(1, 0, q) := by
  classical
  refine Measure.ext_of_singleton fun k => ?_
  rw [couplingVar_eq_singleton q.2.1 q.2.2 hE hcond hj k, bernoulliMeasure_apply q (measurableSet_singleton k)]
  simp only [Set.mem_singleton_iff]
  unfold berProb
  by_cases hk1 : k = 1
  · subst hk1
    simp only [if_true, one_ne_zero, zero_ne_one, if_false]
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [if_true, one_ne_zero, zero_ne_one, if_false]
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    · have h1 : ¬ (1 = k) := fun h => hk1 h.symm
      have h0 : ¬ (0 = k) := fun h => hk0 h.symm
      simp only [hk1, hk0, h1, h0, if_false, ENNReal.ofReal_zero]

/-- Line 3387: `Y_1, …, Y_n` are independent: the joint law of `(Y_j)_{1 ≤ j ≤ n}` is the product of the marginal
laws, both giving `∏_j P{Bernoulli(p) = f_j}` to each pattern of values `f`. -/
theorem iIndepFun_couplingVar [IsProbabilityMeasure μ] {n : ℕ} (q : I)
    (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j))
    (hcond : ∀ j ∈ Finset.Icc 1 n, μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => (q : ℝ)) :
    iIndepFun (fun j : Finset.Icc 1 n => couplingVar μ 𝓕 E q n j) (μ.prod driverLaw) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hm : ∀ j : ℕ, Measurable (couplingVar μ 𝓕 E (q : ℝ) n j) := fun j => measurable_couplingVar hE j
  haveI : ∀ j : Finset.Icc 1 n, SigmaFinite ((μ.prod driverLaw).map (couplingVar μ 𝓕 E q n j)) := fun j => by
    haveI := Measure.isProbabilityMeasure_map (μ := μ.prod driverLaw) (hm (j : ℕ)).aemeasurable
    infer_instance
  rw [iIndepFun_iff_map_fun_eq_pi_map fun j : Finset.Icc 1 n => (hm (j : ℕ)).aemeasurable]
  refine Measure.ext_of_singleton fun f => ?_
  set ε : ℕ → ℕ := fun i => if h : i ∈ Finset.Icc 1 n then f ⟨i, h⟩ else 0 with hε
  rw [Measure.map_apply (measurable_pi_lambda _ fun j : Finset.Icc 1 n => hm (j : ℕ))
    (measurableSet_singleton f)]
  have hset : (fun z (j : Finset.Icc 1 n) => couplingVar μ 𝓕 E q n j z) ⁻¹' {f} =
      {z | ∀ i ∈ Finset.Icc 1 n, couplingVar μ 𝓕 E q n i z = ε i} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, funext_iff, hε]
    constructor
    · intro h i hi
      rw [dif_pos hi]
      exact h ⟨i, hi⟩
    · intro h j
      have := h j j.2
      rw [dif_pos j.2] at this
      exact this
  rw [hset, prod_couplingVar_eq q.2.1 q.2.2 hE hcond le_rfl ε, ← Set.univ_pi_singleton f, Measure.pi_pi,
    ENNReal.ofReal_prod_of_nonneg fun i _ => berProb_nonneg q.2.1 q.2.2 (ε i),
    ← Finset.prod_coe_sort (Finset.Icc 1 n) (fun i => ENNReal.ofReal (berProb q (ε i)))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hεj : ε j = f j := by rw [hε]; exact dif_pos j.2
  rw [couplingVar_eq_singleton q.2.1 q.2.2 hE hcond j.2 (f j), hεj]

/-! ### The sum of the `Y_j` (lines 3388-3394) -/

/-- `∏_{1 ≤ i ≤ n} P{Bernoulli(p) = 1{i ∈ T}} = p^{#T} (1 - p)^{n - #T}` for `T ⊂ {1, …, n}`. -/
theorem prod_berProb_indicator {n : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 n) :
    ∏ i ∈ Finset.Icc 1 n, berProb p (if i ∈ T then 1 else 0) = p ^ T.card * (1 - p) ^ (n - T.card) := by
  have h : ∀ i, berProb p (if i ∈ T then 1 else 0) = if i ∈ T then p else 1 - p := by
    intro i; by_cases hi : i ∈ T <;> simp [hi, berProb]
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 hT]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n) (p := fun i => i ∈ T)
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT, Nat.card_Icc, Nat.add_sub_cancel] at hc
  congr 2
  omega

theorem couplingVar_eq_ite {n i : ℕ} (z : Ω × (ℕ → ℝ)) :
    couplingVar μ 𝓕 E p n i z = if couplingVar μ 𝓕 E p n i z = 1 then 1 else 0 := by
  have := couplingVar_le_one (μ := μ) (𝓕 := 𝓕) (E := E) (p := p) n i z
  split_ifs with h
  · exact h
  · omega

/-- The event `∑_{j ≤ n} Y_j = k` is the disjoint union, over the sets `T ⊂ {1, …, n}` of `k` indices, of the events
`Y_i = 1{i ∈ T}` for `1 ≤ i ≤ n`. -/
theorem sum_couplingVar_eq_iff {n k : ℕ} (z : Ω × (ℕ → ℝ)) :
    ∑ j ∈ Finset.Icc 1 n, couplingVar μ 𝓕 E p n j z = k ↔
      ∃ T ∈ (Finset.Icc 1 n).powersetCard k,
        ∀ i ∈ Finset.Icc 1 n, couplingVar μ 𝓕 E p n i z = if i ∈ T then 1 else 0 := by
  constructor
  · intro hk
    refine ⟨(Finset.Icc 1 n).filter fun i => couplingVar μ 𝓕 E p n i z = 1,
      Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, ?_⟩, fun i hi => ?_⟩
    · rw [← hk, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ => (couplingVar_eq_ite z).symm
    · simp only [Finset.mem_filter, hi, true_and]
      exact couplingVar_eq_ite z
  · rintro ⟨T, hT, h⟩
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.sum_congr rfl h, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT.1,
      hT.2]

/-- FILL (lines 3388-3394: the sum of `n` independent Bernoulli(`p`) variables has the law `Bin(n, p)`):
`P{∑_{j=1}^n Y_j = k} = C(n, k) p^k (1 - p)^{n-k}`, summing the joint law over the patterns of values. -/
theorem map_sum_couplingVar [IsProbabilityMeasure μ] {n : ℕ} (q : I)
    (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j))
    (hcond : ∀ j ∈ Finset.Icc 1 n, μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => (q : ℝ)) :
    (μ.prod driverLaw).map (fun z => ∑ j ∈ Finset.Icc 1 n, couplingVar μ 𝓕 E q n j z) = Bin(n, q) := by
  have hmeas : Measurable fun z => ∑ j ∈ Finset.Icc 1 n, couplingVar μ 𝓕 E q n j z :=
    Finset.measurable_sum _ fun j _ => measurable_couplingVar hE j
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton k), binomial_singleton]
  set A : Finset ℕ → Set (Ω × (ℕ → ℝ)) := fun T =>
    {z | ∀ i ∈ Finset.Icc 1 n, couplingVar μ 𝓕 E q n i z = (fun i => if i ∈ T then 1 else 0) i} with hA
  have hset : (fun z => ∑ j ∈ Finset.Icc 1 n, couplingVar μ 𝓕 E q n j z) ⁻¹' {k} =
      ⋃ T ∈ (Finset.Icc 1 n).powersetCard k, A T := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop, hA, Set.mem_setOf_eq]
    exact sum_couplingVar_eq_iff z
  have hdisj : Set.PairwiseDisjoint (↑((Finset.Icc 1 n).powersetCard k)) A := by
    intro T hT T' hT' hne
    refine Set.disjoint_left.2 fun z h1 h2 => hne ?_
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT hT'
    ext i
    constructor
    · intro hi
      have e1 : couplingVar μ 𝓕 E q n i z = if i ∈ T then 1 else 0 := h1 i (hT.1 hi)
      have e2 : couplingVar μ 𝓕 E q n i z = if i ∈ T' then 1 else 0 := h2 i (hT.1 hi)
      rw [if_pos hi] at e1
      by_contra hi'
      rw [if_neg hi'] at e2
      omega
    · intro hi
      have e1 : couplingVar μ 𝓕 E q n i z = if i ∈ T then 1 else 0 := h1 i (hT'.1 hi)
      have e2 : couplingVar μ 𝓕 E q n i z = if i ∈ T' then 1 else 0 := h2 i (hT'.1 hi)
      rw [if_pos hi] at e2
      by_contra hi'
      rw [if_neg hi'] at e1
      omega
  rw [hset, measure_biUnion_finset hdisj fun T _ => measurableSet_couplingVar_eq hE _ _]
  have hterm : ∀ T ∈ (Finset.Icc 1 n).powersetCard k, (μ.prod driverLaw) (A T) =
      ENNReal.ofReal ((q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k)) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    simp only [hA]
    rw [prod_couplingVar_eq q.2.1 q.2.2 hE hcond le_rfl (fun i => if i ∈ T then 1 else 0),
      prod_berProb_indicator hT.1, hT.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- `x.binomial-coupling` (lines 3357-3395): the coupling with independent Bernoulli(`p`) variables `Y_j ≥ 1_{E_j}` on
`Ω × (ℕ → ℝ)` (the original space times independent uniform variables), and the stochastic domination of
`∑_j 1_{E_j}` by `Bin(n, p)`. -/
theorem binomial_coupling {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (𝓕 : Filtration ℕ m0) (E : ℕ → Set Ω) (hE : ∀ j, 1 ≤ j → j ≤ n → MeasurableSet[𝓕 j] (E j)) (q : I)
    (hcond : ∀ j, 1 ≤ j → j ≤ n →
      μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => (q : ℝ)) :
    (∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → ℕ),
        IsProbabilityMeasure μ' ∧ MeasurePreserving π μ' μ ∧ (∀ j, Measurable (Y j)) ∧
        iIndepFun (fun j : Finset.Icc 1 n => Y j) μ' ∧
        (∀ j, 1 ≤ j → j ≤ n → μ'.map (Y j) = Ber(1, 0, q)) ∧
        (∀ j, 1 ≤ j → j ≤ n → ∀ᵐ ω' ∂μ', (E j).indicator (fun _ => (1 : ℕ)) (π ω') ≤ Y j ω')) ∧
      ∀ k : ℕ, μ {ω | k ≤ ∑ j ∈ Finset.Icc 1 n, (E j).indicator (fun _ => (1 : ℕ)) ω} ≤ Bin(n, q) (Set.Ici k) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hE' : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j) := fun j hj => by
    rw [Finset.mem_Icc] at hj; exact hE j hj.1 hj.2
  have hcond' : ∀ j ∈ Finset.Icc 1 n,
      μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => (q : ℝ) := fun j hj => by
    rw [Finset.mem_Icc] at hj; exact hcond j hj.1 hj.2
  have hmp : MeasurePreserving (Prod.fst : Ω × (ℕ → ℝ) → Ω) (μ.prod driverLaw) μ := measurePreserving_fst
  refine ⟨⟨Ω × (ℕ → ℝ), inferInstance, μ.prod driverLaw, Prod.fst, couplingVar μ 𝓕 E q n, inferInstance, hmp,
    measurable_couplingVar hE', iIndepFun_couplingVar q hE' hcond',
    fun j h1 h2 => map_couplingVar q hE' hcond' (Finset.mem_Icc.2 ⟨h1, h2⟩),
    fun j h1 h2 => ae_of_all _ fun z => indicator_le_couplingVar (Finset.mem_Icc.2 ⟨h1, h2⟩) z⟩, fun k => ?_⟩
  have hmeasE : MeasurableSet {ω | k ≤ ∑ j ∈ Finset.Icc 1 n, (E j).indicator (fun _ => (1 : ℕ)) ω} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun j hj => measurable_const.indicator (𝓕.le j _ (hE' j hj)))
  have hmeasY : Measurable fun z => ∑ j ∈ Finset.Icc 1 n, couplingVar μ 𝓕 E q n j z :=
    Finset.measurable_sum _ fun j _ => measurable_couplingVar hE' j
  rw [← hmp.measure_preimage hmeasE.nullMeasurableSet, ← map_sum_couplingVar q hE' hcond',
    Measure.map_apply hmeasY measurableSet_Ici]
  refine measure_mono fun z hz => ?_
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Ici] at hz ⊢
  exact hz.trans (Finset.sum_le_sum fun j hj => indicator_le_couplingVar hj z)

end LaplacianGrowth.IDLA.BinomialCoupling
