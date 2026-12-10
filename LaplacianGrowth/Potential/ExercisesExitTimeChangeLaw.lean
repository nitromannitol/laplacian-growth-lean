import LaplacianGrowth.Potential.ExercisesExitTimeChange
import LaplacianGrowth.Walk.Markov
import LaplacianGrowth.Divisible.BoundedDegreeC

/-!
# The time change to the last coordinates: the law (`chapter-solutions.tex`, book pin `65beea4`)

FILL for the solutions of `x.halfspace-conditioning` (lines 1862-1865) and `x.coordinate-subspaces` (lines 1890-1891):
"observed at the times when they change, which are almost surely infinitely many, the last `d - k` coordinates perform
simple random walk". With `goodSet`, `psi` of `ExercisesExitTimeChange`:

* `sigma0 d m ω`: the first time `t` with `ω t ∈ goodSet` (the first change of the block);
* `Phi d m j ω`: the `j`-th new instruction, `Phi 0 ω = psi (ω σ₀)`, `Phi (j+1) ω = Phi j (ω shifted by σ₀ + 1)`;
* `driverLaw_neverGood`, `ae_infinitely_good`: almost surely there are infinitely many good instructions;
* `map_PhiSeq`: the new instruction sequence has law `driverLaw` (by `Measure.eq_infinitePi`; on cylinders by induction,
  splitting over the value of `σ₀`, with the independence of the instructions after `σ₀ + 1`
  (`driverLaw_inter_preimage_shiftDrivers`) and `P{σ₀ = t, psi (ω t) ∈ B} = (1 - p)^t p P{B}`, `p = (d - m)/d`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace LaplacianGrowth.TimeChange

open BallExit

variable {d m : ℕ}

/-- The first time at which the instruction is good. -/
noncomputable def sigma0 (d m : ℕ) (ω : ℕ → ℝ) : ℕ := (Digraph.hitTime (goodSet d m) ω).toNat

/-- The new instructions: `Phi 0 ω = psi (ω σ₀)`, `Phi (j + 1) ω = Phi j (shiftDrivers (σ₀ + 1) ω)`. -/
noncomputable def Phi (d m : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, ω => psi d m (ω (sigma0 d m ω))
  | j + 1, ω => Phi d m j (shiftDrivers (sigma0 d m ω + 1) ω)

/-- The new instruction sequence. -/
noncomputable def PhiSeq (d m : ℕ) (ω : ℕ → ℝ) : ℕ → ℝ := fun j => Phi d m j ω

/-- The instruction sequences without a good instruction. -/
def neverGood (d m : ℕ) : Set (ℕ → ℝ) := {ω | ∀ t, ω t ∉ goodSet d m}

/-- The good probability `p = (d - m)/d`. -/
noncomputable def pGood (d m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) - m) / d)

theorem pGood_pos (hm : m < d) : 0 < pGood d m := by
  have hmd : (m : ℝ) < d := by exact_mod_cast hm
  have hd : (0 : ℝ) < d := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  exact ENNReal.ofReal_pos.2 (div_pos (by linarith) hd)

/-! ### Measurability -/

theorem measurable_sigma0 : Measurable (sigma0 d m) :=
  (measurable_of_countable ENat.toNat).comp
    (Digraph.measurable_hitTime_of_measurableSet _ measurableSet_goodSet)

theorem measurable_Phi (j : ℕ) : Measurable (Phi d m j) := by
  induction j with
  | zero =>
    have h : Measurable fun q : ℕ × (ℕ → ℝ) => psi d m (q.2 q.1) :=
      measurable_from_prod_countable_right fun t => measurable_psi.comp (measurable_pi_apply t)
    exact h.comp (measurable_sigma0.prodMk measurable_id)
  | succ j ih =>
    have h : Measurable fun q : ℕ × (ℕ → ℝ) => Phi d m j (shiftDrivers (q.1 + 1) q.2) :=
      measurable_from_prod_countable_right fun t => ih.comp (measurable_shiftDrivers (t + 1))
    exact h.comp (measurable_sigma0.prodMk measurable_id)

theorem measurable_PhiSeq : Measurable (PhiSeq d m) :=
  measurable_pi_lambda _ fun j => measurable_Phi j

/-! ### The first good time -/

theorem sigma0_eq {ω : ℕ → ℝ} {k : ℕ} (hk : ω k ∈ goodSet d m) (hlt : ∀ i < k, ω i ∉ goodSet d m) :
    sigma0 d m ω = k := by
  unfold sigma0
  have h : Digraph.hitTime (goodSet d m) ω = k :=
    le_antisymm (Digraph.hitT_le_of_mem _ _ _ hk)
      (Digraph.hitT_ge_of_forall _ _ _ fun j hj => not_lt.1 fun h => hlt j h hj)
  rw [h, ENat.toNat_coe]

theorem exists_first_good {ω : ℕ → ℝ} (hω : ω ∉ neverGood d m) :
    ∃ k, ω k ∈ goodSet d m ∧ ∀ i < k, ω i ∉ goodSet d m := by
  classical
  simp only [neverGood, mem_setOf_eq, not_forall, not_not] at hω
  exact ⟨Nat.find hω, Nat.find_spec hω, fun i hi => Nat.find_min hω hi⟩

/-! ### Cylinder probabilities -/

/-- The instructions at positions `0, …, k` lie in the sets `t i`. -/
theorem driverLaw_prefix (k : ℕ) (t : ℕ → Set ℝ) (ht : ∀ i, MeasurableSet (t i)) :
    driverLaw {ω : ℕ → ℝ | ∀ i < k, ω i ∈ t i} = ∏ i ∈ Finset.range k, stepLaw (t i) := by
  have hset : {ω : ℕ → ℝ | ∀ i < k, ω i ∈ t i} = Set.pi (Finset.range k : Set ℕ) t := by
    ext ω; simp
  rw [hset]
  unfold driverLaw
  exact Measure.infinitePi_pi (μ := fun _ : ℕ => stepLaw) fun i _ => ht i

theorem measurableSet_prefix_driverSigma (k : ℕ) (t : ℕ → Set ℝ) (ht : ∀ i, MeasurableSet (t i)) :
    MeasurableSet[driverSigma k] {ω : ℕ → ℝ | ∀ i < k, ω i ∈ t i} := by
  refine ⟨Set.pi univ fun i : Fin k => t i, MeasurableSet.univ_pi fun i => ht i, ?_⟩
  ext ω
  simp only [mem_preimage, mem_univ_pi, mem_setOf_eq]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩

theorem stepLaw_compl_goodSet (hm : m < d) : stepLaw (goodSet d m)ᶜ = 1 - pGood d m := by
  rw [prob_compl_eq_one_sub measurableSet_goodSet, pGood, stepLaw_goodSet hm]

/-- `P{ω_i ∉ goodSet for i < n} = (1 - p)^n`. -/
theorem driverLaw_noGood_before (hm : m < d) (n : ℕ) :
    driverLaw {ω : ℕ → ℝ | ∀ i < n, ω i ∈ (goodSet d m)ᶜ} = (1 - pGood d m) ^ n := by
  rw [driverLaw_prefix n (fun _ => (goodSet d m)ᶜ) fun _ => measurableSet_goodSet.compl,
    Finset.prod_const, Finset.card_range, stepLaw_compl_goodSet hm]

/-- Almost every instruction sequence has a good instruction. -/
theorem driverLaw_neverGood (hm : m < d) : driverLaw (neverGood d m) = 0 := by
  have hp := pGood_pos hm
  have hlt : 1 - pGood d m < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) fun n => ?_) bot_le
  rw [← driverLaw_noGood_before hm n]
  exact measure_mono fun ω hω i _ => hω i

/-- FILL ("which are almost surely infinitely many"): almost surely, there are good instructions after every time. -/
theorem ae_infinitely_good (hm : m < d) : ∀ᵐ ω ∂driverLaw, ∀ K, ∃ t, K ≤ t ∧ ω t ∈ goodSet d m := by
  rw [ae_all_iff]
  intro K
  have hNG : MeasurableSet (neverGood d m) := by
    have : neverGood d m = ⋂ t, (fun ω : ℕ → ℝ => ω t) ⁻¹' (goodSet d m)ᶜ := by
      ext ω; simp [neverGood]
    rw [this]
    exact MeasurableSet.iInter fun t => (measurable_pi_apply t) measurableSet_goodSet.compl
  have h0 : driverLaw (shiftDrivers K ⁻¹' neverGood d m) = 0 := by
    rw [← Measure.map_apply (measurable_shiftDrivers K) hNG, driverLaw_map_shiftDrivers, driverLaw_neverGood hm]
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h0
  simp only [mem_setOf_eq, not_exists, not_and] at hω
  exact fun t ht => hω (K + t) (by omega) ht

/-- `P{σ₀ = k, psi (ω k) ∈ B} = (1 - p)^k p P{B}`. -/
theorem driverLaw_first_good (hm : m < d) (k : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    driverLaw {ω : ℕ → ℝ | (∀ i < k, ω i ∉ goodSet d m) ∧ ω k ∈ goodSet d m ∩ psi d m ⁻¹' B} =
      (1 - pGood d m) ^ k * (pGood d m * stepLaw B) := by
  have hset : {ω : ℕ → ℝ | (∀ i < k, ω i ∉ goodSet d m) ∧ ω k ∈ goodSet d m ∩ psi d m ⁻¹' B} =
      {ω : ℕ → ℝ | ∀ i < k + 1, ω i ∈ (fun i => if i < k then (goodSet d m)ᶜ else goodSet d m ∩ psi d m ⁻¹' B) i} := by
    ext ω
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [if_pos h]; exact h1 i h
      · rw [if_neg (lt_irrefl _)]; exact h2
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i (by omega); rw [if_pos hi] at this; exact this
      · have := h k (by omega); rw [if_neg (lt_irrefl _)] at this; exact this
  rw [hset, driverLaw_prefix (k + 1) _ fun i => by
    split_ifs
    · exact measurableSet_goodSet.compl
    · exact measurableSet_goodSet.inter (measurable_psi hB), Finset.prod_range_succ, if_neg (lt_irrefl _),
    Finset.prod_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)], Finset.prod_const, Finset.card_range,
    stepLaw_compl_goodSet hm, stepLaw_good_psi hm hB]
  rfl

theorem measurableSet_first_good (k : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet[driverSigma (k + 1)]
      {ω : ℕ → ℝ | (∀ i < k, ω i ∉ goodSet d m) ∧ ω k ∈ goodSet d m ∩ psi d m ⁻¹' B} := by
  have hset : {ω : ℕ → ℝ | (∀ i < k, ω i ∉ goodSet d m) ∧ ω k ∈ goodSet d m ∩ psi d m ⁻¹' B} =
      {ω : ℕ → ℝ | ∀ i < k + 1, ω i ∈ (fun i => if i < k then (goodSet d m)ᶜ else goodSet d m ∩ psi d m ⁻¹' B) i} := by
    ext ω
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [if_pos h]; exact h1 i h
      · rw [if_neg (lt_irrefl _)]; exact h2
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i (by omega); rw [if_pos hi] at this; exact this
      · have := h k (by omega); rw [if_neg (lt_irrefl _)] at this; exact this
  rw [hset]
  exact measurableSet_prefix_driverSigma (k + 1) _ fun i => by
    split_ifs
    · exact measurableSet_goodSet.compl
    · exact measurableSet_goodSet.inter (measurable_psi hB)

/-! ### Measure preservation -/

/-- The cylinder probabilities of the new instructions, by induction on the length. -/
theorem driverLaw_Phi_cylinder (hm : m < d) (n : ℕ) :
    ∀ t : ℕ → Set ℝ, (∀ i, MeasurableSet (t i)) →
      driverLaw {ω : ℕ → ℝ | ∀ j < n, Phi d m j ω ∈ t j} = ∏ j ∈ Finset.range n, stepLaw (t j) := by
  have hp := pGood_pos hm
  have hp1 : pGood d m ≤ 1 := by rw [pGood, ← stepLaw_goodSet hm]; exact prob_le_one
  induction n with
  | zero =>
    intro t _
    simp only [not_lt_zero, IsEmpty.forall_iff, implies_true, setOf_true, Finset.range_zero, Finset.prod_empty]
    unfold driverLaw
    exact measure_univ
  | succ n ih =>
    intro t ht
    set C := {ω : ℕ → ℝ | ∀ j < n, Phi d m j ω ∈ t (j + 1)} with hC
    have hCm : MeasurableSet C := by
      simp only [hC, setOf_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurable_Phi j) (ht _)
    set A : ℕ → Set (ℕ → ℝ) := fun k =>
      {ω : ℕ → ℝ | (∀ i < k, ω i ∉ goodSet d m) ∧ ω k ∈ goodSet d m ∩ psi d m ⁻¹' t 0} with hA
    -- off the null set `neverGood`, the event is the disjoint union over the first good time `k`
    have hunion : {ω : ℕ → ℝ | ∀ j < n + 1, Phi d m j ω ∈ t j} \ neverGood d m =
        ⋃ k, A k ∩ shiftDrivers (k + 1) ⁻¹' C := by
      ext ω
      simp only [Set.mem_sdiff, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage, hA, hC]
      constructor
      · rintro ⟨h, hω⟩
        obtain ⟨k, hk, hlt⟩ := exists_first_good hω
        have hs := sigma0_eq hk hlt
        refine ⟨k, ⟨hlt, hk, ?_⟩, fun j hj => ?_⟩
        · have := h 0 (by omega); simp only [Phi, hs] at this; exact this
        · have := h (j + 1) (by omega); simp only [Phi, hs] at this; exact this
      · rintro ⟨k, ⟨hlt, hk, hk'⟩, hC'⟩
        have hs := sigma0_eq hk hlt
        refine ⟨fun j hj => ?_, fun h => h k hk⟩
        cases j with
        | zero => simp only [Phi, hs]; exact hk'
        | succ j => simp only [Phi, hs]; exact hC' j (by omega)
    have hdisj : Pairwise (Function.onFun Disjoint fun k => A k ∩ shiftDrivers (k + 1) ⁻¹' C) := by
      intro k l hkl
      refine Set.disjoint_left.2 fun ω h h' => hkl ?_
      exact (sigma0_eq h.1.2.1 h.1.1).symm.trans (sigma0_eq h'.1.2.1 h'.1.1)
    have hAm : ∀ k, MeasurableSet[driverSigma (k + 1)] (A k) := fun k => measurableSet_first_good k (ht 0)
    have hnull := driverLaw_neverGood hm
    rw [← measure_sdiff_null hnull, hunion, measure_iUnion hdisj fun k =>
      (walkSM_driverSigma_le _ _ (hAm k)).inter ((measurable_shiftDrivers (k + 1)) hCm)]
    simp_rw [driverLaw_inter_preimage_shiftDrivers _ _ (hAm _) C hCm, hA, driverLaw_first_good hm _ (ht 0)]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hp1, ← mul_assoc,
      ENNReal.inv_mul_cancel hp.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hp1), one_mul, hC,
      ih (fun j => t (j + 1)) fun j => ht _, Finset.prod_range_succ', mul_comm]

/-- FILL ("the last coordinates perform simple random walk"): the new instructions have law `driverLaw`. -/
theorem map_PhiSeq (hm : m < d) : driverLaw.map (PhiSeq d m) = driverLaw := by
  conv_rhs => unfold driverLaw
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => stepLaw) fun s t ht => ?_
  classical
  set n := s.sup id + 1 with hn
  have hs : ∀ j ∈ s, j < n := fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  set t' : ℕ → Set ℝ := fun j => if j ∈ s then t j else univ with ht'
  have hpre : PhiSeq d m ⁻¹' Set.pi (s : Set ℕ) t = {ω : ℕ → ℝ | ∀ j < n, Phi d m j ω ∈ t' j} := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_setOf_eq, ht', PhiSeq]
    constructor
    · intro h j _
      split_ifs with hj
      · exact h j hj
      · exact mem_univ _
    · intro h j hj
      have hj' : j ∈ s := by simpa using hj
      have := h j (hs j hj')
      rwa [if_pos hj'] at this
  rw [Measure.map_apply measurable_PhiSeq (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre,
    driverLaw_Phi_cylinder hm n t' fun j => by
      simp only [ht']; split_ifs
      · exact ht j
      · exact MeasurableSet.univ]
  have h1 : ∏ j ∈ Finset.range n, stepLaw (t' j) = ∏ j ∈ Finset.range n, if j ∈ s then stepLaw (t j) else 1 :=
    Finset.prod_congr rfl fun j _ => by simp only [ht']; split_ifs <;> simp
  rw [h1, ← Finset.prod_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hs j h, h⟩⟩

end LaplacianGrowth.TimeChange
