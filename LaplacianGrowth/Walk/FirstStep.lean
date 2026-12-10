import LaplacianGrowth.Walk.Basic

/-!
# The first step of simple random walk (Markov property at time 1)

The driver law is the product of the law of the first instruction and the law of the rest; the first instruction selects
each out-edge with probability `1 / deg x`; so an event of the path from `x` has probability
`(1 / deg x) ∑_i P(the event for the path that starts with x and continues from head x i)`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth

theorem measurable_seqCons_real : Measurable fun p : ℝ × (ℕ → ℝ) => seqCons p.1 p.2 := by
  refine measurable_pi_lambda _ fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

instance walk1_driverLaw_isProbabilityMeasure : IsProbabilityMeasure driverLaw := by
  unfold driverLaw; infer_instance

/-- The driver law splits off its first instruction. -/
theorem driverLaw_eq_map_seqCons : driverLaw = (stepLaw.prod driverLaw).map fun p => seqCons p.1 p.2 := by
  symm
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => stepLaw) fun s t ht => ?_
  have hF : Measurable fun p : ℝ × (ℕ → ℝ) => seqCons p.1 p.2 := measurable_seqCons_real
  have hpi : MeasurableSet (Set.pi (↑s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ => ht i
  -- the instructions after the first one, indexed by `n` with `n + 1 ∈ s`, `0 ∉ s'`
  let s' : Finset ℕ := (s.erase 0).preimage (· + 1) (fun _ _ _ _ h => by simpa using h)
  have hmem : ∀ n, n ∈ s' ↔ n + 1 ∈ s := fun n => by
    simp [s', Finset.mem_preimage, Finset.mem_erase]
  have hset : (fun p : ℝ × (ℕ → ℝ) => seqCons p.1 p.2) ⁻¹' Set.pi (↑s : Set ℕ) t =
      {u : ℝ | 0 ∈ s → u ∈ t 0} ×ˢ Set.pi (↑s' : Set ℕ) (fun n => t (n + 1)) := by
    ext ⟨u, τ⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_setOf_eq, hmem]
    constructor
    · intro h
      exact ⟨fun h0 => h 0 h0, fun n hn => h (n + 1) hn⟩
    · rintro ⟨h0, hτ⟩ n hn
      cases n with
      | zero => exact h0 hn
      | succ k => exact hτ k hn
  have hA : stepLaw {u : ℝ | 0 ∈ s → u ∈ t 0} = if 0 ∈ s then stepLaw (t 0) else 1 := by
    by_cases h0 : 0 ∈ s <;> simp [h0]
  have hB : driverLaw (Set.pi (↑s' : Set ℕ) fun n => t (n + 1)) = ∏ n ∈ s', stepLaw (t (n + 1)) :=
    Measure.infinitePi_pi (μ := fun _ : ℕ => stepLaw) fun i _ => ht (i + 1)
  have hs' : ∏ n ∈ s', stepLaw (t (n + 1)) = ∏ x ∈ s.erase 0, stepLaw (t x) := by
    apply Finset.prod_nbij (· + 1)
    · intro n hn
      exact Finset.mem_erase.2 ⟨Nat.succ_ne_zero n, (hmem n).1 hn⟩
    · intro a _ b _ h
      simpa using h
    · intro x hx
      obtain ⟨hx0, hxs⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
      have hx1 : x - 1 + 1 = x := by omega
      exact ⟨x - 1, (hmem (x - 1)).2 (by rw [hx1]; exact hxs), hx1⟩
    · intro n _
      rfl
  have hprod : ∏ i ∈ s, stepLaw (t i) =
      (if 0 ∈ s then stepLaw (t 0) else 1) * ∏ n ∈ s', stepLaw (t (n + 1)) := by
    by_cases h0 : 0 ∈ s
    · rw [if_pos h0, ← Finset.mul_prod_erase s _ h0, hs']
    · rw [if_neg h0, one_mul, hs', Finset.erase_eq_of_notMem h0]
  rw [Measure.map_apply hF hpi, hset, Measure.prod_prod, hA, hB, hprod]

namespace Digraph

variable {V : Type*} (G : Digraph V)

theorem walk1_stepTo_eq (x : V) (h : 0 < G.deg x) (u : ℝ) :
    G.stepTo x u = G.head x (G.stepIndex x h u) :=
  dif_pos h

theorem walkPath_seqCons (x : V) (u : ℝ) (ω : ℕ → ℝ) :
    G.walkPath x (seqCons u ω) = seqCons x (G.walkPath (G.stepTo x u) ω) := by
  have key : ∀ n, G.walkPath x (seqCons u ω) (n + 1) = G.walkPath (G.stepTo x u) ω n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show G.stepTo (G.walkPath x (seqCons u ω) (k + 1)) (seqCons u ω (k + 1)) =
        G.stepTo (G.walkPath (G.stepTo x u) ω k) (ω k)
      rw [ih]
      rfl
  funext n
  cases n with
  | zero => rfl
  | succ k => exact key k

/-- Each out-edge is selected with probability `1 / deg x`. -/
theorem stepLaw_stepIndex_eq (x : V) (h : 0 < G.deg x) (i : Fin (G.deg x)) :
    stepLaw {u | G.stepIndex x h u = i} = (G.deg x : ℝ≥0∞)⁻¹ := by
  have hD : (0 : ℝ) < (G.deg x : ℝ) := by exact_mod_cast h
  have hi : (i : ℕ) < G.deg x := i.isLt
  have hset : {u | G.stepIndex x h u = i} ∩ Set.Ico 0 1 =
      Set.Ico ((i : ℝ) / G.deg x) (((i : ℝ) + 1) / G.deg x) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico]
    constructor
    · rintro ⟨hc, hu0, hu1⟩
      have hval : min ⌊(G.deg x : ℝ) * u⌋₊ (G.deg x - 1) = (i : ℕ) := congrArg Fin.val hc
      have hlt : ⌊(G.deg x : ℝ) * u⌋₊ < G.deg x :=
        (Nat.floor_lt (mul_nonneg hD.le hu0)).2 (mul_lt_of_lt_one_right hD hu1)
      have hfl : ⌊(G.deg x : ℝ) * u⌋₊ = (i : ℕ) := by
        have hle : ⌊(G.deg x : ℝ) * u⌋₊ ≤ G.deg x - 1 := by omega
        rw [min_eq_left hle] at hval
        exact hval
      obtain ⟨h1, h2⟩ := (Nat.floor_eq_iff (mul_nonneg hD.le hu0)).1 hfl
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hD]; linarith
      · rw [lt_div_iff₀ hD]; linarith
    · rintro ⟨h1, h2⟩
      have hu0 : 0 ≤ u := le_trans (div_nonneg (Nat.cast_nonneg _) hD.le) h1
      have hle : ((i : ℝ) + 1) / G.deg x ≤ 1 :=
        (div_le_one hD).2 (by exact_mod_cast Nat.succ_le_of_lt hi)
      have hu1 : u < 1 := lt_of_lt_of_le h2 hle
      have hfl : ⌊(G.deg x : ℝ) * u⌋₊ = (i : ℕ) := by
        refine (Nat.floor_eq_iff (mul_nonneg hD.le hu0)).2 ⟨?_, ?_⟩
        · have := (div_le_iff₀ hD).1 h1; linarith
        · have := (lt_div_iff₀ hD).1 h2; linarith
      refine ⟨Fin.ext ?_, hu0, hu1⟩
      show min ⌊(G.deg x : ℝ) * u⌋₊ (G.deg x - 1) = (i : ℕ)
      rw [hfl]
      exact min_eq_left (by omega)
  unfold stepLaw
  rw [Measure.restrict_apply' measurableSet_Ico, hset, Real.volume_Ico]
  have hdiv : ((i : ℝ) + 1) / G.deg x - (i : ℝ) / G.deg x = (G.deg x : ℝ)⁻¹ := by ring
  rw [hdiv, ENNReal.ofReal_inv_of_pos hD, ENNReal.ofReal_natCast]

theorem walk1_measurable_stepIndex (x : V) (h : 0 < G.deg x) : Measurable (G.stepIndex x h) := by
  refine measurable_to_countable' fun i => ?_
  have hm : Measurable fun u : ℝ => min ⌊(G.deg x : ℝ) * u⌋₊ (G.deg x - 1) :=
    Measurable.min (Nat.measurable_floor.comp (measurable_const.mul measurable_id)) measurable_const
  have hset : G.stepIndex x h ⁻¹' {i} =
      (fun u : ℝ => min ⌊(G.deg x : ℝ) * u⌋₊ (G.deg x - 1)) ⁻¹' {(i : ℕ)} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact Fin.ext_iff
  rw [hset]
  exact hm (measurableSet_singleton _)

/-- The path from `x` is determined by its first instruction and the shifted instructions. -/
theorem walk1_walkPath_eq (x : V) (h : 0 < G.deg x) (ω : ℕ → ℝ) :
    G.walkPath x ω = seqCons x (G.walkPath (G.head x (G.stepIndex x h (ω 0))) fun n => ω (n + 1)) := by
  have hω : seqCons (ω 0) (fun n => ω (n + 1)) = ω :=
    funext fun n => by cases n <;> rfl
  conv_lhs => rw [← hω]
  rw [walkPath_seqCons, walk1_stepTo_eq G x h]

/-- The set of instructions sending `z` to `y` is measurable (whatever the σ-algebra on `V`). -/
theorem measurableSet_stepTo_eq (z y : V) : MeasurableSet {u : ℝ | G.stepTo z u = y} := by
  by_cases h : 0 < G.deg z
  · have hset : {u : ℝ | G.stepTo z u = y} = G.stepIndex z h ⁻¹' {i | G.head z i = y} := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_preimage, walk1_stepTo_eq G z h u]
    rw [hset]
    exact walk1_measurable_stepIndex G z h (Set.toFinite _).measurableSet
  · have hset : {u : ℝ | G.stepTo z u = y} = {_u : ℝ | z = y} := by
      ext u
      simp only [Set.mem_setOf_eq, Digraph.stepTo, dif_neg h]
    rw [hset]
    exact MeasurableSet.const _

/-- The walk from `x` at time `n` takes values in a finite set, and each of its fibers is measurable in the driver space;
no σ-algebra on `V` is involved. -/
theorem walkPath_finite_measurable_fibers (x : V) (n : ℕ) :
    ∃ R : Finset V, (∀ ω, G.walkPath x ω n ∈ R) ∧ ∀ y, MeasurableSet {ω : ℕ → ℝ | G.walkPath x ω n = y} := by
  classical
  induction n with
  | zero =>
    refine ⟨{x}, fun ω => Finset.mem_singleton_self x, fun y => ?_⟩
    show MeasurableSet {_ω : ℕ → ℝ | x = y}
    exact MeasurableSet.const _
  | succ k ih =>
    obtain ⟨R, hR, hm⟩ := ih
    refine ⟨R.biUnion fun z => insert z (Finset.univ.image (G.head z)), fun ω => ?_, fun y => ?_⟩
    · refine Finset.mem_biUnion.2 ⟨_, hR ω, ?_⟩
      show G.stepTo (G.walkPath x ω k) (ω k) ∈ _
      unfold stepTo
      split_ifs with h
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.mem_insert_self _ _
    · have hset : {ω : ℕ → ℝ | G.walkPath x ω (k + 1) = y} = ⋃ z ∈ R,
          ({ω : ℕ → ℝ | G.walkPath x ω k = z} ∩ (fun ω : ℕ → ℝ => ω k) ⁻¹' {u : ℝ | G.stepTo z u = y}) := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · intro h
          exact ⟨_, hR ω, rfl, h⟩
        · rintro ⟨z, _, hz1, hz2⟩
          show G.stepTo (G.walkPath x ω k) (ω k) = y
          rw [hz1]
          exact hz2
      rw [hset]
      exact Finset.measurableSet_biUnion R fun z _ =>
        (hm z).inter ((measurable_pi_apply k) (measurableSet_stepTo_eq G z y))

variable [MeasurableSpace V]

/-- `X_n` is measurable on the driver space, for any σ-algebra on `V`. -/
theorem measurable_walkPath_apply (x : V) (n : ℕ) : Measurable fun ω => G.walkPath x ω n := by
  classical
  obtain ⟨R, hR, hm⟩ := walkPath_finite_measurable_fibers G x n
  intro A _
  have hset : (fun ω => G.walkPath x ω n) ⁻¹' A =
      ⋃ y ∈ R.filter (· ∈ A), {ω : ℕ → ℝ | G.walkPath x ω n = y} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨_, ⟨hR ω, h⟩, rfl⟩
    · rintro ⟨y, ⟨_, hy⟩, e⟩
      rw [e]
      exact hy
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun y _ => hm y

omit [MeasurableSpace V] in
/-- First-step decomposition: for an event `P` of paths, measurable along every walk path from a vertex, the probability
from `x` is the average over the out-edges `i` of the probability of `P` for the path `x` followed by the walk from
`head x i`. -/
theorem driverLaw_walkPath_firstStep (x : V) (h : 0 < G.deg x) (P : (ℕ → V) → Prop)
    (hP : ∀ y, MeasurableSet {ω | P (seqCons x (G.walkPath y ω))}) :
    driverLaw {ω | P (G.walkPath x ω)} =
      ∑ i : Fin (G.deg x), (G.deg x : ℝ≥0∞)⁻¹ * driverLaw {ω | P (seqCons x (G.walkPath (G.head x i) ω))} := by
  have hshift : Measurable fun ω : ℕ → ℝ => fun n => ω (n + 1) :=
    measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)
  have hcell : ∀ i : Fin (G.deg x), MeasurableSet {u : ℝ | G.stepIndex x h u = i} := fun i =>
    walk1_measurable_stepIndex G x h (measurableSet_singleton i)
  -- the event, split by the first instruction
  have hA_eq : {ω | P (G.walkPath x ω)} = ⋃ i : Fin (G.deg x),
      ((fun ω : ℕ → ℝ => ω 0) ⁻¹' {u : ℝ | G.stepIndex x h u = i}) ∩
        ((fun ω : ℕ → ℝ => fun n => ω (n + 1)) ⁻¹'
          {ω' : ℕ → ℝ | P (seqCons x (G.walkPath (G.head x i) ω'))}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro hω
      refine ⟨G.stepIndex x h (ω 0), rfl, ?_⟩
      rw [walk1_walkPath_eq G x h ω] at hω
      exact hω
    · rintro ⟨i, hi, hB⟩
      rw [walk1_walkPath_eq G x h ω, hi]
      exact hB
  have hA : MeasurableSet {ω | P (G.walkPath x ω)} := by
    rw [hA_eq]
    exact MeasurableSet.iUnion fun i =>
      ((measurable_pi_apply 0 : Measurable fun ω : ℕ → ℝ => ω 0) (hcell i)).inter
        (hshift (hP (G.head x i)))
  -- the law of the event, after the first instruction
  have hmain : driverLaw {ω | P (G.walkPath x ω)} =
      ∫⁻ u, driverLaw {τ | P (seqCons x (G.walkPath (G.stepTo x u) τ))} ∂stepLaw := by
    conv_lhs => rw [driverLaw_eq_map_seqCons]
    rw [Measure.map_apply measurable_seqCons_real hA,
      Measure.prod_apply (measurable_seqCons_real hA)]
    refine lintegral_congr fun u => ?_
    congr 1
    ext τ
    simp only [Set.mem_preimage, Set.mem_setOf_eq, walkPath_seqCons]
  -- the integrand depends only on the out-edge selected by the first instruction
  have hfun : ∀ u : ℝ, driverLaw {τ | P (seqCons x (G.walkPath (G.stepTo x u) τ))} =
      ∑ i : Fin (G.deg x), Set.indicator {v : ℝ | G.stepIndex x h v = i}
        (fun _ : ℝ => driverLaw {τ | P (seqCons x (G.walkPath (G.head x i) τ))}) u := by
    intro u
    rw [walk1_stepTo_eq G x h u, Finset.sum_eq_single (G.stepIndex x h u)]
    · exact (Set.indicator_of_mem
        (show u ∈ {v : ℝ | G.stepIndex x h v = G.stepIndex x h u} from rfl)
        (fun _ : ℝ => driverLaw {τ | P (seqCons x (G.walkPath (G.head x (G.stepIndex x h u)) τ))})).symm
    · intro b _ hb
      exact Set.indicator_of_notMem
        (show u ∉ {v : ℝ | G.stepIndex x h v = b} from fun h' => hb h'.symm) _
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  have hmeasI : ∀ i : Fin (G.deg x), Measurable (Set.indicator {v : ℝ | G.stepIndex x h v = i}
      (fun _ : ℝ => driverLaw {τ | P (seqCons x (G.walkPath (G.head x i) τ))})) :=
    fun i => measurable_const.indicator (hcell i)
  rw [hmain]
  refine (lintegral_congr hfun).trans ?_
  rw [lintegral_finsetSum _ fun i _ => hmeasI i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_const (hcell i), stepLaw_stepIndex_eq G x h i, mul_comm]

end Digraph

end LaplacianGrowth
