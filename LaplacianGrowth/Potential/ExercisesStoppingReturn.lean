import LaplacianGrowth.Potential.Polya
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Walk.StrongMarkov

/-!
# The first return time of simple random walk on `ℤ` has a heavy tail

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.stoppingtimeintegrable`, the part of its
solution on the first return time `S = inf {n ≥ 1 : X_n = 0}`: by the reflection principle and Stirling's formula,
`P{S > k}` is at least of order `k^{-1/2}`.

"By the reflection principle `P{S > 2n} = P{X_{2n} = 0}`" (`reflection_return`). FILL for the reflection principle:
after a first step to `-e`, `e = ±1`, the walk has not returned by time `m + 1` when the walk from `-e` has not hit
`0` by time `m`; for that walk and the first hitting time `τ` of `0`, the events `{τ ≤ m, e X_m < 0}` and
`{τ ≤ m, e X_m > 0}` have the same probability (Markov property at `τ` and symmetry of the walk from `0`), so
`P_{-e}{τ > m} = P_{-e}{X_m = -e} + P_{-e}{X_m = -2e}`. "By Stirling's formula `P{X_{2n} = 0} ≍ n^{-1/2}`" is
`Polya.q_two_mul_ge` of the library.
-/

open MeasureTheory

namespace LaplacianGrowth.ExercisesStopping

/-! ### The law of the walk at a fixed time -/

/-- `P_w{X_k = x} = q_k(x - w)`, with `q` the binomial kernel of the library. -/
theorem walk_point (k : ℕ) (w x : Fin 1 → ℤ) :
    driverLaw {ω | (zd 1).walkPath w ω k = x} = ENNReal.ofReal (Polya.q k (x 0 - w 0)) := by
  have h0 : ∀ x : Fin 1 → ℤ, Polya.q 0 (x 0) = if x = 0 then 1 else 0 := fun x => by
    by_cases hx : x = 0
    · rw [if_pos hx, hx]
      rfl
    · rw [if_neg hx]
      have hx0 : x 0 ≠ 0 := fun h => hx (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h)
      show (if x 0 = 0 then (1 : ℝ) else 0) = 0
      rw [if_neg hx0]
  have hrec : ∀ (n : ℕ) (x : Fin 1 → ℤ), Polya.q (n + 1) (x 0) = (1 / (2 * ((1 : ℕ) : ℝ))) *
      ∑ i : Fin 1, (Polya.q n ((x + Pi.single i 1 : Fin 1 → ℤ) 0) + Polya.q n ((x - Pi.single i 1 : Fin 1 → ℤ) 0)) :=
      fun n x => by
    rw [Fin.sum_univ_one, Polya.q_succ]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    push_cast
    ring
  exact Polya.pj_zd_eq (d := 1) le_rfl (fun n x => Polya.q n (x 0)) h0 (fun n x => Polya.q_nonneg n (x 0)) hrec k w x

/-- The kernel is symmetric. -/
theorem q_symm : ∀ (m : ℕ) (y : ℤ), Polya.q m (-y) = Polya.q m y
  | 0, y => by
    show (if -y = 0 then (1 : ℝ) else 0) = if y = 0 then 1 else 0
    simp only [neg_eq_zero]
  | m + 1, y => by
    rw [Polya.q_succ, Polya.q_succ, show -y - 1 = -(y + 1) by ring, show -y + 1 = -(y - 1) by ring, q_symm m,
      q_symm m]
    ring

theorem measurable_coord (w : Fin 1 → ℤ) (k : ℕ) : Measurable fun ω => (zd 1).walkPath w ω k 0 :=
  (measurable_pi_apply 0).comp (Digraph.measurable_walkPath_apply (zd 1) w k)

theorem eq_const_iff (x : Fin 1 → ℤ) (z : ℤ) : x = (fun _ => z) ↔ x 0 = z :=
  ⟨fun h => by rw [h], fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h⟩

/-- The law of the coordinate of the walk at time `k`, as a sum over `ℤ`. -/
theorem law_coord (w : Fin 1 → ℤ) (k : ℕ) (G : Set ℤ) :
    driverLaw {ω | (zd 1).walkPath w ω k 0 ∈ G} =
      ∑' z : ℤ, G.indicator (fun z => ENNReal.ofReal (Polya.q k (z - w 0))) z := by
  have hU : {ω | (zd 1).walkPath w ω k 0 ∈ G} =
      ⋃ z : ℤ, {ω | (zd 1).walkPath w ω k 0 = z ∧ z ∈ G} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨z, h1, h2⟩ => by rw [h1]; exact h2⟩
  have hm : ∀ z : ℤ, MeasurableSet {ω | (zd 1).walkPath w ω k 0 = z ∧ z ∈ G} := fun z =>
    (measurable_coord w k (measurableSet_singleton z)).inter (MeasurableSet.const (z ∈ G))
  have hd : Pairwise (Function.onFun Disjoint fun z : ℤ => {ω | (zd 1).walkPath w ω k 0 = z ∧ z ∈ G}) :=
    fun z z' hzz' => Set.disjoint_left.2 fun ω h h' => hzz' (h.1.symm.trans h'.1)
  rw [hU, measure_iUnion hd hm]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ G
  · rw [Set.indicator_of_mem hz]
    have e : {ω | (zd 1).walkPath w ω k 0 = z ∧ z ∈ G} = {ω | (zd 1).walkPath w ω k = fun _ => z} := by
      ext ω
      simp only [Set.mem_setOf_eq, eq_const_iff, hz, and_true]
    rw [e, walk_point]
  · rw [Set.indicator_of_notMem hz]
    have e : {ω | (zd 1).walkPath w ω k 0 = z ∧ z ∈ G} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, hz, and_false, Set.mem_empty_iff_false]
    rw [e, measure_empty]

/-- The law of the walk from `w` at a fixed time is symmetric about `w`. -/
theorem law_reflect (w : Fin 1 → ℤ) (k : ℕ) (G : Set ℤ) :
    driverLaw {ω | (zd 1).walkPath w ω k 0 ∈ G} = driverLaw {ω | 2 * w 0 - (zd 1).walkPath w ω k 0 ∈ G} := by
  have h2 : driverLaw {ω | 2 * w 0 - (zd 1).walkPath w ω k 0 ∈ G} = _ := law_coord w k {z | 2 * w 0 - z ∈ G}
  have e := (Equiv.subLeft (2 * w 0)).tsum_eq (G.indicator fun z => ENNReal.ofReal (Polya.q k (z - w 0)))
  rw [law_coord w k G, h2, ← e]
  refine tsum_congr fun z => ?_
  show G.indicator _ (2 * w 0 - z) = _
  by_cases hz : 2 * w 0 - z ∈ G
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ {z | 2 * w 0 - z ∈ G} from hz),
      show 2 * w 0 - z - w 0 = -(z - w 0) by ring, q_symm]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ {z | 2 * w 0 - z ∈ G} from hz)]

/-! ### The Markov property on an event of the path up to a fixed time -/

/-- The Markov property at time `n`, for an event `Q` decided by the path up to `n` on which `X_n = v`, and an event
`B` of the path after `n`. -/
theorem markov_event (w : Fin 1 → ℤ) (n : ℕ) (Q : Set (ℕ → Fin 1 → ℤ))
    (hQ : ∀ p p', (∀ j ≤ n, p j = p' j) → p ∈ Q → p' ∈ Q) (v : Fin 1 → ℤ) (hv : ∀ p ∈ Q, p n = v)
    (B : Set (ℕ → Fin 1 → ℤ)) (hB : MeasurableSet B) :
    driverLaw {ω | (zd 1).walkPath w ω ∈ Q ∧ (fun k => (zd 1).walkPath w ω (n + k)) ∈ B} =
      driverLaw {ω | (zd 1).walkPath w ω ∈ Q} * driverLaw {ω' | (zd 1).walkPath v ω' ∈ B} := by
  have hS : MeasurableSet[driverSigma n] {ω | (zd 1).walkPath w ω ∈ Q} :=
    (zd 1).walkSM_measurableSet_prefix w n Q hQ
  have hSm : MeasurableSet {ω | (zd 1).walkPath w ω ∈ Q} := walkSM_driverSigma_le n _ hS
  have hYB : MeasurableSet {ω | (fun k => (zd 1).walkPath w ω (n + k)) ∈ B} :=
    (measurable_pi_lambda _ fun k => Digraph.measurable_walkPath_apply (zd 1) w (n + k)) hB
  have h := (zd 1).walkSM_setLIntegral_markov w n _ hS (B.indicator 1) (measurable_one.indicator hB)
  have hL : ∫⁻ ω in {ω | (zd 1).walkPath w ω ∈ Q},
      B.indicator 1 (fun k => (zd 1).walkPath w ω (n + k)) ∂driverLaw =
      driverLaw ({ω | (fun k => (zd 1).walkPath w ω (n + k)) ∈ B} ∩ {ω | (zd 1).walkPath w ω ∈ Q}) := by
    have h1 : ∫⁻ ω in {ω | (zd 1).walkPath w ω ∈ Q},
        B.indicator 1 (fun k => (zd 1).walkPath w ω (n + k)) ∂driverLaw =
        ∫⁻ ω, {ω | (fun k => (zd 1).walkPath w ω (n + k)) ∈ B}.indicator 1 ω
          ∂(driverLaw.restrict {ω | (zd 1).walkPath w ω ∈ Q}) := rfl
    rw [h1, lintegral_indicator_one hYB, Measure.restrict_apply hYB]
  have hR : ∫⁻ ω in {ω | (zd 1).walkPath w ω ∈ Q},
      ∫⁻ ω', B.indicator 1 ((zd 1).walkPath ((zd 1).walkPath w ω n) ω') ∂driverLaw ∂driverLaw =
      driverLaw {ω' | (zd 1).walkPath v ω' ∈ B} * driverLaw {ω | (zd 1).walkPath w ω ∈ Q} := by
    rw [setLIntegral_congr_fun hSm (g := fun _ => driverLaw {ω' | (zd 1).walkPath v ω' ∈ B}) (fun ω hω => by
      show ∫⁻ ω', B.indicator 1 ((zd 1).walkPath ((zd 1).walkPath w ω n) ω') ∂driverLaw =
        driverLaw {ω' | (zd 1).walkPath v ω' ∈ B}
      rw [hv _ hω]
      exact lintegral_indicator_one (s := {ω' | (zd 1).walkPath v ω' ∈ B})
        (Digraph.measurable_walkPath (zd 1) v hB)), setLIntegral_const]
  rw [hL, hR] at h
  rw [mul_comm, ← h]
  congr 1
  ext ω
  exact and_comm

/-! ### The reflection principle -/

/-- The paths that are at `0` at time `j` for the first time. -/
def firstAt (j : ℕ) : Set (ℕ → Fin 1 → ℤ) := {p | p j = 0 ∧ ∀ i < j, p i ≠ 0}

theorem firstAt_prefix (j : ℕ) :
    ∀ p p' : ℕ → Fin 1 → ℤ, (∀ i ≤ j, p i = p' i) → p ∈ firstAt j → p' ∈ firstAt j :=
  fun p p' h hp => ⟨(h j le_rfl).symm.trans hp.1, fun i hi => by rw [← h i hi.le]; exact hp.2 i hi⟩

theorem hit_at (w : Fin 1 → ℤ) (j m : ℕ) (hj : j ≤ m) (G : Set ℤ) :
    driverLaw {ω | (zd 1).walkPath w ω ∈ firstAt j ∧ (zd 1).walkPath w ω m 0 ∈ G} =
      driverLaw {ω | (zd 1).walkPath w ω ∈ firstAt j} * driverLaw {ω' | (zd 1).walkPath 0 ω' (m - j) 0 ∈ G} := by
  have hf : Measurable fun p : ℕ → Fin 1 → ℤ => p (m - j) 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply (m - j))
  have hB : MeasurableSet {p : ℕ → Fin 1 → ℤ | p (m - j) 0 ∈ G} := hf (Set.to_countable G).measurableSet
  have h := markov_event w j (firstAt j) (firstAt_prefix j) 0 (fun p hp => hp.1) _ hB
  have e : j + (m - j) = m := by omega
  have hset : {ω | (zd 1).walkPath w ω ∈ firstAt j ∧ (zd 1).walkPath w ω m 0 ∈ G} =
      {ω | (zd 1).walkPath w ω ∈ firstAt j ∧
        (fun k => (zd 1).walkPath w ω (j + k)) ∈ {p : ℕ → Fin 1 → ℤ | p (m - j) 0 ∈ G}} := by
    ext ω
    show (_ ∧ _) ↔ (_ ∧ (zd 1).walkPath w ω (j + (m - j)) 0 ∈ G)
    rw [e]
  rw [hset]
  exact h

/-- Decomposition over the first hitting time of `0`. -/
theorem hit_and (w : Fin 1 → ℤ) (m : ℕ) (G : Set ℤ) :
    driverLaw {ω | (∃ j ≤ m, (zd 1).walkPath w ω j = 0) ∧ (zd 1).walkPath w ω m 0 ∈ G} =
      ∑ j ∈ Finset.range (m + 1), driverLaw {ω | (zd 1).walkPath w ω ∈ firstAt j} *
        driverLaw {ω' | (zd 1).walkPath 0 ω' (m - j) 0 ∈ G} := by
  classical
  have hU : {ω | (∃ j ≤ m, (zd 1).walkPath w ω j = 0) ∧ (zd 1).walkPath w ω m 0 ∈ G} =
      ⋃ j ∈ Finset.range (m + 1), {ω | (zd 1).walkPath w ω ∈ firstAt j ∧ (zd 1).walkPath w ω m 0 ∈ G} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨hex, hG⟩
      have hex' : ∃ j, (zd 1).walkPath w ω j = 0 := ⟨hex.choose, hex.choose_spec.2⟩
      refine ⟨Nat.find hex', ?_, ⟨Nat.find_spec hex', fun i hi => Nat.find_min hex' hi⟩, hG⟩
      obtain ⟨j, hj, hj0⟩ := hex
      exact Nat.lt_succ_of_le ((Nat.find_min' hex' hj0).trans hj)
    · rintro ⟨j, hj, hf, hG⟩
      exact ⟨⟨j, Nat.lt_succ_iff.1 hj, hf.1⟩, hG⟩
  have hm : ∀ j ∈ Finset.range (m + 1),
      MeasurableSet {ω | (zd 1).walkPath w ω ∈ firstAt j ∧ (zd 1).walkPath w ω m 0 ∈ G} := fun j _ =>
    (walkSM_driverSigma_le j _
      ((zd 1).walkSM_measurableSet_prefix w j (firstAt j) (firstAt_prefix j))).inter
      (measurable_coord w m (Set.to_countable G).measurableSet)
  have hd : Set.PairwiseDisjoint (↑(Finset.range (m + 1)))
      fun j => {ω | (zd 1).walkPath w ω ∈ firstAt j ∧ (zd 1).walkPath w ω m 0 ∈ G} := by
    intro j _ j' _ hjj'
    refine Set.disjoint_left.2 fun ω h h' => hjj' ?_
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · exact absurd h.1.1 (h'.1.2 j hlt)
    · exact heq
    · exact absurd h'.1.1 (h.1.2 j' hgt)
  rw [hU, measure_biUnion_finset hd hm]
  exact Finset.sum_congr rfl fun j hj => hit_at w j m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) G

/-- The law of the walk from `0` at a fixed time is symmetric. -/
theorem law_neg (k : ℕ) (G : Set ℤ) :
    driverLaw {ω | (zd 1).walkPath 0 ω k 0 ∈ G} =
      driverLaw {ω | (zd 1).walkPath 0 ω k 0 ∈ {z : ℤ | -z ∈ G}} := by
  rw [law_reflect 0 k G]
  congr 1
  ext ω
  show 2 * (0 : ℤ) - (zd 1).walkPath 0 ω k 0 ∈ G ↔ -(zd 1).walkPath 0 ω k 0 ∈ G
  rw [mul_zero, zero_sub]

/-- The reflection principle at the first hitting time of `0`: on the event that the walk has hit `0` by time `m`,
`X_m` and `-X_m` have the same law. -/
theorem reflection (w : Fin 1 → ℤ) (m : ℕ) (G : Set ℤ) :
    driverLaw {ω | (∃ j ≤ m, (zd 1).walkPath w ω j = 0) ∧ (zd 1).walkPath w ω m 0 ∈ G} =
      driverLaw {ω | (∃ j ≤ m, (zd 1).walkPath w ω j = 0) ∧ (zd 1).walkPath w ω m 0 ∈ {z : ℤ | -z ∈ G}} := by
  rw [hit_and, hit_and]
  exact Finset.sum_congr rfl fun j _ => by rw [law_neg (m - j) G]

theorem walk_step (w : Fin 1 → ℤ) (ω : ℕ → ℝ) (n : ℕ) :
    |(zd 1).walkPath w ω n 0 - (zd 1).walkPath w ω (n + 1) 0| = 1 := by
  have hadj : (zd 1).Adj ((zd 1).walkPath w ω n) ((zd 1).walkPath w ω (n + 1)) := by
    rw [BallExit.walkPath_succ_zd le_rfl]
    exact ⟨_, rfl⟩
  rw [zd_adj_iff, Fin.sum_univ_one] at hadj
  exact hadj

/-- A walk from the side `e x < 0` of `0` that is at `0` or on the other side at time `m` has hit `0` by time
`m`. -/
theorem hit_of_sign (e : ℤ) (he : e = 1 ∨ e = -1) (w : Fin 1 → ℤ) (hw : e * w 0 < 0) (ω : ℕ → ℝ) :
    ∀ m : ℕ, 0 ≤ e * (zd 1).walkPath w ω m 0 → ∃ j ≤ m, (zd 1).walkPath w ω j = 0
  | 0, h => absurd h (not_le.2 hw)
  | m + 1, h => by
    by_cases hm : 0 ≤ e * (zd 1).walkPath w ω m 0
    · obtain ⟨j, hj, hj0⟩ := hit_of_sign e he w hw ω m hm
      exact ⟨j, Nat.le_succ_of_le hj, hj0⟩
    · have hs := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 (walk_step w ω m)
      refine ⟨m + 1, le_rfl, (eq_const_iff _ 0).2 ?_⟩
      rcases he with rfl | rfl <;> omega

/-! ### The walk from `-e`, `e = ±1` -/

/-- For the walk from `-e`, `e = ±1`, the four events `e X_m ≥ 0`, `X_m = -e`, `X_m = -2e`, `e X_m < -2` are a partition
(part of the FILL for the reflection principle). -/
theorem measure_partition_walk_sign (e : ℤ) (he : e = 1 ∨ e = -1) (m : ℕ) :
    driverLaw {ω | 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0} +
      driverLaw {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -e} +
      driverLaw {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -2 * e} +
      driverLaw {ω | e * (zd 1).walkPath (fun _ => -e) ω m 0 < -2} = 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hX : Measurable fun ω => (zd 1).walkPath (fun _ => -e) ω m 0 := measurable_coord _ m
  have hLw : MeasurableSet {ω | e * (zd 1).walkPath (fun _ => -e) ω m 0 < -2} :=
    hX (Set.to_countable {z : ℤ | e * z < -2}).measurableSet
  have hE1 : MeasurableSet {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -e} :=
    Digraph.measurable_walkPath_apply (zd 1) _ m (measurableSet_singleton _)
  have hE2 : MeasurableSet {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -2 * e} :=
    Digraph.measurable_walkPath_apply (zd 1) _ m (measurableSet_singleton _)
  have hd1 : Disjoint {ω | 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0}
      {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -e} :=
    Set.disjoint_left.2 fun ω h h' => by
      have h0 : 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0 := h
      have h1' : (zd 1).walkPath (fun _ => -e) ω m 0 = -e := (eq_const_iff _ _).1 h'
      rcases he with rfl | rfl <;> omega
  have hd2 : Disjoint ({ω | 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0} ∪
      {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -e})
      {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -2 * e} :=
    Set.disjoint_left.2 fun ω h h' => by
      have h2' : (zd 1).walkPath (fun _ => -e) ω m 0 = -2 * e := (eq_const_iff _ _).1 h'
      rcases h with h | h
      · have h0 : 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0 := h
        rcases he with rfl | rfl <;> omega
      · have h1' : (zd 1).walkPath (fun _ => -e) ω m 0 = -e := (eq_const_iff _ _).1 h
        rcases he with rfl | rfl <;> omega
  have hd3 : Disjoint ({ω | 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0} ∪
      {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -e} ∪
      {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -2 * e})
      {ω | e * (zd 1).walkPath (fun _ => -e) ω m 0 < -2} :=
    Set.disjoint_left.2 fun ω h h' => by
      have h3' : e * (zd 1).walkPath (fun _ => -e) ω m 0 < -2 := h'
      rcases h with (h | h) | h
      · have h0 : 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0 := h
        omega
      · have h1' : (zd 1).walkPath (fun _ => -e) ω m 0 = -e := (eq_const_iff _ _).1 h
        rcases he with rfl | rfl <;> omega
      · have h2' : (zd 1).walkPath (fun _ => -e) ω m 0 = -2 * e := (eq_const_iff _ _).1 h
        rcases he with rfl | rfl <;> omega
  have hU : {ω | 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0} ∪
      {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -e} ∪
      {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -2 * e} ∪
      {ω | e * (zd 1).walkPath (fun _ => -e) ω m 0 < -2} = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    rw [eq_const_iff, eq_const_iff]
    rcases he with rfl | rfl <;> omega
  rw [← measure_union hd1 hE1, ← measure_union hd2 hE2, ← measure_union hd3 hLw, hU, measure_univ]

/-- `P_{-e}{τ_0 > m} = P_{-e}{X_m = -e} + P_{-e}{X_m = -2e} = q_m(0) + q_m(-e)` (the FILL for the reflection principle):
`P{τ ≤ m} = P{e X_m ≥ 0} + P{e X_m > 0}` by `reflection`, `P{e X_m > 0} = P{e X_m < -2}` by symmetry about `-e`, and the
partition `measure_partition_walk_sign`. -/
theorem noHit_eq (e : ℤ) (he : e = 1 ∨ e = -1) (m : ℕ) :
    driverLaw {ω | ∀ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j ≠ 0} =
      ENNReal.ofReal (Polya.q m 0) + ENNReal.ofReal (Polya.q m (-e)) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hw : e * (fun _ : Fin 1 => -e) 0 < 0 := by
    show e * -e < 0
    rcases he with rfl | rfl <;> norm_num
  have hX : Measurable fun ω => (zd 1).walkPath (fun _ => -e) ω m 0 := measurable_coord _ m
  have hPn : MeasurableSet {ω | 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0} :=
    hX (Set.to_countable {z : ℤ | 0 ≤ e * z}).measurableSet
  have hHm : MeasurableSet {ω | ∃ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j = 0} := by
    have e' : {ω | ∃ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j = 0} =
        ⋃ j ∈ Finset.range (m + 1), {ω | (zd 1).walkPath (fun _ => -e) ω j = 0} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, Nat.lt_succ_iff]
    rw [e']
    exact Finset.measurableSet_biUnion _ fun j _ =>
      Digraph.measurable_walkPath_apply (zd 1) _ j (measurableSet_singleton 0)
  -- `P{τ ≤ m} = P{e X_m ≥ 0} + P{e X_m > 0}` by the reflection principle
  have h1 : driverLaw {ω | ∃ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j = 0} =
      driverLaw {ω | 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0} +
        driverLaw {ω | (zd 1).walkPath (fun _ => -e) ω m 0 ∈ {z : ℤ | 0 < e * z}} := by
    rw [← measure_inter_add_sdiff {ω | ∃ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j = 0} hPn]
    congr 1
    · congr 1
      ext ω
      exact ⟨fun h => h.2, fun h => ⟨hit_of_sign e he _ hw ω m h, h⟩⟩
    · have e1 : ({ω | ∃ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j = 0} \
          {ω | 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0}) =
          {ω | (∃ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j = 0) ∧
            (zd 1).walkPath (fun _ => -e) ω m 0 ∈ {z : ℤ | e * z < 0}} := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_setOf_eq, not_le]
      rw [e1, reflection _ m {z : ℤ | e * z < 0}]
      congr 1
      ext ω
      have hiff : e * -(zd 1).walkPath (fun _ => -e) ω m 0 < 0 ↔ 0 < e * (zd 1).walkPath (fun _ => -e) ω m 0 := by
        rw [mul_neg, neg_lt_zero]
      exact ⟨fun h => hiff.1 h.2, fun h => ⟨hit_of_sign e he _ hw ω m (le_of_lt h), hiff.2 h⟩⟩
  -- symmetry about `-e`
  have h2 : driverLaw {ω | (zd 1).walkPath (fun _ => -e) ω m 0 ∈ {z : ℤ | 0 < e * z}} =
      driverLaw {ω | e * (zd 1).walkPath (fun _ => -e) ω m 0 < -2} := by
    rw [law_reflect _ m {z : ℤ | 0 < e * z}]
    congr 1
    ext ω
    show 0 < e * (2 * -e - (zd 1).walkPath (fun _ => -e) ω m 0) ↔ e * (zd 1).walkPath (fun _ => -e) ω m 0 < -2
    rcases he with rfl | rfl <;> omega
  have hE1v : driverLaw {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -e} = ENNReal.ofReal (Polya.q m 0) := by
    rw [walk_point, sub_self]
  have hE2v : driverLaw {ω | (zd 1).walkPath (fun _ => -e) ω m = fun _ => -2 * e} =
      ENNReal.ofReal (Polya.q m (-e)) := by
    rw [walk_point]
    have e2 : (fun _ : Fin 1 => -2 * e) 0 - (fun _ : Fin 1 => -e) 0 = -e := by
      show -2 * e - -e = -e
      ring
    rw [e2]
  -- the four events `e X_m ≥ 0`, `X_m = -e`, `X_m = -2e`, `e X_m < -2` are a partition
  have h3 := measure_partition_walk_sign e he m
  have h4 : driverLaw {ω | ∃ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j = 0} +
      driverLaw {ω | ∀ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j ≠ 0} = 1 := by
    have e' : {ω | ∀ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j ≠ 0} =
        {ω | ∃ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j = 0}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_exists, not_and, ne_eq]
    rw [e', measure_add_measure_compl hHm, measure_univ]
  rw [h1, h2] at h4
  rw [hE1v, hE2v] at h3
  have h5 : (driverLaw {ω | 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0} +
      driverLaw {ω | e * (zd 1).walkPath (fun _ => -e) ω m 0 < -2}) +
      driverLaw {ω | ∀ j ≤ m, (zd 1).walkPath (fun _ => -e) ω j ≠ 0} =
      (driverLaw {ω | 0 ≤ e * (zd 1).walkPath (fun _ => -e) ω m 0} +
      driverLaw {ω | e * (zd 1).walkPath (fun _ => -e) ω m 0 < -2}) +
      (ENNReal.ofReal (Polya.q m 0) + ENNReal.ofReal (Polya.q m (-e))) := by
    rw [h4, ← h3]
    ring
  exact (ENNReal.add_right_inj (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).1 h5

/-! ### The first return time of the walk from `0` -/

/-- A first step to `-e`, then no visit of `0` during `m` steps. -/
theorem firstStep (e : ℤ) (he : e = 1 ∨ e = -1) (m : ℕ) :
    driverLaw {ω | (zd 1).walkPath 0 ω ∈ {p : ℕ → Fin 1 → ℤ | p 1 = fun _ => -e} ∧
      (fun k => (zd 1).walkPath 0 ω (1 + k)) ∈ {p : ℕ → Fin 1 → ℤ | ∀ j ≤ m, p j ≠ 0}} =
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (Polya.q m 0) + ENNReal.ofReal (Polya.q m (-e))) := by
  have hB : MeasurableSet {p : ℕ → Fin 1 → ℤ | ∀ j ≤ m, p j ≠ 0} := by
    have e' : {p : ℕ → Fin 1 → ℤ | ∀ j ≤ m, p j ≠ 0} = ⋂ j ∈ Finset.range (m + 1), {p | p j ≠ 0} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    rw [e']
    exact Finset.measurableSet_biInter _ fun j _ =>
      (show MeasurableSet ((fun p : ℕ → Fin 1 → ℤ => p j) ⁻¹' {(0 : Fin 1 → ℤ)}) from
        measurable_pi_apply j (measurableSet_singleton 0)).compl
  have h := markov_event 0 1 {p | p 1 = fun _ => -e} (fun p p' h hp => (h 1 le_rfl).symm.trans hp) (fun _ => -e)
    (fun p hp => hp) _ hB
  have hq : Polya.q 1 (-e) = 1 / 2 := by
    show (Polya.q 0 (-e - 1) + Polya.q 0 (-e + 1)) / 2 = 1 / 2
    rcases he with rfl | rfl <;> norm_num [Polya.q]
  have h1 : driverLaw {ω | (zd 1).walkPath 0 ω ∈ {p : ℕ → Fin 1 → ℤ | p 1 = fun _ => -e}} =
      ENNReal.ofReal (1 / 2) := by
    have h2 := walk_point 1 0 (fun _ => -e)
    rw [show (fun _ : Fin 1 => -e) 0 - (0 : Fin 1 → ℤ) 0 = -e from sub_zero _, hq] at h2
    exact h2
  rw [h1] at h
  exact h.trans (congrArg (fun t => ENNReal.ofReal (1 / 2) * t) (noHit_eq e he m))

/-- `P_0{S > m + 1} = q_m(0) + q_{m+1}(0)`: the first step is to `-1` or to `1`. -/
theorem noReturn_succ_eq (m : ℕ) :
    driverLaw {ω | ∀ j, 1 ≤ j → j ≤ m + 1 → (zd 1).walkPath 0 ω j ≠ 0} =
      ENNReal.ofReal (Polya.q m 0) + ENNReal.ofReal (Polya.q (m + 1) 0) := by
  have hset : {ω | ∀ j, 1 ≤ j → j ≤ m + 1 → (zd 1).walkPath 0 ω j ≠ 0} =
      {ω | (zd 1).walkPath 0 ω ∈ {p : ℕ → Fin 1 → ℤ | p 1 = fun _ => -(1 : ℤ)} ∧
        (fun k => (zd 1).walkPath 0 ω (1 + k)) ∈ {p : ℕ → Fin 1 → ℤ | ∀ j ≤ m, p j ≠ 0}} ∪
      {ω | (zd 1).walkPath 0 ω ∈ {p : ℕ → Fin 1 → ℤ | p 1 = fun _ => -(-1 : ℤ)} ∧
        (fun k => (zd 1).walkPath 0 ω (1 + k)) ∈ {p : ℕ → Fin 1 → ℤ | ∀ j ≤ m, p j ≠ 0}} := by
    ext ω
    constructor
    · intro hω
      have htail : ∀ j ≤ m, (zd 1).walkPath 0 ω (1 + j) ≠ 0 := fun j hj => hω (1 + j) (by omega) (by omega)
      have hs1 : |(0 : ℤ) - (zd 1).walkPath 0 ω 1 0| = 1 := walk_step 0 ω 0
      have hs := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 hs1
      rcases hs with hs | hs
      · exact Or.inl ⟨(eq_const_iff _ _).2 (by omega), htail⟩
      · exact Or.inr ⟨(eq_const_iff _ _).2 (by omega), htail⟩
    · rintro (hω | hω) j hj1 hjm
      · have h3 : (zd 1).walkPath 0 ω (1 + (j - 1)) ≠ 0 := hω.2 (j - 1) (by omega)
        have e : 1 + (j - 1) = j := by omega
        rw [e] at h3
        exact h3
      · have h3 : (zd 1).walkPath 0 ω (1 + (j - 1)) ≠ 0 := hω.2 (j - 1) (by omega)
        have e : 1 + (j - 1) = j := by omega
        rw [e] at h3
        exact h3
  have hd : Disjoint
      {ω | (zd 1).walkPath 0 ω ∈ {p : ℕ → Fin 1 → ℤ | p 1 = fun _ => -(1 : ℤ)} ∧
        (fun k => (zd 1).walkPath 0 ω (1 + k)) ∈ {p : ℕ → Fin 1 → ℤ | ∀ j ≤ m, p j ≠ 0}}
      {ω | (zd 1).walkPath 0 ω ∈ {p : ℕ → Fin 1 → ℤ | p 1 = fun _ => -(-1 : ℤ)} ∧
        (fun k => (zd 1).walkPath 0 ω (1 + k)) ∈ {p : ℕ → Fin 1 → ℤ | ∀ j ≤ m, p j ≠ 0}} :=
    Set.disjoint_left.2 fun ω h h' => by
      have h1 : (zd 1).walkPath 0 ω 1 0 = -(1 : ℤ) := (eq_const_iff _ _).1 h.1
      have h2 : (zd 1).walkPath 0 ω 1 0 = -(-1 : ℤ) := (eq_const_iff _ _).1 h'.1
      omega
  have hm2 : MeasurableSet
      {ω | (zd 1).walkPath 0 ω ∈ {p : ℕ → Fin 1 → ℤ | p 1 = fun _ => -(-1 : ℤ)} ∧
        (fun k => (zd 1).walkPath 0 ω (1 + k)) ∈ {p : ℕ → Fin 1 → ℤ | ∀ j ≤ m, p j ≠ 0}} := by
    have e' : {ω | (zd 1).walkPath 0 ω ∈ {p : ℕ → Fin 1 → ℤ | p 1 = fun _ => -(-1 : ℤ)} ∧
        (fun k => (zd 1).walkPath 0 ω (1 + k)) ∈ {p : ℕ → Fin 1 → ℤ | ∀ j ≤ m, p j ≠ 0}} =
        {ω | (zd 1).walkPath 0 ω 1 = fun _ => -(-1 : ℤ)} ∩
          ⋂ j ∈ Finset.range (m + 1), {ω | (zd 1).walkPath 0 ω (1 + j) ≠ 0} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    rw [e']
    exact (Digraph.measurable_walkPath_apply (zd 1) 0 1 (measurableSet_singleton _)).inter
      (Finset.measurableSet_biInter _ fun j _ =>
        (Digraph.measurable_walkPath_apply (zd 1) 0 (1 + j) (measurableSet_singleton 0)).compl)
  have h0 := Polya.q_nonneg m 0
  have hp := Polya.q_nonneg m (-(1 : ℤ))
  have hn := Polya.q_nonneg m (-(-1 : ℤ))
  rw [hset, measure_union hd hm2, firstStep 1 (Or.inl rfl) m, firstStep (-1) (Or.inr rfl) m,
    ← ENNReal.ofReal_add h0 hp, ← ENNReal.ofReal_add h0 hn, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (add_nonneg h0 hp)) (mul_nonneg (by norm_num) (add_nonneg h0 hn)),
    ← ENNReal.ofReal_add h0 (Polya.q_nonneg (m + 1) 0)]
  congr 1
  rw [Polya.q_succ, show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
    show -(-1 : ℤ) = 1 by norm_num]
  ring

/-- The walk is at a site of the parity of the time: `q_m(y) = 0` when `m + y` is odd. -/
theorem q_odd : ∀ (m : ℕ) (y : ℤ), ((m : ℤ) + y) % 2 = 1 → Polya.q m y = 0
  | 0, y, h => by
    show (if y = 0 then (1 : ℝ) else 0) = 0
    rw [if_neg (by
      intro hy
      rw [hy] at h
      norm_num at h)]
  | m + 1, y, h => by
    have h' : ((m : ℤ) + 1 + y) % 2 = 1 := by
      push_cast at h
      exact h
    rw [Polya.q_succ, q_odd m (y - 1) (by omega), q_odd m (y + 1) (by omega)]
    norm_num

/-- "By the reflection principle `P{S > 2n} = P{X_{2n} = 0}`" (`n ≥ 1`). -/
theorem reflection_return (n : ℕ) (hn : 1 ≤ n) :
    driverLaw {ω | ∀ j, 1 ≤ j → j ≤ 2 * n → (zd 1).walkPath 0 ω j ≠ 0} =
      driverLaw {ω | (zd 1).walkPath 0 ω (2 * n) = 0} := by
  have hpar : (((2 * n - 1 : ℕ) : ℤ) + 0) % 2 = 1 := by omega
  have e : 2 * n = 2 * n - 1 + 1 := by omega
  rw [walk_point, sub_self, e, noReturn_succ_eq, q_odd (2 * n - 1) 0 hpar, ENNReal.ofReal_zero, zero_add]

/-- The tail of the first return time, from `P{S > 2n} = P{X_{2n} = 0}` and Stirling's formula
(`Polya.q_two_mul_ge`): `P_0{S > k} ≥ B / (2 √(k + 1))`. -/
theorem noReturn_ge : ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ,
    ENNReal.ofReal (B / (2 * Real.sqrt ((k : ℝ) + 1))) ≤
      driverLaw {ω | ∀ j, 1 ≤ j → j ≤ k → (zd 1).walkPath 0 ω j ≠ 0} := by
  obtain ⟨B, hB, hb⟩ := Polya.q_two_mul_ge
  refine ⟨B, hB, fun k => ?_⟩
  have hk : k ≤ 2 * (k / 2 + 1) := by omega
  have hmono : driverLaw {ω | ∀ j, 1 ≤ j → j ≤ 2 * (k / 2 + 1) → (zd 1).walkPath 0 ω j ≠ 0} ≤
      driverLaw {ω | ∀ j, 1 ≤ j → j ≤ k → (zd 1).walkPath 0 ω j ≠ 0} :=
    measure_mono fun ω hω j h1 h2 => hω j h1 (h2.trans hk)
  refine le_trans ?_ hmono
  rw [reflection_return (k / 2 + 1) (by omega), walk_point, sub_self]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hb (k / 2 + 1)))
  have hs : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hs2 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hs1 : 0 < Real.sqrt (((k / 2 + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hk2 : ((k / 2 + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : k / 2 + 1 ≤ k + 1)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hle : Real.sqrt (((k / 2 + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  exact div_le_div_of_nonneg_left hB.le hs1 hle

end LaplacianGrowth.ExercisesStopping
