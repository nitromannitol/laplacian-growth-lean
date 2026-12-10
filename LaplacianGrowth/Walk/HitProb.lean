import LaplacianGrowth.Walk.FirstStep

/-!
# The probability of stopping in `Y` (used in `p.hp`)

`chapter-rotor-basic.tex`, lines 198-220: `h(v)`, the probability that simple random walk from `v` stopped on hitting `Z`
stops in `Y`, equals `1` on `Y`, `0` on `Z ∖ Y`, and is harmonic off `Z`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} (G : Digraph V)

theorem hitProbIn_eq_one (Z Y : Set V) (_hY : Y ⊆ Z) (v : V) (hv : v ∈ Y) : G.hitProbIn Z Y v = 1 := by
  have hall : {ω : ℕ → ℝ | ∃ n, G.walkPath v ω n ∈ Y ∧ ∀ k < n, G.walkPath v ω k ∉ Z} = Set.univ :=
    Set.eq_univ_of_forall fun ω => ⟨0, hv, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  unfold Digraph.hitProbIn
  rw [hall, measure_univ, ENNReal.toReal_one]

theorem hitProbIn_eq_zero (Z Y : Set V) (v : V) (hvZ : v ∈ Z) (hvY : v ∉ Y) : G.hitProbIn Z Y v = 0 := by
  have hempty : {ω : ℕ → ℝ | ∃ n, G.walkPath v ω n ∈ Y ∧ ∀ k < n, G.walkPath v ω k ∉ Z} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨n, hn, hk⟩ => ?_
    cases n with
    | zero => exact hvY hn
    | succ m => exact hk 0 (Nat.succ_pos m) hvZ
  unfold Digraph.hitProbIn
  rw [hempty, measure_empty, ENNReal.toReal_zero]

/-- Prepending a vertex `v ∉ Z` to a path does not change whether the path stops in `Y` (shift the index by one). -/
theorem hitP_seqCons_iff (Z Y : Set V) (hY : Y ⊆ Z) (v : V) (hv : v ∉ Z) (p : ℕ → V) :
    (∃ n, seqCons v p n ∈ Y ∧ ∀ k < n, seqCons v p k ∉ Z) ↔ (∃ n, p n ∈ Y ∧ ∀ k < n, p k ∉ Z) := by
  constructor
  · rintro ⟨n, hn, hk⟩
    cases n with
    | zero => exact absurd (hY hn) hv
    | succ m => exact ⟨m, hn, fun j hj => hk (j + 1) (Nat.succ_lt_succ hj)⟩
  · rintro ⟨n, hn, hk⟩
    refine ⟨n + 1, hn, fun k hk' => ?_⟩
    cases k with
    | zero => exact hv
    | succ j => exact hk j (Nat.lt_of_succ_lt_succ hk')

/-- The event of stopping in a measurable `Y`, avoiding a measurable `Z` before, for paths `F ω` whose coordinates are
measurable, is measurable. -/
theorem hitP_measurableSet_of_measurableSet [MeasurableSpace V] (Z Y : Set V) (hYm : MeasurableSet Y)
    (hZm : MeasurableSet Z) {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ℕ → V) (hF : ∀ n, Measurable fun ω => F ω n) :
    MeasurableSet {ω | ∃ n, F ω n ∈ Y ∧ ∀ k < n, F ω k ∉ Z} := by
  have hY : ∀ n, MeasurableSet {ω | F ω n ∈ Y} := fun n => hF n hYm
  have hZ : ∀ n, MeasurableSet {ω | F ω n ∉ Z} := fun n => hF n hZm.compl
  have hset : {ω | ∃ n, F ω n ∈ Y ∧ ∀ k < n, F ω k ∉ Z} =
      ⋃ n, ({ω | F ω n ∈ Y} ∩ ⋂ k, ⋂ (_ : k < n), {ω | F ω k ∉ Z}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
  rw [hset]
  exact MeasurableSet.iUnion fun n =>
    (hY n).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hZ k)

/-- The event of stopping in `Y`, for paths `F ω` whose coordinates are measurable, is measurable. -/
theorem hitP_measurableSet [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] (Z Y : Set V)
    {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ℕ → V) (hF : ∀ n, Measurable fun ω => F ω n) :
    MeasurableSet {ω | ∃ n, F ω n ∈ Y ∧ ∀ k < n, F ω k ∉ Z} :=
  hitP_measurableSet_of_measurableSet Z Y (Set.to_countable Y).measurableSet
    (Set.to_countable Z).measurableSet F hF

/-- Book eq. `sum-of-harmonic-is-zero`: `h` is harmonic off `Z` (first-step decomposition). -/
theorem hitProbIn_harmonic (Z Y : Set V) (hY : Y ⊆ Z) (v : V) (hv : v ∉ Z) (hdeg : 0 < G.deg v) :
    ∑ i : Fin (G.deg v), (G.hitProbIn Z Y v - G.hitProbIn Z Y (G.head v i)) = 0 := by
  letI : MeasurableSpace V := ⊤
  have hPm : ∀ y, MeasurableSet {ω : ℕ → ℝ |
      ∃ n, seqCons v (G.walkPath y ω) n ∈ Y ∧ ∀ k < n, seqCons v (G.walkPath y ω) k ∉ Z} := fun y =>
    hitP_measurableSet_of_measurableSet Z Y MeasurableSpace.measurableSet_top
      MeasurableSpace.measurableSet_top (fun ω => seqCons v (G.walkPath y ω)) fun n => by
      cases n with
      | zero => exact measurable_const
      | succ k => exact measurable_walkPath_apply G y k
  -- the event from `head v i` after a first step from `v` is the same event as from `head v i` itself
  have hcons : ∀ y, driverLaw {ω : ℕ → ℝ |
      ∃ n, seqCons v (G.walkPath y ω) n ∈ Y ∧ ∀ k < n, seqCons v (G.walkPath y ω) k ∉ Z} =
      driverLaw {ω : ℕ → ℝ | ∃ n, G.walkPath y ω n ∈ Y ∧ ∀ k < n, G.walkPath y ω k ∉ Z} := fun y =>
    congrArg driverLaw (Set.ext fun ω => hitP_seqCons_iff Z Y hY v hv (G.walkPath y ω))
  have hsplit := G.driverLaw_walkPath_firstStep v hdeg (fun p => ∃ n, p n ∈ Y ∧ ∀ k < n, p k ∉ Z) hPm
  simp only [hcons] at hsplit
  have hdegR : (G.deg v : ℝ) ≠ 0 := by exact_mod_cast hdeg.ne'
  -- harmonicity of `hitProbIn`, as a real identity
  have hreal : G.hitProbIn Z Y v =
      ∑ i : Fin (G.deg v), (G.deg v : ℝ)⁻¹ * G.hitProbIn Z Y (G.head v i) := by
    unfold Digraph.hitProbIn
    rw [hsplit, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · intro i _
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast hdeg.ne')) (measure_ne_top _ _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hreal,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← mul_assoc, mul_inv_cancel₀ hdegR, one_mul, sub_self]

end LaplacianGrowth.Digraph
