import LaplacianGrowth.Divisible.NestProcTimes
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Poisson clocks (`E.poisson2`): the sum of the masses of the rings of one clock up to a time

`chapter-divisible-sandpile.tex` at pin 65beea4, lines 472-478 and 498-499. For one clock with ring times
`s_0 < s_1 < ⋯` (positive, and "each clock rings only finitely often in a bounded interval", line 498) and masses
`a_j`, the function `t ↦ ∑_j a_j 1{s_j ≤ t}` of the display of lines 473-476 is a finite sum, constant between the
rings; its left limit at `τ` is `∑_j a_j 1{s_j < τ}`. All of it is FILL for "so conditions (i) and (ii) of
Definition `d.toppling` hold" (lines 498-499).
-/

namespace LaplacianGrowth.PoissonClocks

open Filter Topology Set
open scoped NNReal

/-- The ring times of a clock: increasing, positive, and only finitely many in a bounded interval (`E.poisson2`, 65beea4 lines
164-166 and 497). -/
structure IsRingTimes (s : ℕ → ℝ) : Prop where
  strictMono : StrictMono s
  pos : ∀ j, 0 < s j
  unbounded : ∀ t : ℝ, ∃ K, t < s K

variable {s : ℕ → ℝ}

lemma IsRingTimes.exists_le_iff (hs : IsRingTimes s) (t : ℝ) : ∃ n, ∀ j, s j ≤ t ↔ j < n := by
  classical
  refine ⟨Nat.find (hs.unbounded t), fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hj
    have h1 := Nat.find_spec (hs.unbounded t)
    have h2 := hs.strictMono.monotone (not_lt.1 hj)
    linarith
  · exact not_lt.1 (Nat.find_min (hs.unbounded t) h)

lemma IsRingTimes.exists_lt_iff (hs : IsRingTimes s) (t : ℝ) : ∃ n, ∀ j, s j < t ↔ j < n := by
  classical
  have hex : ∃ K, t ≤ s K := (hs.unbounded t).imp fun K h => h.le
  refine ⟨Nat.find hex, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hj
    have h1 := Nat.find_spec hex
    have h2 := hs.strictMono.monotone (not_lt.1 hj)
    linarith
  · exact not_le.1 (Nat.find_min hex h)

lemma tsum_ite_eq_sum_range {P : ℕ → Prop} [DecidablePred P] (a : ℕ → ℝ) {n : ℕ} (h : ∀ j, P j → j < n) :
    ∑' j, (if P j then a j else 0) = ∑ j ∈ Finset.range n, if P j then a j else 0 :=
  tsum_eq_sum fun j hj => if_neg fun hP => hj (Finset.mem_range.2 (h j hP))

/-- The sum of the masses `a_j` of the rings up to the time `t` (the sum of the display of `E.poisson2`, 65beea4 lines 473-476). -/
noncomputable def ringSum (s : ℕ → ℝ) (a : ℕ → ℝ) (t : ℝ≥0) : ℝ := ∑' j, if s j ≤ t then a j else 0

/-- The sum of the masses `a_j` of the rings before the time `τ`. -/
noncomputable def ringSumBefore (s : ℕ → ℝ) (a : ℕ → ℝ) (τ : ℝ) : ℝ := ∑' j, if s j < τ then a j else 0

lemma ringSum_eq_of_iff (a : ℕ → ℝ) {t : ℝ≥0} {n : ℕ} (h : ∀ j, s j ≤ t ↔ j < n) :
    ringSum s a t = ∑ j ∈ Finset.range n, a j := by
  rw [ringSum, tsum_ite_eq_sum_range a fun j hj => (h j).1 hj]
  exact Finset.sum_congr rfl fun j hj => if_pos ((h j).2 (Finset.mem_range.1 hj))

lemma ringSumBefore_eq_of_iff (a : ℕ → ℝ) {τ : ℝ} {n : ℕ} (h : ∀ j, s j < τ ↔ j < n) :
    ringSumBefore s a τ = ∑ j ∈ Finset.range n, a j := by
  rw [ringSumBefore, tsum_ite_eq_sum_range a fun j hj => (h j).1 hj]
  exact Finset.sum_congr rfl fun j hj => if_pos ((h j).2 (Finset.mem_range.1 hj))

/-- FILL: the sum is constant on a right neighbourhood of every time. -/
theorem ringSum_eventually_right (hs : IsRingTimes s) (a : ℕ → ℝ) (t : ℝ≥0) :
    ∀ᶠ u in 𝓝[≥] t, ringSum s a u = ringSum s a t := by
  obtain ⟨n, hn⟩ := hs.exists_le_iff t
  have hlt : (t : ℝ) < s n := not_le.1 fun h => lt_irrefl n ((hn n).1 h)
  filter_upwards [Ico_mem_nhdsGE (Real.lt_toNNReal_iff_coe_lt.2 hlt)] with u hu
  have hu2 : (u : ℝ) < s n := Real.lt_toNNReal_iff_coe_lt.1 hu.2
  rw [ringSum_eq_of_iff a hn, ringSum_eq_of_iff a (n := n) fun j => ⟨fun h => ?_, fun h => ?_⟩]
  · by_contra hj
    have := hs.strictMono.monotone (not_lt.1 hj)
    linarith
  · exact ((hn j).2 h).trans (NNReal.coe_le_coe.2 hu.1)

/-- FILL: the left limit at a time `τ > 0` is the sum over the rings before `τ`. -/
theorem ringSum_tendsto_left (hs : IsRingTimes s) (a : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (ringSum s a) (𝓝[<] (Real.toNNReal τ)) (𝓝 (ringSumBefore s a τ)) := by
  obtain ⟨n, hn⟩ := hs.exists_lt_iff τ
  have hτn : τ ≤ s n := not_lt.1 fun h => lt_irrefl n ((hn n).1 h)
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝[<] (Real.toNNReal τ), ∀ j, j < n → s j ≤ (u : ℝ) := by
    cases n with
    | zero => exact Eventually.of_forall fun u j hj => absurd hj (Nat.not_lt_zero j)
    | succ m =>
      have hm : s m < τ := (hn m).2 (Nat.lt_succ_self m)
      filter_upwards [Ioo_mem_nhdsLT ((Real.toNNReal_lt_toNNReal_iff hτ).2 hm)] with u hu j hj
      have h1 : s m < u := (Real.toNNReal_lt_iff_lt_coe (hs.pos m).le).1 hu.1
      exact (hs.strictMono.monotone (Nat.lt_succ_iff.1 hj)).trans h1.le
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with u hu hu'
  have hu2 : (u : ℝ) < τ := Real.lt_toNNReal_iff_coe_lt.1 hu'
  show ringSumBefore s a τ = ringSum s a u
  rw [ringSumBefore_eq_of_iff a hn, ringSum_eq_of_iff a (n := n) fun j => ⟨fun h => ?_, fun h => hu j h⟩]
  by_contra hj
  have := hs.strictMono.monotone (not_lt.1 hj)
  linarith

/-- FILL: the sum is continuous at a time that is not a ring time. -/
theorem ringSum_continuousAt (hs : IsRingTimes s) (a : ℕ → ℝ) {t : ℝ≥0} (ht : ∀ j, (t : ℝ) ≠ s j) :
    ContinuousAt (ringSum s a) t := by
  obtain ⟨n, hn⟩ := hs.exists_le_iff t
  have hlt : (t : ℝ) < s n := not_le.1 fun h => lt_irrefl n ((hn n).1 h)
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝 t, ∀ j, j < n → s j ≤ (u : ℝ) := by
    cases n with
    | zero => exact Eventually.of_forall fun u j hj => absurd hj (Nat.not_lt_zero j)
    | succ m =>
      have hm : s m < t := lt_of_le_of_ne ((hn m).2 (Nat.lt_succ_self m)) (ht m).symm
      filter_upwards [Ioi_mem_nhds ((Real.toNNReal_lt_iff_lt_coe (hs.pos m).le).2 hm)] with u hu j hj
      exact (hs.strictMono.monotone (Nat.lt_succ_iff.1 hj)).trans
        ((Real.toNNReal_lt_iff_lt_coe (hs.pos m).le).1 hu).le
  have hev2 : ∀ᶠ u : ℝ≥0 in 𝓝 t, (u : ℝ) < s n := by
    filter_upwards [Iio_mem_nhds (Real.lt_toNNReal_iff_coe_lt.2 hlt)] with u hu
    exact Real.lt_toNNReal_iff_coe_lt.1 hu
  refine (continuousAt_const (y := ringSum s a t)).congr ?_
  filter_upwards [hev, hev2] with u h1 h2
  show ringSum s a t = ringSum s a u
  rw [ringSum_eq_of_iff a hn, ringSum_eq_of_iff a (n := n) fun j => ⟨fun h => ?_, fun h => h1 j h⟩]
  by_contra hj
  have := hs.strictMono.monotone (not_lt.1 hj)
  linarith

/-- FILL (condition (i) of `d.toppling`, 65beea4 lines 498-499): the sum is nondecreasing in the time, for
nonnegative masses. -/
theorem ringSum_mono (hs : IsRingTimes s) {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) : Monotone (ringSum s a) := by
  intro t t' htt'
  obtain ⟨n, hn⟩ := hs.exists_le_iff t
  obtain ⟨n', hn'⟩ := hs.exists_le_iff t'
  rw [ringSum_eq_of_iff a hn, ringSum_eq_of_iff a hn']
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2
    ((hn' j).1 (((hn j).2 (Finset.mem_range.1 hj)).trans (NNReal.coe_le_coe.2 htt')))) fun j _ _ => ha j

/-- FILL: the sum is nonnegative, for nonnegative masses. -/
theorem ringSum_nonneg (hs : IsRingTimes s) {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (t : ℝ≥0) : 0 ≤ ringSum s a t := by
  obtain ⟨n, hn⟩ := hs.exists_le_iff t
  rw [ringSum_eq_of_iff a hn]
  exact Finset.sum_nonneg fun j _ => ha j

/-- FILL: the sum is `0` at the time `0` (ring times are positive). -/
theorem ringSum_zero (hs : IsRingTimes s) (a : ℕ → ℝ) : ringSum s a 0 = 0 := by
  have h : ∀ j, (if s j ≤ ((0 : ℝ≥0) : ℝ) then a j else 0) = 0 := fun j =>
    if_neg (by rw [NNReal.coe_zero]; exact not_le.2 (hs.pos j))
  simp only [ringSum, h, tsum_zero]

/-- FILL (`E.poisson2`, 65beea4 lines 499-502): the sum is measurable in the time and a parameter, if the masses are measurable
in the parameter. -/
theorem measurable_ringSum {α : Type*} [MeasurableSpace α] (hs : IsRingTimes s) (a : ℕ → α → ℝ)
    (ha : ∀ j, Measurable (a j)) : Measurable fun p : ℝ≥0 × α => ringSum s (fun j => a j p.2) p.1 := by
  have hF : ∀ n : ℕ, Measurable fun p : ℝ≥0 × α =>
      ∑ j ∈ Finset.range n, if s j ≤ (p.1 : ℝ) then a j p.2 else 0 := fun n =>
    Finset.measurable_sum _ fun j _ => Measurable.ite
      (measurableSet_le measurable_const (measurable_coe_nnreal_real.comp measurable_fst))
      ((ha j).comp measurable_snd) measurable_const
  refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.2 fun p => ?_)
  obtain ⟨n, hn⟩ := hs.exists_le_iff p.1
  refine tendsto_atTop_of_eventually_const (i₀ := n) fun i hi => ?_
  exact (tsum_ite_eq_sum_range _ fun j hj => lt_of_lt_of_le ((hn j).1 hj) hi).symm

end LaplacianGrowth.PoissonClocks
