import LaplacianGrowth.Divisible.NestProc
import LaplacianGrowth.Divisible.TwoStageProc
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Prod.Lex
import Mathlib.Order.WellFounded

/-!
# Toppling in nested volumes (`E.nest`): the times of the rounds

`chapter-divisible-sandpile.tex` at pin 65beea4, lines 441-451. Between the times `n` and `n + 1` the rounds are at
the times `n + 1 - 1/(k+1)`, `k ≥ 1`, and "the odometer is constant between these times" (line 451). This file holds
the facts about such a function of time that do not depend on the graph: its value on each interval between two
rounds, its left limits, its continuity away from the times of the rounds, and that the times of the rounds have no
infinite decreasing sequence. All of it is FILL for the sentences "the odometer is constant between these times" and
"this procedure is legal".
-/

open Filter Topology
open scoped ENNReal NNReal

namespace LaplacianGrowth.Digraph.Nest

/-! ### The times `n + 1 - 1/(k+1)` -/

/-- `E.nest` (65beea4 lines 444-447): the time `n + 1 - 1/(k+1)` of the `k`-th round between the times `n` and
`n + 1` (for `k = 0` it is the time `n`). -/
noncomputable def nestTime (n k : ℕ) : ℝ≥0 := (n : ℝ≥0) + twoStageTime k

/-- `E.nest` (65beea4 lines 444-451): the number of rounds done since the time `⌊t⌋` by the time `t`, as it is
written in `Nest.nestProc`. -/
noncomputable def nestRounds (t : ℝ≥0) : ℕ := ⌊(1 - Int.fract (t : ℝ))⁻¹⌋₊ - 1

/-- FILL: for `k = 0` the time `n + 1 - 1/(k+1)` is `n`. -/
theorem nestTime_zero (n : ℕ) : nestTime n 0 = n := by
  rw [nestTime, twoStageTime_zero, add_zero]

/-- FILL: the times of the rounds between `n` and `n + 1` are before `n + 1`. -/
theorem nestTime_lt (n k : ℕ) : nestTime n k < (n : ℝ≥0) + 1 := by
  unfold nestTime
  gcongr
  exact twoStageTime_lt_one k

/-- FILL: the times of the rounds between `n` and `n + 1` are at or after `n`. -/
theorem nat_le_nestTime (n k : ℕ) : (n : ℝ≥0) ≤ nestTime n k := by
  unfold nestTime
  exact le_self_add

/-- FILL: the times `n + 1 - 1/(k+1)` increase with `k`. -/
theorem nestTime_strictMono (n : ℕ) : StrictMono (nestTime n) := fun a b hab => by
  unfold nestTime
  gcongr
  exact twoStageTime_strictMono hab

/-- FILL: a time between the rounds `k` and `k + 1` of the stage after the time `n` has integer part `n`. -/
theorem floor_eq_of_mem {t : ℝ≥0} {n k : ℕ} (h1 : nestTime n k ≤ t) (h2 : t < nestTime n (k + 1)) : ⌊t⌋₊ = n :=
  parProc_floor_eq ((nat_le_nestTime n k).trans h1) (h2.trans (nestTime_lt n (k + 1)))

/-- FILL: the number of rounds in `Nest.nestProc` is the number of rounds of a stage at the time `t - ⌊t⌋`. -/
theorem nestRounds_eq (t : ℝ≥0) : nestRounds t = twoStageRounds (t - (⌊t⌋₊ : ℝ≥0)) := by
  have hle : ((⌊t⌋₊ : ℕ) : ℝ≥0) ≤ t := Nat.floor_le (parProc_zero_le t)
  have hlt : t - (⌊t⌋₊ : ℝ≥0) < 1 := (tsub_lt_iff_left hle).2 (Nat.lt_floor_add_one t)
  have hc : ((t - (⌊t⌋₊ : ℝ≥0) : ℝ≥0) : ℝ) = (t : ℝ) - (⌊t⌋₊ : ℝ) := by
    rw [NNReal.coe_sub hle, NNReal.coe_natCast]
  have hlt' : ((t - (⌊t⌋₊ : ℝ≥0) : ℝ≥0) : ℝ) < 1 := by
    have h1 : ((t - (⌊t⌋₊ : ℝ≥0) : ℝ≥0) : ℝ) < ((1 : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 hlt
    rwa [NNReal.coe_one] at h1
  have hfr : Int.fract (t : ℝ) = ((t - (⌊t⌋₊ : ℝ≥0) : ℝ≥0) : ℝ) := by
    rw [Int.fract_eq_iff]
    refine ⟨NNReal.coe_nonneg _, hlt', (⌊t⌋₊ : ℤ), ?_⟩
    rw [hc]
    push_cast
    ring
  have hne : (1 : ℝ) - ((t - (⌊t⌋₊ : ℝ≥0) : ℝ≥0) : ℝ) ≠ 0 := by linarith
  unfold nestRounds twoStageRounds
  rw [hfr, ← Nat.floor_sub_one]
  congr 1
  rw [eq_div_iff hne, sub_mul, inv_mul_cancel₀ hne, one_mul]
  ring

/-- FILL: between the rounds `k` and `k + 1` of a stage exactly `k` rounds of the stage are done. -/
theorem nestRounds_eq_of_mem {t : ℝ≥0} {n k : ℕ} (h1 : nestTime n k ≤ t) (h2 : t < nestTime n (k + 1)) :
    nestRounds t = k := by
  have hn : ⌊t⌋₊ = n := floor_eq_of_mem h1 h2
  have hle : (n : ℝ≥0) ≤ t := (nat_le_nestTime n k).trans h1
  have h1' : (n : ℝ≥0) + twoStageTime k ≤ t := h1
  have h2' : t < (n : ℝ≥0) + twoStageTime (k + 1) := h2
  rw [nestRounds_eq, hn]
  exact twoStageRounds_eq (le_tsub_of_add_le_left h1') ((tsub_lt_iff_left hle).2 h2')

/-- FILL: every time is between two consecutive rounds of its stage. -/
theorem nestTime_rounds (t : ℝ≥0) :
    nestTime ⌊t⌋₊ (nestRounds t) ≤ t ∧ t < nestTime ⌊t⌋₊ (nestRounds t + 1) := by
  have hle : ((⌊t⌋₊ : ℕ) : ℝ≥0) ≤ t := Nat.floor_le (parProc_zero_le t)
  have hlt : t - (⌊t⌋₊ : ℝ≥0) < 1 := (tsub_lt_iff_left hle).2 (Nat.lt_floor_add_one t)
  have hadd : (⌊t⌋₊ : ℝ≥0) + (t - (⌊t⌋₊ : ℝ≥0)) = t := add_tsub_cancel_of_le hle
  rw [nestRounds_eq]
  unfold nestTime
  constructor
  · calc (⌊t⌋₊ : ℝ≥0) + twoStageTime (twoStageRounds (t - (⌊t⌋₊ : ℝ≥0)))
        ≤ (⌊t⌋₊ : ℝ≥0) + (t - (⌊t⌋₊ : ℝ≥0)) := by
          gcongr
          exact twoStageTime_rounds_le hlt
      _ = t := hadd
  · calc t = (⌊t⌋₊ : ℝ≥0) + (t - (⌊t⌋₊ : ℝ≥0)) := hadd.symm
      _ < (⌊t⌋₊ : ℝ≥0) + twoStageTime (twoStageRounds (t - (⌊t⌋₊ : ℝ≥0)) + 1) := by
          gcongr
          exact lt_twoStageTime_rounds_succ hlt

/-- FILL: after the round `K` of the stage between `n` and `n + 1`, and before `n + 1`, at least `K` rounds of
that stage are done. -/
theorem le_nestRounds_of_mem {s : ℝ≥0} {n K : ℕ} (h1 : nestTime n K ≤ s) (h2 : s < (n : ℝ≥0) + 1) :
    ⌊s⌋₊ = n ∧ K ≤ nestRounds s := by
  have hle : (n : ℝ≥0) ≤ s := (nat_le_nestTime n K).trans h1
  have hn : ⌊s⌋₊ = n := parProc_floor_eq hle h2
  refine ⟨hn, ?_⟩
  have h1' : (n : ℝ≥0) + twoStageTime K ≤ s := h1
  rw [nestRounds_eq, hn]
  exact (twoStageRounds_ge_iff ((tsub_lt_iff_left hle).2 h2) K).2 (le_tsub_of_add_le_left h1')

/-- FILL (the measurability that `d.toppling` asks of a toppling procedure): the number of rounds is a measurable
function of the time. -/
theorem measurable_nestRounds : Measurable nestRounds := by
  have h1 : Measurable fun t : ℝ≥0 => (1 - Int.fract (t : ℝ))⁻¹ :=
    ((measurable_fract.comp measurable_coe_nnreal_real).const_sub 1).inv
  exact (measurable_from_top (f := fun m : ℕ => m - 1)).comp h1.nat_floor

/-- FILL: the times of the rounds have no infinite strictly decreasing sequence (they are ordered as the pairs
`(n, k)` in the lexicographic order). -/
theorem not_strictAnti_nestTime (τ : ℕ → ℝ≥0) (hanti : StrictAnti τ)
    (hτ : ∀ i, ∃ n k, τ i = nestTime n (k + 1)) : False := by
  choose N K hNK using hτ
  have hfl : ∀ i, ⌊τ i⌋₊ = N i := fun i => by
    rw [hNK i]
    exact floor_eq_of_mem le_rfl (nestTime_strictMono _ (Nat.lt_succ_self _))
  have hstep : ∀ i, toLex (N (i + 1), K (i + 1)) < toLex (N i, K i) := by
    intro i
    have h := hanti (Nat.lt_succ_self i)
    have hle : N (i + 1) ≤ N i := by
      rw [← hfl (i + 1), ← hfl i]
      exact Nat.floor_mono h.le
    rw [Prod.Lex.toLex_lt_toLex]
    rcases hle.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [hNK (i + 1), hNK i, h1] at h
      have h2 : K (i + 1) + 1 < K i + 1 := (nestTime_strictMono (N i)).lt_iff_lt.1 h
      omega
  obtain ⟨m, ⟨i, rfl⟩, hmin⟩ := (wellFounded_lt (α := ℕ ×ₗ ℕ)).has_min
    (Set.range fun i => toLex (N i, K i)) ⟨_, ⟨0, rfl⟩⟩
  exact hmin _ ⟨i + 1, rfl⟩ (hstep i)

/-! ### A function that is constant between the times of the rounds -/

/-- FILL: a function of time that is constant on a right neighbourhood of every time and continuous at every time of
`(s, r]` has the same value at `s` and `r`. -/
theorem eq_of_continuousAt_Ioc (f : ℝ≥0 → ℝ) (hr : ∀ t, ∀ᶠ u in 𝓝[≥] t, f u = f t) {s r : ℝ≥0} (hsr : s ≤ r)
    (hc : ∀ t ∈ Set.Ioc s r, ContinuousAt f t) : f r = f s := by
  have hcont : ContinuousOn f (Set.Icc s r) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · have h : ContinuousWithinAt f (Set.Ici s) s :=
        (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 => f s) (Set.Ici s) s).congr_of_eventuallyEq
          (hr s) rfl
      exact h.mono Set.Icc_subset_Ici_self
    · exact (hc x ⟨hlt, hx.2⟩).continuousWithinAt
  have hcl : IsClosed (f ⁻¹' {f s} ∩ Set.Icc s r) := by
    rw [Set.inter_comm]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub : Set.Icc s r ⊆ f ⁻¹' {f s} := by
    refine hcl.Icc_subset_of_forall_mem_nhdsWithin (Set.mem_singleton _) fun x hx => ?_
    filter_upwards [(hr x).filter_mono (nhdsWithin_mono x Set.Ioi_subset_Ici_self)] with u hu
    show f u = f s
    exact hu.trans hx.1
  exact hsub ⟨hsr, le_rfl⟩

/-- `E.nest` (65beea4 lines 444-451): the function of time with value `g n k` from the round `k` to the round
`k + 1` of the stage between the times `n` and `n + 1` ("the odometer is constant between these times"). -/
noncomputable def nestStep (g : ℕ → ℕ → ℝ) : ℝ≥0 → ℝ := fun t => g ⌊t⌋₊ (nestRounds t)

/-- FILL: the value between the rounds `k` and `k + 1` of the stage between the times `n` and `n + 1`. -/
theorem nestStep_eq_of_mem (g : ℕ → ℕ → ℝ) {t : ℝ≥0} {n k : ℕ} (h1 : nestTime n k ≤ t)
    (h2 : t < nestTime n (k + 1)) : nestStep g t = g n k := by
  unfold nestStep
  rw [floor_eq_of_mem h1 h2, nestRounds_eq_of_mem h1 h2]

/-- FILL: the value at the time of a round. -/
theorem nestStep_nestTime (g : ℕ → ℕ → ℝ) (n k : ℕ) : nestStep g (nestTime n k) = g n k :=
  nestStep_eq_of_mem g le_rfl (nestTime_strictMono n (Nat.lt_succ_self k))

/-- FILL: the value at an integer time. -/
theorem nestStep_natCast (g : ℕ → ℕ → ℝ) (n : ℕ) : nestStep g (n : ℝ≥0) = g n 0 := by
  have h := nestStep_nestTime g n 0
  rwa [nestTime_zero] at h

/-- FILL: the function is constant on a right neighbourhood of every time. -/
theorem nestStep_eventually_right (g : ℕ → ℕ → ℝ) (t : ℝ≥0) : ∀ᶠ u in 𝓝[≥] t, nestStep g u = nestStep g t := by
  obtain ⟨h1, h2⟩ := nestTime_rounds t
  filter_upwards [Ico_mem_nhdsGE h2] with u hu
  exact nestStep_eq_of_mem g (h1.trans hu.1) hu.2

/-- FILL: the left limit at the time of the round `k + 1` is the value after the round `k`. -/
theorem nestStep_tendsto_left (g : ℕ → ℕ → ℝ) (n k : ℕ) :
    Tendsto (nestStep g) (𝓝[<] (nestTime n (k + 1))) (𝓝 (g n k)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (nestTime_strictMono n (Nat.lt_succ_self k))] with s hs
  exact (nestStep_eq_of_mem g hs.1.le hs.2).symm

/-- `E.nest` (65beea4 line 450): the left limit at the time `n + 1` is the limit of the rounds of the stage between
`n` and `n + 1`. -/
theorem nestStep_tendsto_left_nat (g : ℕ → ℕ → ℝ) (n : ℕ) {L : ℝ} (hlim : Tendsto (g n) atTop (𝓝 L)) :
    Tendsto (nestStep g) (𝓝[<] ((n : ℝ≥0) + 1)) (𝓝 L) := by
  have hr : Tendsto nestRounds (𝓝[<] ((n : ℝ≥0) + 1)) atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [Ico_mem_nhdsLT (nestTime_lt n K)] with s hs
    exact (le_nestRounds_of_mem hs.1 hs.2).2
  refine (hlim.comp hr).congr' ?_
  filter_upwards [Ico_mem_nhdsLT (nestTime_lt n 0)] with s hs
  show g n (nestRounds s) = g ⌊s⌋₊ (nestRounds s)
  rw [(le_nestRounds_of_mem hs.1 hs.2).1]

/-- FILL: if the value at each integer time `n + 1` is the limit of the rounds of the stage between `n` and `n + 1`
(line 450), the function is continuous at every time that is not the time of a round. -/
theorem nestStep_continuousAt (g : ℕ → ℕ → ℝ) (hlim : ∀ n, Tendsto (g n) atTop (𝓝 (g (n + 1) 0))) {t : ℝ≥0}
    (ht : ∀ n k, t ≠ nestTime n (k + 1)) : ContinuousAt (nestStep g) t := by
  obtain ⟨n, k, h1, h2⟩ : ∃ n k, nestTime n k ≤ t ∧ t < nestTime n (k + 1) :=
    ⟨_, _, (nestTime_rounds t).1, (nestTime_rounds t).2⟩
  have hval : nestStep g t = g n k := nestStep_eq_of_mem g h1 h2
  rcases h1.lt_or_eq with hlt | heq
  · have hev : ∀ᶠ u in 𝓝 t, nestStep g u = nestStep g t := by
      filter_upwards [Ioo_mem_nhds hlt h2] with u hu
      rw [nestStep_eq_of_mem g hu.1.le hu.2, hval]
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => nestStep g t) t).congr
      (hev.mono fun _ h => h.symm)
  · rcases k with _ | k
    swap
    · exact absurd heq.symm (ht n k)
    rcases n with _ | m
    · have hev : ∀ᶠ u in 𝓝 t, nestStep g u = nestStep g t := by
        filter_upwards [Iio_mem_nhds h2] with u hu
        have h0 : nestTime 0 0 ≤ u := by
          rw [nestTime_zero, Nat.cast_zero]
          exact parProc_zero_le u
        rw [nestStep_eq_of_mem g h0 hu, hval]
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => nestStep g t) t).congr
        (hev.mono fun _ h => h.symm)
    · have ht_eq : t = (m : ℝ≥0) + 1 := by
        rw [← heq, nestTime_zero]
        push_cast
        rfl
      rw [continuousAt_iff_continuous_left'_right']
      constructor
      · show Tendsto (nestStep g) (𝓝[<] t) (𝓝 (nestStep g t))
        rw [hval, ht_eq]
        exact nestStep_tendsto_left_nat g m (hlim m)
      · exact (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : ℝ≥0 => nestStep g t) (Set.Ioi t) t).congr_of_eventuallyEq
            ((nestStep_eventually_right g t).filter_mono (nhdsWithin_mono t Set.Ioi_subset_Ici_self)) rfl

/-- FILL: a value of a stage is at most the starting value of every later stage. -/
theorem le_stage_start (g : ℕ → ℕ → ℝ) (hm2 : ∀ n k, g n k ≤ g (n + 1) 0) {n m : ℕ} (hnm : n + 1 ≤ m) (k : ℕ) :
    g n k ≤ g m 0 := by
  induction m, hnm using Nat.le_induction with
  | base => exact hm2 n k
  | succ m _ ih => exact ih.trans (hm2 m 0)

/-- FILL: if the rounds of each stage increase and every value of a stage is at most the starting value of the next
stage, the function is increasing in time. -/
theorem nestStep_mono (g : ℕ → ℕ → ℝ) (hm1 : ∀ n, Monotone (g n)) (hm2 : ∀ n k, g n k ≤ g (n + 1) 0) :
    Monotone (nestStep g) := by
  intro a b hab
  obtain ⟨a1, -⟩ := nestTime_rounds a
  obtain ⟨-, b2⟩ := nestTime_rounds b
  show g ⌊a⌋₊ (nestRounds a) ≤ g ⌊b⌋₊ (nestRounds b)
  rcases (Nat.floor_mono hab).lt_or_eq with hlt | heq
  · exact (le_stage_start g hm2 (Nat.succ_le_of_lt hlt) _).trans (hm1 _ (Nat.zero_le _))
  · have hk : nestRounds a ≤ nestRounds b := by
      by_contra hcon
      have h3 : nestTime ⌊b⌋₊ (nestRounds b + 1) ≤ nestTime ⌊a⌋₊ (nestRounds a) := by
        rw [heq]
        exact (nestTime_strictMono _).monotone (Nat.succ_le_of_lt (not_le.1 hcon))
      exact absurd (b2.trans_le (h3.trans a1)) (not_lt.2 hab)
    rw [heq]
    exact hm1 _ hk

/-- FILL: between two times with different values there is a time of discontinuity. -/
theorem nestStep_jump (g : ℕ → ℕ → ℝ) {s r : ℝ≥0} (hsr : s < r) (hlt : nestStep g s < nestStep g r) :
    ∃ t ∈ Set.Ioc s r, ¬ ContinuousAt (nestStep g) t := by
  by_contra hcon
  push Not at hcon
  exact hlt.ne' (eq_of_continuousAt_Ioc (nestStep g) (nestStep_eventually_right g) hsr.le hcon)

end LaplacianGrowth.Digraph.Nest
