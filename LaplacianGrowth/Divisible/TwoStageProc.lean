import LaplacianGrowth.Divisible.ParallelProc
import LaplacianGrowth.Divisible.OdometerSup

/-!
# Toppling in two stages (`E.steps`)

`chapter-divisible-sandpile.tex` at pin 65beea4, lines 507-519. Given `σ = η + ξ` with `η` stabilizing and `ξ ≥ 0`, the
first stage is parallel toppling of `η` at the times `1 - 1/(k+1)`, `k ≥ 1`; the second stage is parallel toppling of
`η + Δu_∞^η + ξ` at the times `2 - 1/(k+1)`, `k ≥ 1`. The combined procedure is a legal toppling procedure for `σ`, and
if the second stage stabilizes then `p.generalLAP` (ii) gives that the combined odometer is `u_∞^σ`.
-/

open Filter Topology
open scoped ENNReal NNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} (G : Digraph V)

/-! ### The times `1 - 1/(k+1)` -/

/-- `E.steps` (65beea4 line 512): the time `1 - 1/(k+1)` of the `k`-th round of a stage. -/
noncomputable def twoStageTime (k : ℕ) : ℝ≥0 := 1 - 1 / ((k : ℝ≥0) + 1)

/-- The number of rounds of a stage done by the time `s < 1`: the largest `k` with `1 - 1/(k+1) ≤ s`
(`E.steps`, 65beea4 line 512). -/
noncomputable def twoStageRounds (s : ℝ≥0) : ℕ := ⌊(s : ℝ) / (1 - (s : ℝ))⌋₊

/-- FILL: the time `1 - 1/(k+1)` as a real number. -/
theorem twoStageTime_coe (k : ℕ) : ((twoStageTime k : ℝ≥0) : ℝ) = 1 - 1 / ((k : ℝ) + 1) := by
  unfold twoStageTime
  have h : (1 : ℝ≥0) / ((k : ℝ≥0) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (parProc_zero_le _)
  rw [NNReal.coe_sub h, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]

/-- FILL: the times `1 - 1/(k+1)` are before `1`. -/
theorem twoStageTime_lt_one (k : ℕ) : twoStageTime k < 1 := by
  rw [← NNReal.coe_lt_coe, twoStageTime_coe, NNReal.coe_one]
  have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-- FILL: for `k = 0` the time `1 - 1/(k+1)` is `0`. -/
theorem twoStageTime_zero : twoStageTime 0 = 0 := by
  rw [← NNReal.coe_inj, twoStageTime_coe]
  norm_num

/-- FILL: the times `1 - 1/(k+1)` increase with `k`. -/
theorem twoStageTime_strictMono : StrictMono twoStageTime := by
  intro a b hab
  rw [← NNReal.coe_lt_coe, twoStageTime_coe, twoStageTime_coe]
  have h1 : (a : ℝ) + 1 < (b : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hab
  have h2 : 1 / ((b : ℝ) + 1) < 1 / ((a : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) h1
  linarith

/-- FILL: the times `1 - 1/(k+1)`, `k ≥ 1`, are positive. -/
theorem twoStageTime_pos (n : ℕ) : 0 < twoStageTime (n + 1) := by
  rw [← twoStageTime_zero]
  exact twoStageTime_strictMono (Nat.succ_pos n)

/-- FILL: at a time `s < 1`, at least `n` rounds are done if and only if `1 - 1/(n+1) ≤ s`. -/
theorem twoStageRounds_ge_iff {s : ℝ≥0} (hs : s < 1) (n : ℕ) : n ≤ twoStageRounds s ↔ twoStageTime n ≤ s := by
  have hs' : (0 : ℝ) < 1 - (s : ℝ) := sub_pos.2 (by exact_mod_cast hs)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold twoStageRounds
  rw [Nat.le_floor_iff (div_nonneg s.coe_nonneg hs'.le), le_div_iff₀ hs', ← NNReal.coe_le_coe, twoStageTime_coe]
  have h3 : 1 - 1 / ((n : ℝ) + 1) ≤ (s : ℝ) ↔ 1 - (s : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
    constructor <;> intro h <;> linarith
  rw [h3, le_div_iff₀ hn]
  constructor <;> intro h <;> nlinarith

/-- FILL: between the times `1 - 1/(n+1)` and `1 - 1/(n+2)` exactly `n` rounds are done. -/
theorem twoStageRounds_eq {s : ℝ≥0} {n : ℕ} (h1 : twoStageTime n ≤ s) (h2 : s < twoStageTime (n + 1)) :
    twoStageRounds s = n := by
  have hs : s < 1 := h2.trans (twoStageTime_lt_one _)
  refine le_antisymm ?_ ((twoStageRounds_ge_iff hs n).2 h1)
  by_contra hcon
  exact absurd ((twoStageRounds_ge_iff hs (n + 1)).1 (Nat.succ_le_of_lt (not_le.1 hcon))) (not_le.2 h2)

/-- FILL: the last round done by the time `s < 1` was at a time `≤ s`. -/
theorem twoStageTime_rounds_le {s : ℝ≥0} (hs : s < 1) : twoStageTime (twoStageRounds s) ≤ s :=
  (twoStageRounds_ge_iff hs _).1 le_rfl

/-- FILL: the next round after the time `s < 1` is at a time `> s`. -/
theorem lt_twoStageTime_rounds_succ {s : ℝ≥0} (hs : s < 1) : s < twoStageTime (twoStageRounds s + 1) := by
  by_contra h
  have := (twoStageRounds_ge_iff hs _).2 (not_lt.1 h)
  omega

/-- FILL: the number of rounds done is nondecreasing in time. -/
theorem twoStageRounds_mono {s r : ℝ≥0} (hsr : s ≤ r) (hr : r < 1) : twoStageRounds s ≤ twoStageRounds r :=
  (twoStageRounds_ge_iff hr _).2 ((twoStageTime_rounds_le (hsr.trans_lt hr)).trans hsr)

/-! ### One stage: parallel toppling at the times `1 - 1/(k+1)` -/

/-- `E.steps` (65beea4 lines 511-513): one stage, parallel toppling of `ρ` at the times `1 - 1/(k+1)`, `k ≥ 1`. Before the
time `1` the mass emitted is the parallel odometer after the rounds done so far; from the time `1` on it is the limit, the
odometer of parallel toppling of `ρ` (as a real number). -/
noncomputable def stageProc (ρ : V → ℝ) (s : ℝ≥0) (v : V) : ℝ :=
  if s < 1 then G.parallelOdometer ρ (twoStageRounds s) v else (procOdometer G.parallelProc ρ v).toReal

/-- `E.steps` (65beea4 lines 511-513), the first case of the definition of the stage: before the time `1` its value is
the odometer `P_k` of parallel toppling after the rounds done so far. -/
theorem stageProc_of_lt (ρ : V → ℝ) (v : V) {s : ℝ≥0} (hs : s < 1) :
    G.stageProc ρ s v = G.parallelOdometer ρ (twoStageRounds s) v := if_pos hs

/-- `E.steps` (65beea4 lines 511-513), the second case of the definition of the stage: from the time `1` on its value
is the odometer of parallel toppling. -/
theorem stageProc_of_ge (ρ : V → ℝ) (v : V) {s : ℝ≥0} (hs : 1 ≤ s) :
    G.stageProc ρ s v = (procOdometer G.parallelProc ρ v).toReal := if_neg (not_lt.2 hs)

/-- FILL: between the times `1 - 1/(n+1)` and `1 - 1/(n+2)` a stage has the value `P_n`. -/
theorem stageProc_eq_of_mem (ρ : V → ℝ) (v : V) {s : ℝ≥0} {n : ℕ} (h1 : twoStageTime n ≤ s)
    (h2 : s < twoStageTime (n + 1)) : G.stageProc ρ s v = G.parallelOdometer ρ n v := by
  rw [G.stageProc_of_lt ρ v (h2.trans (twoStageTime_lt_one _)), twoStageRounds_eq h1 h2]

/-- FILL: at the time `1 - 1/(n+1)` a stage has the value `P_n`. -/
theorem stageProc_time (ρ : V → ℝ) (v : V) (n : ℕ) : G.stageProc ρ (twoStageTime n) v = G.parallelOdometer ρ n v :=
  G.stageProc_eq_of_mem ρ v le_rfl (twoStageTime_strictMono (Nat.lt_succ_self n))

/-- FILL: a stage starts at `0`. -/
theorem stageProc_zero (ρ : V → ℝ) (v : V) : G.stageProc ρ 0 v = 0 := by
  rw [← twoStageTime_zero, G.stageProc_time ρ v 0]
  simp [parallelOdometer]

/-- FILL: each `P_k` is at most the odometer of parallel toppling, when it is finite. -/
theorem parallelOdometer_le_toReal (ρ : V → ℝ) (v : V) (hfin : procOdometer G.parallelProc ρ v < ⊤) (k : ℕ) :
    G.parallelOdometer ρ k v ≤ (procOdometer G.parallelProc ρ v).toReal :=
  Monotone.ge_of_tendsto (f := fun k => G.parallelOdometer ρ k v) (fun _ _ hab => G.parallelOdometer_mono ρ hab v)
    (G.parProc_tendsto_of_fin ρ v hfin) k

/-- FILL (`d.toppling`, values in `[0, ∞)`): the stage is nonnegative. -/
theorem stageProc_nonneg (ρ : V → ℝ) (s : ℝ≥0) (v : V) : 0 ≤ G.stageProc ρ s v := by
  unfold stageProc
  split_ifs
  · exact G.parallelOdometer_nonneg ρ _ v
  · exact ENNReal.toReal_nonneg

/-- FILL: a stage never emits more than the odometer of parallel toppling. -/
theorem stageProc_le (ρ : V → ℝ) (v : V) (hfin : procOdometer G.parallelProc ρ v < ⊤) (s : ℝ≥0) :
    G.stageProc ρ s v ≤ (procOdometer G.parallelProc ρ v).toReal := by
  unfold stageProc
  split_ifs
  · exact G.parallelOdometer_le_toReal ρ v hfin _
  · exact le_rfl

/-- FILL (`d.toppling`, monotone in time): a stage is nondecreasing in time. -/
theorem stageProc_mono (ρ : V → ℝ) (v : V) (hfin : procOdometer G.parallelProc ρ v < ⊤) :
    Monotone fun s => G.stageProc ρ s v := by
  intro s r hsr
  show G.stageProc ρ s v ≤ G.stageProc ρ r v
  by_cases hr : r < 1
  · rw [G.stageProc_of_lt ρ v (hsr.trans_lt hr), G.stageProc_of_lt ρ v hr]
    exact G.parallelOdometer_mono ρ (twoStageRounds_mono hsr hr) v
  · rw [G.stageProc_of_ge ρ v (not_lt.1 hr)]
    exact G.stageProc_le ρ v hfin s

/-- FILL (`d.toppling`, right-continuity): a stage is right-continuous in time. -/
theorem stageProc_rightCont (ρ : V → ℝ) (v : V) (s : ℝ≥0) :
    ContinuousWithinAt (fun s => G.stageProc ρ s v) (Set.Ici s) s := by
  by_cases hs : s < 1
  · have hev : ∀ᶠ r in 𝓝[Set.Ici s] s, G.stageProc ρ r v = G.stageProc ρ s v := by
      filter_upwards [Ico_mem_nhdsGE (lt_twoStageTime_rounds_succ hs)] with r hr
      rw [G.stageProc_eq_of_mem ρ v ((twoStageTime_rounds_le hs).trans hr.1) hr.2, G.stageProc_of_lt ρ v hs]
    exact (continuousWithinAt_const).congr_of_eventuallyEq hev rfl
  · have hev : ∀ᶠ r in 𝓝[Set.Ici s] s, G.stageProc ρ r v = G.stageProc ρ s v := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [G.stageProc_of_ge ρ v ((not_lt.1 hs).trans hr), G.stageProc_of_ge ρ v (not_lt.1 hs)]
    exact (continuousWithinAt_const).congr_of_eventuallyEq hev rfl

/-- FILL: just before the time `1 - 1/(n+2)` of the round `n + 1`, a stage has the value `P_n`. -/
theorem stageProc_tendsto_left (ρ : V → ℝ) (v : V) (n : ℕ) :
    Tendsto (fun s => G.stageProc ρ s v) (𝓝[<] (twoStageTime (n + 1))) (𝓝 (G.parallelOdometer ρ n v)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (twoStageTime_strictMono (Nat.lt_succ_self n))] with s hs
  exact (G.stageProc_eq_of_mem ρ v hs.1.le hs.2).symm

/-- FILL: a stage with a finite odometer is continuous at the time `1` (`P_k` converges to the odometer). -/
theorem stageProc_continuousAt_one (ρ : V → ℝ) (v : V) (hfin : procOdometer G.parallelProc ρ v < ⊤) :
    ContinuousAt (fun s => G.stageProc ρ s v) 1 := by
  show Tendsto (fun r => G.stageProc ρ r v) (𝓝 1) (𝓝 (G.stageProc ρ 1 v))
  rw [G.stageProc_of_ge ρ v le_rfl]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn⟩ := ((G.parProc_tendsto_of_fin ρ v hfin).eventually (lt_mem_nhds ha)).exists
    filter_upwards [Ioi_mem_nhds (twoStageTime_lt_one n)] with r hr
    exact hn.trans_le ((G.stageProc_time ρ v n).symm.le.trans (G.stageProc_mono ρ v hfin (le_of_lt hr)))
  · exact Eventually.of_forall fun r => (G.stageProc_le ρ v hfin r).trans_lt ha

/-- FILL: a stage with a finite odometer is continuous at every time that is not `1 - 1/(k+1)` with `k ≥ 1`. -/
theorem stageProc_continuousAt (ρ : V → ℝ) (v : V) (hfin : procOdometer G.parallelProc ρ v < ⊤) {s : ℝ≥0}
    (hs : ∀ n : ℕ, s ≠ twoStageTime (n + 1)) : ContinuousAt (fun s => G.stageProc ρ s v) s := by
  rcases lt_trichotomy s 1 with h | h | h
  · have hlo : ∀ᶠ r in 𝓝 s, twoStageTime (twoStageRounds s) ≤ r := by
      rcases Nat.eq_zero_or_pos (twoStageRounds s) with h0 | hpos
      · rw [h0, twoStageTime_zero]
        exact Eventually.of_forall fun r => parProc_zero_le r
      · have hne : s ≠ twoStageTime (twoStageRounds s) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          rw [hm]
          exact hs m
        exact Ici_mem_nhds (lt_of_le_of_ne (twoStageTime_rounds_le h) hne.symm)
    have hhi : ∀ᶠ r in 𝓝 s, r < twoStageTime (twoStageRounds s + 1) :=
      Iio_mem_nhds (lt_twoStageTime_rounds_succ h)
    refine (continuousAt_const :
      ContinuousAt (fun _ : ℝ≥0 => G.parallelOdometer ρ (twoStageRounds s) v) s).congr ?_
    filter_upwards [hlo, hhi] with r h1 h2
    exact (G.stageProc_eq_of_mem ρ v h1 h2).symm
  · rw [h]
    exact G.stageProc_continuousAt_one ρ v hfin
  · refine (continuousAt_const :
      ContinuousAt (fun _ : ℝ≥0 => (procOdometer G.parallelProc ρ v).toReal) s).congr ?_
    filter_upwards [Ioi_mem_nhds h] with r hr
    exact (G.stageProc_of_ge ρ v (le_of_lt hr)).symm

/-- FILL (`d.toppling`, increase only by jumps): if a stage increases between the times `s` and `r`, then some round
`n + 1` with `P_n(v) < P_{n+1}(v)` has its time `1 - 1/(n+2)` in `(s, r]`. -/
theorem stageProc_exists_step (ρ : V → ℝ) (v : V) (hfin : procOdometer G.parallelProc ρ v < ⊤) {s r : ℝ≥0}
    (hlt : G.stageProc ρ s v < G.stageProc ρ r v) :
    ∃ n, s < twoStageTime (n + 1) ∧ twoStageTime (n + 1) ≤ r ∧
      G.parallelOdometer ρ n v < G.parallelOdometer ρ (n + 1) v := by
  have hs : s < 1 := by
    by_contra h
    rw [G.stageProc_of_ge ρ v (not_lt.1 h)] at hlt
    exact absurd (G.stageProc_le ρ v hfin r) (not_le.2 hlt)
  rw [G.stageProc_of_lt ρ v hs] at hlt
  have hb : ∃ b, twoStageRounds s ≤ b ∧
      G.parallelOdometer ρ (twoStageRounds s) v < G.parallelOdometer ρ b v ∧ twoStageTime b ≤ r := by
    by_cases hr : r < 1
    · rw [G.stageProc_of_lt ρ v hr] at hlt
      refine ⟨twoStageRounds r, ?_, hlt, twoStageTime_rounds_le hr⟩
      by_contra hcon
      exact absurd (G.parallelOdometer_mono ρ (not_le.1 hcon).le v) (not_le.2 hlt)
    · rw [G.stageProc_of_ge ρ v (not_lt.1 hr)] at hlt
      obtain ⟨b, hb⟩ := ((G.parProc_tendsto_of_fin ρ v hfin).eventually (lt_mem_nhds hlt)).exists
      exact ⟨max b (twoStageRounds s), le_max_right _ _,
        hb.trans_le (G.parallelOdometer_mono ρ (le_max_left _ _) v),
        (twoStageTime_lt_one _).le.trans (not_lt.1 hr)⟩
  obtain ⟨b, hab, hltb, hbr⟩ := hb
  obtain ⟨n, h1, h2, h3⟩ := G.parProc_exists_step ρ v hab hltb
  refine ⟨n, ?_, ?_, h3⟩
  · exact (lt_twoStageTime_rounds_succ hs).trans_le (twoStageTime_strictMono.monotone (Nat.succ_le_succ h1))
  · exact (twoStageTime_strictMono.monotone (Nat.succ_le_of_lt h2)).trans hbr

/-! ### A stage started at the time `1` (rounds at the times `2 - 1/(k+1)`) -/

/-- FILL: a stage started at the time `1` is right-continuous in time. -/
theorem stageProc_delay_rightCont (ρ : V → ℝ) (v : V) (t : ℝ≥0) :
    ContinuousWithinAt (fun t : ℝ≥0 => G.stageProc ρ (t - 1) v) (Set.Ici t) t :=
  ContinuousWithinAt.comp (g := fun s => G.stageProc ρ s v) (f := fun t : ℝ≥0 => t - 1)
    (G.stageProc_rightCont ρ v (t - 1)) (continuous_id.sub continuous_const).continuousWithinAt
    (fun r hr => show t - 1 ≤ r - 1 from tsub_le_tsub_right hr 1)

/-- FILL: a stage started at the time `1` with a finite odometer is continuous at every time that is not
`2 - 1/(k+1)` with `k ≥ 1`. -/
theorem stageProc_delay_continuousAt (ρ : V → ℝ) (v : V) (hfin : procOdometer G.parallelProc ρ v < ⊤) {t : ℝ≥0}
    (ht : ∀ n : ℕ, t ≠ 1 + twoStageTime (n + 1)) : ContinuousAt (fun t : ℝ≥0 => G.stageProc ρ (t - 1) v) t := by
  have hc : ContinuousAt (fun s => G.stageProc ρ s v) (t - 1) := by
    refine G.stageProc_continuousAt ρ v hfin fun n hn => ht n ?_
    have hpos : 0 < t - 1 := by
      rw [hn]
      exact twoStageTime_pos n
    have h1t : 1 ≤ t := (tsub_pos_iff_lt.1 hpos).le
    rw [← hn, add_tsub_cancel_of_le h1t]
  exact ContinuousAt.comp (g := fun s => G.stageProc ρ s v) (f := fun t : ℝ≥0 => t - 1) hc
    (continuous_id.sub continuous_const).continuousAt

/-- FILL: just before the time `2 - 1/(n+2)` of its round `n + 1`, a stage started at the time `1` has the value `P_n`. -/
theorem stageProc_delay_tendsto_left (ρ : V → ℝ) (v : V) (n : ℕ) :
    Tendsto (fun t : ℝ≥0 => G.stageProc ρ (t - 1) v) (𝓝[<] (1 + twoStageTime (n + 1)))
      (𝓝 (G.parallelOdometer ρ n v)) := by
  refine tendsto_const_nhds.congr' ?_
  have hlt : 1 + twoStageTime n < 1 + twoStageTime (n + 1) :=
    (add_lt_add_iff_left 1).2 (twoStageTime_strictMono (Nat.lt_succ_self n))
  filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
  have h1t : 1 ≤ t := le_self_add.trans ht.1.le
  exact (G.stageProc_eq_of_mem ρ v (le_tsub_of_add_le_left ht.1.le) ((tsub_lt_iff_left h1t).2 ht.2)).symm

/-! ### The two-stage procedure -/

/-- `E.steps` (65beea4 line 513): the configuration `η + Δu_∞^η + ξ` obtained after the first stage. -/
noncomputable def twoStageConfig (η ξ : V → ℝ) : V → ℝ :=
  η + G.laplacian (fun x => (G.divOdometerInf η x).toReal) + ξ

/-- `E.steps` (65beea4 lines 511-516), toppling in two stages, for a fixed decomposition `σ = η + ξ`: the first stage is
parallel toppling of `η` at the times `1 - 1/(k+1)`, `k ≥ 1`; the second stage is parallel toppling of
`η + Δu_∞^η + ξ` at the times `2 - 1/(k+1)`, `k ≥ 1`. The procedure does not depend on its configuration argument (as
the single-jump procedure in the proof of `p.generalcond`, lines 278-285). -/
noncomputable def twoStageProc (η ξ : V → ℝ) : ℝ≥0 → V → (V → ℝ) → ℝ :=
  fun t v _ => G.stageProc η t v + G.stageProc (G.twoStageConfig η ξ) (t - 1) v

/-- FILL: `η + Δu_∞^η + ξ` at a vertex, with `u_∞^η` written as the odometer of parallel toppling of `η`
(`l.odometer-sup` (ii)). -/
theorem twoStageConfig_apply (η ξ : V → ℝ) (hu : ∀ x, procOdometer G.parallelProc η x = G.divOdometerInf η x)
    (v : V) : G.twoStageConfig η ξ v =
      η v + G.laplacian (fun w => (procOdometer G.parallelProc η w).toReal) v + ξ v := by
  have hfun : (fun x => (G.divOdometerInf η x).toReal) = fun x => (procOdometer G.parallelProc η x).toReal :=
    funext fun x => by rw [hu x]
  unfold twoStageConfig
  rw [hfun]
  rfl

/-- FILL: at the time `1 - 1/(n+1)` of the first stage the two-stage procedure has the value `P_n^η`. -/
theorem twoStageProc_first (η ξ : V → ℝ) (w : V) (σ : V → ℝ) (n : ℕ) :
    G.twoStageProc η ξ (twoStageTime n) w σ = G.parallelOdometer η n w := by
  show G.stageProc η (twoStageTime n) w + G.stageProc (G.twoStageConfig η ξ) (twoStageTime n - 1) w = _
  rw [G.stageProc_time η w n, tsub_eq_zero_of_le (twoStageTime_lt_one n).le, G.stageProc_zero, add_zero]

/-- FILL: just before the time `1 - 1/(n+2)` of the first stage the two-stage procedure has the value `P_n^η`. -/
theorem twoStageProc_tendsto_first (η ξ : V → ℝ) (w : V) (σ : V → ℝ) (n : ℕ) :
    Tendsto (fun t => G.twoStageProc η ξ t w σ) (𝓝[<] (twoStageTime (n + 1))) (𝓝 (G.parallelOdometer η n w)) := by
  have hB : Tendsto (fun t : ℝ≥0 => G.stageProc (G.twoStageConfig η ξ) (t - 1) w) (𝓝[<] (twoStageTime (n + 1)))
      (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t < twoStageTime (n + 1) := ht
    rw [tsub_eq_zero_of_le (ht'.le.trans (twoStageTime_lt_one _).le), G.stageProc_zero]
  have h := (G.stageProc_tendsto_left η w n).add hB
  rw [add_zero] at h
  exact h

/-- FILL: at the time `2 - 1/(n+1)` of the second stage the two-stage procedure has the value `u_∞^η + P_n`, where `P_n`
is the parallel odometer of `η + Δu_∞^η + ξ`. -/
theorem twoStageProc_second (η ξ : V → ℝ) (w : V) (σ : V → ℝ) (n : ℕ) :
    G.twoStageProc η ξ (1 + twoStageTime n) w σ =
      (procOdometer G.parallelProc η w).toReal + G.parallelOdometer (G.twoStageConfig η ξ) n w := by
  show G.stageProc η (1 + twoStageTime n) w + G.stageProc (G.twoStageConfig η ξ) (1 + twoStageTime n - 1) w = _
  rw [G.stageProc_of_ge η w le_self_add, add_tsub_cancel_left, G.stageProc_time]

/-- FILL: just before the time `2 - 1/(n+2)` of the second stage the two-stage procedure has the value
`u_∞^η + P_n`. -/
theorem twoStageProc_tendsto_second (η ξ : V → ℝ) (w : V) (σ : V → ℝ) (n : ℕ) :
    Tendsto (fun t => G.twoStageProc η ξ t w σ) (𝓝[<] (1 + twoStageTime (n + 1)))
      (𝓝 ((procOdometer G.parallelProc η w).toReal + G.parallelOdometer (G.twoStageConfig η ξ) n w)) := by
  have hA : Tendsto (fun t : ℝ≥0 => G.stageProc η t w) (𝓝[<] (1 + twoStageTime (n + 1)))
      (𝓝 (procOdometer G.parallelProc η w).toReal) := by
    refine tendsto_const_nhds.congr' ?_
    have h1 : (1 : ℝ≥0) < 1 + twoStageTime (n + 1) := lt_add_of_pos_right 1 (twoStageTime_pos n)
    filter_upwards [Ioo_mem_nhdsLT h1] with t ht
    exact (G.stageProc_of_ge η w ht.1.le).symm
  exact hA.add (G.stageProc_delay_tendsto_left (G.twoStageConfig η ξ) w n)

/-- FILL: the left limit of the two-stage procedure at the time `1 - 1/(n+2)` is `P_n^η`. -/
theorem twoStageProc_leftLim_first (η ξ : V → ℝ) (w : V) (σ : V → ℝ) (n : ℕ) :
    Function.leftLim (fun t => G.twoStageProc η ξ t w σ) (twoStageTime (n + 1)) = G.parallelOdometer η n w := by
  haveI : NeBot (𝓝[<] (twoStageTime (n + 1))) := nhdsLT_neBot_of_exists_lt ⟨0, twoStageTime_pos n⟩
  exact leftLim_eq_of_tendsto (G.twoStageProc_tendsto_first η ξ w σ n)

/-- FILL: the left limit of the two-stage procedure at the time `2 - 1/(n+2)` is `u_∞^η + P_n`. -/
theorem twoStageProc_leftLim_second (η ξ : V → ℝ) (w : V) (σ : V → ℝ) (n : ℕ) :
    Function.leftLim (fun t => G.twoStageProc η ξ t w σ) (1 + twoStageTime (n + 1)) =
      (procOdometer G.parallelProc η w).toReal + G.parallelOdometer (G.twoStageConfig η ξ) n w := by
  haveI : NeBot (𝓝[<] (1 + twoStageTime (n + 1))) :=
    nhdsLT_neBot_of_exists_lt ⟨0, lt_of_lt_of_le zero_lt_one le_self_add⟩
  exact leftLim_eq_of_tendsto (G.twoStageProc_tendsto_second η ξ w σ n)

/-- FILL: the two-stage procedure is continuous at every time that is not a time of a round of one of the stages. -/
theorem twoStageProc_continuousAt (η ξ : V → ℝ) (h1 : ∀ v, procOdometer G.parallelProc η v < ⊤)
    (h2 : ∀ v, procOdometer G.parallelProc (G.twoStageConfig η ξ) v < ⊤) (w : V) (σ : V → ℝ) {t : ℝ≥0}
    (hta : ∀ n : ℕ, t ≠ twoStageTime (n + 1)) (htb : ∀ n : ℕ, t ≠ 1 + twoStageTime (n + 1)) :
    ContinuousAt (fun t => G.twoStageProc η ξ t w σ) t :=
  (G.stageProc_continuousAt η w (h1 w) hta).add (G.stageProc_delay_continuousAt (G.twoStageConfig η ξ) w (h2 w) htb)

/-- FILL: a discontinuity of the two-stage procedure is at a time `1 - 1/(k+1)` or `2 - 1/(k+1)` with `k ≥ 1`. -/
theorem twoStageProc_time_of_discont (η ξ : V → ℝ) (h1 : ∀ v, procOdometer G.parallelProc η v < ⊤)
    (h2 : ∀ v, procOdometer G.parallelProc (G.twoStageConfig η ξ) v < ⊤) (w : V) (σ : V → ℝ) {t : ℝ≥0}
    (h : ¬ ContinuousAt (fun t => G.twoStageProc η ξ t w σ) t) :
    (∃ n : ℕ, t = twoStageTime (n + 1)) ∨ ∃ n : ℕ, t = 1 + twoStageTime (n + 1) := by
  by_contra hcon
  exact h (G.twoStageProc_continuousAt η ξ h1 h2 w σ (fun n hn => hcon (Or.inl ⟨n, hn⟩))
    (fun n hn => hcon (Or.inr ⟨n, hn⟩)))

/-- FILL: a round of the first stage in which `w` emits mass is a discontinuity of the two-stage procedure. -/
theorem twoStageProc_discont_first (η ξ : V → ℝ) (w : V) (σ : V → ℝ) (n : ℕ)
    (hstep : G.parallelOdometer η n w < G.parallelOdometer η (n + 1) w) :
    ¬ ContinuousAt (fun t => G.twoStageProc η ξ t w σ) (twoStageTime (n + 1)) := by
  intro hcont
  haveI : NeBot (𝓝[<] (twoStageTime (n + 1))) := nhdsLT_neBot_of_exists_lt ⟨0, twoStageTime_pos n⟩
  have hR : Tendsto (fun t => G.twoStageProc η ξ t w σ) (𝓝[<] (twoStageTime (n + 1)))
      (𝓝 (G.twoStageProc η ξ (twoStageTime (n + 1)) w σ)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique (G.twoStageProc_tendsto_first η ξ w σ n) hR
  rw [G.twoStageProc_first] at heq
  exact hstep.ne heq

/-- FILL: a round of the second stage in which `w` emits mass is a discontinuity of the two-stage procedure. -/
theorem twoStageProc_discont_second (η ξ : V → ℝ) (w : V) (σ : V → ℝ) (n : ℕ)
    (hstep : G.parallelOdometer (G.twoStageConfig η ξ) n w < G.parallelOdometer (G.twoStageConfig η ξ) (n + 1) w) :
    ¬ ContinuousAt (fun t => G.twoStageProc η ξ t w σ) (1 + twoStageTime (n + 1)) := by
  intro hcont
  haveI : NeBot (𝓝[<] (1 + twoStageTime (n + 1))) :=
    nhdsLT_neBot_of_exists_lt ⟨0, lt_of_lt_of_le zero_lt_one le_self_add⟩
  have hR : Tendsto (fun t => G.twoStageProc η ξ t w σ) (𝓝[<] (1 + twoStageTime (n + 1)))
      (𝓝 (G.twoStageProc η ξ (1 + twoStageTime (n + 1)) w σ)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq := tendsto_nhds_unique (G.twoStageProc_tendsto_second η ξ w σ n) hR
  rw [G.twoStageProc_second] at heq
  linarith

/-- FILL (`d.toppling`, monotone in time): the two-stage procedure is nondecreasing in time. -/
theorem twoStageProc_mono (η ξ : V → ℝ) (h1 : ∀ v, procOdometer G.parallelProc η v < ⊤)
    (h2 : ∀ v, procOdometer G.parallelProc (G.twoStageConfig η ξ) v < ⊤) (v : V) (σ : V → ℝ) :
    Monotone fun t => G.twoStageProc η ξ t v σ := fun _ _ hab =>
  add_le_add (G.stageProc_mono η v (h1 v) hab)
    (G.stageProc_mono (G.twoStageConfig η ξ) v (h2 v) (tsub_le_tsub_right hab 1))

/-- FILL (`d.toppling`, increase only by jumps): if the two-stage procedure increases between `s` and `r`, it has a
discontinuity in `(s, r]`. -/
theorem twoStageProc_jump (η ξ : V → ℝ) (h1 : ∀ v, procOdometer G.parallelProc η v < ⊤)
    (h2 : ∀ v, procOdometer G.parallelProc (G.twoStageConfig η ξ) v < ⊤) (v : V) (σ : V → ℝ) (s r : ℝ≥0)
    (hlt : G.twoStageProc η ξ s v σ < G.twoStageProc η ξ r v σ) :
    ∃ t ∈ Set.Ioc s r, ¬ ContinuousAt (fun t => G.twoStageProc η ξ t v σ) t := by
  have hor : G.stageProc η s v < G.stageProc η r v ∨
      G.stageProc (G.twoStageConfig η ξ) (s - 1) v < G.stageProc (G.twoStageConfig η ξ) (r - 1) v := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact absurd (add_le_add hcon.1 hcon.2) (not_le.2 hlt)
  rcases hor with h | h
  · obtain ⟨n, ha, hb, hstep⟩ := G.stageProc_exists_step η v (h1 v) h
    exact ⟨twoStageTime (n + 1), ⟨ha, hb⟩, G.twoStageProc_discont_first η ξ v σ n hstep⟩
  · obtain ⟨n, ha, hb, hstep⟩ := G.stageProc_exists_step (G.twoStageConfig η ξ) v (h2 v) h
    have hpos : 0 < r - 1 := (twoStageTime_pos n).trans_le hb
    exact ⟨1 + twoStageTime (n + 1), ⟨lt_add_of_tsub_lt_left ha,
      add_le_of_le_tsub_left_of_le (tsub_pos_iff_lt.1 hpos).le hb⟩, G.twoStageProc_discont_second η ξ v σ n hstep⟩

/-- FILL (`d.toppling`, condition on backward chains): the discontinuities of the two-stage procedure are at the times
`1 - 1/(k+1)` and `2 - 1/(k+1)`, which contain no infinite decreasing sequence. -/
theorem twoStageProc_noBackwardChain (η ξ : V → ℝ) (h1 : ∀ v, procOdometer G.parallelProc η v < ⊤)
    (h2 : ∀ v, procOdometer G.parallelProc (G.twoStageConfig η ξ) v < ⊤) (σ : V → ℝ) :
    ¬ ∃ (w : ℕ → V) (τ : ℕ → ℝ≥0), StrictAnti τ ∧
      (∀ i, ¬ ContinuousAt (fun t => G.twoStageProc η ξ t (w i) σ) (τ i)) ∧
        ∀ i, w (i + 1) = w i ∨ G.Adj (w i) (w (i + 1)) := by
  rintro ⟨w, τ, hanti, hdisc, -⟩
  have hcl : ∀ i, (∃ n : ℕ, τ i = twoStageTime (n + 1)) ∨ ∃ n : ℕ, τ i = 1 + twoStageTime (n + 1) :=
    fun i => G.twoStageProc_time_of_discont η ξ h1 h2 (w i) σ (hdisc i)
  by_cases hfirst : ∃ j, τ j < 1
  · obtain ⟨j, hj⟩ := hfirst
    have hall : ∀ i, ∃ n : ℕ, τ (j + i) = twoStageTime (n + 1) := fun i => by
      rcases hcl (j + i) with h | ⟨n, hn⟩
      · exact h
      · have hle : τ (j + i) ≤ τ j := hanti.antitone (Nat.le_add_right j i)
        rw [hn] at hle
        exact absurd (le_self_add.trans hle) (not_le.2 hj)
    choose N hN using hall
    have hNanti : StrictAnti N := fun a b hab => by
      have h := hanti (Nat.add_lt_add_left hab j)
      rw [hN a, hN b] at h
      have := twoStageTime_strictMono.lt_iff_lt.1 h
      omega
    exact not_strictAnti_of_wellFoundedLT N hNanti
  · have hall : ∀ i, ∃ n : ℕ, τ i = 1 + twoStageTime (n + 1) := fun i => by
      rcases hcl i with ⟨n, hn⟩ | h
      · refine absurd ⟨i, ?_⟩ hfirst
        rw [hn]
        exact twoStageTime_lt_one _
      · exact h
    choose N hN using hall
    have hNanti : StrictAnti N := fun a b hab => by
      have h := hanti hab
      rw [hN a, hN b] at h
      have := twoStageTime_strictMono.lt_iff_lt.1 (lt_of_add_lt_add_left h)
      omega
    exact not_strictAnti_of_wellFoundedLT N hNanti

/-- FILL (`E.steps`, 65beea4 lines 509-516; `d.toppling`): the two-stage procedure is a toppling procedure, when both
stages have finite odometers. -/
theorem isTopplingProcedure_twoStageProc (η ξ : V → ℝ) (h1 : ∀ v, procOdometer G.parallelProc η v < ⊤)
    (h2 : ∀ v, procOdometer G.parallelProc (G.twoStageConfig η ξ) v < ⊤) :
    G.IsTopplingProcedure (G.twoStageProc η ξ) where
  measurable v := by
    have hm : Monotone fun t : ℝ≥0 => G.twoStageProc η ξ t v 0 := G.twoStageProc_mono η ξ h1 h2 v 0
    exact hm.measurable.comp measurable_fst
  nonneg t v _ := add_nonneg (G.stageProc_nonneg η t v) (G.stageProc_nonneg _ _ v)
  zero v _ := by
    show G.stageProc η 0 v + G.stageProc (G.twoStageConfig η ξ) (0 - 1) v = 0
    rw [zero_tsub, G.stageProc_zero, G.stageProc_zero, add_zero]
  mono v σ := G.twoStageProc_mono η ξ h1 h2 v σ
  rightCont v _ t := (G.stageProc_rightCont η v t).add (G.stageProc_delay_rightCont (G.twoStageConfig η ξ) v t)
  jump v σ s r _ hlt := G.twoStageProc_jump η ξ h1 h2 v σ s r hlt
  noBackwardChain σ := G.twoStageProc_noBackwardChain η ξ h1 h2 σ

/-! ### Legality for `σ = η + ξ` -/

/-- `E.steps` (65beea4 lines 513-515): since `ξ ≥ 0`, all topplings that are legal for `η` are also legal for `σ = η + ξ`:
the mass emitted in a round of parallel toppling of `η` is at most `(σ + ΔU_k^η - 1)_+ / deg`. -/
theorem parallelOdometer_succ_sub_le_of_nonneg (η ξ : V → ℝ) (hξ : 0 ≤ ξ) (k : ℕ) (v : V) :
    G.parallelOdometer η (k + 1) v - G.parallelOdometer η k v ≤
      max (η v + ξ v + G.laplacian (G.parallelOdometer η k) v - 1) 0 / G.deg v := by
  have hdiff : G.parallelOdometer η (k + 1) v - G.parallelOdometer η k v =
      max (η v + G.laplacian (G.parallelOdometer η k) v - 1) 0 / G.deg v := by
    simp only [parallelOdometer]
    ring
  rw [hdiff]
  refine div_le_div_of_nonneg_right (max_le_max_right 0 ?_) (Nat.cast_nonneg _)
  have h0 : 0 ≤ ξ v := hξ v
  linarith

/-- `E.steps` (65beea4 lines 515-516): a round of parallel toppling of `η + Δu_∞^η + ξ` in the second stage is a legal
toppling for `σ = η + ξ` after the first stage: the configuration is `σ + Δ(u_∞^η + P_n)`. -/
theorem twoStageProc_second_round (η ξ : V → ℝ) (hu : ∀ x, procOdometer G.parallelProc η x = G.divOdometerInf η x)
    (n : ℕ) (v : V) :
    (procOdometer G.parallelProc η v).toReal + G.parallelOdometer (G.twoStageConfig η ξ) (n + 1) v -
        ((procOdometer G.parallelProc η v).toReal + G.parallelOdometer (G.twoStageConfig η ξ) n v) =
      max ((η + ξ) v + G.laplacian (fun w => (procOdometer G.parallelProc η w).toReal +
        G.parallelOdometer (G.twoStageConfig η ξ) n w) v - 1) 0 / G.deg v := by
  have hlap : G.laplacian (fun w => (procOdometer G.parallelProc η w).toReal +
      G.parallelOdometer (G.twoStageConfig η ξ) n w) v =
      G.laplacian (fun w => (procOdometer G.parallelProc η w).toReal) v +
        G.laplacian (G.parallelOdometer (G.twoStageConfig η ξ) n) v :=
    congrFun (G.laplacian_add (fun w => (procOdometer G.parallelProc η w).toReal)
      (G.parallelOdometer (G.twoStageConfig η ξ) n)) v
  have key : G.parallelOdometer (G.twoStageConfig η ξ) (n + 1) v - G.parallelOdometer (G.twoStageConfig η ξ) n v =
      max (G.twoStageConfig η ξ v + G.laplacian (G.parallelOdometer (G.twoStageConfig η ξ) n) v - 1) 0 /
        G.deg v := by
    simp only [parallelOdometer]
    ring
  have harg : (η + ξ) v + G.laplacian (fun w => (procOdometer G.parallelProc η w).toReal +
      G.parallelOdometer (G.twoStageConfig η ξ) n w) v - 1 =
      G.twoStageConfig η ξ v + G.laplacian (G.parallelOdometer (G.twoStageConfig η ξ) n) v - 1 := by
    rw [hlap, G.twoStageConfig_apply η ξ hu v, Pi.add_apply]
    ring
  rw [harg, ← key]
  ring

/-- `E.steps` (65beea4 lines 511-516): the two-stage procedure is legal for `σ = η + ξ` (`d.legal-toppling`). At a time
of the first stage this is lines 513-515, at a time of the second stage lines 515-516; at the other times there is no
jump. -/
theorem isLegalProc_twoStageProc (η ξ : V → ℝ) (hξ : 0 ≤ ξ) (h1 : ∀ v, procOdometer G.parallelProc η v < ⊤)
    (h2 : ∀ v, procOdometer G.parallelProc (G.twoStageConfig η ξ) v < ⊤)
    (hu : ∀ x, procOdometer G.parallelProc η x = G.divOdometerInf η x) :
    G.IsLegalProc (G.twoStageProc η ξ) (η + ξ) := by
  intro v t ht
  by_cases ha : ∃ n : ℕ, t = twoStageTime (n + 1)
  · obtain ⟨n, rfl⟩ := ha
    have hl : ∀ w, Function.leftLim (fun s => G.twoStageProc η ξ s w (η + ξ)) (twoStageTime (n + 1)) =
        G.parallelOdometer η n w := fun w => G.twoStageProc_leftLim_first η ξ w (η + ξ) n
    simp only [hl, twoStageProc_first]
    exact G.parallelOdometer_succ_sub_le_of_nonneg η ξ hξ n v
  · by_cases hb : ∃ n : ℕ, t = 1 + twoStageTime (n + 1)
    · obtain ⟨n, rfl⟩ := hb
      have hl : ∀ w, Function.leftLim (fun s => G.twoStageProc η ξ s w (η + ξ)) (1 + twoStageTime (n + 1)) =
          (procOdometer G.parallelProc η w).toReal + G.parallelOdometer (G.twoStageConfig η ξ) n w :=
        fun w => G.twoStageProc_leftLim_second η ξ w (η + ξ) n
      simp only [hl, twoStageProc_second]
      exact le_of_eq (G.twoStageProc_second_round η ξ hu n v)
    · have hl : ∀ w, Function.leftLim (fun s => G.twoStageProc η ξ s w (η + ξ)) t =
          G.twoStageProc η ξ t w (η + ξ) := fun w => by
        haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
        exact leftLim_eq_of_tendsto ((G.twoStageProc_continuousAt η ξ h1 h2 w (η + ξ)
          (fun n hn => ha ⟨n, hn⟩) (fun n hn => hb ⟨n, hn⟩)).tendsto.mono_left nhdsWithin_le_nhds)
      simp only [hl, sub_self]
      exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)

/-! ### The combined odometer -/

/-- `E.steps` (65beea4 lines 517-518): the combined odometer, the odometer of the two-stage procedure, is the sum of the
odometers of the two stages (FILL: the supremum over the times is attained at the time `2`). -/
theorem procOdometer_twoStageProc (η ξ : V → ℝ) (h1 : ∀ v, procOdometer G.parallelProc η v < ⊤)
    (h2 : ∀ v, procOdometer G.parallelProc (G.twoStageConfig η ξ) v < ⊤) (σ : V → ℝ) (v : V) :
    procOdometer (G.twoStageProc η ξ) σ v = ENNReal.ofReal ((procOdometer G.parallelProc η v).toReal +
      (procOdometer G.parallelProc (G.twoStageConfig η ξ) v).toReal) := by
  show (⨆ t, ENNReal.ofReal (G.twoStageProc η ξ t v σ)) = _
  refine le_antisymm (iSup_le fun t => ENNReal.ofReal_le_ofReal (add_le_add (G.stageProc_le η v (h1 v) t)
    (G.stageProc_le (G.twoStageConfig η ξ) v (h2 v) (t - 1)))) ?_
  refine le_iSup_of_le ((1 : ℝ≥0) + 1) (le_of_eq ?_)
  show _ = ENNReal.ofReal (G.stageProc η (1 + 1) v + G.stageProc (G.twoStageConfig η ξ) (1 + 1 - 1) v)
  rw [G.stageProc_of_ge η v le_self_add, add_tsub_cancel_right, G.stageProc_of_ge (G.twoStageConfig η ξ) v le_rfl]

/-- FILL (`E.steps`, 65beea4 lines 516-517; `d.defstab`): if the second stage stabilizes, the two-stage procedure is
stabilizing for `σ = η + ξ`. -/
theorem isStabilizing_twoStageProc (η ξ : V → ℝ) (h1 : ∀ v, procOdometer G.parallelProc η v < ⊤)
    (hu : ∀ x, procOdometer G.parallelProc η x = G.divOdometerInf η x)
    (hstab : G.IsStabilizing G.parallelProc (G.twoStageConfig η ξ)) :
    G.IsStabilizing (G.twoStageProc η ξ) (η + ξ) := by
  have h2 := hstab.1
  have hreal : (fun v => (procOdometer (G.twoStageProc η ξ) (η + ξ) v).toReal) =
      (fun w => (procOdometer G.parallelProc η w).toReal) +
        fun w => (procOdometer G.parallelProc (G.twoStageConfig η ξ) w).toReal := funext fun v => by
    rw [G.procOdometer_twoStageProc η ξ h1 h2 (η + ξ) v,
      ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    rfl
  refine ⟨fun v => ?_, ?_⟩
  · rw [G.procOdometer_twoStageProc η ξ h1 h2 (η + ξ) v]
    exact ENNReal.ofReal_lt_top
  · rw [hreal, G.laplacian_add]
    intro v
    have h := hstab.2 v
    have hcfg := G.twoStageConfig_apply η ξ hu v
    simp only [Pi.add_apply, Pi.one_apply] at h ⊢
    rw [hcfg] at h
    linarith

/-- `E.steps` (65beea4 lines 516-518): if the second stage stabilizes, then by `p.generalLAP` (ii), applied to the
two-stage procedure, the combined odometer is `u_∞^σ`. -/
theorem divOdometerInf_eq_twoStage [DecidableEq V] (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) [Nontrivial V] (η ξ : V → ℝ) (hη : G.DivStabilizes η) (hξ : 0 ≤ ξ)
    (hstab : G.IsStabilizing G.parallelProc (G.twoStageConfig η ξ)) (v : V) :
    G.divOdometerInf (η + ξ) v =
      G.divOdometerInf η v + procOdometer G.parallelProc (G.twoStageConfig η ξ) v := by
  have hdeg : ∀ x, 1 ≤ G.deg x := one_le_deg_of_isStronglyConnected G hc
  have h1 : ∀ x, procOdometer G.parallelProc η x < ⊤ := G.procOdometer_parallelProc_lt_top hs hsym hc η hη
  have hu : ∀ x, procOdometer G.parallelProc η x = G.divOdometerInf η x :=
    G.procOdometer_parallelProc_eq_divOdometerInf hs hsym hc η
  have h2 := hstab.1
  have hW := G.procOdometer_eq_divOdometerInf hs hsym hdeg (η + ξ) (G.twoStageProc η ξ)
    (G.isTopplingProcedure_twoStageProc η ξ h1 h2) (G.isLegalProc_twoStageProc η ξ hξ h1 h2 hu)
    (G.isStabilizing_twoStageProc η ξ h1 hu hstab) v
  rw [← hW, G.procOdometer_twoStageProc η ξ h1 h2, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (h1 v).ne, ENNReal.ofReal_toReal (h2 v).ne, hu v]

/-- `E.steps` (65beea4 lines 507-519), toppling in two stages: let `σ = η + ξ` where `η` stabilizes and `ξ ≥ 0`. (1) All
topplings of the first stage, parallel toppling of `η`, are legal for `σ` (lines 513-515). (2) If the second stage,
parallel toppling of `η + Δu_∞^η + ξ`, stabilizes, then the combined odometer is `u_∞^σ` (lines 516-518). -/
theorem toppling_in_two_stages [DecidableEq V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (hnt : Nontrivial V) (η ξ : V → ℝ) (hη : G.DivStabilizes η) (hξ : 0 ≤ ξ) :
    (∀ k v, G.parallelOdometer η (k + 1) v - G.parallelOdometer η k v ≤
      max (η v + ξ v + G.laplacian (G.parallelOdometer η k) v - 1) 0 / G.deg v) ∧
    (G.IsStabilizing G.parallelProc (η + G.laplacian (fun x => (G.divOdometerInf η x).toReal) + ξ) →
      ∀ v, G.divOdometerInf (η + ξ) v = G.divOdometerInf η v +
        procOdometer G.parallelProc (η + G.laplacian (fun x => (G.divOdometerInf η x).toReal) + ξ) v) :=
  ⟨G.parallelOdometer_succ_sub_le_of_nonneg η ξ hξ, fun hstab v =>
    G.divOdometerInf_eq_twoStage hs hsym hc η ξ hη hξ hstab v⟩

end LaplacianGrowth.Digraph
