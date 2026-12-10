import LaplacianGrowth.Continuum.BrownianD.OptionalStopping
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.HittingTime
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hitting times of closed sets by continuous processes, and stopping at them

FILL: standard facts, not printed. The solution of `x.brownian-motion-superharmonic-nonnegative`
(`chapter-solutions.tex`, pin 65beea4, lines 1336-1339) stops a martingale at `t ∧ τ_{∂D}`, where
`τ_{∂D} = hittingAfter Z (frontier D) 0` is the exit time (`τ_F := inf{t ≥ 0 : Z_t ∈ F}`,
`chapter-continuous-potential-theory.tex` lines 1441-1442). This file proves, for a process `Z` with values in a metric
space and continuous paths:

* `hittingAfter_le_coe_iff`: for a closed set `F`, `τ_F ≤ t` exactly when the path is in `F` at some time `s ≤ t`;
  `hittingAfter_mem_of_ne_top`: the path is in `F` at the time `τ_F` when it is finite.
* `isStoppingTime_hittingAfter_of_continuous`: `τ_F` is a stopping time of every filtration to which `Z` is strongly
  adapted; `isStoppingTime_hittingAfter_natural`: in particular of the natural filtration of `Z` (the filtration of
  the frozen statement). This extends `Continuum.Brownian.isStoppingTime_hittingAfter` (values in `ℂ`) to metric
  spaces, with a direct proof.
* `martingale_stoppedProcess_hittingAfter`: a martingale with continuous paths stopped at `τ_F` (Mathlib's
  `stoppedProcess`, the form of the frozen statement) is a martingale.
* `mem_of_lt_hittingAfter_frontier`, `stoppedProcess_hittingAfter_frontier_mem_closure`: for an open set `D` and a
  path started in `D`, the path is in `D` before `τ_{∂D}`, and the stopped path `Z_{t∧τ_{∂D}}` is in `closure D`.

Mathlib's `stoppedProcess u τ t ω` is `u (min t (τ ω)).untopA ω` (`τ` with values in `WithTop ℝ≥0`); it is
`u t ω` for `t ≤ τ ω` (`stoppedProcess_eq_of_le`) and `u τ ω` for `τ ω ≤ t` (`stoppedProcess_eq_of_ge`); a
function of the process is stopped by stopping the process (`stoppedProcess_comp`).

to upstream: Lattice-Probability
-/

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.BrownianD

variable {Ω E : Type*} {m : MeasurableSpace Ω} [MetricSpace E] {Z : ℝ≥0 → Ω → E} {F : Set E} {ω : Ω}

/-- FILL (`τ_F := inf{t ≥ 0 : Z_t ∈ F}`, lines 1441-1442 of the chapter on continuous potential theory): if a
continuous path meets the closed set `F`, the infimum is attained: `τ_F` is a time at which the path is in `F`. -/
theorem exists_hittingAfter_eq_mem (hF : IsClosed F) (hc : Continuous fun t => Z t ω) (hex : ∃ j, Z j ω ∈ F) :
    ∃ r : ℝ≥0, hittingAfter Z F 0 ω = r ∧ Z r ω ∈ F := by
  have hex' : ∃ j, 0 ≤ j ∧ Z j ω ∈ F := let ⟨j, hj⟩ := hex; ⟨j, (zero_le : (0 : ℝ≥0) ≤ j), hj⟩
  have hSeq : {i : ℝ≥0 | 0 ≤ i ∧ Z i ω ∈ F} = (fun i => Z i ω) ⁻¹' F := by
    ext i
    simp
  have hS : IsClosed {i : ℝ≥0 | 0 ≤ i ∧ Z i ω ∈ F} := hSeq ▸ hF.preimage hc
  refine ⟨sInf {i : ℝ≥0 | 0 ≤ i ∧ Z i ω ∈ F}, ?_, (hS.csInf_mem hex' (OrderBot.bddBelow _)).2⟩
  simp only [hittingAfter_def]
  rw [if_pos hex']

/-- FILL (lines 1441-1442): for a closed set `F` and a continuous path, `τ_F ≤ t` exactly when the path is in `F`
at some time `s ≤ t`. -/
theorem hittingAfter_le_coe_iff (hF : IsClosed F) (hc : Continuous fun t => Z t ω) (t : ℝ≥0) :
    hittingAfter Z F 0 ω ≤ t ↔ ∃ s ≤ t, Z s ω ∈ F := by
  constructor
  · intro h
    by_cases hex : ∃ j, Z j ω ∈ F
    · obtain ⟨r, hr, hrF⟩ := exists_hittingAfter_eq_mem hF hc hex
      rw [hr] at h
      exact ⟨r, by exact_mod_cast h, hrF⟩
    · have htop : hittingAfter Z F 0 ω = ⊤ :=
        hittingAfter_eq_top_iff.2 fun j _ hj => hex ⟨j, hj⟩
      rw [htop] at h
      exact absurd h (not_le.mpr (WithTop.coe_lt_top t))
  · rintro ⟨s, hs, hsF⟩
    exact (hittingAfter_le_of_mem ((zero_le : (0 : ℝ≥0) ≤ s)) hsF).trans (by exact_mod_cast hs)

/-- FILL (lines 1441-1442): for a closed set `F` and a continuous path, the path is in `F` at the time `τ_F` when it
is finite. -/
theorem hittingAfter_mem_of_ne_top (hF : IsClosed F) (hc : Continuous fun t => Z t ω)
    (hne : hittingAfter Z F 0 ω ≠ ⊤) : Z (hittingAfter Z F 0 ω).untopA ω ∈ F := by
  have hex : ∃ j, Z j ω ∈ F := by
    by_contra h
    exact hne (hittingAfter_eq_top_iff.2 fun j _ hj => h ⟨j, hj⟩)
  obtain ⟨r, hr, hrF⟩ := exists_hittingAfter_eq_mem hF hc hex
  rw [hr, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  exact hrF

/-- FILL (measurability, not discussed in the book): for a nonempty closed set `F` and continuous paths, the event
"the path is in `F` at some time `s ≤ t`" is "for every `n`, the path is within `1/(n+1)` of `F` at one of the times
`min(d_k, t)`", where `(d_k)` is a dense sequence of times. -/
theorem setOf_exists_le_mem_eq (hF : IsClosed F) (hFne : F.Nonempty) (hc : ∀ ω, Continuous fun t => Z t ω)
    (t : ℝ≥0) :
    {ω | ∃ s ≤ t, Z s ω ∈ F} =
      ⋂ n : ℕ, ⋃ k : ℕ, {ω | infDist (Z (min (TopologicalSpace.denseSeq ℝ≥0 k) t) ω) F < 1 / ((n : ℝ) + 1)} := by
  ext ω
  simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
  constructor
  · rintro ⟨s, hs, hsF⟩ n
    have hcont : Continuous fun q : ℝ≥0 => infDist (Z (min q t) ω) F :=
      continuous_infDist_pt F |>.comp ((hc ω).comp (continuous_id.min continuous_const))
    have hopen : IsOpen {q : ℝ≥0 | infDist (Z (min q t) ω) F < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt hcont continuous_const
    have hmem : s ∈ {q : ℝ≥0 | infDist (Z (min q t) ω) F < 1 / ((n : ℝ) + 1)} := by
      simp only [mem_setOf_eq, min_eq_left hs, infDist_zero_of_mem hsF]
      positivity
    exact (TopologicalSpace.denseRange_denseSeq (α := ℝ≥0)).exists_mem_open hopen ⟨s, hmem⟩
  · intro h
    have hg : ContinuousOn (fun s : ℝ≥0 => infDist (Z s ω) F) (Icc 0 t) :=
      (continuous_infDist_pt F |>.comp (hc ω)).continuousOn
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 ((zero_le : (0 : ℝ≥0) ≤ t))⟩ hg
    refine ⟨s₀, hs₀.2, ?_⟩
    rw [hF.mem_iff_infDist_zero hFne]
    refine le_antisymm ?_ infDist_nonneg
    by_contra hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (not_le.mp hpos)
    obtain ⟨k, hk⟩ := h n
    have hle : infDist (Z s₀ ω) F ≤ infDist (Z (min (TopologicalSpace.denseSeq ℝ≥0 k) t) ω) F :=
      hmin ⟨(zero_le : (0 : ℝ≥0) ≤ _), min_le_right _ _⟩
    linarith

/-- FILL (measurability): if `Z` is strongly adapted to `𝔽` and has continuous paths, and `F` is closed, the event
"the path is in `F` at some time `s ≤ t`" is in `𝔽_t`. -/
theorem measurableSet_exists_le_mem [MeasurableSpace E] [BorelSpace E] {𝔽 : Filtration ℝ≥0 m}
    (hZ : StronglyAdapted 𝔽 Z) (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (t : ℝ≥0) :
    MeasurableSet[𝔽 t] {ω | ∃ s ≤ t, Z s ω ∈ F} := by
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · subst hFe
    simp
  rw [setOf_exists_le_mem_eq hF hFne hc t]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => ?_
  have hZm : Measurable[𝔽 t] (Z (min (TopologicalSpace.denseSeq ℝ≥0 k) t)) :=
    ((hZ _).mono (𝔽.mono (min_le_right _ _))).measurable
  exact measurableSet_lt ((continuous_infDist_pt F).measurable.comp hZm) measurable_const

/-- FILL (measurability, lines 1441-1442): for a process strongly adapted to `𝔽` with continuous paths and a closed
set `F`, the hitting time `τ_F = hittingAfter Z F 0` is a stopping time of `𝔽`. -/
theorem isStoppingTime_hittingAfter_of_continuous [MeasurableSpace E] [BorelSpace E] {𝔽 : Filtration ℝ≥0 m}
    (hZ : StronglyAdapted 𝔽 Z) (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) :
    IsStoppingTime 𝔽 (hittingAfter Z F 0) := by
  intro t
  have e : {ω | hittingAfter Z F 0 ω ≤ (t : WithTop ℝ≥0)} = {ω | ∃ s ≤ t, Z s ω ∈ F} := by
    ext ω
    exact hittingAfter_le_coe_iff hF (hc ω) t
  rw [e]
  exact measurableSet_exists_le_mem hZ hc hF t

/-- FILL (measurability, lines 1441-1442): for a process with measurable values and continuous paths and a closed
set `F`, the hitting time `τ_F` is a stopping time of the natural filtration of `Z`. -/
theorem isStoppingTime_hittingAfter_natural [MeasurableSpace E] [BorelSpace E]
    (hm : ∀ t, StronglyMeasurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) :
    IsStoppingTime (Filtration.natural Z hm) (hittingAfter Z F 0) :=
  isStoppingTime_hittingAfter_of_continuous (Filtration.stronglyAdapted_natural hm) hc hF

/-- FILL (solution line 1338: "stopped at `t ∧ τ_{∂D}`"): a real martingale with continuous
paths, for a filtration to which `Z` is strongly adapted, stopped at the hitting time `τ_F` of a closed set by `Z`
(Mathlib's `stoppedProcess`), is a martingale. -/
theorem martingale_stoppedProcess_hittingAfter [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    [IsFiniteMeasure P] {𝔽 : Filtration ℝ≥0 m} (hZ : StronglyAdapted 𝔽 Z) (hcZ : ∀ ω, Continuous fun t => Z t ω)
    (hF : IsClosed F) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝔽 P) (hc : ∀ ω, Continuous fun t => M t ω) :
    Martingale (stoppedProcess M (hittingAfter Z F 0)) 𝔽 P :=
  martingale_stoppedProcess_of_continuous hM hc (isStoppingTime_hittingAfter_of_continuous hZ hcZ hF)

/-- Solution lines 1335-1336, "It is bounded on bounded time intervals, so we may stop it at a stopping time", and
line 1338, "stopped at `t ∧ τ_{∂D}`": a real martingale with continuous paths that is bounded on bounded time
intervals (`|M_r| ≤ C_t` for `r ≤ t`), for a filtration to which `Z` is strongly adapted, stopped at the hitting
time `τ_F` of a closed set by `Z`, is a martingale (`martingale_stoppedProcess_of_bounded`: the bound is the
dominating function of bounded convergence). -/
theorem martingale_stoppedProcess_hittingAfter_of_bounded [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    [IsFiniteMeasure P] {𝔽 : Filtration ℝ≥0 m} (hZ : StronglyAdapted 𝔽 Z) (hcZ : ∀ ω, Continuous fun t => Z t ω)
    (hF : IsClosed F) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝔽 P) (hc : ∀ ω, Continuous fun t => M t ω)
    (hb : ∀ t : ℝ≥0, ∃ C : ℝ, ∀ r ≤ t, ∀ ω, |M r ω| ≤ C) :
    Martingale (stoppedProcess M (hittingAfter Z F 0)) 𝔽 P :=
  martingale_stoppedProcess_of_bounded hM hc hb (isStoppingTime_hittingAfter_of_continuous hZ hcZ hF)

/-- FILL (solution line 1338, stopping at `τ_{∂D}`): for an open set `D` and a continuous path started in `D`, the path
is in `D` at every time before `τ_{∂D}`: the path on `[0, s]` is connected and does not meet `∂D`. -/
theorem mem_of_lt_hittingAfter_frontier {D : Set E} (hD : IsOpen D) (hc : Continuous fun t => Z t ω)
    (h0 : Z 0 ω ∈ D) {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) < hittingAfter Z (frontier D) 0 ω) : Z s ω ∈ D := by
  have hconn : IsPreconnected ((fun r => Z r ω) '' Icc 0 s) := isPreconnected_Icc.image _ hc.continuousOn
  refine hconn.subset_of_closure_inter_subset hD ⟨Z 0 ω, ⟨0, ⟨le_rfl, (zero_le : (0 : ℝ≥0) ≤ s)⟩, rfl⟩, h0⟩ ?_
    ⟨s, ⟨(zero_le : (0 : ℝ≥0) ≤ s), le_rfl⟩, rfl⟩
  rintro y ⟨hyc, r, hr, rfl⟩
  have hrτ : (r : WithTop ℝ≥0) < hittingAfter Z (frontier D) 0 ω :=
    lt_of_le_of_lt (by exact_mod_cast hr.2) hs
  have hnot := notMem_of_lt_hittingAfter hrτ ((zero_le : (0 : ℝ≥0) ≤ r))
  by_contra hy
  exact hnot ⟨hyc, fun hi => hy (interior_subset hi)⟩

/-- FILL (solution line 1339, `Z_{t∧τ_{∂D}}`): for an open set `D` and a continuous path started in `D`, the path
stopped at `τ_{∂D}` (Mathlib's `stoppedProcess`) is in `closure D` at every time. -/
theorem stoppedProcess_hittingAfter_frontier_mem_closure {D : Set E} (hD : IsOpen D)
    (hc : Continuous fun t => Z t ω) (h0 : Z 0 ω ∈ D) (t : ℝ≥0) :
    stoppedProcess Z (hittingAfter Z (frontier D) 0) t ω ∈ closure D := by
  rcases lt_or_ge (t : WithTop ℝ≥0) (hittingAfter Z (frontier D) 0 ω) with h | h
  · rw [stoppedProcess_eq_of_le h.le]
    exact subset_closure (mem_of_lt_hittingAfter_frontier hD hc h0 h)
  · rw [stoppedProcess_eq_of_ge h]
    exact frontier_subset_closure
      (hittingAfter_mem_of_ne_top isClosed_frontier hc (ne_top_of_le_ne_top WithTop.coe_ne_top h))

end LaplacianGrowth.Continuum.BrownianD
