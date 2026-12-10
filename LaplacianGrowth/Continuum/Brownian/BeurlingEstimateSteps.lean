import LaplacianGrowth.Continuum.BrownianBridge
import LaplacianGrowth.Continuum.PuncturedDiskDirichlet
import LatticeProb.Prob.BrownianOpenExit
import LatticeProb.Prob.BrownianOpenExitFinite
import LatticeProb.Prob.BrownianOpenExitStopping
import Mathlib.Probability.Process.HittingTime
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The Beurling estimate: hitting times, the exit from a bounded open set, and Step 1

`chapter-continuous-potential-theory.tex` (book pin `65beea4`), proof of Theorem `t.continuum-beurling`
(lines 1558-1639). This file has the parts of the proof that concern one bounded open set `D` (the book's `D_n`) and
one point `y` outside its closure (the book's `y ∈ K`):

* hitting times of closed sets by continuous paths (FILL for lines 1441-1442): the hitting time is attained
  (`exists_hittingAfter_eq_coe`), it is measurable (`measurable_hittingAfter`), and so is the process read at it
  (`measurable_stoppedValue_hittingAfter`);
* a planar Brownian motion started in a bounded open set `D` hits `∂D` almost surely
  (`ae_hittingAfter_frontier_lt_top`, `measure_hittingAfter_frontier_lt_top`; FILL for lines 1572-1573, where the
  exit time
  `T_n` is used as an almost surely finite time, and for line 1579);
* Step 1, lines 1575-1580: `w ↦ log|w - y|` is bounded and harmonic on `D` and continuous on its closure, so by
  Lemma `l.harmonic-exit`, `E_z log|Z_{T} - y| = log|z - y|` (`integral_log_norm_stoppedValue_sub`). The lemma
  `l.harmonic-exit` enters as the hypothesis `hexit` for the one process at hand (its case `E = ∅`, `f = h`).
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.Brownian.BeurlingEstimate

open LaplacianGrowth.Continuum.BrownianBridge

variable {Ω : Type*} {Z : ℝ≥0 → Ω → ℂ} {ω : Ω}

/-! ### Hitting times of closed sets by continuous paths -/

/-- FILL (lines 1441-1442, `τ_F = inf {t ≥ 0 : Z_t ∈ F}`): for a closed set `F` and a continuous path that visits `F`,
the infimum is attained: `τ_F` is a time `t₀`, the path is in `F` at `t₀` and not before. -/
theorem exists_hittingAfter_eq_coe {F : Set ℂ} (hF : IsClosed F) (hc : Continuous fun t => Z t ω)
    (h : ∃ t, Z t ω ∈ F) :
    ∃ t₀ : ℝ≥0, hittingAfter Z F 0 ω = t₀ ∧ Z t₀ ω ∈ F ∧ ∀ s < t₀, Z s ω ∉ F := by
  have h' : ∃ j, (0 : ℝ≥0) ≤ j ∧ Z j ω ∈ F := h.imp fun j hj => ⟨zero_le, hj⟩
  have hS : {i : ℝ≥0 | 0 ≤ i ∧ Z i ω ∈ F} = (fun t => Z t ω) ⁻¹' F := by
    ext i
    simp
  have hcl : IsClosed {i : ℝ≥0 | 0 ≤ i ∧ Z i ω ∈ F} := hS ▸ hF.preimage hc
  have hmem := hcl.csInf_mem h' (OrderBot.bddBelow _)
  refine ⟨sInf {i : ℝ≥0 | 0 ≤ i ∧ Z i ω ∈ F}, by rw [hittingAfter, if_pos h'], hmem.2, fun s hs hsF => ?_⟩
  exact (not_le.2 hs) (csInf_le (OrderBot.bddBelow _) ⟨zero_le, hsF⟩)

/-- FILL (lines 1441-1442): a continuous path is in the closed set `F` at a finite hitting time `τ_F`. -/
theorem stoppedValue_hittingAfter_mem {F : Set ℂ} (hF : IsClosed F) (hc : Continuous fun t => Z t ω)
    (h : hittingAfter Z F 0 ω < ⊤) : stoppedValue Z (hittingAfter Z F 0) ω ∈ F := by
  have hex : ∃ t, Z t ω ∈ F := by
    by_contra hno
    exact h.ne (hittingAfter_eq_top_iff.2 fun j _ hj => hno ⟨j, hj⟩)
  obtain ⟨t₀, ht₀, hmem, -⟩ := exists_hittingAfter_eq_coe hF hc hex
  rw [stoppedValue, ht₀]
  exact hmem

/-- The exit time of the Lattice-Probability library depends only on the times at which the path is outside the set. -/
theorem openExitTime_congr {E E' : Type*} {B : ℝ≥0 → Ω → E} {B' : ℝ≥0 → Ω → E'} {U : Set E} {U' : Set E'}
    (h : ∀ t, B t ω ∈ U ↔ B' t ω ∈ U') :
    LatticeProb.openExitTime B U ω = LatticeProb.openExitTime B' U' ω :=
  le_antisymm (le_iInf fun t => LatticeProb.openExitTime_le_of_not_mem fun hh => t.2 ((h _).1 hh))
    (le_iInf fun t => LatticeProb.openExitTime_le_of_not_mem fun hh => t.2 ((h _).2 hh))

/-- FILL (lines 1441-1442): the hitting time `τ_F` is the exit time from the complement of `F`, in the sense of the
Lattice-Probability library (`[0, ∞]` is `ℝ≥0∞` there). -/
theorem hittingAfter_eq_openExitTime (Z : ℝ≥0 → Ω → ℂ) (F : Set ℂ) (ω : Ω) :
    (hittingAfter Z F 0 ω : ℝ≥0∞) = LatticeProb.openExitTime Z Fᶜ ω := by
  have key : ∀ t : ℝ≥0, (hittingAfter Z F 0 ω : ℝ≥0∞) < t ↔ LatticeProb.openExitTime Z Fᶜ ω < t := by
    intro t
    rw [LatticeProb.openExitTime, iInf_lt_iff]
    constructor
    · intro h
      obtain ⟨j, hj, hjF⟩ := hittingAfter_lt_iff.1 h
      exact ⟨⟨j, fun hc => hc hjF⟩, ENNReal.coe_lt_coe.2 hj.2⟩
    · rintro ⟨⟨j, hj⟩, hjt⟩
      exact hittingAfter_lt_iff.2 ⟨j, ⟨zero_le, ENNReal.coe_lt_coe.1 hjt⟩, not_not.1 hj⟩
  refine le_antisymm (ENNReal.le_of_forall_nnreal_lt fun t ht => ?_) (ENNReal.le_of_forall_nnreal_lt fun t ht => ?_)
  · exact le_of_not_gt fun h => lt_irrefl _ (ht.trans ((key t).2 h))
  · exact le_of_not_gt fun h => lt_irrefl _ (ht.trans ((key t).1 h))

section Measurable

variable [MeasurableSpace Ω]

/-- FILL (lines 1441-1442; the header of the frozen statements, reason 2): for a closed set `F` and a process with
measurable values and continuous paths, the hitting time `τ_F` is a random variable with values in `[0, ∞]`. From
`LatticeProb.measurable_openExitTime` for the process `libProcess Z` and the open set `libPointInv ⁻¹' Fᶜ`. -/
theorem measurable_hittingAfter {F : Set ℂ} (hF : IsClosed F) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) : Measurable fun ω => (hittingAfter Z F 0 ω : ℝ≥0∞) := by
  have hU : IsOpen (libPointInv ⁻¹' Fᶜ) := hF.isOpen_compl.preimage continuous_libPointInv
  have h := LatticeProb.measurable_openExitTime (B := libProcess Z)
    (fun t => (continuous_libPoint.measurable.comp (hm t)).stronglyMeasurable)
    (fun ω => continuous_libPoint.comp (hc ω)) hU
  have heq : (fun ω => (hittingAfter Z F 0 ω : ℝ≥0∞)) =
      LatticeProb.openExitTime (libProcess Z) (libPointInv ⁻¹' Fᶜ) := by
    funext ω
    rw [hittingAfter_eq_openExitTime]
    exact openExitTime_congr fun t => by simp [libProcess, libPointInv_libPoint]
  rw [heq]
  exact h

/-- FILL (line 1580, `Z_{T_n}` is a random variable): for a closed set `F` and a process with measurable values and
continuous paths, `Z_{τ_F} = stoppedValue Z τ_F` is measurable. -/
theorem measurable_stoppedValue_hittingAfter {F : Set ℂ} (hF : IsClosed F) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) : Measurable (stoppedValue Z (hittingAfter Z F 0)) := by
  have hτ := measurable_hittingAfter hF hm hc
  have hun : Measurable fun x : ℝ≥0∞ => WithTop.untopA x := by
    have he : (fun x : ℝ≥0∞ => WithTop.untopA x) =
        fun x => if x = ⊤ then WithTop.untopA (⊤ : ℝ≥0∞) else x.toNNReal := by
      funext x
      by_cases hx : x = ⊤
      · rw [if_pos hx, hx]
      · rw [if_neg hx]
        lift x to ℝ≥0 using hx
        rfl
    rw [he]
    exact Measurable.ite (measurableSet_singleton _) measurable_const ENNReal.measurable_toNNReal
  have hjoint : Measurable (Function.uncurry Z) := measurable_uncurry_of_continuous_of_measurable hc hm
  exact hjoint.comp ((hun.comp hτ).prodMk measurable_id)

/-! ### A planar Brownian motion leaves a bounded open set -/

/-- FILL (lines 1572-1573, the exit time `T_n` of `Z` from the bounded open set `D_n`; line 1579, the hypothesis
`P_z{τ_{∂D} < ∞} = 1` of Lemma `l.harmonic-exit`): a planar Brownian motion from a point `z` of a bounded open set `D`,
with continuous paths, hits `∂D` almost surely. The motion leaves the bounded set almost surely
(`LatticeProb.ae_openExitTime_ne_top` for `libProcess Z`), and a continuous path that starts in the open set `D` is on
`∂D` at its exit time (`LatticeProb.openExitTime_mem_frontier`). -/
theorem ae_hittingAfter_frontier_lt_top {P : Measure Ω} {z : ℂ} (hZ : IsPlanarBrownian P Z z)
    (hc : ∀ ω, Continuous fun t => Z t ω) {D : Set ℂ} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hz : z ∈ D) :
    ∀ᵐ ω ∂P, hittingAfter Z (frontier D) 0 ω < ⊤ := by
  have hU : Bornology.IsBounded (libPointInv ⁻¹' D) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
    refine isBounded_iff_forall_norm_le.2 ⟨C, fun v hv => ?_⟩
    have h1 : ‖libPointInv v‖ = Real.sqrt 2 * ‖v‖ := by
      rw [libPointInv, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), LinearIsometryEquiv.norm_map]
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have h3 := hC _ hv
    nlinarith [norm_nonneg v]
  filter_upwards [LatticeProb.ae_openExitTime_ne_top one_le_two hZ.isBrownianSpace hU, hZ.ae_eval_zero] with ω hω h0
  have h1 : LatticeProb.openExitTime Z D ω ≠ ⊤ := by
    rwa [openExitTime_congr (B' := libProcess Z) (U' := libPointInv ⁻¹' D) fun t => by
      simp [libProcess, libPointInv_libPoint]]
  have hfr := LatticeProb.openExitTime_mem_frontier hD (hc ω) (by rw [h0]; exact hz) h1
  rw [lt_top_iff_ne_top, Ne, hittingAfter_eq_top_iff]
  exact fun h => h _ zero_le hfr

/-- FILL (line 1579, the hypothesis `P_z{τ_{∂D} < ∞} = 1` of Lemma `l.harmonic-exit` for `D = D_n`): a planar Brownian
motion from a point of a bounded open set `D`, with continuous paths, has `P{τ_{∂D} < ∞} = 1`. -/
theorem measure_hittingAfter_frontier_lt_top {P : Measure Ω} [IsProbabilityMeasure P] {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) (hc : ∀ ω, Continuous fun t => Z t ω) {D : Set ℂ} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hz : z ∈ D) : P {ω | hittingAfter Z (frontier D) 0 ω < ⊤} = 1 :=
  (measure_congr (eventuallyEq_univ.2 (ae_hittingAfter_frontier_lt_top hZ hc hD hb hz))).trans measure_univ

end Measurable

/-! ### Step 1 (lines 1575-1580) -/

/-- Lines 1577-1578, "the function `w ↦ log|w - y|` is […] harmonic": on `ℂ ∖ {y}`. From the harmonicity of `log(1/|x|)`
on `ℂ ∖ {0}` (`PuncturedDiskDirichlet.isMVHarmonicAt_eps_log_complex`, line 443 of the chapter) and the composition
with the holomorphic map `w ↦ w - y` (`Planar.isMVHarmonicOn_comp`, `l.harmonic-holomorphic-composition`). -/
theorem isMVHarmonicOn_log_norm_sub (y : ℂ) : IsMVHarmonicOn ({y}ᶜ : Set ℂ) fun w => Real.log ‖w - y‖ := by
  have h0 : IsMVHarmonicOn ({0}ᶜ : Set ℂ) fun x : ℂ => (-1 : ℝ) * Real.log (1 / ‖x‖) := fun x hx =>
    PuncturedDiskDirichlet.isMVHarmonicAt_eps_log_complex (-1) hx
  have h := Planar.isMVHarmonicOn_comp (Ω₁ := ({y}ᶜ : Set ℂ)) isOpen_compl_singleton isOpen_compl_singleton h0
    (ψ := fun w => w - y) (differentiable_id.sub_const y).differentiableOn fun w hw => sub_ne_zero.2 hw
  have he : ((fun x : ℂ => (-1 : ℝ) * Real.log (1 / ‖x‖)) ∘ fun w => w - y) = fun w => Real.log ‖w - y‖ := by
    funext w
    simp [Real.log_inv]
  rwa [he] at h

/-- Lines 1577-1578, "the function `w ↦ log|w - y|` is […] continuous on `\overline{D_n}`": at every point other than
`y`. -/
theorem continuousAt_log_norm_sub {y w : ℂ} (h : w ≠ y) : ContinuousAt (fun w : ℂ => Real.log ‖w - y‖) w :=
  ((continuous_id.sub continuous_const).norm.continuousAt).log (norm_ne_zero_iff.2 (sub_ne_zero.2 h))

/-- Step 1, lines 1577-1580: "Since `\overline{D_n}` does not meet `K`, the function `w ↦ log|w - y|` is bounded and
harmonic on `D_n` and continuous on `\overline{D_n}`, so by Lemma `l.harmonic-exit` with `D = D_n` and `E = ∅` we have
`E_z log|Z_{T_n} - y| = log|z - y|`." Here `D` is a bounded open set, `z ∈ D`, `y ∉ \overline D`, and `Z_{T}` is
`stoppedValue Z τ_{∂D}`; `hexit` is the conclusion of Lemma `l.harmonic-exit` for the process `Z` (case `E = ∅`,
`f = h`). FILL: the function is bounded on the compact set `\overline D`, on which it is continuous; `P{τ_{∂D} < ∞} = 1`
(`measure_hittingAfter_frontier_lt_top`); the integral over `{τ_{∂D} < ∞}` is the integral over `Ω`; integrability. -/
theorem integral_log_norm_stoppedValue_sub [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hexit : ∀ D : Set ℂ, IsOpen D → z ∈ D → ∀ h : ℂ → ℝ, IsMVHarmonicOn D h → (∃ C : ℝ, ∀ w ∈ D, |h w| ≤ C) →
      Measurable ((frontier D).restrict h) → (∃ C : ℝ, ∀ y ∈ frontier D, |h y| ≤ C) →
      (∀ y ∈ frontier D, Tendsto h (𝓝[D] y) (𝓝 (h y))) →
      P {ω | hittingAfter Z (frontier D) 0 ω < ⊤} = 1 →
      h z = ∫ ω in {ω | hittingAfter Z (frontier D) 0 ω < ⊤},
        h (stoppedValue Z (hittingAfter Z (frontier D) 0) ω) ∂P)
    {D : Set ℂ} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hz : z ∈ D) {y : ℂ} (hy : y ∉ closure D) :
    Integrable (fun ω => Real.log ‖stoppedValue Z (hittingAfter Z (frontier D) 0) ω - y‖) P ∧
      ∫ ω, Real.log ‖stoppedValue Z (hittingAfter Z (frontier D) 0) ω - y‖ ∂P = Real.log ‖z - y‖ := by
  have hne : ∀ w ∈ closure D, w ≠ y := fun w hw e => hy (e ▸ hw)
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    (f := fun w : ℂ => Real.log ‖w - y‖) fun w hw => (continuousAt_log_norm_sub (hne w hw)).continuousWithinAt
  have hmeas : Measurable fun w : ℂ => Real.log ‖w - y‖ :=
    Real.measurable_log.comp (measurable_norm.comp (measurable_id.sub_const y))
  have hae := ae_hittingAfter_frontier_lt_top hZ hc hD hb hz
  have hE := hexit D hD hz (fun w => Real.log ‖w - y‖)
    (fun w hw => isMVHarmonicOn_log_norm_sub y w (hne w (subset_closure hw)))
    ⟨C, fun w hw => hC w (subset_closure hw)⟩ (hmeas.comp measurable_subtype_coe)
    ⟨C, fun w hw => hC w (frontier_subset_closure hw)⟩
    (fun w hw => (continuousAt_log_norm_sub (hne w (frontier_subset_closure hw))).tendsto.mono_left
      nhdsWithin_le_nhds)
    (measure_hittingAfter_frontier_lt_top hZ hc hD hb hz)
  rw [Measure.restrict_eq_self_of_ae_mem (s := {ω | hittingAfter Z (frontier D) 0 ω < ⊤}) hae] at hE
  refine ⟨Integrable.of_bound
    (hmeas.comp (measurable_stoppedValue_hittingAfter isClosed_frontier hm hc)).aestronglyMeasurable C ?_, hE.symm⟩
  filter_upwards [hae] with ω hω
  exact hC _ (frontier_subset_closure (stoppedValue_hittingAfter_mem isClosed_frontier (hc ω) hω))

end LaplacianGrowth.Continuum.Brownian.BeurlingEstimate
