import LaplacianGrowth.Continuum.Basic
import LaplacianGrowth.Continuum.BrownianBridge
import LaplacianGrowth.Continuum.Brownian.Invariance
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

/-!
# Hitting times of closed sets as functions of the path

The section on harmonic measure of the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex`) opens with: "Throughout this section `Z = (Z_t)_{t ≥ 0}` is planar Brownian
motion, and `τ_F := inf{t ≥ 0 : Z_t ∈ F}` is its hitting time of a Borel set `F ⊂ ℝ²`" (lines 1441-1442). The book then
writes probabilities such as `P_z{τ_F < τ_G}` as functions of the starting point `z` and uses the strong Markov
property for them. It does not discuss measurability: every result of this file is a FILL for lines 1441-1442, for
closed sets `F` (the sets of the frozen statements are closed).

* `pathHit F w : ℝ≥0∞`: the hitting time of `F` by an arbitrary path `w : ℝ≥0 → ℂ`, defined through countably many
  times only, so that `measurable_pathHit` holds for the product σ-algebra of `ℝ≥0 → ℂ`.
* `pathHit_eq_iInf`: for a continuous path and a closed set, `pathHit F w = inf{t : w t ∈ F}`.
* `pathHit_mem`, `notMem_of_lt_pathHit`, `pathHit_anti`, `pathHit_union`, `pathHit_eq_add_pathHit_shift`,
  `pathHit_mul`, `pathHit_conj`, `pathHit_add`: the path is in `F` at the hitting time and not before; monotonicity;
  union; shift of the path; images under `w ↦ c w`, `w ↦ w̄`, `w ↦ a + w`.
* `hittingAfter_eq_pathHit`: for a process `Z` with continuous paths, `τ_F = hittingAfter Z F 0` is `pathHit F` of
  the path.
* `isStoppingTime_hittingAfter`, `measurable_hittingAfter`, `measurableSet_hittingAfter_lt`: `τ_F` is a stopping time
  of the natural filtration of `Z`, and the events `{τ_F < τ_G}`, `{τ_F ≤ τ_G}`, `{τ_F < ∞}` are measurable.
* `measure_path_mem_eq`, `measure_hittingAfter_lt_eq`: the probability of an event of the path, in particular of
  `{τ_F < τ_G}`, is the same for every planar Brownian motion from `z` with measurable values and continuous paths.
* `measure_hittingAfter_lt_rotate`, `measure_hittingAfter_lt_conj`: the same probabilities for the motion from `c z`
  (`|c| = 1`) and the sets `c F`, `c G`, and for the motion from `z̄` and the reflected sets.
-/

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

variable {F G : Set ℂ} {w : ℝ≥0 → ℂ}

/-! ### The hitting time of one path -/

/-- FILL (lines 1441-1442 of the chapter on continuous potential theory, pin 65beea4: "`τ_F := inf{t ≥ 0 : Z_t ∈ F}`"):
the event "the path `w` is in `F` at some time `s ≤ t`" written through countably many times only. `F` is nonempty
and for every `n` the path is within `1/(n+1)` of `F` at one of the times `min(d_k, t)`, where `(d_k)` is a dense
sequence of times. For a continuous path and a closed set this says that `w s ∈ F` for some `s ≤ t`
(`pathHitBy_iff`). -/
def pathHitBy (F : Set ℂ) (w : ℝ≥0 → ℂ) (t : ℝ≥0) : Prop :=
  F.Nonempty ∧ ∀ n : ℕ, ∃ k : ℕ, Metric.infDist (w (min (denseSeq ℝ≥0 k) t)) F < 1 / ((n : ℝ) + 1)

open Classical in
/-- FILL (lines 1441-1442 of the chapter on continuous potential theory, pin 65beea4: "`τ_F := inf{t ≥ 0 : Z_t ∈ F}`"):
the hitting time of `F` by a path `w : ℝ≥0 → ℂ`, as a function of the path: the infimum of the times `d_k` of a dense
sequence by which the path has been in `F` (`pathHitBy`), and `∞` if there is none. It is defined for every path
through countably many times, so it is measurable for the product σ-algebra (`measurable_pathHit`); for a continuous
path and a closed set it is `inf{t : w t ∈ F}` (`pathHit_eq_iInf`). -/
def pathHit (F : Set ℂ) (w : ℝ≥0 → ℂ) : ℝ≥0∞ :=
  ⨅ k : ℕ, if pathHitBy F w (denseSeq ℝ≥0 k) then ((denseSeq ℝ≥0 k : ℝ≥0) : ℝ≥0∞) else ⊤

/-- FILL (measurability, not discussed in the book; lines 1441-1442): if `X_s` is measurable for every `s ≤ t`, then
the event "`X` has been in `F` by time `t`" (`pathHitBy`) is measurable, for any σ-algebra. -/
theorem measurableSet_pathHitBy {α : Type*} {m : MeasurableSpace α} (F : Set ℂ) (X : α → ℝ≥0 → ℂ) (t : ℝ≥0)
    (hX : ∀ s ≤ t, Measurable[m] fun a => X a s) : MeasurableSet[m] {a | pathHitBy F (X a) t} := by
  by_cases hne : F.Nonempty
  · have e : {a | pathHitBy F (X a) t} = ⋂ n : ℕ, ⋃ k : ℕ,
        (fun a => X a (min (denseSeq ℝ≥0 k) t)) ⁻¹' {x | Metric.infDist x F < 1 / ((n : ℝ) + 1)} := by
      ext a
      simp [pathHitBy, hne]
    rw [e]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => ?_
    exact hX _ (min_le_right _ _) (isOpen_lt (Metric.continuous_infDist_pt F) continuous_const).measurableSet
  · have e : {a | pathHitBy F (X a) t} = ∅ := by
      ext a
      simp [pathHitBy, hne]
    rw [e]
    exact MeasurableSet.empty

/-- FILL (measurability, not discussed in the book; lines 1441-1442): the hitting time `pathHit F` is a measurable
function of the path, for the product σ-algebra of `ℝ≥0 → ℂ`. -/
theorem measurable_pathHit (F : Set ℂ) : Measurable (pathHit F) := by
  classical
  unfold pathHit
  refine Measurable.iInf fun k => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_pathHitBy F (fun w => w) _ fun s _ => measurable_pi_apply s

/-- FILL (lines 1441-1442): for a continuous path `w` and a closed set `F`, the path has been in `F` by time `t`
(`pathHitBy`) if and only if `w s ∈ F` for some `s ≤ t`. The distance from `w` to `F` is continuous on the compact
interval `[0, t]`, so it attains its minimum there. -/
theorem pathHitBy_iff (hF : IsClosed F) (hw : Continuous w) (t : ℝ≥0) :
    pathHitBy F w t ↔ ∃ s ≤ t, w s ∈ F := by
  constructor
  · rintro ⟨hne, h⟩
    obtain ⟨s, hs, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn
      ⟨0, Set.left_mem_Icc.2 zero_le⟩
      (f := fun r => Metric.infDist (w r) F) ((Metric.continuous_infDist_pt F).comp hw).continuousOn
    refine ⟨s, hs.2, (hF.mem_iff_infDist_zero hne).2 ?_⟩
    by_contra hpos
    have hpos' : 0 < Metric.infDist (w s) F := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hpos)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos'
    obtain ⟨k, hk⟩ := h n
    have hle : Metric.infDist (w s) F ≤ Metric.infDist (w (min (denseSeq ℝ≥0 k) t)) F :=
      isMinOn_iff.1 hmin _ ⟨zero_le, min_le_right _ _⟩
    exact absurd (hle.trans_lt (hk.trans hn)) (lt_irrefl _)
  · rintro ⟨s, hs, hsF⟩
    refine ⟨⟨_, hsF⟩, fun n => ?_⟩
    have hφ : Continuous fun r : ℝ≥0 => Metric.infDist (w (min r t)) F :=
      (Metric.continuous_infDist_pt F).comp (hw.comp (continuous_id.min continuous_const))
    have hopen : IsOpen {r : ℝ≥0 | Metric.infDist (w (min r t)) F < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt hφ continuous_const
    have hmem : s ∈ {r : ℝ≥0 | Metric.infDist (w (min r t)) F < 1 / ((n : ℝ) + 1)} := by
      rw [Set.mem_setOf_eq, min_eq_left hs, Metric.infDist_zero_of_mem hsF]
      positivity
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Dense.exists_mem_open (denseRange_denseSeq ℝ≥0) hopen ⟨s, hmem⟩
    exact ⟨k, hk⟩

/-- FILL (lines 1441-1442): for a continuous path and a closed set `F`, if `w t ∈ F` then the hitting time of `F` is at
most `t`. -/
theorem pathHit_le_of_mem (hF : IsClosed F) (hw : Continuous w) {t : ℝ≥0} (ht : w t ∈ F) :
    pathHit F w ≤ t := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨_, ⟨k, rfl⟩, hk1, hk2⟩ :=
    Dense.exists_between (denseRange_denseSeq ℝ≥0) (lt_add_of_pos_right t hε)
  have hby : pathHitBy F w (denseSeq ℝ≥0 k) := (pathHitBy_iff hF hw _).2 ⟨t, hk1.le, ht⟩
  calc pathHit F w
      ≤ if pathHitBy F w (denseSeq ℝ≥0 k) then ((denseSeq ℝ≥0 k : ℝ≥0) : ℝ≥0∞) else ⊤ := iInf_le _ k
    _ = ((denseSeq ℝ≥0 k : ℝ≥0) : ℝ≥0∞) := if_pos hby
    _ ≤ (t : ℝ≥0∞) + ε := by exact_mod_cast hk2.le

/-- FILL (lines 1441-1442: the infimum in "`τ_F := inf{t ≥ 0 : Z_t ∈ F}`" is attained for a closed set): for a
continuous path and a closed set `F`, if the hitting time is finite then it is a time `t` with `w t ∈ F`, and `t` is
the least such time. -/
theorem exists_pathHit_eq (hF : IsClosed F) (hw : Continuous w) (h : pathHit F w ≠ ⊤) :
    ∃ t : ℝ≥0, w t ∈ F ∧ pathHit F w = t ∧ ∀ s, w s ∈ F → t ≤ s := by
  classical
  have hcl : IsClosed {s : ℝ≥0 | w s ∈ F} := hF.preimage hw
  have hne : {s : ℝ≥0 | w s ∈ F}.Nonempty := by
    by_contra hemp
    apply h
    unfold pathHit
    refine iInf_eq_top.2 fun k => if_neg fun hby => ?_
    obtain ⟨s, -, hs⟩ := (pathHitBy_iff hF hw _).1 hby
    exact hemp ⟨s, hs⟩
  have hmem : w (sInf {s : ℝ≥0 | w s ∈ F}) ∈ F := hcl.csInf_mem hne (OrderBot.bddBelow _)
  refine ⟨sInf {s : ℝ≥0 | w s ∈ F}, hmem, le_antisymm (pathHit_le_of_mem hF hw hmem) ?_,
    fun s hs => csInf_le (OrderBot.bddBelow _) hs⟩
  unfold pathHit
  refine le_iInf fun k => ?_
  by_cases hby : pathHitBy F w (denseSeq ℝ≥0 k)
  · rw [if_pos hby]
    obtain ⟨s, hsk, hs⟩ := (pathHitBy_iff hF hw _).1 hby
    exact ENNReal.coe_le_coe.2 ((csInf_le (s := {s : ℝ≥0 | w s ∈ F}) (OrderBot.bddBelow _) hs).trans hsk)
  · rw [if_neg hby]
    exact le_top

/-- FILL (lines 1441-1442): for a continuous path and a closed set `F`, the hitting time is at most `t` if and only if
`w s ∈ F` for some `s ≤ t`. -/
theorem pathHit_le_iff (hF : IsClosed F) (hw : Continuous w) (t : ℝ≥0) :
    pathHit F w ≤ t ↔ ∃ s ≤ t, w s ∈ F := by
  constructor
  · intro h
    obtain ⟨u, hu, e, -⟩ := exists_pathHit_eq hF hw (ne_top_of_le_ne_top ENNReal.coe_ne_top h)
    rw [e] at h
    exact ⟨u, ENNReal.coe_le_coe.1 h, hu⟩
  · rintro ⟨s, hs, hsF⟩
    exact (pathHit_le_of_mem hF hw hsF).trans (ENNReal.coe_le_coe.2 hs)

/-- FILL (lines 1441-1442): for a continuous path and a closed set `F`, the hitting time is `∞` if and only if the path
never is in `F`. -/
theorem pathHit_eq_top_iff (hF : IsClosed F) (hw : Continuous w) : pathHit F w = ⊤ ↔ ∀ t, w t ∉ F := by
  constructor
  · intro h t ht
    have hle := pathHit_le_of_mem hF hw ht
    rw [h] at hle
    exact ENNReal.coe_ne_top (top_le_iff.1 hle)
  · intro h
    by_contra hne
    obtain ⟨t, ht, -⟩ := exists_pathHit_eq hF hw hne
    exact h t ht

/-- FILL (lines 1441-1442 of the chapter on continuous potential theory, pin 65beea4:
"`τ_F := inf{t ≥ 0 : Z_t ∈ F}`"): for a continuous path `w` and a closed set `F`, `pathHit F w` is the infimum of the
times `t` with `w t ∈ F` (and `∞` if there is none). -/
theorem pathHit_eq_iInf (hF : IsClosed F) (hw : Continuous w) :
    pathHit F w = ⨅ t : {t : ℝ≥0 // w t ∈ F}, ((t : ℝ≥0) : ℝ≥0∞) := by
  refine le_antisymm (le_iInf fun t => pathHit_le_of_mem hF hw t.2) ?_
  by_cases h : pathHit F w = ⊤
  · rw [h]
    exact le_top
  · obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq hF hw h
    rw [e]
    exact iInf_le (fun t : {t : ℝ≥0 // w t ∈ F} => ((t : ℝ≥0) : ℝ≥0∞)) ⟨t, ht⟩

/-- FILL (lines 1441-1442): a continuous path is in the closed set `F` at its hitting time of `F`, if that time is
finite. -/
theorem pathHit_mem (hF : IsClosed F) (hw : Continuous w) (h : pathHit F w < ⊤) :
    w (pathHit F w).toNNReal ∈ F := by
  obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq hF hw h.ne
  rw [e, ENNReal.toNNReal_coe]
  exact ht

/-- FILL (lines 1441-1442): a continuous path is not in the closed set `F` before its hitting time of `F`. -/
theorem notMem_of_lt_pathHit (hF : IsClosed F) (hw : Continuous w) {s : ℝ≥0}
    (h : (s : ℝ≥0∞) < pathHit F w) : w s ∉ F :=
  fun hs => absurd (pathHit_le_of_mem hF hw hs) (not_le.2 h)

/-! ### Monotonicity, union, shift, images -/

/-- If `F ⊆ G` and the path has been in `F` by time `t` (`pathHitBy`), then it has been in `G` by time `t`. -/
theorem pathHitBy_mono (h : F ⊆ G) {t : ℝ≥0} (hb : pathHitBy F w t) : pathHitBy G w t :=
  ⟨hb.1.mono h, fun n => (hb.2 n).imp fun _ hk => (Metric.infDist_le_infDist_of_subset h hb.1).trans_lt hk⟩

/-- FILL (lines 1441-1442; monotonicity of `τ_F` in `F`): if `F ⊆ G` then `τ_G ≤ τ_F`, for every path. -/
theorem pathHit_anti (h : F ⊆ G) (w : ℝ≥0 → ℂ) : pathHit G w ≤ pathHit F w := by
  classical
  unfold pathHit
  refine iInf_mono fun k => ?_
  by_cases hb : pathHitBy F w (denseSeq ℝ≥0 k)
  · rw [if_pos hb, if_pos (pathHitBy_mono h hb)]
  · rw [if_neg hb]
    exact le_top

/-- FILL (lines 1441-1442): comparison of the hitting times of two continuous paths and two closed sets: if `w` is in
`F` whenever `w'` is in `F'`, then the hitting time of `F` by `w` is at most that of `F'` by `w'`. -/
theorem pathHit_le_pathHit {F' : Set ℂ} {w' : ℝ≥0 → ℂ} (hF : IsClosed F) (hw : Continuous w)
    (hF' : IsClosed F') (hw' : Continuous w') (h : ∀ t, w' t ∈ F' → w t ∈ F) :
    pathHit F w ≤ pathHit F' w' := by
  by_cases htop : pathHit F' w' = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq hF' hw' htop
    rw [e]
    exact pathHit_le_of_mem hF hw (h t ht)

/-- FILL (lines 1441-1442): `τ_{F ∪ G} = min(τ_F, τ_G)` for a continuous path and closed sets `F`, `G`. -/
theorem pathHit_union (hF : IsClosed F) (hG : IsClosed G) (hw : Continuous w) :
    pathHit (F ∪ G) w = min (pathHit F w) (pathHit G w) := by
  refine le_antisymm (le_min (pathHit_anti Set.subset_union_left w) (pathHit_anti Set.subset_union_right w)) ?_
  by_cases htop : pathHit (F ∪ G) w = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq (hF.union hG) hw htop
    rw [e]
    rcases ht with ht | ht
    · exact min_le_of_left_le (pathHit_le_of_mem hF hw ht)
    · exact min_le_of_right_le (pathHit_le_of_mem hG hw ht)

/-- FILL (for the strong Markov property at a time `s ≤ τ_F`, as in lines 1473-1474 of the chapter on continuous
potential theory, pin 65beea4): for a continuous path `w`, a closed set `F` and a time `s ≤ τ_F`, the hitting time of
`F` is `s` plus the hitting time of `F` by the path `t ↦ w (s + t)`. -/
theorem pathHit_eq_add_pathHit_shift (hF : IsClosed F) (hw : Continuous w) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) ≤ pathHit F w) : pathHit F w = s + pathHit F (fun t => w (s + t)) := by
  have hw' : Continuous fun t => w (s + t) := hw.comp (continuous_const.add continuous_id)
  refine le_antisymm ?_ ?_
  · by_cases htop : pathHit F (fun t => w (s + t)) = ⊤
    · rw [htop, add_top]
      exact le_top
    · obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq hF hw' htop
      rw [e, ← ENNReal.coe_add]
      exact pathHit_le_of_mem hF hw ht
  · by_cases htop : pathHit F w = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨u, hu, e, -⟩ := exists_pathHit_eq hF hw htop
      rw [e] at hs ⊢
      have hsu : s ≤ u := ENNReal.coe_le_coe.1 hs
      have hmem : (fun t => w (s + t)) (u - s) ∈ F := by
        show w (s + (u - s)) ∈ F
        rw [add_tsub_cancel_of_le hsu]
        exact hu
      calc (s : ℝ≥0∞) + pathHit F (fun t => w (s + t))
          ≤ (s : ℝ≥0∞) + ((u - s : ℝ≥0) : ℝ≥0∞) := add_le_add le_rfl (pathHit_le_of_mem hF hw' hmem)
        _ = (u : ℝ≥0∞) := by rw [← ENNReal.coe_add, add_tsub_cancel_of_le hsu]

/-- FILL (the common statement of `pathHit_mul`, `pathHit_conj`, `pathHit_add`): for a continuous injective map `L` of
`ℂ` with `L(F)` closed, the hitting time of `L(F)` by the path `L w` is the hitting time of `F` by `w`. -/
theorem pathHit_image {L : ℂ → ℂ} (hL : Continuous L) (hinj : Function.Injective L) (hF : IsClosed F)
    (hLF : IsClosed (L '' F)) (hw : Continuous w) : pathHit (L '' F) (fun t => L (w t)) = pathHit F w :=
  le_antisymm (pathHit_le_pathHit hLF (hL.comp hw) hF hw fun _ ht => Set.mem_image_of_mem L ht)
    (pathHit_le_pathHit hF hw hLF (hL.comp hw) fun _ ht => hinj.mem_set_image.1 ht)

/-- The image of a closed set under `z ↦ c z`, `c ≠ 0`, is closed. -/
theorem isClosed_mul_image {c : ℂ} (hc : c ≠ 0) (hF : IsClosed F) : IsClosed ((fun z => c * z) '' F) :=
  (Homeomorph.mulLeft₀ c hc).isClosedMap F hF

/-- The image of a closed set under the reflection `z ↦ z̄` is closed. -/
theorem isClosed_conj_image (hF : IsClosed F) : IsClosed ((starRingEnd ℂ) '' F) :=
  Complex.conjLIE.toHomeomorph.isClosedMap F hF

/-- The image of a closed set under the translation `z ↦ a + z` is closed. -/
theorem isClosed_add_image (a : ℂ) (hF : IsClosed F) : IsClosed ((fun z => a + z) '' F) :=
  (Homeomorph.addLeft a).isClosedMap F hF

/-- FILL (for "rotation invariance", line 1474 of the chapter on continuous potential theory, pin 65beea4, applied to
hitting times): for `c ≠ 0`, the hitting time of `c F` by the path `c w` is the hitting time of `F` by `w`. -/
theorem pathHit_mul {c : ℂ} (hc : c ≠ 0) (hF : IsClosed F) (hw : Continuous w) :
    pathHit ((fun z => c * z) '' F) (fun t => c * w t) = pathHit F w :=
  pathHit_image (continuous_const.mul continuous_id) (mul_right_injective₀ hc) hF (isClosed_mul_image hc hF) hw

/-- FILL (for "reflection across the real axis maps Brownian motion from `z` to Brownian motion from `z̄`", lines
1779-1781 of the chapter on continuous potential theory, pin 65beea4, applied to hitting times): the hitting time of
the reflected set by the reflected path is the hitting time of `F` by `w`. -/
theorem pathHit_conj (hF : IsClosed F) (hw : Continuous w) :
    pathHit ((starRingEnd ℂ) '' F) (fun t => (starRingEnd ℂ) (w t)) = pathHit F w :=
  pathHit_image Complex.continuous_conj (starRingEnd ℂ).injective hF (isClosed_conj_image hF) hw

/-- FILL (lines 1441-1442, translation of the path): the hitting time of `a + F` by the path `a + w` is the hitting
time of `F` by `w`. -/
theorem pathHit_add (a : ℂ) (hF : IsClosed F) (hw : Continuous w) :
    pathHit ((fun z => a + z) '' F) (fun t => a + w t) = pathHit F w :=
  pathHit_image (continuous_const.add continuous_id) (add_right_injective a) hF (isClosed_add_image a hF) hw

/-! ### The hitting time of a process -/

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℂ}

omit [MeasurableSpace Ω] in
/-- FILL (lines 1441-1442 of the chapter on continuous potential theory, pin 65beea4: "`τ_F := inf{t ≥ 0 : Z_t ∈ F}`"):
for a process `Z` with continuous paths and a closed set `F`, the hitting time `τ_F = hittingAfter Z F 0` is the
function `pathHit F` of the path of `Z`. -/
theorem hittingAfter_eq_pathHit (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (ω : Ω) :
    hittingAfter Z F 0 ω = pathHit F (fun t => Z t ω) := by
  by_cases htop : pathHit F (fun t => Z t ω) = ⊤
  · rw [htop]
    exact hittingAfter_eq_top_iff.2 fun j _ => (pathHit_eq_top_iff hF (hc ω)).1 htop j
  · obtain ⟨t, ht, e, hmin⟩ := exists_pathHit_eq hF (hc ω) htop
    have hl : IsLeast {i : ℝ≥0 | 0 ≤ i ∧ Z i ω ∈ F} t := ⟨⟨zero_le, ht⟩, fun s hs => hmin s hs.2⟩
    rw [e]
    simp only [hittingAfter]
    rw [if_pos ⟨t, zero_le, ht⟩, hl.csInf_eq]
    rfl

/-- FILL (measurability, not discussed in the book; lines 1441-1442, used for the strong Markov property at hitting
times, lines 1473-1474): for a process `Z` with measurable values and continuous paths and a closed set `F`, the
hitting time `τ_F` is a stopping time of the natural filtration of `Z`. The event `{τ_F ≤ t}` is "the path has been
in `F` by time `t`", written through the countably many times `min(d_k, t) ≤ t` (`pathHitBy`). -/
theorem isStoppingTime_hittingAfter (hm : ∀ t, StronglyMeasurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hF : IsClosed F) : IsStoppingTime (Filtration.natural Z hm) (hittingAfter Z F 0) := by
  intro t
  have e : {ω | hittingAfter Z F 0 ω ≤ (t : WithTop ℝ≥0)} = {ω | pathHitBy F (fun s => Z s ω) t} := by
    ext ω
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hittingAfter_eq_pathHit hc hF, pathHitBy_iff hF (hc ω)]
    exact pathHit_le_iff hF (hc ω) t
  rw [e]
  refine measurableSet_pathHitBy F (fun ω s => Z s ω) t fun s hs => ?_
  exact ((Filtration.stronglyAdapted_natural hm s).measurable).mono ((Filtration.natural Z hm).mono hs) le_rfl

/-- FILL (measurability, not discussed in the book; lines 1441-1442): the hitting time `τ_F` of a closed set by a
process with measurable values and continuous paths is measurable. -/
theorem measurable_hittingAfter (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hF : IsClosed F) : Measurable (hittingAfter Z F 0) :=
  (isStoppingTime_hittingAfter (fun t => (hm t).stronglyMeasurable) hc hF).measurable'

/-- FILL (measurability; lines 1441-1442): the hitting time `τ_F`, read in `ℝ≥0∞`, is measurable. -/
theorem measurable_hittingAfter_ennreal (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hF : IsClosed F) : Measurable fun ω => (hittingAfter Z F 0 ω : ℝ≥0∞) := by
  have e : (fun ω => (hittingAfter Z F 0 ω : ℝ≥0∞)) = fun ω => pathHit F (fun t => Z t ω) :=
    funext fun ω => hittingAfter_eq_pathHit hc hF ω
  rw [e]
  exact (measurable_pathHit F).comp (measurable_pi_lambda _ hm)

/-- FILL (measurability): the set of paths with `τ_F < τ_G` is measurable for the product σ-algebra. -/
theorem measurableSet_pathHit_lt (F G : Set ℂ) : MeasurableSet {w : ℝ≥0 → ℂ | pathHit F w < pathHit G w} :=
  measurableSet_lt (measurable_pathHit F) (measurable_pathHit G)

/-- FILL (measurability): the set of paths with `τ_F ≤ τ_G` is measurable for the product σ-algebra. -/
theorem measurableSet_pathHit_le (F G : Set ℂ) : MeasurableSet {w : ℝ≥0 → ℂ | pathHit F w ≤ pathHit G w} :=
  measurableSet_le (measurable_pathHit F) (measurable_pathHit G)

/-- FILL (measurability): the set of paths with `τ_F < ∞` is measurable for the product σ-algebra. -/
theorem measurableSet_pathHit_lt_top (F : Set ℂ) : MeasurableSet {w : ℝ≥0 → ℂ | pathHit F w < ⊤} :=
  measurableSet_lt (measurable_pathHit F) measurable_const

omit [MeasurableSpace Ω] in
/-- FILL (lines 1441-1442): the event `{τ_F < τ_G}` of a process with continuous paths is the preimage, under the map
to the path, of the set of paths with `τ_F < τ_G`. -/
theorem setOf_hittingAfter_lt (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (hG : IsClosed G) :
    {ω | hittingAfter Z F 0 ω < hittingAfter Z G 0 ω} =
      (fun ω (t : ℝ≥0) => Z t ω) ⁻¹' {w | pathHit F w < pathHit G w} := by
  ext ω
  rw [Set.mem_setOf_eq, hittingAfter_eq_pathHit hc hF, hittingAfter_eq_pathHit hc hG]
  exact Iff.rfl

omit [MeasurableSpace Ω] in
/-- FILL (lines 1441-1442): the event `{τ_F ≤ τ_G}` of a process with continuous paths is the preimage, under the map
to the path, of the set of paths with `τ_F ≤ τ_G`. -/
theorem setOf_hittingAfter_le (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (hG : IsClosed G) :
    {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z G 0 ω} =
      (fun ω (t : ℝ≥0) => Z t ω) ⁻¹' {w | pathHit F w ≤ pathHit G w} := by
  ext ω
  rw [Set.mem_setOf_eq, hittingAfter_eq_pathHit hc hF, hittingAfter_eq_pathHit hc hG]
  exact Iff.rfl

omit [MeasurableSpace Ω] in
/-- FILL (lines 1441-1442): the event `{τ_F < ∞}` of a process with continuous paths is the preimage, under the map to
the path, of the set of paths with `τ_F < ∞`. -/
theorem setOf_hittingAfter_lt_top (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) :
    {ω | hittingAfter Z F 0 ω < ⊤} = (fun ω (t : ℝ≥0) => Z t ω) ⁻¹' {w | pathHit F w < ⊤} := by
  ext ω
  rw [Set.mem_setOf_eq, hittingAfter_eq_pathHit hc hF]
  exact Iff.rfl

/-- FILL (measurability, not discussed in the book; lines 1441-1442): the event `{τ_F < τ_G}` is measurable, for a
process with measurable values and continuous paths and closed sets `F`, `G`. -/
theorem measurableSet_hittingAfter_lt (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hF : IsClosed F) (hG : IsClosed G) : MeasurableSet {ω | hittingAfter Z F 0 ω < hittingAfter Z G 0 ω} := by
  rw [setOf_hittingAfter_lt hc hF hG]
  exact (measurable_pi_lambda _ hm) (measurableSet_pathHit_lt F G)

/-- FILL (measurability, not discussed in the book; lines 1441-1442): the event `{τ_F ≤ τ_G}` is measurable, for a
process with measurable values and continuous paths and closed sets `F`, `G`. -/
theorem measurableSet_hittingAfter_le (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hF : IsClosed F) (hG : IsClosed G) : MeasurableSet {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z G 0 ω} := by
  rw [setOf_hittingAfter_le hc hF hG]
  exact (measurable_pi_lambda _ hm) (measurableSet_pathHit_le F G)

/-- FILL (measurability, not discussed in the book; lines 1441-1442): the event `{τ_F < ∞}` is measurable, for a
process with measurable values and continuous paths and a closed set `F`. -/
theorem measurableSet_hittingAfter_lt_top (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hF : IsClosed F) : MeasurableSet {ω | hittingAfter Z F 0 ω < ⊤} := by
  rw [setOf_hittingAfter_lt_top hc hF]
  exact (measurable_pi_lambda _ hm) (measurableSet_pathHit_lt_top F)

omit [MeasurableSpace Ω] in
/-- FILL (the common step of `measure_hittingAfter_lt_rotate` and `measure_hittingAfter_lt_conj`): for a continuous
injective map `L` of `ℂ` with `L(F)` closed, the hitting time of `L(F)` by the process `L Z` is the hitting time of `F`
by `Z`. -/
theorem hittingAfter_image {L : ℂ → ℂ} (hL : Continuous L) (hinj : Function.Injective L)
    (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (hLF : IsClosed (L '' F)) (ω : Ω) :
    hittingAfter (fun t ω => L (Z t ω)) (L '' F) 0 ω = hittingAfter Z F 0 ω := by
  have hcL : ∀ ω, Continuous fun t => L (Z t ω) := fun ω => hL.comp (hc ω)
  rw [hittingAfter_eq_pathHit hcL hLF, hittingAfter_eq_pathHit hc hF, pathHit_image hL hinj hF hLF (hc ω)]

end Process

/-! ### Dependence on the law only -/

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z' : ℝ≥0 → Ω' → ℂ} {z : ℂ}

/-- FILL (for `P_z` in `l.harmonic-exit`, line 1456 of the chapter on continuous potential theory, pin 65beea4: the
probability of an event of the path depends only on the starting point): for two planar Brownian motions from `z` with
measurable values, possibly on two probability spaces, and a set `Γ` of paths measurable for the product σ-algebra,
the events "the path is in `Γ`" have the same probability. From `IsPlanarBrownian.map_path_eq`. -/
theorem measure_path_mem_eq (hZ : IsPlanarBrownian P Z z) (hZ' : IsPlanarBrownian P' Z' z)
    (hm : ∀ t, Measurable (Z t)) (hm' : ∀ t, Measurable (Z' t)) {Γ : Set (ℝ≥0 → ℂ)} (hΓ : MeasurableSet Γ) :
    P {ω | (fun t => Z t ω) ∈ Γ} = P' {ω | (fun t => Z' t ω) ∈ Γ} := by
  have h : P.map (fun ω t => Z t ω) Γ = P'.map (fun ω t => Z' t ω) Γ := by
    rw [hZ.map_path_eq hZ' hm hm']
  rw [Measure.map_apply (measurable_pi_lambda _ hm) hΓ, Measure.map_apply (measurable_pi_lambda _ hm') hΓ] at h
  exact h

/-- FILL (for `P_z{τ_F < τ_G}` as a function of the starting point `z`, as in line 1456 of the chapter on continuous
potential theory, pin 65beea4): for closed sets `F`, `G`, the probability of `{τ_F < τ_G}` is the same for every
planar Brownian motion from `z` with measurable values and continuous paths. -/
theorem measure_hittingAfter_lt_eq (hZ : IsPlanarBrownian P Z z) (hZ' : IsPlanarBrownian P' Z' z)
    (hm : ∀ t, Measurable (Z t)) (hm' : ∀ t, Measurable (Z' t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hc' : ∀ ω, Continuous fun t => Z' t ω) (hF : IsClosed F) (hG : IsClosed G) :
    P {ω | hittingAfter Z F 0 ω < hittingAfter Z G 0 ω} =
      P' {ω | hittingAfter Z' F 0 ω < hittingAfter Z' G 0 ω} := by
  rw [setOf_hittingAfter_lt hc hF hG, setOf_hittingAfter_lt hc' hF hG]
  exact measure_path_mem_eq hZ hZ' hm hm' (measurableSet_pathHit_lt F G)

/-- FILL (as `measure_hittingAfter_lt_eq`): for closed sets `F`, `G`, the probability of `{τ_F ≤ τ_G}` is the same for
every planar Brownian motion from `z` with measurable values and continuous paths. -/
theorem measure_hittingAfter_le_eq (hZ : IsPlanarBrownian P Z z) (hZ' : IsPlanarBrownian P' Z' z)
    (hm : ∀ t, Measurable (Z t)) (hm' : ∀ t, Measurable (Z' t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hc' : ∀ ω, Continuous fun t => Z' t ω) (hF : IsClosed F) (hG : IsClosed G) :
    P {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z G 0 ω} =
      P' {ω | hittingAfter Z' F 0 ω ≤ hittingAfter Z' G 0 ω} := by
  rw [setOf_hittingAfter_le hc hF hG, setOf_hittingAfter_le hc' hF hG]
  exact measure_path_mem_eq hZ hZ' hm hm' (measurableSet_pathHit_le F G)

/-- FILL (for "By the strong Markov property at `T_k` and rotation invariance", line 1474 of the chapter on continuous
potential theory, pin 65beea4, and "so by rotational invariance", line 2125, applied to hitting times): for `|c| = 1`,
a planar Brownian motion `Z` from `z` and a planar Brownian motion `Z'` from `c z`, both with measurable values and
continuous paths, and closed sets `F`, `G`: `P{τ_F < τ_G}` for `Z` equals `P'{τ_{cF} < τ_{cG}}` for `Z'`. -/
theorem measure_hittingAfter_lt_rotate {c : ℂ} (hcn : ‖c‖ = 1) (hZ : IsPlanarBrownian P Z z)
    (hZ' : IsPlanarBrownian P' Z' (c * z)) (hm : ∀ t, Measurable (Z t)) (hm' : ∀ t, Measurable (Z' t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (hc' : ∀ ω, Continuous fun t => Z' t ω) (hF : IsClosed F)
    (hG : IsClosed G) :
    P {ω | hittingAfter Z F 0 ω < hittingAfter Z G 0 ω} =
      P' {ω | hittingAfter Z' ((fun w => c * w) '' F) 0 ω < hittingAfter Z' ((fun w => c * w) '' G) 0 ω} := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hcn
  have hL : Continuous fun w : ℂ => c * w := continuous_const.mul continuous_id
  rw [← measure_hittingAfter_lt_eq (hZ.rotate hcn) hZ' (fun t => (hm t).const_mul c) hm'
    (fun ω => hL.comp (hc ω)) hc' (isClosed_mul_image hc0 hF) (isClosed_mul_image hc0 hG)]
  simp only [hittingAfter_image hL (mul_right_injective₀ hc0) hc hF (isClosed_mul_image hc0 hF),
    hittingAfter_image hL (mul_right_injective₀ hc0) hc hG (isClosed_mul_image hc0 hG)]

/-- FILL (as `measure_hittingAfter_lt_rotate`, with `≤`): for `|c| = 1`, `P{τ_F ≤ τ_G}` for a planar Brownian motion
from `z` equals `P'{τ_{cF} ≤ τ_{cG}}` for a planar Brownian motion from `c z`. -/
theorem measure_hittingAfter_le_rotate {c : ℂ} (hcn : ‖c‖ = 1) (hZ : IsPlanarBrownian P Z z)
    (hZ' : IsPlanarBrownian P' Z' (c * z)) (hm : ∀ t, Measurable (Z t)) (hm' : ∀ t, Measurable (Z' t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (hc' : ∀ ω, Continuous fun t => Z' t ω) (hF : IsClosed F)
    (hG : IsClosed G) :
    P {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z G 0 ω} =
      P' {ω | hittingAfter Z' ((fun w => c * w) '' F) 0 ω ≤ hittingAfter Z' ((fun w => c * w) '' G) 0 ω} := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hcn
  have hL : Continuous fun w : ℂ => c * w := continuous_const.mul continuous_id
  rw [← measure_hittingAfter_le_eq (hZ.rotate hcn) hZ' (fun t => (hm t).const_mul c) hm'
    (fun ω => hL.comp (hc ω)) hc' (isClosed_mul_image hc0 hF) (isClosed_mul_image hc0 hG)]
  simp only [hittingAfter_image hL (mul_right_injective₀ hc0) hc hF (isClosed_mul_image hc0 hF),
    hittingAfter_image hL (mul_right_injective₀ hc0) hc hG (isClosed_mul_image hc0 hG)]

/-- FILL (for "reflection across the real axis maps Brownian motion from `z` to Brownian motion from `z̄`", lines
1779-1781 of the chapter on continuous potential theory, pin 65beea4, applied to hitting times): for a planar Brownian
motion `Z` from `z` and a planar Brownian motion `Z'` from `z̄`, both with measurable values and continuous paths, and
closed sets `F`, `G`: `P{τ_F < τ_G}` for `Z` equals `P'{τ_{F̄} < τ_{Ḡ}}` for `Z'`, with `F̄`, `Ḡ` the reflected
sets. -/
theorem measure_hittingAfter_lt_conj (hZ : IsPlanarBrownian P Z z)
    (hZ' : IsPlanarBrownian P' Z' ((starRingEnd ℂ) z)) (hm : ∀ t, Measurable (Z t))
    (hm' : ∀ t, Measurable (Z' t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hc' : ∀ ω, Continuous fun t => Z' t ω) (hF : IsClosed F) (hG : IsClosed G) :
    P {ω | hittingAfter Z F 0 ω < hittingAfter Z G 0 ω} =
      P' {ω | hittingAfter Z' ((starRingEnd ℂ) '' F) 0 ω < hittingAfter Z' ((starRingEnd ℂ) '' G) 0 ω} := by
  rw [← measure_hittingAfter_lt_eq hZ.conj hZ' (fun t => Complex.continuous_conj.measurable.comp (hm t)) hm'
    (fun ω => Complex.continuous_conj.comp (hc ω)) hc' (isClosed_conj_image hF) (isClosed_conj_image hG)]
  simp only [hittingAfter_image Complex.continuous_conj (starRingEnd ℂ).injective hc hF (isClosed_conj_image hF),
    hittingAfter_image Complex.continuous_conj (starRingEnd ℂ).injective hc hG (isClosed_conj_image hG)]

/-- FILL (as `measure_hittingAfter_lt_conj`, with `≤`): `P{τ_F ≤ τ_G}` for a planar Brownian motion from `z` equals
`P'{τ_{F̄} ≤ τ_{Ḡ}}` for a planar Brownian motion from `z̄`. -/
theorem measure_hittingAfter_le_conj (hZ : IsPlanarBrownian P Z z)
    (hZ' : IsPlanarBrownian P' Z' ((starRingEnd ℂ) z)) (hm : ∀ t, Measurable (Z t))
    (hm' : ∀ t, Measurable (Z' t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hc' : ∀ ω, Continuous fun t => Z' t ω) (hF : IsClosed F) (hG : IsClosed G) :
    P {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z G 0 ω} =
      P' {ω | hittingAfter Z' ((starRingEnd ℂ) '' F) 0 ω ≤ hittingAfter Z' ((starRingEnd ℂ) '' G) 0 ω} := by
  rw [← measure_hittingAfter_le_eq hZ.conj hZ' (fun t => Complex.continuous_conj.measurable.comp (hm t)) hm'
    (fun ω => Complex.continuous_conj.comp (hc ω)) hc' (isClosed_conj_image hF) (isClosed_conj_image hG)]
  simp only [hittingAfter_image Complex.continuous_conj (starRingEnd ℂ).injective hc hF (isClosed_conj_image hF),
    hittingAfter_image Complex.continuous_conj (starRingEnd ℂ).injective hc hG (isClosed_conj_image hG)]

end Law

end LaplacianGrowth.Continuum.Brownian
