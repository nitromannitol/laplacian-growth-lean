import LaplacianGrowth.Continuum.Brownian.ExitPosition
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Probability.Process.HittingTime
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The circles of the proof of `l.harmonic-exit`, for one continuous path

The proof of the lemma `l.harmonic-exit` of the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex`) writes `τ := τ_{∂D}` and defines (lines 1468-1473): "Let `T_0 := 0`, and
for `k ≥ 0` let `T_{k+1}` be the first time after `T_k` at which `Z` reaches the circle of radius
`½ dist(Z_{T_k}, ∂D)` about `Z_{T_k}`. ... These circles bound closed disks contained in `D`, so `T_k < τ` for all
`k`." It then shows (lines 1492-1496): "The times `T_k` increase to a limit `T ≤ τ`, and `Z_{T_k} → Z_T` by continuity
of the path. If `Z_T` were in `D`, then the steps `|Z_{T_{k+1}} - Z_{T_k}| = ½ dist(Z_{T_k}, ∂D)` would tend to
`½ dist(Z_T, ∂D) > 0`, which is impossible for a convergent sequence. So `Z_T ∈ ∂D`, hence `T = τ` and
`Z_{T_k} → Z_τ`."

This file has these two passages for one continuous path `w : ℝ≥0 → ℂ` with `w 0 ∈ D`, `D` open. No probability
measure appears.

* `boundaryTime D w : ℝ≥0∞`: the time `τ` for one path; `hittingAfter_frontier_eq_boundaryTime` identifies it with
  `MeasureTheory.hittingAfter` of a process (FILL).
* `halfDist D x`: the radius `½ dist(x, ∂D)`.
* `exitCircleTime D w k`: the time `T_k` (lines 1469-1471).
* `closedBall_exitCircle_subset`, `exitCircleTime_lt_boundaryTime`, `exitCircleTime_lt_top`: lines 1472-1473 (the
  last one: on `{τ < ∞}` every `T_k` is finite).
* `exitCircleTime_mono`, `norm_exitCircle_step`: lines 1492-1494.
* `tendsto_exitCircle`, `tendsto_exitCircle_of_lt_top`: lines 1492-1496.
-/

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

variable {D : Set ℂ} {w : ℝ≥0 → ℂ}

/-! ### The hitting time of the boundary, for one path -/

/-- The time `τ = τ_{∂D}` of the proof of `l.harmonic-exit` (book line 1468, "write `τ := τ_{∂D}`") for one path: the
infimum in `ℝ≥0∞` of the times at which the path is on the boundary of `D` (`⊤` if there is no such time). -/
def boundaryTime (D : Set ℂ) (w : ℝ≥0 → ℂ) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 // w t ∈ frontier D}, ((t : ℝ≥0) : ℝ≥0∞)

/-- FILL: `boundaryTime D w ≤ t` if the path is on the boundary of `D` at time `t`. -/
theorem boundaryTime_le {t : ℝ≥0} (ht : w t ∈ frontier D) : boundaryTime D w ≤ t :=
  iInf_le (fun t : {t : ℝ≥0 // w t ∈ frontier D} => ((t : ℝ≥0) : ℝ≥0∞)) ⟨t, ht⟩

/-- FILL: if the path visits the boundary of `D`, then `boundaryTime D w` is the infimum in `ℝ≥0` of the times at which
it is there. -/
theorem boundaryTime_eq_coe_sInf (hne : ∃ t, w t ∈ frontier D) :
    boundaryTime D w = ((sInf {t : ℝ≥0 | w t ∈ frontier D} : ℝ≥0) : ℝ≥0∞) := by
  have hne' : {t : ℝ≥0 | w t ∈ frontier D}.Nonempty := hne
  rw [ENNReal.coe_sInf hne', iInf_subtype']
  rfl

/-- FILL: if the path never visits the boundary of `D`, then `boundaryTime D w = ⊤`. -/
theorem boundaryTime_eq_top (hno : ¬ ∃ t, w t ∈ frontier D) : boundaryTime D w = ⊤ := by
  haveI : IsEmpty {t : ℝ≥0 // w t ∈ frontier D} := ⟨fun t => hno ⟨t.1, t.2⟩⟩
  exact iInf_of_empty _

/-- FILL (bridge to the hitting time in which the Book statement of `l.harmonic-exit` is written): for a process `Z`,
the hitting time `hittingAfter Z (frontier D) 0 ω` in `WithTop ℝ≥0 = ℝ≥0∞` is `boundaryTime D` of the path of `ω`. -/
theorem hittingAfter_frontier_eq_boundaryTime {Ω : Type*} (Z : ℝ≥0 → Ω → ℂ) (D : Set ℂ) (ω : Ω) :
    (MeasureTheory.hittingAfter Z (frontier D) 0 ω : ℝ≥0∞) = boundaryTime D (fun t => Z t ω) := by
  unfold MeasureTheory.hittingAfter
  split_ifs with h
  · obtain ⟨j, -, hj⟩ := h
    have hA : {i : ℝ≥0 | 0 ≤ i ∧ Z i ω ∈ frontier D} = {t : ℝ≥0 | Z t ω ∈ frontier D} := by
      ext i
      exact ⟨fun hi => hi.2, fun hi => ⟨bot_le, hi⟩⟩
    rw [hA]
    exact (boundaryTime_eq_coe_sInf (w := fun t => Z t ω) ⟨j, hj⟩).symm
  · exact (boundaryTime_eq_top (w := fun t => Z t ω) fun ⟨t, ht⟩ => h ⟨t, bot_le, ht⟩).symm

/-- FILL (closed set, continuous path): if `boundaryTime D w` is finite, a continuous path is on the boundary of `D`
at that time (the point `Z_τ` of book line 1496). -/
theorem mem_frontier_at_boundaryTime (hw : Continuous w) (h : boundaryTime D w < ⊤) :
    w (boundaryTime D w).toNNReal ∈ frontier D := by
  have hne : ∃ t, w t ∈ frontier D := by
    by_contra hno
    exact h.ne (boundaryTime_eq_top hno)
  have hcl : IsClosed {t : ℝ≥0 | w t ∈ frontier D} := isClosed_frontier.preimage hw
  rw [boundaryTime_eq_coe_sInf hne, ENNReal.toNNReal_coe]
  exact hcl.csInf_mem hne (OrderBot.bddBelow _)

/-! ### The radius `½ dist(x, ∂D)` -/

/-- The radius `½ dist(x, ∂D)` of the circle about `x` (book line 1471). -/
def halfDist (D : Set ℂ) (x : ℂ) : ℝ :=
  Metric.infDist x (frontier D) / 2

/-- FILL: `x ↦ ½ dist(x, ∂D)` is continuous. -/
theorem continuous_halfDist (D : Set ℂ) : Continuous fun x => halfDist D x :=
  (Metric.continuous_infDist_pt (frontier D)).div_const 2

/-- FILL: `½ dist(x, ∂D) > 0` for `x` in the open set `D` (book line 1495, "`½ dist(Z_T, ∂D) > 0`"). -/
theorem halfDist_pos (hD : IsOpen D) (hne : (frontier D).Nonempty) {x : ℂ} (hx : x ∈ D) : 0 < halfDist D x := by
  have hxf : x ∉ frontier D := fun hxf => by
    have hmem : x ∈ D ∩ frontier D := ⟨hx, hxf⟩
    rw [hD.inter_frontier_eq] at hmem
    exact hmem
  exact half_pos ((isClosed_frontier.notMem_iff_infDist_pos hne).1 hxf)

/-- FILL (book lines 1472-1473, "These circles bound closed disks contained in `D`"): for `x` in the open set `D`, the
closed disk of radius `½ dist(x, ∂D)` about `x` is contained in `D`. The open disk of radius `dist(x, ∂D)` about `x` is
connected, meets `D` and does not meet `∂D`. -/
theorem closedBall_halfDist_subset (hD : IsOpen D) (hne : (frontier D).Nonempty) {x : ℂ} (hx : x ∈ D) :
    Metric.closedBall x (halfDist D x) ⊆ D := by
  have hpos : 0 < halfDist D x := halfDist_pos hD hne hx
  have hlt : halfDist D x < Metric.infDist x (frontier D) := by
    unfold halfDist at hpos ⊢
    linarith
  have hball : Metric.ball x (Metric.infDist x (frontier D)) ⊆ D := by
    refine IsPreconnected.subset_left_of_subset_union hD isClosed_closure.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.2 subset_closure) (fun y hy => ?_)
      ⟨x, Metric.mem_ball_self (hpos.trans hlt), hx⟩ (convex_ball x _).isPreconnected
    by_cases hyD : y ∈ D
    · exact Or.inl hyD
    · refine Or.inr fun hyc => ?_
      have hyf : y ∈ frontier D := by rw [hD.frontier_eq]; exact ⟨hyc, hyD⟩
      exact Metric.ball_infDist_subset_compl hy hyf
  exact (Metric.closedBall_subset_ball hlt).trans hball

/-! ### The times `T_k` -/

/-- The times `T_k` of the proof of `l.harmonic-exit` for one path (book lines 1469-1471): "Let `T_0 := 0`, and for
`k ≥ 0` let `T_{k+1}` be the first time after `T_k` at which `Z` reaches the circle of radius `½ dist(Z_{T_k}, ∂D)`
about `Z_{T_k}`." The value is `⊤` if some circle is not reached. -/
def exitCircleTime (D : Set ℂ) (w : ℝ≥0 → ℂ) : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 => exitCircleTime D w k +
      circleTime (halfDist D (w (exitCircleTime D w k).toNNReal)) (fun t => w ((exitCircleTime D w k).toNNReal + t))

theorem exitCircleTime_zero (D : Set ℂ) (w : ℝ≥0 → ℂ) : exitCircleTime D w 0 = 0 := rfl

theorem exitCircleTime_succ (D : Set ℂ) (w : ℝ≥0 → ℂ) (k : ℕ) :
    exitCircleTime D w (k + 1) = exitCircleTime D w k +
      circleTime (halfDist D (w (exitCircleTime D w k).toNNReal))
        (fun t => w ((exitCircleTime D w k).toNNReal + t)) := rfl

/-- Book lines 1472-1473, "These circles bound closed disks contained in `D`", for one circle: if a continuous path is
in the open set `D` up to time `a`, it is in `D` up to the first time after `a` at which it reaches the circle of radius
`½ dist(w_a, ∂D)` about `w_a`, because until then it is in the closed disk bounded by that circle. -/
theorem mem_of_le_add_circleTime (hw : Continuous w) (hD : IsOpen D) (hne : (frontier D).Nonempty) {a : ℝ≥0}
    (ha : ∀ s ≤ a, w s ∈ D) (h2 : circleTime (halfDist D (w a)) (fun t => w (a + t)) < ⊤) {s : ℝ≥0}
    (hs : s ≤ a + (circleTime (halfDist D (w a)) fun t => w (a + t)).toNNReal) : w s ∈ D := by
  have hxa : w a ∈ D := ha a le_rfl
  rcases le_total s a with hsa | has
  · exact ha s hsa
  · obtain ⟨u, rfl⟩ := exists_add_of_le has
    have hu : (u : ℝ≥0∞) ≤ circleTime (halfDist D (w a)) (fun t => w (a + t)) :=
      (ENNReal.coe_le_coe.2 (le_of_add_le_add_left hs)).trans (ENNReal.coe_toNNReal h2.ne).le
    have hw' : Continuous fun t => w (a + t) := hw.comp (continuous_const.add continuous_id)
    have hn := norm_le_of_le_circleTime hw' (halfDist_pos hD hne hxa) hu
    refine closedBall_halfDist_subset hD hne hxa ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa only [add_zero] using hn

/-- Book lines 1472-1473, "These circles bound closed disks contained in `D`, so `T_k < τ`": if `T_k` is finite, a
continuous path from a point of the open set `D` is in `D` up to time `T_k`. -/
theorem mem_of_le_exitCircleTime (hw : Continuous w) (hD : IsOpen D) (hne : (frontier D).Nonempty) (hw0 : w 0 ∈ D)
    (k : ℕ) : exitCircleTime D w k < ⊤ → ∀ s ≤ (exitCircleTime D w k).toNNReal, w s ∈ D := by
  induction k with
  | zero =>
    intro _ s hs
    have h0 : (exitCircleTime D w 0).toNNReal = 0 := by simp [exitCircleTime_zero]
    rw [h0] at hs
    rw [le_antisymm hs bot_le]
    exact hw0
  | succ k ih =>
    intro h s hs
    rw [exitCircleTime_succ D w k] at h
    obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 h
    rw [exitCircleTime_succ D w k, ENNReal.toNNReal_add h1.ne h2.ne] at hs
    exact mem_of_le_add_circleTime hw hD hne (ih h1) h2 hs

/-- Book lines 1472-1473: if `T_k` is finite, the centre `w_{T_k}` of the circle is in `D`. -/
theorem exitCircle_mem (hw : Continuous w) (hD : IsOpen D) (hne : (frontier D).Nonempty) (hw0 : w 0 ∈ D) {k : ℕ}
    (h : exitCircleTime D w k < ⊤) : w (exitCircleTime D w k).toNNReal ∈ D :=
  mem_of_le_exitCircleTime hw hD hne hw0 k h _ le_rfl

/-- Book lines 1472-1473, "These circles bound closed disks contained in `D`": if `T_k` is finite, the closed disk of
radius `½ dist(w_{T_k}, ∂D)` about `w_{T_k}` is contained in `D`. -/
theorem closedBall_exitCircle_subset (hw : Continuous w) (hD : IsOpen D) (hne : (frontier D).Nonempty) (hw0 : w 0 ∈ D)
    {k : ℕ} (h : exitCircleTime D w k < ⊤) :
    Metric.closedBall (w (exitCircleTime D w k).toNNReal) (halfDist D (w (exitCircleTime D w k).toNNReal)) ⊆ D :=
  closedBall_halfDist_subset hD hne (exitCircle_mem hw hD hne hw0 h)

/-- Book line 1473, "so `T_k < τ` for all `k`": if `T_k` is finite then `T_k < τ`, because the path is in the open set
`D` up to time `T_k` and on the boundary of `D` at time `τ`. -/
theorem exitCircleTime_lt_boundaryTime (hw : Continuous w) (hD : IsOpen D) (hne : (frontier D).Nonempty)
    (hw0 : w 0 ∈ D) {k : ℕ} (h : exitCircleTime D w k < ⊤) : exitCircleTime D w k < boundaryTime D w := by
  by_contra hlt
  have hle : boundaryTime D w ≤ exitCircleTime D w k := not_lt.1 hlt
  have hf := mem_frontier_at_boundaryTime hw (hle.trans_lt h)
  have hin := mem_of_le_exitCircleTime hw hD hne hw0 k h _ (ENNReal.toNNReal_mono h.ne hle)
  have hmem : w (boundaryTime D w).toNNReal ∈ D ∩ frontier D := ⟨hin, hf⟩
  rw [hD.inter_frontier_eq] at hmem
  exact hmem

/-- Book lines 1472-1473, "These circles bound closed disks contained in `D`, so `T_k < τ` for all `k`", the
finiteness of `T_k`: if a continuous path from a point of the open set `D` reaches `∂D` (`τ < ∞`), then every `T_k` is
finite. By induction on `k`: if `T_k < ∞`, then `T_k < τ` (`exitCircleTime_lt_boundaryTime`); the point `w_τ` is on
`∂D` (`mem_frontier_at_boundaryTime`), so it is not in the closed disk of radius `½ dist(w_{T_k}, ∂D)` about
`w_{T_k}`, which is contained in `D` (`closedBall_exitCircle_subset`); so the path restarted at `T_k` is at distance
more than that radius from its start at time `τ - T_k`, and `T_{k+1} ≤ τ` (`circleTime_le_of_le_norm`). -/
theorem exitCircleTime_lt_top (hw : Continuous w) (hD : IsOpen D) (hw0 : w 0 ∈ D) (hτ : boundaryTime D w < ⊤)
    (k : ℕ) : exitCircleTime D w k < ⊤ := by
  have hf : w (boundaryTime D w).toNNReal ∈ frontier D := mem_frontier_at_boundaryTime hw hτ
  have hne : (frontier D).Nonempty := ⟨_, hf⟩
  have hnD : w (boundaryTime D w).toNNReal ∉ D := fun hin => by
    have hmem : w (boundaryTime D w).toNNReal ∈ D ∩ frontier D := ⟨hin, hf⟩
    rw [hD.inter_frontier_eq] at hmem
    exact hmem
  induction k with
  | zero => rw [exitCircleTime_zero]; exact ENNReal.zero_lt_top
  | succ k ih =>
    have hlt := exitCircleTime_lt_boundaryTime hw hD hne hw0 ih
    have hle : (exitCircleTime D w k).toNNReal ≤ (boundaryTime D w).toNNReal :=
      ENNReal.toNNReal_mono hτ.ne hlt.le
    obtain ⟨u, hu⟩ := exists_add_of_le hle
    have hout : w (boundaryTime D w).toNNReal ∉
        Metric.closedBall (w (exitCircleTime D w k).toNNReal) (halfDist D (w (exitCircleTime D w k).toNNReal)) :=
      fun hin => hnD (closedBall_exitCircle_subset hw hD hne hw0 ih hin)
    rw [Metric.mem_closedBall, not_le, dist_eq_norm, hu] at hout
    have hw' : Continuous fun t => w ((exitCircleTime D w k).toNNReal + t) :=
      hw.comp (continuous_const.add continuous_id)
    have hc : circleTime (halfDist D (w (exitCircleTime D w k).toNNReal))
        (fun t => w ((exitCircleTime D w k).toNNReal + t)) ≤ u :=
      circleTime_le_of_le_norm hw' (by simpa only [add_zero] using hout.le)
    rw [exitCircleTime_succ D w k]
    exact ENNReal.add_lt_top.2 ⟨ih, hc.trans_lt ENNReal.coe_lt_top⟩

/-- Book line 1492, "The times `T_k` increase". -/
theorem exitCircleTime_mono (D : Set ℂ) (w : ℝ≥0 → ℂ) : Monotone (exitCircleTime D w) :=
  monotone_nat_of_le_succ fun k => by rw [exitCircleTime_succ D w k]; exact le_self_add

/-- Book lines 1493-1494, "the steps `|Z_{T_{k+1}} - Z_{T_k}| = ½ dist(Z_{T_k}, ∂D)`": if `T_{k+1}` is finite, the path
at time `T_{k+1}` is on the circle of radius `½ dist(w_{T_k}, ∂D)` about `w_{T_k}`. -/
theorem norm_exitCircle_step (hw : Continuous w) (hD : IsOpen D) (hne : (frontier D).Nonempty) (hw0 : w 0 ∈ D)
    {k : ℕ} (h : exitCircleTime D w (k + 1) < ⊤) :
    ‖w (exitCircleTime D w (k + 1)).toNNReal - w (exitCircleTime D w k).toNNReal‖ =
      halfDist D (w (exitCircleTime D w k).toNNReal) := by
  rw [exitCircleTime_succ D w k] at h
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 h
  have hw' : Continuous fun t => w ((exitCircleTime D w k).toNNReal + t) :=
    hw.comp (continuous_const.add continuous_id)
  have hn := norm_at_circleTime hw' (halfDist_pos hD hne (exitCircle_mem hw hD hne hw0 h1)) h2
  rw [exitCircleTime_succ D w k, ENNReal.toNNReal_add h1.ne h2.ne]
  simpa only [add_zero] using hn

/-! ### The limit -/

/-- Book line 1492, "The times `T_k` increase to a limit `T ≤ τ`": if `τ` and all `T_k` are finite, the times `T_k`
converge to a time `T ≤ τ`. -/
theorem exists_tendsto_exitCircleTime (hw : Continuous w) (hD : IsOpen D) (hne : (frontier D).Nonempty)
    (hw0 : w 0 ∈ D) (hτ : boundaryTime D w < ⊤) (hT : ∀ k, exitCircleTime D w k < ⊤) :
    ∃ T : ℝ≥0, (T : ℝ≥0∞) ≤ boundaryTime D w ∧
      Tendsto (fun k => (exitCircleTime D w k).toNNReal) atTop (𝓝 T) := by
  have hmono : Monotone fun k => (exitCircleTime D w k).toNNReal := fun i j hij =>
    ENNReal.toNNReal_mono (hT j).ne (exitCircleTime_mono D w hij)
  have hle : ∀ k, (exitCircleTime D w k).toNNReal ≤ (boundaryTime D w).toNNReal := fun k =>
    ENNReal.toNNReal_mono hτ.ne (exitCircleTime_lt_boundaryTime hw hD hne hw0 (hT k)).le
  have hbdd : BddAbove (Set.range fun k => (exitCircleTime D w k).toNNReal) :=
    ⟨(boundaryTime D w).toNNReal, by rintro _ ⟨k, rfl⟩; exact hle k⟩
  exact ⟨⨆ k, (exitCircleTime D w k).toNNReal,
    (ENNReal.coe_le_coe.2 (ciSup_le hle)).trans (ENNReal.coe_toNNReal hτ.ne).le, tendsto_atTop_ciSup hmono hbdd⟩

/-- Book lines 1493-1496: "If `Z_T` were in `D`, then the steps `|Z_{T_{k+1}} - Z_{T_k}| = ½ dist(Z_{T_k}, ∂D)` would
tend to `½ dist(Z_T, ∂D) > 0`, which is impossible for a convergent sequence." If all `T_k` are finite and converge to
`T`, then `w_T ∉ D`. -/
theorem limit_notMem (hw : Continuous w) (hD : IsOpen D) (hne : (frontier D).Nonempty) (hw0 : w 0 ∈ D)
    (hT : ∀ k, exitCircleTime D w k < ⊤) {T : ℝ≥0}
    (hlim : Tendsto (fun k => (exitCircleTime D w k).toNNReal) atTop (𝓝 T)) : w T ∉ D := by
  intro hin
  have hx : Tendsto (fun k => w (exitCircleTime D w k).toNNReal) atTop (𝓝 (w T)) := (hw.tendsto T).comp hlim
  have hx1 : Tendsto (fun k => w (exitCircleTime D w (k + 1)).toNNReal) atTop (𝓝 (w T)) :=
    hx.comp (tendsto_add_atTop_nat 1)
  have hstep : Tendsto (fun k => ‖w (exitCircleTime D w (k + 1)).toNNReal - w (exitCircleTime D w k).toNNReal‖)
      atTop (𝓝 ‖w T - w T‖) := (hx1.sub hx).norm
  have hρ : Tendsto (fun k => halfDist D (w (exitCircleTime D w k).toNNReal)) atTop (𝓝 (halfDist D (w T))) :=
    ((continuous_halfDist D).tendsto (w T)).comp hx
  have heq : (fun k => ‖w (exitCircleTime D w (k + 1)).toNNReal - w (exitCircleTime D w k).toNNReal‖) =
      fun k => halfDist D (w (exitCircleTime D w k).toNNReal) :=
    funext fun k => norm_exitCircle_step hw hD hne hw0 (hT (k + 1))
  rw [heq] at hstep
  have hpos := halfDist_pos hD hne hin
  rw [tendsto_nhds_unique hρ hstep, sub_self, norm_zero] at hpos
  exact lt_irrefl _ hpos

/-- Book lines 1492-1496: "The times `T_k` increase to a limit `T ≤ τ`, and `Z_{T_k} → Z_T` by continuity of the path.
If `Z_T` were in `D`, then the steps ... would tend to `½ dist(Z_T, ∂D) > 0`, which is impossible for a convergent
sequence. So `Z_T ∈ ∂D`, hence `T = τ` and `Z_{T_k} → Z_τ`." For a continuous path from a point of the open set `D`
with `τ` and all `T_k` finite: `w_{T_k} → w_τ` and `T_k → τ`. The hypothesis that all `T_k` are finite follows from
`τ < ∞` by line 1473 (`exitCircleTime_lt_top`); `tendsto_exitCircle_of_lt_top` states the lemma without it. -/
theorem tendsto_exitCircle (hw : Continuous w) (hD : IsOpen D) (hw0 : w 0 ∈ D) (hτ : boundaryTime D w < ⊤)
    (hT : ∀ k, exitCircleTime D w k < ⊤) :
    Tendsto (fun k => w (exitCircleTime D w k).toNNReal) atTop (𝓝 (w (boundaryTime D w).toNNReal)) ∧
      Tendsto (exitCircleTime D w) atTop (𝓝 (boundaryTime D w)) := by
  have hne : (frontier D).Nonempty := ⟨_, mem_frontier_at_boundaryTime hw hτ⟩
  obtain ⟨T, hTle, hlim⟩ := exists_tendsto_exitCircleTime hw hD hne hw0 hτ hT
  have hx : Tendsto (fun k => w (exitCircleTime D w k).toNNReal) atTop (𝓝 (w T)) := (hw.tendsto T).comp hlim
  have hTf : w T ∈ frontier D := by
    rw [hD.frontier_eq]
    exact ⟨mem_closure_of_tendsto hx (Eventually.of_forall fun k => exitCircle_mem hw hD hne hw0 (hT k)),
      limit_notMem hw hD hne hw0 hT hlim⟩
  have hEq : boundaryTime D w = T := le_antisymm (boundaryTime_le hTf) hTle
  rw [hEq, ENNReal.toNNReal_coe]
  exact ⟨hx, (tendsto_congr fun k => ENNReal.coe_toNNReal (hT k).ne).1 (ENNReal.tendsto_coe.2 hlim)⟩

/-- Book lines 1472-1473 and 1492-1496: for a continuous path from a point of the open set `D` that reaches `∂D`,
`w_{T_k} → w_τ` and `T_k → τ`. This is `tendsto_exitCircle`, with the finiteness of every `T_k` from line 1473
(`exitCircleTime_lt_top`). -/
theorem tendsto_exitCircle_of_lt_top (hw : Continuous w) (hD : IsOpen D) (hw0 : w 0 ∈ D)
    (hτ : boundaryTime D w < ⊤) :
    Tendsto (fun k => w (exitCircleTime D w k).toNNReal) atTop (𝓝 (w (boundaryTime D w).toNNReal)) ∧
      Tendsto (exitCircleTime D w) atTop (𝓝 (boundaryTime D w)) :=
  tendsto_exitCircle hw hD hw0 hτ (exitCircleTime_lt_top hw hD hw0 hτ)

end LaplacianGrowth.Continuum.Brownian
