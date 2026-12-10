import LaplacianGrowth.Continuum.Brownian.ExitCircles
import LaplacianGrowth.Continuum.Brownian.HarmonicExitStep
import LaplacianGrowth.Continuum.Brownian.HittingPath
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Bases

/-!
# The lemma `l.harmonic-exit`: the times `T_k` and the limit

The proof of the lemma `l.harmonic-exit` of the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex`, lines 1467-1500), for a planar Brownian motion `Z` from `z ∈ D` with
measurable values and continuous paths that reaches `∂D` almost surely. The times `T_k` of lines 1469-1471 are
`T k ω = exitCircleTime D (fun t => Z t ω) k` (`Continuum/Brownian/ExitCircles.lean`), and `τ = τ_{∂D}` is
`boundaryTime D (fun t => Z t ω)`, which is `hittingAfter Z (frontier D) 0 ω`.

* `isStoppingTime_exitCircleTime` (FILL, for "the strong Markov property at `T_k`", lines 1473-1474): each `T_k` is a
  stopping time of the natural filtration; `ae_forall_exitCircleTime_lt_top` (lines 1472-1473): almost surely every
  `T_k` is finite, from `P_z{τ < ∞} = 1` and the one-path lemma `exitCircleTime_lt_top`.
* `integral_exitCircle_succ` (lines 1473-1478): `E_z h(Z_{T_{k+1}}) = E_z h(Z_{T_k})`, from the step of
  `Continuum/Brownian/HarmonicExitStep.lean` and the mean value property of `h`.
* `integral_exitCircle` (lines 1478-1479): "Hence `E_z h(Z_{T_k}) = h(z)` for all `k`."
* `ae_tendsto_exitCircle` (lines 1492-1498): almost surely `h(Z_{T_k}) → f(Z_τ)`.
* `harmonic_exit_boundaryTime`, `harmonic_exit` (lines 1498-1500): `h(z) = E_z f(Z_τ)`, by bounded convergence.

In the integrals `h(Z_{T_k})` is written `D.indicator h (Z_{T_k})`: almost surely `Z_{T_k} ∈ D` (lines 1472-1473).
-/

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

/-! ### One path: translations, and the time `a + circleTime` through countably many times -/

section Path

variable {w : ℝ≥0 → ℂ}

/-- FILL (belongs in `ExitPosition.lean`): `circlePos` does not change if a constant is subtracted from the path. -/
theorem circlePos_sub_const (r : ℝ) (w : ℝ≥0 → ℂ) (b : ℂ) : circlePos r (fun t => w t - b) = circlePos r w := by
  have e : (fun t => w t - b) = fun t => -b + w t := funext fun t => by ring
  rw [e, circlePos_add]

/-- FILL (book lines 1469-1471 of the chapter on continuous potential theory, pin 65beea4, "the first time after `T_k`
at which `Z` reaches the circle"): for a continuous path, the first time after `a` at which the path is at distance at
least `r` from `w_a` is at most `t` if and only if there is such a time `s` with `a ≤ s ≤ t`. -/
theorem add_circleTime_le_iff (hw : Continuous w) {a t : ℝ≥0} {r : ℝ} :
    (a : ℝ≥0∞) + circleTime r (fun u => w (a + u)) ≤ t ↔ ∃ s, a ≤ s ∧ s ≤ t ∧ r ≤ ‖w s - w a‖ := by
  have hw' : Continuous fun u => w (a + u) := hw.comp (continuous_const.add continuous_id)
  constructor
  · intro h
    have hat : a ≤ t := ENNReal.coe_le_coe.1 (le_self_add.trans h)
    have h' : circleTime r (fun u => w (a + u)) ≤ ((t - a : ℝ≥0) : ℝ≥0∞) := by
      have e : (t : ℝ≥0∞) = a + ((t - a : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_add, add_tsub_cancel_of_le hat]
      rw [e] at h
      exact (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).1 h
    obtain ⟨u, hu, hr⟩ := (circleTime_le_iff hw').1 h'
    refine ⟨a + u, le_self_add, ?_, ?_⟩
    · calc a + u ≤ a + (t - a) := add_le_add le_rfl hu
        _ = t := add_tsub_cancel_of_le hat
    · simpa only [add_zero] using hr
  · rintro ⟨s, has, hst, hr⟩
    obtain ⟨u, rfl⟩ := exists_add_of_le has
    have h1 : circleTime r (fun u => w (a + u)) ≤ u :=
      circleTime_le_of_le_norm hw' (by simpa only [add_zero] using hr)
    calc (a : ℝ≥0∞) + circleTime r (fun u => w (a + u)) ≤ a + u := add_le_add le_rfl h1
      _ = ((a + u : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_add a u).symm
      _ ≤ t := ENNReal.coe_le_coe.2 hst

/-- FILL (measurability; book lines 1469-1471): the event of `add_circleTime_le_iff` through countably many times: the
times `min(d_k, t)`, for a dense sequence `(d_k)` of times. The distance from `w_a` is continuous, so it attains its
maximum on `[a, t]`. -/
theorem add_circleTime_le_iff_dense (hw : Continuous w) {a t : ℝ≥0} {r : ℝ} :
    (a : ℝ≥0∞) + circleTime r (fun u => w (a + u)) ≤ t ↔
      a ≤ t ∧ ∀ n : ℕ, ∃ k : ℕ, a ≤ min (denseSeq ℝ≥0 k) t ∧
        r - 1 / ((n : ℝ) + 1) < ‖w (min (denseSeq ℝ≥0 k) t) - w a‖ := by
  rw [add_circleTime_le_iff hw]
  have hc : Continuous fun u : ℝ≥0 => ‖w u - w a‖ := (hw.sub continuous_const).norm
  constructor
  · rintro ⟨s, has, hst, hr⟩
    refine ⟨has.trans hst, fun n => ?_⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hcm : Continuous fun x : ℝ≥0 => ‖w (min x t) - w a‖ := hc.comp (continuous_id.min continuous_const)
    have hU : {x : ℝ≥0 | r - 1 / ((n : ℝ) + 1) < ‖w (min x t) - w a‖} ∈ 𝓝 s :=
      (isOpen_lt continuous_const hcm).mem_nhds (by
        show r - 1 / ((n : ℝ) + 1) < ‖w (min s t) - w a‖
        rw [min_eq_left hst]
        linarith)
    obtain ⟨u, hsu, hu⟩ := exists_Ico_subset_of_mem_nhds hU ⟨s + 1, lt_add_one s⟩
    obtain ⟨k, hk⟩ :=
      (denseRange_denseSeq ℝ≥0).exists_mem_open (isOpen_Ioo (a := s) (b := u)) (Set.nonempty_Ioo.2 hsu)
    have hk1 : s < denseSeq ℝ≥0 k := hk.1
    have hk2 : denseSeq ℝ≥0 k < u := hk.2
    exact ⟨k, le_min (has.trans hk1.le) (has.trans hst), hu ⟨hk1.le, hk2⟩⟩
  · rintro ⟨hat, hn⟩
    obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := a) (b := t)).exists_isMaxOn ⟨a, le_rfl, hat⟩ hc.continuousOn
    refine ⟨x, hx.1, hx.2, ?_⟩
    by_contra hlt
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hlt))
    obtain ⟨k, hk1, hk2⟩ := hn n
    have hle : ‖w (min (denseSeq ℝ≥0 k) t) - w a‖ ≤ ‖w x - w a‖ :=
      isMaxOn_iff.1 hmax _ ⟨hk1, min_le_right _ _⟩
    linarith

/-- FILL (measurability; book lines 1469-1471): `add_circleTime_le_iff_dense` for a time `x` in `[0, ∞]`: if
`x = ∞` both sides do not hold. -/
theorem add_circleTime_toNNReal_le_iff (hw : Continuous w) (x : ℝ≥0∞) (t : ℝ≥0) (r : ℝ) :
    x + circleTime r (fun u => w (x.toNNReal + u)) ≤ t ↔
      x ≤ t ∧ ∀ n : ℕ, ∃ k : ℕ, x ≤ ((min (denseSeq ℝ≥0 k) t : ℝ≥0) : ℝ≥0∞) ∧
        r - 1 / ((n : ℝ) + 1) < ‖w (min (denseSeq ℝ≥0 k) t) - w x.toNNReal‖ := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  · lift x to ℝ≥0 using hx
    simp only [ENNReal.toNNReal_coe, ENNReal.coe_le_coe]
    exact add_circleTime_le_iff_dense hw

/-- FILL: a time in `[0, ∞)`, read through `WithTop.untopA` or through `ENNReal.toNNReal`. -/
theorem untopA_eq_toNNReal {x : ℝ≥0∞} (hx : x ≠ ⊤) : WithTop.untopA (x : WithTop ℝ≥0) = x.toNNReal := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hx
  rw [← hr]
  rfl

variable {D : Set ℂ}

/-- Book lines 1470-1471 of the chapter on continuous potential theory, pin 65beea4: the point `Z_{T_{k+1}}` is the
place at which the path restarted at `T_k` reaches the circle of radius `½ dist(Z_{T_k}, ∂D)` about `Z_{T_k}`: for a
continuous path with `T_{k+1}` finite,
`w_{T_{k+1}} = w_{T_k} + circlePos (½ dist(w_{T_k}, ∂D)) (w_{T_k + ·} - w_{T_k})`. -/
theorem exitCircle_succ_eq (hw : Continuous w) {k : ℕ} (h : exitCircleTime D w (k + 1) < ⊤) :
    w (exitCircleTime D w (k + 1)).toNNReal = w (exitCircleTime D w k).toNNReal +
      circlePos (halfDist D (w (exitCircleTime D w k).toNNReal))
        (fun t => w ((exitCircleTime D w k).toNNReal + t) - w (exitCircleTime D w k).toNNReal) := by
  rw [exitCircleTime_succ D w k] at h
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 h
  have hw' : Continuous fun t => w ((exitCircleTime D w k).toNNReal + t) :=
    hw.comp (continuous_const.add continuous_id)
  rw [circlePos_sub_const, circlePos_eq hw', exitCircleTime_succ D w k, ENNReal.toNNReal_add h1.ne h2.ne]
  simp only [add_zero]
  ring

end Path

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {z : ℂ} {D : Set ℂ}

/-! ### The times `T_k` are stopping times, finite almost surely -/

/-- FILL (measurability; for "the strong Markov property at `T_k`", book lines 1473-1474 of the chapter on continuous
potential theory, pin 65beea4): if `τ` is a stopping time of the natural filtration of a process `Z` with measurable
values and continuous paths, and `ρ` is Borel, then the first time after `τ` at which `Z` reaches the circle of radius
`ρ(Z_τ)` about `Z_τ` is a stopping time. The event that this time is at most `t` is written through `τ`, the values
of `Z` at the countably many times `min(d_k, t) ≤ t` and the values at those times of the process stopped at `τ`
(`add_circleTime_toNNReal_le_iff`). -/
theorem isStoppingTime_add_circleTime (hm : ∀ t, StronglyMeasurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (Filtration.natural Z hm) τ)
    {ρ : ℂ → ℝ} (hρ : Measurable ρ) :
    IsStoppingTime (Filtration.natural Z hm)
      fun ω => τ ω + circleTime (ρ (Z (τ ω).toNNReal ω)) (fun u => Z ((τ ω).toNNReal + u) ω) := by
  intro t
  have hprog : IsStronglyProgressive (Filtration.natural Z hm) Z :=
    (Filtration.stronglyAdapted_natural hm).isStronglyProgressive_of_continuous hcont
  have hset : {ω | τ ω + circleTime (ρ (Z (τ ω).toNNReal ω)) (fun u => Z ((τ ω).toNNReal + u) ω) ≤ (t : ℝ≥0∞)} =
      {ω | τ ω ≤ (t : ℝ≥0∞)} ∩ ⋂ n : ℕ, ⋃ k : ℕ,
        ({ω | τ ω ≤ ((min (denseSeq ℝ≥0 k) t : ℝ≥0) : ℝ≥0∞)} ∩
          {ω | ρ (stoppedProcess Z τ (min (denseSeq ℝ≥0 k) t) ω) - 1 / ((n : ℝ) + 1) <
            ‖Z (min (denseSeq ℝ≥0 k) t) ω - stoppedProcess Z τ (min (denseSeq ℝ≥0 k) t) ω‖}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
    rw [add_circleTime_toNNReal_le_iff (hcont ω) (τ ω) t (ρ (Z (τ ω).toNNReal ω))]
    refine and_congr_right fun _ => forall_congr' fun n => exists_congr fun k => and_congr_right fun hk => ?_
    rw [stoppedProcess_eq_of_ge hk, untopA_eq_toNNReal (hk.trans_lt ENNReal.coe_lt_top).ne]
  refine MeasurableSet.congr ?_ hset.symm
  refine MeasurableSet.inter (hτ t) (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    MeasurableSet.inter ?_ ?_)
  · exact (Filtration.natural Z hm).mono (min_le_right _ t) _ (hτ _)
  · have hV : Measurable[Filtration.natural Z hm t] (stoppedProcess Z τ (min (denseSeq ℝ≥0 k) t)) :=
      ((hprog.stronglyAdapted_stoppedProcess hτ _).mono
        ((Filtration.natural Z hm).mono (min_le_right _ t))).measurable
    have hZq : Measurable[Filtration.natural Z hm t] (Z (min (denseSeq ℝ≥0 k) t)) :=
      ((Filtration.stronglyAdapted_natural hm _).mono
        ((Filtration.natural Z hm).mono (min_le_right _ t))).measurable
    have hS : MeasurableSet {p : ℂ × ℂ | ρ p.1 - 1 / ((n : ℝ) + 1) < ‖p.2 - p.1‖} :=
      measurableSet_lt ((hρ.comp measurable_fst).sub_const _) (measurable_snd.sub measurable_fst).norm
    exact (hV.prodMk hZq) hS

/-- FILL (measurability; for "the strong Markov property at `T_k`", book lines 1473-1474 of the chapter on continuous
potential theory, pin 65beea4): each time `T_k` of lines 1469-1471 is a stopping time of the natural filtration of
`Z`. By induction on `k` from `isStoppingTime_add_circleTime`. -/
theorem isStoppingTime_exitCircleTime (hm : ∀ t, StronglyMeasurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) (D : Set ℂ) (k : ℕ) :
    IsStoppingTime (Filtration.natural Z hm) fun ω => exitCircleTime D (fun t => Z t ω) k := by
  induction k with
  | zero =>
    have e : (fun ω => exitCircleTime D (fun t => Z t ω) 0) = fun _ : Ω => (((0 : ℝ≥0) : WithTop ℝ≥0)) :=
      funext fun ω => exitCircleTime_zero D _
    rw [e]
    exact isStoppingTime_const _ 0
  | succ k ih =>
    have e : (fun ω => exitCircleTime D (fun t => Z t ω) (k + 1)) = fun ω =>
        exitCircleTime D (fun t => Z t ω) k +
          circleTime (halfDist D (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω))
            (fun u => Z ((exitCircleTime D (fun t => Z t ω) k).toNNReal + u) ω) :=
      funext fun ω => exitCircleTime_succ D _ k
    rw [e]
    exact isStoppingTime_add_circleTime hm hcont ih (continuous_halfDist D).measurable

/-- FILL (measurability): the value of a process with measurable values and continuous paths at a measurable time. -/
theorem measurable_eval_toNNReal (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    {σ : Ω → ℝ≥0∞} (hσ : Measurable σ) : Measurable fun ω => Z (σ ω).toNNReal ω :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont
    fun t => (hm t).stronglyMeasurable).measurable.comp ((ENNReal.measurable_toNNReal.comp hσ).prodMk measurable_id)

/-- FILL (measurability): the time `T_k` is a measurable function of `ω`. -/
theorem measurable_exitCircleTime (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (D : Set ℂ) (k : ℕ) : Measurable fun ω => exitCircleTime D (fun t => Z t ω) k :=
  (isStoppingTime_exitCircleTime (fun t => (hm t).stronglyMeasurable) hcont D k).measurable'

/-- Book lines 1472-1473 of the chapter on continuous potential theory, pin 65beea4, "These circles bound closed disks
contained in `D`, so `T_k < τ` for all `k`", almost surely: if `τ = τ_{∂D}` is finite almost surely, then almost
surely every `T_k` is finite (`exitCircleTime_lt_top`, for each path from `z ∈ D` with `τ < ∞`; `Z_0 = z` almost
surely). -/
theorem ae_forall_exitCircleTime_lt_top (hD : IsOpen D) (hz : z ∈ D) (hZ : IsPlanarBrownian P Z z)
    (hcont : ∀ ω, Continuous fun t => Z t ω) (hfin : ∀ᵐ ω ∂P, boundaryTime D (fun t => Z t ω) < ⊤) :
    ∀ᵐ ω ∂P, ∀ k, exitCircleTime D (fun t => Z t ω) k < ⊤ := by
  filter_upwards [hZ.ae_eval_zero, hfin] with ω h0 hτ k
  exact exitCircleTime_lt_top (w := fun t => Z t ω) (hcont ω) hD (by show Z 0 ω ∈ D; rw [h0]; exact hz) hτ k

/-! ### `E_z h(Z_{T_k}) = h(z)` -/

/-- FILL: the function equal to `h` on `D` and to `0` elsewhere is bounded if `h` is bounded on `D`. -/
theorem abs_indicator_le {h : ℂ → ℝ} {C : ℝ} (hC : ∀ w ∈ D, |h w| ≤ C) (y : ℂ) : |D.indicator h y| ≤ |C| := by
  by_cases hy : y ∈ D
  · rw [Set.indicator_of_mem hy]
    exact (hC y hy).trans (le_abs_self C)
  · rw [Set.indicator_of_notMem hy, abs_zero]
    exact abs_nonneg C

/-- DIFFERENCE OF FORM (E-043): `h(Z_{T_k})` of lines 1478-1479 is written
`D.indicator h (Z_{T_k})`. The book's `h` is a function on `D`; the library's `h` is total on `ℂ` and controlled
only on `D`. The indicator is the book's `h` read as a function on `ℂ`, equal to `h(Z_{T_k})` almost surely
(`Z_{T_k} ∈ D`, lines 1472-1473).
Book lines 1473-1478 of the chapter on continuous potential theory, pin 65beea4: "By the strong Markov property at
`T_k` and rotation invariance, `Z_{T_{k+1}}` is uniformly distributed on that circle given the path up to time `T_k`
..., so by the mean value property of `h` we have `E_z h(Z_{T_{k+1}}) = E_z h(Z_{T_k})`." The first part is
`integral_step_eq_integral_circleAverage` at the stopping time `T_k` with the radius `½ dist(·, ∂D)`; the circle bounds
a closed disk contained in `D` (lines 1472-1473, `closedBall_exitCircle_subset`), so the average of `h` over it is
`h(Z_{T_k})` by the mean value property for spheres, Lemma `l.allballsmeanvalue`
(`circleAverage_eq_of_isMVHarmonicOn`). -/
theorem integral_exitCircle_succ [IsProbabilityMeasure P] (hD : IsOpen D) (hz : z ∈ D)
    (hne : (frontier D).Nonempty) (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) (hbt : ∀ᵐ ω ∂P, boundaryTime D (fun t => Z t ω) < ⊤)
    {h : ℂ → ℝ} (hh : IsMVHarmonicOn D h) {C : ℝ}
    (hC : ∀ w ∈ D, |h w| ≤ C) (k : ℕ) :
    ∫ ω, D.indicator h (Z (exitCircleTime D (fun t => Z t ω) (k + 1)).toNNReal ω) ∂P =
      ∫ ω, D.indicator h (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω) ∂P := by
  have hτ := isStoppingTime_exitCircleTime (fun t => (hm t).stronglyMeasurable) hcont D k
  have hall := ae_forall_exitCircleTime_lt_top hD hz hZ hcont hbt
  have hfin : ∀ᵐ ω ∂P, exitCircleTime D (fun t => Z t ω) k < ⊤ := by filter_upwards [hall] with ω h using h k
  have hfin1 : ∀ᵐ ω ∂P, exitCircleTime D (fun t => Z t ω) (k + 1) < ⊤ := by
    filter_upwards [hall] with ω h using h (k + 1)
  have hpos : ∀ᵐ ω ∂P, 0 < halfDist D (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω) := by
    filter_upwards [hZ.ae_eval_zero, hfin] with ω h0 hT
    exact halfDist_pos hD hne
      (exitCircle_mem (w := fun t => Z t ω) (hcont ω) hD hne (by show Z 0 ω ∈ D; rw [h0]; exact hz) hT)
  have hstep := integral_step_eq_integral_circleAverage hZ hm hcont hτ hfin (continuous_halfDist D).measurable
    (measurable_indicator_of_isMVHarmonicOn hD hh) (abs_indicator_le hC) hpos
  calc ∫ ω, D.indicator h (Z (exitCircleTime D (fun t => Z t ω) (k + 1)).toNNReal ω) ∂P
      = ∫ ω, D.indicator h (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω +
          circlePos (halfDist D (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω))
            (fun t => Z ((exitCircleTime D (fun t => Z t ω) k).toNNReal + t) ω -
              Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hfin1] with ω hT
        exact congrArg (D.indicator h) (exitCircle_succ_eq (w := fun t => Z t ω) (hcont ω) hT)
    _ = ∫ ω, Real.circleAverage (D.indicator h) (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)
          (halfDist D (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)) ∂P := hstep
    _ = ∫ ω, D.indicator h (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hZ.ae_eval_zero, hfin, hpos] with ω h0 hT hp
        have hw0 : (fun t => Z t ω) 0 ∈ D := by show Z 0 ω ∈ D; rw [h0]; exact hz
        have hsub : Metric.closedBall (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)
            (halfDist D (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)) ⊆ D :=
          closedBall_exitCircle_subset (w := fun t => Z t ω) (hcont ω) hD hne hw0 hT
        have hmem : Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω ∈ D :=
          exitCircle_mem (w := fun t => Z t ω) (hcont ω) hD hne hw0 hT
        have hcongr : Real.circleAverage (D.indicator h) (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)
            (halfDist D (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)) =
            Real.circleAverage h (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)
              (halfDist D (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)) :=
          Real.circleAverage_congr_sphere fun y hy => Set.indicator_of_mem
            (hsub (Metric.sphere_subset_closedBall (by rwa [abs_of_pos hp] at hy))) h
        show Real.circleAverage (D.indicator h) (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)
            (halfDist D (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)) =
          D.indicator h (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)
        rw [hcongr, circleAverage_eq_of_isMVHarmonicOn hD hh hp hsub, Set.indicator_of_mem hmem]

/-- DIFFERENCE OF FORM (E-043): `h(Z_{T_k})` of lines 1478-1479 is written
`D.indicator h (Z_{T_k})`. The book's `h` is a function on `D`; the library's `h` is total on `ℂ` and controlled
only on `D`. The indicator is the book's `h` read as a function on `ℂ`, equal to `h(Z_{T_k})` almost surely
(`Z_{T_k} ∈ D`, lines 1472-1473).
Book lines 1478-1479 of the chapter on continuous potential theory, pin 65beea4: "Hence `E_z h(Z_{T_k}) = h(z)`
for all `k`." By induction on `k` from `integral_exitCircle_succ`; for `k = 0`, `Z_0 = z` almost surely. -/
theorem integral_exitCircle [IsProbabilityMeasure P] (hD : IsOpen D) (hz : z ∈ D) (hne : (frontier D).Nonempty)
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (hbt : ∀ᵐ ω ∂P, boundaryTime D (fun t => Z t ω) < ⊤) {h : ℂ → ℝ} (hh : IsMVHarmonicOn D h) {C : ℝ}
    (hC : ∀ w ∈ D, |h w| ≤ C) (k : ℕ) :
    ∫ ω, D.indicator h (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω) ∂P = h z := by
  induction k with
  | zero =>
    have hae : (fun ω => D.indicator h (Z (exitCircleTime D (fun t => Z t ω) 0).toNNReal ω)) =ᵐ[P] fun _ => h z := by
      filter_upwards [hZ.ae_eval_zero] with ω h0
      show D.indicator h (Z (exitCircleTime D (fun t => Z t ω) 0).toNNReal ω) = h z
      rw [exitCircleTime_zero, ENNReal.toNNReal_zero, h0, Set.indicator_of_mem hz]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  | succ k ih => rw [integral_exitCircle_succ hD hz hne hZ hm hcont hbt hh hC k, ih]

/-! ### The limit -/

/-- DIFFERENCE OF FORM (E-043): `h(Z_{T_k})` of line 1498 is written
`D.indicator h (Z_{T_k})`. The book's `h` is a function on `D`; the library's `h` is total on `ℂ` and controlled
only on `D`. The indicator is the book's `h` read as a function on `ℂ`, equal to `h(Z_{T_k})` almost surely
(`Z_{T_k} ∈ D`, lines 1472-1473).
Book lines 1492-1498 of the chapter on continuous potential theory, pin 65beea4: "... hence `T = τ` and
`Z_{T_k} → Z_τ`. Since planar Brownian motion almost surely never hits a given point, we have `Z_τ ∉ E` almost surely,
and then `h(Z_{T_k}) → f(Z_τ)`." The convergence `Z_{T_k} → Z_τ` is `tendsto_exitCircle`, for the paths from `z` with
`τ` and all `T_k` finite; `IsPlanarBrownian.ae_forall_ne` is applied to the points of the finite set `E`, none of which
is `z` (`z ∈ D` and `E ⊂ ∂D`); the points `Z_{T_k}` are in `D` (lines 1472-1473) and `Z_τ ∈ ∂D ∖ E`, so the
hypothesis on `h` applies. -/
theorem ae_tendsto_exitCircle (hD : IsOpen D) (hz : z ∈ D)
    (hZ : IsPlanarBrownian P Z z) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (hfin : ∀ᵐ ω ∂P, boundaryTime D (fun t => Z t ω) < ⊤) {E : Set ℂ} (hE : E.Finite) (hED : E ⊆ frontier D)
    {f h : ℂ → ℝ} (hlim : ∀ y ∈ frontier D \ E, Tendsto h (𝓝[D] y) (𝓝 (f y))) :
    ∀ᵐ ω ∂P, Tendsto (fun k => D.indicator h (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω)) atTop
      (𝓝 (f (Z (boundaryTime D (fun t => Z t ω)).toNNReal ω))) := by
  have hnotE : ∀ᵐ ω ∂P, ∀ e ∈ E, ∀ t, Z t ω ≠ e := by
    refine (ae_ball_iff hE.countable).2 fun e he => hZ.ae_forall_ne ?_
    intro hez
    have hmem : z ∈ D ∩ frontier D := ⟨hz, hED (hez ▸ he)⟩
    rw [hD.inter_frontier_eq] at hmem
    exact hmem
  filter_upwards [hZ.ae_eval_zero, ae_forall_exitCircleTime_lt_top hD hz hZ hcont hfin, hfin, hnotE]
    with ω h0 hT hτ hE'
  have hw0 : (fun t => Z t ω) 0 ∈ D := by show Z 0 ω ∈ D; rw [h0]; exact hz
  have hx := (tendsto_exitCircle_of_lt_top (w := fun t => Z t ω) (hcont ω) hD hw0 hτ).1
  have hy : Z (boundaryTime D (fun t => Z t ω)).toNNReal ω ∈ frontier D :=
    mem_frontier_at_boundaryTime (w := fun t => Z t ω) (hcont ω) hτ
  have hne : (frontier D).Nonempty := ⟨_, hy⟩
  have hmem : ∀ k, Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω ∈ D := fun k =>
    exitCircle_mem (w := fun t => Z t ω) (hcont ω) hD hne hw0 (hT k)
  have h1 : Tendsto (fun k => Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω) atTop
      (𝓝[D] (Z (boundaryTime D (fun t => Z t ω)).toNNReal ω)) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall hmem⟩
  have h2 := (hlim _ ⟨hy, fun hyE => hE' _ hyE _ rfl⟩).comp h1
  exact h2.congr fun k => (Set.indicator_of_mem (hmem k) h).symm

/-- Book lines 1498-1500 of the chapter on continuous potential theory, pin 65beea4: "Since `h` is bounded, by the
bounded convergence theorem we conclude that `h(z) = E_z f(Z_τ)`", with `τ` written `boundaryTime D` of the path.
From `integral_exitCircle` (`E_z h(Z_{T_k}) = h(z)` for all `k`) and `ae_tendsto_exitCircle`. -/
theorem harmonic_exit_boundaryTime [IsProbabilityMeasure P] (hD : IsOpen D) (hz : z ∈ D)
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (hfin : ∀ᵐ ω ∂P, boundaryTime D (fun t => Z t ω) < ⊤) {E : Set ℂ} (hE : E.Finite) (hED : E ⊆ frontier D)
    {f h : ℂ → ℝ} (hh : IsMVHarmonicOn D h) {C : ℝ} (hC : ∀ w ∈ D, |h w| ≤ C)
    (hlim : ∀ y ∈ frontier D \ E, Tendsto h (𝓝[D] y) (𝓝 (f y))) :
    h z = ∫ ω, f (Z (boundaryTime D (fun t => Z t ω)).toNNReal ω) ∂P := by
  obtain ⟨ω₀, hω₀⟩ := hfin.exists
  have hne : (frontier D).Nonempty := ⟨_, mem_frontier_at_boundaryTime (w := fun t => Z t ω₀) (hcont ω₀) hω₀⟩
  have hgm := measurable_indicator_of_isMVHarmonicOn hD hh
  have hconv := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k ω => D.indicator h (Z (exitCircleTime D (fun t => Z t ω) k).toNNReal ω))
    (f := fun ω => f (Z (boundaryTime D (fun t => Z t ω)).toNNReal ω)) (fun _ => |C|)
    (fun k => (hgm.comp (measurable_eval_toNNReal hm hcont
      (measurable_exitCircleTime hm hcont D k))).aestronglyMeasurable)
    (integrable_const _)
    (fun k => Eventually.of_forall fun ω => (Real.norm_eq_abs _).le.trans (abs_indicator_le hC _))
    (ae_tendsto_exitCircle hD hz hZ hcont hfin hE hED hlim)
  exact tendsto_nhds_unique tendsto_const_nhds
    (hconv.congr fun k => integral_exitCircle hD hz hne hZ hm hcont hfin hh hC k)

/-! ### The lemma -/

/-- DIFFERENCE OF FORM (E-045): `Z_0 = z` for the motion from `z`
(line 1468, "Fix `z ∈ D`") holds almost surely, not surely. The process class of the frozen statement has `Z_0 = z`
almost surely; the proof works on that almost sure event.
`l.harmonic-exit` (book lines 1454-1465 of the chapter on continuous potential theory, pin 65beea4; proof lines
1467-1500), for one planar Brownian motion `Z` from `z ∈ D` with measurable values and continuous paths that reaches
`∂D` almost surely: "Let `E ⊂ ∂D` be finite, let `f : ∂D → ℝ` be bounded and Borel measurable, and let `h` be a
bounded harmonic function on `D` such that `h(w) → f(y)` as `w → y` within `D`, for every `y ∈ ∂D ∖ E`. Then ...
`h(z) = E_z[f(Z_{τ_{∂D}})]`." The hypotheses and the conclusion are those of the frozen statement
`Book.Statement.l_harmonic_exit`, except that `P_z{τ_{∂D} < ∞} = 1` is asked for this process only. The proof is the
book's: `harmonic_exit_boundaryTime`; here the hitting time `hittingAfter Z (frontier D) 0` and `stoppedValue` are
identified with `boundaryTime D` of the path and the value of the path at that time. The hypotheses that `f` is
bounded and Borel on `∂D` serve in the book for the expectation `E_z[f(Z_τ)]` to be defined; the proof does not use
them (the Lean integral is defined for every function, and the limit in the bounded convergence theorem needs no
hypothesis on `f`). -/
theorem harmonic_exit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℂ}
    {z : ℂ} {D : Set ℂ} (hD : IsOpen D) (hz : z ∈ D) (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) (hfin : P {ω | hittingAfter Z (frontier D) 0 ω < ⊤} = 1)
    {E : Set ℂ} (hE : E.Finite) (hED : E ⊆ frontier D) {f : ℂ → ℝ} (_hf : Measurable ((frontier D).restrict f))
    (_hfb : ∃ C : ℝ, ∀ y ∈ frontier D, |f y| ≤ C) {h : ℂ → ℝ} (hh : IsMVHarmonicOn D h)
    (hhb : ∃ C : ℝ, ∀ w ∈ D, |h w| ≤ C) (hlim : ∀ y ∈ frontier D \ E, Tendsto h (𝓝[D] y) (𝓝 (f y))) :
    h z = ∫ ω in {ω | hittingAfter Z (frontier D) 0 ω < ⊤},
      f (stoppedValue Z (hittingAfter Z (frontier D) 0) ω) ∂P := by
  obtain ⟨C, hC⟩ := hhb
  have hSm : MeasurableSet {ω | hittingAfter Z (frontier D) 0 ω < ⊤} :=
    measurableSet_hittingAfter_lt_top hm hcont isClosed_frontier
  have hae : ∀ᵐ ω ∂P, ω ∈ {ω | hittingAfter Z (frontier D) 0 ω < ⊤} := (mem_ae_iff_prob_eq_one hSm).2 hfin
  have hbt : ∀ᵐ ω ∂P, boundaryTime D (fun t => Z t ω) < ⊤ := by
    filter_upwards [hae] with ω hω
    rw [← hittingAfter_frontier_eq_boundaryTime Z D ω]
    exact hω
  rw [Measure.restrict_eq_self_of_ae_mem hae, harmonic_exit_boundaryTime hD hz hZ hm hcont hbt hE hED hh hC hlim]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  have hω' : (hittingAfter Z (frontier D) 0 ω : ℝ≥0∞) ≠ ⊤ := ne_of_lt hω
  show f (Z (boundaryTime D (fun t => Z t ω)).toNNReal ω) =
    f (Z (WithTop.untopA (hittingAfter Z (frontier D) 0 ω)) ω)
  rw [untopA_eq_toNNReal hω', hittingAfter_frontier_eq_boundaryTime Z D ω]

end LaplacianGrowth.Continuum.Brownian
