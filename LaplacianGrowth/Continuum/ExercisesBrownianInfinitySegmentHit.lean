import LaplacianGrowth.Continuum.ExercisesBrownianInfinityJoukowski
import LaplacianGrowth.Continuum.Brownian.BeurlingEstimateSteps
import LaplacianGrowth.Continuum.Brownian.HarmonicExit

/-!
# Brownian motion hits the segment `[-1, 1]` almost surely

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.segment-harmonic-measure`, lines 1449-1459: "for `R > 1`
the bounded open set `D_R = φ({1 < |w| < R})` has boundary `[-1, 1] ∪ φ(𝔠_R)`. By Lemma
`l.harmonic-holomorphic-composition`, the function `z ↦ 1 - log|ψ(z)|/log R` is harmonic on `D_R`, and it tends to `1`
at `[-1, 1]` and to `0` at `φ(𝔠_R)`. Since Brownian motion leaves the bounded set `D_R` almost surely, by Lemma
`l.harmonic-exit`, from `z ∈ D_R` it reaches `[-1, 1]` before `φ(𝔠_R)` with probability `1 - log|ψ(z)|/log R`, which
tends to `1` as `R → ∞`."

* `segDomain R` is `D_R`, written `{z ∉ [-1, 1] : |ψ(z)| < R}` (`joukowski_image_annulus`);
* `isMVHarmonicOn_segV`: the harmonic function; `tendsto_segV_segment`, `tendsto_segV_outer`: its limits at the two
  parts of the boundary (a point of `∂D_R` off `[-1, 1]` has `|ψ| = R`, `norm_joukowskiInv_eq_of_mem_frontier`);
* `segV_le_measure_hit`: `l.harmonic-exit` with the boundary values `1` on `[-1, 1]` and `0` elsewhere: the probability
  of reaching `[-1, 1]` at the exit time of `D_R` is `1 - log|ψ(z)|/log R`, and it is at most `P_z{τ_{[-1,1]} < ∞}`;
* `measure_hit_segment_eq_one`: letting `R → ∞`.
-/

open MeasureTheory Filter Topology ProbabilityTheory Metric Set
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.ExercisesBrownianInfinity

open LaplacianGrowth.Continuum.Brownian

/-- `D_R = φ({1 < |w| < R}) = {z ∉ [-1, 1] : |ψ(z)| < R}` (line 1451, `joukowski_image_annulus`). -/
def segDomain (R : ℝ) : Set ℂ := {z : ℂ | z ∉ segment ∧ ‖joukowskiInv z‖ < R}

theorem segDomain_subset (R : ℝ) : segDomain R ⊆ segmentᶜ := fun _ hz => hz.1

theorem isOpen_segDomain (R : ℝ) : IsOpen (segDomain R) :=
  differentiableOn_joukowskiInv.continuousOn.isOpen_inter_preimage isOpen_segment_compl
    (isOpen_lt continuous_norm continuous_const)

/-- `D_R` is bounded: `|z| ≤ |ψ(z)| < R` (`norm_le_norm_joukowskiInv`). -/
theorem isBounded_segDomain (R : ℝ) : Bornology.IsBounded (segDomain R) :=
  isBounded_iff_forall_norm_le.2 ⟨R, fun _ hz => (norm_le_norm_joukowskiInv hz.1).trans hz.2.le⟩

/-- The function `1 - log|ψ(z)|/log R` of line 1454. -/
noncomputable def segV (R : ℝ) (z : ℂ) : ℝ := 1 - Real.log ‖joukowskiInv z‖ / Real.log R

/-- FILL: a constant is harmonic. -/
theorem isMVHarmonicAt_const_complex (c : ℝ) (x : ℂ) : IsMVHarmonicAt (fun _ : ℂ => c) x :=
  ⟨ball x 1, ball_mem_nhds x one_pos, integrableOn_const measure_ball_lt_top.ne, fun y r hr _ =>
    (setAverage_const (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne c).symm⟩

/-- Lines 1453-1454: by Lemma `l.harmonic-holomorphic-composition` (`Planar.isMVHarmonicOn_comp` with the holomorphic
`ψ`, and `log|w|` harmonic off `0`, `BeurlingEstimate.isMVHarmonicOn_log_norm_sub`), `1 - log|ψ(z)|/log R` is harmonic
on `D_R`. -/
theorem isMVHarmonicOn_segV (R : ℝ) : IsMVHarmonicOn (segDomain R) (segV R) := by
  have h0 := BeurlingEstimate.isMVHarmonicOn_log_norm_sub 0
  simp only [sub_zero] at h0
  have h := Planar.isMVHarmonicOn_comp (isOpen_segDomain R) isOpen_compl_singleton h0
    (differentiableOn_joukowskiInv.mono (segDomain_subset R)) fun z hz => by
      have := one_lt_norm_joukowskiInv hz.1
      intro h0
      rw [mem_singleton_iff] at h0
      rw [h0, norm_zero] at this
      linarith
  intro z hz
  have h1 := isMVHarmonicAt_const_mul' (-(Real.log R)⁻¹) (h z hz)
  have h2 := MultipleSources.OvalExterior.isMVHarmonicAt_add (isMVHarmonicAt_const_complex 1 z) h1
  convert h2 using 1
  funext w
  simp only [segV, Function.comp_apply]
  ring

theorem segV_mem_Icc {R : ℝ} {z : ℂ} (hz : z ∈ segDomain R) : 0 ≤ segV R z ∧ segV R z ≤ 1 := by
  have h1 := one_lt_norm_joukowskiInv hz.1
  have hR : 1 < R := h1.trans hz.2
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hl0 : 0 < Real.log ‖joukowskiInv z‖ := Real.log_pos h1
  have hl1 : Real.log ‖joukowskiInv z‖ < Real.log R := Real.log_lt_log (by linarith) hz.2
  have hq : Real.log ‖joukowskiInv z‖ / Real.log R ≤ 1 := (div_le_one hlogR).2 hl1.le
  have hq0 : 0 ≤ Real.log ‖joukowskiInv z‖ / Real.log R := div_nonneg hl0.le hlogR.le
  unfold segV
  constructor <;> linarith

/-- Line 1455: `1 - log|ψ(z)|/log R → 1` at `[-1, 1]`: every limit point `y` of `ψ(z)` has `|y| = 1`
(`tendsto_comp_joukowskiInv`). -/
theorem tendsto_segV_segment (R : ℝ) {x : ℂ} (hx : x ∈ segment) :
    Tendsto (segV R) (𝓝[segDomain R] x) (𝓝 1) := by
  have h := tendsto_comp_joukowskiInv (G := fun w => 1 - Real.log ‖w‖ / Real.log R) (L := 1) hx
    fun y hy _ => by
      have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
      have hc : ContinuousAt (fun w : ℂ => 1 - Real.log ‖w‖ / Real.log R) y :=
        continuousAt_const.sub (((continuous_norm.continuousAt).log (norm_ne_zero_iff.2 hy0)).div_const _)
      have := hc.tendsto
      rw [hy, Real.log_one, zero_div, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  exact h.mono_left (nhdsWithin_mono _ (segDomain_subset R))

/-- FILL (line 1451, "boundary `[-1, 1] ∪ φ(𝔠_R)`"): a point of `∂D_R` off `[-1, 1]` has `|ψ| = R` (continuity of `ψ`
off `[-1, 1]`). -/
theorem norm_joukowskiInv_eq_of_mem_frontier {R : ℝ} {y : ℂ} (hy : y ∈ frontier (segDomain R))
    (hyS : y ∉ segment) : ‖joukowskiInv y‖ = R := by
  have hc : ContinuousAt (fun z => ‖joukowskiInv z‖) y := (continuousAt_joukowskiInv hyS).norm
  have hcl := frontier_subset_closure hy
  haveI : (𝓝[segDomain R] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hle : ‖joukowskiInv y‖ ≤ R :=
    le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun z (hz : z ∈ segDomain R) => hz.2.le)
  have hnot : y ∉ segDomain R := fun h => ((isOpen_segDomain R).frontier_eq ▸ hy).2 h
  refine le_antisymm hle (not_lt.1 fun hlt => hnot ⟨hyS, hlt⟩)

/-- Line 1455: `1 - log|ψ(z)|/log R → 0` at the points of `∂D_R` off `[-1, 1]` (they are on `φ(𝔠_R)`). -/
theorem tendsto_segV_outer {R : ℝ} (hR : 1 < R) {y : ℂ} (hy : y ∈ frontier (segDomain R)) (hyS : y ∉ segment) :
    Tendsto (segV R) (𝓝[segDomain R] y) (𝓝 0) := by
  have hn := norm_joukowskiInv_eq_of_mem_frontier hy hyS
  have hc : ContinuousAt (segV R) y := by
    have hne : ‖joukowskiInv y‖ ≠ 0 := by rw [hn]; linarith
    exact continuousAt_const.sub ((continuousAt_joukowskiInv hyS).norm.log hne |>.div_const _)
  have hval : segV R y = 0 := by
    rw [segV, hn, div_self (Real.log_pos hR).ne', sub_self]
  rw [← hval]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}

omit [MeasurableSpace Ω] in
/-- FILL: if the path is in `[-1, 1]` at the time `τ(ω)`, then `τ_{[-1,1]}(ω) < ∞`. -/
theorem indicator_stoppedValue_le (hcont : ∀ ω, Continuous fun t => Z t ω) {τ : Ω → WithTop ℝ≥0} {ω : Ω} :
    segment.indicator (fun _ => (1 : ℝ)) (stoppedValue Z τ ω) ≤
      {ω | hittingAfter Z segment 0 ω < ⊤}.indicator (fun _ => (1 : ℝ)) ω := by
  by_cases hS : stoppedValue Z τ ω ∈ segment
  · rw [indicator_of_mem hS]
    have hω : ω ∈ {ω | hittingAfter Z segment 0 ω < ⊤} := by
      show hittingAfter Z segment 0 ω < ⊤
      rw [hittingAfter_eq_pathHit hcont isClosed_segment ω]
      exact lt_of_le_of_lt (pathHit_le_of_mem isClosed_segment (hcont ω) hS) ENNReal.coe_lt_top
    exact (indicator_of_mem hω (fun _ => (1 : ℝ))).ge
  · rw [indicator_of_notMem hS]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- Lines 1455-1459: by Lemma `l.harmonic-exit` on the bounded open set `D_R` (`measure_hittingAfter_frontier_lt_top`),
with the boundary values `1` on `[-1, 1]` and `0` on `φ(𝔠_R)`, the probability that Brownian motion from `z ∈ D_R`
reaches `[-1, 1]` before `φ(𝔠_R)` is `1 - log|ψ(z)|/log R`; this is at most `P_z{τ_{[-1,1]} < ∞}`. -/
theorem segV_le_measure_hit [IsProbabilityMeasure P] (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {R : ℝ} (hR : 1 < R) (hz : z ∈ segDomain R) :
    segV R z ≤ P.real {ω | hittingAfter Z segment 0 ω < ⊤} := by
  have hfin := BeurlingEstimate.measure_hittingAfter_frontier_lt_top hZ hcont (isOpen_segDomain R)
    (isBounded_segDomain R) hz
  have hg : Measurable (segment.indicator fun _ : ℂ => (1 : ℝ)) :=
    measurable_const.indicator isClosed_segment.measurableSet
  have h := harmonic_exit (isOpen_segDomain R) hz hZ hm hcont hfin finite_empty (empty_subset _)
    (hg.comp measurable_subtype_coe) ⟨1, fun y _ => by
      by_cases hy : y ∈ segment <;> simp [indicator, hy]⟩
    (isMVHarmonicOn_segV R) ⟨1, fun w hw => abs_le.2 ⟨by linarith [(segV_mem_Icc hw).1], (segV_mem_Icc hw).2⟩⟩
    (fun y hy => by
      by_cases hyS : y ∈ segment
      · rw [indicator_of_mem hyS]
        exact tendsto_segV_segment R hyS
      · rw [indicator_of_notMem hyS]
        exact tendsto_segV_outer hR hy.1 hyS)
  rw [h]
  have hSm := measurableSet_hittingAfter_lt_top hm hcont (isClosed_frontier (s := segDomain R))
  have hTm := measurableSet_hittingAfter_lt_top hm hcont isClosed_segment
  have hint : Integrable ({ω | hittingAfter Z segment 0 ω < ⊤}.indicator fun _ => (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hTm
  calc ∫ ω in {ω | hittingAfter Z (frontier (segDomain R)) 0 ω < ⊤},
        segment.indicator (fun _ => (1 : ℝ)) (stoppedValue Z (hittingAfter Z (frontier (segDomain R)) 0) ω) ∂P
      ≤ ∫ ω in {ω | hittingAfter Z (frontier (segDomain R)) 0 ω < ⊤},
        {ω | hittingAfter Z segment 0 ω < ⊤}.indicator (fun _ => (1 : ℝ)) ω ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => indicator_nonneg (fun _ _ => zero_le_one) _)
          hint.integrableOn ?_
        exact (ae_restrict_iff' hSm).2 (Eventually.of_forall fun _ _ => indicator_stoppedValue_le hcont)
    _ ≤ ∫ ω, {ω | hittingAfter Z segment 0 ω < ⊤}.indicator (fun _ => (1 : ℝ)) ω ∂P :=
        setIntegral_le_integral hint (Eventually.of_forall fun ω => indicator_nonneg (fun _ _ => zero_le_one) _)
    _ = P.real {ω | hittingAfter Z segment 0 ω < ⊤} := integral_indicator_one hTm

/-- Lines 1449-1459: Brownian motion hits the segment almost surely. From `z ∉ [-1, 1]`, `z ∈ D_R` for every
`R > |ψ(z)|`, and `1 - log|ψ(z)|/log R → 1` as `R → ∞`; from `z ∈ [-1, 1]`, `τ_{[-1,1]} = 0`. -/
theorem measure_hit_segment_eq_one [IsProbabilityMeasure P] (hZ : IsPlanarBrownian P Z z)
    (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω) :
    P {ω | hittingAfter Z segment 0 ω < ⊤} = 1 := by
  have hTm := measurableSet_hittingAfter_lt_top hm hcont isClosed_segment
  by_cases hzS : z ∈ segment
  · refine (mem_ae_iff_prob_eq_one hTm).1 ?_
    filter_upwards [hZ.ae_eval_zero] with ω hω
    show hittingAfter Z segment 0 ω < ⊤
    rw [hittingAfter_eq_pathHit hcont isClosed_segment ω]
    exact lt_of_le_of_lt (pathHit_le_of_mem isClosed_segment (hcont ω) (t := 0) (by rw [hω]; exact hzS))
      ENNReal.coe_lt_top
  · set a := Real.log ‖joukowskiInv z‖
    have hlim : Tendsto (fun R => 1 - a / Real.log R) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := a)).div_atTop Real.tendsto_log_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    have hev : ∀ᶠ R in atTop, 1 - a / Real.log R ≤ P.real {ω | hittingAfter Z segment 0 ω < ⊤} := by
      filter_upwards [eventually_gt_atTop ‖joukowskiInv z‖] with R hR
      exact segV_le_measure_hit hZ hm hcont ((one_lt_norm_joukowskiInv hzS).trans hR) ⟨hzS, hR⟩
    have h1 : 1 ≤ P.real {ω | hittingAfter Z segment 0 ω < ⊤} := le_of_tendsto hlim hev
    refine le_antisymm prob_le_one ?_
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top (measure_ne_top _ _)]
    simpa [measureReal_def] using h1

end LaplacianGrowth.Continuum.ExercisesBrownianInfinity
