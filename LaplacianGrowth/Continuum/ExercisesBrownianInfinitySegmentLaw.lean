import LaplacianGrowth.Continuum.ExercisesBrownianInfinitySegmentHit
import LaplacianGrowth.Continuum.ExercisesBrownianInfinitySegmentDensity
import LaplacianGrowth.Continuum.ExercisesBrownianInfinityMeasure

/-!
# `E_z f(Z_{τ_{[-1,1]}}) = G(ψ(z))` and its limit as `|z| → ∞`

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.segment-harmonic-measure`, lines 1461-1474: "let `u` be the
Poisson integral of `y ↦ f(φ(ȳ))`. As in the solution of Exercise `x.harmonic-measure-infinity`, the function
`G(w) := u(1/w)` is bounded and harmonic for `|w| > 1` and tends to `f(φ(y))` as `w → y ∈ 𝔠_1`, so by Lemma
`l.harmonic-holomorphic-composition`, `G ∘ ψ` is bounded and harmonic on `ℂ ∖ [-1, 1]`. As `z` tends to a point
`x ∈ [-1, 1]`, every limit point `y` of `ψ(z)` lies on `𝔠_1` and satisfies `φ(y) = x`, so `G(ψ(z)) → f(x)`. By Lemma
`l.harmonic-exit`, `E_z f(Z_{τ_{[-1,1]}}) = G(ψ(z))`, which tends to `u(0)` as `|z| → ∞`."

* `segG`: `G ∘ ψ` with `G(w) = u(1/w)` (the function `z ↦ u(ρ/z)` of `ExercisesBrownianInfinityLimit` at `ρ = 1`);
* `isMVHarmonicOn_segG`, `abs_segG_le`, `tendsto_segG` (the boundary values);
* `setIntegral_segment_eq` (`l.harmonic-exit` on `ℂ ∖ [-1, 1]`, whose boundary is `[-1, 1]`, `frontier_segment_compl`);
* `exists_abs_segG_sub_lt`: the limit `u(0)` as `|z| → ∞` (`|1/ψ(z)| ≤ 1/|z|`).
-/

open MeasureTheory Filter Topology ProbabilityTheory Metric Set
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.ExercisesBrownianInfinity

open LaplacianGrowth.Continuum.Brownian

/-- `G(ψ(z)) = u(1/ψ(z))` (lines 1462-1466), `u` the Poisson integral of `y ↦ f(φ(ȳ))`. -/
noncomputable def segG (f : ℂ → ℝ) (z : ℂ) : ℝ := diskPoisson (segData f) (((1 : ℝ) : ℂ) / joukowskiInv z)

theorem joukowskiInv_mem_compl_closedBall {z : ℂ} (hz : z ∉ segment) :
    joukowskiInv z ∈ (closedBall (0 : ℂ) 1)ᶜ := by
  simpa using one_lt_norm_joukowskiInv hz

/-- Lines 1463-1466: `G` is harmonic for `|w| > 1` (`isMVHarmonicOn_outerPoisson` at `ρ = 1`), so by Lemma
`l.harmonic-holomorphic-composition` (`Planar.isMVHarmonicOn_comp` with `ψ`), `G ∘ ψ` is harmonic on
`ℂ ∖ [-1, 1]`. -/
theorem isMVHarmonicOn_segG {f : ℂ → ℝ} (hf : ContinuousOn f segment) {C : ℝ} (hb : ∀ x ∈ segment, |f x| ≤ C) :
    IsMVHarmonicOn segmentᶜ (segG f) :=
  Planar.isMVHarmonicOn_comp isOpen_segment_compl isClosed_closedBall.isOpen_compl
    (isMVHarmonicOn_outerPoisson (continuousOn_segData hf) (fun _ hy => abs_segData_le hb hy) one_pos)
    differentiableOn_joukowskiInv fun _ hz => joukowskiInv_mem_compl_closedBall hz

/-- Line 1466: `G ∘ ψ` is bounded (`abs_diskPoisson_le`). -/
theorem abs_segG_le {f : ℂ → ℝ} (hf : ContinuousOn f segment) {C : ℝ} (hb : ∀ x ∈ segment, |f x| ≤ C) {z : ℂ}
    (hz : z ∉ segment) : |segG f z| ≤ C :=
  abs_diskPoisson_le (continuousOn_segData hf) (fun _ hy => abs_segData_le hb hy)
    (div_mem_ball_one one_pos (joukowskiInv_mem_compl_closedBall hz))

/-- Lines 1463-1464, "as in the solution of Exercise `x.harmonic-measure-infinity`": `G(w) = u(1/w) → f(φ(y))` as
`w → y ∈ 𝔠_1` within `|w| > 1` (`1/w → 1/y = ȳ` and `u` has the boundary value `f(φ(\overline{ȳ})) = f(φ(y))`). -/
theorem tendsto_outerPoisson_segData {f : ℂ → ℝ} (hf : ContinuousOn f segment) {C : ℝ}
    (hb : ∀ x ∈ segment, |f x| ≤ C) {y : ℂ} (hy : ‖y‖ = 1) :
    Tendsto (fun w => diskPoisson (segData f) (((1 : ℝ) : ℂ) / w)) (𝓝[(closedBall (0 : ℂ) 1)ᶜ] y)
      (𝓝 (f (joukowski y))) := by
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  have h1 : Tendsto (fun w : ℂ => ((1 : ℝ) : ℂ) / w) (𝓝[(closedBall (0 : ℂ) 1)ᶜ] y)
      (𝓝[ball (0 : ℂ) 1] (((1 : ℝ) : ℂ) / y)) :=
    (continuousAt_const.div continuousAt_id hy0).continuousWithinAt.tendsto_nhdsWithin
      fun w hw => div_mem_ball_one one_pos hw
  have hmem : ((1 : ℝ) : ℂ) / y ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, hy, norm_one, div_one]
  have h2 := tendsto_diskPoisson (continuousOn_segData hf) (fun _ hy' => abs_segData_le hb hy') hmem
  have hval : segData f (((1 : ℝ) : ℂ) / y) = f (joukowski y) := by
    have e := ofReal_mul_conj_div (ρ := 1) hy hy0
    rw [Complex.ofReal_one, one_mul] at e
    rw [segData, Complex.ofReal_one, e]
  rw [hval] at h2
  exact h2.comp h1

/-- Lines 1467-1470: as `z → x ∈ [-1, 1]`, `G(ψ(z)) → f(x)` (`tendsto_comp_joukowskiInv`: every limit point `y` of
`ψ(z)` has `|y| = 1` and `φ(y) = x`). -/
theorem tendsto_segG {f : ℂ → ℝ} (hf : ContinuousOn f segment) {C : ℝ} (hb : ∀ x ∈ segment, |f x| ≤ C) {x : ℂ}
    (hx : x ∈ segment) : Tendsto (segG f) (𝓝[segmentᶜ] x) (𝓝 (f x)) :=
  tendsto_comp_joukowskiInv (G := fun w => diskPoisson (segData f) (((1 : ℝ) : ℂ) / w)) hx fun _ hy hφ =>
    hφ ▸ tendsto_outerPoisson_segData hf hb hy

/-- FILL: `[-1, 1]` has empty interior in `ℂ` (`x + iε/2 ∉ [-1, 1]`). -/
theorem interior_segment : interior segment = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hmem : x + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ segment := by
    refine interior_subset (hball ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have h1 := (mem_segment_iff.1 hmem).1
  have h2 := (mem_segment_iff.1 (interior_subset hx)).1
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, h2] at h1
  linarith

/-- FILL (line 1470): the boundary of `ℂ ∖ [-1, 1]` is `[-1, 1]`. -/
theorem frontier_segment_compl : frontier segmentᶜ = segment := by
  rw [frontier_compl, isClosed_segment.frontier_eq, interior_segment, sdiff_empty]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}

omit [MeasurableSpace Ω] in
/-- FILL: on `{τ_K < ∞}` the place `Z_{τ_K}` of the first visit is in the closed set `K`. -/
theorem stoppedValue_hittingAfter_mem (hcont : ∀ ω, Continuous fun t => Z t ω) {K : Set ℂ} (hK : IsClosed K)
    {ω : Ω} (hω : hittingAfter Z K 0 ω < ⊤) : stoppedValue Z (hittingAfter Z K 0) ω ∈ K := by
  have he := hittingAfter_eq_pathHit hcont hK ω
  show Z (WithTop.untopA (hittingAfter Z K 0 ω)) ω ∈ K
  have hne : (hittingAfter Z K 0 ω : ℝ≥0∞) ≠ ⊤ := ne_of_lt hω
  rw [untopA_eq_toNNReal hne, he, ← hitPos_eq (hcont ω)]
  exact hitPos_mem hK (hcont ω) (he ▸ hω)

/-- Lines 1470-1471: by Lemma `l.harmonic-exit` on `ℂ ∖ [-1, 1]` (Brownian motion hits `[-1, 1]` almost surely,
`measure_hit_segment_eq_one`), `E_z f(Z_{τ_{[-1,1]}}) = G(ψ(z))` for `z ∉ [-1, 1]`. The boundary function is `f` on
`[-1, 1]` (FILL: extended by `0`, a bounded Borel function on `ℂ`; only the values on `[-1, 1]` enter). -/
theorem setIntegral_segment_eq [IsProbabilityMeasure P] (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) (hz : z ∉ segment) {f : ℂ → ℝ} (hf : ContinuousOn f segment) {C : ℝ}
    (hb : ∀ x ∈ segment, |f x| ≤ C) :
    ∫ ω in {ω | hittingAfter Z segment 0 ω < ⊤}, f (stoppedValue Z (hittingAfter Z segment 0) ω) ∂P = segG f z := by
  classical
  set F := segment.piecewise f 0 with hFdef
  have hFm : Measurable F := hf.measurable_piecewise continuousOn_const isClosed_segment.measurableSet
  have hfr := frontier_segment_compl
  have hfin : P {ω | hittingAfter Z (frontier segmentᶜ) 0 ω < ⊤} = 1 := by
    rw [hfr]
    exact measure_hit_segment_eq_one hZ hm hcont
  have h := harmonic_exit isOpen_segment_compl hz hZ hm hcont hfin finite_empty (empty_subset _) (f := F)
    (hFm.comp measurable_subtype_coe)
    ⟨C, fun y hy => by
      rw [hfr] at hy
      rw [hFdef, Set.piecewise_eq_of_mem _ _ _ hy]
      exact hb y hy⟩
    (isMVHarmonicOn_segG hf hb) ⟨C, fun w hw => abs_segG_le hf hb hw⟩
    (fun y hy => by
      have hy' : y ∈ segment := hfr ▸ hy.1
      rw [hFdef, Set.piecewise_eq_of_mem _ _ _ hy']
      exact tendsto_segG hf hb hy')
  rw [hfr] at h
  rw [h]
  refine setIntegral_congr_fun (measurableSet_hittingAfter_lt_top hm hcont isClosed_segment) fun ω hω => ?_
  exact (Set.piecewise_eq_of_mem _ _ _ (stoppedValue_hittingAfter_mem hcont isClosed_segment hω)).symm

/-- FILL: the Poisson integral and the circle average only see the values on the unit circle. -/
theorem diskPoisson_congr {g g' : ℂ → ℝ} (h : ∀ y ∈ sphere (0 : ℂ) 1, g y = g' y) : diskPoisson g = diskPoisson g' := by
  have e : sphereData g = sphereData g' := funext fun y => h _ (planarEquiv_symm_mem_sphere y)
  funext z
  simp only [diskPoisson, e]

theorem circleAverage_congr_one {g g' : ℂ → ℝ} (h : ∀ y ∈ sphere (0 : ℂ) 1, g y = g' y) :
    Real.circleAverage g 0 1 = Real.circleAverage g' 0 1 := by
  unfold Real.circleAverage
  congr 1
  exact intervalIntegral.integral_congr fun θ _ => h _ (circleMap_mem_sphere 0 zero_le_one θ)

theorem norm_le_one_of_mem_segment {z : ℂ} (h : z ∈ segment) : ‖z‖ ≤ 1 := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.2 ht

/-- Line 1472: `u(0)` is the average of `y ↦ f(φ(ȳ))` over the unit circle (`diskPoisson_zero`, through the Borel
extension of `f` by `0`, which has the same values on the circle). -/
theorem diskPoisson_segData_zero {f : ℂ → ℝ} (hf : ContinuousOn f segment) :
    diskPoisson (segData f) 0 = Real.circleAverage (segData f) 0 1 := by
  classical
  set F := segment.piecewise f 0
  have hFm : Measurable F := hf.measurable_piecewise continuousOn_const isClosed_segment.measurableSet
  have hj : Measurable fun y : ℂ => joukowski ((starRingEnd ℂ) y) :=
    ((measurable_id.add measurable_inv).div_const 2).comp Complex.continuous_conj.measurable
  have heq : ∀ y ∈ sphere (0 : ℂ) 1, segData f y = segData F y := fun y hy => by
    have hmem : joukowski ((starRingEnd ℂ) y) ∈ segment := by
      rw [joukowski_conj_of_mem_sphere hy]
      exact mem_segment_iff.2 ⟨Complex.ofReal_im _, by
        rw [Complex.ofReal_re]
        exact (Complex.abs_re_le_norm y).trans (mem_sphere_zero_iff_norm.1 hy).le⟩
    simp only [segData, F, Set.piecewise_eq_of_mem _ _ _ hmem]
  rw [diskPoisson_congr heq, circleAverage_congr_one heq]
  exact diskPoisson_zero (hFm.comp hj)

/-- Lines 1471-1474: `G(ψ(z)) = u(1/ψ(z)) → u(0)` as `|z| → ∞` (`|1/ψ(z)| ≤ 1/|z|`, `norm_le_norm_joukowskiInv`; `u`
continuous at `0`), and `u(0)` is the average of `y ↦ f(φ(ȳ))` over the unit circle (`diskPoisson_segData_zero`). -/
theorem exists_abs_segG_sub_lt {f : ℂ → ℝ} (hf : ContinuousOn f segment) {C : ℝ} (hb : ∀ x ∈ segment, |f x| ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 1 < M ∧ ∀ z : ℂ, M ≤ ‖z‖ → |segG f z - Real.circleAverage (segData f) 0 1| < ε := by
  have hc := continuousAt_diskPoisson_zero (continuousOn_segData hf) (fun _ hy => abs_segData_le hb hy)
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hc ε hε
  have hδ' := one_div_pos.2 hδ
  refine ⟨2 + 1 / δ, by linarith, fun z hz => ?_⟩
  have hzS : z ∉ segment := fun h => by linarith [norm_le_one_of_mem_segment h]
  have hψ := norm_le_norm_joukowskiInv hzS
  have hψpos : 0 < ‖joukowskiInv z‖ := by linarith
  rw [← diskPoisson_segData_zero hf, segG, ← Real.dist_eq]
  refine hδε ?_
  rw [dist_zero_right, norm_div, Complex.norm_real, norm_one, div_lt_iff₀ hψpos]
  have h1 : 1 / δ < ‖z‖ := by linarith
  rw [div_lt_iff₀ hδ] at h1
  nlinarith

end LaplacianGrowth.Continuum.ExercisesBrownianInfinity
