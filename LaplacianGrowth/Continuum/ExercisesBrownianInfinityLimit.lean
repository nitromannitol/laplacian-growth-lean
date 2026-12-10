import LaplacianGrowth.Continuum.ExercisesBrownianInfinityHarmonic
import LaplacianGrowth.Continuum.ExercisesBrownianInfinityPoisson

/-!
# The limit of `h(z) = E_z[f(Z_{τ_K})]` as `|z| → ∞`

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.harmonic-measure-infinity`, lines 1416-1438. `D` is the
closed disk `𝔹̄(0, ρ)` whose interior contains `K`.

* `exitFun_eq_setIntegral_sphere` (lines 1417-1422): for `z ∉ D`, `h(z) = E_z[h(Z_{τ_{∂D}})]`, by the strong Markov
  property at the first hitting time of `∂D` (the path meets `∂D` before `K`);
* `circleData`, `isMVHarmonicOn_outerPoisson`, `tendsto_outerPoisson` (lines 1423-1429): the affine change of variables
  `y ↦ ρ y` takes the interior of `D` to `𝔹(0, 1)`; `u` is the Poisson integral of `y ↦ h(ρ ȳ)`, and `z ↦ u(ρ/z)` is
  bounded and harmonic on `ℂ ∖ D` (Lemma `l.harmonic-holomorphic-composition`) and tends to `h(y)` as `z → y ∈ ∂D`;
* `exitFun_eq_outerPoisson` (lines 1429-1431): Lemma `l.harmonic-exit` gives `E_z[h(Z_{τ_{∂D}})] = u(ρ/z)`;
* `exists_abs_exitFun_sub_lt` (lines 1431-1433): `u(ρ/z) → u(0)` as `|z| → ∞`, and `u(0)` is the average over the unit
  circle of `y ↦ h(ρ ȳ)`, which is the average of `h` over `∂D`.
-/

open MeasureTheory Filter Topology ProbabilityTheory Metric Set
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.ExercisesBrownianInfinity

open LaplacianGrowth.Continuum.Brownian

/-- FILL (line 1418, "at the first hitting time of `∂D`"): a continuous path started outside the closed disk `𝔹̄(0, ρ)`
visits the circle `∂𝔹(0, ρ)` before it visits a closed set `K` inside the open disk (intermediate values of `|w|`). -/
theorem pathHit_sphere_le {K : Set ℂ} (hK : IsClosed K) {ρ : ℝ} (hKρ : K ⊆ ball 0 ρ) {w : ℝ≥0 → ℂ}
    (hw : Continuous w) (h0 : ρ < ‖w 0‖) : pathHit (sphere 0 ρ) w ≤ pathHit K w := by
  by_cases htop : pathHit K w = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq hK hw htop
  rw [e]
  have hlt : ‖w t‖ < ρ := mem_ball_zero_iff.1 (hKρ ht)
  obtain ⟨s, hs, hsρ⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t) hw.norm.continuousOn ⟨hlt.le, h0.le⟩
  refine (pathHit_le_of_mem isClosed_sphere hw (t := s) (mem_sphere_zero_iff_norm.2 hsρ)).trans ?_
  exact ENNReal.coe_le_coe.2 hs.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}

/-- Solution lines 1417-1422: for `z ∉ D = 𝔹̄(0, ρ)`, by the strong Markov property at the first hitting time of `∂D`,
`h(z) = E_z[h(Z_{τ_{∂D}})]` (`integral_exitVal_strongMarkov`; `τ_{∂D} < ∞` almost surely,
`ae_hittingAfter_sphere_lt_top`, and the path meets `∂D` before `K`, `pathHit_sphere_le`). -/
theorem exitFun_eq_setIntegral_sphere [IsProbabilityMeasure P] (hZ : IsPlanarBrownian P Z z)
    (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω) {K : Set ℂ} (hK : IsClosed K) {ρ : ℝ}
    (hρ : 0 < ρ) (hKρ : K ⊆ ball 0 ρ) (hz : ρ < ‖z‖) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) :
    exitFun f K z = ∫ ω in {ω | hittingAfter Z (sphere 0 ρ) 0 ω < ⊤},
      exitFun f K (stoppedValue Z (hittingAfter Z (sphere 0 ρ) 0) ω) ∂P := by
  have hτ := isStoppingTime_hittingAfter (fun t => (hm t).stronglyMeasurable) hcont
    (isClosed_sphere (x := (0 : ℂ)) (ε := ρ))
  have hfin := ae_hittingAfter_sphere_lt_top hZ hcont hρ
  have hbefore : ∀ᵐ ω ∂P, hittingAfter Z (sphere 0 ρ) 0 ω ≤ pathHit K (fun t => Z t ω) := by
    filter_upwards [hZ.ae_eval_zero] with ω hω
    rw [hittingAfter_eq_pathHit hcont isClosed_sphere ω]
    exact pathHit_sphere_le hK hKρ (hcont ω) (by rw [hω]; exact hz)
  have key := integral_exitVal_strongMarkov hZ hm hcont hτ hfin hK hf hC hbefore
  rw [integral_path_eq_brownianLaw hZ hm (measurable_exitVal hf K)] at key
  show ∫ w, exitVal f K (fun t => z + w t) ∂brownianLaw = _
  have hfin' : ∀ᵐ ω ∂P, ω ∈ {ω | hittingAfter Z (sphere 0 ρ) 0 ω < ⊤} := hfin
  rw [key, Measure.restrict_eq_self_of_ae_mem hfin']
  refine integral_congr_ae ?_
  filter_upwards [hfin] with ω hω
  show _ = exitFun f K (Z (WithTop.untopA (hittingAfter Z (sphere 0 ρ) 0 ω)) ω)
  rw [untopA_eq_toNNReal hω.ne]

/-- Solution line 1424: after the affine change of variables `y ↦ ρ y`, the data `y ↦ h(ρ ȳ)` on the unit circle
(with `h = exitFun f K`). Line 1423 (WLOG radius 1): carried as the parameter `ρ`, `D` centred at `0` by the choice
at 1416. Each later step is the printed one at radius `ρ`; `1/y = ȳ` is read as `ρ·conj(ρ/y) = y`. -/
noncomputable def circleData (f : ℂ → ℝ) (K : Set ℂ) (ρ : ℝ) (y : ℂ) : ℝ :=
  exitFun f K (ρ * (starRingEnd ℂ) y)

theorem norm_ofReal_mul_conj {ρ : ℝ} (hρ : 0 < ρ) {y : ℂ} (hy : y ∈ sphere (0 : ℂ) 1) :
    ‖(ρ : ℂ) * (starRingEnd ℂ) y‖ = ρ := by
  rw [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.1 hy, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hρ]

/-- FILL (line 1425, "the continuous function `y ↦ h(ȳ)` on `∂D`"): `h` is harmonic, hence continuous, off `K`, and
`∂D ⊂ ℂ ∖ K`. -/
theorem continuousOn_circleData {K : Set ℂ} (hK : IsClosed K) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) {ρ : ℝ} (hρ : 0 < ρ) (hKρ : K ⊆ ball 0 ρ) :
    ContinuousOn (circleData f K ρ) (sphere 0 1) := by
  have hh := continuousOn_of_isMVHarmonicOn hK.isOpen_compl (isMVHarmonicOn_exitFun hK hf hC)
  refine hh.comp (by fun_prop : Continuous fun y : ℂ => (ρ : ℂ) * (starRingEnd ℂ) y).continuousOn fun y hy => ?_
  intro hyK
  have := mem_ball_zero_iff.1 (hKρ hyK)
  rw [norm_ofReal_mul_conj hρ hy] at this
  exact lt_irrefl _ this

theorem abs_circleData_le {f : ℂ → ℝ} {C : ℝ} (hC : ∀ y, |f y| ≤ C) (K : Set ℂ) (ρ : ℝ) (y : ℂ) :
    |circleData f K ρ y| ≤ C :=
  abs_exitFun_le hC ((abs_nonneg _).trans (hC 0)) K _

theorem div_mem_ball_one {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ (closedBall (0 : ℂ) ρ)ᶜ) :
    (ρ : ℂ) / z ∈ ball (0 : ℂ) 1 := by
  have hz' : ρ < ‖z‖ := by simpa using hz
  rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
    div_lt_one (hρ.trans hz')]
  exact hz'

/-- Solution lines 1425-1427: by Theorem `t.poisson` and Lemma `l.harmonic-holomorphic-composition`
(`Planar.isMVHarmonicOn_comp`, `z ↦ ρ/z` is holomorphic off `0` and maps `ℂ ∖ D` into the unit disk), `z ↦ u(ρ/z)` is
harmonic on `ℂ ∖ D`. -/
theorem isMVHarmonicOn_outerPoisson {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) {C : ℝ}
    (hb : ∀ y ∈ sphere (0 : ℂ) 1, |g y| ≤ C) {ρ : ℝ} (hρ : 0 < ρ) :
    IsMVHarmonicOn (closedBall (0 : ℂ) ρ)ᶜ (fun z => diskPoisson g (ρ / z)) := by
  have hψ : DifferentiableOn ℂ (fun z : ℂ => (ρ : ℂ) / z) (closedBall (0 : ℂ) ρ)ᶜ := by
    refine (differentiableOn_const _).div differentiableOn_id fun z hz h0 => hz ?_
    rw [h0]
    exact mem_closedBall_self hρ.le
  exact Planar.isMVHarmonicOn_comp isClosed_closedBall.isOpen_compl isOpen_ball
    (isMVHarmonicOn_diskPoisson hg hb) hψ fun z hz => div_mem_ball_one hρ hz

theorem ofReal_mul_conj_div {ρ : ℝ} {y : ℂ} (hy : ‖y‖ = ρ) (hy0 : y ≠ 0) :
    (ρ : ℂ) * (starRingEnd ℂ) ((ρ : ℂ) / y) = y := by
  have hyc : (starRingEnd ℂ) y ≠ 0 := (map_ne_zero _).2 hy0
  rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', div_eq_iff hyc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hy]
  push_cast
  ring

/-- Solution lines 1428-1429: `u(ρ/z) → h(y)` as `z → y ∈ ∂D` within `ℂ ∖ D`, "since `1/y = ȳ`": `ρ/z → ρ/y` on the
unit circle, where `u` has the boundary value `h(ρ · \overline{ρ/y}) = h(y)` (Theorem `t.poisson`). -/
theorem tendsto_outerPoisson {K : Set ℂ} (hK : IsClosed K) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) {ρ : ℝ} (hρ : 0 < ρ) (hKρ : K ⊆ ball 0 ρ) {y : ℂ} (hy : y ∈ sphere (0 : ℂ) ρ) :
    Tendsto (fun z => diskPoisson (circleData f K ρ) (ρ / z)) (𝓝[(closedBall (0 : ℂ) ρ)ᶜ] y)
      (𝓝 (exitFun f K y)) := by
  have hyn : ‖y‖ = ρ := mem_sphere_zero_iff_norm.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hyn
    exact hρ.ne hyn
  have h1 : Tendsto (fun z : ℂ => (ρ : ℂ) / z) (𝓝[(closedBall (0 : ℂ) ρ)ᶜ] y) (𝓝[ball (0 : ℂ) 1] ((ρ : ℂ) / y)) :=
    (continuousAt_const.div continuousAt_id hy0).continuousWithinAt.tendsto_nhdsWithin
      fun z hz => div_mem_ball_one hρ hz
  have hmem : (ρ : ℂ) / y ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, hyn,
      div_self hρ.ne']
  have h2 := tendsto_diskPoisson (continuousOn_circleData hK hf hC hρ hKρ)
    (fun y' _ => abs_circleData_le hC K ρ y') hmem
  have hval : circleData f K ρ ((ρ : ℂ) / y) = exitFun f K y := by
    rw [circleData, ofReal_mul_conj_div hyn hy0]
  rw [hval] at h2
  exact h2.comp h1

theorem frontier_compl_closedBall {ρ : ℝ} (hρ : 0 < ρ) :
    frontier (closedBall (0 : ℂ) ρ)ᶜ = sphere 0 ρ := by
  rw [frontier_compl, frontier_closedBall (0 : ℂ) hρ.ne']

/-- Solution lines 1429-1431: since Brownian motion from `z ∉ D` hits `∂D` almost surely, by Lemma `l.harmonic-exit`
(`Brownian.harmonic_exit`) `E_z[h(Z_{τ_{∂D}})] = u(ρ/z)`; with `exitFun_eq_setIntegral_sphere`, `h(z) = u(ρ/z)`. -/
theorem exitFun_eq_outerPoisson {K : Set ℂ} (hK : IsClosed K) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) {ρ : ℝ} (hρ : 0 < ρ) (hKρ : K ⊆ ball 0 ρ) {z : ℂ} (hz : ρ < ‖z‖) :
    exitFun f K z = diskPoisson (circleData f K ρ) (ρ / z) := by
  obtain ⟨Ω, mΩ, P, Z, hP, hZ, hm, hcont⟩ := BrownianBridge.exists_isPlanarBrownian z
  have hfr := frontier_compl_closedBall hρ
  have hzD : z ∈ (closedBall (0 : ℂ) ρ)ᶜ := by simpa using hz
  have hSm := measurableSet_hittingAfter_lt_top hm hcont (isClosed_sphere (x := (0 : ℂ)) (ε := ρ))
  have hfin : P {ω | hittingAfter Z (frontier (closedBall (0 : ℂ) ρ)ᶜ) 0 ω < ⊤} = 1 := by
    rw [hfr]
    exact (mem_ae_iff_prob_eq_one hSm).1 (ae_hittingAfter_sphere_lt_top hZ hcont hρ)
  have hhm := measurable_exitFun hf K
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h := harmonic_exit isClosed_closedBall.isOpen_compl hzD hZ hm hcont hfin finite_empty (empty_subset _)
    (f := exitFun f K) (hhm.comp measurable_subtype_coe) ⟨C, fun y _ => abs_exitFun_le hC hC0 K y⟩
    (isMVHarmonicOn_outerPoisson (continuousOn_circleData hK hf hC hρ hKρ)
      (fun y' _ => abs_circleData_le hC K ρ y') hρ)
    ⟨C, fun w hw => abs_diskPoisson_le (continuousOn_circleData hK hf hC hρ hKρ)
      (fun y' _ => abs_circleData_le hC K ρ y') (div_mem_ball_one hρ hw)⟩
    (fun y hy => tendsto_outerPoisson hK hf hC hρ hKρ (hfr ▸ hy.1))
  rw [hfr] at h
  rw [h]
  exact exitFun_eq_setIntegral_sphere hZ hm hcont hK hρ hKρ hz hf hC

/-- Solution lines 1431-1433: `h(z) = u(ρ/z) → u(0)` as `|z| → ∞` (`u` is continuous at `0`, and `|ρ/z| = ρ/|z|`),
and `u(0)` is the average over the unit circle of `y ↦ h(ρ ȳ)` (`diskPoisson_zero`). -/
theorem exists_abs_exitFun_sub_lt {K : Set ℂ} (hK : IsClosed K) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) {ρ : ℝ} (hρ : 0 < ρ) (hKρ : K ⊆ ball 0 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ → |exitFun f K z - Real.circleAverage (circleData f K ρ) 0 1| < ε := by
  have hc := continuousAt_diskPoisson_zero (continuousOn_circleData hK hf hC hρ hKρ)
    (fun y' _ => abs_circleData_le hC K ρ y')
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hc ε hε
  have hgm : Measurable (circleData f K ρ) :=
    (measurable_exitFun hf K).comp (by fun_prop : Continuous fun y : ℂ => (ρ : ℂ) * (starRingEnd ℂ) y).measurable
  refine ⟨ρ + ρ / δ + 1, fun z hz => ?_⟩
  have hρz : ρ < ‖z‖ := by
    have : 0 < ρ / δ := div_pos hρ hδ
    linarith
  have hzpos : 0 < ‖z‖ := hρ.trans hρz
  rw [exitFun_eq_outerPoisson hK hf hC hρ hKρ hρz, ← diskPoisson_zero hgm, ← Real.dist_eq]
  refine hδε ?_
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_iff₀ hzpos]
  have h1 : ρ / δ < ‖z‖ := by linarith
  rwa [div_lt_iff₀ hδ, mul_comm] at h1

end LaplacianGrowth.Continuum.ExercisesBrownianInfinity
