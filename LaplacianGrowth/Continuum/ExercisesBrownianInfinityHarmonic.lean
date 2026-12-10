import LaplacianGrowth.Continuum.ExercisesBrownianInfinityExit
import LaplacianGrowth.Continuum.SuperharmonicPotential

/-!
# `h(z) = E_z[f(Z_{τ_K})]` is harmonic off `K`

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.harmonic-measure-infinity`, lines 1412-1416: "For every
closed disk `𝔹̄(w, r) ⊂ ℝ² ∖ K`, by the strong Markov property at the first visit to `∂𝔹(w, r)` and rotational
invariance we have `h(w) = avg_r h(w)`. Integrating in the radius with (eq:mixtureofspheres) gives
`h(w) = Avg_r h(w)`, so `h` is harmonic on `ℝ² ∖ K`."

* `exitFun_eq_circleAverage`: the strong Markov property at the first time `σ` the path is at distance `r` from `w`
  (`ExercisesBrownianInfinity.integral_exitVal_strongMarkov`; the path is in the open disk before `σ`, so it does not
  meet `K` before `σ`), and rotational invariance (the library's `integral_circlePos_eq_circleAverage`: the place
  `Z_σ - w` is uniform on the circle of radius `r`);
* `isMVHarmonicOn_exitFun`: integrating in the radius, the library's form of (eq:mixtureofspheres)
  (`SuperharmonicPotential.ballAvg_eq_of_sphereAvg_eq_of_integrableOn`), on `ℝ²` through `Planar.planarEquiv`.
-/

open MeasureTheory Filter Topology ProbabilityTheory Metric Set
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.ExercisesBrownianInfinity

open LaplacianGrowth.Continuum.Brownian

/-- Solution lines 1412-1414: for a closed disk `𝔹̄(w, r) ⊂ ℝ² ∖ K`, `r > 0`, by the strong Markov property at the
first visit to `∂𝔹(w, r)` and rotational invariance, `h(w)` is the average of `h` over the circle `∂𝔹(w, r)`. -/
theorem exitFun_eq_circleAverage {K : Set ℂ} (hK : IsClosed K) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) {w : ℂ} {r : ℝ} (hr : 0 < r) (hsub : closedBall w r ⊆ Kᶜ) :
    exitFun f K w = Real.circleAverage (exitFun f K) w r := by
  obtain ⟨Ω, mΩ, P, Z, hP, hZ, hm, hcont⟩ := BrownianBridge.exists_isPlanarBrownian w
  have hτ0 := isStoppingTime_add_circleTime (fun t => (hm t).stronglyMeasurable) hcont
    (isStoppingTime_const (Filtration.natural Z fun t => (hm t).stronglyMeasurable) 0) (ρ := fun _ => r)
    measurable_const
  have hτ : IsStoppingTime (Filtration.natural Z fun t => (hm t).stronglyMeasurable)
      (fun ω => circleTime r (fun u => Z u ω)) := by
    convert hτ0 using 1
    funext ω
    show _ = ((0 : ℝ≥0) : ℝ≥0∞) + circleTime r (fun u => Z (ENNReal.toNNReal ((0 : ℝ≥0) : ℝ≥0∞) + u) ω)
    rw [ENNReal.toNNReal_coe, ENNReal.coe_zero]
    simp only [zero_add]
  have hc' : ∀ ω, Continuous fun t => Z t ω - Z 0 ω := fun ω => (hcont ω).sub continuous_const
  have eT : ∀ ω, circleTime r (fun t => Z t ω - Z 0 ω) = circleTime r (fun t => Z t ω) := fun ω => by
    rw [← circleTime_add (-Z 0 ω) r (fun t => Z t ω)]
    congr 1
    funext t
    ring
  have hfin : ∀ᵐ ω ∂P, circleTime r (fun u => Z u ω) < ⊤ := by
    filter_upwards [ae_circleTime_sub_start_lt_top hZ hcont r] with ω hω
    rwa [eT] at hω
  have hbefore : ∀ᵐ ω ∂P, circleTime r (fun u => Z u ω) ≤ pathHit K (fun t => Z t ω) := by
    filter_upwards [hZ.ae_eval_zero] with ω hω
    by_cases htop : pathHit K (fun t => Z t ω) = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq hK (hcont ω) htop
      rw [e]
      refine circleTime_le_of_le_norm (hcont ω) ?_
      rw [hω]
      by_contra hlt
      push Not at hlt
      exact hsub (mem_closedBall.2 (by rw [dist_eq_norm]; exact hlt.le)) ht
  have key := integral_exitVal_strongMarkov hZ hm hcont hτ hfin hK hf hC hbefore
  rw [integral_path_eq_brownianLaw hZ hm (measurable_exitVal hf K)] at key
  refine key.trans ?_
  have hpos : ∀ᵐ ω ∂P, Z (circleTime r (fun u => Z u ω)).toNNReal ω =
      w + circlePos r (fun t => Z t ω - Z 0 ω) := by
    filter_upwards [hZ.ae_eval_zero] with ω hω
    rw [circlePos_eq (hc' ω), eT, hω]
    ring
  rw [integral_congr_ae (hpos.mono fun ω h => congrArg (exitFun f K) h)]
  have hX := measurable_sub_start hm
  have hg : Measurable fun u : ℂ => exitFun f K (w + u) := (measurable_exitFun hf K).comp (measurable_const_add w)
  have e2 := integral_map (μ := P) hX.aemeasurable
    ((hg.comp (measurable_circlePos_right r)).aestronglyMeasurable)
  refine e2.symm.trans ?_
  exact (integral_circlePos_eq_circleAverage hZ hm hcont hr hg).trans (circleAverage_add_left _ _ _)

/-- FILL: a bounded measurable function on `ℝ²` is integrable on every ball. -/
theorem integrableOn_ball_of_abs_le {u : EucSpace 2 → ℝ} (hu : Measurable u) {C : ℝ} (hb : ∀ x, |u x| ≤ C)
    (y : EucSpace 2) (r : ℝ) : IntegrableOn u (ball y r) :=
  Measure.integrableOn_of_bounded (M := C) measure_ball_lt_top.ne hu.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

/-- Solution lines 1414-1416: integrating the circle averages of `exitFun_eq_circleAverage` in the radius with
(eq:mixtureofspheres) gives the mean value property over balls, so `h` is harmonic on `ℝ² ∖ K`. The mixture of spheres
is the library's `SuperharmonicPotential.ballAvg_eq_of_sphereAvg_eq_of_integrableOn` on `ℝ²` (FILL: from `ℂ` to `ℝ²`
through `Planar.planarEquiv`; `h` is bounded and measurable, so it is integrable on balls). -/
theorem isMVHarmonicOn_exitFun {K : Set ℂ} (hK : IsClosed K) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) : IsMVHarmonicOn Kᶜ (exitFun f K) := by
  set e := Planar.planarEquiv
  rw [← Planar.isMVHarmonicOn_planarEquiv_image_iff]
  rintro x ⟨z0, hz0, rfl⟩
  have hV : IsOpen (e '' Kᶜ) := e.toHomeomorph.isOpenMap _ hK.isOpen_compl
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hV _ (mem_image_of_mem _ hz0)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hmeas : Measurable (exitFun f K ∘ e.symm) := (measurable_exitFun hf K).comp e.symm.continuous.measurable
  have hb : ∀ x, |(exitFun f K ∘ e.symm) x| ≤ C := fun x => abs_exitFun_le hC hC0 K _
  refine ⟨ball (e z0) R, ball_mem_nhds _ hR, integrableOn_ball_of_abs_le hmeas hb _ _, fun y r hr hyr => ?_⟩
  symm
  refine SuperharmonicPotential.ballAvg_eq_of_sphereAvg_eq_of_integrableOn (by norm_num) hr
    (integrableOn_ball_of_abs_le hmeas hb _ _) fun ρ hρ => ?_
  have hy : e (e.symm y) = y := e.apply_symm_apply y
  have hsub : closedBall (e.symm y) ρ ⊆ Kᶜ := by
    intro v hv
    have hd : dist (e v) y ≤ ρ := by
      rw [← hy, e.dist_map]
      exact hv
    obtain ⟨v', hv', hvv⟩ := hball (hyr (closedBall_subset_ball hρ.2 hd))
    rw [e.injective hvv] at hv'
    exact hv'
  rw [← hy, sphereAvg_planarEquiv_eq_circleAverage (measurable_exitFun hf K)]
  show _ = exitFun f K (e.symm (e (e.symm y)))
  rw [e.symm_apply_apply]
  exact (exitFun_eq_circleAverage hK hf hC hρ.1 hsub).symm

end LaplacianGrowth.Continuum.ExercisesBrownianInfinity
