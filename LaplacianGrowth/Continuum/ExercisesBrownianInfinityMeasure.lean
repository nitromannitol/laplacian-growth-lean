import LaplacianGrowth.Continuum.ExercisesBrownianInfinityLimit

/-!
# Harmonic measure from infinity

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.harmonic-measure-infinity`, lines 1433-1437: "Hence
`h(z)` converges to this average, which by Fubini's theorem is `∫ f dν`, where `ν(A)` is the average over `w ∈ ∂D` of
`P_w{Z_{τ_K} ∈ A}`, and `ν` is a probability measure on `K` since `τ_K < ∞` almost surely."

`ν` is the image of `(uniform angle θ on [0, 2π]) × (law of the path)` under the place of the first visit to `K` of the
path from the point `w_θ = ρ · \overline{e^{iθ}}` of `∂D` (the parametrization of `∂D` in `circleData`). Its mass is
`1` as the image of a probability measure; it is carried by `K` since `τ_K < ∞` almost surely
(`harmonicMeasureInfty_compl`).

* `ae_hit_of_prob_eq_one`: FILL, `τ_K < ∞` almost surely for one planar Brownian motion from `y` is a statement on the
  law of the path;
* `integral_harmonicMeasureInfty` (Fubini): `∫ F dν` is the average over the unit circle of `y ↦ h(ρ ȳ)`, the limit of
  `exists_abs_exitFun_sub_lt`.
-/

open MeasureTheory Filter Topology ProbabilityTheory Metric Set
open scoped NNReal ENNReal Real

namespace LaplacianGrowth.Continuum.ExercisesBrownianInfinity

open LaplacianGrowth.Continuum.Brownian

/-- FILL: the place of the first visit of a continuous path to a closed set, when it exists, is in the set. -/
theorem hitPos_mem {K : Set ℂ} (hK : IsClosed K) {w : ℝ≥0 → ℂ} (hw : Continuous w) (h : pathHit K w < ⊤) :
    hitPos K w ∈ K := by
  obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq hK hw h.ne
  rw [hitPos_eq hw, e, ENNReal.toNNReal_coe]
  exact ht

/-- FILL: if `P_y{τ_K < ∞} = 1` for one planar Brownian motion from `y`, then the path `y + w` under `brownianLaw`
visits `K`, and at a place of `K`, almost surely. -/
theorem ae_hit_of_prob_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℂ} {y : ℂ} (hZ : IsPlanarBrownian P Z y) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {K : Set ℂ} (hK : IsClosed K)
    (h1 : P {ω | hittingAfter Z K 0 ω < ⊤} = 1) :
    ∀ᵐ w ∂brownianLaw, pathHit K (fun t => y + w t) < ⊤ ∧ hitPos K (fun t => y + w t) ∈ K := by
  have hS : MeasurableSet {w : ℝ≥0 → ℂ | pathHit K (fun t => y + w t) < ⊤ ∧ hitPos K (fun t => y + w t) ∈ K} :=
    ((measurableSet_pathHit_lt_top K).inter (hK.measurableSet.preimage (measurable_hitPos K))).preimage
      (measurable_add_path y)
  rw [← map_sub_start_eq_brownianLaw hZ hm, ae_map_iff (measurable_sub_start hm).aemeasurable hS]
  have hae : ∀ᵐ ω ∂P, ω ∈ {ω | hittingAfter Z K 0 ω < ⊤} :=
    (mem_ae_iff_prob_eq_one (measurableSet_hittingAfter_lt_top hm hcont hK)).2 h1
  filter_upwards [hae, hZ.ae_eval_zero] with ω hω h0
  have e : (fun t => y + (Z t ω - Z 0 ω)) = fun t => Z t ω := by
    funext t
    rw [h0]
    ring
  have hlt : pathHit K (fun t => Z t ω) < ⊤ := by
    rw [← hittingAfter_eq_pathHit hcont hK ω]
    exact hω
  show pathHit K (fun t => y + (Z t ω - Z 0 ω)) < ⊤ ∧ hitPos K (fun t => y + (Z t ω - Z 0 ω)) ∈ K
  rw [e]
  exact ⟨hlt, hitPos_mem hK (hcont ω) hlt⟩

/-- The point `w_θ = ρ · \overline{e^{iθ}}` of `∂D` (the parametrization of `∂D` in `circleData`). -/
noncomputable def startPt (ρ θ : ℝ) : ℂ := ρ * (starRingEnd ℂ) (circleMap 0 1 θ)

theorem continuous_startPt (ρ : ℝ) : Continuous (startPt ρ) := by
  unfold startPt
  fun_prop

theorem startPt_mem_sphere {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) : startPt ρ θ ∈ sphere (0 : ℂ) ρ := by
  rw [mem_sphere_zero_iff_norm, startPt, norm_ofReal_mul_conj hρ]
  simp

/-- Line 1436, "`Z_{τ_K}`" for the motion from `w_θ`: the place of the first visit to `K` of the path `w_θ + w`, as
a function of the angle and the path. -/
noncomputable def hitMap (K : Set ℂ) (ρ : ℝ) (p : ℝ × (ℝ≥0 → ℂ)) : ℂ :=
  hitPos K (fun t => startPt ρ p.1 + p.2 t)

theorem measurable_hitMap (K : Set ℂ) (ρ : ℝ) : Measurable (hitMap K ρ) :=
  (measurable_hitPos K).comp
    (measurable_add_path_prod.comp (((continuous_startPt ρ).measurable.comp measurable_fst).prodMk measurable_snd))

/-- The uniform law of the angle on `(0, 2π]`. -/
noncomputable def angleMeasure : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))

instance : IsProbabilityMeasure angleMeasure := by
  constructor
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [angleMeasure, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
    sub_zero, smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top]

/-- Solution lines 1435-1436: `ν(A)` is the average over `w ∈ ∂D` of `P_w{Z_{τ_K} ∈ A}`; the image of
`angleMeasure × brownianLaw` under the place of the first visit `hitMap`. -/
noncomputable def harmonicMeasureInfty (K : Set ℂ) (ρ : ℝ) : Measure ℂ :=
  (angleMeasure.prod brownianLaw).map (hitMap K ρ)

/-- Line 1437, "`ν` is a probability measure": its mass is the average of `P_w(Ω) = 1`. -/
theorem isProbabilityMeasure_harmonicMeasureInfty (K : Set ℂ) (ρ : ℝ) :
    IsProbabilityMeasure (harmonicMeasureInfty K ρ) :=
  Measure.isProbabilityMeasure_map (measurable_hitMap K ρ).aemeasurable

/-- Line 1437, "`ν` is a probability measure on `K` since `τ_K < ∞` almost surely": for every `w ∈ ∂D`, the motion
from `w` visits `K` almost surely, at a place of `K` (`ae_hit_of_prob_eq_one`, by `hitPos_mem`), so
`P_w{Z_{τ_K} ∉ K} = 0`, and `ν(Kᶜ)`, the average of these, is `0`. -/
theorem harmonicMeasureInfty_compl {K : Set ℂ} (hK : IsClosed K) {ρ : ℝ}
    (hhit : ∀ θ : ℝ, ∀ᵐ w ∂brownianLaw, pathHit K (fun t => startPt ρ θ + w t) < ⊤ ∧
      hitPos K (fun t => startPt ρ θ + w t) ∈ K) :
    harmonicMeasureInfty K ρ Kᶜ = 0 := by
  have hs : MeasurableSet (hitMap K ρ ⁻¹' Kᶜ) := hK.isOpen_compl.measurableSet.preimage (measurable_hitMap K ρ)
  rw [harmonicMeasureInfty, Measure.map_apply (measurable_hitMap K ρ) hK.isOpen_compl.measurableSet]
  refine Measure.measure_prod_null_of_ae_null hs (Eventually.of_forall fun θ => ?_)
  exact ae_iff.1 ((hhit θ).mono fun w hw => hw.2)

/-- For each angle, the integral in the path is `h(w_θ) = E_{w_θ}[F(Z_{τ_K})]`, since `τ_K < ∞` almost surely. -/
theorem integral_hitMap_eq_exitFun {K : Set ℂ} {ρ : ℝ} (θ : ℝ)
    (hhit : ∀ᵐ w ∂brownianLaw, pathHit K (fun t => startPt ρ θ + w t) < ⊤) (F : ℂ → ℝ) :
    ∫ w, F (hitMap K ρ (θ, w)) ∂brownianLaw = exitFun F K (startPt ρ θ) := by
  refine integral_congr_ae ?_
  filter_upwards [hhit] with w hw
  simp only [hitMap, exitVal, if_pos hw]

/-- Solution lines 1433-1436, Fubini's theorem: `∫ F dν` is the average over `w ∈ ∂D` of `h(w) = E_w[F(Z_{τ_K})]`,
that is, the average over the unit circle of `y ↦ h(ρ ȳ)`. -/
theorem integral_harmonicMeasureInfty (K : Set ℂ) {ρ : ℝ}
    (hhit : ∀ θ : ℝ, ∀ᵐ w ∂brownianLaw, pathHit K (fun t => startPt ρ θ + w t) < ⊤) {F : ℂ → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ y, |F y| ≤ C) :
    ∫ y, F y ∂harmonicMeasureInfty K ρ = Real.circleAverage (circleData F K ρ) 0 1 := by
  have hm := measurable_hitMap K ρ
  rw [harmonicMeasureInfty, integral_map hm.aemeasurable hF.aestronglyMeasurable]
  have hint : Integrable (fun p => F (hitMap K ρ p)) (angleMeasure.prod brownianLaw) :=
    Integrable.of_bound (hF.comp hm).aestronglyMeasurable C
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC _)
  rw [integral_prod _ hint]
  simp only [integral_hitMap_eq_exitFun _ (hhit _) F]
  have h2 : (0 : ℝ) ≤ 2 * π := by positivity
  rw [angleMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal h2,
    ← intervalIntegral.integral_of_le h2, Real.circleAverage]
  rfl

end LaplacianGrowth.Continuum.ExercisesBrownianInfinity
