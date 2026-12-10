import LaplacianGrowth.Continuum.Brownian.ExitPosition
import LaplacianGrowth.Continuum.Brownian.Invariance
import LaplacianGrowth.Continuum.Brownian.Recurrence
import LaplacianGrowth.Continuum.Brownian.StrongMarkovFinite
import LaplacianGrowth.Continuum.Planar
import LaplacianGrowth.Continuum.SphereMeasureSmoothing
import LaplacianGrowth.Continuum.AllBalls
import LaplacianGrowth.Continuum.ArcsinePotential
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# The proof of `l.harmonic-exit`: one circle

The proof of the lemma `l.harmonic-exit` of the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex`, lines 1473-1478) says: "By the strong Markov property at `T_k` and rotation
invariance, `Z_{T_{k+1}}` is uniformly distributed on that circle given the path up to time `T_k` (a
rotation-invariant probability measure on a circle is uniform, by Exercise `x.rotation-invariant-sphere-measure`), so
by the mean value property of `h` we have `E_z h(Z_{T_{k+1}}) = E_z h(Z_{T_k})`."

This file has that sentence for one stopping time `τ` in the place of `T_k` and a radius `ρ(Z_τ)`. `Z` is a planar
Brownian motion from `z` with measurable values and continuous paths, and `μ₀` is the law of the centred path
`Z_· - Z_0`, written `P.map fun ω t => Z t ω - Z 0 ω`.

* `ae_circleTime_sub_start_lt_top` (FILL, for "uniformly distributed on that circle", lines 1474-1475): the centred
  path reaches every circle about the origin almost surely, so the law of the place `circlePos r` is carried by the
  circle (used in `integral_circlePos_eq_circleAverage` only).
* `integral_circlePos_eq_circleAverage` (lines 1474-1477): under `μ₀` the place at which the path reaches the circle of
  radius `r` is uniformly distributed: its law is a probability measure on the circle, invariant under rotations
  ("rotation invariance", line 1474), hence uniform by the exercise
  (`SphereMeasureSmoothing.integral_eq_circleAverage_of_rotationInvariant`).
* `circleAverage_eq_of_isMVHarmonicOn` (lines 1477-1478, "the mean value property of `h`"): the average over a circle
  of a harmonic function is its value at the centre, by Lemma `l.allballsmeanvalue` (the mean value property for
  spheres, `AllBalls.sphereAvg_eq_of_isMVHarmonicOn`) read in `ℂ = ℝ²` (FILL: `planarEquiv_symm_add_smul`,
  `sphereAvg_planarEquiv_eq_circleAverage`).
* `integral_step_eq_integral_circleAverage` (lines 1473-1477): the strong Markov property at `τ` and the uniform law.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}

/-! ### The path leaves every disk -/

/-- FILL (measurability): the centred path `Z_· - Z_0` is a measurable function of `ω`, for the product σ-algebra on
the space of paths. -/
theorem measurable_sub_start (hm : ∀ t, Measurable (Z t)) : Measurable fun ω (t : ℝ≥0) => Z t ω - Z 0 ω :=
  measurable_pi_lambda _ fun t => (hm t).sub (hm 0)

/-- FILL (measurability): for a fixed radius, `circlePos r` is a measurable function of the path. -/
theorem measurable_circlePos_right (r : ℝ) : Measurable fun w : ℝ≥0 → ℂ => circlePos r w := by
  have hp : Measurable fun w : ℝ≥0 → ℂ => ((r, w) : ℝ × (ℝ≥0 → ℂ)) := measurable_const.prodMk measurable_id
  exact Measurable.comp (g := fun p : ℝ × (ℝ≥0 → ℂ) => circlePos p.1 p.2) (f := fun w : ℝ≥0 → ℂ => (r, w))
    measurable_circlePos hp

/-- FILL (book lines 1474-1475 of the chapter on continuous potential theory, pin 65beea4: the law of the place at
which `Z` reaches the circle is "a probability measure on a circle", lines 1475-1476): the centred path `Z_· - Z_0`
of a planar Brownian motion with continuous paths reaches the circle of radius `r` about the origin almost surely. For `r > 0` this is
`IsPlanarBrownian.ae_exists_norm_sub_eq` (planar Brownian motion hits every circle almost surely, lines 1443-1444); for
`r ≤ 0` the time is `0`. -/
theorem ae_circleTime_sub_start_lt_top (hZ : IsPlanarBrownian P Z z) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (r : ℝ) : ∀ᵐ ω ∂P, circleTime r (fun t => Z t ω - Z 0 ω) < ⊤ := by
  have hc : ∀ ω, Continuous fun t : ℝ≥0 => Z t ω - Z 0 ω := fun ω => (hcont ω).sub continuous_const
  rcases le_or_gt r 0 with hr | hr
  · refine Eventually.of_forall fun ω => ?_
    refine (circleTime_le_of_le_norm (hc ω) (s := 0) ?_).trans_lt ENNReal.coe_lt_top
    show r ≤ ‖(Z 0 ω - Z 0 ω) - (Z 0 ω - Z 0 ω)‖
    rw [sub_self, norm_zero]
    exact hr
  · filter_upwards [hZ.sub_start.ae_exists_norm_sub_eq 0 hr] with ω hω
    obtain ⟨t, ht⟩ := hω
    have ht' : ‖Z t ω - Z 0 ω - 0‖ = r := ht
    rw [sub_zero] at ht'
    refine (circleTime_le_of_le_norm (hc ω) (s := t) ?_).trans_lt ENNReal.coe_lt_top
    show r ≤ ‖(Z t ω - Z 0 ω) - (Z 0 ω - Z 0 ω)‖
    rw [sub_self, sub_zero]
    exact ht'.ge

/-! ### The place on the circle is uniformly distributed -/

/-- Book lines 1475-1477 of the chapter on continuous potential theory, pin 65beea4 ("a rotation-invariant probability
measure on a circle is uniform, by Exercise `x.rotation-invariant-sphere-measure`"), for the place `circlePos r` at
which a path reaches the circle of radius `r > 0`: if a probability measure `μ₀` on the space of paths is invariant
under `w ↦ c w` for every `c` with `|c| = 1`, and `|circlePos r w| = r` for `μ₀`-almost every `w`, then the law of
`circlePos r` under `μ₀` integrates a Borel function `g` to its average over the circle. The law of `circlePos r` is a
probability measure on the circle, invariant under rotations because `circlePos r (c w) = c circlePos r w`
(`circlePos_mul`); the exercise is `SphereMeasureSmoothing.integral_eq_circleAverage_of_rotationInvariant`. -/
theorem integral_circlePos_of_rotationInvariant (μ₀ : Measure (ℝ≥0 → ℂ)) [IsProbabilityMeasure μ₀] {r : ℝ}
    (hr : 0 < r) (hnorm : ∀ᵐ w ∂μ₀, ‖circlePos r w‖ = r)
    (hrot : ∀ c : ℂ, ‖c‖ = 1 → μ₀.map (fun (w : ℝ≥0 → ℂ) (t : ℝ≥0) => c * w t) = μ₀) {g : ℂ → ℝ}
    (hg : Measurable g) : ∫ w, g (circlePos r w) ∂μ₀ = Real.circleAverage g 0 r := by
  have hpos := measurable_circlePos_right r
  haveI : IsProbabilityMeasure (μ₀.map fun w : ℝ≥0 → ℂ => circlePos r w) :=
    Measure.isProbabilityMeasure_map hpos.aemeasurable
  have hmem : ∀ᵐ u ∂(μ₀.map fun w : ℝ≥0 → ℂ => circlePos r w), u ∈ Metric.sphere (0 : ℂ) r := by
    refine (ae_map_iff hpos.aemeasurable Metric.isClosed_sphere.measurableSet).2 ?_
    filter_upwards [hnorm] with w hw
    exact mem_sphere_zero_iff_norm.2 hw
  have hsph : (μ₀.map fun w : ℝ≥0 → ℂ => circlePos r w) (Metric.sphere 0 r) = 1 :=
    (mem_ae_iff_prob_eq_one Metric.isClosed_sphere.measurableSet).1 hmem
  have hinv : ∀ c : ℂ, ‖c‖ = 1 →
      (μ₀.map fun w : ℝ≥0 → ℂ => circlePos r w).map (fun u => c * u) = μ₀.map fun w : ℝ≥0 → ℂ => circlePos r w := by
    intro c hc
    have hmul : Measurable fun (w : ℝ≥0 → ℂ) (t : ℝ≥0) => c * w t :=
      measurable_pi_lambda _ fun t => (measurable_const_mul c).comp (measurable_pi_apply t)
    have hfun : ((fun u : ℂ => c * u) ∘ fun w : ℝ≥0 → ℂ => circlePos r w) =
        (fun w : ℝ≥0 → ℂ => circlePos r w) ∘ fun (w : ℝ≥0 → ℂ) (t : ℝ≥0) => c * w t :=
      funext fun w => (circlePos_mul hc r w).symm
    rw [Measure.map_map (measurable_const_mul c) hpos, hfun, ← Measure.map_map hpos hmul, hrot c hc]
  rw [← SphereMeasureSmoothing.integral_eq_circleAverage_of_rotationInvariant _ hr hsph hinv hg]
  exact (integral_map hpos.aemeasurable hg.aestronglyMeasurable).symm

/-- Book lines 1474-1477 of the chapter on continuous potential theory, pin 65beea4: "By ... rotation invariance,
`Z_{T_{k+1}}` is uniformly distributed on that circle ... (a rotation-invariant probability measure on a circle is
uniform, by Exercise `x.rotation-invariant-sphere-measure`)", for the path from the origin: under the law `μ₀` of the
centred path `Z_· - Z_0` of a planar Brownian motion, the place at which the path reaches the circle of radius `r > 0`
integrates a Borel function `g` to the average of `g` over that circle. Rotation invariance of `μ₀` is
`IsPlanarBrownian.map_rotate_eq`. -/
theorem integral_circlePos_eq_circleAverage [IsProbabilityMeasure P] (hZ : IsPlanarBrownian P Z z)
    (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω) {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ}
    (hg : Measurable g) :
    ∫ w, g (circlePos r w) ∂(P.map fun ω (t : ℝ≥0) => Z t ω - Z 0 ω) = Real.circleAverage g 0 r := by
  have hX := measurable_sub_start hm
  haveI : IsProbabilityMeasure (P.map fun ω (t : ℝ≥0) => Z t ω - Z 0 ω) :=
    Measure.isProbabilityMeasure_map hX.aemeasurable
  refine integral_circlePos_of_rotationInvariant _ hr ?_ (fun c hc => ?_) hg
  · have hS : MeasurableSet {w : ℝ≥0 → ℂ | ‖circlePos r w‖ = r} :=
      (measurable_circlePos_right r).norm (measurableSet_singleton r)
    refine (ae_map_iff hX.aemeasurable hS).2 ?_
    filter_upwards [ae_circleTime_sub_start_lt_top hZ hcont r] with ω hω
    exact norm_circlePos ((hcont ω).sub continuous_const) hr hω
  · have hmul : Measurable fun (w : ℝ≥0 → ℂ) (t : ℝ≥0) => c * w t :=
      measurable_pi_lambda _ fun t => (measurable_const_mul c).comp (measurable_pi_apply t)
    rw [Measure.map_map hmul hX]
    exact hZ.sub_start.map_rotate_eq (fun t => (hm t).sub (hm 0)) hc

/-! ### The mean value property on circles -/

/-- FILL (for "the mean value property of `h`", lines 1477-1478): a harmonic function on an open set `D ⊂ ℂ` is
continuous on `D` (it is `C²` there, `Planar.isMVHarmonicOn_iff_contDiffOn_laplacian`). -/
theorem continuousOn_of_isMVHarmonicOn {D : Set ℂ} (hD : IsOpen D) {h : ℂ → ℝ} (hh : IsMVHarmonicOn D h) :
    ContinuousOn h D :=
  ((Planar.isMVHarmonicOn_iff_contDiffOn_laplacian hD).1 hh).1.continuousOn

/-- FILL (measurability, for the expectations `E_z h(Z_{T_k})` of lines 1478-1479): for `h` harmonic on the open set
`D`, the function equal to `h` on `D` and to `0` elsewhere is Borel. -/
theorem measurable_indicator_of_isMVHarmonicOn {D : Set ℂ} (hD : IsOpen D) {h : ℂ → ℝ}
    (hh : IsMVHarmonicOn D h) : Measurable (D.indicator h) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact (continuousOn_of_isMVHarmonicOn hD hh).measurable_piecewise continuousOn_const hD.measurableSet

/-- FILL (the passage from the sphere `∂𝔹(e y, r) ⊂ ℝ²` to the circle of radius `r` about `y` in `ℂ`): through
`e = Planar.planarEquiv`, the point `e y + r (cos θ, sin θ)` of `ℝ²` is the point `y + r e^{iθ}` of `ℂ`. -/
theorem planarEquiv_symm_add_smul (y : ℂ) (r θ : ℝ) :
    Planar.planarEquiv.symm (Planar.planarEquiv y + r • !₂[Real.cos θ, Real.sin θ]) = circleMap y r θ := by
  rw [map_add, map_smul, LinearIsometryEquiv.symm_apply_apply, circleMap, Complex.real_smul]
  congr 1
  rw [Complex.exp_mul_I]
  simp [Planar.planarEquiv, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- FILL (the spherical average `avg_r` of `d.harmonic` in `ℝ²` is the circle average in `ℂ`): for `g : ℂ → ℝ` Borel,
`avg_r (g ∘ e⁻¹)(e y)`, the average over `∂𝔹(e y, r) ⊂ ℝ²` against the surface measure, is Mathlib's
`Real.circleAverage g y r`. The average over the unit circle of `ℝ²` is the average over the angle
(`ArcsinePotential.average_unitSphereMeasure_two`), and `planarEquiv_symm_add_smul`. -/
theorem sphereAvg_planarEquiv_eq_circleAverage {g : ℂ → ℝ} (hg : Measurable g) (y : ℂ) (r : ℝ) :
    sphereAvg (g ∘ Planar.planarEquiv.symm) (Planar.planarEquiv y) r = Real.circleAverage g y r := by
  have hf : Measurable fun v : EucSpace 2 => (g ∘ Planar.planarEquiv.symm) (Planar.planarEquiv y + r • v) :=
    (hg.comp Planar.planarEquiv.symm.continuous.measurable).comp
      (Continuous.measurable (f := fun v : EucSpace 2 => Planar.planarEquiv y + r • v)
        (continuous_const.add (continuous_const_smul r)))
  unfold sphereAvg
  rw [ArcsinePotential.average_unitSphereMeasure_two hf, Real.circleAverage, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Function.comp_apply]
  rw [planarEquiv_symm_add_smul]

/-- Book lines 1477-1478 of the chapter on continuous potential theory, pin 65beea4, "so by the mean value property
of `h` we have `E_z h(Z_{T_{k+1}}) = E_z h(Z_{T_k})`": the mean value property of `h` on the circle is Lemma
`l.allballsmeanvalue` (the mean value property for spheres, as the book cites it at lines 626 and 1017), in the library
`AllBalls.sphereAvg_eq_of_isMVHarmonicOn` on `ℝ²`: if `h` is harmonic on the open set `D ⊂ ℂ` and the closed disk of
radius `r > 0` about `y` is contained in `D`, then the average of `h` over the circle of radius `r` about `y` is
`h(y)`. FILL (from `ℂ` to `ℝ²`): `h ∘ e⁻¹` is harmonic on `e '' D` (`Planar.isMVHarmonicOn_planarEquiv_image_iff`), the
closed ball `𝔹̄(e y, r)` lies in `e '' D`, and its spherical average is the circle average of `h`
(`sphereAvg_planarEquiv_eq_circleAverage`, applied to the Borel function `D.indicator h`, equal to `h` on the circle). -/
theorem circleAverage_eq_of_isMVHarmonicOn {D : Set ℂ} (hD : IsOpen D) {h : ℂ → ℝ} (hh : IsMVHarmonicOn D h)
    {y : ℂ} {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall y r ⊆ D) : Real.circleAverage h y r = h y := by
  set e := Planar.planarEquiv
  have hsph : Set.EqOn h (D.indicator h) (Metric.sphere y |r|) := fun w hw => by
    rw [abs_of_pos hr] at hw
    exact (Set.indicator_of_mem (hsub (Metric.sphere_subset_closedBall hw)) h).symm
  have hmem : ∀ v : Metric.sphere (0 : EucSpace 2) 1, e.symm (e y + r • (v : EucSpace 2)) ∈ D := fun v => by
    apply hsub
    rw [map_add, map_smul, LinearIsometryEquiv.symm_apply_apply, Metric.mem_closedBall, dist_eq_norm,
      add_sub_cancel_left, norm_smul, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere v, mul_one,
      Real.norm_eq_abs, abs_of_pos hr]
  have hcongr : sphereAvg (D.indicator h ∘ e.symm) (e y) r = sphereAvg (h ∘ e.symm) (e y) r := by
    unfold sphereAvg
    refine congrArg (fun F : Metric.sphere (0 : EucSpace 2) 1 → ℝ => ⨍ v, F v ∂unitSphereMeasure 2)
      (funext fun v => ?_)
    exact Set.indicator_of_mem (hmem v) h
  have hopen : IsOpen (e '' D) := e.toHomeomorph.isOpenMap D hD
  have hball : Metric.closedBall (e y) r ⊆ e '' D := fun v hv => by
    refine ⟨e.symm v, hsub ?_, e.apply_symm_apply v⟩
    rw [Metric.mem_closedBall, ← e.dist_map, e.apply_symm_apply]
    exact hv
  rw [Real.circleAverage_congr_sphere hsph,
    ← sphereAvg_planarEquiv_eq_circleAverage (measurable_indicator_of_isMVHarmonicOn hD hh), hcongr,
    AllBalls.sphereAvg_eq_of_isMVHarmonicOn (d := 2) (by norm_num) hopen
      (Planar.isMVHarmonicOn_planarEquiv_image_iff.2 hh) hball hr le_rfl]
  simp [e]

/-- FILL: the average over the circle of radius `r` about `y` is the average over the circle of radius `r` about the
origin of the translated function. -/
theorem circleAverage_add_left (g : ℂ → ℝ) (y : ℂ) (r : ℝ) :
    Real.circleAverage (fun u => g (y + u)) 0 r = Real.circleAverage g y r := by
  simp only [Real.circleAverage, circleMap, zero_add]

/-! ### The step: the strong Markov property at a stopping time and the uniform law on the circle -/

/-- FILL (for "given the path up to time `T_k`", line 1475): the point `Z_τ` agrees almost surely with a function
measurable with respect to the past at `τ`, if `τ < ∞` almost surely (`measurable_indicator_stoppedAt`). -/
theorem exists_past_measurable_stoppedAt (hm : ∀ t, StronglyMeasurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (Filtration.natural Z hm) τ)
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) :
    ∃ Y : Ω → ℂ, Measurable[hτ.measurableSpace] Y ∧ ∀ᵐ ω ∂P, Y ω = Z (τ ω).toNNReal ω := by
  refine ⟨_, measurable_indicator_stoppedAt hm hcont hτ, ?_⟩
  filter_upwards [hfin] with ω hω
  exact Set.indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hω) _

/-- FILL (measurability): the point `y + circlePos (ρ y) w` is a measurable function of the pair (point, path). -/
theorem measurable_add_circlePos {ρ : ℂ → ℝ} (hρ : Measurable ρ) :
    Measurable fun p : ℂ × (ℝ≥0 → ℂ) => p.1 + circlePos (ρ p.1) p.2 := by
  have h1 : Measurable fun p : ℂ × (ℝ≥0 → ℂ) => ((ρ p.1, p.2) : ℝ × (ℝ≥0 → ℂ)) :=
    (hρ.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun p : ℂ × (ℝ≥0 → ℂ) => circlePos (ρ p.1) p.2 :=
    Measurable.comp (g := fun q : ℝ × (ℝ≥0 → ℂ) => circlePos q.1 q.2)
      (f := fun p : ℂ × (ℝ≥0 → ℂ) => (ρ p.1, p.2)) measurable_circlePos h1
  exact measurable_fst.add h2

/-- DIFFERENCE OF FORM (E-044): "uniformly distributed on that circle given the path
up to time `T_k`" (lines 1474-1475) is stated in integrated form. The library has no conditional law; the printed
sentence is used only through `E_z h(Z_{T_{k+1}})`, and the integrated form `E[g(Z_{T_{k+1}})] = E[circle average of
g about Z_{T_k}]` is that sentence for bounded Borel `g`. The ingredients are in the printed order (strong Markov
property at `T_k`, rotation invariance, Exercise `x.rotation-invariant-sphere-measure`).
Book lines 1473-1477 of the chapter on continuous potential theory, pin 65beea4: "By the strong Markov property at
`T_k` and rotation invariance, `Z_{T_{k+1}}` is uniformly distributed on that circle given the path up to time `T_k`
(a rotation-invariant probability measure on a circle is uniform, by Exercise `x.rotation-invariant-sphere-measure`)".
Here `τ` is a stopping time of the natural filtration, finite almost surely, in the place of `T_k`; the circle about
`Z_τ` has radius `ρ(Z_τ) > 0`; the place at which the path restarted at `τ` reaches it is
`Z_τ + circlePos (ρ(Z_τ)) (Z_{τ+·} - Z_τ)`. For `g` bounded and Borel, the expectation of `g` at that place is the
expectation of the average of `g` over the circle. The strong Markov property is
`IsPlanarBrownian.integral_restart_of_ae_lt_top` with `F(y, w) = g(y + circlePos (ρ y) w)`; the uniform law is
`integral_circlePos_eq_circleAverage`, for each `y`. -/
theorem integral_step_eq_integral_circleAverage [IsProbabilityMeasure P] (hZ : IsPlanarBrownian P Z z)
    (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (Filtration.natural Z fun t => (hm t).stronglyMeasurable) τ) (hfin : ∀ᵐ ω ∂P, τ ω < ⊤)
    {ρ : ℂ → ℝ} (hρ : Measurable ρ) {g : ℂ → ℝ} (hg : Measurable g) {C : ℝ} (hgb : ∀ y, |g y| ≤ C)
    (hpos : ∀ᵐ ω ∂P, 0 < ρ (Z (τ ω).toNNReal ω)) :
    ∫ ω, g (Z (τ ω).toNNReal ω + circlePos (ρ (Z (τ ω).toNNReal ω))
        (fun t => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω)) ∂P =
      ∫ ω, Real.circleAverage g (Z (τ ω).toNNReal ω) (ρ (Z (τ ω).toNNReal ω)) ∂P := by
  obtain ⟨Y, hY, hYeq⟩ := exists_past_measurable_stoppedAt (fun t => (hm t).stronglyMeasurable) hcont hτ hfin
  have hF : Measurable fun p : ℂ × (ℝ≥0 → ℂ) => g (p.1 + circlePos (ρ p.1) p.2) :=
    hg.comp (measurable_add_circlePos hρ)
  have h := hZ.integral_restart_of_ae_lt_top (fun t => (hm t).stronglyMeasurable) hcont hτ hfin hY hF (C := C)
    fun p => hgb _
  calc ∫ ω, g (Z (τ ω).toNNReal ω + circlePos (ρ (Z (τ ω).toNNReal ω))
          (fun t => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω)) ∂P
      = ∫ ω, g (Y ω + circlePos (ρ (Y ω)) (fun t => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hYeq] with ω hω
        simp only [hω]
    _ = ∫ ω, (∫ w, g (Y ω + circlePos (ρ (Y ω)) w) ∂(P.map fun ω (t : ℝ≥0) => Z t ω - Z 0 ω)) ∂P := h
    _ = ∫ ω, Real.circleAverage g (Z (τ ω).toNNReal ω) (ρ (Z (τ ω).toNNReal ω)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hYeq, hpos] with ω hω hp
        simp only [hω]
        exact (integral_circlePos_eq_circleAverage hZ hm hcont hp
          (g := fun u => g (Z (τ ω).toNNReal ω + u)) (hg.comp (measurable_const_add _))).trans
          (circleAverage_add_left g _ _)

end LaplacianGrowth.Continuum.Brownian
