import LaplacianGrowth.Continuum.AllBalls
import LaplacianGrowth.Potential.BallGreenContinuous
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Newton's shell theorem (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Lemma `l.newtonshell` (statement lines 992-1000, proof lines 1016-1025): for `d ≥ 2`, `r > 0` and `B = 𝔹(0, r)`,
`⨍_{∂B} 𝒢(x - y) dS(y)` is `𝒢(r𝐞_1)` for `|x| < r` and `𝒢(x)` for `|x| ≥ r`. The sphere average is written on the unit
sphere, `y = r ω`, as `u(x) = ⨍_S 𝒢(x - r ω) dS(ω)`, `S = unitSphereMeasure d`. The proof is the book's, in the book's
order. Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* Line 1017, "Since `𝒢(x - y)` is a function of `|x - y|` and surface measure is rotation invariant, the function `u(x)`
  depends only on `|x|`": `contGreen_congr_norm` (`𝒢` is radial, `eq:greenkernel`, lines 971-976), the rotation invariance
  of `S` under a linear isometry `Q` (`measurePreserving_sphere_isometry`, `integral_sphere_comp_isometry`; FILL, Mathlib
  has no such lemma: the pushforward of Lebesgue measure by `Q` is Lebesgue measure and `Q` maps the cones of
  `Measure.toSphere` to cones), and `integral_contGreen_eq_of_norm_eq` (the rotation is the reflection carrying `z` to
  `z'`, `reflection_sub`).
* Line 1017, "For each `y ∈ ∂B` the function `𝒢(· - y)` is harmonic on `B`": `isMVHarmonicOn_contGreen_sub` (`𝒢` is
  harmonic off `0`, line 977 and Exercise `x.derivation-of-green`, through `isHarmonicR_comp_sq_off` and
  `greenProfile_ode`). "these functions are bounded on compact subsets of `B` uniformly in `y`":
  `integrable_contGreen_prod` (a bound on `𝔹̄(0, s) × S`, `s < r`, by compactness). "so by Fubini's theorem the mean value
  property passes to `u`, and `u` is harmonic on `B`": `isMVHarmonicOn_average_contGreen` (`integral_integral_swap` and
  the mean value property for balls of `𝒢(· - y)`, `l.allballsmeanvalue`).
* Lines 1017-1021, "Hence for `|x| < r` we have by the mean value property for spheres, Lemma `l.allballsmeanvalue`,
  `u(x) = avg_{|x|} u(0) = u(0) = 𝒢(r𝐞_1)`": `average_contGreen_of_norm_lt` (any `w` with `|w| = r` in place of `r𝐞_1`).
* Line 1022, `|x| > r`: "Since `y ↦ 𝒢(x - y)` is harmonic on `ℝ^d ∖ {x}`, we have `u(x) = avg_r[𝒢(x - ·)](0) = 𝒢(x)`":
  `average_contGreen_of_lt`.
* Line 1024, `|x| = r`: "`𝒢(tx - y) ↑ 𝒢(x - y)` as `t ↓ 1`" (`norm_smul_sub_le_norm_smul_sub`, FILL: `|tx - y|` is
  increasing in `t ≥ 1` when `|x| = |y|`; `contGreen_le_of_norm_le`). "These functions are nonnegative when `d ≥ 3`, and
  when `d = 2` they become nonnegative for `1 < t ≤ 2` after adding a constant independent of `y`" (`exists_le_contGreen`),
  "so the monotone convergence theorem completes the proof" (`integrable_and_average_of_norm_eq`, along `t_n = 1 + 1/(n+1)`;
  FILL: the pole `y = x` is a null set of `S`, `unitSphereMeasure_singleton`, where the library's value `𝒢(0) = 0`
  replaces the book's `+∞`).
* The lemma: `integrable_contGreen_sub_smul` and `average_contGreen_sub_smul`; for the sphere `∂𝔹(c, r)` about any centre,
  `integrable_contGreen_sub_sphere` and `sphereAvg_contGreen_sub`.

Corollary `c.greensuperharmonic` (statement lines 1031-1034, proof lines 1036-1042), `isSuperharmonicOn_contGreen_sub`:

* Lines 1037-1041, "by translation invariance `avg_r[𝒢(x - ·)](z) = ⨍_{∂𝔹(0, r)} 𝒢(x - z - y) dS(y)`. By Lemma
  `l.newtonshell`, the right side is at most `𝒢(x - z)`; here we have used the fact that `𝒢(w)` is decreasing in `|w|`":
  `sphereAvg_contGreen_sub_le` (`sphereAvg_contGreen_sub`, `contGreen_le_of_norm_le`).
* Line 1041, "From `eq:mixtureofspheres` we conclude that `Avg_r[𝒢(x - ·)](z) ≤ 𝒢(x - z)`":
  `ballAvg_le_of_sphereAvg_le_of_integrableOn` (FILL: the library's `eq:mixtureofspheres` asks for continuity on the closed
  ball; `setIntegral_ball_polar_of_integrableOn` is its proof with integrability on the ball as hypothesis).
* FILL, the rest of `d.superharmonic` (lines 157-159): `u ∈ L¹` of balls (`integrableOn_contGreen_ball`,
  `integrableOn_contGreen_sub_ball`, polar coordinates), `u` finite off the null set `{x}`, the value `+∞` at `x` (the
  book's `𝒢(0) = +∞`, line 977; the library's `𝒢(0) = 0`, `contGreen_zero`, is the real part of `+∞`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace LaplacianGrowth.Continuum.NewtonShell

open LaplacianGrowth.ContGreenCalculus LaplacianGrowth.BallGreenContinuous

variable {d : ℕ}

/-! ### The Green function: radial, decreasing in `|w|`, harmonic off its pole -/

/-- `𝒢(w)` is a function of `|w|` (`eq:greenkernel`, lines 971-976; used at line 1017). -/
theorem contGreen_congr_norm {w w' : EucSpace d} (h : ‖w‖ = ‖w'‖) : contGreen d w = contGreen d w' := by
  unfold contGreen
  rw [h]

/-- `𝒢(w)` is decreasing in `|w|` (line 1041, "`𝒢(w)` is decreasing in `|w|`"; FILL, from `eq:greenkernel`): for
`0 < |w| ≤ |w'|`, `𝒢(w') ≤ 𝒢(w)`. -/
theorem contGreen_le_of_norm_le (hd : 2 ≤ d) {w w' : EucSpace d} (hw : 0 < ‖w‖) (h : ‖w‖ ≤ ‖w'‖) :
    contGreen d w' ≤ contGreen d w := by
  unfold contGreen
  split_ifs with h2
  · have hlog : Real.log ‖w‖ ≤ Real.log ‖w'‖ := Real.log_le_log hw h
    have hpi : 0 < 1 / (2 * Real.pi) := by positivity
    nlinarith
  · have hexp : (2 : ℝ) - d ≤ 0 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hw h hexp) (greenConstAd_nonneg hd)

/-- For `c ∈ ℝ^d`, `w ↦ 𝒢(c - w)` is harmonic on `ℝ^d ∖ {c}` (line 977, "it is harmonic on `ℝ^d ∖ {0}`"; lines 1017
and 1022; Exercise `x.derivation-of-green` through `isHarmonicR_comp_sq_off` and `greenProfile_ode`, and the bridge
`isMVHarmonicOn_iff_isHarmonicR`). -/
theorem isMVHarmonicOn_contGreen_sub (hd : 2 ≤ d) (c : EucSpace d) :
    IsMVHarmonicOn ({c}ᶜ : Set (EucSpace d)) (fun w => contGreen d (c - w)) := by
  have hfun : (fun w : EucSpace d => contGreen d (c - w)) = fun w => greenProfile d (‖w - c‖ ^ 2) :=
    funext fun w => by rw [contGreen_eq_profile, norm_sub_rev]
  rw [isMVHarmonicOn_iff_isHarmonicR (by omega) isOpen_compl_singleton, hfun]
  exact LaplacianRadial.isHarmonicR_comp_sq_off ((greenProfile_contDiffOn d).of_le (WithTop.coe_le_coe.2 le_top))
    (fun s hs => greenProfile_ode d hs) c fun h => h (mem_singleton c)

/-! ### Rotation invariance of the surface measure (line 1017) -/

/-- FILL (line 1017, "surface measure is rotation invariant"): a linear isometry `Q` of `ℝ^d` maps the unit sphere to
itself and preserves `S`. By `toSphere_apply'`, `S(A) = d · Leb((0, 1) · A)`; the cone over `Q⁻¹ A` is `Q⁻¹` of the cone
over `A`, and `Q` preserves Lebesgue measure (`LinearIsometryEquiv.measurePreserving`). -/
theorem measurePreserving_sphere_isometry (Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d) :
    MeasurePreserving (fun y : sphere (0 : EucSpace d) 1 => (⟨Q y, by simp⟩ : sphere (0 : EucSpace d) 1))
      (unitSphereMeasure d) (unitSphereMeasure d) := by
  set φ : sphere (0 : EucSpace d) 1 → sphere (0 : EucSpace d) 1 := fun y => ⟨Q y, by simp⟩ with hφ
  have hφc : Continuous φ := (Q.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨hφc.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hφc.measurable hs, unitSphereMeasure, Measure.toSphere_apply' _ (hφc.measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hset : (Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : EucSpace d) 1 → EucSpace d) '' (φ ⁻¹' s))) =
      Q.toMeasurableEquiv ⁻¹' (Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : EucSpace d) 1 → EucSpace d) '' s)) := by
    ext z
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv]
    constructor
    · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨t, ht, Q y, ⟨φ y, hy, rfl⟩, (map_smul Q t (y : EucSpace d)).symm⟩
    · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, hz⟩
      refine ⟨t, ht, Q.symm y, ⟨⟨Q.symm y, by simp⟩, ?_, rfl⟩, ?_⟩
      · have : φ ⟨Q.symm y, by simp⟩ = y := Subtype.ext (by simp [hφ])
        rwa [this]
      · apply Q.injective
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, hz]
  rw [hset]
  exact (Q.measurePreserving : MeasurePreserving Q.toMeasurableEquiv volume volume).measure_preimage_equiv _

/-- FILL (line 1017): `∫_S g(Q ω) dS(ω) = ∫_S g dS` for a linear isometry `Q` (`measurePreserving_sphere_isometry`). -/
theorem integral_sphere_comp_isometry (Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d) (g : EucSpace d → ℝ) :
    ∫ y, g (Q (y : EucSpace d)) ∂unitSphereMeasure d = ∫ y, g y ∂unitSphereMeasure d := by
  have hc : Continuous (fun y : sphere (0 : EucSpace d) 1 => (⟨Q y, by simp⟩ : sphere (0 : EucSpace d) 1)) :=
    (Q.continuous.comp continuous_subtype_val).subtype_mk _
  have hemb : MeasurableEmbedding (fun y : sphere (0 : EucSpace d) 1 => (⟨Q y, by simp⟩ : sphere (0 : EucSpace d) 1)) :=
    (hc.isClosedEmbedding fun a b h => Subtype.ext (Q.injective (congrArg Subtype.val h))).measurableEmbedding
  exact (measurePreserving_sphere_isometry Q).integral_comp hemb (fun y => g y)

/-- Line 1017, "the function `u(x)` depends only on `|x|`": for `|z| = |z'|`, `∫_S 𝒢(z - rω) dS = ∫_S 𝒢(z' - rω) dS`.
The rotation is the reflection `Q` in `(z - z')^⊥`, `Q z = z'` (`reflection_sub`), and `|Qz - rQω| = |z - rω|`. -/
theorem integral_contGreen_eq_of_norm_eq (r : ℝ) {z z' : EucSpace d} (h : ‖z‖ = ‖z'‖) :
    ∫ y, contGreen d (z - r • (y : EucSpace d)) ∂unitSphereMeasure d =
      ∫ y, contGreen d (z' - r • (y : EucSpace d)) ∂unitSphereMeasure d := by
  set Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d := Submodule.reflection (ℝ ∙ (z - z'))ᗮ
  have hQ : Q z = z' := Submodule.reflection_sub h
  calc ∫ y, contGreen d (z - r • (y : EucSpace d)) ∂unitSphereMeasure d
      = ∫ y, contGreen d (Q z - r • Q (y : EucSpace d)) ∂unitSphereMeasure d := by
        congr 1
        funext y
        apply contGreen_congr_norm
        rw [← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
    _ = ∫ y, contGreen d (Q z - r • (y : EucSpace d)) ∂unitSphereMeasure d :=
        integral_sphere_comp_isometry Q (fun v => contGreen d (Q z - r • v))
    _ = ∫ y, contGreen d (z' - r • (y : EucSpace d)) ∂unitSphereMeasure d := by rw [hQ]

/-! ### `|x| ≠ r`: continuity, and the case `|x| > r` (line 1022) -/

/-- For `|x| ≠ r` (`r ≥ 0`) the integrand `ω ↦ 𝒢(x - rω)` is continuous on the unit sphere (`𝒢` is continuous off `0`). -/
theorem continuous_contGreen_sub_smul {r : ℝ} (hr : 0 ≤ r) {x : EucSpace d} (hx : ‖x‖ ≠ r) :
    Continuous fun y : sphere (0 : EucSpace d) 1 => contGreen d (x - r • (y : EucSpace d)) := by
  refine continuousOn_contGreen.comp_continuous (by fun_prop) fun y => ?_
  rw [mem_compl_singleton_iff, sub_ne_zero]
  intro h
  apply hx
  rw [h, norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_of_nonneg hr]

/-- Line 1022: for `|x| > r`, `y ↦ 𝒢(x - y)` is harmonic on `ℝ^d ∖ {x} ⊇ 𝔹̄(0, r)`, so
`u(x) = avg_r[𝒢(x - ·)](0) = 𝒢(x)` (the mean value property for spheres, `l.allballsmeanvalue`). -/
theorem average_contGreen_of_lt (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) {x : EucSpace d} (hx : r < ‖x‖) :
    ⨍ y, contGreen d (x - r • (y : EucSpace d)) ∂unitSphereMeasure d = contGreen d x := by
  have hsub : closedBall (0 : EucSpace d) r ⊆ {x}ᶜ := fun w hw hwx => by
    rw [mem_closedBall, dist_zero_right] at hw
    rw [mem_singleton_iff] at hwx
    rw [hwx] at hw
    linarith
  have h := AllBalls.sphereAvg_eq_of_isMVHarmonicOn (by omega) isOpen_compl_singleton
    (isMVHarmonicOn_contGreen_sub hd x) hsub hr le_rfl
  simpa only [sphereAvg, zero_add, sub_zero] using h

/-! ### `u` is harmonic on `B` (line 1017) -/

/-- Line 1017, "these functions are bounded on compact subsets of `B` uniformly in `y`": for `0 < r`, `s < r` and a
measurable `A ⊂ 𝔹̄(0, s)`, `(z, ω) ↦ 𝒢(z - rω)` is integrable on `A × ∂𝔹(0, 1)` (it is continuous on the compact set
`𝔹̄(0, s) × ∂𝔹(0, 1)`, where `z ≠ rω`, hence bounded there). -/
theorem integrable_contGreen_prod {r s : ℝ} (hr : 0 < r) (hsr : s < r) {A : Set (EucSpace d)}
    (hAm : MeasurableSet A) (hA : A ⊆ closedBall 0 s) :
    Integrable (fun p : EucSpace d × sphere (0 : EucSpace d) 1 => contGreen d (p.1 - r • (p.2 : EucSpace d)))
      ((volume.restrict A).prod (unitSphereMeasure d)) := by
  haveI : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.2 ((measure_mono hA).trans_lt measure_closedBall_lt_top).ne
  have hK : IsCompact (closedBall (0 : EucSpace d) s ×ˢ (univ : Set (sphere (0 : EucSpace d) 1))) :=
    (isCompact_closedBall 0 s).prod isCompact_univ
  have hcont : ContinuousOn
      (fun p : EucSpace d × sphere (0 : EucSpace d) 1 => contGreen d (p.1 - r • (p.2 : EucSpace d)))
      (closedBall 0 s ×ˢ univ) := by
    refine continuousOn_contGreen.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
    rw [mem_compl_singleton_iff, sub_ne_zero]
    intro h
    have h1 : ‖p.1‖ ≤ s := by simpa using hp.1
    rw [h, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le] at h1
    linarith
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  have hmeas : Measurable fun p : EucSpace d × sphere (0 : EucSpace d) 1 => p.1 - r • (p.2 : EucSpace d) :=
    (by fun_prop : Continuous fun p : EucSpace d × sphere (0 : EucSpace d) 1 => p.1 - r • (p.2 : EucSpace d)).measurable
  refine Integrable.of_bound ((Continuum.GreenIntegrable.measurable_contGreen _).comp hmeas).aestronglyMeasurable C ?_
  have hmem : ∀ᵐ p ∂((volume.restrict A).prod (unitSphereMeasure d)),
      p ∈ A ×ˢ (univ : Set (sphere (0 : EucSpace d) 1)) := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (hAm.prod MeasurableSet.univ)]
    filter_upwards [ae_restrict_mem hAm] with z hz
    exact Eventually.of_forall fun _ => ⟨hz, mem_univ _⟩
  filter_upwards [hmem] with p hp
  exact hC p ⟨hA hp.1, mem_univ _⟩

/-- Line 1017, "so by Fubini's theorem the mean value property passes to `u`, and `u` is harmonic on `B`": for
`x ∈ B` take `U = 𝔹(0, s)`, `|x| < s < r`; `u ∈ L¹(U)` and, for a ball `𝔹(a, ρ) ⊂ U`,
`⨍_{𝔹(a, ρ)} u = ⨍_S ⨍_{𝔹(a, ρ)} 𝒢(z - rω) dz dS(ω) = ⨍_S 𝒢(a - rω) dS(ω) = u(a)` (Fubini's theorem,
`integral_integral_swap`, and the mean value property for balls of the harmonic function `𝒢(· - rω)`,
`l.allballsmeanvalue`). -/
theorem isMVHarmonicOn_average_contGreen (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    IsMVHarmonicOn (ball (0 : EucSpace d) r)
      (fun x => ⨍ y, contGreen d (x - r • (y : EucSpace d)) ∂unitSphereMeasure d) := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  have hxs : ‖x‖ < (‖x‖ + r) / 2 := by linarith
  have hsr : (‖x‖ + r) / 2 < r := by linarith
  have hs0 : 0 < (‖x‖ + r) / 2 := (norm_nonneg x).trans_lt hxs
  refine ⟨ball 0 ((‖x‖ + r) / 2), isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxs), ?_, ?_⟩
  · have h := (integrable_contGreen_prod (d := d) (A := ball (0 : EucSpace d) ((‖x‖ + r) / 2)) hr hsr measurableSet_ball
      ball_subset_closedBall).integral_prod_left
    simp only [average_eq, smul_eq_mul]
    exact h.const_mul _
  · intro a ρ hρ hsub
    have hcl : closedBall a ρ ⊆ closedBall 0 ((‖x‖ + r) / 2) := by
      rw [← closure_ball a hρ.ne', ← closure_ball 0 hs0.ne']
      exact closure_mono hsub
    have hmv : ∀ y : sphere (0 : EucSpace d) 1,
        ⨍ z in ball a ρ, contGreen d (z - r • (y : EucSpace d)) = contGreen d (a - r • (y : EucSpace d)) := by
      intro y
      have hfun : (fun z : EucSpace d => contGreen d (z - r • (y : EucSpace d))) =
          fun z => contGreen d (r • (y : EucSpace d) - z) :=
        funext fun z => contGreen_congr_norm (norm_sub_rev _ _)
      have hsub' : closedBall a ρ ⊆ {r • (y : EucSpace d)}ᶜ := fun w hw hwy => by
        have h1 : ‖w‖ ≤ (‖x‖ + r) / 2 := by simpa using hcl hw
        rw [mem_singleton_iff] at hwy
        rw [hwy, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le] at h1
        linarith
      rw [hfun, AllBalls.ballAvg_eq_of_isMVHarmonicOn (by omega) isOpen_compl_singleton
        (isMVHarmonicOn_contGreen_sub hd (r • (y : EucSpace d))) hsub' hρ le_rfl]
      exact contGreen_congr_norm (norm_sub_rev _ _)
    have hint := integrable_contGreen_prod (d := d) hr hsr measurableSet_ball (ball_subset_closedBall.trans hcl)
    show ⨍ y, contGreen d (a - r • (y : EucSpace d)) ∂unitSphereMeasure d =
      ⨍ z in ball a ρ, ⨍ y, contGreen d (z - r • (y : EucSpace d)) ∂unitSphereMeasure d
    have hfun2 : (fun y : sphere (0 : EucSpace d) 1 => contGreen d (a - r • (y : EucSpace d))) =
        fun y : sphere (0 : EucSpace d) 1 => ⨍ z in ball a ρ, contGreen d (z - r • (y : EucSpace d)) :=
      funext fun y => (hmv y).symm
    rw [hfun2]
    simp only [average_eq, smul_eq_mul, integral_const_mul]
    rw [integral_integral_swap (f := fun z (y : sphere (0 : EucSpace d) 1) => contGreen d (z - r • (y : EucSpace d)))
      hint]
    ring

/-! ### `|x| < r` (lines 1017-1021) -/

/-- Lines 1017-1021, "Hence for `|x| < r` we have by the mean value property for spheres, Lemma `l.allballsmeanvalue`,
`u(x) = avg_{|x|} u(0) = u(0) = 𝒢(r𝐞_1)`": `u(x) = avg_{|x|} u(0)` since `u` is constant on `∂𝔹(0, |x|)`
(`integral_contGreen_eq_of_norm_eq`), `avg_{|x|} u(0) = u(0)` since `u` is harmonic on `B`
(`isMVHarmonicOn_average_contGreen`), and `u(0) = 𝒢(w)` for any `w` with `|w| = r` since `|0 - rω| = r`. -/
theorem average_contGreen_of_norm_lt (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) {x w : EucSpace d} (hx : ‖x‖ < r)
    (hw : ‖w‖ = r) : ⨍ y, contGreen d (x - r • (y : EucSpace d)) ∂unitSphereMeasure d = contGreen d w := by
  haveI := nontrivial_eucSpace (by omega : 1 ≤ d)
  haveI : NeZero (unitSphereMeasure d) := ⟨Measure.toSphere_ne_zero _⟩
  -- `u` depends only on `|z|`
  have hrad : ∀ z z' : EucSpace d, ‖z‖ = ‖z'‖ →
      ⨍ y, contGreen d (z - r • (y : EucSpace d)) ∂unitSphereMeasure d =
        ⨍ y, contGreen d (z' - r • (y : EucSpace d)) ∂unitSphereMeasure d := fun z z' h => by
    rw [average_eq, average_eq, integral_contGreen_eq_of_norm_eq r h]
  -- `u(0) = 𝒢(r𝐞_1)`
  have h0 : ⨍ y, contGreen d (0 - r • (y : EucSpace d)) ∂unitSphereMeasure d = contGreen d w := by
    have : ∀ y : sphere (0 : EucSpace d) 1, contGreen d (0 - r • (y : EucSpace d)) = contGreen d w := fun y =>
      contGreen_congr_norm (by
        rw [zero_sub, norm_neg, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le, hw])
    simp only [this, average_const]
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [norm_eq_zero.1 h.symm, h0]
  · -- `u(x) = avg_{|x|} u(0)`
    have hx1 : ⨍ y, contGreen d (x - r • (y : EucSpace d)) ∂unitSphereMeasure d =
        sphereAvg (fun z => ⨍ y, contGreen d (z - r • (y : EucSpace d)) ∂unitSphereMeasure d) 0 ‖x‖ := by
      have : ∀ v : sphere (0 : EucSpace d) 1,
          ⨍ y, contGreen d ((0 + ‖x‖ • (v : EucSpace d)) - r • (y : EucSpace d)) ∂unitSphereMeasure d =
            ⨍ y, contGreen d (x - r • (y : EucSpace d)) ∂unitSphereMeasure d := fun v =>
        hrad _ _ (by rw [zero_add, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_norm])
      simp only [sphereAvg, this, average_const]
    -- `avg_{|x|} u(0) = u(0)`
    rw [hx1, AllBalls.sphereAvg_eq_of_isMVHarmonicOn (by omega) isOpen_ball (isMVHarmonicOn_average_contGreen hd hr)
      (closedBall_subset_ball hx) h le_rfl]
    exact h0

/-! ### `|x| = r` (line 1024) -/

/-- FILL (line 1024, the pole `y = x` when `|x| = r`): for `d ≥ 2` a point of the unit sphere is a null set of `S`
(`S({p}) = d · Leb((0, 1) · p)`, and the segment lies in the line `ℝp`, a proper subspace). -/
theorem unitSphereMeasure_singleton (hd : 2 ≤ d) (p : sphere (0 : EucSpace d) 1) : unitSphereMeasure d {p} = 0 := by
  rw [unitSphereMeasure, Measure.toSphere_apply' _ (measurableSet_singleton p), image_singleton]
  have hp : (p : EucSpace d) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hsub : Ioo (0 : ℝ) 1 • ({(p : EucSpace d)} : Set (EucSpace d)) ⊆
      ((ℝ ∙ (p : EucSpace d) : Submodule ℝ (EucSpace d)) : Set (EucSpace d)) := by
    rintro z ⟨t, -, q, hq, rfl⟩
    rw [mem_singleton_iff] at hq
    rw [hq]
    exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)
  have hne : (ℝ ∙ (p : EucSpace d)) ≠ ⊤ := by
    intro htop
    have h1 := finrank_span_singleton (K := ℝ) hp
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume _ hne), mul_zero]

/-- Line 1024, "These functions are nonnegative when `d ≥ 3`, and when `d = 2` they become nonnegative ... after adding a
constant independent of `y`": a lower bound `m` of `𝒢` on `0 < |w| ≤ R` (`m = 0` for `d ≥ 3`, `m = -(1/2π) log R` for
`d = 2`). -/
theorem exists_le_contGreen (hd : 2 ≤ d) (R : ℝ) :
    ∃ m : ℝ, ∀ w : EucSpace d, w ≠ 0 → ‖w‖ ≤ R → m ≤ contGreen d w := by
  by_cases h : d = 2
  · refine ⟨-(1 / (2 * Real.pi)) * Real.log R, fun w hw hwR => ?_⟩
    have hlog : Real.log ‖w‖ ≤ Real.log R := Real.log_le_log (norm_pos_iff.2 hw) hwR
    have hpi : 0 < 1 / (2 * Real.pi) := by positivity
    rw [contGreen, if_pos h]
    nlinarith
  · refine ⟨0, fun w _ _ => ?_⟩
    rw [contGreen, if_neg h]
    exact mul_nonneg (greenConstAd_nonneg hd) (Real.rpow_nonneg (norm_nonneg w) _)

/-- FILL (line 1024, "`𝒢(tx - y) ↑ 𝒢(x - y)` as `t ↓ 1`"): for `|x| = |w| = r` and `1 ≤ t' ≤ t`, `|t'x - w| ≤ |tx - w|`
(`|tx - w|² - |t'x - w|² = (t - t')((t + t' - 2) r² + 2(r² - ⟨x, w⟩)) ≥ 0`). -/
theorem norm_smul_sub_le_norm_smul_sub {r : ℝ} {x w : EucSpace d} (hx : ‖x‖ = r) (hw : ‖w‖ = r) {t t' : ℝ}
    (ht' : 1 ≤ t') (htt : t' ≤ t) : ‖t' • x - w‖ ≤ ‖t • x - w‖ := by
  have hin : inner ℝ x w ≤ r * r := by
    have := real_inner_le_norm x w
    rwa [hx, hw] at this
  have key : ‖t' • x - w‖ ^ 2 ≤ ‖t • x - w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_left,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t'), Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t), hx, hw]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 htt) (by linarith : (0 : ℝ) ≤ t + t' - 2)) (mul_self_nonneg r),
      mul_nonneg (sub_nonneg.2 htt) (sub_nonneg.2 hin)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key

/-- FILL (line 1024, "as `t ↓ 1`", "for `1 < t ≤ 2`"): the parameters `t_n = 1 + 1/(n+1)` satisfy `1 < t_n ≤ 2` and
decrease to `1`. -/
theorem exists_seq_one_lt_le_two_antitone :
    ∃ t : ℕ → ℝ, (∀ n, 1 < t n) ∧ (∀ n, t n ≤ 2) ∧ Antitone t ∧ Tendsto t atTop (𝓝 1) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun n : ℕ => 1 + 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ht1 : ∀ n, 1 < t n := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [ht]
    linarith
  have ht2 : ∀ n, t n ≤ 2 := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [ht]
    linarith
  have htanti : Antitone t := fun n n' hnn => by
    have : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnn 1)
    rw [ht]
    linarith
  have htlim : Tendsto t atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at this
    rwa [ht]
  exact ⟨t, ht1, ht2, htanti, htlim⟩

/-- FILL (line 1024, the monotone convergence theorem is applied off the pole): for `d ≥ 2` and `r > 0`, the pole
`{ω : rω = x}` is a null set of the unit sphere (`unitSphereMeasure_singleton`). -/
theorem ae_smul_ne (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (x : EucSpace d) :
    ∀ᵐ (y : sphere (0 : EucSpace d) 1) ∂(unitSphereMeasure d), r • (y : EucSpace d) ≠ x := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  by_cases h : ∃ y₀ : sphere (0 : EucSpace d) 1, r • (y₀ : EucSpace d) = x
  · obtain ⟨y₀, hy₀⟩ := h
    refine measure_mono_null (fun y hy => ?_) (unitSphereMeasure_singleton hd y₀)
    rw [mem_singleton_iff]
    exact Subtype.ext
      (smul_right_injective (EucSpace d) hr.ne' ((show r • (y : EucSpace d) = x from hy).trans hy₀.symm))
  · have : {y : sphere (0 : EucSpace d) 1 | r • (y : EucSpace d) = x} = ∅ :=
      eq_empty_of_forall_notMem fun y hy => h ⟨y, hy⟩
    rw [this, measure_empty]

/-- Line 1024, the end of the monotone convergence argument (FILL: from the value of `∫ (𝒢(x - rω) - m) dS` to
integrability and the average): if `G ≥ m` a.e. on the unit sphere and `∫⁻ (G - m) dS = S(∂𝔹(0, 1)) (c - m)` with
`m ≤ c`, then `G` is integrable and `⨍ G dS = c`. -/
theorem integrable_and_average_of_lintegral {G : sphere (0 : EucSpace d) 1 → ℝ} {m c : ℝ}
    (hSpos : 0 < (unitSphereMeasure d).real univ) (hFmeas : Measurable G)
    (hgnn : ∀ᵐ y ∂(unitSphereMeasure d), 0 ≤ G y - m) (hmc : m ≤ c)
    (hF : ∫⁻ y, ENNReal.ofReal (G y - m) ∂unitSphereMeasure d =
      ENNReal.ofReal ((unitSphereMeasure d).real univ * (c - m))) :
    Integrable G (unitSphereMeasure d) ∧ ⨍ y, G y ∂unitSphereMeasure d = c := by
  have hgint : Integrable (fun y => G y - m) (unitSphereMeasure d) := by
    have h := integrable_toReal_of_lintegral_ne_top ((hFmeas.sub_const m).ennreal_ofReal.aemeasurable)
      (by rw [hF]; exact ENNReal.ofReal_ne_top)
    refine h.congr ?_
    filter_upwards [hgnn] with y hy
    exact ENNReal.toReal_ofReal hy
  have hGint : Integrable G (unitSphereMeasure d) :=
    (hgint.add (integrable_const m)).congr (Eventually.of_forall fun y => by simp)
  refine ⟨hGint, ?_⟩
  have hgval : ∫ y, (G y - m) ∂unitSphereMeasure d = (unitSphereMeasure d).real univ * (c - m) := by
    rw [integral_eq_lintegral_of_nonneg_ae hgnn hgint.aestronglyMeasurable, hF, ENNReal.toReal_ofReal]
    exact mul_nonneg measureReal_nonneg (sub_nonneg.2 hmc)
  rw [integral_sub hGint (integrable_const m), integral_const, smul_eq_mul] at hgval
  have hI : ∫ y, G y ∂unitSphereMeasure d = (unitSphereMeasure d).real univ * c := by linarith
  rw [average_eq, smul_eq_mul, hI, ← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]

/-- Line 1024, `|x| = r`: "`𝒢(tx - y) ↑ 𝒢(x - y)` as `t ↓ 1`. These functions are nonnegative when `d ≥ 3`, and when `d = 2`
they become nonnegative for `1 < t ≤ 2` after adding a constant independent of `y`, so the monotone convergence theorem
completes the proof": along `t_n = 1 + 1/(n+1) ↓ 1` (`exists_seq_one_lt_le_two_antitone`), `𝒢(t_n x - rω) - m ≥ 0`
increases to `𝒢(x - rω) - m` off the null set `rω = x` (`ae_smul_ne`), and
`∫_S (𝒢(t_n x - rω) - m) dS = S(∂𝔹(0, 1)) (𝒢(t_n x) - m)` by the case `|t_n x| > r` (`average_contGreen_of_lt`).
The monotone convergence theorem gives integrability and the value (`integrable_and_average_of_lintegral`). -/
theorem integrable_and_average_of_norm_eq (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) {x : EucSpace d} (hx : ‖x‖ = r) :
    Integrable (fun y : sphere (0 : EucSpace d) 1 => contGreen d (x - r • (y : EucSpace d))) (unitSphereMeasure d) ∧
      ⨍ y, contGreen d (x - r • (y : EucSpace d)) ∂unitSphereMeasure d = contGreen d x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact hr.ne')
  have hSpos := unitSphereMeasure_real_univ_pos (d := d) (by omega)
  obtain ⟨m, hm⟩ := exists_le_contGreen hd (3 * r)
  have hry : ∀ y : sphere (0 : EucSpace d) 1, ‖r • (y : EucSpace d)‖ = r := fun y => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
  -- the parameters `t_n ↓ 1`, `1 < t_n ≤ 2`
  obtain ⟨t, ht1, ht2, htanti, htlim⟩ := exists_seq_one_lt_le_two_antitone
  -- `|t_n x| > r`: the case `|x| > r`
  have hnorm : ∀ n, r < ‖t n • x‖ := fun n => by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [ht1 n]), hx]
    nlinarith [ht1 n]
  have hne : ∀ n (y : sphere (0 : EucSpace d) 1), t n • x - r • (y : EucSpace d) ≠ 0 := fun n y h => by
    have := hnorm n
    rw [sub_eq_zero.1 h, hry] at this
    exact lt_irrefl _ this
  have hintn : ∀ n, Integrable (fun y : sphere (0 : EucSpace d) 1 => contGreen d (t n • x - r • (y : EucSpace d)))
      (unitSphereMeasure d) := fun n =>
    (continuous_contGreen_sub_smul hr.le (hnorm n).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvaln : ∀ n, ∫ y, contGreen d (t n • x - r • (y : EucSpace d)) ∂unitSphereMeasure d =
      (unitSphereMeasure d).real univ * contGreen d (t n • x) := fun n => by
    have h := average_contGreen_of_lt hd hr (hnorm n)
    rw [average_eq, smul_eq_mul] at h
    rw [← h, ← mul_assoc, mul_inv_cancel₀ hSpos.ne', one_mul]
  -- the lower bound `m` (the constant of line 1024)
  have hpos : ∀ n (y : sphere (0 : EucSpace d) 1), m ≤ contGreen d (t n • x - r • (y : EucSpace d)) := fun n y => by
    refine hm _ (hne n y) ?_
    calc ‖t n • x - r • (y : EucSpace d)‖ ≤ ‖t n • x‖ + ‖r • (y : EucSpace d)‖ := norm_sub_le _ _
      _ = t n * r + r := by rw [norm_smul, Real.norm_of_nonneg (by linarith [ht1 n]), hx, hry]
      _ ≤ 3 * r := by nlinarith [ht2 n]
  -- `𝒢(t_n x - rω)` increases with `n`
  have hmono : ∀ y : sphere (0 : EucSpace d) 1, Monotone fun n => contGreen d (t n • x - r • (y : EucSpace d)) :=
    fun y n n' hnn => contGreen_le_of_norm_le hd (norm_pos_iff.2 (hne n' y))
      (norm_smul_sub_le_norm_smul_sub hx (hry y) (ht1 n').le (htanti hnn))
  -- the pole `rω = x` is a null set
  have hnull := ae_smul_ne hd hr x
  -- convergence off the pole
  have hlim : ∀ y : sphere (0 : EucSpace d) 1, r • (y : EucSpace d) ≠ x →
      Tendsto (fun n => contGreen d (t n • x - r • (y : EucSpace d))) atTop
        (𝓝 (contGreen d (x - r • (y : EucSpace d)))) := by
    intro y hy
    have hc : ContinuousAt (contGreen d) (x - r • (y : EucSpace d)) :=
      continuousOn_contGreen.continuousAt (isOpen_compl_singleton.mem_nhds (by
        rw [mem_compl_singleton_iff, sub_ne_zero]
        exact hy.symm))
    have h1 := (htlim.smul_const x).sub_const (r • (y : EucSpace d))
    rw [one_smul] at h1
    exact hc.tendsto.comp h1
  have hFmeas : Measurable fun y : sphere (0 : EucSpace d) 1 => contGreen d (x - r • (y : EucSpace d)) :=
    (Continuum.GreenIntegrable.measurable_contGreen _).comp
      (by fun_prop : Continuous fun y : sphere (0 : EucSpace d) 1 => x - r • (y : EucSpace d)).measurable
  -- the monotone convergence theorem
  have hMCT := lintegral_tendsto_of_tendsto_of_monotone (μ := unitSphereMeasure d)
    (f := fun n (y : sphere (0 : EucSpace d) 1) => ENNReal.ofReal (contGreen d (t n • x - r • (y : EucSpace d)) - m))
    (F := fun y : sphere (0 : EucSpace d) 1 => ENNReal.ofReal (contGreen d (x - r • (y : EucSpace d)) - m))
    (fun n => ((hintn n).aestronglyMeasurable.aemeasurable.sub_const m).ennreal_ofReal)
    (Eventually.of_forall fun y n n' hnn => ENNReal.ofReal_le_ofReal (sub_le_sub_right (hmono y hnn) m))
    (by
      filter_upwards [hnull] with y hy
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((hlim y hy).sub_const m))
  have hlf : ∀ n, ∫⁻ y, ENNReal.ofReal (contGreen d (t n • x - r • (y : EucSpace d)) - m) ∂unitSphereMeasure d =
      ENNReal.ofReal ((unitSphereMeasure d).real univ * (contGreen d (t n • x) - m)) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (f := fun y : sphere (0 : EucSpace d) 1 => contGreen d (t n • x - r • (y : EucSpace d)) - m)
      ((hintn n).sub (integrable_const m)) (Eventually.of_forall fun y => sub_nonneg.2 (hpos n y)),
      integral_sub (hintn n) (integrable_const m), hvaln n, integral_const, smul_eq_mul, mul_sub]
  have hGlim : Tendsto (fun n => contGreen d (t n • x)) atTop (𝓝 (contGreen d x)) := by
    have hc : ContinuousAt (contGreen d) x := continuousOn_contGreen.continuousAt (isOpen_compl_singleton.mem_nhds hx0)
    have h1 := htlim.smul_const x
    rw [one_smul] at h1
    exact hc.tendsto.comp h1
  have hF : ∫⁻ y, ENNReal.ofReal (contGreen d (x - r • (y : EucSpace d)) - m) ∂unitSphereMeasure d =
      ENNReal.ofReal ((unitSphereMeasure d).real univ * (contGreen d x - m)) := by
    have h2 : Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (contGreen d (t n • x - r • (y : EucSpace d)) - m)
        ∂unitSphereMeasure d) atTop (𝓝 (ENNReal.ofReal ((unitSphereMeasure d).real univ * (contGreen d x - m)))) := by
      simp_rw [hlf]
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((hGlim.sub_const m).const_mul _)
    exact tendsto_nhds_unique hMCT h2
  -- integrability and the value
  have hgnn : ∀ᵐ (y : sphere (0 : EucSpace d) 1) ∂(unitSphereMeasure d),
      0 ≤ contGreen d (x - r • (y : EucSpace d)) - m := by
    filter_upwards [hnull] with y hy
    refine sub_nonneg.2 (hm _ (sub_ne_zero.2 hy.symm) ?_)
    calc ‖x - r • (y : EucSpace d)‖ ≤ ‖x‖ + ‖r • (y : EucSpace d)‖ := norm_sub_le _ _
      _ = r + r := by rw [hx, hry]
      _ ≤ 3 * r := by linarith
  exact integrable_and_average_of_lintegral hSpos hFmeas hgnn (hm x hx0 (by rw [hx]; linarith)) hF

/-! ### The lemma -/

/-- `l.newtonshell` (lines 992-1000), integrability: for `d ≥ 2`, `r > 0` and every `x`, `ω ↦ 𝒢(x - rω)` is integrable
on the unit sphere (continuous for `|x| ≠ r`; line 1024 for `|x| = r`). -/
theorem integrable_contGreen_sub_smul (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (x : EucSpace d) :
    Integrable (fun y : sphere (0 : EucSpace d) 1 => contGreen d (x - r • (y : EucSpace d))) (unitSphereMeasure d) := by
  by_cases h : ‖x‖ = r
  · exact (integrable_and_average_of_norm_eq hd hr h).1
  · exact (continuous_contGreen_sub_smul hr.le h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `l.newtonshell` (lines 992-1000), Newton's shell theorem: for `d ≥ 2`, `r > 0` and `w` with `|w| = r` (the book's
`r𝐞_1`), `⨍_S 𝒢(x - rω) dS(ω)` is `𝒢(w)` for `|x| < r` and `𝒢(x)` for `|x| ≥ r`. -/
theorem average_contGreen_sub_smul (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (x : EucSpace d) {w : EucSpace d}
    (hw : ‖w‖ = r) :
    ⨍ y, contGreen d (x - r • (y : EucSpace d)) ∂unitSphereMeasure d =
      if ‖x‖ < r then contGreen d w else contGreen d x := by
  rcases lt_trichotomy ‖x‖ r with h | h | h
  · rw [if_pos h]
    exact average_contGreen_of_norm_lt hd hr h hw
  · rw [if_neg (by rw [h]; exact lt_irrefl r)]
    exact (integrable_and_average_of_norm_eq hd hr h).2
  · rw [if_neg (not_lt.2 h.le)]
    exact average_contGreen_of_lt hd hr h

/-- Newton's shell theorem for the sphere `∂𝔹(c, r)` about any centre `c` (`l.newtonshell` translated by `c`; the
translation step of line 1038), integrability: `ω ↦ 𝒢(x - (c + rω))` is integrable on the unit sphere. -/
theorem integrable_contGreen_sub_sphere (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (c x : EucSpace d) :
    Integrable (fun y : sphere (0 : EucSpace d) 1 => contGreen d (x - (c + r • (y : EucSpace d))))
      (unitSphereMeasure d) := by
  simpa only [sub_add_eq_sub_sub] using integrable_contGreen_sub_smul hd hr (x - c)

/-- Newton's shell theorem for the sphere `∂𝔹(c, r)` about any centre `c` (`l.newtonshell` translated by `c`; line
1038): `avg_r[𝒢(x - ·)](c)` is `𝒢(w)` (any `|w| = r`) for `|x - c| < r` and `𝒢(x - c)` for `|x - c| ≥ r`. -/
theorem sphereAvg_contGreen_sub (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (c x : EucSpace d) {w : EucSpace d}
    (hw : ‖w‖ = r) :
    sphereAvg (fun z => contGreen d (x - z)) c r = if ‖x - c‖ < r then contGreen d w else contGreen d (x - c) := by
  simp only [sphereAvg, sub_add_eq_sub_sub]
  exact average_contGreen_sub_smul hd hr (x - c) hw

/-! ### `c.greensuperharmonic` (lines 1031-1042) -/

/-- The library's value `𝒢(0) = 0` (the book sets `𝒢(0) = +∞`, line 977): `log 0 = 0` and `0^{2-d} = 0` for `d ≠ 2`. -/
theorem contGreen_zero : contGreen d 0 = 0 := by
  unfold contGreen
  split_ifs with h
  · simp
  · rw [norm_zero, Real.zero_rpow, mul_zero]
    intro h'
    apply h
    have : (d : ℝ) = 2 := by linarith
    exact_mod_cast this

/-- FILL (the condition `u ∈ L¹(W)` of `d.superharmonic`, lines 157-159, for `y ↦ 𝒢(x - y)`; the book does not prove it):
`𝒢` is integrable on every ball `𝔹(0, R)`. In polar coordinates (`integrableOn_fun_norm_addHaar`) the radial integrand
`ρ^{d-1} 𝒢(ρ𝐞_1)` is `-(1/2π) ρ log ρ` for `d = 2` and `a_d ρ` for `d ≥ 3`, both continuous on `[0, R]`.
The same fact is proved again, by Mathlib's `integrableOn_ball_of_norm_le_rpow`, as `GreenIntegrable.integrableOn_ball_contGreen`
(`Continuum/GreenIntegrable.lean`). -/
theorem integrableOn_contGreen_ball (hd : 2 ≤ d) (R : ℝ) : IntegrableOn (contGreen d) (ball (0 : EucSpace d) R) := by
  haveI := nontrivial_eucSpace (by omega : 1 ≤ d)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun ρ : ℝ =>
      if d = 2 then -(1 / (2 * Real.pi)) * Real.log ρ else greenConstAd d * ρ ^ (2 - (d : ℝ)) := ⟨_, rfl⟩
  have hG : contGreen d = fun w : EucSpace d => f ‖w‖ := by
    rw [hf]
    rfl
  have hfr : Module.finrank ℝ (EucSpace d) = d := finrank_euclideanSpace_fin
  rw [hG, integrableOn_fun_norm_addHaar volume, hfr]
  by_cases h : d = 2
  · have hc : ContinuousOn (fun ρ : ℝ => -(1 / (2 * Real.pi)) * (ρ * Real.log ρ)) (Icc 0 R) :=
      (continuous_const.mul Real.continuous_mul_log).continuousOn
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun ρ _ => ?_) measurableSet_Ioo
    simp only [hf, if_pos h, smul_eq_mul]
    rw [h, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    ring
  · have hc : ContinuousOn (fun ρ : ℝ => greenConstAd d * ρ) (Icc 0 R) := by fun_prop
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun ρ hρ => ?_) measurableSet_Ioo
    simp only [hf, if_neg h, smul_eq_mul]
    have hexp : ((d - 1 : ℕ) : ℝ) + (2 - (d : ℝ)) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast
      ring
    rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hρ.1, hexp, Real.rpow_one]

/-- FILL (as `integrableOn_contGreen_ball`): `y ↦ 𝒢(x - y)` is integrable on every ball `𝔹(z, R)` (translate by `x`;
`𝔹(z, R) ⊂ 𝔹(x, |x - z| + R)`). -/
theorem integrableOn_contGreen_sub_ball (hd : 2 ≤ d) (x z : EucSpace d) (R : ℝ) :
    IntegrableOn (fun y => contGreen d (x - y)) (ball z R) := by
  have h0 := (integrable_indicator_iff measurableSet_ball).2 (integrableOn_contGreen_ball hd (‖x - z‖ + R))
  have h1 := h0.comp_sub_right x
  have h2 : (fun y => (ball (0 : EucSpace d) (‖x - z‖ + R)).indicator (contGreen d) (y - x)) =
      (ball x (‖x - z‖ + R)).indicator (fun y => contGreen d (x - y)) := by
    funext y
    show (ball (0 : EucSpace d) (‖x - z‖ + R)).indicator (contGreen d) (y - x) =
      (ball x (‖x - z‖ + R)).indicator (fun y => contGreen d (x - y)) y
    have hmem : y - x ∈ ball (0 : EucSpace d) (‖x - z‖ + R) ↔ y ∈ ball x (‖x - z‖ + R) := by
      rw [mem_ball_zero_iff, mem_ball, dist_eq_norm]
    by_cases hy : y ∈ ball x (‖x - z‖ + R)
    · rw [indicator_of_mem (hmem.2 hy), indicator_of_mem hy]
      exact contGreen_congr_norm (norm_sub_rev _ _)
    · rw [indicator_of_notMem (fun h => hy (hmem.1 h)), indicator_of_notMem hy]
  rw [h2, integrable_indicator_iff measurableSet_ball] at h1
  refine h1.mono_set fun y hy => ?_
  rw [mem_ball, dist_eq_norm] at hy ⊢
  calc ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := norm_sub_le_norm_sub_add_norm_sub y z x
    _ < ‖x - z‖ + R := by rw [norm_sub_rev z x]; linarith

/-- FILL (`eq:mixtureofspheres`, lines 327-333, first line, for `u ∈ L¹(𝔹(x, R))`; the library's
`setIntegral_ball_polar` asks `u` continuous on `𝔹̄(x, R)`, which `𝒢(x - ·)` is not): `∫_{𝔹(x, R)} u =
d ω_d ∫_0^R ρ^{d-1} avg_ρ u(x) dρ`, the integrand being integrable on `(0, R)`. The proof is that of
`setIntegral_ball_polar` (polar coordinates for `1_{𝔹(x, R)} u(x + ·)`, `integral_polar`), with the integrability of
`u` on the ball as hypothesis. -/
theorem setIntegral_ball_polar_of_integrableOn (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ}
    (hIu : IntegrableOn u (ball x R)) :
    IntegrableOn (fun ρ : ℝ => ρ ^ (d - 1) * sphereAvg u x ρ) (Ioo 0 R) ∧
    ∫ y in ball x R, u y = (d * unitBallVolume d) * ∫ ρ in Ioo 0 R, ρ ^ (d - 1) * sphereAvg u x ρ := by
  have hc : (d : ℝ) * unitBallVolume d ≠ 0 := (mul_pos (Nat.cast_pos.2 hd) (GreenContinuum.unitBallVolume_pos d)).ne'
  have hI : Integrable ((ball x R).indicator u) := (integrable_indicator_iff measurableSet_ball).2 hIu
  set g : EucSpace d → ℝ := fun z => (ball x R).indicator u (x + z) with hg
  have hgint : Integrable g := hI.comp_add_left x
  obtain ⟨hint, heq⟩ := integral_polar hd hgint
  have hgball : ∫ z, g z = ∫ y in ball x R, u y := by
    rw [hg, integral_add_left_eq_self (fun z => (ball x R).indicator u z) x]
    exact integral_indicator measurableSet_ball
  have hinner : ∀ ρ ∈ Ioi (0 : ℝ), ρ ^ (d - 1) * ∫ y, g (ρ • (y : EucSpace d)) ∂(unitSphereMeasure d) =
      (Iio R).indicator (fun ρ : ℝ => (d * unitBallVolume d) * (ρ ^ (d - 1) * sphereAvg u x ρ)) ρ := by
    intro ρ hρ
    have hρ0 : 0 ≤ ρ := le_of_lt hρ
    by_cases hρR : ρ < R
    · rw [indicator_of_mem (show ρ ∈ Iio R from hρR)]
      have : ∀ y : sphere (0 : EucSpace d) 1, g (ρ • (y : EucSpace d)) = u (x + ρ • (y : EucSpace d)) := by
        intro y
        simp only [hg]
        rw [indicator_of_mem ((add_smul_mem_ball_iff hρ0 y).2 hρR)]
      simp_rw [this]
      rw [integral_sphere_eq_mul_sphereAvg hd]
      ring
    · rw [indicator_of_notMem (show ρ ∉ Iio R from hρR)]
      have : ∀ y : sphere (0 : EucSpace d) 1, g (ρ • (y : EucSpace d)) = 0 := by
        intro y
        simp only [hg]
        rw [indicator_of_notMem (fun h => hρR ((add_smul_mem_ball_iff hρ0 y).1 h))]
      simp_rw [this]
      simp
  refine ⟨?_, ?_⟩
  · have h1 := (integrableOn_congr_fun hinner measurableSet_Ioi).1 hint
    have h2 : IntegrableOn (fun ρ : ℝ => (d * unitBallVolume d) * (ρ ^ (d - 1) * sphereAvg u x ρ)) (Iio R)
        (volume.restrict (Ioi 0)) := (integrable_indicator_iff measurableSet_Iio).1 h1
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi] at h2
    have h3 := h2.const_mul ((d * unitBallVolume d : ℝ)⁻¹)
    refine Integrable.congr h3 (.of_forall fun ρ => ?_)
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · rw [← hgball, heq, setIntegral_congr_fun measurableSet_Ioi hinner,
      setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul]

/-- Line 1041, "From `eq:mixtureofspheres` we conclude that `Avg_r[𝒢(x - ·)](z) ≤ 𝒢(x - z)`", for `u ∈ L¹(𝔹(x, R))`
(FILL: the form of `ballAvg_le_of_sphereAvg_le` without continuity, from `setIntegral_ball_polar_of_integrableOn`): if
`avg_ρ u(x) ≤ c` for `0 < ρ < R`, then `⨍_{𝔹(x, R)} u ≤ c`. -/
theorem ballAvg_le_of_sphereAvg_le_of_integrableOn (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ}
    (hR : 0 < R) (hIu : IntegrableOn u (ball x R)) {c : ℝ} (h : ∀ ρ ∈ Ioo 0 R, sphereAvg u x ρ ≤ c) :
    ⨍ y in ball x R, u y ≤ c := by
  have hω := GreenContinuum.unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hRd : 0 < R ^ d := pow_pos hR d
  have hω' := hω.ne'
  have hd0' := hd0.ne'
  have hRd' := hRd.ne'
  obtain ⟨hint, heq⟩ := setIntegral_ball_polar_of_integrableOn hd hIu
  have hint2 : IntegrableOn (fun ρ : ℝ => ρ ^ (d - 1) * c) (Ioo 0 R) := by
    have : ContinuousOn (fun ρ : ℝ => ρ ^ (d - 1) * c) (Icc 0 R) := by fun_prop
    exact (this.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hle : ∫ ρ in Ioo 0 R, ρ ^ (d - 1) * sphereAvg u x ρ ≤ ∫ ρ in Ioo 0 R, ρ ^ (d - 1) * c := by
    refine setIntegral_mono_on hint hint2 measurableSet_Ioo fun ρ hρ => ?_
    exact mul_le_mul_of_nonneg_left (h ρ hρ) (pow_nonneg hρ.1.le _)
  rw [integral_mul_const, integral_Ioo_pow_pred hd R hR.le] at hle
  rw [setAverage_eq, measureReal_ball_eq x hR, heq, smul_eq_mul]
  calc (unitBallVolume d * R ^ d)⁻¹ * ((d * unitBallVolume d) * ∫ ρ in Ioo 0 R, ρ ^ (d - 1) * sphereAvg u x ρ)
      ≤ (unitBallVolume d * R ^ d)⁻¹ * ((d * unitBallVolume d) * (R ^ d / d * c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (mul_pos hd0 hω).le)
          (inv_pos.2 (mul_pos hω hRd)).le
    _ = c := by field_simp

/-- Lines 1037-1041: for `a ≠ x` and `s > 0`, `avg_s[𝒢(x - ·)](a) = ⨍_{∂𝔹(0, s)} 𝒢(x - a - y) dS(y) ≤ 𝒢(x - a)`. "By
Lemma `l.newtonshell`" (`sphereAvg_contGreen_sub`, the sphere about the centre `a`), the average is `𝒢(w)`, `|w| = s`,
when `|x - a| < s`, and `𝒢(x - a)` otherwise; "here we have used the fact that `𝒢(w)` is decreasing in `|w|`"
(`contGreen_le_of_norm_le`). -/
theorem sphereAvg_contGreen_sub_le (hd : 2 ≤ d) {x a : EucSpace d} (hxa : a ≠ x) {s : ℝ} (hs : 0 < s) :
    sphereAvg (fun z => contGreen d (x - z)) a s ≤ contGreen d (x - a) := by
  haveI := nontrivial_eucSpace (by omega : 1 ≤ d)
  obtain ⟨w, hw⟩ := exists_norm_eq (EucSpace d) hs.le
  rw [sphereAvg_contGreen_sub hd hs a x hw]
  split_ifs with h
  · exact contGreen_le_of_norm_le hd (norm_pos_iff.2 (sub_ne_zero.2 hxa.symm)) (by rw [hw]; exact h.le)
  · exact le_rfl

/-- `c.greensuperharmonic` (lines 1031-1042): for `d ≥ 2` and `x ∈ ℝ^d`, `y ↦ 𝒢(x - y)`, with the value `+∞` at `y = x`
(line 977), is superharmonic in `ℝ^d`; `u` is any function with `u(x) = +∞` and `u(y) = 𝒢(x - y)` for `y ≠ x`. For
every ball `𝔹(a, ρ)`, `Avg_ρ u(a) ≤ u(a)`: trivially if `a = x`; otherwise `avg_s[𝒢(x - ·)](a) ≤ 𝒢(x - a)` for every
`s > 0` (lines 1037-1041, `sphereAvg_contGreen_sub_le`) and `eq:mixtureofspheres` (line 1041,
`ballAvg_le_of_sphereAvg_le_of_integrableOn`). FILL: `u ∈ L¹` of every ball (`integrableOn_contGreen_sub_ball`; the real
part of `u` is `𝒢(x - ·)` everywhere, `contGreen_zero`) and `u` is finite off the Lebesgue null set `{x}`. -/
theorem isSuperharmonicOn_contGreen_sub (hd : 2 ≤ d) (x : EucSpace d) {u : EucSpace d → EReal} (hux : u x = ⊤)
    (hu : ∀ y, y ≠ x → u y = contGreen d (x - y)) : IsSuperharmonicOn (univ : Set (EucSpace d)) u := by
  haveI := nontrivial_eucSpace (by omega : 1 ≤ d)
  have hreal : ∀ y, (u y).toReal = contGreen d (x - y) := fun y => by
    by_cases h : y = x
    · rw [h, hux, EReal.toReal_top, sub_self, contGreen_zero]
    · rw [hu y h, EReal.toReal_coe]
  refine ⟨fun y _ => ?_, fun z _ => ?_⟩
  · by_cases h : y = x
    · rw [h, hux]
      simp
    · rw [hu y h]
      exact EReal.coe_ne_bot _
  · refine ⟨ball z 1, ball_mem_nhds z one_pos, ⟨?_, ?_⟩, ?_⟩
    · have hx : ∀ᵐ y ∂(volume : Measure (EucSpace d)), y ≠ x := by
        rw [ae_iff]
        simp
      filter_upwards [ae_restrict_of_ae hx] with y hy
      rw [hu y hy]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    · simp only [hreal]
      exact integrableOn_contGreen_sub_ball hd x z 1
    · intro a ρ hρ _
      by_cases ha : a = x
      · rw [ha, hux]
        exact le_top
      · rw [hu a ha]
        apply EReal.coe_le_coe_iff.2
        simp only [eBallAvg, hreal]
        exact ballAvg_le_of_sphereAvg_le_of_integrableOn (by omega) hρ (integrableOn_contGreen_sub_ball hd x a ρ)
          fun s hs => sphereAvg_contGreen_sub_le hd ha hs.1

end LaplacianGrowth.Continuum.NewtonShell

/-! Moved from `Continuum/DiscontinuousExample.lean` (shared by several modules). -/

namespace LaplacianGrowth.Continuum.DiscontinuousExample

noncomputable section

open MeasureTheory Filter Topology Set Metric
variable {d : ℕ}

/-- `𝒢(x - w) = 𝒢(w - x)` (`𝒢` is a function of `|x - w|`, 65beea4 lines 971-976). -/
theorem contGreen_sub_comm (x w : EucSpace d) : contGreen d (x - w) = contGreen d (w - x) :=
  NewtonShell.contGreen_congr_norm (norm_sub_rev x w)

end

end LaplacianGrowth.Continuum.DiscontinuousExample
