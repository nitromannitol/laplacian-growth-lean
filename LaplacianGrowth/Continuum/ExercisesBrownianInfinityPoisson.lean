import LaplacianGrowth.Continuum.Brownian.HarmonicExitStep
import LaplacianGrowth.Continuum.Harnack

/-!
# The Poisson integral (eq:2dimPois) on the unit disk of `ℂ`

`chapter-continuous-potential-theory.tex` (book pin `65beea4`), lines 556-561: "In the plane, identify `ℝ²` with `ℂ` ...
the Poisson integral of `F` becomes (eq:2dimPois)". The solution of `x.harmonic-measure-infinity` (lines 1424-1430)
uses the Poisson integral of a continuous function on the unit circle, Theorem `t.poisson` (harmonic in the disk,
boundary values) and its value at `0` (the average over the circle). The library has `t.poisson` on `ℝ^d`
(`Poisson.poissonIntegral`, `Poisson.isMVHarmonicOn_poissonIntegral`, `Poisson.tendsto_poissonIntegral`); here it is
read on `ℂ` through the identification `Planar.planarEquiv : ℂ ≃ ℝ²` (FILL: the identification of line 556).

* `diskPoisson g`: the Poisson integral of `g` restricted to the unit circle;
* `isMVHarmonicOn_diskPoisson`, `tendsto_diskPoisson`: `t.poisson`;
* `abs_diskPoisson_le`: FILL, the Poisson integral of data bounded by `C` is bounded by `C` (the kernel is positive
  with average `1`);
* `diskPoisson_zero`: FILL, the value at `0` is the average over the circle (`P(0, y) = 1`).
-/

open MeasureTheory Filter Topology Metric Set
open scoped Real

namespace LaplacianGrowth.Continuum.ExercisesBrownianInfinity

open LaplacianGrowth.Continuum.Brownian

/-- The data on the unit sphere of `ℝ²` given by a function `g` on `ℂ`. -/
noncomputable def sphereData (g : ℂ → ℝ) (y : sphere (0 : EucSpace 2) 1) : ℝ := g (Planar.planarEquiv.symm y)

/-- (eq:2dimPois), line 557: the Poisson integral in the unit disk of `ℂ` of the restriction of `g` to the unit circle,
read through `Planar.planarEquiv`. -/
noncomputable def diskPoisson (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  Poisson.poissonIntegral (sphereData g) (Planar.planarEquiv z)

theorem planarEquiv_symm_mem_sphere (y : sphere (0 : EucSpace 2) 1) :
    Planar.planarEquiv.symm (y : EucSpace 2) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere y]

theorem integrable_sphereData {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) {C : ℝ}
    (hb : ∀ y ∈ sphere (0 : ℂ) 1, |g y| ≤ C) : Integrable (sphereData g) (unitSphereMeasure 2) := by
  have hc : Continuous (sphereData g) :=
    hg.comp_continuous (Planar.planarEquiv.symm.continuous.comp continuous_subtype_val)
      planarEquiv_symm_mem_sphere
  exact Integrable.of_bound hc.aestronglyMeasurable C
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb _ (planarEquiv_symm_mem_sphere y))

theorem image_ball_planarEquiv : Planar.planarEquiv '' ball (0 : ℂ) 1 = ball (0 : EucSpace 2) 1 := by
  rw [LinearIsometryEquiv.image_ball, map_zero]

/-- Theorem `t.poisson` (lines 493-536) on `ℂ`: the Poisson integral is harmonic in the unit disk. -/
theorem isMVHarmonicOn_diskPoisson {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) {C : ℝ}
    (hb : ∀ y ∈ sphere (0 : ℂ) 1, |g y| ≤ C) : IsMVHarmonicOn (ball (0 : ℂ) 1) (diskPoisson g) := by
  rw [← Planar.isMVHarmonicOn_planarEquiv_image_iff, image_ball_planarEquiv]
  have e : diskPoisson g ∘ Planar.planarEquiv.symm = Poisson.poissonIntegral (sphereData g) := by
    funext x
    simp [diskPoisson]
  rw [e]
  exact Poisson.isMVHarmonicOn_poissonIntegral (by norm_num) (integrable_sphereData hg hb)

/-- Theorem `t.poisson` on `ℂ`: the Poisson integral tends to `g(y)` as `z → y` within the disk, for `|y| = 1`. -/
theorem tendsto_diskPoisson {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) {C : ℝ}
    (hb : ∀ y ∈ sphere (0 : ℂ) 1, |g y| ≤ C) {y : ℂ} (hy : y ∈ sphere (0 : ℂ) 1) :
    Tendsto (diskPoisson g) (𝓝[ball (0 : ℂ) 1] y) (𝓝 (g y)) := by
  set e := Planar.planarEquiv
  have hy' : e y ∈ sphere (0 : EucSpace 2) 1 := by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 hy
  have hc : Continuous (sphereData g) :=
    hg.comp_continuous (e.symm.continuous.comp continuous_subtype_val) planarEquiv_symm_mem_sphere
  have h := Poisson.tendsto_poissonIntegral (by norm_num) (integrable_sphereData hg hb) (y₀ := ⟨e y, hy'⟩)
    hc.continuousAt
  have hval : sphereData g ⟨e y, hy'⟩ = g y := by simp [sphereData, e]
  rw [hval] at h
  have hmaps : MapsTo e (ball (0 : ℂ) 1) (ball (0 : EucSpace 2) 1) := fun z hz => by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.1 hz
  exact h.comp (e.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps)

/-- FILL: the Poisson integral of data bounded by `C` on the circle is bounded by `C` in the disk (the kernel is
positive, `poissonKernel_pos`, and has average `1`, `Poisson.poissonIntegral_one`). -/
theorem abs_diskPoisson_le {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) {C : ℝ}
    (hb : ∀ y ∈ sphere (0 : ℂ) 1, |g y| ≤ C) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : |diskPoisson g z| ≤ C := by
  set e := Planar.planarEquiv
  have hx : e z ∈ ball (0 : EucSpace 2) 1 := by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.1 hz
  have hint := integrable_sphereData hg hb
  have hP : ∀ y : sphere (0 : EucSpace 2) 1, 0 < poissonKernel (e z) (y : EucSpace 2) := fun y =>
    poissonKernel_pos (mem_ball_zero_iff.1 hx) (norm_eq_of_mem_sphere y)
  have hconst : Integrable (fun _ : sphere (0 : EucSpace 2) 1 => C) (unitSphereMeasure 2) :=
    integrable_const C
  have hI1 := Poisson.integrable_poissonKernel_mul hint hx
  have hI2 := Poisson.integrable_poissonKernel_mul hconst hx
  have hI3 := Poisson.integrable_poissonKernel_mul hconst.neg hx
  have hone : ⨍ y, poissonKernel (e z) (y : EucSpace 2) * C ∂unitSphereMeasure 2 = C := by
    have h1 := Poisson.poissonIntegral_one (d := 2) (by norm_num) hx
    unfold Poisson.poissonIntegral at h1
    simp only [mul_one, average_eq, smul_eq_mul] at h1
    simp only [average_eq, smul_eq_mul, integral_mul_const]
    rw [← mul_assoc, h1, one_mul]
  have hneg : ⨍ y, poissonKernel (e z) (y : EucSpace 2) * -C ∂unitSphereMeasure 2 = -C := by
    have h1 := Poisson.poissonIntegral_one (d := 2) (by norm_num) hx
    unfold Poisson.poissonIntegral at h1
    simp only [mul_one, average_eq, smul_eq_mul] at h1
    simp only [average_eq, smul_eq_mul, integral_mul_const]
    rw [← mul_assoc, h1, one_mul]
  rw [abs_le]
  constructor
  · rw [← hneg]
    exact Harnack.average_mono_sphere hI3 hI1 fun y =>
      mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hb _ (planarEquiv_symm_mem_sphere y))) (hP y).le
  · rw [← hone]
    exact Harnack.average_mono_sphere hI1 hI2 fun y =>
      mul_le_mul_of_nonneg_left (le_of_abs_le (hb _ (planarEquiv_symm_mem_sphere y))) (hP y).le

/-- FILL (solution line 1432, "`u(0)`, the average of `h` over `∂D`"): the Poisson integral at `0` is the average of `g`
over the unit circle (`P(0, y) = 1`, `poissonKernel_zero_left`; the average over the sphere of `ℝ²` is the circle
average, `sphereAvg_planarEquiv_eq_circleAverage`). -/
theorem diskPoisson_zero {g : ℂ → ℝ} (hgm : Measurable g) : diskPoisson g 0 = Real.circleAverage g 0 1 := by
  rw [← sphereAvg_planarEquiv_eq_circleAverage hgm 0 1]
  unfold diskPoisson Poisson.poissonIntegral sphereAvg
  rw [map_zero]
  congr 1
  funext y
  rw [poissonKernel_zero_left (norm_eq_of_mem_sphere y), one_mul, zero_add, one_smul]
  rfl

/-- FILL (solution line 1432, "which tends as `|z| → ∞` to `u(0)`"): the Poisson integral is continuous at `0`, being
harmonic in the disk. -/
theorem continuousAt_diskPoisson_zero {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) {C : ℝ}
    (hb : ∀ y ∈ sphere (0 : ℂ) 1, |g y| ≤ C) : ContinuousAt (diskPoisson g) 0 :=
  (continuousOn_of_isMVHarmonicOn isOpen_ball (isMVHarmonicOn_diskPoisson hg hb)).continuousAt
    (ball_mem_nhds 0 one_pos)

end LaplacianGrowth.Continuum.ExercisesBrownianInfinity
