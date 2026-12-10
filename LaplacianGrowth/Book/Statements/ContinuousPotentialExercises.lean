import LaplacianGrowth.Continuum.SphereMeasureSmoothing

/-!
# Statements: two exercises of `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

Exercises `x.spherical-measure-smoothing` (lines 2233-2245) and `x.rotation-invariant-sphere-measure` (lines
2248-2253), on Borel probability measures on the unit sphere of `ℝ^d`. Objects of the library: `EucSpace d`, the surface
measure `unitSphereMeasure d` of the unit sphere (a measure on the subtype `Metric.sphere (0 : EucSpace d) 1`, of total
mass `d ω_d`), the measure `μ_r` (`SphereMeasureSmoothing.sphericalSmoothing`) and the map `y ↦ Qy` of the sphere
(`Poisson.sphereEquiv`).
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.spherical-measure-smoothing` (65beea4 lines 2233-2245): "Let `μ` be a Borel probability measure on
`∂𝔹(0, 1) ⊂ ℝ^d`. Define, for `r > 0` and every Borel set `A` on the sphere,
`μ_r(A) ≔ ∫_A μ(𝔹(x, r)) / S(𝔹(x, r) ∩ ∂𝔹(0, 1)) dS(x)`, where `S` is the surface measure on the sphere. Show that
`μ_r` converges weakly to `μ` as `r → 0`."
Readings: `μ` is a probability measure on the subtype `Metric.sphere (0 : EucSpace d) 1` with its Borel σ-algebra; `S`
is `unitSphereMeasure d`; `μ_r` is `SphereMeasureSmoothing.sphericalSmoothing μ r`, the measure with density
`x ↦ μ(𝔹(x, r)) / S(𝔹(x, r) ∩ ∂𝔹(0, 1))` with respect to `S`, where both balls are the ball `Metric.ball x r` of the
sphere (the distance of the sphere is the distance of `ℝ^d`), and the quotient is taken in `[0, ∞]`. Weak convergence:
for every continuous `φ` on the sphere (the sphere is compact, so `φ` is bounded), `∫ φ dμ_r → ∫ φ dμ` as `r ↓ 0`. The
statement includes that each `μ_r`, `r > 0`, is a probability measure, which the solution proves
(`chapter-solutions.tex` lines 313-314). Every `d` is included: for `d = 0` the sphere is empty and there is no `μ`; for
`d = 1` the sphere is the two points `±1`, each of surface measure `1`, and `μ_r = μ` for `r ≤ 2`.
Sanity: for `μ` the point mass at a point `y` of the sphere, `μ_r` is the normalized restriction of `S` to
`𝔹(y, r) ∩ ∂𝔹(0, 1)`, and `∫ φ dμ_r` is the average of `φ` over this set, which tends to `φ(y)`. -/
def x_spherical_measure_smoothing : Prop :=
  ∀ d : ℕ, ∀ μ : Measure (Metric.sphere (0 : EucSpace d) 1), IsProbabilityMeasure μ →
    (∀ r : ℝ, 0 < r → IsProbabilityMeasure (SphereMeasureSmoothing.sphericalSmoothing μ r)) ∧
    ∀ φ : Metric.sphere (0 : EucSpace d) 1 → ℝ, Continuous φ →
      Tendsto (fun r : ℝ => ∫ x, φ x ∂(SphereMeasureSmoothing.sphericalSmoothing μ r)) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂μ))

/-- `x.rotation-invariant-sphere-measure` (65beea4 lines 2248-2253): "Let `d ≥ 2` and let `μ` be a Borel probability
measure on the sphere `∂𝔹(0, 1)`. Show that if `μ` is rotationally invariant, then `μ` is the normalized surface
measure on the sphere."
Readings: `μ` is a probability measure on the subtype `Metric.sphere (0 : EucSpace d) 1`; a rotation is a linear
isometry `Q` of `ℝ^d` of determinant `1` (reflections are not included), and `μ` is rotationally invariant when its
image under `y ↦ Qy` (`Poisson.sphereEquiv Q`) is `μ`, for every rotation `Q`; the normalized surface measure is
`(d ω_d)⁻¹ S`, with `S = unitSphereMeasure d` of total mass `d ω_d` (`unitSphereMeasure_univ`) and
`ω_d = unitBallVolume d`.
Sanity: the normalized surface measure is a rotationally invariant probability measure
(`Poisson.measurePreserving_sphereEquiv`), so the statement says it is the only one; for `d = 2` the rotations are the
maps `z ↦ cz`, `|c| = 1`, of `ℂ = ℝ²`. For `d = 1` the only rotation is the identity, and the statement would not hold
(a point mass at `1`). -/
def x_rotation_invariant_sphere_measure : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ μ : Measure (Metric.sphere (0 : EucSpace d) 1), IsProbabilityMeasure μ →
    (∀ Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d, LinearMap.det (Q.toLinearEquiv : EucSpace d →ₗ[ℝ] EucSpace d) = 1 →
      μ.map (Poisson.sphereEquiv Q) = μ) →
    μ = ENNReal.ofReal (((d : ℝ) * unitBallVolume d)⁻¹) • unitSphereMeasure d

end LaplacianGrowth.Book.Statement
