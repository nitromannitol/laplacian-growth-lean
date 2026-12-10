import LaplacianGrowth.Continuum.SphereMeasureSmoothing
import LaplacianGrowth.Book.Statements.ContinuousPotentialExercises

/-!
# `chapter-continuous-potential-theory.tex` (book pin `65beea4`), two exercises on measures on the sphere

Exercises `x.spherical-measure-smoothing` (lines 2233-2245) and `x.rotation-invariant-sphere-measure` (lines
2248-2253), proved from the library (`LaplacianGrowth.Continuum.SphereMeasureSmoothing`) by the two solutions of
`chapter-solutions.tex` (lines 289-315 and 317-324).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.spherical-measure-smoothing` (65beea4 lines 2233-2245; Solution `spherical-measure-smoothing`,
`chapter-solutions.tex` lines 289-315): for a Borel probability measure `μ` on the sphere `∂𝔹(0, 1) ⊂ ℝ^d`, each `μ_r`,
`r > 0`, is a probability measure (`SphereMeasureSmoothing.isProbabilityMeasure_sphericalSmoothing`, lines 313-314) and
`μ_r` converges weakly to `μ` as `r → 0` (`SphereMeasureSmoothing.tendsto_integral_sphericalSmoothing`, lines
290-313). -/
theorem x_spherical_measure_smoothing : Statement.x_spherical_measure_smoothing := fun _ μ _ =>
  ⟨fun _ hr => SphereMeasureSmoothing.isProbabilityMeasure_sphericalSmoothing μ hr,
    fun _ hφ => SphereMeasureSmoothing.tendsto_integral_sphericalSmoothing μ hφ⟩

/-- `x.rotation-invariant-sphere-measure` (65beea4 lines 2248-2253; Solution `rotation-invariant-sphere-measure`,
`chapter-solutions.tex` lines 317-324;
`SphereMeasureSmoothing.eq_normalized_surfaceMeasure_of_rotationInvariant`): for `d ≥ 2`, a rotationally invariant
Borel probability measure on the sphere `∂𝔹(0, 1)` is the normalized surface measure. -/
theorem x_rotation_invariant_sphere_measure : Statement.x_rotation_invariant_sphere_measure := fun _ hd μ _ hinv =>
  SphereMeasureSmoothing.eq_normalized_surfaceMeasure_of_rotationInvariant hd μ hinv

end LaplacianGrowth.Book
