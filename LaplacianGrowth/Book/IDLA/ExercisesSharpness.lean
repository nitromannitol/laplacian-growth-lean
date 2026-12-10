import LaplacianGrowth.Growth.IDLA.ExercisesSharpnessQuadratic
import LaplacianGrowth.Growth.IDLA.ExercisesSharpnessSidereal
import LaplacianGrowth.Book.Statements.IDLAExercisesSharpness

/-!
# `chapter-idla-single-source.tex`: exercises `x.quadraticexponent` and `x.sidereal`

Book statements, proved from the library (`LaplacianGrowth.Growth.IDLA.ExercisesSharpnessQuadratic`,
`LaplacianGrowth.Growth.IDLA.ExercisesSharpnessSidereal`) on the routes of the book's solutions (`chapter-solutions.tex`,
lines 3301-3339 and 3341-3355).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.quadraticexponent` (solution lines 3301-3339): (a) is `Quadratic.quadratic_lower` (lines 3302-3323); (b) is
`Quadratic.deep_lower` with the `c` of (a) (lines 3325-3335); (c) is `Quadratic.not_larger_power` (lines 3336-3338). -/
theorem x_quadraticexponent : Statement.x_quadraticexponent := by
  intro d hd
  obtain ⟨c, hc, r₀, ha⟩ := IDLA.Quadratic.quadratic_lower hd
  have hb := IDLA.Quadratic.deep_lower hd hc ha
  exact ⟨c, hc, ⟨r₀, ha⟩, hb, IDLA.Quadratic.not_larger_power hd hb⟩

/-- `x.sidereal` (solution lines 3341-3355): `Sidereal.sidereal`. -/
theorem x_sidereal : Statement.x_sidereal := fun d hd => IDLA.Sidereal.sidereal d hd

end LaplacianGrowth.Book
