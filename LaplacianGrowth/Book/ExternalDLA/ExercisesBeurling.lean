import LaplacianGrowth.Growth.ExternalDLA.ExercisesBeurlingHalfline
import LaplacianGrowth.Book.Statements.ExternalDLAExercisesBeurling

/-!
# Exercises `x.beurling-needs-connected` and `x.halfline-independence` (`chapter-external-dla.tex`, pin `65beea4`)

Proofs of the two statements, on the routes of the solutions (`chapter-solutions.tex`, lines 3748-3807). The steps
are in `Growth/ExternalDLA/ExercisesBeurlingReflect.lean` and `Growth/ExternalDLA/ExercisesBeurlingHalfline.lean`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

universe u

/-- `x.beurling-needs-connected`: `ExternalDLA.BeurlingReflect.x_beurling_needs_connected`
(`LaplacianGrowth/Growth/ExternalDLA/ExercisesBeurlingReflect.lean`). -/
theorem x_beurling_needs_connected : Statement.x_beurling_needs_connected :=
  ExternalDLA.BeurlingReflect.x_beurling_needs_connected

/-- `x.halfline-independence` (65beea4 line 1311; solution lines 3770-3807):
`ExternalDLA.Halfline.halfline_indep`. -/
theorem x_halfline_independence : Statement.x_halfline_independence.{u} := by
  intro lam _ hlam1 Ω _ μ _ W T hW hT hlaw hTlaw hind
  exact ExternalDLA.Halfline.halfline_indep hlam1 hW hT hlaw hind hTlaw

end LaplacianGrowth.Book
