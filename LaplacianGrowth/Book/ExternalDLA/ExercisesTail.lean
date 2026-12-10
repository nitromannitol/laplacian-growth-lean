import LaplacianGrowth.Growth.ExternalDLA.ExercisesTail
import LaplacianGrowth.Growth.ExternalDLA.ExercisesTailTriBound
import LaplacianGrowth.Book.Statements.ExternalDLAExercisesTail

/-!
# Exercises `x.dla-sharper-tail` and `x.triangular-dla` (`chapter-external-dla.tex`, book pin `65beea4`)

Book proofs from the library (`LaplacianGrowth/Growth/ExternalDLA/ExercisesTail*.lean`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

universe u

/-- `x.dla-sharper-tail` (lines 1228-1241, solution lines 3639-3652): the tail bound
`C exp[-cR(1 + log(R / n^{1/(1+β)}))]` from `eq:dla-radial-tail`. Library: `ExternalDLA.dla_sharper_tail`. -/
theorem x_dla_sharper_tail : Statement.x_dla_sharper_tail.{u} :=
  fun _ _ _ hβ _ hJ => ExternalDLA.dla_sharper_tail hβ hJ

/-- `x.triangular-dla` (lines 1335-1362, solution lines 3809-3822): the proof of the proposition on `𝕋`, with six
neighbours per site. Library: `ExternalDLA.triangular_dla`. -/
theorem x_triangular_dla : Statement.x_triangular_dla.{u} :=
  fun _ hJ => ExternalDLA.triangular_dla hJ

end LaplacianGrowth.Book
