import LaplacianGrowth.Growth.ExternalDLA.ExercisesCardinalityRadius
import LaplacianGrowth.Growth.ExternalDLA.ExercisesCardinalitySharp
import LaplacianGrowth.Book.Statements.ExternalDLAExercisesCardinality

/-!
# Exercises `x.hd-cardinality` and `x.hd-cardinality-sharp` (`chapter-external-dla.tex`, book pin `65beea4`)

Book statements proved from the library files `LaplacianGrowth/Growth/ExternalDLA/ExercisesCardinality*.lean`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

universe u

/-- `x.hd-cardinality`: `ExternalDLA.ExercisesCardinality.x_hd_cardinality`
(`LaplacianGrowth/Growth/ExternalDLA/ExercisesCardinalityRadius.lean`). -/
theorem x_hd_cardinality : Statement.x_hd_cardinality.{u} :=
  ExternalDLA.ExercisesCardinality.x_hd_cardinality

/-- `x.hd-cardinality-sharp`: `ExternalDLA.ExercisesCardinality.x_hd_cardinality_sharp`
(`LaplacianGrowth/Growth/ExternalDLA/ExercisesCardinalitySharp.lean`). -/
theorem x_hd_cardinality_sharp : Statement.x_hd_cardinality_sharp :=
  ExternalDLA.ExercisesCardinality.x_hd_cardinality_sharp

end LaplacianGrowth.Book
