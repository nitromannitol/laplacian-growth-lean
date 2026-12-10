import LaplacianGrowth.Book.Statements.DivisibleScalingExercisesGrowth
import LaplacianGrowth.Growth.DivisibleScaling.ExercisesGrowth

/-!
# Exercise `x.quadraticgrowthexactconstant` of `chapter-divisible-zd-scaling.tex`

Proof of the statement of `LaplacianGrowth/Book/Statements/DivisibleScalingExercisesGrowth.lean`. Library:
`LaplacianGrowth/Growth/DivisibleScaling/ExercisesGrowth.lean`.
-/

namespace LaplacianGrowth.Book

/-- `x.quadraticgrowthexactconstant` (chapter lines 827-842, solution lines 3118-3136): the Taylor expansion
`eq:taylorobstacle` (library `taylorobstacle`) with `ξ ≥ r/3` and `|q^d - 1| ≤ d 3^d |δ|/r` gives
`γ_r - γ(x) = δ²/2 + O(1 + |δ|³/r)`, combined with `eq:pointsourceodomest2` (library `divsandcirc` (ii) and
`pointSourceReference_sub_obstacle`), for the `c` of `t.divsandcirc`. Library:
`DivisibleScaling.quadraticgrowthexactconstant`. -/
theorem x_quadraticgrowthexactconstant : Statement.x_quadraticgrowthexactconstant :=
  fun _d hd => DivisibleScaling.quadraticgrowthexactconstant hd

end LaplacianGrowth.Book
