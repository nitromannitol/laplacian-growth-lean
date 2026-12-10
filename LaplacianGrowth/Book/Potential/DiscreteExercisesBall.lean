import LaplacianGrowth.Potential.ExercisesBallReturns
import LaplacianGrowth.Potential.ExercisesBallGreen
import LaplacianGrowth.Potential.ExercisesBallLevelSets
import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesBall

/-!
# `chapter-discrete-potential-theory.tex`: exercises on the Green function of a ball

Book statements `x.numberofreturns`, `x.greenball` and `x.greenlevelsets`, proved from the library
(`LaplacianGrowth.Potential.ExercisesBallEscape`, `ExercisesBallReturns`, `ExercisesBallPath`, `ExercisesBallGreen`,
`ExercisesBallLevelSets`) on the routes of the solutions (`chapter-solutions.tex`, lines 2238-2256, 2258-2289 and
2333-2380 at book pin `65beea4`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.numberofreturns` (solution lines 2238-2256: `q = 1/(4𝒢_B(0,0))` from the number of visits to the origin
before leaving `B`, `l.ballgreens`(b), and the reciprocal). -/
theorem x_numberofreturns : Statement.x_numberofreturns :=
  ExercisesBall.numberofreturns

/-- `x.greenball` (solution lines 2258-2289: `l.ballgreens`(a) and the mean value theorem, the lower bound for
`s ≥ K`, the path toward the origin for `1 < s < K`, bounded `r`). -/
theorem x_greenball : Statement.x_greenball :=
  fun _ hd => ExercisesBall.greenball hd

/-- `x.greenlevelsets` (solution lines 2333-2380: `ℓ = a_d r^{2-d}`, `t.greenasymp`, and the three cases
`R₀ ≤ |x| ≤ r/2`, `r/2 < |x| < r - C/r`, `|x| > r + C/r`). -/
theorem x_greenlevelsets : Statement.x_greenlevelsets :=
  fun _ hd => ExercisesBall.greenlevelsets hd

end LaplacianGrowth.Book
