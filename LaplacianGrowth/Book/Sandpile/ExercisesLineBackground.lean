import LaplacianGrowth.Sandpile.ExercisesLineBackground
import LaplacianGrowth.Book.Statements.SandpileExercisesLineBackground

/-!
# `chapter-sandpile.tex`: a background with lines of twos is robust

Book statement `x.line-background-robust`, proved from the library (`LaplacianGrowth.Sandpile.ExercisesLineBackground`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.line-background-robust` (lines 2570-2580, solution lines 4327-4363): the library
`ExercisesLineBackground.line_background_robust` (the minimum of the two lifted stabilizing odometers on `ℤ`). -/
theorem x_line_background_robust : Statement.x_line_background_robust :=
  fun η h3 hrU hrD hcU hcD => ExercisesLineBackground.line_background_robust η h3 hrU hrD hcU hcD

end LaplacianGrowth.Book
