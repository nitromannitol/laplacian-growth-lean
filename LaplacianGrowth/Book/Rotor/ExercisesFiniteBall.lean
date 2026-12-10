import LaplacianGrowth.Book.Statements.RotorExercisesFiniteBall
import LaplacianGrowth.Rotor.ExercisesFiniteBallWitness

/-!
# Proof of exercise `x.finiteball-error` of `chapter-rotor-basic.tex`

On the route of the solution, `chapter-solutions.tex` (book pin `65beea4`) lines 5321-5334, on an explicit graph (FILL:
the book gives no example; the graph, with `n = 4`, `r₁ = 1`, `r₂ = r = 2`, is in
`LaplacianGrowth/Rotor/ExercisesFiniteBallGraph.lean`, the two experiments on it in `ExercisesFiniteBallRun.lean`
and `ExercisesFiniteBallWitness.lean`, which also holds the proof, `FiniteBall.finiteball_error`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph FiniteBall

/-- `x.finiteball-error`: solution lines 5321-5334 of `chapter-solutions.tex`; the library `FiniteBall.finiteball_error`
(the explicit witness of `Rotor/ExercisesFiniteBallWitness.lean`). -/
theorem x_finiteball_error : Statement.x_finiteball_error :=
  finiteball_error

end LaplacianGrowth.Book
