import LaplacianGrowth.Growth.DivisibleScaling.ExercisesMeanValue
import LaplacianGrowth.Book.Statements.DivisibleScalingExercisesMeanValue

/-!
# An exercise of `chapter-divisible-zd-scaling.tex`: `x.discretemeanvalue` (book pin `65beea4`)

Proved from the library (`LaplacianGrowth/Growth/DivisibleScaling/ExercisesMeanValueStop.lean` and
`ExercisesMeanValue.lean`), on the route of the solution (`chapter-solutions.tex`, lines 2958-3017).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.discretemeanvalue` (statement lines 750-764, solution lines 2958-3017): the walk from `0`, stopped at
`τ = inf {n : U_n ≤ p(X_n)}` with `p = 1/(1 + 2d u_∞)`, has `E τ < ∞`, `X_τ` of law `σ_∞/m`, `X_n ∈ supp(σ_∞)` for
`n ≤ τ` and `u_∞(X_n) > 0` for `n < τ`. Library: `MeanValueStop.discreteMeanValue_exists`. -/
theorem x_discretemeanvalue : Statement.x_discretemeanvalue :=
  fun d hd m hm v hv => MeanValueStop.discreteMeanValue_exists d hd m hm v hv

end LaplacianGrowth.Book
