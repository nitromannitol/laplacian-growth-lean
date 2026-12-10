import LaplacianGrowth.Divisible.ExercisesRandomInitial
import LaplacianGrowth.Divisible.ExercisesRandomInitialComb
import LaplacianGrowth.Book.Statements.DivisibleSandpileExercisesRandomInitial

/-!
# Exercises of `chapter-divisible-sandpile.tex` on random initial configurations (book pin `65beea4`)

Book statements `x.abelian-mean-height` and `x.comb`, proved from the library
(`LaplacianGrowth/Divisible/ExercisesRandomInitial.lean`, `ExercisesRandomInitialComb.lean`) on the routes of the
solutions (`chapter-solutions.tex` lines 4976-4986 and 5020-5033).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.abelian-mean-height` (book lines 1766-1777, solution lines 4976-4986): `σ_n = σ_0 + Δu_n` with
`0 ≤ u_n ≤ n`, and `E u_n(v)` does not depend on `v` by translation invariance, so `E Δu_n(0) = 0`. Library:
`ExercisesRandomInitial.abelian_mean_height`. -/
theorem x_abelian_mean_height : Statement.x_abelian_mean_height := by
  intro d hd P _ hP hint n
  exact ExercisesRandomInitial.abelian_mean_height hd P hP hint n

/-- `x.comb` (book lines 1802-1840, solution lines 5020-5033): `E U_1^σ(v) = q/deg(v)`, and the expected mass received
minus the expected mass emitted is `q/2` on the spine, `-q/4` at `(x, ±1)`, `0` farther along a tooth; part (b) at a
spine vertex, since `q > 0`. Library: `ExercisesRandomInitialComb.comb`. -/
theorem x_comb : Statement.x_comb := by
  intro ν _ hν hq
  exact ExercisesRandomInitialComb.comb ν hν hq

end LaplacianGrowth.Book
