import LaplacianGrowth.Divisible.ExercisesPoisson
import LaplacianGrowth.Book.Statements.DivisibleSandpileExercisesPoisson

/-!
# `chapter-divisible-sandpile.tex` (book pin `65beea4`), exercise `x.poisson3`

Lines 1656-1672, solution `chapter-solutions.tex` lines 4766-4798, proved from the library
(`LaplacianGrowth.Divisible.ExercisesPoisson`, with `ExercisesPoissonCount` and `ExercisesPoissonChains`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.poisson3` (65beea4 lines 1656-1672; `LaplacianGrowth.PoissonClocks.poisson_clocks_toppling_procedure_of_ncard_le`):
with the counting hypothesis at a vertex `o` in place of bounded degree, almost surely the formula of `E.poisson2`
defines a toppling procedure, so condition (iii) of `d.toppling` holds for toppling with the clocks. -/
theorem x_poisson3 : Statement.x_poisson3.{u} :=
  fun G _ _ hc _ o _ hC ν _ hν T hT => by
    obtain rfl : T = PoissonClocks.ringTime := funext fun ω => funext fun v => funext fun k => hT ω v k
    exact PoissonClocks.poisson_clocks_toppling_procedure_of_ncard_le G hc (o := o) hC ν hν

end LaplacianGrowth.Book
