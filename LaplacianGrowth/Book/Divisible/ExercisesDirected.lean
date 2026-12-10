import LaplacianGrowth.Divisible.ExercisesDirectedInfZero
import LaplacianGrowth.Divisible.ExercisesDirectedLAP
import LaplacianGrowth.Book.Statements.DivisibleSandpileExercisesDirected

/-!
# `chapter-divisible-sandpile.tex`: exercises `x.infzero` and `x.directed`

Book statements, proved from the library (`LaplacianGrowth.Divisible.ExercisesDirectedInfZero`,
`LaplacianGrowth.Divisible.ExercisesDirectedLAP`) on the routes of the book's solutions (`chapter-solutions.tex`, lines
4641-4666 and 4800-4858).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.infzero`: `Digraph.InfZero.x_infzero` (`LaplacianGrowth/Divisible/ExercisesDirectedInfZero.lean`). -/
theorem x_infzero : Statement.x_infzero.{u} :=
  Digraph.InfZero.x_infzero

/-- `x.directed`: parts (i) and (ii) of the least action principle for the Laplacian of the hint (solution lines
4825-4852). -/
theorem x_directed : Statement.x_directed.{u} := by
  intro V _ G hin hdeg σ L hL hleg
  exact ⟨fun f hf v => DirectedLAP.procOdometer_le_of_mem_dirDivF G hin hdeg σ L hL hleg f hf v,
    fun hstab v => DirectedLAP.procOdometer_eq_dirDivOdometerInf G hin hdeg σ L hL hleg hstab v⟩

end LaplacianGrowth.Book
