import LaplacianGrowth.Growth.IDLA.ExercisesGreenQuotient
import LaplacianGrowth.Growth.IDLA.ExercisesGreenFat
import LaplacianGrowth.Book.Statements.IDLAExercisesGreen

/-!
# `chapter-idla-single-source.tex`: exercises `x.greensquotient` and `x.fat-event`

Book statements, proved from the library (`LaplacianGrowth.Growth.IDLA.ExercisesGreenQuotient`,
`LaplacianGrowth.Growth.IDLA.ExercisesGreenFat`) on the routes of the book's solutions (`chapter-solutions.tex`, lines
3280-3299 and 3397-3427).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.greensquotient` (solution lines 3280-3299): the strong Markov property at `τ_z`, then division by
`𝒢_B(z, z) ≥ 1/(2d)`. -/
theorem x_greensquotient : Statement.x_greensquotient := fun _ hd B _ hy _ hz =>
  IDLA.GreenQuotient.hitProb_eq_div hd ↑B B.finite_toSet (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hz)

/-- `x.fat-event`: `IDLA.FatEvent.x_fat_event` (`LaplacianGrowth/Growth/IDLA/ExercisesGreenFat.lean`). -/
theorem x_fat_event : Statement.x_fat_event :=
  IDLA.FatEvent.x_fat_event

end LaplacianGrowth.Book
