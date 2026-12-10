import LaplacianGrowth.Sandpile.ExercisesGroupHarmonic
import LaplacianGrowth.Sandpile.ExercisesGroupCube
import LaplacianGrowth.Book.Statements.SandpileExercisesGroup

/-!
# `chapter-sandpile.tex`: exercises on the sandpile group and on the cube with wired boundary

Book statements `x.moduloh` and `x.sandpile.alld.recurrent` (book pin `65beea4`), proved from the library
(`LaplacianGrowth.Sandpile.ExercisesGroupHarmonic`, `LaplacianGrowth.Sandpile.ExercisesGroupCube`), which follows the
solutions of `chapter-solutions.tex` (lines 4021-4052 and 4145-4154).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.moduloh`. -/
theorem x_moduloh : Statement.x_moduloh.{u} :=
  fun G _ hs => HarmonicModOne.nonempty_sandpileGroup_addEquiv G hs

/-- `x.sandpile.alld.recurrent`. -/
theorem x_sandpile_alld_recurrent : Statement.x_sandpile_alld_recurrent :=
  fun _ _ hd _ => WiredCube.isRecurrent hd

end LaplacianGrowth.Book
