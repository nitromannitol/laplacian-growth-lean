import LaplacianGrowth.Sandpile.ExercisesBackgroundExplosive
import LaplacianGrowth.Sandpile.ExercisesBackgroundSquare
import LaplacianGrowth.Book.Statements.SandpileExercisesBackground

/-!
# `chapter-sandpile.tex`: explosive backgrounds from a lattice; the square background

Book exercises `x.exploding.sandpile.det.condition` and `x.square-background` (pin `65beea4`), proved on the routes of
their printed solutions (`chapter-solutions.tex` lines 4408-4435 and 4274-4325) from the library files
`Sandpile/ExercisesBackgroundLattice.lean`, `Sandpile/ExercisesBackgroundExplosive.lean` and
`Sandpile/ExercisesBackgroundSquare.lean`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.exploding.sandpile.det.condition` (solution lines 4408-4435): `ExplosiveLattice.explosive_lattice`. -/
theorem x_exploding_sandpile_det_condition : Statement.x_exploding_sandpile_det_condition :=
  fun _ hd x hx hgcd => ExplosiveLattice.explosive_lattice hd x hx hgcd

/-- `x.square-background` (solution lines 4274-4325): `SquareBackground.square_background`. -/
theorem x_square_background : Statement.x_square_background :=
  fun n hn => SquareBackground.square_background n hn

end LaplacianGrowth.Book
