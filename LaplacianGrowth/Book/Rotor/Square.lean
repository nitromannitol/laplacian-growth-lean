import LaplacianGrowth.Rotor.SquareTrap
import LaplacianGrowth.Rotor.SquareCycles
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: the square lattice

Book statement, proved from the library (`LaplacianGrowth.Rotor.SquareCycles`: Step 1, infinitely many surrounding clockwise cycles of
position-1/4 edges; `LaplacianGrowth.Rotor.SquareTrap`: Step 2, such cycles trap live paths).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `t.square-recurrence`. -/
theorem t_square_recurrence : Statement.t_square_recurrence :=
  SquareTrap.square_recurrence_of_annulusCycles SquareCycles.ae_annulusCycles

end LaplacianGrowth.Book
