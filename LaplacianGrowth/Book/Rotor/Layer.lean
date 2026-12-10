import LaplacianGrowth.Percolation.SmallAnnuli
import LaplacianGrowth.Percolation.HalfDualMap
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: critical percolation contains a cycle of closed edges in each annulus

Book statement, proved from the library (`LaplacianGrowth.Percolation.*`: the solution `x.percolation-annulus-cycle`, Steps 1-8).
The lattice statement `latticeLayer` is `latticeLayer_odd_all` (Steps 7-8 with odd ray parity at the origin; the Step 7
cycles surround the origin by `LatCycle.surrounds_of_odd`, the Step 8 cycles by the region argument
`surrounds_of_region`), the same proof that Step 1 of `t.square-recurrence` cites (`layer_odd`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `t.layer`. -/
theorem t_layer : Statement.t_layer :=
  Percolation.layerEstimate_of_latticeLayer Percolation.latticeLayer

end LaplacianGrowth.Book
