import LaplacianGrowth.Sandpile.Examples
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: examples

The computation is in `LaplacianGrowth/Sandpile/Examples.lean`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `E.complete-graph` (`chapter-sandpile.tex` lines 124-131 at 65beea4): `SandpileExamples.E_complete_graph`
(`LaplacianGrowth/Sandpile/Examples.lean`). Three grains stabilize in one toppling (lines 126-127,
`three_grains_stabilize`); four grains never stabilize: topplings conserve the four grains and a stable sandpile has at
most one grain per vertex (lines 127-130, `total3_topple`, `toppleList3_inv`, `grainsAt4_not_stabilizes`). -/
theorem E_complete_graph : Statement.E_complete_graph :=
  SandpileExamples.E_complete_graph

end LaplacianGrowth.Book
