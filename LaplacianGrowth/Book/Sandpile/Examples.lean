import LaplacianGrowth.Sandpile.Examples
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: examples

The computation is in `LaplacianGrowth/Sandpile/Examples.lean`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `E.complete-graph`: `SandpileExamples.E_complete_graph` (`LaplacianGrowth/Sandpile/Examples.lean`). -/
theorem E_complete_graph : Statement.E_complete_graph :=
  SandpileExamples.E_complete_graph

end LaplacianGrowth.Book
