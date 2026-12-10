import LaplacianGrowth.Sandpile.ExamplesGroup
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: the example `E.hu`

The computation is in `LaplacianGrowth/Sandpile/ExamplesGroup.lean`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `E.hu`: `SandpileExamples.E_hu` (`LaplacianGrowth/Sandpile/ExamplesGroup.lean`). -/
theorem E_hu : Statement.E_hu :=
  SandpileExamples.E_hu

/-- `E.hu` at book pin `65beea4`, in the book's sign: `SandpileExamples.E_hu_v2`
(`LaplacianGrowth/Sandpile/ExamplesGroup.lean`). -/
theorem E_hu_v2 : Statement.E_hu_v2 :=
  SandpileExamples.E_hu_v2

end LaplacianGrowth.Book
