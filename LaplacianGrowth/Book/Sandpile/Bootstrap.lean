import LaplacianGrowth.Sandpile.BootstrapLD
import LaplacianGrowth.Sandpile.HigherdExploding
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: bootstrap percolation

Book statements `l.lemma:large-deviation-bp` (lines 2183-2300) and `p.higherd-exploding` (65beea4 lines 2314-2375:
statement 2314-2325, proof 2326-2375), proved from the library
(`LaplacianGrowth.Sandpile.BootstrapFacts`, `LaplacianGrowth.Sandpile.BootstrapLD`,
`LaplacianGrowth.Sandpile.HigherdExploding`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `l.lemma:large-deviation-bp`. -/
theorem l_lemma_large_deviation_bp : Statement.l_lemma_large_deviation_bp :=
  fun d hd _ hp hp1 => LD_all hp hp1 d hd

/-- `p.higherd-exploding`. -/
theorem p_higherd_exploding : Statement.p_higherd_exploding :=
  zd_higherd_exploding

end LaplacianGrowth.Book
