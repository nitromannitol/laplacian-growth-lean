import LaplacianGrowth.Rotor.MatrixTree
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: the matrix tree theorem (`p.mat`)

Book statement, proved from the library: `Rotor/MatrixTree.lean` (case 1 from `Graph/MatrixTreeZero.lean` and case 2
from `Graph/MatrixTreeReduce.lean`, `Rotor/MatrixTreeAction.lean`), as in the book's proof (lines 602-618).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `p.mat`: the library `Digraph.natCard_orientedSpanningTree_eq_det`. -/
theorem p_mat : Statement.p_mat.{u} :=
  fun G v => G.natCard_orientedSpanningTree_eq_det v

end LaplacianGrowth.Book
