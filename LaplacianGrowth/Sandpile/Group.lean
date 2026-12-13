import LaplacianGrowth.Sandpile.Basic

/-!
# The reduced Laplacian and the sandpile group

`chapter-sandpile.tex`, Section "Sandpile Group" (`d.groupdef`). On a finite digraph with a global sink `s`, the global sink
is the only sink, so the non-sink vertices are exactly the vertices other than `s`, and deleting the sink row and column
of the Laplacian leaves the matrix indexed by `G.NonSink`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `lap` with the rows and columns of the sinks deleted: the negative of the book's reduced Laplacian `L'` (book pin
`65beea4`), which Book statements that show its sign write `Book.Statement.reducedLaplacian = -rLap`. -/
def rLap : Matrix G.NonSink G.NonSink ℤ := fun v w => G.lap v w

/-- The lattice `ℤ^{n-1} L'` of integer combinations of the rows of the reduced Laplacian (the same for `rLap = -L'`). -/
def rowLattice [Fintype G.NonSink] : AddSubgroup (G.NonSink → ℤ) :=
  (LinearMap.range (Matrix.vecMulLinear G.rLap)).toAddSubgroup

/-- The sandpile group `𝒮(G) = ℤ^{n-1} / ℤ^{n-1} L'` (`d.groupdef`, `chapter-sandpile.tex` lines 611-618);
`rowLattice` is the row lattice of `rLap = −L'`, the same lattice. -/
abbrev SandpileGroup [Fintype G.NonSink] := (G.NonSink → ℤ) ⧸ G.rowLattice

end LaplacianGrowth.Digraph
