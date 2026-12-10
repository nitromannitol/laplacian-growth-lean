import LaplacianGrowth.Sandpile.Recurrent
import LaplacianGrowth.Graph.Eulerian

/-!
# Forbidden subconfigurations

`chapter-sandpile.tex`, line 1085: a forbidden subconfiguration of `σ` is a nonempty induced subgraph `Γ` of `G ∖ s` in which
every vertex has fewer grains than its in-degree in `Γ`. With a global sink `s`, the vertices of `G ∖ s` are the non-sink
vertices, so `Γ` is given by a nonempty finset `A` of non-sink vertices.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `σ` has a forbidden subconfiguration. -/
def HasForbidden (σ : G.Sandpile) : Prop :=
  ∃ A : Finset G.NonSink, A.Nonempty ∧ ∀ v ∈ A, σ v < ∑ u ∈ A, (G.adj u v : ℤ)

end LaplacianGrowth.Digraph

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The burning vector `β v = deg v - indeg v` of `l.burn` (on an Eulerian digraph with sink, it counts the deleted edges
from the sink to `v`). -/
def burnVec [Fintype V] : G.Sandpile := fun v => (G.deg v : ℤ) - G.indeg v

end LaplacianGrowth.Digraph
