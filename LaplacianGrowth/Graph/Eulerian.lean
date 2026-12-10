import LaplacianGrowth.Graph.Digraph

/-!
# In-degrees, strong connectivity, Eulerian digraphs, and deleting out-edges

`chapter-sandpile.tex`, Section "Eulerian Graphs and the Burning Algorithm" (lines 1072-1077): an Eulerian digraph is
strongly connected with in-degree equal to out-degree everywhere; an Eulerian digraph with sink is obtained from a finite
Eulerian digraph by deleting all the outgoing edges of one vertex.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The in-degree of `w` (finite digraph). -/
def indeg [Fintype V] (w : V) : ℕ := ∑ v, G.adj v w

/-- Strongly connected: there is a directed path between any two vertices. -/
def IsStronglyConnected : Prop := ∀ v w, G.Reaches v w

/-- Eulerian: strongly connected, with in-degree equal to out-degree at every vertex. -/
def IsEulerian [Fintype V] : Prop := G.IsStronglyConnected ∧ ∀ v, G.indeg v = G.deg v

/-- The digraph obtained by deleting all the outgoing edges of `s`. -/
def deleteOut (s : V) : Digraph V where
  deg v := if v = s then 0 else G.deg v
  head v i := G.head v ⟨i.1, lt_of_lt_of_le i.2 (by split_ifs <;> omega)⟩

end LaplacianGrowth.Digraph
