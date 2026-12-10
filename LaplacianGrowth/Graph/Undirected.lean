import LaplacianGrowth.Graph.Digraph

/-!
# Undirected graphs as digraphs

`chapter-sandpile.tex`, lines 428-430: an undirected graph is regarded as a digraph by replacing each edge by two directed
edges, one in each direction. For a locally finite simple graph, the out-edges of `v` are its neighbours, enumerated.
-/

namespace SimpleGraph

variable {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] [H.LocallyFinite]

/-- A locally finite simple graph as a digraph: each edge becomes two directed edges. -/
noncomputable def toDigraph : LaplacianGrowth.Digraph V where
  deg v := H.degree v
  head v i := ((H.neighborFinset v).equivFin.symm (Fin.cast (H.card_neighborFinset_eq_degree v).symm i)).1

end SimpleGraph
