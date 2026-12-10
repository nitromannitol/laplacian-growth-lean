import LaplacianGrowth.Sandpile.ToppledEdgesMulti
import LaplacianGrowth.Sandpile.InfiniteGraph
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: toppled edges on multigraphs with sinks

Book statements `l.toppled-edges` and `l.lemma:stabilize-on-infinite-graph`, proved from the library
(`LaplacianGrowth.Sandpile.ToppledEdgesMulti`, `LaplacianGrowth.Sandpile.InfiniteGraph`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `l.toppled-edges`. -/
theorem l_toppled_edges : Statement.l_toppled_edges.{u} :=
  fun M S σ₀ h0 hfin l hl => M.encard_edges_toppled_le S σ₀ h0 hfin l hl

/-- `l.lemma:stabilize-on-infinite-graph`. -/
theorem l_lemma_stabilize_on_infinite_graph : Statement.l_lemma_stabilize_on_infinite_graph.{u} :=
  fun H _ _ hc σ₀ h0 hfin B hB hBne =>
    InfiniteGraph.stabilize_on_infinite_graph H hc σ₀ h0 hfin B hB hBne

end LaplacianGrowth.Book
