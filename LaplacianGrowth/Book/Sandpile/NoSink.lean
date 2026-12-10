import LaplacianGrowth.Sandpile.NoSinkStable
import LaplacianGrowth.Sandpile.NoSinkInfinite
import LaplacianGrowth.Sandpile.NoSink
import LaplacianGrowth.Sandpile.NoSinkExample
import LaplacianGrowth.Sandpile.Tardos
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: stabilization time without sink

Book statements, proved from the library (`LaplacianGrowth.Sandpile.NoSinkStable`, `LaplacianGrowth.Sandpile.NoSinkInfinite`,
`LaplacianGrowth.Sandpile.NoSink`, `LaplacianGrowth.Sandpile.NoSinkExample`, `LaplacianGrowth.Sandpile.Tardos`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.lemma:stabilize-dichot`. -/
theorem l_lemma_stabilize_dichot : Statement.l_lemma_stabilize_dichot.{u} :=
  fun H _ hc h2 σ₀ hσ₀ =>
    ⟨fun l hl hst => H.exists_adj_not_mem_of_isStable hc h2 σ₀ hσ₀ l hl hst,
     fun _ f hf v => H.infinite_setOf_eq_of_isLegal hc h2 σ₀ hσ₀ f hf v⟩

/-- `l.lemma:stabilize-finite-graph-no-sink`. (a) as printed at `chapter-sandpile.tex` (pin `65beea4`) lines 485-490:
`stabilizes_of_sum_lt`, which applies `l.toppled-edges` with `S = ∅` through the library lemma
`Multigraph.encard_edges_toppled_le` (`encard_edges_toppled_le_toMultigraph`). (b) lines 492-503:
`exists_not_stabilizes`. -/
theorem l_lemma_stabilize_finite_graph_no_sink : Statement.l_lemma_stabilize_finite_graph_no_sink.{u} :=
  fun H _ hc h2 => ⟨fun σ₀ hσ₀ h => H.stabilizes_of_sum_lt hc h2 σ₀ hσ₀ h, H.exists_not_stabilizes hc h2⟩

/-- `l.lemma:tardos-bound`. -/
theorem l_lemma_tardos_bound : Statement.l_lemma_tardos_bound.{u} :=
  fun H _ hc h2 σ hσ l hl hst => H.length_le_tardos hc h2 σ hσ l hl hst

end LaplacianGrowth.Book
