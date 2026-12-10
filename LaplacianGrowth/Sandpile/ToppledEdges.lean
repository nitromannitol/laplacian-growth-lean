import LaplacianGrowth.Graph.UndirectedLemmas
import LaplacianGrowth.Sandpile.Stabilization

/-!
# Toppled edges, simple-graph form

The book's argument for `l.toppled-edges` (`chapter-sandpile.tex`, pin `65beea4`: lemma lines 430-437, proof lines
438-457), counting ordered pairs: `lastIdx l v` is `0` if `v` does not occur in `l`, and otherwise one more than the
position of its last occurrence.

The proof of `l.lemma:stabilize-finite-graph-no-sink` no longer uses this file: it applies the library form of
`l.toppled-edges`, `Multigraph.encard_edges_toppled_le`, through `Sandpile/SimpleToMultigraph.lean`.
-/

open LaplacianGrowth

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- `0` if `v ∉ l`, else one more than the position of the last occurrence of `v` in `l`. -/
def lastIdx : List H.toDigraph.NonSink → H.toDigraph.NonSink → ℕ
  | [], _ => 0
  | x :: l, v => if v ∈ l then lastIdx l v + 1 else if x = v then 1 else 0

end SimpleGraph
