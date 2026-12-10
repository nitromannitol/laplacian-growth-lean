import LaplacianGrowth.Graph.Eulerian
import LaplacianGrowth.Sandpile.Explosive

/-!
# Statements: exercises of `chapter-sandpile.tex` on Eulerian digraphs

One `Prop` per book `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4` (docstring line
numbers refer to `chapter-sandpile.tex` at `65beea4`). The proofs are the theorems of the same names in
`LaplacianGrowth.Book`.

A digraph is a `Digraph V` (multiple edges and self-loops allowed); its directed edges are the pairs `⟨u, i⟩` with
`i : Fin (G.deg u)`, the edge `⟨u, i⟩` going from `u` to `G.head u i`. On a finite digraph the in-degree is `G.indeg`; on an
infinite one the number of incoming edges of `v` is the cardinality of `{p // G.head p.1 p.2 = v}`, as in
`Digraph.IsLocallyFinite` and `Digraph.IsEulerianLF`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.stronglyconnectedequiv` (65beea4 line 2462): (1) if `G` is a finite digraph with `indeg v = deg v` at every vertex
`v`, then `G` is strongly connected if and only if its underlying undirected graph is connected; (2) there is an infinite
digraph for which the equivalence fails.

Reading choices. "The underlying undirected graph is connected": any two vertices are joined by a walk each of whose steps
follows an edge of `G` in either direction (the reflexive transitive closure of `G.Adj a b ∨ G.Adj b a`). In (2) the
infinite digraph keeps the hypothesis of (1), in the form the book gives it for infinite digraphs (line 1065): it is
locally finite and every vertex has as many incoming edges as outgoing edges; "the equivalence fails" is the negation of
the equivalence. The vertex type of (2) is any infinite type (the solution's example has vertex set `ℤ`). -/
def x_stronglyconnectedequiv : Prop :=
  (∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V), (∀ v, G.indeg v = G.deg v) →
    (G.IsStronglyConnected ↔ ∀ v w, Relation.ReflTransGen (fun a b => G.Adj a b ∨ G.Adj b a) v w)) ∧
  ∃ (V : Type) (_ : DecidableEq V) (_ : Infinite V) (G : Digraph V),
    G.IsLocallyFinite ∧
    (∀ v, Nat.card {p : (u : V) × Fin (G.deg u) // G.head p.1 p.2 = v} = G.deg v) ∧
    ¬ (G.IsStronglyConnected ↔ ∀ v w, Relation.ReflTransGen (fun a b => G.Adj a b ∨ G.Adj b a) v w)

/-- An Eulerian tour of the digraph `G` (65beea4 lines 1071-1072: "a closed directed walk that uses each edge exactly
once"), as the list `l` of its edges in the order of the walk: each edge of `l` ends where the next one starts, the last
edge of `l` ends where the first one starts, and every edge of `G` occurs in `l` exactly once (`l` has no repeated entry
and contains every edge). The empty list is the closed walk without edges. -/
def IsEulerianTour {V : Type u} (G : Digraph V) (l : List ((u : V) × Fin (G.deg u))) : Prop :=
  l.IsChain (fun e f => G.head e.1 e.2 = f.1) ∧
  (∀ e ∈ l.getLast?, ∀ f ∈ l.head?, G.head e.1 e.2 = f.1) ∧
  l.Nodup ∧ ∀ e, e ∈ l

/-- Sanity: in an Eulerian tour every edge of the digraph occurs exactly once. -/
theorem IsEulerianTour.count_eq_one {V : Type u} [DecidableEq V] {G : Digraph V}
    {l : List ((u : V) × Fin (G.deg u))} (h : IsEulerianTour G l) (e : (u : V) × Fin (G.deg u)) : l.count e = 1 :=
  List.count_eq_one_of_mem h.2.2.1 (h.2.2.2 e)

/-- `x.eulerian-tour` (65beea4 line 2473): let `G` be a finite digraph without isolated vertices; then `G` has an Eulerian
tour if and only if `G` is strongly connected and `indeg v = deg v` for every vertex `v`.

Reading choices. "Without isolated vertices": every vertex has an outgoing edge or an incoming edge (a self-loop counts as
both). "Has an Eulerian tour": some list of edges is an `IsEulerianTour`. The right-hand side is `G.IsEulerian` written
out. -/
def x_eulerian_tour : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V), (∀ v, 0 < G.deg v ∨ ∃ w, G.Adj w v) →
    ((∃ l, IsEulerianTour G l) ↔ G.IsStronglyConnected ∧ ∀ v, G.indeg v = G.deg v)

end LaplacianGrowth.Book.Statement
