import LaplacianGrowth.Rotor.Recurrence

/-!
# Statements of exercises: `chapter-rotor-basic.tex` (reflecting boundaries and recurrence on a general graph)

One `Prop` per exercise `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4`
(docstring line numbers are lines of `chapter-rotor-basic.tex` at that pin). The proofs are the theorems of the same
names in `LaplacianGrowth.Book`.

As in `LaplacianGrowth.Book.Statements.Rotor` and `LaplacianGrowth.Rotor.Basic`: a simple digraph `G : Digraph V` carries
its rotor mechanism, namely the cyclic order `i ↦ i + 1` (`finRotate`) of the numbered out-edges `G.head v i` of each
vertex `v`. So "a rotor mechanism on the undirected graph `H`, regarded as a digraph by replacing every edge with its two
orientations" is a simple `G : Digraph V` whose adjacency is that of `H`: `∀ x y, G.Adj x y ↔ H.Adj x y`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `S` has a reflecting boundary (65beea4 lines 721-725) for the rotors `ρ`, where `ρ` is a rotor configuration in the
book's sense (lines 72-75: an outgoing edge for each vertex of positive out-degree; vertices of out-degree zero have no
rotors): for every `y ∈ ∂S` (which has a rotor), advancing the rotor at `y` sends it to every neighbour of `y` in `S`
before it first sends it to a neighbour outside `S`. This is the library's `Digraph.HasReflectingBoundary`, which is
stated for configurations with a rotor at every vertex, on digraphs that may have vertices of out-degree zero. -/
def HasReflectingBoundaryOffSinks {V : Type u} (G : Digraph V) (S : Set V)
    (ρ : G.RotorConfig {v | G.deg v = 0}) : Prop :=
  ∀ y, y ∈ G.outerBoundary S → ∀ hd : y ∉ {v | G.deg v = 0}, ∀ k, 1 ≤ k → k ≤ G.deg y →
    G.head y ((finRotate _)^[k] (ρ ⟨y, hd⟩)) ∉ S →
      ∀ w ∈ S, G.Adj y w → ∃ j, 1 ≤ j ∧ j < k ∧ G.head y ((finRotate _)^[j] (ρ ⟨y, hd⟩)) = w

/-- Sanity: for a configuration with a rotor at every vertex, `HasReflectingBoundaryOffSinks` (for its restriction to
the vertices of positive out-degree) is the library's `HasReflectingBoundary`. -/
theorem hasReflectingBoundaryOffSinks_iff {V : Type u} (G : Digraph V) (S : Set V)
    (ρ : G.RotorConfig (∅ : Set V)) :
    HasReflectingBoundaryOffSinks G S (fun v => ρ ⟨v.1, by simp⟩) ↔ G.HasReflectingBoundary S ρ := by
  constructor
  · intro h y hy k hk1 hk2 hout w hw hadj
    have hd : y ∉ {v | G.deg v = 0} := by
      intro h0
      have h0' : G.deg y = 0 := h0
      omega
    exact h y hy hd k hk1 hk2 hout w hw hadj
  · intro h y hy hd k hk1 hk2 hout w hw hadj
    exact h y hy k hk1 hk2 hout w hw hadj

/-- `x.reflecting.general.graph` (65beea4 line 2459): let `G` be a locally finite undirected graph, regarded as a digraph
by replacing every edge with its two orientations. For every finite set of vertices `S ⊆ V(G)` there exist a rotor
configuration and a rotor mechanism so that `S` has a reflecting boundary.

Reading choices. (1) The undirected graph is a `SimpleGraph` `H` (the digraphs of this chapter are simple, line 69) with
finite neighbour sets (`H.LocallyFinite`); it need not be connected and may have isolated vertices. (2) A rotor mechanism
on it is a simple digraph `G` with the adjacency of `H` (see the header). (3) A rotor configuration has a rotor at each
vertex of positive out-degree (book lines 72-75), so it is a `G.RotorConfig {v | G.deg v = 0}`, and "reflecting boundary" is
`HasReflectingBoundaryOffSinks` (the library's `HasReflectingBoundary` when every vertex has a rotor). (4) The sentence
"Construct the boundaries used in Proposition `p.reflecting-boundary-one-step`" announces the task; what is to be shown
is the existence statement. -/
def x_reflecting_general_graph : Prop :=
  ∀ {V : Type u} [DecidableEq V] (H : SimpleGraph V) [H.LocallyFinite] (S : Set V), S.Finite →
    ∃ G : Digraph V, G.IsSimple ∧ (∀ x y, G.Adj x y ↔ H.Adj x y) ∧
      ∃ ρ : G.RotorConfig {v | G.deg v = 0}, HasReflectingBoundaryOffSinks G S ρ

/-- `x.recurrent.rotor.general.graph` (65beea4 line 2464): for every infinite, connected, locally finite undirected graph
`G`, regarded as a digraph by replacing every edge with its two orientations, there is a rotor mechanism and a rotor
configuration for which the rotor walk is recurrent.

Reading choices. (1) The undirected graph is a `SimpleGraph` `H` on an infinite vertex type, connected, with finite
neighbour sets. (2) A rotor mechanism on it is a simple digraph `G` with the adjacency of `H` (see the header); every
vertex has positive degree, so a rotor configuration is a `G.RotorConfig ∅`, as in `l_zd_recurrent_rotor`. (3) "The
rotor walk is recurrent": recurrent from every starting vertex (`IsRecurrentWalk ρ x` for all `x`; by
`l.rotor-recurrence-start-independent` this does not depend on the start). The parenthetical remark of the exercise is
not a task. -/
def x_recurrent_rotor_general_graph : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Infinite V] (H : SimpleGraph V) [H.LocallyFinite], H.Connected →
    ∃ G : Digraph V, G.IsSimple ∧ (∀ x y, G.Adj x y ↔ H.Adj x y) ∧
      ∃ ρ : G.RotorConfig (∅ : Set V), ∀ x, G.IsRecurrentWalk ρ x

/-- `x.fin.rotormechanism.differ` (65beea4 line 2454): let `G` be an infinite, connected, locally finite undirected
graph, regarded as a digraph by replacing each edge with its two orientations. If two rotor mechanisms `π` and `π̃`
differ at only finitely many vertices, then for every rotor configuration `ρ` such that `(π, ρ)` is recurrent,
`(π̃, ρ)` is also recurrent.

Reading choices. (1) The graph with the mechanism `π` is a simple, symmetric, strongly connected digraph `G` on an
infinite vertex type, as in `l_rotor_recurrence_finite_change`; the same graph with the mechanism `π̃` is a simple
digraph `G'` with the same adjacency (then `G'` is symmetric and strongly connected too). (2) The mechanisms agree at
`v` when they are the same cyclic permutation of the out-edges of `v`: if the `i`-th out-edge of `v` in `G` and the
`j`-th out-edge of `v` in `G'` have the same head, then so do their successors; the set of vertices where this fails is
finite. The numberings themselves may differ everywhere. (3) "The same rotor configuration `ρ`" under the two
numberings: `ρ` for `G` and `ρ'` for `G'` point to the same neighbour at every vertex. (4) "`(π, ρ)` is recurrent" is
read for each starting vertex `x`: if the walk of `(π, ρ)` from `x` is recurrent then so is the walk of `(π̃, ρ)` from
`x` (recurrence does not depend on the start, `l.rotor-recurrence-start-independent`). The first sentence and the hint of
the exercise are not tasks. -/
def x_fin_rotormechanism_differ : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Infinite V] (G G' : Digraph V),
    G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → G'.IsSimple → (∀ x y, G.Adj x y ↔ G'.Adj x y) →
    {v | ¬ ∀ (i : Fin (G.deg v)) (j : Fin (G'.deg v)), G.head v i = G'.head v j →
        G.head v (finRotate _ i) = G'.head v (finRotate _ j)}.Finite →
    ∀ (ρ : G.RotorConfig (∅ : Set V)) (ρ' : G'.RotorConfig (∅ : Set V)),
      (∀ v, G.head v.1 (ρ v) = G'.head v.1 (ρ' v)) →
      ∀ x, G.IsRecurrentWalk ρ x → G'.IsRecurrentWalk ρ' x

end LaplacianGrowth.Book.Statement
