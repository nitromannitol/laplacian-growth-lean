import LaplacianGrowth.Graph.Eulerian
import LaplacianGrowth.Sandpile.Group
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# Objects of the exercise `x.planardualiso` of `chapter-sandpile.tex` (book pin `65beea4`)

* `Digraph.bidirected tail head`: a finite multigraph with edge set `E` (loops allowed), each edge `e` oriented from
  `tail e` to `head e`, with every edge replaced by two oppositely directed edges (exercise `x.planardualiso`, lines
  2491-2500; Section `s.sec:burning`).
* `PlaneDualPair V F E`: a finite connected plane graph on `V` and its plane dual on the set `F` of faces, with the common
  edge set `E`, recorded through the combinatorial facts about plane duals that the solution of `x.planardualiso`
  (`chapter-solutions.tex`, lines 4156-4188) uses.
-/

namespace LaplacianGrowth

namespace Digraph

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- The directed edges leaving `v` in the bidirected multigraph: an edge `e` with a direction `b` (`true`: traversed from
`tail e` to `head e`, `false`: from `head e` to `tail e`), whose starting vertex is `v`. A loop gives two of them. -/
abbrev BidirDart (tail head : E → V) (v : V) : Type _ :=
  {p : E × Bool // (if p.2 then tail p.1 else head p.1) = v}

/-- A finite multigraph with edge set `E` (loops and multiple edges allowed), each edge `e` joining `tail e` and
`head e`, with every edge replaced by two oppositely directed edges (`chapter-sandpile.tex`, lines 2494-2495): the
out-edges of `v` are the `BidirDart`s leaving `v`, numbered in a fixed way, and each points to the other end of its
edge. -/
noncomputable def bidirected (tail head : E → V) : Digraph V where
  deg v := Fintype.card (BidirDart tail head v)
  head v i :=
    if ((Fintype.equivFin (BidirDart tail head v)).symm i).1.2 then head ((Fintype.equivFin _).symm i).1.1
    else tail ((Fintype.equivFin (BidirDart tail head v)).symm i).1.1

/-- Sanity: every edge `e` gives a directed edge from `tail e` to `head e` and one from `head e` to `tail e`. -/
theorem adj_bidirected (tail head : E → V) (e : E) :
    (bidirected tail head).Adj (tail e) (head e) ∧ (bidirected tail head).Adj (head e) (tail e) := by
  refine ⟨⟨Fintype.equivFin (BidirDart tail head (tail e)) ⟨(e, true), by simp⟩, ?_⟩,
    ⟨Fintype.equivFin (BidirDart tail head (head e)) ⟨(e, false), by simp⟩, ?_⟩⟩
  · simp [bidirected]
  · simp [bidirected]

end Digraph

/-- A finite connected plane graph `G` and its plane dual `G^*`, through the facts about plane duals that the solution of
`x.planardualiso` (`chapter-solutions.tex`, pin `65beea4`, lines 4156-4188) uses. The vertices of `G` are `V`, the
vertices of `G^*` (the faces of `G`) are `F`, and `E` is the common edge set: each edge `e` of `G` is oriented from
`tail e` to `head e`, and the dual edge crossing it is oriented from the face `left e` on its left to the face
`right e` on its right (lines 4158-4159). Loops and multiple edges are allowed on both sides (a bridge of `G` gives a
loop of `G^*`, line 4174). Recorded facts:

* `connected`, `dual_connected`: `G` is connected, and so is its plane dual.
* `orthogonal`: for every vertex `v` of `G` and face `φ`, the cut of `v` (edges into `v` counted `+1`, out of `v`
  counted `-1`) and the boundary of `φ` (dual edges out of `φ` counted `+1`, into `φ` counted `-1`) are orthogonal.
  Equivalently: the boundary of every face of `G` is a closed walk of `G` (lines 4181-4182: "their signed sum around the
  boundary of every face of `G` is zero"), and the dual edges crossing the edges at a vertex `v` form a closed walk of
  `G^*` around `v`.
* `dual_cycle`: every integer circulation of `G^*` (an integer combination of closed walks of `G^*`: at each face the
  signed sum is zero) is a cut combination `e ↦ c(head e) - c(tail e)` of `G`. For a simple closed walk of `G^*` this is
  the Jordan curve fact of lines 4169-4171 (`c` is the indicator of the vertices of `G` on one side of the walk); a
  closed walk is a sum of simple closed walks (lines 4175-4176).
* `primal_cycle`: the same with `G` and `G^*` exchanged (used in "the same construction from `G^*` to `G`", lines
  4184-4185): every integer circulation of `G` is `e ↦ c(right e) - c(left e)` for some `c` on the faces. -/
structure PlaneDualPair (V F E : Type*) [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq F] where
  /-- The tail of an edge of `G`. -/
  tail : E → V
  /-- The head of an edge of `G`. -/
  head : E → V
  /-- The face on the left of an edge of `G`: the tail of the crossing dual edge. -/
  left : E → F
  /-- The face on the right of an edge of `G`: the head of the crossing dual edge. -/
  right : E → F
  connected : (Digraph.bidirected tail head).IsStronglyConnected
  dual_connected : (Digraph.bidirected left right).IsStronglyConnected
  orthogonal : ∀ (v : V) (φ : F), ∑ e, ((if head e = v then 1 else 0) - (if tail e = v then 1 else 0) : ℤ) *
    ((if left e = φ then 1 else 0) - (if right e = φ then 1 else 0)) = 0
  dual_cycle : ∀ z : E → ℤ,
    (∀ φ : F, ∑ e, z e * ((if left e = φ then 1 else 0) - (if right e = φ then 1 else 0)) = 0) →
      ∃ c : V → ℤ, ∀ e, z e = c (head e) - c (tail e)
  primal_cycle : ∀ z : E → ℤ,
    (∀ v : V, ∑ e, z e * ((if tail e = v then 1 else 0) - (if head e = v then 1 else 0)) = 0) →
      ∃ c : F → ℤ, ∀ e, z e = c (right e) - c (left e)

end LaplacianGrowth
