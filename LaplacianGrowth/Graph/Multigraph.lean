import LaplacianGrowth.Graph.Digraph
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Set.Card

/-!
# Undirected multigraphs, regarded as digraphs, with some vertices made sinks

`chapter-sandpile.tex` (book pin `65beea4`, lines 424-430): an undirected multigraph without self-loops in which every vertex
has finite degree is regarded as a digraph by replacing each edge by two directed edges, one in each direction; given a set
`S` of vertices, the directed edges leaving `S` are deleted, so that the vertices of `S` become sinks.
-/

namespace LaplacianGrowth

/-- An undirected multigraph on `V` with edge type `E`, without self-loops, in which every vertex has finite degree: each
edge has an unordered pair of distinct endpoints, and finitely many edges meet each vertex. -/
structure Multigraph (V : Type*) (E : Type*) where
  /-- The endpoints of an edge. -/
  ends : E → Sym2 V
  /-- No self-loops. -/
  not_isDiag : ∀ e, ¬ (ends e).IsDiag
  /-- Every vertex has finite degree. -/
  finite_incident : ∀ v, {e | v ∈ ends e}.Finite

namespace Multigraph

variable {V : Type*} {E : Type*} (M : Multigraph V E)

/-- The edges meeting `v`. -/
noncomputable def incident (v : V) : Finset E := (M.finite_incident v).toFinset

theorem mem_incident {v : V} {e : E} : e ∈ M.incident v ↔ v ∈ M.ends e := by
  simp [incident]

/-- The degree of `v`: the number of edges meeting it. -/
noncomputable def degree (v : V) : ℕ := (M.incident v).card

/-- The `i`-th edge at `v`, in a fixed enumeration of the edges meeting `v`. -/
noncomputable def incidentEdge (v : V) (i : Fin (M.degree v)) : E := ((M.incident v).equivFin.symm i).1

theorem mem_ends_incidentEdge (v : V) (i : Fin (M.degree v)) : v ∈ M.ends (M.incidentEdge v i) :=
  (M.mem_incident).1 ((M.incident v).equivFin.symm i).2

/-- The multigraph as a digraph with the vertices of `S` made sinks: a vertex outside `S` has one out-edge along each edge
meeting it, to the other endpoint of that edge; a vertex of `S` has no out-edge. -/
noncomputable def toDigraph (S : Set V) : Digraph V := by
  classical
  exact
    { deg := fun v => if v ∈ S then 0 else M.degree v
      head := fun v i =>
        if h : v ∈ S then v
        else Sym2.Mem.other (M.mem_ends_incidentEdge v (Fin.cast (by simp [h]) i)) }

theorem toDigraph_deg_of_mem {S : Set V} {v : V} (h : v ∈ S) : (M.toDigraph S).deg v = 0 := by
  classical
  simp [toDigraph, h]

theorem toDigraph_deg_of_not_mem {S : Set V} {v : V} (h : v ∉ S) : (M.toDigraph S).deg v = M.degree v := by
  classical
  simp [toDigraph, h]

end Multigraph

/-- Sanity instance: two vertices joined by two parallel edges. Each vertex has degree `2`; making vertex `1` a sink leaves
vertex `0` with its two out-edges and removes those of `1`. -/
noncomputable def Multigraph.doubleEdge : Multigraph (Fin 2) (Fin 2) where
  ends _ := s(0, 1)
  not_isDiag _ := by simp
  finite_incident _ := Set.toFinite _

example : Multigraph.doubleEdge.degree 0 = 2 ∧ (Multigraph.doubleEdge.toDigraph {1}).deg 1 = 0 ∧
    (Multigraph.doubleEdge.toDigraph {1}).deg 0 = 2 := by
  refine ⟨?_, Multigraph.doubleEdge.toDigraph_deg_of_mem rfl, ?_⟩
  · simp [Multigraph.degree, Multigraph.incident, Multigraph.doubleEdge]
  · rw [Multigraph.doubleEdge.toDigraph_deg_of_not_mem (by simp)]
    simp [Multigraph.degree, Multigraph.incident, Multigraph.doubleEdge]

end LaplacianGrowth
