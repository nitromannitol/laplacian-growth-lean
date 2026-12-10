import LaplacianGrowth.Graph.UndirectedLemmas
import LaplacianGrowth.Sandpile.ToppledEdgesMulti
import LaplacianGrowth.Sandpile.InfiniteGraph

/-!
# A finite simple graph as a multigraph, for `l.toppled-edges`

`chapter-sandpile.tex` (book pin `65beea4`), lines 424-429: an undirected (multi)graph is regarded as a digraph by
replacing each edge by two directed edges. A finite simple graph `H` is the multigraph whose edges are the edges of `H`,
each with its two vertices as ends (`SimpleGraph.toMultigraph`). With no vertex made a sink, its digraph has the out-degrees
and the edge counts `a_{vw}` of `H.toDigraph`, so legal toppling sequences and grain counts carry over
(`Digraph.isLegal_map_nsCast`). This is the bridge through which the proof of `l.lemma:stabilize-finite-graph-no-sink` (a)
(lines 485-490) applies `l.toppled-edges` (lines 430-437, the library lemma `Multigraph.encard_edges_toppled_le`) with
`S = ∅`.
-/

open LaplacianGrowth

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] {G₁ G₂ : Digraph V}

/-- A non-sink of `G₁` as a non-sink of `G₂`, when the two digraphs have the same out-degrees. -/
def nsCast (hdeg : ∀ v, G₁.deg v = G₂.deg v) (x : G₁.NonSink) : G₂.NonSink :=
  ⟨x.1, by rw [← hdeg]; exact x.2⟩

/-- One toppling carries over between two digraphs with the same out-degrees and the same edge counts `a_{vw}`. -/
theorem topple_nsCast (hdeg : ∀ v, G₁.deg v = G₂.deg v) (hadj : ∀ (v : G₁.NonSink) w, G₁.adj v.1 w = G₂.adj v.1 w)
    (σ₁ : G₁.Sandpile) (σ₂ : G₂.Sandpile) (hσ : ∀ x, σ₂ (nsCast hdeg x) = σ₁ x) (v : G₁.NonSink) :
    ∀ x, G₂.topple σ₂ (nsCast hdeg v) (nsCast hdeg x) = G₁.topple σ₁ v x := by
  intro x
  rw [topple_apply, topple_apply, hσ x]
  have hiff : nsCast hdeg x = nsCast hdeg v ↔ x = v := by
    simp only [nsCast, Subtype.ext_iff]
  by_cases hxv : x = v
  · rw [if_pos (hiff.2 hxv), if_pos hxv]
    simp only [nsCast, hadj v, hdeg]
  · rw [if_neg (fun h => hxv (hiff.1 h)), if_neg hxv]
    simp only [nsCast, hadj v]

/-- A legal toppling sequence carries over between two digraphs with the same out-degrees and the same edge counts. -/
theorem isLegal_map_nsCast (hdeg : ∀ v, G₁.deg v = G₂.deg v)
    (hadj : ∀ (v : G₁.NonSink) w, G₁.adj v.1 w = G₂.adj v.1 w) (l : List G₁.NonSink) :
    ∀ (σ₁ : G₁.Sandpile) (σ₂ : G₂.Sandpile), (∀ x, σ₂ (nsCast hdeg x) = σ₁ x) → G₁.IsLegal σ₁ l →
      G₂.IsLegal σ₂ (l.map (nsCast hdeg)) := by
  induction l with
  | nil => intro _ _ _ _; exact isLegal_nil _ _
  | cons v l ih =>
    intro σ₁ σ₂ hσ hl
    obtain ⟨hv, hl'⟩ := (isLegal_cons G₁ σ₁ v l).1 hl
    rw [List.map_cons, isLegal_cons]
    refine ⟨?_, ih _ _ (topple_nsCast hdeg hadj σ₁ σ₂ hσ v) hl'⟩
    show (G₂.deg v.1 : ℤ) ≤ σ₂ (nsCast hdeg v)
    rw [hσ v, ← hdeg]
    exact hv

end LaplacianGrowth.Digraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The finite simple graph `H` as a multigraph: its edges are the edges of `H`, and the ends of an edge are its two
vertices. -/
def toMultigraph : Multigraph V H.edgeSet where
  ends e := e.1
  not_isDiag e := H.not_isDiag_of_mem_edgeSet e.2
  finite_incident _ := Set.toFinite _

/-- Sanity: the degree of `v` in the multigraph of `H` is its degree in `H`. -/
theorem toMultigraph_degree (v : V) : H.toMultigraph.degree v = H.degree v := by
  rw [← H.card_incidenceFinset_eq_degree v]
  unfold Multigraph.degree
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    rw [H.mem_incidenceFinset]
    exact ⟨e.2, H.toMultigraph.mem_incident.1 he⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro e he
    rw [H.mem_incidenceFinset] at he
    exact ⟨⟨e, he.1⟩, H.toMultigraph.mem_incident.2 he.2, rfl⟩

/-- With no vertex made a sink, the out-degrees of the multigraph of `H` are those of `H.toDigraph`. -/
theorem toDigraph_deg_toMultigraph (v : V) : H.toDigraph.deg v = (H.toMultigraph.toDigraph ∅).deg v := by
  rw [H.toMultigraph.toDigraph_deg_of_not_mem (Set.notMem_empty v), toMultigraph_degree, toDigraph_deg]

/-- With no vertex made a sink, the edge counts `a_{vw}` of the multigraph of `H` are those of `H.toDigraph`: one edge
from `v` to `w` exactly when `v` and `w` are adjacent. -/
theorem toDigraph_adj_toMultigraph (v : H.toDigraph.NonSink) (w : V) :
    H.toDigraph.adj v.1 w = (H.toMultigraph.toDigraph ∅).adj v.1 w := by
  have h1 := LaplacianGrowth.InfiniteGraph.adj_toDigraph H.toMultigraph (S := ∅)
    (LaplacianGrowth.Digraph.nsCast H.toDigraph_deg_toMultigraph v) w
  change _ = (H.toMultigraph.toDigraph ∅).adj (LaplacianGrowth.Digraph.nsCast H.toDigraph_deg_toMultigraph v).1 w
  rw [h1, H.toDigraph_adj]
  by_cases h : H.Adj v.1 w
  · rw [if_pos h, eq_comm, Finset.card_eq_one]
    refine ⟨⟨s(v.1, w), h⟩, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · rw [Finset.mem_filter, H.toMultigraph.mem_incident]
      exact ⟨Sym2.mem_mk_left _ _, rfl⟩
    · intro e he
      exact Subtype.ext (Finset.mem_filter.1 he).2
  · rw [if_neg h, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ he
    have h2 := e.2
    change e.1 = s(v.1, w) at he
    rw [he, mem_edgeSet] at h2
    exact h h2

/-- The heights of a sandpile on `H`, read on the multigraph of `H`. -/
noncomputable def toMultigraphSandpile (σ : H.toDigraph.Sandpile) : (H.toMultigraph.toDigraph ∅).Sandpile :=
  fun y => σ (LaplacianGrowth.Digraph.nsCast (fun v => (H.toDigraph_deg_toMultigraph v).symm) y)

/-- The grain count is the same on `H` and on its multigraph. -/
theorem finsum_toMultigraphSandpile (σ : H.toDigraph.Sandpile) :
    ∑ᶠ x, H.toMultigraphSandpile σ x = ∑ v, σ v := by
  rw [finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv
    ⟨LaplacianGrowth.Digraph.nsCast (fun v => (H.toDigraph_deg_toMultigraph v).symm),
      LaplacianGrowth.Digraph.nsCast H.toDigraph_deg_toMultigraph, fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

/-- `l.toppled-edges` (book lines 430-437) on a finite simple graph `H` with `S = ∅`, through its multigraph: for a legal
toppling sequence `l` from `σ₀ ≥ 0`, at most `N = ∑ σ₀` edges of `H` have an endpoint that topples in `l`. -/
theorem encard_edges_toppled_le_toMultigraph (σ₀ : H.toDigraph.Sandpile) (h0 : 0 ≤ σ₀) (l : List H.toDigraph.NonSink)
    (hl : H.toDigraph.IsLegal σ₀ l) :
    {e : H.edgeSet | ∃ v ∈ l, v.1 ∈ e.1}.encard ≤ ((∑ v, σ₀ v).toNat : ℕ∞) := by
  have hlegal := LaplacianGrowth.Digraph.isLegal_map_nsCast H.toDigraph_deg_toMultigraph H.toDigraph_adj_toMultigraph l σ₀
    (H.toMultigraphSandpile σ₀) (fun _ => rfl) hl
  have h0' : 0 ≤ H.toMultigraphSandpile σ₀ := fun y => h0 _
  have key := H.toMultigraph.encard_edges_toppled_le ∅ (H.toMultigraphSandpile σ₀) h0' (Set.toFinite _) _ hlegal
  rw [finsum_toMultigraphSandpile] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  ext e
  simp only [Set.mem_setOf_eq, List.mem_map]
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨_, ⟨v, hv, rfl⟩, he⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, he⟩
    exact ⟨v, hv, he⟩

end SimpleGraph
