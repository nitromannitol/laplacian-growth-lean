import LaplacianGrowth.Graph.Eulerian

/-!
# Counting the directed edges of a finite digraph

The directed edges of `G : Digraph V` are the pairs `⟨u, i⟩`, `i : Fin (G.deg u)`; the edge `⟨u, i⟩` goes from `u` to
`G.head u i`. This file counts them by their first vertex (out-degree) and by their last vertex (in-degree), and proves the
counting step of the solution of `x.stronglyconnectedequiv` (`chapter-solutions.tex` at `65beea4`, lines 4103-4110): if
`indeg = deg` at every vertex, then for every set `W` of vertices the number of edges from `W` to `V ∖ W` equals the number
of edges from `V ∖ W` to `W`.
-/

namespace LaplacianGrowth.Digraph.ExercisesEulerian

variable {V : Type*}

/-- The directed edges of `G`: the edge `⟨u, i⟩` goes from `u` to `G.head u i`. -/
abbrev Edge (G : Digraph V) : Type _ := (u : V) × Fin (G.deg u)

/-- The edges from `u` with a property `P` correspond to the indices `i : Fin (G.deg u)` with `P ⟨u, i⟩`. -/
theorem card_filter_and_fst [DecidableEq V] [Fintype V] (G : Digraph V) (u : V) (P : Edge G → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun e : Edge G => P e ∧ e.1 = u).card
      = (Finset.univ.filter fun i : Fin (G.deg u) => P ⟨u, i⟩).card := by
  have h := Finset.card_map (s := Finset.univ.filter fun i : Fin (G.deg u) => P ⟨u, i⟩)
    (⟨fun i : Fin (G.deg u) => (⟨u, i⟩ : Edge G), fun _ _ hij => eq_of_heq (Sigma.mk.inj hij).2⟩ :
      Fin (G.deg u) ↪ Edge G)
  rw [← h]
  congr 1
  ext ⟨w, i⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hP, rfl⟩
    exact ⟨i, hP, rfl⟩
  · rintro ⟨j, hj, hji⟩
    cases hji
    exact ⟨hj, rfl⟩

/-- The number of edges from `v` is the out-degree of `v`. -/
theorem card_filter_fst [DecidableEq V] [Fintype V] (G : Digraph V) (v : V) :
    (Finset.univ.filter fun e : Edge G => e.1 = v).card = G.deg v := by
  have h := card_filter_and_fst G v (fun _ => True)
  simp only [true_and, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The number of edges into `v` is the in-degree of `v`. -/
theorem card_filter_head [DecidableEq V] [Fintype V] (G : Digraph V) (v : V) :
    (Finset.univ.filter fun e : Edge G => G.head e.1 e.2 = v).card = G.indeg v := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Edge G => e.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  simp only [indeg, adj]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.filter_filter]
  exact card_filter_and_fst G u (fun e => G.head e.1 e.2 = v)

/-- Summing the out-degrees over `W` counts the edges that start in `W` (`chapter-solutions.tex` line 4103, "summing the
balance condition over `W`"). -/
theorem sum_deg_eq_card [DecidableEq V] [Fintype V] (G : Digraph V) (W : Finset V) :
    ∑ v ∈ W, G.deg v = (Finset.univ.filter fun e : Edge G => e.1 ∈ W).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Edge G => e.1) (t := W)
    (fun e he => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← card_filter_fst G v]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨by rw [h]; exact hv, h⟩, fun h => h.2⟩

/-- Summing the in-degrees over `W` counts the edges that end in `W` (`chapter-solutions.tex` line 4103). -/
theorem sum_indeg_eq_card [DecidableEq V] [Fintype V] (G : Digraph V) (W : Finset V) :
    ∑ v ∈ W, G.indeg v = (Finset.univ.filter fun e : Edge G => G.head e.1 e.2 ∈ W).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Edge G => G.head e.1 e.2) (t := W)
    (fun e he => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← card_filter_head G v]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨by rw [h]; exact hv, h⟩, fun h => h.2⟩

/-- `chapter-solutions.tex` lines 4103-4109: if `indeg = deg` at every vertex, then, the contributions of the edges with
both endpoints in `W` cancelling, the number of edges from `W` to `V ∖ W` equals the number of edges from `V ∖ W` to
`W`. -/
theorem card_out_eq_card_in [DecidableEq V] [Fintype V] (G : Digraph V) (hbal : ∀ v, G.indeg v = G.deg v)
    (W : Finset V) :
    (Finset.univ.filter fun e : Edge G => e.1 ∈ W ∧ G.head e.1 e.2 ∉ W).card
      = (Finset.univ.filter fun e : Edge G => G.head e.1 e.2 ∈ W ∧ e.1 ∉ W).card := by
  have h1 := sum_deg_eq_card G W
  have h2 := sum_indeg_eq_card G W
  have h3 : ∑ v ∈ W, G.indeg v = ∑ v ∈ W, G.deg v := Finset.sum_congr rfl fun v _ => hbal v
  have h4 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun e : Edge G => e.1 ∈ W)
    (fun e : Edge G => G.head e.1 e.2 ∈ W)
  have h5 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun e : Edge G => G.head e.1 e.2 ∈ W)
    (fun e : Edge G => e.1 ∈ W)
  simp only [Finset.filter_filter] at h4 h5
  have h6 : (Finset.univ.filter fun e : Edge G => e.1 ∈ W ∧ G.head e.1 e.2 ∈ W).card
      = (Finset.univ.filter fun e : Edge G => G.head e.1 e.2 ∈ W ∧ e.1 ∈ W).card := by
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  omega

end LaplacianGrowth.Digraph.ExercisesEulerian
