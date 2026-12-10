import LaplacianGrowth.Sandpile.GradientBound

/-!
# The discrete divergence identity on a locally finite simple graph (`x.discrete-divergence`)

`chapter-sandpile.tex`, exercise `x.discrete-divergence`; its solution is `chapter-solutions.tex`, lines 3967-3985.
For a list `l` of topplings from `σ₀` with odometer `u`, and a finite vertex set `U`, the sum of `σ_t - σ₀` over `U` is
the sum of `u(v) - u(w)` over the edges `{v, w}` with `w ∈ U` and `v ∉ U`.

Sandpiles live on the non-sink vertices; in `H.toDigraph` every neighbour of a vertex is a non-sink vertex.
-/

open LaplacianGrowth

namespace LaplacianGrowth.ExercisesRecurrent

variable {V : Type*}

/-- A vertex with a neighbour is not a sink of `H.toDigraph`. -/
theorem toDigraph_deg_ne_zero_of_adj (H : SimpleGraph V) [H.LocallyFinite] {v w : V} (h : H.Adj v w) :
    H.toDigraph.deg v ≠ 0 := by
  rw [H.toDigraph_deg v, ← H.card_neighborFinset_eq_degree v]
  exact Finset.card_ne_zero_of_mem ((H.mem_neighborFinset v w).2 h)

/-- The neighbours of `w`, as non-sink vertices of `H.toDigraph`: the index set of the book's sum `∑_{v ∼ w}`. -/
noncomputable def nonSinkNeighbors (H : SimpleGraph V) [H.LocallyFinite] (w : V) : Finset H.toDigraph.NonSink :=
  (H.neighborFinset w).subtype (fun v => H.toDigraph.deg v ≠ 0)

theorem mem_nonSinkNeighbors (H : SimpleGraph V) [H.LocallyFinite] (w : V) (v : H.toDigraph.NonSink) :
    v ∈ nonSinkNeighbors H w ↔ H.Adj w v.1 := by
  unfold nonSinkNeighbors
  rw [Finset.mem_subtype, H.mem_neighborFinset]

/-- Every neighbour is a non-sink vertex, so there are `deg w` of them. -/
theorem card_nonSinkNeighbors (H : SimpleGraph V) [H.LocallyFinite] (w : V) :
    (nonSinkNeighbors H w).card = H.toDigraph.deg w := by
  have hf : (H.neighborFinset w).filter (fun v => H.toDigraph.deg v ≠ 0) = H.neighborFinset w :=
    Finset.filter_true_of_mem fun v hv => toDigraph_deg_ne_zero_of_adj H ((H.mem_neighborFinset w v).1 hv).symm
  unfold nonSinkNeighbors
  rw [H.toDigraph_deg w, Finset.card_subtype, hf, H.card_neighborFinset_eq_degree w]

/-- Solution lines 3968-3973: expanding the graph Laplacian in `σ_t = σ₀ + uL` gives
`(σ_t - σ₀)(w) = ∑_{v ∼ w} (u(v) - u(w))`, with `u` the odometer of the toppling list `l`. -/
theorem toppleList_sub_eq_sum_nonSinkNeighbors [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    [H.LocallyFinite] (σ : H.toDigraph.Sandpile) (l : List H.toDigraph.NonSink) (w : H.toDigraph.NonSink) :
    H.toDigraph.toppleList σ l w - σ w = ∑ v ∈ nonSinkNeighbors H w.1, ((l.count v : ℤ) - (l.count w : ℤ)) := by
  have hS : ∀ x ∈ l, x ∈ l.toFinset ∪ nonSinkNeighbors H w.1 := fun x hx =>
    Finset.mem_union_left _ (List.mem_toFinset.2 hx)
  have hsub : nonSinkNeighbors H w.1 ⊆ l.toFinset ∪ nonSinkNeighbors H w.1 := Finset.subset_union_right
  have h1 : ∑ x ∈ nonSinkNeighbors H w.1, (l.count x : ℤ) * (H.toDigraph.adj x.1 w.1 : ℤ)
      = ∑ x ∈ l.toFinset ∪ nonSinkNeighbors H w.1, (l.count x : ℤ) * (H.toDigraph.adj x.1 w.1 : ℤ) := by
    refine Finset.sum_subset hsub fun x _ hx => ?_
    have hna : ¬ H.Adj x.1 w.1 := fun e => hx ((mem_nonSinkNeighbors H w.1 x).2 e.symm)
    rw [H.toDigraph_adj, if_neg hna, Nat.cast_zero, mul_zero]
  have hadj : ∑ x ∈ l.toFinset ∪ nonSinkNeighbors H w.1, (l.count x : ℤ) * (H.toDigraph.adj x.1 w.1 : ℤ)
      = ∑ x ∈ nonSinkNeighbors H w.1, (l.count x : ℤ) := by
    rw [← h1]
    refine Finset.sum_congr rfl fun x hx => ?_
    have ha : H.Adj x.1 w.1 := ((mem_nonSinkNeighbors H w.1 x).1 hx).symm
    rw [H.toDigraph_adj, if_pos ha, Nat.cast_one, mul_one]
  rw [H.toDigraph.toppleList_apply σ l _ hS w, hadj, Finset.sum_sub_distrib, Finset.sum_const,
    card_nonSinkNeighbors H w.1, nsmul_eq_mul]
  ring

/-- Solution lines 3981-3984: in the double sum over `w ∈ U` and the neighbours `v` of `w`, each edge with both
endpoints in `U` contributes two terms whose sum is zero; the terms with `v ∉ U` remain. -/
theorem sum_nonSinkNeighbors_eq_sum_not_mem [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    [H.LocallyFinite] (u : H.toDigraph.NonSink → ℤ) (U : Finset V) :
    ∑ w ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0), ∑ v ∈ nonSinkNeighbors H w.1, (u v - u w)
      = ∑ w ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0),
          ∑ v ∈ nonSinkNeighbors H w.1, (if v.1 ∉ U then u v - u w else 0) := by
  have hsplit : ∀ w : H.toDigraph.NonSink, ∑ v ∈ nonSinkNeighbors H w.1, (u v - u w)
      = ∑ v ∈ nonSinkNeighbors H w.1, (if v.1 ∈ U then u v - u w else 0)
        + ∑ v ∈ nonSinkNeighbors H w.1, (if v.1 ∉ U then u v - u w else 0) := by
    intro w
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : v.1 ∈ U
    · rw [if_pos h, if_neg (not_not.2 h), add_zero]
    · rw [if_neg h, if_pos h, zero_add]
  have hinner : ∀ w : H.toDigraph.NonSink, ∑ v ∈ nonSinkNeighbors H w.1, (if v.1 ∈ U then u v - u w else 0)
      = ∑ v ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0), (if H.Adj v.1 w.1 then u v - u w else 0) := by
    intro w
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_subtype, mem_nonSinkNeighbors H w.1 v]
    exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
  have hzero : ∑ w ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0),
      ∑ v ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0), (if H.Adj v.1 w.1 then u v - u w else 0) = 0 := by
    refine SimpleGraph.gradient_sum_antisymm _
      (fun w v : H.toDigraph.NonSink => if H.Adj v.1 w.1 then u v - u w else 0) fun a b => ?_
    show (if H.Adj b.1 a.1 then u b - u a else 0) = -(if H.Adj a.1 b.1 then u a - u b else 0)
    by_cases h : H.Adj a.1 b.1
    · rw [if_pos h, if_pos h.symm, neg_sub]
    · rw [if_neg h, if_neg fun e => h e.symm, neg_zero]
  calc ∑ w ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0), ∑ v ∈ nonSinkNeighbors H w.1, (u v - u w)
      = ∑ w ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0),
          (∑ v ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0), (if H.Adj v.1 w.1 then u v - u w else 0)
            + ∑ v ∈ nonSinkNeighbors H w.1, (if v.1 ∉ U then u v - u w else 0)) :=
        Finset.sum_congr rfl fun w _ => by rw [hsplit w, hinner w]
    _ = _ := by rw [Finset.sum_add_distrib, hzero, zero_add]

/-- The discrete divergence identity (`x.discrete-divergence`; solution lines 3967-3985): for a toppling list `l` from
`σ₀` on a locally finite simple graph and a finite vertex set `U`, the sum over `w ∈ U` and `v ∉ U` of
`(u(v) - u(w)) 1{v ∼ w}` equals the sum of `σ_t - σ₀` over `U`, where `u` is the odometer of `l`. Summing
`toppleList_sub_eq_sum_nonSinkNeighbors` over `w ∈ U` is lines 3975-3980. FILL (notation only): the sum over all
`v ∉ U` with the indicator of `v ∼ w` is the sum over the neighbours `v ∉ U` of `w`. -/
theorem discrete_divergence [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] [H.LocallyFinite]
    (σ₀ : H.toDigraph.Sandpile) (l : List H.toDigraph.NonSink) (U : Finset V) :
    ∑ w ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0),
        ∑ᶠ v : H.toDigraph.NonSink, (if v.1 ∉ U ∧ H.Adj v.1 w.1 then (l.count v : ℤ) - (l.count w : ℤ) else 0)
      = ∑ w ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0), (H.toDigraph.toppleList σ₀ l w - σ₀ w) := by
  have hfin : ∀ w : H.toDigraph.NonSink,
      ∑ᶠ v : H.toDigraph.NonSink, (if v.1 ∉ U ∧ H.Adj v.1 w.1 then (l.count v : ℤ) - (l.count w : ℤ) else 0)
        = ∑ v ∈ nonSinkNeighbors H w.1, (if v.1 ∉ U then (l.count v : ℤ) - (l.count w : ℤ) else 0) := by
    intro w
    have hsupp : Function.support (fun v : H.toDigraph.NonSink =>
        if v.1 ∉ U ∧ H.Adj v.1 w.1 then (l.count v : ℤ) - (l.count w : ℤ) else 0)
          ⊆ ↑(nonSinkNeighbors H w.1) := by
      intro v hv
      rw [Finset.mem_coe, mem_nonSinkNeighbors H w.1 v]
      by_contra hna
      exact (Function.mem_support.1 hv) (if_neg fun h => hna h.2.symm)
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine Finset.sum_congr rfl fun v hv => ?_
    have ha : H.Adj v.1 w.1 := ((mem_nonSinkNeighbors H w.1 v).1 hv).symm
    by_cases hU : v.1 ∈ U
    · rw [if_neg fun h => h.1 hU, if_neg (not_not.2 hU)]
    · rw [if_pos ⟨hU, ha⟩, if_pos hU]
  calc _ = ∑ w ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0),
          ∑ v ∈ nonSinkNeighbors H w.1, (if v.1 ∉ U then (l.count v : ℤ) - (l.count w : ℤ) else 0) :=
        Finset.sum_congr rfl fun w _ => hfin w
    _ = ∑ w ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0),
          ∑ v ∈ nonSinkNeighbors H w.1, ((l.count v : ℤ) - (l.count w : ℤ)) :=
        (sum_nonSinkNeighbors_eq_sum_not_mem H (fun v => (l.count v : ℤ)) U).symm
    _ = _ := Finset.sum_congr rfl fun w _ => (toppleList_sub_eq_sum_nonSinkNeighbors H σ₀ l w).symm

end LaplacianGrowth.ExercisesRecurrent
