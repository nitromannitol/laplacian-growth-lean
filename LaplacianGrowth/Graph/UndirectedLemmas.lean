import LaplacianGrowth.Graph.Undirected
import LaplacianGrowth.Sandpile.Toppling

/-!
# Basic facts about `SimpleGraph.toDigraph`
-/

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] [H.LocallyFinite]

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem toDigraph_deg (v : V) : H.toDigraph.deg v = H.degree v := rfl

omit [DecidableEq V] [DecidableRel H.Adj] in
/-- The out-edges of `v` are numbered injectively: distinct indices give distinct heads. -/
theorem toDigraph_head_injective (v : V) : Function.Injective (H.toDigraph.head v) := by
  intro i j hij
  have h1 : (H.neighborFinset v).equivFin.symm (Fin.cast (H.card_neighborFinset_eq_degree v).symm i)
      = (H.neighborFinset v).equivFin.symm (Fin.cast (H.card_neighborFinset_eq_degree v).symm j) :=
    Subtype.ext hij
  exact Fin.ext (congrArg Fin.val ((H.neighborFinset v).equivFin.symm.injective h1))

omit [DecidableEq V] [DecidableRel H.Adj] in
/-- Every neighbour of `v` is the head of some out-edge of `v`. -/
theorem toDigraph_exists_head (v w : V) (h : H.Adj v w) : ∃ i, H.toDigraph.head v i = w := by
  refine ⟨Fin.cast (H.card_neighborFinset_eq_degree v) ((H.neighborFinset v).equivFin ⟨w, (H.mem_neighborFinset v w).2 h⟩), ?_⟩
  show ((H.neighborFinset v).equivFin.symm (Fin.cast (H.card_neighborFinset_eq_degree v).symm
    (Fin.cast (H.card_neighborFinset_eq_degree v) ((H.neighborFinset v).equivFin ⟨w, _⟩)))).1 = w
  rw [Fin.cast_cast, Fin.cast_eq_self]
  exact congrArg Subtype.val ((H.neighborFinset v).equivFin.symm_apply_apply _)

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem toDigraph_head_adj (v : V) (i : Fin (H.toDigraph.deg v)) : H.Adj v (H.toDigraph.head v i) := by
  exact (H.mem_neighborFinset v _).1 ((H.neighborFinset v).equivFin.symm _).2

/-- Each edge is doubled: `a_{vw} = 1` if `v ~ w`, else `0`. -/
theorem toDigraph_adj (v w : V) : H.toDigraph.adj v w = if H.Adj v w then 1 else 0 := by
  unfold LaplacianGrowth.Digraph.adj
  split_ifs with h
  · obtain ⟨i, hi⟩ := H.toDigraph_exists_head v w h
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => H.toDigraph_head_injective v (hj.trans hi.symm), fun hj => by rw [hj]; exact hi⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    apply h
    rw [← hi]
    exact H.toDigraph_head_adj v i

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem toDigraph_Adj_iff (v w : V) : H.toDigraph.Adj v w ↔ H.Adj v w := by
  constructor
  · rintro ⟨i, rfl⟩
    exact H.toDigraph_head_adj v i
  · intro h
    exact H.toDigraph_exists_head v w h

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem toDigraph_reaches_iff (v w : V) : H.toDigraph.Reaches v w ↔ H.Reachable v w := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  unfold LaplacianGrowth.Digraph.Reaches
  constructor
  · intro h
    exact Relation.ReflTransGen.mono (fun (a b : V) (hab : H.toDigraph.Adj a b) => (H.toDigraph_Adj_iff a b).1 hab)
      v w h
  · intro h
    exact Relation.ReflTransGen.mono (fun (a b : V) (hab : H.Adj a b) => (H.toDigraph_Adj_iff a b).2 hab) v w h

omit [DecidableEq V] [DecidableRel H.Adj] in
/-- In a connected graph with at least two vertices, no vertex is a sink. -/
theorem toDigraph_deg_ne_zero [Fintype V] (hc : H.Connected) (h2 : 2 ≤ Fintype.card V) (v : V) :
    H.toDigraph.deg v ≠ 0 := by
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  obtain ⟨p⟩ := hc.preconnected v w
  have hpos : 0 < H.degree v := by
    rw [SimpleGraph.degree_pos_iff_exists_adj]
    cases p with
    | nil => exact absurd rfl hw
    | cons h _ => exact ⟨_, h⟩
  exact hpos.ne'

/-- Without sinks, toppling conserves the total number of grains. -/
theorem sum_topple [Fintype V] (hc : H.Connected) (h2 : 2 ≤ Fintype.card V) (σ : H.toDigraph.Sandpile)
    (v : H.toDigraph.NonSink) : ∑ w, H.toDigraph.topple σ v w = ∑ w, σ w := by
  have hall : ∀ x : V, H.toDigraph.deg x ≠ 0 := fun x => H.toDigraph_deg_ne_zero hc h2 x
  have hsum : ∑ w : H.toDigraph.NonSink, (H.toDigraph.adj v w : ℤ) = (H.toDigraph.deg v : ℤ) := by
    refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _
      (fun x : V => ((H.toDigraph.adj v x : ℕ) : ℤ)) (fun x => rfl)).trans ?_
    have hf : (Finset.univ.filter (H.Adj v)).card = H.degree v := by
      rw [← H.card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp
    simp only [toDigraph_adj, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_boole]
    exact_mod_cast hf
  unfold LaplacianGrowth.Digraph.topple
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum]
  simp

end SimpleGraph
