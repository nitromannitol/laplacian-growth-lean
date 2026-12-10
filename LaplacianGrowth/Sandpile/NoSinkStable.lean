import LaplacianGrowth.Graph.UndirectedLemmas
import LaplacianGrowth.Sandpile.Forbidden

/-!
# Two adjacent vertices never topple in a stabilization (`l.lemma:stabilize-dichot` (a))
-/

open LaplacianGrowth

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Column sums of the adjacency numbers: `∑ u, a_{uv} = deg v`, when there are no sinks. -/
theorem sum_adj_col (hc : H.Connected) (h2 : 2 ≤ Fintype.card V) (v : V) :
    ∑ u : H.toDigraph.NonSink, (H.toDigraph.adj u.1 v : ℤ) = (H.toDigraph.deg v : ℤ) := by
  have hall : ∀ x : V, H.toDigraph.deg x ≠ 0 := fun x => H.toDigraph_deg_ne_zero hc h2 x
  refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _
    (fun x : V => ((H.toDigraph.adj x v : ℕ) : ℤ)) (fun x => rfl)).trans ?_
  have hf : (Finset.univ.filter (fun x => H.Adj x v)).card = H.degree v := by
    rw [← H.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.adj_comm]
  simp only [toDigraph_adj, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_boole, toDigraph_deg]
  exact_mod_cast hf

theorem exists_adj_not_mem_of_isStable (hc : H.Connected) (h2 : 2 ≤ Fintype.card V) (σ₀ : H.toDigraph.Sandpile)
    (hσ₀ : 0 ≤ σ₀) (l : List H.toDigraph.NonSink) (hl : H.toDigraph.IsLegal σ₀ l)
    (hst : H.toDigraph.IsStable (H.toDigraph.toppleList σ₀ l)) :
    ∃ v w : H.toDigraph.NonSink, H.Adj v.1 w.1 ∧ v ∉ l ∧ w ∉ l := by
  -- Step 1: some non-sink vertex does not occur in `l`
  have hx : ∃ x : H.toDigraph.NonSink, x ∉ l := by
    by_contra hcon
    push Not at hcon
    obtain ⟨v0⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card V)
    have hA : (Finset.univ : Finset H.toDigraph.NonSink).Nonempty :=
      ⟨⟨v0, H.toDigraph_deg_ne_zero hc h2 v0⟩, Finset.mem_univ _⟩
    obtain ⟨v, -, hle⟩ := LaplacianGrowth.Digraph.exists_mem_le_toppleList H.toDigraph σ₀ l hl Finset.univ
      hA (fun x _ => hcon x)
    have hs := hst v
    have hsum := H.sum_adj_col hc h2 v.1
    linarith
  obtain ⟨x, hxl⟩ := hx
  -- Step 2: `x` has a neighbour that does not occur in `l`
  have hcount : (l.count x : ℤ) = 0 := by
    rw [List.count_eq_zero.2 hxl, Nat.cast_zero]
  have hy : ∃ y : H.toDigraph.NonSink, H.Adj x.1 y.1 ∧ y ∉ l := by
    by_contra hcon
    push Not at hcon
    -- every neighbour of `x` occurs in `l`, so each `u` contributes at least `adj u x`
    have hterm : ∀ u : H.toDigraph.NonSink,
        (H.toDigraph.adj u.1 x.1 : ℤ) ≤ (l.count u : ℤ) * (H.toDigraph.adj u.1 x.1 : ℤ) := by
      intro u
      rw [toDigraph_adj]
      split_ifs with hu
      · have hmem : u ∈ l := hcon u hu.symm
        have hpos : (1 : ℤ) ≤ (l.count u : ℤ) := by
          exact_mod_cast List.one_le_count_iff.2 hmem
        push_cast
        linarith
      · simp
    have hheight := LaplacianGrowth.Digraph.toppleList_apply H.toDigraph σ₀ l Finset.univ
      (fun y _ => Finset.mem_univ y) x
    rw [hcount, zero_mul, sub_zero] at hheight
    have hsum := H.sum_adj_col hc h2 x.1
    have hsle : ∑ u : H.toDigraph.NonSink, (H.toDigraph.adj u.1 x.1 : ℤ)
        ≤ ∑ u : H.toDigraph.NonSink, (l.count u : ℤ) * (H.toDigraph.adj u.1 x.1 : ℤ) :=
      Finset.sum_le_sum (fun u _ => hterm u)
    have hσ : (0 : ℤ) ≤ σ₀ x := hσ₀ x
    have hs := hst x
    linarith
  obtain ⟨y, hxy, hyl⟩ := hy
  exact ⟨x, y, hxy, hxl, hyl⟩

end SimpleGraph
