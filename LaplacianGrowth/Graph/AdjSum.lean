import LaplacianGrowth.Graph.Digraph

/-!
# Sums of edge counts

`∑_{w ∈ F} a_{vw} ≤ deg v`, strictly if some out-edge of `v` does not end in a counted vertex.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Key identity: the summed edge counts `a_{v, f w}` over the counted vertices `w ∈ F` equal the number of out-edges
of `v` that end at some counted vertex. -/
theorem sum_adj_eq_card {W : Type*} (f : W → V) (hf : Function.Injective f) (v : V) (F : Finset W) (P : W → Prop)
    [DecidablePred P] :
    ∑ w ∈ F, (if P w then G.adj v (f w) else 0)
      = (Finset.univ.filter fun i : Fin (G.deg v) => ∃ w ∈ F, P w ∧ G.head v i = f w).card := by
  have hdisj : ((F.filter P : Finset W) : Set W).PairwiseDisjoint
      (fun w => Finset.univ.filter fun i : Fin (G.deg v) => G.head v i = f w) := by
    intro w _ w' _ hne
    apply Finset.disjoint_left.2
    intro i hi hi'
    apply hne
    apply hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact hi.symm.trans hi'
  have hE : (Finset.univ.filter fun i : Fin (G.deg v) => ∃ w ∈ F, P w ∧ G.head v i = f w)
      = (F.filter P).biUnion (fun w => Finset.univ.filter fun i : Fin (G.deg v) => G.head v i = f w) := by
    ext i
    simp [Finset.mem_biUnion, and_assoc]
  have hsum : ∑ w ∈ F, (if P w then G.adj v (f w) else 0) = ∑ w ∈ F.filter P, G.adj v (f w) :=
    (Finset.sum_filter P (fun w => G.adj v (f w))).symm
  rw [hE, hsum]
  exact (Finset.card_biUnion hdisj).symm

/-- Summing the edge counts `a_{vw}` over the vertices `w ∈ F` that satisfy `P` gives at most `deg v`. -/
theorem sum_adj_le {W : Type*} (f : W → V) (hf : Function.Injective f) (v : V) (F : Finset W) (P : W → Prop)
    [DecidablePred P] :
    ∑ w ∈ F, (if P w then G.adj v (f w) else 0) ≤ G.deg v := by
  rw [sum_adj_eq_card G f hf v F P]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- If the out-edge `i` of `v` does not end at any counted vertex, the sum is less than `deg v`. -/
theorem sum_adj_lt {W : Type*} (f : W → V) (hf : Function.Injective f) (v : V) (F : Finset W) (P : W → Prop)
    [DecidablePred P] (i : Fin (G.deg v)) (hi : ∀ w ∈ F, P w → G.head v i ≠ f w) :
    ∑ w ∈ F, (if P w then G.adj v (f w) else 0) < G.deg v := by
  rw [sum_adj_eq_card G f hf v F P]
  have hlt : (Finset.univ.filter fun j : Fin (G.deg v) => ∃ w ∈ F, P w ∧ G.head v j = f w) ⊂
      (Finset.univ : Finset (Fin (G.deg v))) := by
    rw [Finset.filter_ssubset]
    exact ⟨i, Finset.mem_univ _, fun ⟨w, hw, hPw, hh⟩ => hi w hw hPw hh⟩
  exact (Finset.card_lt_card hlt).trans_eq (by simp)

end LaplacianGrowth.Digraph
