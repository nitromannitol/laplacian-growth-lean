import LaplacianGrowth.Rotor.Recurrence

/-!
# An undirected graph with doubled edges is Eulerian
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
theorem isEulerianLF_of_isSymmetric (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) :
    G.IsEulerianLF := by
  refine ⟨hc, fun v => ?_⟩
  -- an in-neighbour `u` of `v` is an out-neighbour of `v`, by symmetry
  have hout : ∀ u, G.Adj u v → ∃ j, G.head v j = u := fun u h => (hsym u v).1 h
  -- an out-neighbour `u = head v j` of `v` has an out-edge back to `v`, by symmetry
  have hin : ∀ j : Fin (G.deg v), ∃ i : Fin (G.deg (G.head v j)), G.head (G.head v j) i = v :=
    fun j => (hsym v (G.head v j)).1 ⟨j, rfl⟩
  -- the in-edge at `v` determined by the out-index `j`
  let f : Fin (G.deg v) → {p : (u : V) × Fin (G.deg u) // G.head p.1 p.2 = v} :=
    fun j => ⟨⟨G.head v j, Classical.choose (hin j)⟩, Classical.choose_spec (hin j)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun j j' hjj => ?_, fun p => ?_⟩
    · have h1 : G.head v j = G.head v j' :=
        congrArg (fun p : {p : (u : V) × Fin (G.deg u) // G.head p.1 p.2 = v} => p.1.1) hjj
      exact hs.2 v h1
    · obtain ⟨⟨u, i⟩, h⟩ := p
      obtain ⟨j, hj⟩ := hout u ⟨i, h⟩
      refine ⟨j, ?_⟩
      subst hj
      have hci : Classical.choose (hin j) = i :=
        hs.2 (G.head v j) ((Classical.choose_spec (hin j)).trans h.symm)
      exact Subtype.ext (congrArg (Sigma.mk (G.head v j)) hci)
  rw [← Nat.card_eq_of_bijective f hf]
  exact Nat.card_fin _

end LaplacianGrowth.Digraph
