import LaplacianGrowth.Rotor.MatrixTreeAction
import LaplacianGrowth.Graph.MatrixTreeZero
import LaplacianGrowth.Graph.MatrixTreeReduce

/-!
# `chapter-rotor-basic.tex`: the matrix tree theorem (`p.mat`)

The proof of `p.mat` from case 1 (`Graph/MatrixTreeZero.lean`) and case 2 (`Graph/MatrixTreeReduce.lean`,
`Rotor/MatrixTreeAction.lean`), as in the book's proof (lines 602-618).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `p.mat`. The statement is the frozen statement `Statement.p_mat` for fixed `G` and `v`. -/
theorem natCard_orientedSpanningTree_eq_det (G : Digraph V) (v : V) :
    (Nat.card (G.OrientedSpanningTree v) : ℤ) = Matrix.det (fun a b : {u : V // u ≠ v} => G.lap a.1 b.1) := by
  by_cases h : ∀ x, G.Reaches x v
  · obtain ⟨e⟩ := G.nonempty_orientedSpanningTree_equiv h
    rw [Nat.card_congr e, G.det_reduced_lap_eq_det_rLap h]
    exact (G.deleteOut v).natCard_acyclic_eq_det_of_action (G.isGlobalSink_deleteOut_of_reaches h)
  · push Not at h
    obtain ⟨x, hx⟩ := h
    haveI := G.isEmpty_orientedSpanningTree hx
    rw [Nat.card_of_isEmpty, G.det_reduced_lap_eq_zero hx]
    simp

end LaplacianGrowth.Digraph
