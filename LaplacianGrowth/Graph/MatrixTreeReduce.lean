import LaplacianGrowth.Rotor.Acyclic
import LaplacianGrowth.Graph.EulerianSink
import LaplacianGrowth.Graph.MatrixTreeZero
import LaplacianGrowth.Sandpile.Group

/-!
# Reducing the matrix tree theorem to a digraph with a global sink (case 2 of `p.mat`)

`chapter-rotor-basic.tex`, lines 612-613: if every vertex reaches `v`, deleting the out-edges of `v` makes `v` a global sink
and changes neither the reduced matrix nor the oriented spanning trees rooted at `v`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)


omit [Fintype V] in
theorem isGlobalSink_deleteOut_of_reaches {v : V} (h : ∀ x, G.Reaches x v) : (G.deleteOut v).IsGlobalSink v := by
  have reach : ∀ a, Relation.ReflTransGen G.Adj a v → Relation.ReflTransGen (G.deleteOut v).Adj a v := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x c hxc _ ih =>
      by_cases hx : x = v
      · subst hx
        exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head ((deleteOut_adj_iff G hx).2 hxc) ih
  unfold IsGlobalSink IsSink
  refine ⟨?_, fun x => reach x (h x)⟩
  show (if v = v then 0 else G.deg v) = 0
  exact if_pos rfl

theorem det_reduced_lap_eq_det_rLap {v : V} (h : ∀ x, G.Reaches x v) :
    Matrix.det (fun a b : {u : V // u ≠ v} => G.lap a.1 b.1) = (G.deleteOut v).rLap.det := by
  have hs : (G.deleteOut v).IsGlobalSink v := isGlobalSink_deleteOut_of_reaches G h
  -- the non-sink vertices of `G.deleteOut v` are exactly the vertices other than `v`
  have hne : ∀ a : (G.deleteOut v).NonSink, a.1 ≠ v := fun a hav => a.2 (by rw [hav]; exact hs.1)
  let e : {u : V // u ≠ v} ≃ (G.deleteOut v).NonSink :=
    { toFun := fun u => ⟨u.1, (G.deleteOut v).deg_ne_zero_of_ne hs u.2⟩
      invFun := fun a => ⟨a.1, hne a⟩
      left_inv := fun u => rfl
      right_inv := fun a => rfl }
  have hkey : Matrix.reindex e e (fun a b : {u : V // u ≠ v} => G.lap a.1 b.1) = (G.deleteOut v).rLap := by
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (deleteOut_lap_of_ne G (hne a) b.1).symm
  calc Matrix.det (fun a b : {u : V // u ≠ v} => G.lap a.1 b.1)
      = Matrix.det (Matrix.reindex e e (fun a b : {u : V // u ≠ v} => G.lap a.1 b.1)) :=
        (Matrix.det_reindex_self e _).symm
    _ = (G.deleteOut v).rLap.det := by rw [hkey]

theorem nonempty_orientedSpanningTree_equiv {v : V} (h : ∀ x, G.Reaches x v) :
    Nonempty (G.OrientedSpanningTree v ≃
      {ρ : (G.deleteOut v).RotorConfig {v} // (G.deleteOut v).IsAcyclic ρ}) := by
  have hs : (G.deleteOut v).IsGlobalSink v := isGlobalSink_deleteOut_of_reaches G h
  have hw : ∀ w : {u : V // u ∉ ({v} : Set V)}, w.1 ≠ v := fun w h' => w.2 (Set.mem_singleton_iff.2 h')
  -- a rotor configuration on `V ∖ {v}` is the same data for `G` and `G.deleteOut v`
  let e : G.RotorConfig {v} ≃ (G.deleteOut v).RotorConfig {v} :=
    Equiv.piCongrRight fun w => finCongr (deleteOut_deg_of_ne G (hw w)).symm
  -- following the rotors is the same in both digraphs
  have hnext : ∀ t : G.RotorConfig {v}, (G.deleteOut v).rotorNext (e t) = G.rotorNext t := by
    intro t
    funext u
    by_cases hu : u ∉ ({v} : Set V)
    · unfold rotorNext
      rw [dif_pos hu, dif_pos hu]
      rfl
    · unfold rotorNext
      rw [dif_neg hu, dif_neg hu]
  refine ⟨Equiv.subtypeEquiv e fun t => ?_⟩
  show (∀ u, ∃ n, (G.rotorNext t)^[n] u = v) ↔ (G.deleteOut v).IsAcyclic (e t)
  rw [(G.deleteOut v).isAcyclic_iff hs, hnext]

end LaplacianGrowth.Digraph
