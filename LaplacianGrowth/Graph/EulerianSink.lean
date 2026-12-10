import LaplacianGrowth.Graph.Eulerian

/-!
# Eulerian digraphs with sink
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (H : Digraph V)

/-- Two head functions on `Fin m` and `Fin n` that agree through a cast `m = n` take the value `w` equally often. -/
theorem card_filter_head_eq {m n : ℕ} (h : m = n) {α : Type*} [DecidableEq α] (f : Fin m → α) (g : Fin n → α)
    (hfg : ∀ i : Fin m, g (Fin.cast h i) = f i) (w : α) :
    (Finset.univ.filter fun i : Fin m => f i = w).card = (Finset.univ.filter fun j : Fin n => g j = w).card := by
  subst h
  have hfg' : f = g := funext fun i => (hfg i).symm
  rw [hfg']

/-- If the `i`-th out-edge of `a` goes to `c`, then there is at least one edge from `a` to `c`. -/
theorem adj_pos_of_head {a c : V} (i : Fin (H.deg a)) (hi : H.head a i = c) : 0 < H.adj a c := by
  unfold adj
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

theorem deleteOut_deg_of_ne {s v : V} (hv : v ≠ s) : (H.deleteOut s).deg v = H.deg v := by
  show (if v = s then 0 else H.deg v) = H.deg v
  exact if_neg hv

theorem deleteOut_adj_of_ne {s v : V} (hv : v ≠ s) (w : V) : (H.deleteOut s).adj v w = H.adj v w := by
  unfold adj
  exact card_filter_head_eq (deleteOut_deg_of_ne H hv) (fun i => (H.deleteOut s).head v i)
    (fun j => H.head v j) (fun _ => rfl) w

theorem deleteOut_adj_self (s w : V) : (H.deleteOut s).adj s w = 0 := by
  have h0 : (H.deleteOut s).deg s = 0 := by
    show (if s = s then 0 else H.deg s) = 0
    exact if_pos rfl
  unfold adj
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have hi := i.2
  omega

/-- An edge of `H` not leaving `s` is an edge of `H.deleteOut s`. -/
theorem deleteOut_adj_iff {s v w : V} (hv : v ≠ s) : (H.deleteOut s).Adj v w ↔ H.Adj v w := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Fin.cast (deleteOut_deg_of_ne H hv) i, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨Fin.cast (deleteOut_deg_of_ne H hv).symm j, hj⟩

/-- In a strongly connected digraph, deleting the out-edges of `s` makes `s` a global sink. -/
theorem isGlobalSink_deleteOut (hH : H.IsStronglyConnected) (s : V) : (H.deleteOut s).IsGlobalSink s := by
  have reach : ∀ a, Relation.ReflTransGen H.Adj a s → Relation.ReflTransGen (H.deleteOut s).Adj a s := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x c hxc _ ih =>
      by_cases hx : x = s
      · subst hx
        exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head ((deleteOut_adj_iff H hx).2 hxc) ih
  unfold IsGlobalSink IsSink
  refine ⟨?_, fun v => reach v (hH v s)⟩
  show (if s = s then 0 else H.deg s) = 0
  exact if_pos rfl

theorem deleteOut_indeg [Fintype V] {s v : V} (_hv : v ≠ s) :
    (H.deleteOut s).indeg v + H.adj s v = H.indeg v := by
  have h1 : ∑ u, (H.deleteOut s).adj u v = ∑ u ∈ Finset.univ.erase s, H.adj u v := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s), deleteOut_adj_self, add_zero]
    exact Finset.sum_congr rfl fun u hu => deleteOut_adj_of_ne H (Finset.ne_of_mem_erase hu) v
  have h2 : ∑ u, H.adj u v = ∑ u ∈ Finset.univ.erase s, H.adj u v + H.adj s v :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ s)).symm
  unfold indeg
  rw [h1, h2]

/-- A path from `s` to `w ≠ s` in `H`, cut after its last visit to `s`: some `v` with an edge `s → v` reaches `w` in
`H.deleteOut s`. -/
theorem exists_adj_reaches_deleteOut {s w : V} (hw : w ≠ s) (h : H.Reaches s w) :
    ∃ v, H.adj s v ≠ 0 ∧ (H.deleteOut s).Reaches v w := by
  have key : ∀ a, Relation.ReflTransGen H.Adj a w →
      (a = s → ∃ v, H.adj s v ≠ 0 ∧ (H.deleteOut s).Reaches v w) ∧
      (a ≠ s → (H.deleteOut s).Reaches a w ∨ ∃ v, H.adj s v ≠ 0 ∧ (H.deleteOut s).Reaches v w) := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨fun h' => absurd h' hw, fun _ => Or.inl Relation.ReflTransGen.refl⟩
    | @head x c hxc _ ih =>
      constructor
      · intro hx
        by_cases hcs : c = s
        · exact ih.1 hcs
        · rcases ih.2 hcs with hr | hE
          · obtain ⟨i, hi⟩ := hxc
            refine ⟨c, ?_, hr⟩
            rw [← hx]
            exact (adj_pos_of_head H i hi).ne'
          · exact hE
      · intro hx
        by_cases hcs : c = s
        · exact Or.inr (ih.1 hcs)
        · rcases ih.2 hcs with hr | hE
          · exact Or.inl (Relation.ReflTransGen.head ((deleteOut_adj_iff H hx).2 hxc) hr)
          · exact Or.inr hE
  exact (key s h).1 rfl

end LaplacianGrowth.Digraph

/-! Moved from `Sandpile/EulerianSinkGroup.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] (H : Digraph V)

omit [Fintype V] in
/-- Deleting the out-edges of `s` does not change the row of `v ≠ s` of the Laplacian. -/
theorem deleteOut_lap_of_ne {s v : V} (hv : v ≠ s) (w : V) : (H.deleteOut s).lap v w = H.lap v w := by
  simp only [Digraph.lap, deleteOut_deg_of_ne H hv, deleteOut_adj_of_ne H hv]

end

end LaplacianGrowth.Digraph
