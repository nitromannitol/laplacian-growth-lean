import LaplacianGrowth.Sandpile.Accessible

/-!
# Accessible sandpiles: chains of steps as finite sequences

Moved from `LaplacianGrowth/Book/Definitions/DefinitionsSandpileRotor.lean`: the Book theorem
`d_accessible_recurrent` is `isRecurrent_iff_seq`.
-/

universe u

namespace LaplacianGrowth.Sandpile.AccessibleSeq

open LaplacianGrowth Digraph

/-- Conversely, a sequence whose steps are `S`-steps, each a chain of `R`-steps, is a chain of `R`-steps. -/
theorem reflTransGen_of_seq {α : Type*} {R S : α → α → Prop} (hS : ∀ x y, S x y → Relation.ReflTransGen R x y)
    (n : ℕ) (η : ℕ → α) (hstep : ∀ i < n, S (η i) (η (i + 1))) : Relation.ReflTransGen R (η 0) (η n) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    exact (ih fun i hi => hstep i (by omega)).trans (hS _ _ (hstep n (by omega)))

/-- Definition row "accessible/recurrent" (`chapter-sandpile.tex` lines 790-796): the library's `Accessible σ` is the
reflexive-transitive closure of single steps "add one grain or topple an unstable vertex"; a single grain is an addition of
grains, and an addition of grains `β ≥ 0` is a chain of single grains (`Digraph.reflTransGen_add`). -/
theorem isRecurrent_iff_seq :
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ σ : G.Sandpile, G.IsRecurrent σ ↔
      G.IsStable σ ∧ ∀ τ : G.Sandpile, ∃ (n : ℕ) (η : ℕ → G.Sandpile), η 0 = τ ∧ η n = σ ∧
        ∀ i < n, (∃ β : G.Sandpile, 0 ≤ β ∧ η (i + 1) = η i + β) ∨
          (∃ v : G.NonSink, G.IsUnstable (η i) v ∧ η (i + 1) = G.topple (η i) v) := by
  intro V _ _ G s _ σ
  unfold IsRecurrent Accessible
  refine and_congr Iff.rfl (forall_congr' fun τ => ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨n, η, h0, hn, hstep⟩ := exists_seq_of_reflTransGen h
    refine ⟨n, η, h0, hn, fun i hi => ?_⟩
    rcases hstep i hi with ⟨v, hv⟩ | ⟨v, hu, hv⟩
    · exact Or.inl ⟨Pi.single v 1, fun w => by
        by_cases hw : w = v
        · subst hw; simp
        · simp [hw], hv⟩
    · exact Or.inr ⟨v, hu, hv⟩
  · obtain ⟨n, η, h0, hn, hstep⟩ := h
    rw [← h0, ← hn]
    refine reflTransGen_of_seq (S := fun x y => (∃ β : G.Sandpile, 0 ≤ β ∧ y = x + β) ∨
      (∃ v : G.NonSink, G.IsUnstable x v ∧ y = G.topple x v)) ?_ n η hstep
    rintro x y (⟨β, hβ, rfl⟩ | ⟨v, hu, rfl⟩)
    · exact G.reflTransGen_add x β hβ
    · exact Relation.ReflTransGen.single (Or.inr ⟨v, hu, rfl⟩)

end LaplacianGrowth.Sandpile.AccessibleSeq
