import LaplacianGrowth.Sandpile.StabilizesTo
import LaplacianGrowth.Sandpile.Recurrent

/-!
# Accessibility: adding grains and toppling unstable vertices
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Toppling commutes with adding a fixed sandpile `δ`. -/
theorem topple_add (σ δ : G.Sandpile) (v : G.NonSink) : G.topple (σ + δ) v = G.topple σ v + δ := by
  funext w
  simp only [topple_apply, Pi.add_apply]
  ring

theorem toppleList_add (σ δ : G.Sandpile) (l : List G.NonSink) :
    G.toppleList (σ + δ) l = G.toppleList σ l + δ := by
  induction l generalizing σ with
  | nil => simp
  | cons v l ih =>
    rw [toppleList_cons, toppleList_cons, topple_add]
    exact ih _

/-- Adding grains before a legal sequence keeps it legal. -/
theorem isLegal_add_of_nonneg (σ δ : G.Sandpile) (hδ : 0 ≤ δ) (l : List G.NonSink) (hl : G.IsLegal σ l) :
    G.IsLegal (σ + δ) l := by
  induction l generalizing σ with
  | nil => exact isLegal_nil G _
  | cons v l ih =>
    obtain ⟨hv, hl'⟩ := (isLegal_cons G σ v l).1 hl
    have hv' : (G.deg v : ℤ) ≤ σ v := hv
    have hδv : (0 : ℤ) ≤ δ v := Pi.le_def.1 hδ v
    rw [isLegal_cons]
    refine ⟨?_, ?_⟩
    · show (G.deg v : ℤ) ≤ (σ + δ) v
      rw [Pi.add_apply]
      linarith
    · rw [topple_add]
      exact ih _ hl'

theorem reflTransGen_toppleList (σ : G.Sandpile) (l : List G.NonSink) (hl : G.IsLegal σ l) :
    Relation.ReflTransGen G.AddOrTopple σ (G.toppleList σ l) := by
  induction l generalizing σ with
  | nil => rw [toppleList_nil]
  | cons v l ih =>
    obtain ⟨hv, hl'⟩ := (isLegal_cons G σ v l).1 hl
    have step : G.AddOrTopple σ (G.topple σ v) := Or.inr ⟨v, hv, rfl⟩
    rw [toppleList_cons]
    exact Relation.ReflTransGen.head step (ih _ hl')

theorem reflTransGen_add [Fintype G.NonSink] (σ δ : G.Sandpile) (hδ : 0 ≤ δ) :
    Relation.ReflTransGen G.AddOrTopple σ (σ + δ) := by
  -- adding `n` grains at a single vertex, one grain at a time
  have addSingle : ∀ (τ : G.Sandpile) (v : G.NonSink) (n : ℕ),
      Relation.ReflTransGen G.AddOrTopple τ (τ + Pi.single v (n : ℤ)) := by
    intro τ v n
    induction n with
    | zero => simp only [Nat.cast_zero, Pi.single_zero, add_zero]; exact Relation.ReflTransGen.refl
    | succ n ih =>
      have step : G.AddOrTopple (τ + Pi.single v (n : ℤ)) (τ + Pi.single v ((n + 1 : ℕ) : ℤ)) := by
        refine Or.inl ⟨v, ?_⟩
        rw [add_assoc, ← Pi.single_add, Nat.cast_add, Nat.cast_one]
      exact ih.tail step
  have hδa : ∀ a, (0 : ℤ) ≤ δ a := fun a => Pi.le_def.1 hδ a
  have key : ∀ s : Finset G.NonSink,
      Relation.ReflTransGen G.AddOrTopple σ (σ + ∑ v ∈ s, Pi.single v (δ v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, add_zero]
    | insert a s ha ih =>
      have h1 := addSingle (σ + ∑ v ∈ s, Pi.single v (δ v)) a (δ a).toNat
      rw [Int.toNat_of_nonneg (hδa a)] at h1
      have h2 : σ + (Pi.single a (δ a) + ∑ v ∈ s, Pi.single v (δ v))
          = σ + ∑ v ∈ s, Pi.single v (δ v) + Pi.single a (δ a) := by
        abel
      rw [Finset.sum_insert ha, h2]
      exact ih.trans h1
  have hfin := key Finset.univ
  rwa [Finset.univ_sum_single δ] at hfin

/-- Any sequence of additions and legal topplings can be rearranged with all additions first. -/
theorem exists_of_reflTransGen {ρ σ : G.Sandpile} (h : Relation.ReflTransGen G.AddOrTopple ρ σ) :
    ∃ β, 0 ≤ β ∧ ∃ l, G.IsLegal (ρ + β) l ∧ G.toppleList (ρ + β) l = σ := by
  induction h with
  | refl => exact ⟨0, le_refl _, [], isLegal_nil G _, by simp⟩
  | tail hab hbc ih =>
    obtain ⟨β, hβ, l, hl, heq⟩ := ih
    rcases hbc with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩
    · have hsingle : (0 : G.Sandpile) ≤ Pi.single v 1 := by simp
      refine ⟨β + Pi.single v 1, add_nonneg hβ hsingle, l, ?_, ?_⟩
      · rw [← add_assoc]
        exact isLegal_add_of_nonneg G _ _ hsingle l hl
      · rw [← add_assoc, toppleList_add, heq]
    · refine ⟨β, hβ, l ++ [v], ?_, ?_⟩
      · rw [isLegal_append]
        refine ⟨hl, ?_⟩
        rw [heq]
        exact (isLegal_cons G _ v []).2 ⟨hv, isLegal_nil G _⟩
      · rw [toppleList_append, heq, toppleList_cons, toppleList_nil]

/-- Accessible sandpiles are nonnegative (they are reached from `0`). -/
theorem nonneg_of_accessible {σ : G.Sandpile} (h : G.Accessible σ) : 0 ≤ σ := by
  obtain ⟨β, hβ, l, hl, heq⟩ := exists_of_reflTransGen G (h 0)
  have h0 : (0 : G.Sandpile) ≤ 0 + β := by rw [zero_add]; exact hβ
  have hnn := toppleList_nonneg G (0 + β) l h0 hl
  rw [heq] at hnn
  exact hnn

theorem accessible_of_reflTransGen {σ τ : G.Sandpile} (hσ : G.Accessible σ)
    (h : Relation.ReflTransGen G.AddOrTopple σ τ) : G.Accessible τ := by
  intro ρ
  exact (hσ ρ).trans h

/-- If `σ` is recurrent and `ξ ≥ 0`, the stabilization of `σ + ξ` is recurrent. -/
theorem isRecurrent_of_stabilizesTo_add [Fintype G.NonSink] {σ ξ τ : G.Sandpile} (hσ : G.IsRecurrent σ) (hξ : 0 ≤ ξ)
    (hτ : G.StabilizesTo (σ + ξ) τ) : G.IsRecurrent τ := by
  obtain ⟨l, hl, hst, heq⟩ := hτ
  obtain ⟨_, hacc⟩ := hσ
  refine ⟨hst, ?_⟩
  have h3 := reflTransGen_toppleList G (σ + ξ) l hl
  rw [heq] at h3
  exact accessible_of_reflTransGen G hacc ((reflTransGen_add G σ ξ hξ).trans h3)

end LaplacianGrowth.Digraph
