import LaplacianGrowth.Sandpile.FiniteStabilization
import LaplacianGrowth.Sandpile.Group

/-!
# The stabilization `σ°` as a relation, and the sandpile group class
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The stabilization is unique (abelian property). -/
theorem stabilizesTo_unique {σ τ₁ τ₂ : G.Sandpile} (h₁ : G.StabilizesTo σ τ₁) (h₂ : G.StabilizesTo σ τ₂) :
    τ₁ = τ₂ := by
  obtain ⟨l₁, hl₁, hs₁, rfl⟩ := h₁
  obtain ⟨l₂, hl₂, hs₂, rfl⟩ := h₂
  have hodo : ∀ v, l₁.count v = l₂.count v := fun v =>
    (odometer_eq_of_isLegal_of_isStable G σ l₁ l₂ hl₁ hl₂ hs₁ hs₂ v).symm
  funext w
  rw [G.toppleList_apply σ l₁ (l₁ ++ l₂).toFinset (fun x hx => by simp [hx]) w,
    G.toppleList_apply σ l₂ (l₁ ++ l₂).toFinset (fun x hx => by simp [hx]) w]
  simp only [hodo]

theorem stabilizes_iff_exists_stabilizesTo (σ : G.Sandpile) : G.Stabilizes σ ↔ ∃ τ, G.StabilizesTo σ τ := by
  constructor
  · rintro ⟨l, hl, hs⟩
    exact ⟨_, l, hl, hs, rfl⟩
  · rintro ⟨τ, l, hl, hs, rfl⟩
    exact ⟨l, hl, hs⟩

theorem exists_stabilizesTo_of_finite [Finite V] {s : V} (hs : G.IsGlobalSink s) (σ : G.Sandpile) :
    ∃ τ, G.StabilizesTo σ τ :=
  (G.stabilizes_iff_exists_stabilizesTo σ).1 (G.stabilizes_of_finite hs σ)

/-- Toppling `v` subtracts the row of the reduced Laplacian indexed by `v`. -/
theorem topple_eq_sub_rLap (σ : G.Sandpile) (v : G.NonSink) : G.topple σ v = σ - G.rLap v := by
  funext w
  rw [topple_apply, Pi.sub_apply]
  simp only [rLap, lap]
  by_cases h : (w : V) = (v : V)
  · have hwv : w = v := Subtype.ext h
    subst hwv
    simp only [if_true]
    ring
  · have hwv : ¬ w = v := fun e => h (congrArg Subtype.val e)
    have hvw : ¬ (v : V) = (w : V) := fun e => h e.symm
    simp only [hwv, hvw, if_false]
    ring

theorem sub_toppleList_mem_rowLattice [Fintype G.NonSink] (σ : G.Sandpile) (l : List G.NonSink) :
    σ - G.toppleList σ l ∈ G.rowLattice := by
  induction l generalizing σ with
  | nil => simp
  | cons v l ih =>
    have h1 : σ - G.topple σ v ∈ G.rowLattice := by
      rw [G.topple_eq_sub_rLap σ v, sub_sub_cancel]
      unfold rowLattice
      rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range]
      exact ⟨Pi.single v 1, by rw [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]; rfl⟩
    have key : σ - G.toppleList σ (v :: l) =
        (σ - G.topple σ v) + (G.topple σ v - G.toppleList (G.topple σ v) l) := by
      rw [toppleList_cons, sub_add_sub_cancel]
    rw [key]
    exact AddSubgroup.add_mem _ h1 (ih (G.topple σ v))

theorem mk_toppleList [Fintype G.NonSink] (σ : G.Sandpile) (l : List G.NonSink) :
    (QuotientAddGroup.mk (G.toppleList σ l) : G.SandpileGroup) = QuotientAddGroup.mk σ := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub]
  exact G.sub_toppleList_mem_rowLattice σ l

theorem mk_eq_of_stabilizesTo [Fintype G.NonSink] {σ τ : G.Sandpile} (h : G.StabilizesTo σ τ) :
    (QuotientAddGroup.mk τ : G.SandpileGroup) = QuotientAddGroup.mk σ := by
  obtain ⟨l, _, _, rfl⟩ := h
  exact G.mk_toppleList σ l

end LaplacianGrowth.Digraph
