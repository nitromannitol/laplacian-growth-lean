import LaplacianGrowth.Sandpile.StabilizesTo
import LaplacianGrowth.Sandpile.Stabilization
import LaplacianGrowth.Sandpile.Accessible

/-!
# Grain addition operators commute (`l.com`)

`chapter-sandpile.tex`, lines 343-373.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Helper for `l.com` (lines 357-363): the legal sequence `l₁` that stabilizes `σ + δ_v` stays legal from
`σ + δ_v + δ_w` (since `δ_w ≥ 0`) and ends at `τ₁ + δ_w`; appending the sequence `l₂` that stabilizes `τ₁ + δ_w`
gives a legal sequence from `σ + δ_v + δ_w` ending at `τ₂`. -/
theorem grainAdd_stabilizesTo_add_two (v w : G.NonSink) (σ τ₁ τ₂ : G.Sandpile)
    (h₁ : G.StabilizesTo (σ + Pi.single v 1) τ₁) (h₂ : G.StabilizesTo (τ₁ + Pi.single w 1) τ₂) :
    G.StabilizesTo (σ + Pi.single v 1 + Pi.single w 1) τ₂ := by
  have hsingle : (0 : G.Sandpile) ≤ Pi.single w 1 := by simp
  obtain ⟨l₁, hl₁, -, hτ₁⟩ := h₁
  obtain ⟨l₂, hl₂, hs₂, hτ₂⟩ := h₂
  refine ⟨l₁ ++ l₂, ?_, hs₂, ?_⟩
  · rw [isLegal_append]
    refine ⟨isLegal_add_of_nonneg G _ _ hsingle l₁ hl₁, ?_⟩
    rw [toppleList_add G, hτ₁]
    exact hl₂
  · rw [toppleList_append, toppleList_add G, hτ₁]
    exact hτ₂

/-- `l.com` (line 351). -/
theorem stabilizesTo_grainAddition_comm (v w : G.NonSink) (σ τ₁ τ₂ τ₃ τ₄ : G.Sandpile)
    (h₁ : G.StabilizesTo (σ + Pi.single v 1) τ₁) (h₂ : G.StabilizesTo (τ₁ + Pi.single w 1) τ₂)
    (h₃ : G.StabilizesTo (σ + Pi.single w 1) τ₃) (h₄ : G.StabilizesTo (τ₃ + Pi.single v 1) τ₄) : τ₂ = τ₄ := by
  have hA := grainAdd_stabilizesTo_add_two G v w σ τ₁ τ₂ h₁ h₂
  have hB := grainAdd_stabilizesTo_add_two G w v σ τ₃ τ₄ h₃ h₄
  rw [add_right_comm] at hB
  exact stabilizesTo_unique G hA hB

end LaplacianGrowth.Digraph
