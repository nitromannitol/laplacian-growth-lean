import LaplacianGrowth.Sandpile.GrainAddition

/-!
# Iterated grain addition (corollary after `l.com`)

`chapter-sandpile.tex`, lines 368-385: moving every grain addition to the beginning of the successive
stabilizations keeps the topplings legal, so the final sandpile of `E_{v_k} ∘ ⋯ ∘ E_{v_1}` is a stabilization of
`σ + ∑ δ_{v_i}`. The two-step version is `grainAdd_stabilizesTo_add_two`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The move of a grain addition to the front, for an arbitrary starting sandpile `ρ`: if `ρ` stabilizes to `τ₁` and
`τ₁ + δ_w` stabilizes to `τ₂`, then `ρ + δ_w` stabilizes to `τ₂` (the topplings stay legal since `δ_w ≥ 0`). -/
theorem stabilizesTo_add_single_of_chain (w : G.NonSink) (ρ τ₁ τ₂ : G.Sandpile)
    (h₁ : G.StabilizesTo ρ τ₁) (h₂ : G.StabilizesTo (τ₁ + Pi.single w 1) τ₂) :
    G.StabilizesTo (ρ + Pi.single w 1) τ₂ := by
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

/-- Induction on the number of grain additions: the first `n + 1` stabilizations are one stabilization of
`σ` plus the first `n + 1` grains. -/
theorem stabilizesTo_add_sum_take (vs : List G.NonSink) (σ : G.Sandpile) (τ : ℕ → G.Sandpile)
    (h0 : τ 0 = σ)
    (hτ : ∀ i (h : i < vs.length), G.StabilizesTo (τ i + Pi.single vs[i] 1) (τ (i + 1))) :
    ∀ n, n < vs.length →
      G.StabilizesTo (σ + ((vs.take (n + 1)).map fun v => (Pi.single v 1 : G.Sandpile)).sum) (τ (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro hn
    have := hτ 0 hn
    rw [h0] at this
    simpa [List.take_add_one, List.getElem?_eq_getElem hn] using this
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := hτ (n + 1) hn
    have h3 := G.stabilizesTo_add_single_of_chain _ _ _ _ h1 h2
    rw [List.take_add_one (l := vs) (i := n + 1), List.getElem?_eq_getElem hn, Option.toList_some,
      List.map_append, List.sum_append, ← add_assoc]
    simpa using h3

/-- Corollary after `l.com` (65beea4 statement lines 372-382, proof lines 383-389). Lines 384-387 of the printed proof:
the grain additions moved to the front (`stabilizesTo_add_single_of_chain`, induction in `stabilizesTo_add_sum_take`),
so `(E_{v_k} ∘ ⋯ ∘ E_{v_1})(σ)` is a stabilization of `σ + ∑ δ_{v_i}`. The statement reads `(σ + ∑ δ_{v_i})°` as
`StabilizesTo`, so the final appeal to `l.toppling-sequence-comparison`(b) (lines 387-388), which makes the
stabilization unique, is not needed here; uniqueness is `stabilizesTo_unique`. -/
theorem stabilizesTo_add_sum_of_chain (vs : List G.NonSink) (hvs : vs ≠ []) (σ : G.Sandpile)
    (τ : ℕ → G.Sandpile) (h0 : τ 0 = σ)
    (hτ : ∀ i (h : i < vs.length), G.StabilizesTo (τ i + Pi.single vs[i] 1) (τ (i + 1))) :
    G.StabilizesTo (σ + (vs.map fun v => (Pi.single v 1 : G.Sandpile)).sum) (τ vs.length) := by
  have hpos : 0 < vs.length := List.length_pos_iff.mpr hvs
  have := G.stabilizesTo_add_sum_take vs σ τ h0 hτ (vs.length - 1) (by omega)
  rwa [Nat.sub_add_cancel hpos, List.take_length] at this

end LaplacianGrowth.Digraph
