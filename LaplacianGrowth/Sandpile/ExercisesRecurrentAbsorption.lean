import LaplacianGrowth.Sandpile.Reachable

/-!
# Recurrent sandpiles absorb `δ - δ°` (`x.recurrent-absorption`)

`chapter-sandpile.tex`, exercise `x.recurrent-absorption`; its solution is `chapter-solutions.tex`, lines 4054-4073.
Here `δ(v) = deg(v)` at every non-sink vertex and `α = δ - δ°`: every entry of `α` is at least `1`, and
`(σ + α)° = σ` for every recurrent sandpile `σ`.
-/

open LaplacianGrowth

namespace LaplacianGrowth.ExercisesRecurrent

open Digraph

variable {V : Type*}

/-- Solution lines 4055-4056: `δ°` is stable, so `δ°(v) < δ(v) = deg(v)` at every non-sink vertex `v`, and
`α = δ - δ° ≥ 1`. -/
theorem one_le_deg_sub_of_stabilizesTo [DecidableEq V] (G : Digraph V) {δ' : G.Sandpile}
    (h : G.StabilizesTo (fun v : G.NonSink => (G.deg v.1 : ℤ)) δ') (v : G.NonSink) :
    1 ≤ ((fun v : G.NonSink => (G.deg v.1 : ℤ)) - δ') v := by
  obtain ⟨_, _, hst, _⟩ := h
  have hv : δ' v < (G.deg v.1 : ℤ) := hst v
  show 1 ≤ (G.deg v.1 : ℤ) - δ' v
  omega

/-- Solution lines 4056-4060: adding a nonnegative sandpile commutes with stabilization. A legal toppling sequence
that stabilizes `η` remains legal after the addition of `ξ ≥ 0`, so by the abelian property
(`l.toppling-sequence-comparison` (b)) stabilizing, adding and stabilizing again gives the same result as adding first:
`(η° + ξ)° = (η + ξ)°`. From right to left the comparison is `Digraph.stabilizesTo_toppleList` (legal topplings do not
change the stabilization, by the uniqueness of the stabilization). FILL: that `η° + ξ` stabilizes at all (the solution
writes `(η° + ξ)°` without comment) is `c.signed-sandpile-stabilizes`, used inside that library lemma. -/
theorem stabilizesTo_add_iff_of_stabilizesTo [DecidableEq V] [Finite V] (G : Digraph V) {s : V}
    (hs : G.IsGlobalSink s) {η τ ξ ρ : G.Sandpile} (h : G.StabilizesTo η τ) (hξ : 0 ≤ ξ) :
    G.StabilizesTo (τ + ξ) ρ ↔ G.StabilizesTo (η + ξ) ρ := by
  refine ⟨fun h₂ => G.stabilizesTo_add_of_stabilizesTo h hξ h₂, fun h₂ => ?_⟩
  obtain ⟨l, hl, _, heq⟩ := h
  have hl' : G.IsLegal (η + ξ) l := G.isLegal_add_of_nonneg η ξ hξ l hl
  have h3 := G.stabilizesTo_toppleList hs h₂ l hl'
  rwa [G.toppleList_add, heq] at h3

/-- Solution lines 4060-4072: if `α = δ - δ° ≥ 0` and `σ` is recurrent, then `(σ + α)° = σ`. Since `σ` is accessible
from `δ°`, and grains can be added before the topplings, there is `ξ ≥ 0` with `(δ° + ξ)° = σ`; then
`(σ + α)° = (δ° + ξ + α)° = (δ + ξ)° = (δ° + ξ)° = σ`, by `δ° + α = δ` and the commutation twice. -/
theorem stabilizesTo_add_sub_of_isRecurrent [DecidableEq V] [Finite V] (G : Digraph V) {s : V}
    (hs : G.IsGlobalSink s) {δ δ' σ : G.Sandpile} (hδ : G.StabilizesTo δ δ') (hα : 0 ≤ δ - δ')
    (hσ : G.IsRecurrent σ) : G.StabilizesTo (σ + (δ - δ')) σ := by
  -- `σ` is accessible from `δ°`, with the grains added first: `(δ° + ξ)° = σ`
  obtain ⟨ξ, hξ, h1⟩ : ∃ ξ : G.Sandpile, 0 ≤ ξ ∧ G.StabilizesTo (δ' + ξ) σ := by
    obtain ⟨β, hβ, l, hl, heq⟩ := G.exists_of_reflTransGen (hσ.2 δ')
    exact ⟨β, hβ, l, hl, hσ.1, heq⟩
  have e : δ' + ξ + (δ - δ') = δ + ξ := by abel
  -- `(δ + ξ)° = (δ° + ξ)° = σ`
  have h2 : G.StabilizesTo (δ + ξ) σ := (stabilizesTo_add_iff_of_stabilizesTo G hs hδ hξ).1 h1
  rw [← e] at h2
  -- `(σ + α)° = (δ° + ξ + α)°`
  exact (stabilizesTo_add_iff_of_stabilizesTo G hs h1 hα).2 h2

/-- `x.recurrent-absorption`, second part (solution lines 4056-4072), for `δ = deg`: `(σ + (δ - δ°))° = σ` for every
recurrent sandpile `σ`. -/
theorem stabilizesTo_add_deg_sub_of_isRecurrent [DecidableEq V] [Finite V] (G : Digraph V) {s : V}
    (hs : G.IsGlobalSink s) {δ' σ : G.Sandpile} (hδ : G.StabilizesTo (fun v : G.NonSink => (G.deg v.1 : ℤ)) δ')
    (hσ : G.IsRecurrent σ) : G.StabilizesTo (σ + ((fun v : G.NonSink => (G.deg v.1 : ℤ)) - δ')) σ :=
  stabilizesTo_add_sub_of_isRecurrent G hs hδ
    (Pi.le_def.2 fun v => le_trans Int.one_nonneg (one_le_deg_sub_of_stabilizesTo G hδ v)) hσ

end LaplacianGrowth.ExercisesRecurrent
