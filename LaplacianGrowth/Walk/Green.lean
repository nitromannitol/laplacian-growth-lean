import LaplacianGrowth.Walk.Basic

/-!
# Green functions and recurrence of simple random walk on a digraph

Book definitions: `chapter-divisible-sandpile.tex` (Green function, line 573; killed Green function, line 792; truncated Green function, line 964)
and `chapter-discrete-potential-theory.tex` (recurrence, line 430). Pin `65beea4`.
-/

open MeasureTheory
open scoped ENNReal

universe u

namespace LaplacianGrowth.Digraph

variable {V : Type u} (G : Digraph V)

/-- The Green function `𝒢(w, v) = (1/deg v) ∑_{n ≥ 0} P_w{X_n = v}` of simple random walk (65beea4 `chapter-divisible-sandpile.tex` line 573,
`eq:green-normalized`), in `ℝ≥0∞` since the sum may be infinite. -/
noncomputable def green (w v : V) : ℝ≥0∞ :=
  (G.deg v : ℝ≥0∞)⁻¹ * ∑' n : ℕ, driverLaw {ω | G.walkPath w ω n = v}

/-- The killed Green function `𝒢_A(y, v) = (1/deg v) ∑_{k ≥ 0} P_y{X_k = v and k < τ_{A^c}}` (65beea4 `chapter-divisible-sandpile.tex` line 792,
`eq:killedgreen`), where `τ_{A^c}` is the hitting time of the complement of `A`. -/
noncomputable def killedGreen (A : Set V) (y v : V) : ℝ≥0∞ :=
  (G.deg v : ℝ≥0∞)⁻¹ * ∑' k : ℕ, driverLaw {ω | G.walkPath y ω k = v ∧ (k : ℕ∞) < Digraph.hitTime Aᶜ (G.walkPath y ω)}

/-- The truncated Green function `𝒢_{<n}(x, v) = (1/deg v) ∑_{k=0}^{n-1} P_x{X_k = v}` (65beea4 `chapter-divisible-sandpile.tex` line 964,
`eq:divsand-finite-green`), real valued (a finite sum). -/
noncomputable def greenLt (n : ℕ) (x v : V) : ℝ :=
  (G.deg v : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (driverLaw {ω | G.walkPath x ω k = v}).toReal

/-- Simple random walk from `o` is recurrent: it returns to its starting point almost surely (65beea4 `chapter-discrete-potential-theory.tex`
line 430; transient otherwise). -/
def IsRecurrentAt (o : V) : Prop :=
  driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath o ω k = o} = 1

/-- Sanity: the walk is at its starting point at time `0`, so `𝒢_{<1}(x, x) = 1/deg x`. -/
example (x : V) : G.greenLt 1 x x = (G.deg x : ℝ)⁻¹ := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  simp [greenLt, Digraph.walkPath]

/-- Sanity: the Green function at its own pole is at least `1/deg v` (the term `n = 0`). -/
example (v : V) : (G.deg v : ℝ≥0∞)⁻¹ ≤ G.green v v := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  unfold green
  refine le_mul_of_one_le_right zero_le ?_
  calc (1 : ℝ≥0∞) = driverLaw {ω | G.walkPath v ω 0 = v} := by simp [Digraph.walkPath]
    _ ≤ _ := ENNReal.le_tsum (f := fun n : ℕ => driverLaw {ω | G.walkPath v ω n = v}) 0

end LaplacianGrowth.Digraph
