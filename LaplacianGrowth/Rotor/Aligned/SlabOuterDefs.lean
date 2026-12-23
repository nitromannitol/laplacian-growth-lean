import LaplacianGrowth.Rotor.Aligned.SlabDefs

/-!
# The mean over a period near the boundary of the slab

Outside the slab the solution is prescribed, so the mean of `F` is bounded at the heights `±(H + 3)`. The energy bound per
period and the Cauchy-Schwarz inequality carry this into the slab. The text has it at the heights `±(1 - η) H`; here it is
stated at every height in the slab.
-/

namespace AlignedRotor

/-- **The mean near the boundary**: `|mean of F at height h| ≤ C + C √((H + 3 - |h|) H)`. -/
def SlabOuter : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (τ : Z2), Int.gcd (τ 0) (τ 1) = 1 → ∀ (x₀ : ℂ) (σ H : ℝ) (v : Z2 → ℤ), 1 ≤ H →
    IsSlabSolution τ x₀ σ H v → ∀ h : ℝ, |h| ≤ H → |slabMean τ x₀ σ v h| ≤ C * (1 + √((H + 3 - |h|) * H))

end AlignedRotor
