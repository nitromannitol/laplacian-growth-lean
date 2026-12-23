import LaplacianGrowth.Rotor.Aligned.PlaneDefs
import LaplacianGrowth.Rotor.Aligned.LongDefs

/-!
# Estimates for the periodic solution in a slab

`e` is the unit normal of a primitive tangent `τ` of length `p`, `h₀` the height, `V = v/4`, `η = 1/(100 p²)`, `T = 100 p⁶`. Statements with
`H₀` hold for all `H ≥ H₀`, where `H₀` depends on `τ` (and `L`) only.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory

/-- `V - Q` at the lattice sites. -/
noncomputable def slabError (τ : Z2) (x₀ : ℂ) (σ : ℝ) (v : Z2 → ℤ) (x : Z2) : ℝ :=
  (v x : ℝ) / 4 - quad σ (height (normal τ) x₀ (toC x))

/-- **Energy per period** at most `C H p`. The sum runs over any finite set of sites of one period. -/
def SlabEnergy : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (τ : Z2), Int.gcd (τ 0) (τ 1) = 1 → ∀ (x₀ : ℂ) (σ H : ℝ) (v : Z2 → ℤ), 1 ≤ H → IsSlabSolution τ x₀ σ H v →
    ∀ S : Finset Z2, (∀ x ∈ S, |height (normal τ) x₀ (toC x)| ≤ H + 5 ∧ 0 ≤ τ 0 * x 0 + τ 1 * x 1 ∧
      τ 0 * x 0 + τ 1 * x 1 < τ 0 ^ 2 + τ 1 ^ 2) → ∑ x ∈ S, ∑ i, diff (slabError τ x₀ σ v) i x ^ 2 ≤ C * H * zdNorm τ

/-- **Uniform local estimates** in the middle: bounded second differences and bounded local energy at scale `T`. -/
def SlabLocal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (τ : Z2), Int.gcd (τ 0) (τ 1) = 1 → ∃ H₀ : ℝ, ∀ (x₀ : ℂ) (σ H : ℝ) (v : Z2 → ℤ), H₀ ≤ H →
    IsSlabSolution τ x₀ σ H v →
      (∀ x, |height (normal τ) x₀ (toC x)| ≤ (1 - 1 / (200 * zdNorm τ ^ 2)) * H → SecondBound v C x) ∧
      ∀ z : ℂ, |height (normal τ) x₀ z| ≤ (1 - 1 / (100 * zdNorm τ ^ 2)) * H →
        ∃ l : Fin 2 → ℝ, localEnergy v (fun y => quad σ (height (normal τ) x₀ y)) l z (100 * zdNorm τ ^ 6) ≤ C

/-- **The mean error is small** in the middle, `|ψ_T * B| ≤ C p^(-1/2)`. -/
def SlabAverage : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (τ : Z2), Int.gcd (τ 0) (τ 1) = 1 → ∃ H₀ : ℝ, ∀ (x₀ : ℂ) (σ H : ℝ) (v : Z2 → ℤ), H₀ ≤ H →
    IsSlabSolution τ x₀ σ H v → ∀ z : ℂ, |height (normal τ) x₀ z| ≤ (1 - 1 / (100 * zdNorm τ ^ 2)) * H →
      ‖∫ y, psiT (100 * zdNorm τ ^ 6) (y - z) • errStar v y‖ ≤ C * zdNorm τ ^ (-(1 / 2) : ℝ)

/-- The mean of `I V - Q` over one tangent period at height `h`. -/
noncomputable def slabMean (τ : Z2) (x₀ : ℂ) (σ : ℝ) (v : Z2 → ℤ) (h : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (interp (fun x => (v x : ℝ) / 4) (x₀ + h * normal τ + t * toC τ) - quad σ h)

/-- **The linear part is fixed by the flux.** -/
def SlabFlux : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (τ : Z2), Int.gcd (τ 0) (τ 1) = 1 → ∀ L : ℝ, 0 < L → ∃ H₀ : ℝ, ∀ (x₀ : ℂ) (σ H : ℝ) (v : Z2 → ℤ), H₀ ≤ H →
    IsSlabSolution τ x₀ σ H v → ∀ h : ℝ, |h| ≤ L →
      |slabMean τ x₀ σ v h - slabMean τ x₀ σ v 0| ≤ C * (zdNorm τ ^ (-(1 / 2) : ℝ) * |h| + zdNorm τ ^ 6)

end AlignedRotor
