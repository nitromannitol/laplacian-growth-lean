import LaplacianGrowth.Growth.ExternalDLA.HighDimDefs

/-!
# Statements: exercises of `chapter-external-dla.tex` on capacity in dimension `d ≥ 3`

One `Prop` per exercise, named by the label with `.`, `:` and `-` replaced by `_`: `x.capacity-maximum` and
`x.minimum-energy-capacity`. Book pin `65beea4`; docstring line numbers are lines of `chapter-external-dla.tex` at
`65beea4`. The proofs are the theorems of the same names in `LaplacianGrowth.Book`
(`LaplacianGrowth/Book/ExternalDLA/ExercisesCapacity.lean`).

Readings, those of `LaplacianGrowth/Book/Statements/ExternalDLAHighDim.lean`: `ℤ^d` is `Fin d → ℤ`, `𝒢` is
`zdGreen d`, `esc_K` is `zdEsc d K` (`0` off `K`), `cap(K)` is `zdCap d K` (Section `ss.hd-capacity`), and finite sets
are `Finset`s, coerced to sets.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth

/-- `x.capacity-maximum` (65beea4 line 1364, lines 1364-1373): let `d ≥ 3` and let `K ⊂ ℤ^d` be finite and nonempty.
Then `cap(K)` is the maximum of `∑_{x ∈ K} μ(x)` over `μ : K → [0, ∞)` with `2d ∑_{x ∈ K} 𝒢(y - x) μ(x) ≤ 1` for
`y ∈ K`, and `esc_K` attains it.

Readings: `μ : K → [0, ∞)` is a function `μ : ℤ^d → ℝ` with `μ(x) ≥ 0` for `x ∈ K`, whose values off `K` are not used
(every function on `K` is the restriction of such a `μ`). "The maximum" is `IsGreatest` of the set of totals
`∑_{x ∈ K} μ(x)` of the admissible `μ`: `cap(K)` is such a total, and every such total is at most `cap(K)`. "`esc_K`
attains it" is: `esc_K` is admissible and `∑_{x ∈ K} esc_K(x) = cap(K)`. -/
def x_capacity_maximum : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ K : Finset (Fin d → ℤ), K.Nonempty →
    let admissible : ((Fin d → ℤ) → ℝ) → Prop := fun μ =>
      (∀ x ∈ K, 0 ≤ μ x) ∧ ∀ y ∈ K, 2 * d * ∑ x ∈ K, zdGreen d (y - x) * μ x ≤ 1
    IsGreatest {s : ℝ | ∃ μ : (Fin d → ℤ) → ℝ, admissible μ ∧ ∑ x ∈ K, μ x = s} (zdCap d K) ∧
      admissible (zdEsc d K) ∧ ∑ x ∈ K, zdEsc d K x = zdCap d K

/-- `x.minimum-energy-capacity` (65beea4 line 1375, lines 1375-1386): let `d ≥ 3` (the setting of
`x.capacity-maximum`) and, for finitely supported `μ : ℤ^d → ℝ`, `𝓘(μ) = 2d ∑_{x, y ∈ ℤ^d} μ(x) 𝒢(x - y) μ(y)`. Then
`𝓘(μ) ≥ 0` for every finitely supported `μ`, and, for every finite nonempty `K ⊂ ℤ^d`, `esc_K/cap(K)` minimizes `𝓘`
over the probability measures on `K`, with minimum `1/cap(K)`.

Readings: the double sum over `ℤ^d` is a `finsum` (its terms vanish off the finite support of `μ`); finitely
supported is `(Function.support μ).Finite`. A probability measure on `K` is a function `μ : ℤ^d → ℝ` with `μ ≥ 0`,
`μ = 0` off `K` and `∑_{x ∈ K} μ(x) = 1`. "`esc_K/cap(K)` minimizes `𝓘` over the probability measures on `K`, with
minimum `1/cap(K)`" is: `esc_K/cap(K)` is a probability measure on `K`, `𝓘(esc_K/cap(K)) = 1/cap(K)`, and
`𝓘(esc_K/cap(K)) ≤ 𝓘(μ)` for every probability measure `μ` on `K`. -/
def x_minimum_energy_capacity : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    let energy : ((Fin d → ℤ) → ℝ) → ℝ := fun μ => 2 * d * ∑ᶠ (x : Fin d → ℤ) (y : Fin d → ℤ),
      μ x * zdGreen d (x - y) * μ y
    (∀ μ : (Fin d → ℤ) → ℝ, (Function.support μ).Finite → 0 ≤ energy μ) ∧
      ∀ K : Finset (Fin d → ℤ), K.Nonempty →
        let isProb : ((Fin d → ℤ) → ℝ) → Prop := fun μ =>
          (∀ x, 0 ≤ μ x) ∧ (∀ x ∉ K, μ x = 0) ∧ ∑ x ∈ K, μ x = 1
        let ν : (Fin d → ℤ) → ℝ := fun x => zdEsc d K x / zdCap d K
        isProb ν ∧ energy ν = 1 / zdCap d K ∧ ∀ μ, isProb μ → energy ν ≤ energy μ

end LaplacianGrowth.Book.Statement
