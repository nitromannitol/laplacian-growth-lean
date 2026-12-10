import LaplacianGrowth.Growth.DivisibleScaling.Defs
import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Walk.HitTime

/-!
# Statements: an exercise of `chapter-divisible-zd-scaling.tex` (`x.discretemeanvalue`)

Book pin `65beea4`; the docstring line number is a line of `chapter-divisible-zd-scaling.tex`. The readings of the
chapter's objects are those of the header of `LaplacianGrowth/Book/Statements/DivisibleScaling.lean`: `ℤ^d` is
`Fin d → ℤ` with the lattice digraph `zd d`; the divisible sandpile from `m δ₀` is `(zd d).divOdometerLim (Pi.single 0 m) v`
(odometer `u_∞`, in `[0, ∞]`) and `(zd d).divFinal (Pi.single 0 m) v` (final configuration `σ_∞`), for every thorough
toppling sequence `v`.

Readings of the random objects:

* simple random walk `(X_k)` from `0` is `(zd d).walkPath 0 ω₁` with `ω₁` of law `driverLaw` (as in the library and the
  statements of `chapter-divisible-sandpile.tex`);
* "after adjoining independent randomness" is the product space `(ℕ → ℝ) × (ℕ → ℝ)` with the law
  `driverLaw.prod driverLaw`: the second factor is an independent sequence `U₀, U₁, …` of i.i.d. uniform variables
  (uniform on `[0, 1)`, the law `stepLaw`; this is the law of the solution's uniforms on `[0, 1]` up to a null set);
* a stopping time `τ` is `τ ω = T (X(ω₁), U(ω₂))` for a measurable `T : (ℕ → ℤ^d) × (ℕ → ℝ) → ℕ∞` such that
  `{T = n}` is decided by `X₀, …, X_n` and `U₀, …, U_n` (the filtration named in the solution, lines 2974-2975); the
  value `⊤` is the time `τ = ∞`.
-/

open scoped ENNReal

namespace LaplacianGrowth.Book.Statement

open MeasureTheory LaplacianGrowth Digraph

/-- `x.discretemeanvalue` (65beea4 line 750, statement lines 750-764): let `d ≥ 2`, `m > 0`, and `σ_∞`, `u_∞` the final
configuration and the odometer of the divisible sandpile from `m δ₀` in `ℤ^d`. After adjoining independent randomness,
there is a stopping time `τ` for simple random walk `(X_k)` from `0` with `E τ < ∞` and `P{X_τ = z} = σ_∞(z)/m` for every
`z ∈ ℤ^d`, and `τ` can be chosen so that `X_n ∈ supp(σ_∞)` for `n ≤ τ` and `X_n ∈ {u_∞ > 0}` for `n < τ`.

(reading: one existence statement with all the properties, "can be chosen so that" being read as "the same `τ` also
satisfies". The probability space, the walk, the uniforms and the stopping time are read as in the header: `τ ω =
T (walkPath 0 ω.1, ω.2)` with `T` measurable and `{T = n}` decided by the first `n + 1` positions and the first `n + 1`
uniforms. `E τ < ∞` is a finite lower Lebesgue integral of `τ ∈ [0, ∞]`; `P{X_τ = z}` is the probability of
`{τ < ∞, X_τ = z}`, compared with `σ_∞(z)/m` through `ENNReal.ofReal` (both sides are probabilities, and `σ_∞ ≥ 0`).
`supp(σ_∞) = {σ_∞ ≠ 0}`. The two path properties are stated almost surely: at `n = τ` the first holds only off a null
set (the solution derives it from the law of `X_τ`, line 3014), and the second uses `U_n ≤ 1` (line 3012), which holds
only almost surely for uniforms realized on `ℝ`. `{u_∞ > 0}` is read in `[0, ∞]`.) -/
def x_discretemeanvalue : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
    ∃ T : (ℕ → (Fin d → ℤ)) × (ℕ → ℝ) → ℕ∞, Measurable T ∧
      (∀ a b : (ℕ → (Fin d → ℤ)) × (ℕ → ℝ), ∀ n : ℕ, T a = n →
        (∀ j ≤ n, a.1 j = b.1 j ∧ a.2 j = b.2 j) → T b = n) ∧
      ∫⁻ ω, (T ((zd d).walkPath 0 ω.1, ω.2) : ℝ≥0∞) ∂(driverLaw.prod driverLaw) < ⊤ ∧
      (∀ z : Fin d → ℤ, (driverLaw.prod driverLaw)
          {ω | ∃ n : ℕ, T ((zd d).walkPath 0 ω.1, ω.2) = n ∧ (zd d).walkPath 0 ω.1 n = z} =
        ENNReal.ofReal ((zd d).divFinal (Pi.single 0 m) v z / m)) ∧
      ∀ᵐ ω ∂(driverLaw.prod driverLaw),
        (∀ n : ℕ, (n : ℕ∞) ≤ T ((zd d).walkPath 0 ω.1, ω.2) →
          (zd d).divFinal (Pi.single 0 m) v ((zd d).walkPath 0 ω.1 n) ≠ 0) ∧
        ∀ n : ℕ, (n : ℕ∞) < T ((zd d).walkPath 0 ω.1, ω.2) →
          0 < (zd d).divOdometerLim (Pi.single 0 m) v ((zd d).walkPath 0 ω.1 n)

end LaplacianGrowth.Book.Statement
