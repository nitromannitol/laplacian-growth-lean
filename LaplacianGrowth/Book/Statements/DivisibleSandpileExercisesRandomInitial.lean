import LaplacianGrowth.Sandpile.Parallel
import LaplacianGrowth.Divisible.ExercisesRandomInitialComb

/-!
# Statements: exercises of `chapter-divisible-sandpile.tex` on random initial configurations

One `Prop` per exercise, named by the label with `.`, `:` and `-` replaced by `_`: `x.abelian-mean-height` and
`x.comb`. Book pin `65beea4`; docstring line numbers are lines of `chapter-divisible-sandpile.tex` at `65beea4`. The
proofs are the theorems of the same names in `LaplacianGrowth.Book`
(`LaplacianGrowth/Book/Divisible/ExercisesRandomInitial.lean`).

Readings, those of `p_cden` (`LaplacianGrowth/Book/Statements/DivisibleSandpile.lean`) and of the parallel toppling
statements of `LaplacianGrowth/Book/Statements/Sandpile.lean`: a random configuration is given by its law, a probability
measure `P` on configurations, and expectations are integrals against `P`; i.i.d. masses with common law `ν` have law
`iidLaw V ν`. The abelian sandpile on `ℤ^d` is `zd d` on `Fin d → ℤ`, its configurations are `ℤ`-valued, and the
configurations `σ_n` of parallel toppling (`eq:parallel_toppling`) are `(zd d).parallelSandpile σ₀ n`.
-/

open MeasureTheory

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth

/-- `x.abelian-mean-height` (65beea4 line 1766, lines 1766-1777): let `d ≥ 1`, and let `(σ_n)_{n ≥ 0}` be the
configurations produced by parallel toppling (`eq:parallel_toppling`) for the abelian sandpile on `ℤ^d`. Suppose that
the law of `σ_0` is translation invariant and `E|σ_0(0)| < ∞`. Then `E σ_n(0) = E σ_0(0)` for `n ≥ 0`.

Readings: the law of `σ_0` is a probability measure `P` on `ℤ`-valued configurations `ℤ^d → ℤ` (product σ-algebra);
translation invariant is `P.map (σ ↦ σ(· + a)) = P` for every `a ∈ ℤ^d`, the invariance of `p_cden` for the group of
translations; `E|σ_0(0)| < ∞` is `Integrable (σ ↦ σ(0)) P`. The claim includes that `σ_n(0)` is integrable, so that
`E σ_n(0)` is not a junk value. -/
def x_abelian_mean_height : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (P : Measure ((Fin d → ℤ) → ℤ)) [IsProbabilityMeasure P],
    (∀ a : Fin d → ℤ, P.map (fun σ x => σ (x + a)) = P) → Integrable (fun σ => (σ 0 : ℝ)) P →
      ∀ n : ℕ, Integrable (fun σ => ((zd d).parallelSandpile σ n 0 : ℝ)) P ∧
        ∫ σ, ((zd d).parallelSandpile σ n 0 : ℝ) ∂P = ∫ σ, (σ 0 : ℝ) ∂P

/-- `x.comb` (65beea4 line 1803, lines 1802-1840): on the comb `𝒞` (`combGraph`, lines 1804-1812), let
`(σ(v))_{v ∈ ℤ^2}` be i.i.d. real random variables with finite mean `E σ(v) = μ` and `q = E[(σ(v) - 1)_+] > 0`, and let
`σ^U_1 = σ + ΔU_1^σ` with `U_1^σ(v) = (σ(v) - 1)_+/deg(v)` (lines 1819-1822). (a) For every `x ∈ ℤ`,
`E σ^U_1(x, 0) = μ + q/2` and `E σ^U_1(x, ±1) = μ - q/4`, and `E σ^U_1(x, y) = μ` for every `x ∈ ℤ` and `|y| ≥ 2`.
(b) The identity `E σ^U_1(v) = E σ(v)` does not hold for every `v ∈ ℤ^2`, and neither does
`E[σ^U_1(v)/deg(v)] = E[σ(v)/deg(v)]`.

Readings: `ℤ^2` is `ℤ × ℤ`; the law of `σ` is `iidLaw (ℤ × ℤ) ν` for the common law `ν` of the masses, finite mean is
`Integrable id ν`, `μ = ∫ s dν`, `q = ∫ (s - 1)_+ dν`; `Δ` is `combGraph.laplacian`. The claims include that every
`σ^U_1(v)` is integrable (so the expectations are not junk values); "does not hold for every `v`" is "there is a `v`
where it fails". -/
def x_comb : Prop :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], Integrable id ν → 0 < ∫ s, max (s - 1) 0 ∂ν →
    let μ := ∫ s, s ∂ν
    let q := ∫ s, max (s - 1) 0 ∂ν
    let P := iidLaw (ℤ × ℤ) ν
    let σU : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ := fun σ =>
      σ + combGraph.laplacian (fun v => max (σ v - 1) 0 / combGraph.deg v)
    (∀ v, Integrable (fun σ => σU σ v) P) ∧
      ((∀ x : ℤ, ∫ σ, σU σ (x, 0) ∂P = μ + q / 2 ∧ ∫ σ, σU σ (x, 1) ∂P = μ - q / 4 ∧
          ∫ σ, σU σ (x, -1) ∂P = μ - q / 4) ∧
        ∀ x y : ℤ, 2 ≤ |y| → ∫ σ, σU σ (x, y) ∂P = μ) ∧
      (∃ v, ∫ σ, σU σ v ∂P ≠ ∫ σ, σ v ∂P) ∧
        ∃ v, ∫ σ, σU σ v / combGraph.deg v ∂P ≠ ∫ σ, σ v / combGraph.deg v ∂P

end LaplacianGrowth.Book.Statement
