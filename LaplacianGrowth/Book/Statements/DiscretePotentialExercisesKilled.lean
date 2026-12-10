import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Walk.Basic
import LaplacianGrowth.Potential.GreenZd

/-!
# Statements of exercises: `chapter-discrete-potential-theory.tex` (the Green function of a finite set)

One `Prop` per exercise `\label`. Book pin `65beea4` (docstring line numbers refer to `65beea4`). The objects are those of
`LaplacianGrowth/Book/Statements/DiscretePotential.lean` and `DiscretePotentialExercisesGreen.lean`: `Δ^∙` is
`(zd d).laplacian`, `∂A` is `(zd d).outerBoundary A`, `𝔹^∙(0, R)` is `zdBall d R`, `𝒢` is `zdGreen d` (for `d = 2` it is
`-a`), `𝒢_A` is `zdKilledGreen d A` (in `ℝ≥0∞`, read through `toReal` where a real number is needed), simple random walk
from `x` is `(zd d).walkPath x ω` under `driverLaw`, `τ_S` is `Digraph.hitTime S` (in `ℕ∞`), and `X_{τ_S}` is the walk
read at `(Digraph.hitTime S _).toNat` (the time is almost surely finite where it is used).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.returns-exit` (65beea4 line 2793): let `A ⊂ ℤ^d` be finite and `x ∈ A`. The number of visits to `x` before
`τ_{∂A}` by the walk from `x` is geometric on `{1, 2, …}` with mean `2d 𝒢_A(x, x)`, and independent of `X_{τ_{∂A}}`.
Reading choices: `d ≥ 1`; the number of visits `N` is the sum over `n ≥ 0` of the indicators of
`{X_n = x, n < τ_{∂A}}`, a function with values in `ℝ≥0∞`; "geometric on `{1, 2, …}`" is: there is `ϱ ∈ [0, 1)` with
`P{N = k} = ϱ^{k-1} (1 - ϱ)` for every `k ≥ 1`; "with mean `2d 𝒢_A(x, x)`" is `E[N] = 2d 𝒢_A(x, x)`, the expectation
being the integral `∫⁻ N` (an identity in `ℝ≥0∞`; it determines `ϱ`); "independent of `X_{τ_{∂A}}`" is
`P{N = k, X_{τ_{∂A}} = w} = P{N = k} P{X_{τ_{∂A}} = w}` for every integer `k ≥ 0` and every site `w` (the values
`k ≥ 1` carry all the mass of `N` by the first part). -/
def x_returns_exit : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ A : Set (Fin d → ℤ), A.Finite → ∀ x ∈ A,
    (∃ ϱ : ℝ, 0 ≤ ϱ ∧ ϱ < 1 ∧ ∀ k : ℕ, 1 ≤ k →
      (driverLaw {ω | (∑' n : ℕ, if (zd d).walkPath x ω n = x ∧
          (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) then (1 : ℝ≥0∞) else 0) =
            (k : ℝ≥0∞)}).toReal = ϱ ^ (k - 1) * (1 - ϱ)) ∧
    (∫⁻ ω, (∑' n : ℕ, if (zd d).walkPath x ω n = x ∧
        (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) then (1 : ℝ≥0∞) else 0) ∂driverLaw =
      (2 * d : ℝ≥0∞) * zdKilledGreen d A x x) ∧
    ∀ (k : ℕ) (w : Fin d → ℤ),
      driverLaw {ω | (∑' n : ℕ, if (zd d).walkPath x ω n = x ∧
          (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) then (1 : ℝ≥0∞) else 0) =
            (k : ℝ≥0∞) ∧
          (zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat = w} =
        driverLaw {ω | (∑' n : ℕ, if (zd d).walkPath x ω n = x ∧
          (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) then (1 : ℝ≥0∞) else 0) =
            (k : ℝ≥0∞)} *
          driverLaw {ω | (zd d).walkPath x ω
            (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat = w}

/-- `x.discretepoissonproblem` (65beea4 line 2813; solution `chapter-solutions.tex` lines 2011-2048, (c) at 2033-2047): let `d ≥ 2`, `A ⊂ ℤ^d` finite, `F : A → ℝ` and `b : ∂A → ℝ`, and
let `u : A ∪ ∂A → ℝ` be the unique solution of `eq:discretePDproblem`: `Δ^∙ u = F` in `A` and `u = b` on `∂A`.
(a) `u(x) = w(x) - ∑_{z ∈ A} 𝒢(x - z) F(z)` with `w` discrete harmonic in `A`. (b)
`u(x) = h(x) - ∑_{z ∈ A} 𝒢_A(x, z) F(z)`, where `h` solves the discrete Dirichlet problem in `A` with boundary values
`b`. (c) Give a probabilistic interpretation of `u(x)`: the answer of the printed solution,
`u(x) = E_x[b(X_{τ_{∂A}}) - (1/2d) ∑_{t=0}^{τ_{∂A}-1} F(X_t)]`.
Reading choices: `F`, `b`, `u`, `w`, `h` are functions on all of `ℤ^d`, of which only the values on `A`, `∂A`,
`A ∪ ∂A` enter; `u` is any function with `Δ^∙ u = F` in `A` and `u = b` on `∂A` (the three parts determine it on
`A ∪ ∂A`, so "the unique solution" needs no separate hypothesis); the identities are for `x ∈ A ∪ ∂A`; in (b) `h` is any
function harmonic in `A` with `h = b` on `∂A`; in (c) the random variable is integrable and its integral under
`driverLaw` is `u(x)`, with `τ_{∂A}` read through `toNat`. -/
def x_discretepoissonproblem : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ A : Set (Fin d → ℤ), ∀ hA : A.Finite, ∀ F b u : (Fin d → ℤ) → ℝ,
    (∀ x ∈ A, (zd d).laplacian u x = F x) → (∀ y ∈ (zd d).outerBoundary A, u y = b y) →
      (∃ w : (Fin d → ℤ) → ℝ, (∀ x ∈ A, (zd d).laplacian w x = 0) ∧
        ∀ x ∈ A ∪ (zd d).outerBoundary A, u x = w x - ∑ z ∈ hA.toFinset, zdGreen d (x - z) * F z) ∧
      (∀ h : (Fin d → ℤ) → ℝ, (∀ x ∈ A, (zd d).laplacian h x = 0) → (∀ y ∈ (zd d).outerBoundary A, h y = b y) →
        ∀ x ∈ A ∪ (zd d).outerBoundary A,
          u x = h x - ∑ z ∈ hA.toFinset, (zdKilledGreen d A x z).toReal * F z) ∧
      ∀ x ∈ A ∪ (zd d).outerBoundary A,
        Integrable (fun ω =>
          b ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) -
            (2 * (d : ℝ))⁻¹ * ∑ t ∈ Finset.range
              (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat, F ((zd d).walkPath x ω t))
          driverLaw ∧
        u x = ∫ ω,
          (b ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) -
            (2 * (d : ℝ))⁻¹ * ∑ t ∈ Finset.range
              (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat, F ((zd d).walkPath x ω t))
          ∂driverLaw

/-- `x.extremeannular` (65beea4 line 3015): let `d ≥ 2`, `R ≥ 2` and `B = 𝔹^∙(0, R)`. For `x ∈ B ∖ {0}`,
`P_x{τ_0 < τ_{∂B}} = 𝒢_B(0, x) / 𝒢_B(0, 0)`; and the estimate of this probability by `l.ballgreens` in dimensions
`d = 2` and `d ≥ 3`, as printed in the solution (lines 2304-2320):
`P_x{τ_0 < τ_{∂B}} = ((2π)⁻¹ log(R/|x|) + O(R⁻¹ + |x|⁻²)) / ((2π)⁻¹ log R + κ + O(R⁻¹))` for `d = 2` and
`P_x{τ_0 < τ_{∂B}} = (a_d (|x|^{2-d} - R^{2-d}) + O(R^{1-d} + |x|^{-d})) / (𝒢(0) - a_d R^{2-d} + O(R^{1-d}))` for
`d ≥ 3`.
Reading choices: `τ_0` is `Digraph.hitTime {0}` and the event is `τ_0 < τ_{∂B}` in `ℕ∞`; the `O` terms are written with
explicit constants as in `l_ballgreens`: there is `C` depending only on `d` such that for all `R ≥ 2` and
`x ∈ B ∖ {0}` there are error terms `e₁`, `e₂` with `|e₁| ≤ C (R⁻¹ + |x|⁻²)`, `|e₂| ≤ C R⁻¹` (for `d ≥ 3`:
`|e₁| ≤ C (R^{1-d} + |x|^{-d})`, `|e₂| ≤ C R^{1-d}`), the denominator with `e₂` is positive, and the probability is
the quotient. -/
def x_extremeannular : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∀ R : ℝ, 2 ≤ R → ∀ x ∈ zdBall d R, x ≠ 0 →
    (driverLaw {ω | Digraph.hitTime ({0} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)}).toReal =
      (zdKilledGreen d (zdBall d R) 0 x).toReal / (zdKilledGreen d (zdBall d R) 0 0).toReal) ∧
  (∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ x ∈ zdBall 2 R, x ≠ 0 → ∃ e₁ e₂ : ℝ,
    |e₁| ≤ C * (R⁻¹ + zdNorm x ^ (-(2 : ℝ))) ∧ |e₂| ≤ C * R⁻¹ ∧
    0 < (1 / (2 * Real.pi)) * Real.log R + potentialKappa + e₂ ∧
    (driverLaw {ω | Digraph.hitTime ({0} : Set (Fin 2 → ℤ)) ((zd 2).walkPath x ω) <
        Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) ((zd 2).walkPath x ω)}).toReal =
      ((1 / (2 * Real.pi)) * Real.log (R / zdNorm x) + e₁) /
        ((1 / (2 * Real.pi)) * Real.log R + potentialKappa + e₂)) ∧
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ x ∈ zdBall d R, x ≠ 0 → ∃ e₁ e₂ : ℝ,
    |e₁| ≤ C * (R ^ (1 - (d : ℝ)) + zdNorm x ^ (-(d : ℝ))) ∧ |e₂| ≤ C * R ^ (1 - (d : ℝ)) ∧
    0 < zdGreen d 0 - greenConstAd d * R ^ (2 - (d : ℝ)) + e₂ ∧
    (driverLaw {ω | Digraph.hitTime ({0} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)}).toReal =
      (greenConstAd d * (zdNorm x ^ (2 - (d : ℝ)) - R ^ (2 - (d : ℝ))) + e₁) /
        (zdGreen d 0 - greenConstAd d * R ^ (2 - (d : ℝ)) + e₂)

/-- `x.green-one-site` (65beea4 line 3029): let `A ⊂ ℤ^d` be finite, `z ∈ A` and `x, y ∈ A ∖ {z}`. Then
`𝒢_{A ∖ {z}}(x, y) = 𝒢_A(x, y) - 𝒢_A(x, z) 𝒢_A(z, y) / 𝒢_A(z, z)`; interpret the last term; and for `b ∈ ∂A` the walk
from `x` leaves `A ∖ {z}` at `b` with probability
`P_x{X_{τ_{∂A}} = b} - P_z{X_{τ_{∂A}} = b} 𝒢_A(x, z) / 𝒢_A(z, z)`.
Reading choices: `d ≥ 1`; the interpretation is the one of the printed solution (lines 2324-2328): the visits to `y`
before `τ_{∂A}` at times `n ≥ τ_z` have expected number `2d` times the last term, the expected number being
`∑_n P_x{X_n = y, τ_z ≤ n < τ_{∂A}}`; "leaves `A ∖ {z}` at `b`" is `X_{τ_{∂(A ∖ {z})}} = b`. -/
def x_green_one_site : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ A : Set (Fin d → ℤ), A.Finite → ∀ z ∈ A, ∀ x ∈ A, ∀ y ∈ A, x ≠ z → y ≠ z →
    (zdKilledGreen d (A \ {z}) x y).toReal =
        (zdKilledGreen d A x y).toReal -
          (zdKilledGreen d A x z).toReal * (zdKilledGreen d A z y).toReal / (zdKilledGreen d A z z).toReal ∧
    (∑' n : ℕ, driverLaw {ω | (zd d).walkPath x ω n = y ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≤ (n : ℕ∞) ∧
        (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)}).toReal =
      2 * d * ((zdKilledGreen d A x z).toReal * (zdKilledGreen d A z y).toReal / (zdKilledGreen d A z z).toReal) ∧
    ∀ b ∈ (zd d).outerBoundary A,
      (driverLaw {ω | (zd d).walkPath x ω
          (Digraph.hitTime ((zd d).outerBoundary (A \ {z})) ((zd d).walkPath x ω)).toNat = b}).toReal =
        (driverLaw {ω | (zd d).walkPath x ω
          (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat = b}).toReal -
          (driverLaw {ω | (zd d).walkPath z ω
            (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath z ω)).toNat = b}).toReal *
            (zdKilledGreen d A x z).toReal / (zdKilledGreen d A z z).toReal

end LaplacianGrowth.Book.Statement
