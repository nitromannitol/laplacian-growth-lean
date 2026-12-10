import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Rotor.Recurrence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Statements of exercises: `chapter-discrete-potential-theory.tex` (harmonic and superharmonic functions)

One `Prop` per book `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4` (docstring
line numbers refer to `65beea4`). The proofs are the theorems of the same names in `LaplacianGrowth.Book`
(`LaplacianGrowth/Book/Potential/DiscreteExercisesSuperharmonic.lean`).

As in `LaplacianGrowth/Book/Statements/DiscretePotential.lean`: `ℤ^d` is `Fin d → ℤ` with `1 ≤ d`, the discrete
Laplacian `Δf(x) = ∑_{y∼x} (f(y) - f(x))` (book eq. `discrete-laplacian`) is `(zd d).laplacian`, a function is discrete
harmonic (superharmonic) at `x` if `Δf(x) = 0` (`Δf(x) ≤ 0`), and `∂A` is `(zd d).outerBoundary A`. A function on
`Ā = A ∪ ∂A` is written as a function on all of `ℤ^d`: `Δ` at the sites of `A` reads only its values on `Ā`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.aboveharmonic` (65beea4 line 2568): let `A ⊂ ℤ^d` be finite and let `h, g : Ā → ℝ` be such that `h` is discrete
harmonic on `A` and `g` is discrete superharmonic on `A`. If `g ≥ h` on `∂A`, then `g ≥ h` on `A`. Reading choices: `h`
and `g` are functions on all of `ℤ^d` (only their values on `Ā` enter the hypotheses and the conclusion); `1 ≤ d`. -/
def x_aboveharmonic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ A : Set (Fin d → ℤ), A.Finite → ∀ h g : (Fin d → ℤ) → ℝ,
    (∀ x ∈ A, (zd d).laplacian h x = 0) → (∀ x ∈ A, (zd d).laplacian g x ≤ 0) →
      (∀ y ∈ (zd d).outerBoundary A, h y ≤ g y) → ∀ x ∈ A, h x ≤ g x

/-- `x.discrete-perron` (65beea4 line 2576): let `g : ℤ^d → ℝ` be discrete superharmonic and let `A ⊂ ℤ^d` be finite.
Let `h : ℤ^d → ℝ` be the unique function that equals `g` outside `A` and is discrete harmonic on `A`. Then `h` is
discrete superharmonic on `ℤ^d`. Reading choices: the conclusion is stated for every `h` with the two defining
properties (equal to `g` outside `A`, discrete harmonic on `A`); that there is exactly one such `h` is the book's
presupposition and is not part of what the exercise asks to prove: it is the existence and uniqueness of the solution
of the discrete Dirichlet problem, lines 118-128 of `chapter-discrete-potential-theory.tex` (65beea4), and the
library lemma `LaplacianGrowth.ExercisesSuperharmonic.existsUnique_harmonic_extension`; `1 ≤ d`. -/
def x_discrete_perron : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ g : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian g x ≤ 0) → ∀ A : Set (Fin d → ℤ), A.Finite →
    ∀ h : (Fin d → ℤ) → ℝ, (∀ x ∉ A, h x = g x) → (∀ x ∈ A, (zd d).laplacian h x = 0) →
      ∀ x, (zd d).laplacian h x ≤ 0

/-- `x.min-superharmonic` (65beea4 line 2585): let `f, g : ℤ^d → ℝ` be discrete superharmonic. Determine whether
`min(f, g)` and `max(f, g)` must be discrete superharmonic. The answer of the book: the minimum is always discrete
superharmonic; the maximum need not be. Reading choices: `min(f, g)` and `max(f, g)` are the pointwise minimum and
maximum; "need not be" is stated in every dimension `d ≥ 1` (the example of the solution, `x_1` and `-x_1`, lives in
every `ℤ^d`): there are discrete superharmonic `f, g` and a site where the discrete Laplacian of `max(f, g)` is
positive; `1 ≤ d`. -/
def x_min_superharmonic : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ f g : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian f x ≤ 0) → (∀ x, (zd d).laplacian g x ≤ 0) →
    ∀ x, (zd d).laplacian (fun y => min (f y) (g y)) x ≤ 0) ∧
  ∀ d : ℕ, 1 ≤ d → ∃ f g : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian f x ≤ 0) ∧ (∀ x, (zd d).laplacian g x ≤ 0) ∧
    ∃ x, 0 < (zd d).laplacian (fun y => max (f y) (g y)) x

/-- `x.selfadjoint` (65beea4 line 2592): let `L²(ℤ^d)` be the space of square-summable functions `ℤ^d → ℝ`, with the
inner product `(f, g) = ∑_{x ∈ ℤ^d} f(x) g(x)`. The discrete Laplacian is self-adjoint on `L²(ℤ^d)`, that is,
`(f, Δg) = (Δf, g)` for all `f, g ∈ L²(ℤ^d)`. Reading choices: `f ∈ L²(ℤ^d)` is `Summable fun x => f x ^ 2`; the sums
over `ℤ^d` are `∑'`, and since `∑'` of a family that is not summable is `0` by convention, the statement also says that
the two families `f(x) Δg(x)` and `Δf(x) g(x)` are summable (so that the two inner products are sums in the usual
sense); "on `L²(ℤ^d)`" is read as: `Δ` maps `L²(ℤ^d)` to itself (first part), so that `(f, Δg)` and `(Δf, g)` are
inner products of `L²(ℤ^d)`; `1 ≤ d`. -/
def x_selfadjoint : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    (∀ g : (Fin d → ℤ) → ℝ, (Summable fun x => g x ^ 2) → Summable fun x => (zd d).laplacian g x ^ 2) ∧
    ∀ f g : (Fin d → ℤ) → ℝ, (Summable fun x => f x ^ 2) → (Summable fun x => g x ^ 2) →
      (Summable fun x => f x * (zd d).laplacian g x) ∧ (Summable fun x => (zd d).laplacian f x * g x) ∧
        ∑' x, f x * (zd d).laplacian g x = ∑' x, (zd d).laplacian f x * g x

end LaplacianGrowth.Book.Statement
