import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Potential.DiscretePolynomial
import LaplacianGrowth.Potential.ExercisesPeriodicPowersDefs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Defs

/-!
# Statements: exercises of `chapter-discrete-potential-theory.tex` on polynomials and periodic functions

One `Prop` per book `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4` (docstring line numbers refer to `65beea4`).
The discrete Laplacian `Δ^∙` on `ℤ^d` is `(zd d).laplacian` (`Δ^∙ f(x) = ∑_{y ∼ x} (f(y) - f(x))`), a polynomial `f ∈ ℝ[x_1, …, x_d]` is a
`MvPolynomial (Fin d) ℝ` with function `mvPolyFun d f` on `ℤ^d`, `Δ f` of a polynomial is `mvLaplacian d f`, and `Ξ` is `discXi`, as in the statements
`l_discretepolynomial` and `l_dimension` of `DiscretePotential.lean`. A function `f : ℤ^d → ℝ` is periodic when there is a positive integer `m` with
`f(x + m y) = f(x)` for all `x, y ∈ ℤ^d` (line 3201).
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth MvPolynomial

/-- `x.degreeatmost3` (65beea4 line 3139): let `f ∈ ℝ[x_1, …, x_d]` be a linear combination of monomials `x_1^{n_1} ⋯ x_d^{n_d}` with `0 ≤ n_i ≤ 3` for all `i`
(every monomial of the support of `f` has all exponents at most `3`). Then `Δ^∙ f = Δ f`: at every site `x ∈ ℤ^d`, the discrete Laplacian of the function of `f`
is the value of the polynomial `Δ f` (the equality of the two sides as functions on `ℤ^d`, the domain of `Δ^∙`; `Δ f = ∑_i ∂_i² f` is the formal Laplacian of
the polynomial, as in `l_discretepolynomial`). Every `d ≥ 0`. -/
def x_degreeatmost3 : Prop :=
  ∀ d : ℕ, ∀ f : MvPolynomial (Fin d) ℝ, (∀ n ∈ f.support, ∀ i : Fin d, n i ≤ 3) →
    ∀ x : Fin d → ℤ, (zd d).laplacian (mvPolyFun d f) x = mvPolyFun d (mvLaplacian d f) x

/-- `x.periodic` (65beea4 line 3199): if `f : ℤ^d → ℝ` is periodic, that is, there is a positive integer `m` such that `f(x + m y) = f(x)` for all `x, y ∈ ℤ^d`,
with average value zero, that is, `∑_{x ∈ {1, …, m}^d} f(x) = 0` (the sum over the box of the same `m`), then there is a periodic function `F` such that
`f = Δ^∙ F` (the period of `F` is some positive integer, not necessarily `m`). Every `d ≥ 0`. -/
def x_periodic : Prop :=
  ∀ d : ℕ, ∀ f : (Fin d → ℤ) → ℝ, ∀ m : ℕ, 0 < m → (∀ x y : Fin d → ℤ, f (x + (m : ℤ) • y) = f x) →
    ∑ x ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (m : ℤ)), f x = 0 →
    ∃ F : (Fin d → ℤ) → ℝ, (∃ M : ℕ, 0 < M ∧ ∀ x y : Fin d → ℤ, F (x + (M : ℤ) • y) = F x) ∧
      ∀ x : Fin d → ℤ, f x = (zd d).laplacian F x

/-- `x.quadraticplusperiodic` (65beea4 line 3211): if `f : ℤ^d → ℝ` is periodic (in the sense of `x.periodic`: there is a positive integer `m` such that
`f(x + m y) = f(x)` for all `x, y ∈ ℤ^d`), then there are a constant `c ∈ ℝ` and a periodic function `F` such that `f = Δ^∙ (F + c |x|²)`, with
`|x|² = ∑_i x_i²` the square of the Euclidean norm `zdNorm`. The dimension is `d ≥ 1` (for `d = 0` the lattice is a point, `Δ^∙` is zero and a nonzero
constant `f` is not of this form). -/
def x_quadraticplusperiodic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ f : (Fin d → ℤ) → ℝ, (∃ m : ℕ, 0 < m ∧ ∀ x y : Fin d → ℤ, f (x + (m : ℤ) • y) = f x) →
    ∃ (c : ℝ) (F : (Fin d → ℤ) → ℝ), (∃ M : ℕ, 0 < M ∧ ∀ x y : Fin d → ℤ, F (x + (M : ℤ) • y) = F x) ∧
      ∀ x : Fin d → ℤ, f x = (zd d).laplacian (fun z => F z + c * zdNorm z ^ 2) x

/-- `x.powersofz` (65beea4 line 3185): let `Ξ` be the map of `l.discretepolynomial`. Then `1` and the polynomials `Ξ(Re (x + iy)^k)` and `Ξ(Im (x + iy)^k)` for
`k ≥ 1` form a basis for the discrete harmonic polynomials on `ℤ²`. The list is the family indexed by one point (for `1`) and two copies of `ℕ` (the index `k`
stands for the exponent `k + 1 ≥ 1`, in the copy for `Re` and in the copy for `Im`); `Re (x + iy)^k` and `Im (x + iy)^k` are the polynomials `zPowRe k` and
`zPowIm k` of `ℝ[x_1, x_2]`. "Form a basis": the family is linearly independent over `ℝ`, and a polynomial `p ∈ ℝ[x_1, x_2]` is in its linear span if and only
if it is discrete harmonic on `ℤ²` (`Δ^∙` of its function vanishes at every site, as in `discHarmPolySet`, with no bound on the degree). -/
def x_powersofz : Prop :=
  LinearIndependent ℝ (Sum.elim (fun _ : Unit => (1 : MvPolynomial (Fin 2) ℝ))
      (Sum.elim (fun k : ℕ => discXi 2 (zPowRe (k + 1))) (fun k : ℕ => discXi 2 (zPowIm (k + 1))))) ∧
    ∀ p : MvPolynomial (Fin 2) ℝ,
      p ∈ Submodule.span ℝ (Set.range (Sum.elim (fun _ : Unit => (1 : MvPolynomial (Fin 2) ℝ))
        (Sum.elim (fun k : ℕ => discXi 2 (zPowRe (k + 1))) (fun k : ℕ => discXi 2 (zPowIm (k + 1)))))) ↔
      ∀ x : Fin 2 → ℤ, (zd 2).laplacian (mvPolyFun 2 p) x = 0

end LaplacianGrowth.Book.Statement
