import LaplacianGrowth.Potential.GreenZd
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Polynomial functions on `ℤ^d` and the map `Ξ` to discrete harmonic polynomials

Book definitions from `chapter-discrete-potential-theory.tex` (pin `65beea4`), Section "Discrete Harmonic Polynomials": polynomial functions of a given degree
(line 1629, with the convention that `0` has degree `-1`), the polynomials `P_k` and the map `Ξ` (lines 2020-2050), and the space of discrete harmonic polynomials
of degree at most `k` (`l.dimension`, line 2110).
-/

open MvPolynomial

namespace LaplacianGrowth

/-- The function `ℤ^d → ℝ` of a polynomial `p ∈ ℝ[x_1, …, x_d]`. -/
noncomputable def mvPolyFun (d : ℕ) (p : MvPolynomial (Fin d) ℝ) : (Fin d → ℤ) → ℝ := fun x => eval (fun i => (x i : ℝ)) p

/-- `p` has degree at most `n ∈ ℤ`, with the convention that `0` has degree `-1` and nonzero constants degree `0` (65beea4 line 1654). -/
def MvDegLE {d : ℕ} (n : ℤ) (p : MvPolynomial (Fin d) ℝ) : Prop := p = 0 ∨ (0 ≤ n ∧ (p.totalDegree : ℤ) ≤ n)

/-- `f : ℤ^d → ℝ` is a polynomial function of degree at most `n` (65beea4 lines 1629-1657): `f` is the function of a polynomial of degree at most `n`. -/
def IsPolyLE (d : ℕ) (n : ℤ) (f : (Fin d → ℤ) → ℝ) : Prop := ∃ p : MvPolynomial (Fin d) ℝ, MvDegLE n p ∧ f = mvPolyFun d p

/-- The Laplacian `Δ = ∑_i ∂²/∂x_i²` of a polynomial. -/
noncomputable def mvLaplacian (d : ℕ) (p : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ := ∑ i, pderiv i (pderiv i p)

/-- The monic polynomial `P_k(x) = ∏_{j=0}^{k-1} (x + j - (k-1)/2)` of degree `k` (65beea4 line 2014). -/
noncomputable def centralPoly (k : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C ((j : ℝ) - ((k : ℝ) - 1) / 2))

/-- The linear map `Ξ` on `ℝ[x_1, …, x_d]` with `Ξ(∏_j x_j^{k_j}) = ∏_j P_{k_j}(x_j)` (65beea4 line 2028), written on a polynomial through its monomials. -/
noncomputable def discXi (d : ℕ) (f : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ m ∈ f.support, C (f.coeff m) * ∏ j, Polynomial.aeval (X j) (centralPoly (m j))

/-- The set of discrete harmonic polynomials of degree at most `k` on `ℤ^d` (65beea4 line 2110): `Δ^∙` of the polynomial function vanishes at every site of `ℤ^d`
(`Δ^∙ = (zd d).laplacian`). It is a vector subspace of `ℝ[x_1, …, x_d]`, so the dimension of the space is the dimension of its span. -/
def discHarmPolySet (d k : ℕ) : Set (MvPolynomial (Fin d) ℝ) :=
  {p | p.totalDegree ≤ k ∧ ∀ x : Fin d → ℤ, (zd d).laplacian (mvPolyFun d p) x = 0}

/-- Sanity: the zero function is a polynomial of degree at most `-1`. -/
example (d : ℕ) : IsPolyLE d (-1) 0 := ⟨0, Or.inl rfl, by funext x; simp [mvPolyFun]⟩

end LaplacianGrowth
