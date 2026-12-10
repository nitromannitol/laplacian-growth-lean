import LaplacianGrowth.Continuum.HarmonicPolynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Statements: exercises of `chapter-continuous-potential-theory.tex` on harmonic polynomials (book pin `65beea4`)

One `Prop` per exercise: `x.powersofz.continuum` (line 2378), `x.conformal-laplacian` (line 2390),
`x.radial-factor-not-harmonic` (line 2419), `x.harmonic-polynomial-decomposition` (line 2425) and
`x.vanishing-on-parabola` (line 2448). Polynomials on `ℝ^d` are `MvPolynomial (Fin d) ℝ`, with the formal Laplacian
`mvLaplacian` and the degree bound `MvDegLE`, as in the statement of `l.harmonicextensionofpolynomial`
(`LaplacianGrowth/Book/Statements/ContinuousPotential.lean`); harmonic functions are `IsMVHarmonicOn` (`d.harmonic`);
`ℝ²` is `ℂ` for the exercise on holomorphic maps, as in `l.harmonic-holomorphic-composition`, with the Laplacian of
`u : ℂ → ℝ` written `∂ₓ²u + ∂ᵧ²u = D²u(z)(1, 1) + D²u(z)(i, i)`.

New notions: `homogeneousPolys` (the book's `𝒫_m(d)` with its convention for `m < 0`) and `harmonicHomogeneousPolys`
(the book's `Harm_m(d)`), each with a sanity lemma.
-/

open MvPolynomial

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.powersofz.continuum` (65beea4 line 2378): `1` and the real and imaginary parts of `(x + iy)^k` for `k ≥ 1` form
a basis for the space of harmonic polynomials in `ℝ²`.

Reading choices. The real and imaginary parts of `(x + iy)^k` are the polynomials `P k`, `Q k` in `ℝ[x, y]` (`x` the
variable `0`, `y` the variable `1`) whose values are `Re (x + iy)^k` and `Im (x + iy)^k`; such polynomials exist and the
values determine them. The family is indexed by `ℕ ⊕ ℕ`: `inl k ↦ P k` (`k ≥ 0`, where `P 0 = 1` is the book's `1`) and
`inr k ↦ Q (k + 1)` (the imaginary parts for the exponents `k + 1 ≥ 1`). A harmonic polynomial is a polynomial `p` with
`Δp = 0` (`mvLaplacian`, as in `l.harmonicextensionofpolynomial`). A basis: the family is linearly independent and its
span is the set of harmonic polynomials. -/
def x_powersofz_continuum : Prop :=
  ∃ P Q : ℕ → MvPolynomial (Fin 2) ℝ,
    (∀ (k : ℕ) (x y : ℝ), eval ![x, y] (P k) = (((x : ℂ) + (y : ℂ) * Complex.I) ^ k).re) ∧
    (∀ (k : ℕ) (x y : ℝ), eval ![x, y] (Q k) = (((x : ℂ) + (y : ℂ) * Complex.I) ^ k).im) ∧
    LinearIndependent ℝ (Sum.elim P fun k => Q (k + 1)) ∧
    (Submodule.span ℝ (Set.range (Sum.elim P fun k => Q (k + 1))) : Set (MvPolynomial (Fin 2) ℝ)) =
      {p | mvLaplacian 2 p = 0}

/-- `x.conformal-laplacian` (65beea4 line 2390): let `Ω₁, Ω₂ ⊂ ℂ` be open. If `ψ : Ω₁ → Ω₂` is holomorphic and
`u ∈ C²(Ω₂)`, then `Δ(u ∘ ψ)(z) = |ψ'(z)|² (Δu)(ψ(z))` (for `z ∈ Ω₁`).

Reading choices. `u` is real valued; `ℝ²` is `ℂ`, and the Laplacian of a function `v : ℂ → ℝ` at `z` is
`∂ₓ²v + ∂ᵧ²v = D²v(z)(1, 1) + D²v(z)(i, i)` (the form of the library's `isMVHarmonicOn_iff_contDiffOn_laplacian`);
`ψ'` is the complex derivative `deriv ψ`. -/
def x_conformal_laplacian : Prop :=
  ∀ Ω₁ Ω₂ : Set ℂ, IsOpen Ω₁ → IsOpen Ω₂ → ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω₁ → Set.MapsTo ψ Ω₁ Ω₂ →
    ∀ u : ℂ → ℝ, ContDiffOn ℝ 2 u Ω₂ → ∀ z ∈ Ω₁,
      fderiv ℝ (fderiv ℝ (u ∘ ψ)) z 1 1 + fderiv ℝ (fderiv ℝ (u ∘ ψ)) z Complex.I Complex.I =
        ‖deriv ψ z‖ ^ 2 *
          (fderiv ℝ (fderiv ℝ u) (ψ z) 1 1 + fderiv ℝ (fderiv ℝ u) (ψ z) Complex.I Complex.I)

/-- `x.radial-factor-not-harmonic` (65beea4 line 2419): let `d ≥ 2`. If `p ∈ ℝ[x_1, …, x_d]` is a nonzero polynomial,
then `p(x)|x|²` is not harmonic.

Reading choices. "Not harmonic" is: the function `x ↦ p(x)|x|²` is not harmonic on `ℝ^d` (`d.harmonic`,
`IsMVHarmonicOn` on the whole space). -/
def x_radial_factor_not_harmonic : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ p : MvPolynomial (Fin d) ℝ, p ≠ 0 →
    ¬ IsMVHarmonicOn (Set.univ : Set (EucSpace d)) (fun x => eval (fun i => x i) p * ‖x‖ ^ 2)

/-- `𝒫_m(d)` (65beea4 line 2425): the vector space of homogeneous polynomials of degree `m` in `ℝ^d`, with the book's
convention `𝒫_m(d) = {0}` when `m < 0`. For `m ≥ 0` it is Mathlib's `homogeneousSubmodule` (which contains `0`). -/
noncomputable def homogeneousPolys (d : ℕ) (m : ℤ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  if 0 ≤ m then homogeneousSubmodule (Fin d) ℝ m.toNat else ⊥

/-- Sanity (`homogeneousPolys`): for a natural number `m`, a polynomial is in `𝒫_m(d)` iff it is homogeneous of
degree `m`. -/
theorem mem_homogeneousPolys_natCast (d m : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    p ∈ homogeneousPolys d (m : ℤ) ↔ p.IsHomogeneous m := by
  simp [homogeneousPolys]

/-- Sanity (`homogeneousPolys`): `𝒫_m(d) = {0}` when `m < 0`. -/
theorem homogeneousPolys_of_neg (d : ℕ) {m : ℤ} (hm : m < 0) : homogeneousPolys d m = ⊥ := by
  simp [homogeneousPolys, not_le.2 hm]

/-- `Harm_m(d)` (65beea4 line 2425): the subspace of `𝒫_m(d)` which consists of harmonic polynomials, the polynomials
`p ∈ 𝒫_m(d)` with `Δp = 0` (`mvLapLin` is the formal Laplacian `mvLaplacian` as a linear map). -/
noncomputable def harmonicHomogeneousPolys (d : ℕ) (m : ℤ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  homogeneousPolys d m ⊓ LinearMap.ker (mvLapLin d)

/-- Sanity (`harmonicHomogeneousPolys`): for a natural number `m`, a polynomial is in `Harm_m(d)` iff it is homogeneous
of degree `m` with `Δp = 0`. -/
theorem mem_harmonicHomogeneousPolys_natCast (d m : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    p ∈ harmonicHomogeneousPolys d (m : ℤ) ↔ p.IsHomogeneous m ∧ mvLaplacian d p = 0 := by
  rw [harmonicHomogeneousPolys, Submodule.mem_inf, mem_homogeneousPolys_natCast, LinearMap.mem_ker, mvLapLin_apply]

/-- `x.harmonic-polynomial-decomposition` (65beea4 line 2425): let `d ≥ 2` and `m ≥ 0` be integers, `𝒫_m(d)` the
vector space of homogeneous polynomials of degree `m` in `ℝ^d` (`𝒫_m(d) = {0}` when `m < 0`) and `Harm_m(d)` its
subspace of harmonic polynomials.
(a) `𝒫_m(d) = Harm_m(d) ⊕ |x|² 𝒫_{m-2}(d)`.
(b) `dim Harm_m(d) = dim 𝒫_m(d) - dim 𝒫_{m-2}(d)`.
(c) `dim 𝒫_m(d) = binom(d + m - 1, d - 1)`.
(d) For `m ≥ 1`, `Re((x + iy)^m)` and `Im((x + iy)^m)` form a basis for `Harm_m(2)`.

Reading choices. (a) The direct sum inside the space of all polynomials: the two subspaces `Harm_m(d)` and
`|x|² 𝒫_{m-2}(d)` (the image of `𝒫_{m-2}(d)` under multiplication by `|x|² = ∑ x_i²`) meet in `{0}` and their sum is
`𝒫_m(d)`. (b) The dimensions are `Module.finrank` (the spaces are finite-dimensional), and the equation is in `ℤ`.
(d) As in `x.powersofz.continuum`: the two polynomials are the polynomials `P`, `Q` with the values `Re (x + iy)^m` and
`Im (x + iy)^m`; a basis: the pair is linearly independent and its span is `Harm_m(2)`. -/
def x_harmonic_polynomial_decomposition : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∀ m : ℕ,
    (harmonicHomogeneousPolys d m ⊓
          (homogeneousPolys d ((m : ℤ) - 2)).map
            (LinearMap.mulLeft ℝ (∑ i, (X i : MvPolynomial (Fin d) ℝ) ^ 2)) = ⊥ ∧
      harmonicHomogeneousPolys d m ⊔
          (homogeneousPolys d ((m : ℤ) - 2)).map
            (LinearMap.mulLeft ℝ (∑ i, (X i : MvPolynomial (Fin d) ℝ) ^ 2)) = homogeneousPolys d m) ∧
    (Module.finrank ℝ (harmonicHomogeneousPolys d m) : ℤ) =
      (Module.finrank ℝ (homogeneousPolys d m) : ℤ) - (Module.finrank ℝ (homogeneousPolys d ((m : ℤ) - 2)) : ℤ) ∧
    Module.finrank ℝ (homogeneousPolys d m) = (d + m - 1).choose (d - 1)) ∧
  ∀ m : ℕ, 1 ≤ m → ∃ P Q : MvPolynomial (Fin 2) ℝ,
    (∀ x y : ℝ, eval ![x, y] P = (((x : ℂ) + (y : ℂ) * Complex.I) ^ m).re) ∧
    (∀ x y : ℝ, eval ![x, y] Q = (((x : ℂ) + (y : ℂ) * Complex.I) ^ m).im) ∧
    LinearIndependent ℝ ![P, Q] ∧ Submodule.span ℝ (Set.range ![P, Q]) = harmonicHomogeneousPolys 2 m

/-- `x.vanishing-on-parabola` (65beea4 line 2448): let `d ≥ 2`, `p(x) = x_d - ∑_{i=1}^{d-1} x_i²` and
`W = {x ∈ ℝ^d : p(x) > 0}`. Let `F ∈ ℝ[x_1, …, x_d]` be a polynomial of total degree `m ≥ 0`. There is a polynomial
`h` of total degree at most `m` with `Δh = 0` on `ℝ^d` and `h = F` on `∂W`; moreover `F = p g + h` for a polynomial `g`
of total degree at most `m - 2`, with `g = 0` when `m < 2`.
(a) For `M > 0` let `W_M = W ∩ {x_d < M}`. If `u` is harmonic in `W_M`, continuous on `W̄_M`, nonpositive on
`∂W ∩ {x_d ≤ M}` and at most `1` on `W ∩ {x_d = M}`, then `u(x) ≤ (1/cos 1) exp(-(M - x_d)/√M)` for `x ∈ W_M`.
(b) If `u` is harmonic in `W`, continuous on `W̄`, `u = 0` on `∂W` and `|u(x)| ≤ C (1 + |x|)^k` for constants `C < ∞`
and `k ≥ 0`, then `u = 0` in `W`.
(Part (c) of the exercise is the instruction to conclude the first claim.)

Reading choices. `x_d` is the coordinate of index `l = d - 1` of `Fin d`, and the sum is over the other coordinates.
`Δh = 0` is the formal Laplacian of the polynomial and the bound on the degree of `g` is `MvDegLE` (`g = 0` when
`m < 2`), both as in `l.harmonicextensionofpolynomial`; `m` is the total degree of `F`. In (b) the exponent `k ≥ 0` is
a real number and the bound is asked on `W̄`, where `u` is given. -/
def x_vanishing_on_parabola : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d,
    let l : Fin d := ⟨d - 1, by omega⟩
    let p : MvPolynomial (Fin d) ℝ := X l - ∑ i ∈ Finset.univ.erase l, (X i : MvPolynomial (Fin d) ℝ) ^ 2
    let W : Set (EucSpace d) := {x | 0 < eval (fun i => x i) p}
    (∀ F : MvPolynomial (Fin d) ℝ, ∃ h g : MvPolynomial (Fin d) ℝ,
      h.totalDegree ≤ F.totalDegree ∧ mvLaplacian d h = 0 ∧
      (∀ x ∈ frontier W, eval (fun i => x i) h = eval (fun i => x i) F) ∧
      F = p * g + h ∧ MvDegLE ((F.totalDegree : ℤ) - 2) g) ∧
    (∀ M : ℝ, 0 < M → ∀ u : EucSpace d → ℝ, IsMVHarmonicOn (W ∩ {x | x l < M}) u →
      ContinuousOn u (closure (W ∩ {x | x l < M})) → (∀ x ∈ frontier W, x l ≤ M → u x ≤ 0) →
      (∀ x ∈ W, x l = M → u x ≤ 1) →
        ∀ x ∈ W ∩ {x | x l < M}, u x ≤ 1 / Real.cos 1 * Real.exp (-((M - x l) / Real.sqrt M))) ∧
    (∀ u : EucSpace d → ℝ, IsMVHarmonicOn W u → ContinuousOn u (closure W) → (∀ x ∈ frontier W, u x = 0) →
      ∀ C k : ℝ, 0 ≤ k → (∀ x ∈ closure W, |u x| ≤ C * (1 + ‖x‖) ^ k) → ∀ x ∈ W, u x = 0)

end LaplacianGrowth.Book.Statement
