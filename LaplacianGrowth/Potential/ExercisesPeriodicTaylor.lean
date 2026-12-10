import LaplacianGrowth.Continuum.HarmonicPolynomial
import LaplacianGrowth.Potential.DirichletConvergence
import LaplacianGrowth.Lattice.Properties

/-!
# `x.degreeatmost3`: `Δ^∙ f = Δ f` for a combination of monomials `x_1^{n_1} ⋯ x_d^{n_d}` with every `n_i ≤ 3`

`chapter-discrete-potential-theory.tex` (book `65beea4`), lines 3139-3144; solution `chapter-solutions.tex`, lines 2491-2492: "Take `δ=1` and `k=4`
in (eq:even-taylor) and sum over `1 ≤ i ≤ d`. The fourth derivatives on the right side vanish." `eq:even-taylor` (chapter lines 1152-1161)
with `k = 4` (`Taylor.even_taylor_four`): `f(x + δ𝐞_i) - 2 f(x) + f(x - δ𝐞_i) = δ² ∂_i² f(x) + (δ⁴/4!) (∂_i⁴ f(ξ_+) + ∂_i⁴ f(ξ_-))`.
-/

namespace LaplacianGrowth.ExercisesPeriodic

open MvPolynomial LaplacianGrowth.Continuum

variable {d : ℕ}

/-- The `k`th derivative of `t ↦ p(x + t 𝐞_i)` is the function of `∂_i^k p` (FILL: the derivatives of the function of a polynomial are those of the
polynomial; by `Continuum.hasDerivAt_polyEval_line`). -/
theorem iteratedDeriv_polyEval_line (p : MvPolynomial (Fin d) ℝ) (x : EucSpace d) (i : Fin d) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => polyEval d p (x + t • eucBasis d i)) =
      fun s => polyEval d ((pderiv i)^[k] p) (x + s • eucBasis d i) := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    rw [Function.iterate_succ_apply']
    exact (hasDerivAt_polyEval_line _ x i s).deriv

/-- The pure partial derivative `∂_i^k` of the function of a polynomial is the function of `∂_i^k p` (FILL, as above). -/
theorem purePartial_polyEval (p : MvPolynomial (Fin d) ℝ) (i : Fin d) (k : ℕ) (y : EucSpace d) :
    purePartial d k (polyEval d p) i y = polyEval d ((pderiv i)^[k] p) y := by
  have hl := LaplacianGrowth.Taylor.iteratedDeriv_line (f := polyEval d p) (Ω := Set.univ) isOpen_univ (k := k)
    (contDiff_polyEval p _).contDiffOn y (eucBasis d i) k le_rfl 0 (Set.mem_univ _)
  rw [zero_smul, add_zero] at hl
  unfold purePartial
  rw [← hl, iteratedDeriv_polyEval_line]
  simp only [zero_smul, add_zero]

/-- `∂_i^k (c x^n) = c n_i (n_i - 1) ⋯ (n_i - k + 1) x^{n - k 𝐞_i}`. -/
theorem iterate_pderiv_monomial (i : Fin d) (k : ℕ) (n : Fin d →₀ ℕ) (c : ℝ) :
    (pderiv i)^[k] (monomial n c) = monomial (n - Finsupp.single i k) (c * ((n i).descFactorial k : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_monomial]
    have h1 : n - Finsupp.single i k - Finsupp.single i 1 = n - Finsupp.single i (k + 1) := by
      rw [tsub_tsub, ← Finsupp.single_add]
    have h2 : (n - Finsupp.single i k) i = n i - k := by simp
    rw [h1, h2, Nat.descFactorial_succ, Nat.cast_mul]
    congr 1
    ring

theorem iterate_pderiv_sum (i : Fin d) (k : ℕ) {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin d) ℝ) :
    (pderiv i)^[k] (∑ v ∈ s, g v) = ∑ v ∈ s, (pderiv i)^[k] (g v) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, map_sum, ih]

/-- "The fourth derivatives vanish" (solution line 2492): if every monomial of `f` has exponent at most `3` in `x_i`, then `∂_i⁴ f = 0`. -/
theorem iterate_pderiv_four_eq_zero {f : MvPolynomial (Fin d) ℝ} (hf : ∀ n ∈ f.support, ∀ i : Fin d, n i ≤ 3) (i : Fin d) :
    (pderiv i)^[4] f = 0 := by
  have h := iterate_pderiv_sum i 4 f.support (fun v => monomial v (coeff v f))
  rw [f.support_sum_monomial_coeff] at h
  rw [h]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [iterate_pderiv_monomial, Nat.descFactorial_eq_zero_iff_lt.2 (by have := hf n hn i; omega)]
  simp

theorem mvPolyFun_eq_polyEval (p : MvPolynomial (Fin d) ℝ) (x : Fin d → ℤ) : mvPolyFun d p x = polyEval d p (zdToEuc d x) := by
  rfl

/-- `x.degreeatmost3` (solution lines 2491-2492, book `65beea4`), for `f` a linear combination of monomials `x_1^{n_1} ⋯ x_d^{n_d}` with every `n_i ≤ 3` (total degree up to
`3d`): take `δ = 1` in `eq:even-taylor` with `k = 4` (`Taylor.even_taylor_four`, at the lattice point `x` and in
each direction `𝐞_i`); the fourth derivatives on the right side vanish (`iterate_pderiv_four_eq_zero`), so
`f(x + 𝐞_i) + f(x - 𝐞_i) - 2 f(x) = ∂_i² f(x)`, and the sum over `i` is `Δ^∙ f(x) = Δ f(x)`. -/
theorem laplacian_eq_of_exponents_le_three {f : MvPolynomial (Fin d) ℝ} (hf : ∀ n ∈ f.support, ∀ i : Fin d, n i ≤ 3)
    (x : Fin d → ℤ) : (zd d).laplacian (mvPolyFun d f) x = mvPolyFun d (mvLaplacian d f) x := by
  rw [zd_laplacian_apply, mvLaplacian, DiscretePolynomial.mvPolyFun_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨ξ₁, -, ξ₂, -, h⟩ := LaplacianGrowth.Taylor.even_taylor_four (Ω := Set.univ) isOpen_univ (f := polyEval d f)
    (contDiff_polyEval f _).contDiffOn (zdToEuc d x) i (δ := 1) one_pos (fun _ _ => Set.mem_univ _)
  simp only [purePartial_polyEval, iterate_pderiv_four_eq_zero hf i, polyEval_zero, one_smul, one_pow, one_mul, add_zero,
    mul_zero, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h
  have e1 : zdToEuc d (x + Pi.single i 1) = zdToEuc d x + eucBasis d i := by
    rw [← DirichletConvergence.zdToEuc_single]; ext j; simp [zdToEuc]
  have e2 : zdToEuc d (x - Pi.single i 1) = zdToEuc d x - eucBasis d i := by
    rw [← DirichletConvergence.zdToEuc_single]; ext j; simp [zdToEuc]
  rw [mvPolyFun_eq_polyEval f (x + Pi.single i 1), mvPolyFun_eq_polyEval f (x - Pi.single i 1), mvPolyFun_eq_polyEval f x,
    mvPolyFun_eq_polyEval (pderiv i (pderiv i f)) x, e1, e2]
  linarith

end LaplacianGrowth.ExercisesPeriodic
