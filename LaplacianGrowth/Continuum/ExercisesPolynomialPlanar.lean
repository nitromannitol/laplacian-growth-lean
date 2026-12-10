import LaplacianGrowth.Continuum.ExercisesPolynomialBasic
import LaplacianGrowth.Continuum.Planar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# `x.powersofz.continuum`: the harmonic polynomials of `ℝ²` (`chapter-continuous-potential-theory.tex`, pin `65beea4`)

Exercise `x.powersofz.continuum` (chapter line 2378): `1` and the real and imaginary parts of `(x + iy)^k`, `k ≥ 1`,
form a basis for the space of harmonic polynomials in `ℝ²`. The proof is the book's (`chapter-solutions.tex`,
lines 574-591; the lines cited below are lines of that file).

* `rePow k`, `imPow k`: the polynomials `Re (x + iy)^k`, `Im (x + iy)^k` of `ℝ[x, y]` (`eval_rePow_imPow`), defined by
  `(x + iy)^{k+1} = (x + iy)^k (x + iy)`; they are homogeneous of degree `k` (`isHomogeneous_rePow_imPow`).
* Lines 575-576 (homogeneous parts of a harmonic polynomial are harmonic): `ExPoly.mvLaplacian_homogeneousComponent`.
* Lines 577-581 (the polar form `p(r cos θ, r sin θ) = r^k q(θ)`): `ExPoly.eval_mul_of_isHomogeneous`, `exists_polar`.
* Lines 582-586 (`q'' + k²q = 0` "by the polar-coordinate formula for the Laplacian"): `polar_laplacian` (FILL: the
  formula `Δf = ∂_r²F + r⁻¹∂_rF + r⁻²∂_θ²F` for `F(r, θ) = f(r cos θ, r sin θ)`, `r ≠ 0`, which the solution cites;
  by the chain rule `hasDerivAt_eval_curve` along rays and circles), applied to `F = r^k q(θ)` for every `r > 0` in
  `polar_laplacian_homogeneous` (`Δp(r cos θ, r sin θ) = r^{k-2}(q'' + k²q)`), hence `circle_ode`.
* Lines 587-589 (`q` is a linear combination of `cos(kθ)` and `sin(kθ)`, which correspond to `Re (x + iy)^k` and
  `Im (x + iy)^k`): `ode_zero`, `eq_cos_sin_of_ode` (FILL: uniqueness for `q'' + k²q = 0`, by the conserved quantity
  `q'² + k²q²`), `eval_circle`, `eq_smul_rePow_add_smul_imPow`; the case `k = 0` is in `harmonic_mem_span`.
* Lines 589-590 ("homogeneous polynomials of different degrees are linearly independent"):
  `linearIndependent_reImFamily`. FILL: `Re (x + iy)^k` and `Im (x + iy)^k` are independent for `k ≥ 1`, by their
  values at `(1, 0)` and the values of their `y`-derivatives at `(1, 0)` (`eval_one_zero`), that is `q(0)` and
  `q'(0)` of `q(θ) = p(cos θ, sin θ)`.
* Lines 724-726 (`x.harmonic-polynomial-decomposition` (d): independence by the coefficients of `x^m` and of
  `x^{m-1}y`): `coeff_x_pow`, `coeff_x_pow_mul_y`, `linearIndependent_pair`.
* FILL (the polynomials are harmonic; stated at lines 721-723, "as the real and imaginary parts of a holomorphic
  function"): `mvLaplacian_rePow`, `mvLaplacian_imPow`, from the library's `Planar.laplacian_re_eq_zero`.
-/

open MvPolynomial Topology

namespace LaplacianGrowth.Continuum.PlanarPoly

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### The polynomials `Re (x + iy)^k` and `Im (x + iy)^k` -/

/-- The pair `(Re (x + iy)^k, Im (x + iy)^k)` of polynomials in `ℝ[x, y]` (`x` is the variable `0`, `y` the variable
`1`), by `(x + iy)^{k+1} = (x + iy)^k (x + iy)`. -/
noncomputable def reImPow : ℕ → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ
  | 0 => (1, 0)
  | k + 1 => (X 0 * (reImPow k).1 - X 1 * (reImPow k).2, X 0 * (reImPow k).2 + X 1 * (reImPow k).1)

/-- The polynomial `Re (x + iy)^k`. -/
noncomputable def rePow (k : ℕ) : MvPolynomial (Fin 2) ℝ := (reImPow k).1

/-- The polynomial `Im (x + iy)^k`. -/
noncomputable def imPow (k : ℕ) : MvPolynomial (Fin 2) ℝ := (reImPow k).2

theorem rePow_zero : rePow 0 = 1 := rfl

theorem imPow_zero : imPow 0 = 0 := rfl

theorem rePow_succ (k : ℕ) : rePow (k + 1) = X 0 * rePow k - X 1 * imPow k := rfl

theorem imPow_succ (k : ℕ) : imPow (k + 1) = X 0 * imPow k + X 1 * rePow k := rfl

/-- The values of `rePow k` and `imPow k` are the real and imaginary parts of `(x + iy)^k`. -/
theorem eval_rePow_imPow (k : ℕ) (x y : ℝ) :
    eval ![x, y] (rePow k) = (((x : ℂ) + (y : ℂ) * Complex.I) ^ k).re ∧
      eval ![x, y] (imPow k) = (((x : ℂ) + (y : ℂ) * Complex.I) ^ k).im := by
  have e0 : eval ![x, y] (X 0 : MvPolynomial (Fin 2) ℝ) = x := by simp
  have e1 : eval ![x, y] (X 1 : MvPolynomial (Fin 2) ℝ) = y := by simp
  have hz1 : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have hz2 : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  induction k with
  | zero => simp [rePow_zero, imPow_zero]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · rw [rePow_succ, pow_succ, Complex.mul_re, ← h1, ← h2, hz1, hz2, map_sub, map_mul, map_mul, e0, e1]
      ring
    · rw [imPow_succ, pow_succ, Complex.mul_im, ← h1, ← h2, hz1, hz2, map_add, map_mul, map_mul, e0, e1]
      ring

/-- `Re (x + iy)^k` and `Im (x + iy)^k` are homogeneous of degree `k`. -/
theorem isHomogeneous_rePow_imPow (k : ℕ) : (rePow k).IsHomogeneous k ∧ (imPow k).IsHomogeneous k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [rePow_zero]; exact isHomogeneous_one (Fin 2) ℝ
    · rw [imPow_zero]; exact isHomogeneous_zero (Fin 2) ℝ 0
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hX : ∀ (i : Fin 2) {q : MvPolynomial (Fin 2) ℝ}, q.IsHomogeneous k → (X i * q).IsHomogeneous (k + 1) := by
      intro i q hq
      have h := (isHomogeneous_X ℝ i).mul hq
      rwa [add_comm] at h
    rw [rePow_succ, imPow_succ]
    exact ⟨(hX 0 h1).sub (hX 1 h2), (hX 0 h2).add (hX 1 h1)⟩

/-- The values at `(1, 0)` of `Re (x + iy)^k`, `Im (x + iy)^k` and of their `y`-derivatives: `1`, `0`, `0`, `k`
(used in `linearIndependent_reImFamily`). -/
theorem eval_one_zero (k : ℕ) :
    eval ![(1 : ℝ), 0] (rePow k) = 1 ∧ eval ![(1 : ℝ), 0] (imPow k) = 0 ∧
      eval ![(1 : ℝ), 0] (pderiv 1 (rePow k)) = 0 ∧ eval ![(1 : ℝ), 0] (pderiv 1 (imPow k)) = k := by
  have e0 : eval ![(1 : ℝ), 0] (X 0 : MvPolynomial (Fin 2) ℝ) = 1 := by simp
  have e1 : eval ![(1 : ℝ), 0] (X 1 : MvPolynomial (Fin 2) ℝ) = 0 := by simp
  have d0 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℝ) = 0 := pderiv_X_of_ne (by decide)
  have d1 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℝ) = 1 := pderiv_X_self 1
  induction k with
  | zero => simp [rePow_zero, imPow_zero]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rePow_succ, map_sub, map_mul, map_mul, e0, e1, h1]
      ring
    · rw [imPow_succ, map_add, map_mul, map_mul, e0, e1, h2]
      ring
    · rw [rePow_succ, map_sub, Derivation.leibniz, Derivation.leibniz, d0, d1]
      simp only [smul_eq_mul, map_sub, map_add, map_mul, e0, e1, h2, h3, map_zero, map_one]
      ring
    · rw [imPow_succ, map_add, Derivation.leibniz, Derivation.leibniz, d0, d1]
      simp only [smul_eq_mul, map_add, map_mul, e0, e1, h1, h4, map_zero, map_one, Nat.cast_add, Nat.cast_one]
      ring

/-! ### The polynomials are harmonic -/

/-- The function of a polynomial of `ℝ[x, y]` in the coordinates of `ℂ = ℝ²`. -/
theorem polyEval_planarEquiv (p : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    polyEval 2 p (Planar.planarEquiv z) = eval ![z.re, z.im] p := by
  rfl

/-- FILL (lines 721-723: "harmonic, as the real and imaginary parts of a holomorphic function"): a polynomial of
`ℝ[x, y]` whose function is the real part of an entire function is harmonic, by the library's
`Planar.laplacian_re_eq_zero` (lines 379-389 of the chapter) in the coordinates `Planar.planarEquiv`, and
`euclLaplacian_polyEval`. -/
theorem mvLaplacian_eq_zero_of_eq_re {p : MvPolynomial (Fin 2) ℝ} {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    (h : ∀ z : ℂ, eval ![z.re, z.im] p = (φ z).re) : mvLaplacian 2 p = 0 := by
  refine ExPoly.eq_zero_of_polyEval_eq_zero fun x => ?_
  rw [← euclLaplacian_polyEval]
  have hfun : polyEval 2 p = (fun w : ℂ => (φ w).re) ∘ Planar.planarEquiv.symm := by
    funext y
    have hy : y = Planar.planarEquiv (Planar.planarEquiv.symm y) :=
      (LinearIsometryEquiv.apply_symm_apply _ _).symm
    conv_lhs => rw [hy]
    rw [polyEval_planarEquiv, h]
    rfl
  have hx : x = Planar.planarEquiv (Planar.planarEquiv.symm x) :=
    (LinearIsometryEquiv.apply_symm_apply _ _).symm
  rw [hfun, hx, Planar.euclLaplacian_comp_planarEquiv_symm]
  exact Planar.laplacian_re_eq_zero (φ := φ) isOpen_univ hφ.differentiableOn (Set.mem_univ _)

/-- `Re (x + iy)^k` is harmonic. -/
theorem mvLaplacian_rePow (k : ℕ) : mvLaplacian 2 (rePow k) = 0 :=
  mvLaplacian_eq_zero_of_eq_re (φ := fun w => w ^ k) (differentiable_pow k) fun z => by
    rw [(eval_rePow_imPow k z.re z.im).1, Complex.re_add_im]

/-- `Im (x + iy)^k` is harmonic (`Im w = Re(-i w)`). -/
theorem mvLaplacian_imPow (k : ℕ) : mvLaplacian 2 (imPow k) = 0 :=
  mvLaplacian_eq_zero_of_eq_re (φ := fun w => -Complex.I * w ^ k) ((differentiable_pow k).const_mul _) fun z => by
    rw [(eval_rePow_imPow k z.re z.im).2, Complex.re_add_im]
    simp

/-! ### The unit circle: `cos(kθ)` and `sin(kθ)` -/

theorem circle_pow (k : ℕ) (θ : ℝ) :
    ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ k = Complex.exp (((θ * k : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `cos(kθ)` and `sin(kθ)` "correspond to `Re (x + iy)^k` and `Im (x + iy)^k`" (lines 588-589). -/
theorem eval_circle (k : ℕ) (θ : ℝ) :
    eval ![Real.cos θ, Real.sin θ] (rePow k) = Real.cos (θ * k) ∧
      eval ![Real.cos θ, Real.sin θ] (imPow k) = Real.sin (θ * k) := by
  rw [(eval_rePow_imPow k _ _).1, (eval_rePow_imPow k _ _).2, circle_pow, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- Polar coordinates (line 579): every point of `ℝ²` is `(ρ cos θ, ρ sin θ)`. -/
theorem exists_polar (x y : ℝ) : ∃ ρ θ : ℝ, x = ρ * Real.cos θ ∧ y = ρ * Real.sin θ := by
  by_cases hz : (⟨x, y⟩ : ℂ) = 0
  · refine ⟨0, 0, ?_, ?_⟩
    · have h := congrArg Complex.re hz
      simpa using h
    · have h := congrArg Complex.im hz
      simpa using h
  · have hn : ‖(⟨x, y⟩ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 hz
    refine ⟨‖(⟨x, y⟩ : ℂ)‖, Complex.arg ⟨x, y⟩, ?_, ?_⟩
    · rw [Complex.cos_arg hz]
      show x = ‖(⟨x, y⟩ : ℂ)‖ * (x / ‖(⟨x, y⟩ : ℂ)‖)
      field_simp
    · rw [Complex.sin_arg]
      show y = ‖(⟨x, y⟩ : ℂ)‖ * (y / ‖(⟨x, y⟩ : ℂ)‖)
      field_simp

/-! ### The polar-coordinate formula for the Laplacian: `q'' + k² q = 0` -/

/-- The chain rule for a polynomial of `ℝ[x, y]` along a curve `s ↦ (a(s), b(s))` (FILL for lines 582-586). -/
theorem hasDerivAt_eval_curve (p : MvPolynomial (Fin 2) ℝ) {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => eval ![a s, b s] p)
      (a' * eval ![a t, b t] (pderiv 0 p) + b' * eval ![a t, b t] (pderiv 1 p)) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C, pderiv_C, map_zero, mul_zero, add_zero]
    exact hasDerivAt_const t c
  | add p q hp hq =>
    simp only [map_add]
    exact (hp.add hq).congr_deriv (by ring)
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => (![a s, b s] : Fin 2 → ℝ) j) ((![a', b'] : Fin 2 → ℝ) j) t := by
      fin_cases j
      · simpa using ha
      · simpa using hb
    have hmul := hp.mul hj
    have e : (fun s => eval ![a s, b s] (p * X j)) =
        fun s => eval ![a s, b s] p * (![a s, b s] : Fin 2 → ℝ) j := by
      funext s
      simp
    rw [e]
    refine hmul.congr_deriv ?_
    have d0 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℝ) = 0 := pderiv_X_of_ne (by decide)
    have d1 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℝ) = 0 := pderiv_X_of_ne (by decide)
    fin_cases j
    · simp [Derivation.leibniz, d0]
      ring
    · simp [Derivation.leibniz, d1]
      ring

/-- `q'(θ)` for `q(θ) = p(cos θ, sin θ)`: `q' = -sin θ ∂ₓp + cos θ ∂ᵧp` (lines 577-586). -/
theorem hasDerivAt_circle (p : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    HasDerivAt (fun s => eval ![Real.cos s, Real.sin s] p)
      (-Real.sin θ * eval ![Real.cos θ, Real.sin θ] (pderiv 0 p) +
        Real.cos θ * eval ![Real.cos θ, Real.sin θ] (pderiv 1 p)) θ :=
  hasDerivAt_eval_curve p (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ)

/-- The derivative of `q(θ) = p(cos θ, sin θ)` as a function: `q' = -sin θ ∂ₓp + cos θ ∂ᵧp`. -/
theorem deriv_circle (p : MvPolynomial (Fin 2) ℝ) :
    deriv (fun s => eval ![Real.cos s, Real.sin s] p) = fun θ =>
      -Real.sin θ * eval ![Real.cos θ, Real.sin θ] (pderiv 0 p) +
        Real.cos θ * eval ![Real.cos θ, Real.sin θ] (pderiv 1 p) :=
  funext fun θ => (hasDerivAt_circle p θ).deriv

/-- `q'` is differentiable, for `q(θ) = p(cos θ, sin θ)`. -/
theorem differentiable_deriv_circle (p : MvPolynomial (Fin 2) ℝ) :
    Differentiable ℝ (deriv fun s => eval ![Real.cos s, Real.sin s] p) := by
  rw [deriv_circle]
  intro θ
  have h : HasDerivAt
      (fun s => -Real.sin s * eval ![Real.cos s, Real.sin s] (pderiv 0 p) +
        Real.cos s * eval ![Real.cos s, Real.sin s] (pderiv 1 p))
      ((-Real.cos θ * eval ![Real.cos θ, Real.sin θ] (pderiv 0 p) +
          -Real.sin θ * (-Real.sin θ * eval ![Real.cos θ, Real.sin θ] (pderiv 0 (pderiv 0 p)) +
            Real.cos θ * eval ![Real.cos θ, Real.sin θ] (pderiv 1 (pderiv 0 p)))) +
        (-Real.sin θ * eval ![Real.cos θ, Real.sin θ] (pderiv 1 p) +
          Real.cos θ * (-Real.sin θ * eval ![Real.cos θ, Real.sin θ] (pderiv 0 (pderiv 1 p)) +
            Real.cos θ * eval ![Real.cos θ, Real.sin θ] (pderiv 1 (pderiv 1 p))))) θ :=
    (((Real.hasDerivAt_sin θ).neg).mul (hasDerivAt_circle (pderiv 0 p) θ)).add
      ((Real.hasDerivAt_cos θ).mul (hasDerivAt_circle (pderiv 1 p) θ))
  exact h.differentiableAt

/-- The radial derivative of `F(r, θ) = f(r cos θ, r sin θ)`: `∂_r F = cos θ ∂ₓf + sin θ ∂ᵧf`. -/
theorem deriv_radial (f : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    deriv (fun t => eval ![t * Real.cos θ, t * Real.sin θ] f) = fun t =>
      Real.cos θ * eval ![t * Real.cos θ, t * Real.sin θ] (pderiv 0 f) +
        Real.sin θ * eval ![t * Real.cos θ, t * Real.sin θ] (pderiv 1 f) :=
  funext fun _ =>
    (hasDerivAt_eval_curve f (hasDerivAt_mul_const (Real.cos θ)) (hasDerivAt_mul_const (Real.sin θ))).deriv

/-- The angular derivative of `F(r, θ) = f(r cos θ, r sin θ)`: `∂_θ F = -r sin θ ∂ₓf + r cos θ ∂ᵧf`. -/
theorem deriv_angular (f : MvPolynomial (Fin 2) ℝ) (r : ℝ) :
    deriv (fun φ => eval ![r * Real.cos φ, r * Real.sin φ] f) = fun φ =>
      r * -Real.sin φ * eval ![r * Real.cos φ, r * Real.sin φ] (pderiv 0 f) +
        r * Real.cos φ * eval ![r * Real.cos φ, r * Real.sin φ] (pderiv 1 f) :=
  funext fun φ =>
    (hasDerivAt_eval_curve f ((Real.hasDerivAt_cos φ).const_mul r) ((Real.hasDerivAt_sin φ).const_mul r)).deriv

/-- FILL (lines 582-583, "the polar-coordinate formula for the Laplacian", cited and not proved there): for a
polynomial `f` of `ℝ[x, y]`, `F(r, θ) = f(r cos θ, r sin θ)` and `r ≠ 0`,
`∂_r² F + r⁻¹ ∂_r F + r⁻² ∂_θ² F = (Δf)(r cos θ, r sin θ)`, by the chain rule along the rays and the circles
(`deriv_radial`, `deriv_angular`, `hasDerivAt_eval_curve`) and `cos² θ + sin² θ = 1`. -/
theorem polar_laplacian (f : MvPolynomial (Fin 2) ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    deriv (deriv fun t => eval ![t * Real.cos θ, t * Real.sin θ] f) r +
        r⁻¹ * deriv (fun t => eval ![t * Real.cos θ, t * Real.sin θ] f) r +
        (r ^ 2)⁻¹ * deriv (deriv fun φ => eval ![r * Real.cos φ, r * Real.sin φ] f) θ =
      eval ![r * Real.cos θ, r * Real.sin θ] (mvLaplacian 2 f) := by
  have hrad : HasDerivAt
      (fun t => Real.cos θ * eval ![t * Real.cos θ, t * Real.sin θ] (pderiv 0 f) +
        Real.sin θ * eval ![t * Real.cos θ, t * Real.sin θ] (pderiv 1 f))
      (Real.cos θ * (Real.cos θ * eval ![r * Real.cos θ, r * Real.sin θ] (pderiv 0 (pderiv 0 f)) +
          Real.sin θ * eval ![r * Real.cos θ, r * Real.sin θ] (pderiv 1 (pderiv 0 f))) +
        Real.sin θ * (Real.cos θ * eval ![r * Real.cos θ, r * Real.sin θ] (pderiv 0 (pderiv 1 f)) +
          Real.sin θ * eval ![r * Real.cos θ, r * Real.sin θ] (pderiv 1 (pderiv 1 f)))) r :=
    ((hasDerivAt_eval_curve (pderiv 0 f) (hasDerivAt_mul_const (Real.cos θ))
        (hasDerivAt_mul_const (Real.sin θ))).const_mul (Real.cos θ)).add
      ((hasDerivAt_eval_curve (pderiv 1 f) (hasDerivAt_mul_const (Real.cos θ))
        (hasDerivAt_mul_const (Real.sin θ))).const_mul (Real.sin θ))
  have hang : HasDerivAt
      (fun φ => r * -Real.sin φ * eval ![r * Real.cos φ, r * Real.sin φ] (pderiv 0 f) +
        r * Real.cos φ * eval ![r * Real.cos φ, r * Real.sin φ] (pderiv 1 f))
      ((r * -Real.cos θ * eval ![r * Real.cos θ, r * Real.sin θ] (pderiv 0 f) +
          r * -Real.sin θ * (r * -Real.sin θ * eval ![r * Real.cos θ, r * Real.sin θ] (pderiv 0 (pderiv 0 f)) +
            r * Real.cos θ * eval ![r * Real.cos θ, r * Real.sin θ] (pderiv 1 (pderiv 0 f)))) +
        (r * -Real.sin θ * eval ![r * Real.cos θ, r * Real.sin θ] (pderiv 1 f) +
          r * Real.cos θ * (r * -Real.sin θ * eval ![r * Real.cos θ, r * Real.sin θ] (pderiv 0 (pderiv 1 f)) +
            r * Real.cos θ * eval ![r * Real.cos θ, r * Real.sin θ] (pderiv 1 (pderiv 1 f))))) θ :=
    ((((Real.hasDerivAt_sin θ).neg).const_mul r).mul
        (hasDerivAt_eval_curve (pderiv 0 f) ((Real.hasDerivAt_cos θ).const_mul r)
          ((Real.hasDerivAt_sin θ).const_mul r))).add
      (((Real.hasDerivAt_cos θ).const_mul r).mul
        (hasDerivAt_eval_curve (pderiv 1 f) ((Real.hasDerivAt_cos θ).const_mul r)
          ((Real.hasDerivAt_sin θ).const_mul r)))
  rw [deriv_radial, deriv_angular, hrad.deriv, hang.deriv, mvLaplacian, Fin.sum_univ_two, map_add, ← inv_pow]
  have hr1 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr
  set c := Real.cos θ
  set s := Real.sin θ
  set X := eval ![r * c, r * s] (pderiv 0 f)
  set Y := eval ![r * c, r * s] (pderiv 1 f)
  set Xx := eval ![r * c, r * s] (pderiv 0 (pderiv 0 f))
  set Xy := eval ![r * c, r * s] (pderiv 1 (pderiv 0 f))
  set Yx := eval ![r * c, r * s] (pderiv 0 (pderiv 1 f))
  set Yy := eval ![r * c, r * s] (pderiv 1 (pderiv 1 f))
  linear_combination (-(r⁻¹ * c * X) - r⁻¹ * s * Y +
      (r⁻¹ * r + 1) * (s ^ 2 * Xx - s * c * Xy - c * s * Yx + c ^ 2 * Yy)) * hr1 +
    (Xx + Yy) * Real.sin_sq_add_cos_sq θ

/-- Lines 577-586: for `p` homogeneous of degree `k ≥ 1`, `q(θ) = p(cos θ, sin θ)` and every `r > 0`, the polar form
`p(r cos θ, r sin θ) = r^k q(θ)` (line 579, `ExPoly.eval_mul_of_isHomogeneous`) in the polar-coordinate formula for
the Laplacian (`polar_laplacian`) gives `(Δp)(r cos θ, r sin θ) = r^{k-2} (q''(θ) + k² q(θ))`. -/
theorem polar_laplacian_homogeneous {p : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hk : 1 ≤ k) (hp : p.IsHomogeneous k)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    eval ![r * Real.cos θ, r * Real.sin θ] (mvLaplacian 2 p) =
      r ^ k / r ^ 2 * (deriv (deriv fun s => eval ![Real.cos s, Real.sin s] p) θ +
        (k : ℝ) ^ 2 * eval ![Real.cos θ, Real.sin θ] p) := by
  have hpol : ∀ t φ : ℝ, eval ![t * Real.cos φ, t * Real.sin φ] p = t ^ k * eval ![Real.cos φ, Real.sin φ] p := by
    intro t φ
    have hv : (![t * Real.cos φ, t * Real.sin φ] : Fin 2 → ℝ) = fun i => t * (![Real.cos φ, Real.sin φ] : Fin 2 → ℝ) i := by
      funext i
      fin_cases i <;> rfl
    rw [hv, ExPoly.eval_mul_of_isHomogeneous hp]
  rw [← polar_laplacian p hr.ne' θ]
  have hrad : (fun t => eval ![t * Real.cos θ, t * Real.sin θ] p) =
      fun t => t ^ k * eval ![Real.cos θ, Real.sin θ] p := by
    funext t
    exact hpol t θ
  have hang : (fun φ => eval ![r * Real.cos φ, r * Real.sin φ] p) =
      fun φ => r ^ k * eval ![Real.cos φ, Real.sin φ] p := by
    funext φ
    exact hpol r φ
  have d1 : deriv (fun t => t ^ k * eval ![Real.cos θ, Real.sin θ] p) =
      fun t => (k : ℝ) * t ^ (k - 1) * eval ![Real.cos θ, Real.sin θ] p :=
    funext fun t => ((hasDerivAt_pow k t).mul_const _).deriv
  have d2 : deriv (fun t => (k : ℝ) * t ^ (k - 1) * eval ![Real.cos θ, Real.sin θ] p) r =
      (k : ℝ) * (((k - 1 : ℕ) : ℝ) * r ^ (k - 1 - 1)) * eval ![Real.cos θ, Real.sin θ] p :=
    (((hasDerivAt_pow (k - 1) r).const_mul (k : ℝ)).mul_const _).deriv
  have d3 : deriv (fun φ => r ^ k * eval ![Real.cos φ, Real.sin φ] p) =
      fun φ => r ^ k * deriv (fun s => eval ![Real.cos s, Real.sin s] p) φ :=
    funext fun φ => (((hasDerivAt_circle p φ).differentiableAt.hasDerivAt).const_mul _).deriv
  have d4 : deriv (fun φ => r ^ k * deriv (fun s => eval ![Real.cos s, Real.sin s] p) φ) θ =
      r ^ k * deriv (deriv fun s => eval ![Real.cos s, Real.sin s] p) θ :=
    (((differentiable_deriv_circle p θ).hasDerivAt).const_mul _).deriv
  rw [hrad, hang, d1, d2, d3, d4]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hr0 : r ≠ 0 := hr.ne'
  rcases n with _ | m
  · simp only [zero_add, Nat.sub_self, Nat.zero_sub, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one]
    field_simp
    ring
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Lines 582-586: for `p` homogeneous of degree `k ≥ 1` and harmonic, `q(θ) = p(cos θ, sin θ)` satisfies
`q'' + k² q = 0`: by `polar_laplacian_homogeneous`, `r^{k-2} (q'' + k² q) = Δp = 0` for every `r > 0`. -/
theorem circle_ode {p : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hk : 1 ≤ k) (hp : p.IsHomogeneous k)
    (hΔ : mvLaplacian 2 p = 0) (θ : ℝ) :
    deriv (deriv fun s => eval ![Real.cos s, Real.sin s] p) θ + (k : ℝ) ^ 2 * eval ![Real.cos θ, Real.sin θ] p = 0 := by
  have h : ∀ r : ℝ, 0 < r → r ^ k / r ^ 2 * (deriv (deriv fun s => eval ![Real.cos s, Real.sin s] p) θ +
      (k : ℝ) ^ 2 * eval ![Real.cos θ, Real.sin θ] p) = 0 := fun r hr => by
    rw [← polar_laplacian_homogeneous hk hp hr θ, hΔ, map_zero]
  exact (mul_eq_zero.1 (h 1 one_pos)).resolve_left (by norm_num)

/-- `q'' = -k² q` as a derivative of `q'`, for the `q` of `circle_ode`. -/
theorem hasDerivAt_deriv_circle {p : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hk : 1 ≤ k) (hp : p.IsHomogeneous k)
    (hΔ : mvLaplacian 2 p = 0) (θ : ℝ) :
    HasDerivAt (deriv fun s => eval ![Real.cos s, Real.sin s] p)
      (-((k : ℝ) ^ 2) * eval ![Real.cos θ, Real.sin θ] p) θ := by
  have h := (differentiable_deriv_circle p θ).hasDerivAt
  rwa [show deriv (deriv fun s => eval ![Real.cos s, Real.sin s] p) θ =
    -((k : ℝ) ^ 2) * eval ![Real.cos θ, Real.sin θ] p by linarith [circle_ode hk hp hΔ θ]] at h

/-! ### Uniqueness for `q'' + k² q = 0` -/

/-- FILL (lines 587-588): a solution of `w'' + k² w = 0` with `w(0) = w'(0) = 0` vanishes, since `w'² + k² w²` is
constant. -/
theorem ode_zero {w w1 : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0) (hw : ∀ θ, HasDerivAt w (w1 θ) θ)
    (hw1 : ∀ θ, HasDerivAt w1 (-(k ^ 2) * w θ) θ) (h0 : w 0 = 0) (h10 : w1 0 = 0) (θ : ℝ) : w θ = 0 := by
  have hE : ∀ θ, HasDerivAt (fun s => w1 s * w1 s + k ^ 2 * (w s * w s)) 0 θ := fun θ =>
    (((hw1 θ).mul (hw1 θ)).add (((hw θ).mul (hw θ)).const_mul (k ^ 2))).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun θ => (hE θ).differentiableAt) (fun θ => (hE θ).deriv)
  have h : w1 θ * w1 θ + k ^ 2 * (w θ * w θ) = w1 0 * w1 0 + k ^ 2 * (w 0 * w 0) := hconst θ 0
  simp only [h0, h10, mul_zero, add_zero] at h
  have hk2 : 0 < k ^ 2 := by positivity
  have h3 : k ^ 2 * (w θ * w θ) ≤ 0 := by linarith [mul_self_nonneg (w1 θ)]
  have h4 : w θ * w θ ≤ 0 := by
    by_contra hcon
    have := mul_pos hk2 (not_le.1 hcon)
    linarith
  exact mul_self_eq_zero.1 (le_antisymm h4 (mul_self_nonneg _))

/-- Lines 587-588: for `k ≠ 0`, a solution of `q'' + k² q = 0` "is a linear combination of `cos(kθ)` and
`sin(kθ)`": `q(θ) = q(0) cos(kθ) + (q'(0)/k) sin(kθ)`. -/
theorem eq_cos_sin_of_ode {q q1 : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0) (h1 : ∀ θ, HasDerivAt q (q1 θ) θ)
    (h2 : ∀ θ, HasDerivAt q1 (-(k ^ 2) * q θ) θ) (θ : ℝ) :
    q θ = q 0 * Real.cos (θ * k) + q1 0 / k * Real.sin (θ * k) := by
  have hcos : ∀ θ : ℝ, HasDerivAt (fun s : ℝ => Real.cos (s * k)) (-Real.sin (θ * k) * k) θ := fun θ =>
    (hasDerivAt_mul_const k).cos
  have hsin : ∀ θ : ℝ, HasDerivAt (fun s : ℝ => Real.sin (s * k)) (Real.cos (θ * k) * k) θ := fun θ =>
    (hasDerivAt_mul_const k).sin
  have hw : ∀ θ, HasDerivAt (fun s => q s - (q 0 * Real.cos (s * k) + q1 0 / k * Real.sin (s * k)))
      (q1 θ - (q 0 * (-Real.sin (θ * k) * k) + q1 0 / k * (Real.cos (θ * k) * k))) θ := fun θ =>
    (h1 θ).sub (((hcos θ).const_mul (q 0)).add ((hsin θ).const_mul (q1 0 / k)))
  have hw1 : ∀ θ, HasDerivAt
      (fun s => q1 s - (q 0 * (-Real.sin (s * k) * k) + q1 0 / k * (Real.cos (s * k) * k)))
      (-(k ^ 2) * (q θ - (q 0 * Real.cos (θ * k) + q1 0 / k * Real.sin (θ * k)))) θ := fun θ =>
    ((h2 θ).sub (((((hsin θ).neg).mul_const k).const_mul (q 0)).add
      (((hcos θ).mul_const k).const_mul (q1 0 / k)))).congr_deriv (by ring)
  have hdiv : q1 0 / k * k = q1 0 := div_mul_cancel₀ _ hk
  have h0 : q 0 - (q 0 * Real.cos (0 * k) + q1 0 / k * Real.sin (0 * k)) = 0 := by simp
  have h10 : q1 0 - (q 0 * (-Real.sin (0 * k) * k) + q1 0 / k * (Real.cos (0 * k) * k)) = 0 := by
    simp [hdiv]
  have hθ : q θ - (q 0 * Real.cos (θ * k) + q1 0 / k * Real.sin (θ * k)) = 0 :=
    ode_zero hk hw hw1 h0 h10 θ
  linarith

/-! ### Homogeneous harmonic polynomials of degree `k ≥ 1` -/

/-- Lines 577-589: a homogeneous harmonic polynomial `p` of degree `k ≥ 1` in `ℝ²` is a linear combination of
`Re (x + iy)^k` and `Im (x + iy)^k`: on the unit circle `q(θ) = p(cos θ, sin θ)` solves `q'' + k² q = 0`
(`circle_ode`, by the polar-coordinate formula for the Laplacian), so `q = a cos(kθ) + b sin(kθ)` (`eq_cos_sin_of_ode`), and `p - a Re (x + iy)^k -
b Im (x + iy)^k`, homogeneous of degree `k` and zero on the unit circle, is zero by the polar form (line 579). The
coefficients are `a = p(1, 0)` and `b = ∂ᵧp(1, 0)/k`. -/
theorem eq_smul_rePow_add_smul_imPow {p : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hk : 1 ≤ k) (hp : p.IsHomogeneous k)
    (hΔ : mvLaplacian 2 p = 0) :
    p = eval ![(1 : ℝ), 0] p • rePow k + (eval ![(1 : ℝ), 0] (pderiv 1 p) / k) • imPow k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hr : (p - (eval ![(1 : ℝ), 0] p • rePow k +
      (eval ![(1 : ℝ), 0] (pderiv 1 p) / k) • imPow k)).IsHomogeneous k :=
    (homogeneousSubmodule (Fin 2) ℝ k).sub_mem hp
      ((homogeneousSubmodule (Fin 2) ℝ k).add_mem
        ((homogeneousSubmodule (Fin 2) ℝ k).smul_mem _ (isHomogeneous_rePow_imPow k).1)
        ((homogeneousSubmodule (Fin 2) ℝ k).smul_mem _ (isHomogeneous_rePow_imPow k).2))
  have hzero : ∀ θ : ℝ, eval ![Real.cos θ, Real.sin θ] (p - (eval ![(1 : ℝ), 0] p • rePow k +
      (eval ![(1 : ℝ), 0] (pderiv 1 p) / k) • imPow k)) = 0 := by
    intro θ
    have hode := eq_cos_sin_of_ode hk0 (fun θ => (hasDerivAt_circle p θ).differentiableAt.hasDerivAt)
      (fun θ => hasDerivAt_deriv_circle hk hp hΔ θ) θ
    rw [deriv_circle] at hode
    simp only [Real.cos_zero, Real.sin_zero, neg_zero, zero_mul, one_mul, zero_add] at hode
    rw [map_sub, map_add, smul_eval, smul_eval, (eval_circle k θ).1, (eval_circle k θ).2, hode]
    ring
  have hall : ∀ v : Fin 2 → ℝ, eval v (p - (eval ![(1 : ℝ), 0] p • rePow k +
      (eval ![(1 : ℝ), 0] (pderiv 1 p) / k) • imPow k)) = 0 := by
    intro v
    obtain ⟨ρ, θ, h0, h1⟩ := exists_polar (v 0) (v 1)
    have hv : v = fun i => ρ * (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ) i := by
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    rw [hv, ExPoly.eval_mul_of_isHomogeneous hr, hzero, mul_zero]
  exact sub_eq_zero.1 (MvPolynomial.funext fun v => by rw [hall v, map_zero])

/-! ### The basis -/

/-- The family of `x.powersofz.continuum`: `Re (x + iy)^k` for `k ≥ 0` (with `Re (x + iy)^0 = 1`) and
`Im (x + iy)^{k+1}` for `k ≥ 0`. -/
noncomputable def reImFamily : ℕ ⊕ ℕ → MvPolynomial (Fin 2) ℝ := Sum.elim rePow fun k => imPow (k + 1)

/-- Every harmonic polynomial of `ℝ²` is in the span of the family (lines 575-589): its homogeneous parts are
harmonic; the part of degree `0` is a constant (line 587, "for `k = 0` the function `q` is constant"), and the part
of degree `k ≥ 1` is a combination of `Re (x + iy)^k` and `Im (x + iy)^k`. -/
theorem harmonic_mem_span {p : MvPolynomial (Fin 2) ℝ} (h : mvLaplacian 2 p = 0) :
    p ∈ Submodule.span ℝ (Set.range reImFamily) := by
  have hsum := sum_homogeneousComponent p
  rw [← hsum]
  refine Submodule.sum_mem _ fun n _ => ?_
  have hh := homogeneousComponent_isHomogeneous n p
  have hΔ := ExPoly.mvLaplacian_homogeneousComponent h n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hC : homogeneousComponent 0 p = coeff 0 p • rePow 0 := by
      rw [homogeneousComponent_zero, rePow_zero, smul_eq_C_mul, mul_one]
    rw [hC]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl 0, rfl⟩)
  · rw [eq_smul_rePow_add_smul_imPow hn hh hΔ]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl n, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (n - 1), ?_⟩))
    show imPow (n - 1 + 1) = imPow n
    rw [Nat.sub_add_cancel hn]

/-- The span of the family is the set of harmonic polynomials of `ℝ²`. -/
theorem span_reImFamily :
    (Submodule.span ℝ (Set.range reImFamily) : Set (MvPolynomial (Fin 2) ℝ)) = {p | mvLaplacian 2 p = 0} := by
  ext p
  refine ⟨fun hp => ?_, fun hp => harmonic_mem_span hp⟩
  have hle : Submodule.span ℝ (Set.range reImFamily) ≤ LinearMap.ker (mvLapLin 2) := by
    rw [Submodule.span_le]
    rintro _ ⟨i | i, rfl⟩
    · exact LinearMap.mem_ker.2 ((mvLapLin_apply _).trans (mvLaplacian_rePow i))
    · exact LinearMap.mem_ker.2 ((mvLapLin_apply _).trans (mvLaplacian_imPow (i + 1)))
  exact (mvLapLin_apply p).symm.trans (LinearMap.mem_ker.1 (hle hp))

/-- Lines 589-590: the family is linearly independent, since "homogeneous polynomials of different degrees are
linearly independent" (the homogeneous part of degree `n` of a vanishing combination is a vanishing combination of
`Re (x + iy)^n` and `Im (x + iy)^n`), and (FILL) the two polynomials of degree `n ≥ 1` are independent: the value at
`(1, 0)` of the combination is the scalar of `Re (x + iy)^n`, the value of its `y`-derivative at `(1, 0)` is `n` times
the scalar of `Im (x + iy)^n` (`eval_one_zero`). -/
theorem linearIndependent_reImFamily : LinearIndependent ℝ reImFamily := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  rcases i with n | m
  · -- the coefficient of `Re (x + iy)^n`: the value at `(1, 0)` of the part of degree `n`
    have h := congrArg (fun q => eval ![(1 : ℝ), 0] (homogeneousComponent n q)) hsum
    simp only [map_sum, map_smul, map_zero] at h
    simp only [smul_eval] at h
    have hz : ∀ j ∈ s, j ≠ Sum.inl n →
        g j * eval ![(1 : ℝ), 0] (homogeneousComponent n (reImFamily j)) = 0 := by
      rintro (k | k) _ hne
      · have hkn : n ≠ k := fun hnk => hne (by rw [hnk])
        rw [show reImFamily (Sum.inl k) = rePow k from rfl,
          homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_rePow_imPow k).1),
          if_neg hkn, map_zero, mul_zero]
      · rw [show reImFamily (Sum.inr k) = imPow (k + 1) from rfl,
          homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_rePow_imPow (k + 1)).2)]
        split_ifs with hnk
        · rw [(eval_one_zero (k + 1)).2.1, mul_zero]
        · rw [map_zero, mul_zero]
    rw [Finset.sum_eq_single_of_mem (Sum.inl n) hi hz, show reImFamily (Sum.inl n) = rePow n from rfl,
      homogeneousComponent_eq_self (isHomogeneous_rePow_imPow n).1, (eval_one_zero n).1, mul_one] at h
    exact h
  · -- the coefficient of `Im (x + iy)^{m+1}`: the `y`-derivative at `(1, 0)` of the part of degree `m + 1`
    have h := congrArg (fun q => eval ![(1 : ℝ), 0] (pderiv 1 (homogeneousComponent (m + 1) q))) hsum
    simp only [map_sum, map_smul, Derivation.map_smul, map_zero] at h
    simp only [smul_eval] at h
    have hz : ∀ j ∈ s, j ≠ Sum.inr m →
        g j * eval ![(1 : ℝ), 0] (pderiv 1 (homogeneousComponent (m + 1) (reImFamily j))) = 0 := by
      rintro (k | k) _ hne
      · rw [show reImFamily (Sum.inl k) = rePow k from rfl,
          homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_rePow_imPow k).1)]
        split_ifs with hmk
        · rw [(eval_one_zero k).2.2.1, mul_zero]
        · rw [map_zero, map_zero, mul_zero]
      · have hkm : m + 1 ≠ k + 1 := fun hmk => hne (by rw [Nat.succ_injective hmk])
        rw [show reImFamily (Sum.inr k) = imPow (k + 1) from rfl,
          homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_rePow_imPow (k + 1)).2),
          if_neg hkm, map_zero, map_zero, mul_zero]
    rw [Finset.sum_eq_single_of_mem (Sum.inr m) hi hz, show reImFamily (Sum.inr m) = imPow (m + 1) from rfl,
      homogeneousComponent_eq_self (isHomogeneous_rePow_imPow (m + 1)).2, (eval_one_zero (m + 1)).2.2.2] at h
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    exact (mul_eq_zero.1 h).resolve_right hm

/-! ### The coefficients of `x^m` and of `x^{m-1}y` (lines 724-726) -/

/-- Lines 724-725: the coefficient of `x^k` (the monomial `Finsupp.single 0 k`) is `1` in `Re (x + iy)^k` and `0` in
`Im (x + iy)^k`, along the recursion `(x + iy)^{k+1} = (x + iy)^k (x + iy)`. -/
theorem coeff_x_pow (k : ℕ) :
    coeff (Finsupp.single 0 k) (rePow k) = 1 ∧ coeff (Finsupp.single 0 k) (imPow k) = 0 := by
  induction k with
  | zero => simp [rePow_zero, imPow_zero]
  | succ k ih =>
    have hs : Finsupp.single (0 : Fin 2) (k + 1) = Finsupp.single 0 1 + Finsupp.single 0 k := by
      rw [← Finsupp.single_add, add_comm]
    have h1 : ∀ q : MvPolynomial (Fin 2) ℝ, coeff (Finsupp.single 0 (k + 1)) (X 1 * q) = 0 := by
      intro q
      rw [coeff_X_mul']
      simp
    rw [rePow_succ, imPow_succ, coeff_sub, coeff_add, h1, h1, hs, coeff_X_mul, coeff_X_mul, ih.1, ih.2]
    simp

/-- Lines 725-726: the coefficient of `x^k y` (the monomial `Finsupp.single 0 k + Finsupp.single 1 1`) is `0` in
`Re (x + iy)^{k+1}` and `k + 1` in `Im (x + iy)^{k+1}`, along the same recursion. -/
theorem coeff_x_pow_mul_y (k : ℕ) :
    coeff (Finsupp.single 0 k + Finsupp.single 1 1) (rePow (k + 1)) = 0 ∧
      coeff (Finsupp.single 0 k + Finsupp.single 1 1) (imPow (k + 1)) = k + 1 := by
  have hX1 : ∀ (n : ℕ) (q : MvPolynomial (Fin 2) ℝ),
      coeff (Finsupp.single 0 n + Finsupp.single 1 1) (X 1 * q) = coeff (Finsupp.single 0 n) q := by
    intro n q
    rw [add_comm, coeff_X_mul]
  induction k with
  | zero =>
    rw [rePow_succ, imPow_succ, coeff_sub, coeff_add, hX1, hX1, rePow_zero, imPow_zero]
    simp [coeff_X, Finsupp.single_eq_single_iff]
  | succ k ih =>
    have hs : Finsupp.single (0 : Fin 2) (k + 1) + Finsupp.single 1 1 =
        Finsupp.single 0 1 + (Finsupp.single 0 k + Finsupp.single 1 1) := by
      rw [← add_assoc, ← Finsupp.single_add, add_comm 1 k]
    rw [rePow_succ (k + 1), imPow_succ (k + 1), coeff_sub, coeff_add, hX1, hX1, hs, coeff_X_mul, coeff_X_mul,
      ih.1, ih.2, (coeff_x_pow (k + 1)).1, (coeff_x_pow (k + 1)).2]
    refine ⟨by ring, ?_⟩
    push_cast
    ring

/-- Lines 724-726: for `m ≥ 1`, `Re (x + iy)^m` and `Im (x + iy)^m` are linearly independent, "since the coefficient
of `x^m` is `1` in the first and `0` in the second, and the coefficient of `x^{m-1}y` is `0` in the first and `m` in
the second" (`coeff_x_pow`, `coeff_x_pow_mul_y`): the two coefficients of `a Re (x + iy)^m + b Im (x + iy)^m = 0` are
`a` and `m b`. -/
theorem linearIndependent_pair {m : ℕ} (hm : 1 ≤ m) : LinearIndependent ℝ ![rePow m, imPow m] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h1 := congrArg (coeff (Finsupp.single 0 (k + 1))) h
  have h2 := congrArg (coeff (Finsupp.single 0 k + Finsupp.single 1 1)) h
  simp only [coeff_add, coeff_smul, coeff_zero, (coeff_x_pow (k + 1)).1, (coeff_x_pow (k + 1)).2,
    (coeff_x_pow_mul_y k).1, (coeff_x_pow_mul_y k).2, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  exact ⟨h1, (mul_eq_zero.1 h2).resolve_right hk⟩

end LaplacianGrowth.Continuum.PlanarPoly
