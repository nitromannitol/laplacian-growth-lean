import LaplacianGrowth.Continuum.ExercisesPolyGrowthDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Taylor's theorem: vanishing derivatives of order `m` give a polynomial of degree `< m`
(Exercise `x.harmonic-polynomial-growth`, step 5)

Book: `chapter-continuous-potential-theory.tex`, Exercise `x.harmonic-polynomial-growth` (line 2604); solution in
`chapter-solutions.tex`, lines 1025-1048 (book pin `65beea4`). This file has lines 1045-1047: "every derivative of order
`m` vanishes at every point, so by Taylor's theorem `h` is a polynomial of degree at most `m - 1`".

* `eq_sum_of_iteratedDeriv_eq_zero`: Taylor's theorem in one variable (Mathlib's
  `taylor_mean_remainder_lagrange_iteratedDeriv`): if `g^{(m)} ≡ 0`, then `g(1) = ∑_{j<m} g^{(j)}(0)/j!`.
* `hasDerivAt_mixedPartial_line`, `iteratedDeriv_line_eq_sum` (FILL: Taylor's theorem in `ℝ^d` from the one-variable one,
  along the ray `t ↦ t x`): `d^j/dt^j F(tx) = ∑_{α : Fin j → Fin d} (∏_l x_{α l}) D^α F(tx)` by the chain rule.
* `exists_mvPolynomial_of_mixedPartial_eq_zero`: the conclusion, `F = ∑_{j<m} ∑_α (D^αF(0)/j!) ∏_l x_{α l}`, a polynomial
  of total degree at most `m - 1`.
-/

open Set

namespace LaplacianGrowth.Continuum.PolyGrowth

variable {d : ℕ}

/-- Taylor's theorem in one variable (line 1046): for `g` smooth on `ℝ` with `g^{(n+1)} ≡ 0`,
`g(1) = ∑_{j ≤ n} g^{(j)}(0)/j!` (Mathlib's `taylor_mean_remainder_lagrange_iteratedDeriv`: the Lagrange remainder is `0`). -/
theorem eq_sum_of_iteratedDeriv_eq_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {n : ℕ}
    (h0 : ∀ t, iteratedDeriv (n + 1) g t = 0) :
    g 1 = ∑ j ∈ Finset.range (n + 1), iteratedDeriv j g 0 / j.factorial := by
  obtain ⟨t, -, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := 1) (x₀ := 0) (n := n)
    zero_ne_one (hg.contDiffOn.of_le (mod_cast le_top))
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  rw [h0, zero_mul, zero_div, sub_eq_zero, taylor_within_apply, hu] at ht
  rw [ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hg.contDiffAt.of_le (mod_cast le_top))
    (left_mem_Icc.2 zero_le_one), sub_zero, one_pow, mul_one, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- A linear form on `ℝ^d` in coordinates: `v(x) = ∑_i x_i v(e_i)`. -/
theorem clm_apply_eq_sum (v : EucSpace d →L[ℝ] ℝ) (x : EucSpace d) :
    v x = ∑ i, x i * v (EuclideanSpace.single i 1) := by
  have hx := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hx
  conv_lhs => rw [← hx]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- FILL (the chain rule along the ray, line 1046): for `F` smooth, `d/dt D^αF(tx) = ∑_i x_i D^{(i,α)} F(tx)`. -/
theorem hasDerivAt_mixedPartial_line {F : EucSpace d → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) {m : ℕ}
    (α : Fin m → Fin d) (x : EucSpace d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mixedPartial α F (s • x))
      (∑ i, x i * mixedPartial (Fin.cons i α : Fin (m + 1) → Fin d) F (t • x)) t := by
  have hG : Differentiable ℝ (mixedPartial α F) :=
    (contDiff_mixedPartial hF α).differentiable (by simp)
  have hline : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id t).smul_const x
  have h := (hG (t • x)).hasFDerivAt.comp_hasDerivAt t hline
  refine h.congr_deriv ?_
  rw [clm_apply_eq_sum (fderiv ℝ (mixedPartial α F) (t • x)) x]
  simp only [mixedPartial_cons, partialDeriv]

/-- FILL (Taylor's theorem in `ℝ^d` from the one-variable one, line 1046): for `F` smooth and `x ∈ ℝ^d`, the `j`-th
derivative of `t ↦ F(tx)` is `∑_{α : Fin j → Fin d} (∏_l x_{α l}) D^α F(tx)`. Induction on `j` with
`hasDerivAt_mixedPartial_line`; a word of length `j + 1` is a first letter and a word of length `j` (`Fin.consEquiv`). -/
theorem iteratedDeriv_line_eq_sum {F : EucSpace d → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (x : EucSpace d) : ∀ j : ℕ, iteratedDeriv j (fun s : ℝ => F (s • x)) =
      fun t => ∑ α : Fin j → Fin d, (∏ l, x (α l)) * mixedPartial α F (t • x)
  | 0 => by
    funext t
    simp [mixedPartial]
  | j + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_line_eq_sum hF x j]
    funext t
    have hd : HasDerivAt (fun t : ℝ => ∑ α : Fin j → Fin d, (∏ l, x (α l)) * mixedPartial α F (t • x))
        (∑ α : Fin j → Fin d, (∏ l, x (α l)) *
          ∑ i, x i * mixedPartial (Fin.cons i α : Fin (j + 1) → Fin d) F (t • x)) t :=
      HasDerivAt.fun_sum fun α _ => (hasDerivAt_mixedPartial_line hF α x t).const_mul _
    have hre : ∑ β : Fin (j + 1) → Fin d, (∏ l, x (β l)) * mixedPartial β F (t • x) =
        ∑ p : Fin d × (Fin j → Fin d), (∏ l, x ((Fin.cons p.1 p.2 : Fin (j + 1) → Fin d) l)) *
          mixedPartial (Fin.cons p.1 p.2 : Fin (j + 1) → Fin d) F (t • x) :=
      ((Fin.consEquiv fun _ : Fin (j + 1) => Fin d).sum_comp
        fun β : Fin (j + 1) → Fin d => (∏ l, x (β l)) * mixedPartial β F (t • x)).symm
    rw [hd.deriv, hre, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

/-- Solution of `x.harmonic-polynomial-growth`, lines 1045-1047: "every derivative of order `m` vanishes at every point,
so by Taylor's theorem `h` is a polynomial of degree at most `m - 1`". For `F` smooth on `ℝ^d` with `D^α F ≡ 0` for every
`α` of order `n + 1`, `F(x) = p(x_1, …, x_d)` for the polynomial `p = ∑_{j ≤ n} ∑_{α : Fin j → Fin d} (D^αF(0)/j!) ∏_l X_{α l}`
of total degree at most `n`. On each ray `t ↦ tx`: Taylor's theorem (`eq_sum_of_iteratedDeriv_eq_zero`) with the
derivatives of `iteratedDeriv_line_eq_sum`.
DIFFERENCE OF FORM (E-068): line 1034, 'for every multi-index α': D^α is
written as ∂_{α 0}⋯∂_{α (m−1)} for a word α of directions of length m = |α|; every multi-index is a word, so the claims
for all words of order m contain the printed ones; the library has no multi-index derivative.
The Taylor sum over words with weight `1/j!` (solution line 1046) is the same form: each multi-index `β` of order `j`
appears as all its `j!/β!` orderings, which together give the printed weight `1/β!`. -/
theorem exists_mvPolynomial_of_mixedPartial_eq_zero {F : EucSpace d → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) {n : ℕ}
    (h0 : ∀ (α : Fin (n + 1) → Fin d) (y : EucSpace d), mixedPartial α F y = 0) :
    ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ n ∧
      ∀ x : EucSpace d, F x = MvPolynomial.eval (fun i => x i) p := by
  classical
  refine ⟨∑ j ∈ Finset.range (n + 1), ∑ α : Fin j → Fin d,
    MvPolynomial.C (mixedPartial α F 0 / j.factorial) * ∏ l, MvPolynomial.X (α l), ?_, fun x => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun j hj => MvPolynomial.totalDegree_finsetSum_le fun α _ => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    calc (MvPolynomial.C (mixedPartial α F 0 / j.factorial) * ∏ l, MvPolynomial.X (α l) :
          MvPolynomial (Fin d) ℝ).totalDegree
        ≤ (MvPolynomial.C (mixedPartial α F 0 / j.factorial) : MvPolynomial (Fin d) ℝ).totalDegree +
          (∏ l, MvPolynomial.X (α l) : MvPolynomial (Fin d) ℝ).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + ∑ l, (MvPolynomial.X (α l) : MvPolynomial (Fin d) ℝ).totalDegree := by
          rw [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd _ _) 0
      _ = j := by simp
      _ ≤ n := hj'
  · have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => F (s • x)) :=
      hF.comp (contDiff_id.smul contDiff_const)
    have hzero : ∀ t, iteratedDeriv (n + 1) (fun s : ℝ => F (s • x)) t = 0 := fun t => by
      rw [iteratedDeriv_line_eq_sum hF x (n + 1)]
      exact Finset.sum_eq_zero fun α _ => by rw [h0, mul_zero]
    have h1 := eq_sum_of_iteratedDeriv_eq_zero hg hzero
    simp only [one_smul] at h1
    rw [h1]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, iteratedDeriv_line_eq_sum hF x,
      zero_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring

end LaplacianGrowth.Continuum.PolyGrowth
