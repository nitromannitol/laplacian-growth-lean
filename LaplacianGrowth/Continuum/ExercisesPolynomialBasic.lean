import LaplacianGrowth.Continuum.HarmonicPolynomial
import LaplacianGrowth.Continuum.EquivalentDefs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Homogeneous polynomials and the Laplacian (exercises of `chapter-continuous-potential-theory.tex`, pin `65beea4`)

General facts on homogeneous polynomials in `ℝ[x_1, …, x_d]` used by the exercises `x.powersofz.continuum`
(line 2378), `x.radial-factor-not-harmonic` (line 2419) and `x.harmonic-polynomial-decomposition` (line 2425); the
lines cited below are lines of `chapter-solutions.tex`.

* `isHomogeneous_mvLaplacian`, `mvLaplacian_eq_zero_of_isHomogeneous_of_lt_two`,
  `mvLaplacian_homogeneousComponent` (lines 575-576, "decompose a harmonic polynomial into homogeneous parts, which are
  harmonic since the Laplacian lowers degree by two"; the same step at lines 727-729).
* `eval_mul_of_isHomogeneous` (line 579, the polar form `p(r cos θ, r sin θ) = r^k q(θ)` of a homogeneous
  polynomial of degree `k`).
* `eq_zero_of_polyEval_eq_zero`, `mvLaplacian_eq_zero_of_isMVHarmonicOn` (FILL: a polynomial whose function is
  harmonic on `ℝ^d` has formal Laplacian `0`, by the remark of line 375 of the chapter and
  `euclLaplacian_polyEval`).
-/

open MvPolynomial

namespace LaplacianGrowth.Continuum.ExPoly

open LaplacianGrowth LaplacianGrowth.DiscretePolynomial LaplacianGrowth.Continuum

variable {d : ℕ}

/-- The Laplacian lowers the degree of a homogeneous polynomial by two (lines 575-576 and 727-728): if `q` is
homogeneous of degree `n`, then `Δq` is homogeneous of degree `n - 2`. -/
theorem isHomogeneous_mvLaplacian {q : MvPolynomial (Fin d) ℝ} {n : ℕ} (hq : q.IsHomogeneous n) :
    (mvLaplacian d q).IsHomogeneous (n - 2) := by
  unfold mvLaplacian
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h := (hq.pderiv (i := i)).pderiv (i := i)
  have h2 : n - 1 - 1 = n - 2 := by omega
  rw [h2] at h
  exact h

/-- A homogeneous polynomial of degree less than two is harmonic (line 695: "if `m < 2`, then every polynomial in
`𝒫_m(d)` is harmonic"), by the degree bound `mvDegLE_mvLaplacian` for `Δ`. -/
theorem mvLaplacian_eq_zero_of_isHomogeneous_of_lt_two {q : MvPolynomial (Fin d) ℝ} {n : ℕ} (hq : q.IsHomogeneous n)
    (hn : n < 2) : mvLaplacian d q = 0 := by
  have h1 : MvDegLE (n : ℤ) q := mvDegLE_of_totalDegree_le hq.totalDegree_le
  rcases mvDegLE_mvLaplacian h1 with h2 | ⟨h0, -⟩
  · exact h2
  · omega

theorem mvLaplacian_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) :
    mvLaplacian d (∑ i ∈ s, f i) = ∑ i ∈ s, mvLaplacian d (f i) := by
  simp only [← mvLapLin_apply, map_sum]

/-- The homogeneous parts of a harmonic polynomial are harmonic, "since the Laplacian lowers degree by two"
(lines 575-576, 727-729): `0 = Δp = ∑_n Δ(p_n)` with `Δ(p_n)` homogeneous of degree `n - 2` for `n ≥ 2` and `0` for
`n < 2`, so the part of degree `n - 2` of the sum is `Δ(p_n)`. -/
theorem mvLaplacian_homogeneousComponent {p : MvPolynomial (Fin d) ℝ} (h : mvLaplacian d p = 0) (n : ℕ) :
    mvLaplacian d (homogeneousComponent n p) = 0 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact mvLaplacian_eq_zero_of_isHomogeneous_of_lt_two (homogeneousComponent_isHomogeneous n p) hn
  have hsum : ∑ i ∈ Finset.range (p.totalDegree + 1), mvLaplacian d (homogeneousComponent i p) = 0 := by
    rw [← mvLaplacian_sum, sum_homogeneousComponent, h]
  have h2 := congrArg (homogeneousComponent (n - 2)) hsum
  rw [map_sum, map_zero] at h2
  have hterm : ∀ i, i ≠ n →
      homogeneousComponent (n - 2) (mvLaplacian d (homogeneousComponent i p)) = 0 := by
    intro i hin
    rcases Nat.lt_or_ge i 2 with hi | hi
    · rw [mvLaplacian_eq_zero_of_isHomogeneous_of_lt_two (homogeneousComponent_isHomogeneous i p) hi, map_zero]
    · rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
        (isHomogeneous_mvLaplacian (homogeneousComponent_isHomogeneous i p))), if_neg (by omega)]
  have hself : homogeneousComponent (n - 2) (mvLaplacian d (homogeneousComponent n p)) =
      mvLaplacian d (homogeneousComponent n p) :=
    homogeneousComponent_eq_self (isHomogeneous_mvLaplacian (homogeneousComponent_isHomogeneous n p))
  by_cases hmem : n ∈ Finset.range (p.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem n hmem fun i _ hin => hterm i hin, hself] at h2
    exact h2
  · have hlt : p.totalDegree < n := by
      have := Finset.mem_range.not.1 hmem
      omega
    rw [homogeneousComponent_eq_zero n p hlt]
    simp [mvLaplacian]

/-- The polar form of a homogeneous polynomial (line 579): `p(t v) = t^k p(v)` for `p` homogeneous of degree `k`. -/
theorem eval_mul_of_isHomogeneous {σ : Type*} {p : MvPolynomial σ ℝ} {k : ℕ} (hp : p.IsHomogeneous k) (t : ℝ)
    (v : σ → ℝ) : eval (fun i => t * v i) p = t ^ k * eval v p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hk : k = ∑ i ∈ e.support, e i := hp.degree_eq_sum_deg_support he
  simp only [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hk]
  ring

/-- A polynomial whose function vanishes on `ℝ^d` is the zero polynomial. -/
theorem eq_zero_of_polyEval_eq_zero {q : MvPolynomial (Fin d) ℝ} (h : ∀ x : EucSpace d, polyEval d q x = 0) :
    q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  have := h (WithLp.toLp 2 x)
  simpa [polyEval] using this

/-- FILL (the book's "harmonic" for a polynomial): a polynomial whose function is harmonic on `ℝ^d` (`d.harmonic`) has
formal Laplacian `0`: the function is `C²` with `Δ = 0` by the remark of line 375 of the chapter
(`isMVHarmonicOn_iff_isHarmonicR`), and `Δ` of the function is the function of the formal Laplacian
(`euclLaplacian_polyEval`). -/
theorem mvLaplacian_eq_zero_of_isMVHarmonicOn (hd : 1 ≤ d) {q : MvPolynomial (Fin d) ℝ}
    (h : IsMVHarmonicOn (Set.univ : Set (EucSpace d)) (polyEval d q)) : mvLaplacian d q = 0 := by
  have hR := (isMVHarmonicOn_iff_isHarmonicR hd isOpen_univ).1 h
  refine eq_zero_of_polyEval_eq_zero fun x => ?_
  rw [← euclLaplacian_polyEval]
  exact hR.2 x (Set.mem_univ x)

end LaplacianGrowth.Continuum.ExPoly
