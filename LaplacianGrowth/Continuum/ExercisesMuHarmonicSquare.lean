import LaplacianGrowth.Continuum.MinimumPrinciple
import LaplacianGrowth.Potential.DiscreteHarmonicPoly
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Averages against the uniform measure of the square `[-1, 1]²`

For Exercise `x.square-mu-harmonic` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter line 2343;
solution in `chapter-solutions.tex`, lines 478-512): the measure `dμ = 2⁻² 1_{[-1,1]²} dx` on `ℝ²` is the law of a
vector `U = (U_1, U_2)` with independent coordinates, uniform on `[-1, 1]`; the averages `E p(x + r U)` of the
monomials are products of one-dimensional integrals; grouping the averaged Taylor expansion by order (`orderTerm`),
the first- and third-order terms vanish and the second-order term is `r² Δ/6`, which gives
`E p(x + r U) = p(x) + r² Δp(x)/6` for polynomials of degree at most three, `E q(x + r U) = q(x)` for
`q = x³y - xy³`, and `E p(x + r U) = p(x) - (4/15) r⁴` for `p = Re((x + iy)⁴)`.
-/

open MeasureTheory Filter Topology Set Metric MvPolynomial
open scoped ENNReal

namespace LaplacianGrowth.Continuum.MuHarmonic

/-- The measure `dμ = 2⁻² 1_{[-1,1]²} dx` on `ℝ²` (65beea4 chapter line 2345): the law of `U` in the solution
(line 479).

DIFFERENCE OF FORM (E-053): `E f(U)` for `U` of law `μ` is `∫ f dμ` (the
statement speaks of `μ` only). -/
noncomputable def squareMeasure : Measure (EucSpace 2) :=
  (4⁻¹ : ℝ≥0∞) • (volume : Measure (EucSpace 2)).restrict {y | ∀ i, |y i| ≤ 1}

/-- The coordinates `y ↦ (y_1, y_2)` of `ℝ²`, as a measurable equivalence. -/
noncomputable def squareEquiv : EucSpace 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem squareEquiv_apply (y : EucSpace 2) : squareEquiv y = (y 0, y 1) := rfl

/-- The coordinates of `ℝ²` carry Lebesgue measure to the product measure. -/
theorem measurePreserving_squareEquiv : MeasurePreserving squareEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)

/-- A continuous function is integrable against `μ` (the square is bounded). -/
theorem integrable_square {f : EucSpace 2 → ℝ} (hf : Continuous f) : Integrable f squareMeasure := by
  have hsub : {y : EucSpace 2 | ∀ i, |y i| ≤ 1} ⊆ closedBall (0 : EucSpace 2) 2 := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    have h0 := (sq_le_one_iff_abs_le_one (y 0)).2 (hy 0)
    have h1 := (sq_le_one_iff_abs_le_one (y 1)).2 (hy 1)
    have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg y]
  have h1 : IntegrableOn f {y : EucSpace 2 | ∀ i, |y i| ≤ 1} :=
    (hf.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 2)).mono_set hsub
  exact Integrable.smul_measure h1 (by simp)

/-- Solution line 479 ("its coordinates are independent"): the average against `μ` of a product `G(y_1) K(y_2)` is the
product of the averages of `G` and `K` over `[-1, 1]`. -/
theorem integral_square_mul (G K : ℝ → ℝ) :
    ∫ y, G (y 0) * K (y 1) ∂squareMeasure =
      (2⁻¹ * ∫ a in (-1 : ℝ)..1, G a) * (2⁻¹ * ∫ b in (-1 : ℝ)..1, K b) := by
  have hpre : squareEquiv ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = {y : EucSpace 2 | ∀ i, |y i| ≤ 1} := by
    ext y
    simp only [mem_preimage, squareEquiv_apply, mem_prod, mem_Icc, mem_setOf_eq, Fin.forall_fin_two, abs_le]
  have h := measurePreserving_squareEquiv.setIntegral_preimage_emb squareEquiv.measurableEmbedding
    (fun p : ℝ × ℝ => G p.1 * K p.2) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  rw [hpre] at h
  have h2 : ∫ p in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, G p.1 * K p.2 ∂(volume : Measure (ℝ × ℝ)) =
      (∫ a in Icc (-1 : ℝ) 1, G a) * ∫ b in Icc (-1 : ℝ) 1, K b := setIntegral_prod_mul G K _ _
  have h3 : ∀ F : ℝ → ℝ, ∫ a in Icc (-1 : ℝ) 1, F a = ∫ a in (-1 : ℝ)..1, F a := fun F => by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
  have h4 : ∫ y, G (y 0) * K (y 1) ∂squareMeasure =
      4⁻¹ * ∫ y in {y : EucSpace 2 | ∀ i, |y i| ≤ 1}, G (y 0) * K (y 1) := by
    unfold squareMeasure
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    norm_num
  have h5 : ∫ y in {y : EucSpace 2 | ∀ i, |y i| ≤ 1}, G (y 0) * K (y 1) =
      ∫ p in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, G p.1 * K p.2 ∂(volume : Measure (ℝ × ℝ)) := h
  rw [h4, h5, h2, h3, h3]
  ring


/-- The moments `E U_i^k` of a coordinate of `U`, uniform on `[-1, 1]` (solution lines 481-485 and 506): `1`, `0`,
`1/3`, `0`, `1/5` for `k = 0, …, 4` (the odd ones vanish, the coordinate being symmetric). -/
noncomputable def uMoment (k : ℕ) : ℝ := (1 - (-1) ^ (k + 1)) / (2 * ((k : ℝ) + 1))

/-- Solution lines 481-485 and 506: `E U_i^k = uMoment k`. -/
theorem half_integral_pow (k : ℕ) : 2⁻¹ * ∫ t in (-1 : ℝ)..1, t ^ k = uMoment k := by
  have h : ∀ A B : ℝ, 2⁻¹ * (A / B) = A / (2 * B) := fun A B => by ring
  rw [integral_pow, uMoment, one_pow]
  exact h _ _

/-- `E U_i⁰ = 1`. -/
theorem uMoment_zero : uMoment 0 = 1 := by norm_num [uMoment]

/-- Solution lines 481-485: `E U_i = 0`. -/
theorem uMoment_one : uMoment 1 = 0 := by norm_num [uMoment]

/-- Solution lines 481-485: `E U_i² = 1/3`. -/
theorem uMoment_two : uMoment 2 = 1 / 3 := by norm_num [uMoment]

/-- Solution lines 479-480 (the coordinate is symmetric): `E U_i³ = 0`. -/
theorem uMoment_three : uMoment 3 = 0 := by norm_num [uMoment]

/-- Solution line 506: `E U_i⁴ = 1/5`. -/
theorem uMoment_four : uMoment 4 = 1 / 5 := by norm_num [uMoment]

/-- The Taylor expansion of `(x + r U_i)^n` in powers of `r U_i` (solution line 487, "the Taylor expansion of a
polynomial is exact"), averaged term by term: the term of order `j` is `C(n, j) x^{n-j} r^j E U_i^j`. -/
noncomputable def shiftMoment (x r : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * x ^ (n - j) * r ^ j * uMoment j

/-- Solution lines 487-488 in one variable: expanding `(x + r t)^n` in powers of `r t` (the binomial formula) and
averaging term by term, `E (x + r U_i)^n = ∑_j C(n, j) x^{n-j} r^j E U_i^j`. -/
theorem half_integral_add_mul_pow (x r : ℝ) (n : ℕ) :
    2⁻¹ * ∫ t in (-1 : ℝ)..1, (x + r * t) ^ n = shiftMoment x r n := by
  have hexp : ∀ t : ℝ, (x + r * t) ^ n =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * x ^ (n - j) * r ^ j * t ^ j := fun t => by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  simp only [hexp]
  rw [intervalIntegral.integral_finsetSum fun j _ =>
      (by fun_prop : Continuous fun t : ℝ => (n.choose j : ℝ) * x ^ (n - j) * r ^ j * t ^ j).intervalIntegrable
        _ _,
    Finset.mul_sum, shiftMoment]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, ← half_integral_pow]
  ring

/-- The average of a monomial in `x + r U` (solution lines 479-490): by independence it is the product of the
one-dimensional averages `half_integral_add_mul_pow`. -/
theorem integral_square_pow_mul_pow (x : EucSpace 2) (r : ℝ) (m n : ℕ) :
    ∫ y, (x + r • y) 0 ^ m * (x + r • y) 1 ^ n ∂squareMeasure =
      shiftMoment (x 0) r m * shiftMoment (x 1) r n := by
  have h := integral_square_mul (fun a => (x 0 + r * a) ^ m) (fun b => (x 1 + r * b) ^ n)
  rw [half_integral_add_mul_pow, half_integral_add_mul_pow] at h
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h

/-! ### The averaged Taylor expansion, order by order -/

/-- The terms of order `o` of the averaged Taylor expansion of the monomial `x_1^a x_2^b` at `x` in powers of `r U`
(solution lines 487-489), without the factor `r^o`: the sum over `k + l = o` of
`C(a, k) C(b, l) x_1^{a-k} x_2^{b-l} E U_1^k E U_2^l` (the coordinates being independent, line 479). -/
noncomputable def orderTerm (x0 x1 : ℝ) (a b o : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (o + 1), ((a.choose k : ℝ) * (b.choose (o - k) : ℝ)) *
    (x0 ^ (a - k) * x1 ^ (b - (o - k))) * (uMoment k * uMoment (o - k))

/-- For `n ≤ 4` the sum of `shiftMoment` may run over the orders `j < 5` (the binomial coefficients vanish beyond
`n`). -/
theorem shiftMoment_eq_sum_range_five (x r : ℝ) {n : ℕ} (hn : n ≤ 4) :
    shiftMoment x r n = ∑ j ∈ Finset.range 5, (n.choose j : ℝ) * x ^ (n - j) * r ^ j * uMoment j := by
  unfold shiftMoment
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul, zero_mul]

/-- Solution line 487 ("the Taylor expansion of a polynomial is exact"), for `x_1^a x_2^b` with `a, b ≤ 4`: the
product of the averaged expansions of the two coordinates, grouped by order, is `∑_{o ≤ 8} r^o orderTerm o`.

DIFFERENCE OF FORM (E-054): line 487-488, the Taylor expansion of `p` at `x`: for
each monomial the product of two binomial expansions, whose coefficients are its Taylor coefficients; no multivariate
Taylor formula for `MvPolynomial.eval` exists in the library or Mathlib. The terms are indexed by their order `k + l`
(`orderTerm`), so that the averaged first-, second- and third-order terms are read off. -/
theorem shiftMoment_mul_eq_sum_orderTerm (x0 x1 r : ℝ) {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    shiftMoment x0 r a * shiftMoment x1 r b = ∑ o ∈ Finset.range 9, r ^ o * orderTerm x0 x1 a b o := by
  have hza : ∀ k, 5 ≤ k → (a.choose k : ℝ) = 0 := fun k hk => by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hzb : ∀ k, 5 ≤ k → (b.choose k : ℝ) = 0 := fun k hk => by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [shiftMoment_eq_sum_range_five x0 r ha, shiftMoment_eq_sum_range_five x1 r hb]
  simp only [orderTerm, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, tsub_zero, zero_add,
    hza 5 le_rfl, hza 6 (by norm_num), hza 7 (by norm_num), hza 8 (by norm_num),
    hzb 5 le_rfl, hzb 6 (by norm_num), hzb 7 (by norm_num), hzb 8 (by norm_num)]
  ring

/-- There are no terms of order `o > a + b` in the expansion of `x_1^a x_2^b`: in each, `k > a` or `o - k > b`, and the
binomial coefficient vanishes. -/
theorem orderTerm_eq_zero_of_lt (x0 x1 : ℝ) {a b o : ℕ} (h : a + b < o) : orderTerm x0 x1 a b o = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range] at hk
  rcases lt_or_ge a k with hak | hak
  · rw [Nat.choose_eq_zero_of_lt hak, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (show b < o - k by omega), Nat.cast_zero, mul_zero, zero_mul, zero_mul]

/-- The term of order zero is the monomial at `x`, `E U_i⁰ = 1`. -/
theorem orderTerm_zero (x0 x1 : ℝ) (a b : ℕ) : orderTerm x0 x1 a b 0 = x0 ^ a * x1 ^ b := by
  simp [orderTerm, uMoment_zero]

/-- Solution line 488: after averaging the first-order terms vanish, each containing a factor `E U_i = 0`. -/
theorem orderTerm_one (x0 x1 : ℝ) (a b : ℕ) : orderTerm x0 x1 a b 1 = 0 := by
  simp [orderTerm, Finset.sum_range_succ, uMoment_one]

/-- Solution line 488: after averaging the third-order terms vanish, each containing a factor `E U_i = 0` or
`E U_i³ = 0`. -/
theorem orderTerm_three (x0 x1 : ℝ) (a b : ℕ) : orderTerm x0 x1 a b 3 = 0 := by
  simp [orderTerm, Finset.sum_range_succ, uMoment_one, uMoment_three]

/-- `2 C(n, 2) = n (n - 1)`. -/
theorem choose_two_mul_two (n : ℕ) : (n.choose 2 : ℝ) * 2 = n * ((n - 1 : ℕ) : ℝ) := by
  rcases n with _ | n
  · simp
  · rw [Nat.cast_choose_two, Nat.add_sub_cancel]
    push_cast
    ring

/-- Solution lines 488-489: the second-order terms, with `E U_i² = 1/3` and `E U_1 U_2 = E U_1 E U_2 = 0`, are
`C(a, 2)/3 x_1^{a-2} x_2^b + C(b, 2)/3 x_1^a x_2^{b-2}`, one sixth of `Δ(x_1^a x_2^b)`. -/
theorem orderTerm_two (x0 x1 : ℝ) (a b : ℕ) :
    6 * orderTerm x0 x1 a b 2 =
      a * ((a - 1 : ℕ) : ℝ) * (x0 ^ (a - 1 - 1) * x1 ^ b) +
        b * ((b - 1 : ℕ) : ℝ) * (x0 ^ a * x1 ^ (b - 1 - 1)) := by
  simp only [orderTerm, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, uMoment_zero, uMoment_one,
    uMoment_two, Nat.choose_zero_right, Nat.cast_one, tsub_zero, zero_add]
  rw [show a - 1 - 1 = a - 2 by omega, show b - 1 - 1 = b - 2 by omega]
  linear_combination (x0 ^ (a - 2) * x1 ^ b) * choose_two_mul_two a + (x0 ^ a * x1 ^ (b - 2)) * choose_two_mul_two b

/-- The value of a monomial of `ℝ[x, y]`. -/
theorem eval_monomial_two (f : Fin 2 → ℝ) (s : Fin 2 →₀ ℕ) (c : ℝ) :
    eval f (monomial s c) = c * (f 0 ^ s 0 * f 1 ^ s 1) := by
  rw [eval_monomial, Finsupp.prod_fintype s (fun n e => f n ^ e) (fun i => pow_zero _), Fin.prod_univ_two]

/-- The value of the Laplacian of a monomial of `ℝ[x, y]`. -/
theorem eval_mvLaplacian_monomial_two (f : Fin 2 → ℝ) (s : Fin 2 →₀ ℕ) (c : ℝ) :
    eval f (mvLaplacian 2 (monomial s c)) =
      c * s 0 * ((s 0 - 1 : ℕ) : ℝ) * (f 0 ^ (s 0 - 1 - 1) * f 1 ^ s 1) +
        c * s 1 * ((s 1 - 1 : ℕ) : ℝ) * (f 0 ^ s 0 * f 1 ^ (s 1 - 1 - 1)) := by
  rw [DiscretePolynomial.mvLaplacian_monomial, Fin.sum_univ_two, map_add, eval_monomial_two, eval_monomial_two]
  simp [Finsupp.tsub_apply]

/-- Solution line 489: the second-order term of the averaged expansion of a monomial is `r² Δ/6`, that is,
`Δ(c x_1^a x_2^b)(x) = 6 c orderTerm 2` (`orderTerm_two`). -/
theorem eval_mvLaplacian_monomial_eq_orderTerm (f : Fin 2 → ℝ) (s : Fin 2 →₀ ℕ) (c : ℝ) :
    eval f (mvLaplacian 2 (monomial s c)) = 6 * (c * orderTerm (f 0) (f 1) (s 0) (s 1) 2) := by
  have h := orderTerm_two (f 0) (f 1) (s 0) (s 1)
  rw [eval_mvLaplacian_monomial_two]
  linear_combination (-c) * h

/-- The evaluation of a polynomial at `x + r y` is continuous in `y`. -/
theorem continuous_eval_add_smul (x : EucSpace 2) (r : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    Continuous fun y : EucSpace 2 => eval (fun i => (x + r • y) i) p :=
  (MvPolynomial.continuous_eval p).comp (continuous_pi fun i => by fun_prop)

/-- Linearity of the average: `E (p + q)(x + r U) = E p(x + r U) + E q(x + r U)`. -/
theorem integral_square_eval_add (x : EucSpace 2) (r : ℝ) (p q : MvPolynomial (Fin 2) ℝ) :
    ∫ y, eval (fun i => (x + r • y) i) (p + q) ∂squareMeasure =
      ∫ y, eval (fun i => (x + r • y) i) p ∂squareMeasure + ∫ y, eval (fun i => (x + r • y) i) q ∂squareMeasure := by
  simp only [map_add]
  exact integral_add (integrable_square (continuous_eval_add_smul x r p))
    (integrable_square (continuous_eval_add_smul x r q))

/-- Solution lines 487-488 for a monomial `c x_1^a x_2^b` with `a, b ≤ 4`: its average at `x + r U` is the exact Taylor
expansion averaged, `∑_{o ≤ 8} r^o c orderTerm o`. -/
theorem integral_square_monomial_orders (x : EucSpace 2) (r : ℝ) (s : Fin 2 →₀ ℕ) (c : ℝ) (a b : ℕ)
    (ha : s 0 = a) (hb : s 1 = b) (ha4 : a ≤ 4) (hb4 : b ≤ 4) :
    ∫ y, eval (fun i => (x + r • y) i) (monomial s c) ∂squareMeasure =
      ∑ o ∈ Finset.range 9, r ^ o * (c * orderTerm (x 0) (x 1) a b o) := by
  simp only [eval_monomial_two]
  rw [integral_const_mul, ha, hb, integral_square_pow_mul_pow x r, shiftMoment_mul_eq_sum_orderTerm _ _ r ha4 hb4,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ => by ring

/-! ### Polynomials of degree at most three -/

/-- Solution lines 487-490, for a monomial `c x_1^a x_2^b` of degree at most three: after averaging, the term of order
zero is the monomial at `x` (`orderTerm_zero`), the first- and third-order terms vanish (`orderTerm_one`,
`orderTerm_three`), the second-order term is `r² Δ/6` (`eval_mvLaplacian_monomial_eq_orderTerm`), and there is no term
of order four or more (`orderTerm_eq_zero_of_lt`). -/
theorem integral_square_eval_monomial (x : EucSpace 2) (r : ℝ) (s : Fin 2 →₀ ℕ) (c : ℝ)
    (hs : s 0 + s 1 ≤ 3) :
    ∫ y, eval (fun i => (x + r • y) i) (monomial s c) ∂squareMeasure =
      eval (fun i => x i) (monomial s c) + r ^ 2 / 6 * eval (fun i => x i) (mvLaplacian 2 (monomial s c)) := by
  have hz : ∀ o, 3 < o → orderTerm (x 0) (x 1) (s 0) (s 1) o = 0 := fun o ho =>
    orderTerm_eq_zero_of_lt _ _ (by omega)
  rw [integral_square_monomial_orders x r s c (s 0) (s 1) rfl rfl (by omega) (by omega)]
  simp only [eval_monomial_two, eval_mvLaplacian_monomial_eq_orderTerm, Finset.sum_range_succ,
    Finset.sum_range_zero, orderTerm_zero, orderTerm_one, orderTerm_three, hz 4 (by norm_num), hz 5 (by norm_num),
    hz 6 (by norm_num), hz 7 (by norm_num), hz 8 (by norm_num)]
  ring

/-- A polynomial is the sum of its monomials, evaluated. -/
theorem eval_eq_sum_monomial (f : Fin 2 → ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    eval f p = ∑ v ∈ p.support, eval f (monomial v (coeff v p)) :=
  (congrArg (eval f) p.support_sum_monomial_coeff).symm.trans (map_sum (eval f) _ _)

/-- The Laplacian of a polynomial is the sum of the Laplacians of its monomials. -/
theorem mvLaplacian_eq_sum_monomial (p : MvPolynomial (Fin 2) ℝ) :
    mvLaplacian 2 p = ∑ v ∈ p.support, mvLaplacian 2 (monomial v (coeff v p)) := by
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  unfold mvLaplacian
  simp only [map_sum]
  exact Finset.sum_comm


/-- Solution lines 487-490: for a polynomial `p` of degree at most three, `E p(x + r U) = p(x) + r² Δp(x)/6`
(by linearity from the monomials, `integral_square_eval_monomial`). -/
theorem integral_square_eval (x : EucSpace 2) (r : ℝ) (p : MvPolynomial (Fin 2) ℝ)
    (hp : p.totalDegree ≤ 3) :
    ∫ y, eval (fun i => (x + r • y) i) p ∂squareMeasure =
      eval (fun i => x i) p + r ^ 2 / 6 * eval (fun i => x i) (mvLaplacian 2 p) := by
  have hdeg : ∀ v ∈ p.support, v 0 + v 1 ≤ 3 := fun v hv => by
    have h := le_totalDegree hv
    rw [Finsupp.sum_fintype v (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] at h
    exact h.trans hp
  have hL : ∫ y, eval (fun i => (x + r • y) i) p ∂squareMeasure =
      ∑ v ∈ p.support, ∫ y, eval (fun i => (x + r • y) i) (monomial v (coeff v p)) ∂squareMeasure := by
    rw [← integral_finsetSum _ fun v _ => integrable_square (continuous_eval_add_smul x r _)]
    exact integral_congr_ae (Eventually.of_forall fun y => eval_eq_sum_monomial _ p)
  rw [hL, Finset.sum_congr rfl fun v hv => integral_square_eval_monomial x r v (coeff v p) (hdeg v hv),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← eval_eq_sum_monomial, mvLaplacian_eq_sum_monomial p, map_sum]

/-- `x.square-mu-harmonic`, first part (solution lines 487-490): a harmonic polynomial `p` of degree at most three
satisfies `E p(x + r U) = p(x)`. -/
theorem integral_square_eval_of_harmonic (x : EucSpace 2) (r : ℝ) (p : MvPolynomial (Fin 2) ℝ)
    (hp : p.totalDegree ≤ 3) (hΔ : mvLaplacian 2 p = 0) :
    ∫ y, eval (fun i => (x + r • y) i) p ∂squareMeasure = eval (fun i => x i) p := by
  rw [integral_square_eval x r p hp, hΔ, map_zero, mul_zero, add_zero]

/-! ### The two polynomials of degree four -/

/-- `x.square-mu-harmonic`, second part (solution lines 492-501): for `q = x³y - xy³`,
`E[(x_1 + r U_1)³ (x_2 + r U_2)] = x_1³ x_2 + x_1 x_2 r²`, and the same formula with the coordinates interchanged
gives `E q(x + r U) = q(x)`. -/
theorem integral_square_cube_mul_sub (x : EucSpace 2) (r : ℝ) :
    ∫ y, ((x + r • y) 0 ^ 3 * (x + r • y) 1 - (x + r • y) 0 * (x + r • y) 1 ^ 3) ∂squareMeasure =
      x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3 := by
  have h31 : ∫ y, (x + r • y) 0 ^ 3 * (x + r • y) 1 ^ 1 ∂squareMeasure =
      x 0 ^ 3 * x 1 + x 0 * x 1 * r ^ 2 := by
    rw [integral_square_pow_mul_pow x r 3 1]
    norm_num [shiftMoment, uMoment, Finset.sum_range_succ, Nat.choose]
    ring
  have h13 : ∫ y, (x + r • y) 0 ^ 1 * (x + r • y) 1 ^ 3 ∂squareMeasure =
      x 0 * x 1 ^ 3 + x 0 * x 1 * r ^ 2 := by
    rw [integral_square_pow_mul_pow x r 1 3]
    norm_num [shiftMoment, uMoment, Finset.sum_range_succ, Nat.choose]
    ring
  simp only [pow_one] at h31 h13
  have hc1 : Continuous fun y : EucSpace 2 => (x + r • y) 0 ^ 3 * (x + r • y) 1 := by fun_prop
  have hc2 : Continuous fun y : EucSpace 2 => (x + r • y) 0 * (x + r • y) 1 ^ 3 := by fun_prop
  rw [integral_sub (integrable_square hc1) (integrable_square hc2), h31, h13]
  ring

/-- `Re((a + ib)⁴) = a⁴ - 6a²b² + b⁴` (solution line 504). -/
theorem re_add_I_mul_pow_four (a b : ℝ) :
    ((((a : ℝ) : ℂ) + Complex.I * ((b : ℝ) : ℂ)) ^ 4).re = a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 := by
  have h : ((a : ℂ) + Complex.I * (b : ℂ)) ^ 4 =
      ((a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 : ℝ) : ℂ) + ((4 * a ^ 3 * b - 4 * a * b ^ 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination
      ((6 : ℂ) * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 * Complex.I + b ^ 4 * (Complex.I ^ 2 - 1)) * Complex.I_sq
  rw [h, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- `p = Re((x_1 + i x_2)⁴) = x_1⁴ - 6 x_1² x_2² + x_2⁴` (solution lines 503-504) as a polynomial of `ℝ[x_1, x_2]`, the
sum of its three monomials. -/
noncomputable def pFour : MvPolynomial (Fin 2) ℝ :=
  monomial (Finsupp.single 0 4) 1 + monomial (Finsupp.single 0 2 + Finsupp.single 1 2) (-6) +
    monomial (Finsupp.single 1 4) 1

/-- The exponents of the three monomials of `pFour`. -/
theorem pFour_exponents :
    (Finsupp.single (0 : Fin 2) 4) 0 = 4 ∧ (Finsupp.single (0 : Fin 2) 4) 1 = 0 ∧
      (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 2 : Fin 2 →₀ ℕ) 0 = 2 ∧
      (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 2 : Fin 2 →₀ ℕ) 1 = 2 ∧
      (Finsupp.single (1 : Fin 2) 4) 0 = 0 ∧ (Finsupp.single (1 : Fin 2) 4) 1 = 4 := by
  refine ⟨Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), ?_, ?_, Finsupp.single_eq_of_ne (by decide),
    Finsupp.single_eq_same⟩
  · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero]
  · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]

/-- The value of `pFour`: `x_1⁴ - 6 x_1² x_2² + x_2⁴` (solution line 504). -/
theorem eval_pFour (f : Fin 2 → ℝ) : eval f pFour = f 0 ^ 4 - 6 * f 0 ^ 2 * f 1 ^ 2 + f 1 ^ 4 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := pFour_exponents
  rw [pFour, map_add, map_add, eval_monomial_two, eval_monomial_two, eval_monomial_two, e1, e2, e3, e4, e5, e6]
  ring

/-- Solution line 505: `p` is harmonic, `Δp = 0` (`Δp(x) = 12 x_1² - 12 x_2² - 12 x_1² + 12 x_2²` at every point
`x`). -/
theorem mvLaplacian_pFour : mvLaplacian 2 pFour = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := pFour_exponents
  refine MvPolynomial.funext fun f => ?_
  rw [pFour, DiscretePolynomial.mvLaplacian_add, DiscretePolynomial.mvLaplacian_add, map_add, map_add,
    eval_mvLaplacian_monomial_two, eval_mvLaplacian_monomial_two, eval_mvLaplacian_monomial_two, e1, e2, e3, e4, e5,
    e6, map_zero]
  simp only [Nat.reduceSub]
  push_cast
  ring

/-- Solution lines 503-505, the averaged expansion of `p`: `E p(x + r U)` is the sum over the orders `o ≤ 8` of `r^o`
times the order-`o` terms of the three monomials of `p` (`integral_square_monomial_orders`). -/
theorem integral_square_pFour_orders (x : EucSpace 2) (r : ℝ) :
    ∫ y, eval (fun i => (x + r • y) i) pFour ∂squareMeasure =
      ∑ o ∈ Finset.range 9, r ^ o * (1 * orderTerm (x 0) (x 1) 4 0 o + (-6) * orderTerm (x 0) (x 1) 2 2 o +
        1 * orderTerm (x 0) (x 1) 0 4 o) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := pFour_exponents
  rw [pFour, integral_square_eval_add, integral_square_eval_add,
    integral_square_monomial_orders x r _ _ 4 0 e1 e2 le_rfl (by norm_num),
    integral_square_monomial_orders x r _ _ 2 2 e3 e4 (by norm_num) (by norm_num),
    integral_square_monomial_orders x r _ _ 0 4 e5 e6 (by norm_num) le_rfl,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => by ring

/-- Solution line 505: the second-order terms of `E p(x + r U)` cancel since `p` is harmonic: they are `r²/6 · Δp(x)`
(`eval_mvLaplacian_monomial_eq_orderTerm` for each monomial) and `Δp = 0` (`mvLaplacian_pFour`). -/
theorem pFour_orderTerm_two (f : Fin 2 → ℝ) :
    1 * orderTerm (f 0) (f 1) 4 0 2 + (-6) * orderTerm (f 0) (f 1) 2 2 2 + 1 * orderTerm (f 0) (f 1) 0 4 2 = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := pFour_exponents
  have h := congrArg (eval f) mvLaplacian_pFour
  rw [pFour, DiscretePolynomial.mvLaplacian_add, DiscretePolynomial.mvLaplacian_add, map_add, map_add,
    eval_mvLaplacian_monomial_eq_orderTerm, eval_mvLaplacian_monomial_eq_orderTerm,
    eval_mvLaplacian_monomial_eq_orderTerm, e1, e2, e3, e4, e5, e6, map_zero] at h
  linear_combination h / 6

/-- Solution lines 505-510: with `E U_i⁴ = 1/5` and `E U_1² U_2² = E U_1² E U_2² = 1/9`, the fourth-order terms of
`E p(x + r U)` are `r⁴ (1/5 - 6/9 + 1/5)`. -/
theorem pFour_orderTerm_four (x0 x1 : ℝ) :
    1 * orderTerm x0 x1 4 0 4 + (-6) * orderTerm x0 x1 2 2 4 + 1 * orderTerm x0 x1 0 4 4 = 1 / 5 - 6 / 9 + 1 / 5 := by
  simp only [orderTerm, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, uMoment_zero, uMoment_one,
    uMoment_two, uMoment_three, uMoment_four]
  norm_num [Nat.choose]

/-- `x.square-mu-harmonic`, third part (solution lines 503-511): for `p = Re((x_1 + i x_2)⁴) = x_1⁴ - 6x_1²x_2² + x_2⁴`,
in the averaged expansion the first- and third-order terms vanish (`orderTerm_one`, `orderTerm_three`), the
second-order terms cancel since `p` is harmonic (`pFour_orderTerm_two`), and the fourth-order terms give
`E p(x + r U) = p(x) + r⁴(1/5 - 6/9 + 1/5) = p(x) - (4/15) r⁴` (`pFour_orderTerm_four`); there are no terms of order
five or more (`orderTerm_eq_zero_of_lt`). -/
theorem integral_square_re_pow_four (x : EucSpace 2) (r : ℝ) :
    ∫ y, ((((((x + r • y) 0 : ℝ) : ℂ) + Complex.I * (((x + r • y) 1 : ℝ) : ℂ)) ^ 4).re) ∂squareMeasure =
      (x 0 ^ 4 - 6 * x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 4) - 4 / 15 * r ^ 4 := by
  have hexp : ∀ y : EucSpace 2,
      ((((((x + r • y) 0 : ℝ) : ℂ) + Complex.I * (((x + r • y) 1 : ℝ) : ℂ)) ^ 4).re) =
        eval (fun i => (x + r • y) i) pFour := fun y => by
    rw [re_add_I_mul_pow_four, eval_pFour]
  have hz : ∀ o, 4 < o → 1 * orderTerm (x 0) (x 1) 4 0 o + (-6) * orderTerm (x 0) (x 1) 2 2 o +
      1 * orderTerm (x 0) (x 1) 0 4 o = 0 := fun o ho => by
    rw [orderTerm_eq_zero_of_lt _ _ (by omega : 4 + 0 < o), orderTerm_eq_zero_of_lt _ _ (by omega : 2 + 2 < o),
      orderTerm_eq_zero_of_lt _ _ (by omega : 0 + 4 < o)]
    ring
  have h2 : 1 * orderTerm (x 0) (x 1) 4 0 2 + (-6) * orderTerm (x 0) (x 1) 2 2 2 +
      1 * orderTerm (x 0) (x 1) 0 4 2 = 0 := pFour_orderTerm_two (fun i => x i)
  simp only [hexp]
  rw [integral_square_pFour_orders]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, orderTerm_zero, orderTerm_one, orderTerm_three,
    h2, pFour_orderTerm_four, hz 5 (by norm_num), hz 6 (by norm_num),
    hz 7 (by norm_num), hz 8 (by norm_num)]
  ring

/-- `x.square-mu-harmonic`, third part: `p = Re((x_1 + i x_2)⁴)` is not `μ`-harmonic, the mean value identity failing
at `x = 0`, `r = 1` (solution line 511). -/
theorem integral_square_re_pow_four_ne :
    (∫ y, (((((((0 : EucSpace 2) + (1 : ℝ) • y) 0 : ℝ) : ℂ) +
        Complex.I * ((((0 : EucSpace 2) + (1 : ℝ) • y) 1 : ℝ) : ℂ)) ^ 4).re) ∂squareMeasure) ≠
      ((((((0 : EucSpace 2) 0 : ℝ) : ℂ)) + Complex.I * ((((0 : EucSpace 2) 1 : ℝ) : ℂ))) ^ 4).re := by
  rw [integral_square_re_pow_four 0 1, re_add_I_mul_pow_four]
  norm_num

end LaplacianGrowth.Continuum.MuHarmonic
