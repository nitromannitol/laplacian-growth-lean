import LaplacianGrowth.Continuum.ExercisesElementaryCircleMax
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Complex.BigOperators

/-!
# The product of the distances to `n` points of the unit circle (Exercise `x.circleproduct`)

Book: `chapter-continuous-potential-theory.tex`, Exercise `x.circleproduct` (line 2665); solution in
`chapter-solutions.tex`, lines 1129-1150 (book pin `65beea4`). The unit circle of `ℝ²` is the unit circle of `ℂ`, and
`p(z) = ∏_{k=1}^n (z - z_k)` (line 1130) is the polynomial `∏ k, (X - C (z k))`.

* (a), lines 1132-1135. "We may assume that `p(0) = 1`, since `|p(0)| = ∏_k |z_k| = 1` and a common rotation of the
  points and of `z` does not change `|p(z)|`": `exists_of_normalized`. "Applying the maximum principle to the real
  part of `p`, which has value `1` at the origin, there is a point `z` on the unit circle with `Re p(z) ≥ 1`":
  `exists_one_le_re_eval` (file `ExercisesElementaryCircleMax`: `Re p` is harmonic, and the maximum principle is
  `minimumPrinciple_attained` on the unit disk).
* (b), lines 1137-1145. "`(1/n) ∑_{j=0}^{n-1} p(e^{2πij/n}) = 2`, since the leading and constant coefficients of `p`
  are both `1` and all intermediate powers average to zero": `sum_pow_primitiveRoot` and
  `sum_eval_primitiveRoot`; "at least one of the terms in the average has real part at least `2`":
  `exists_two_le_re_eval`.
* (c), lines 1147-1149. "Pick `z_k` to be the `n`-th roots of unity, so that `p(z) = z^n - 1`, whose modulus is at
  most `2` on the unit circle, with equality when `z^n = -1`": `prod_sub_pow_primitiveRoot`,
  `prod_norm_sub_primitiveRoot_eq_two`, `exists_pow_eq_neg_one`, `rootsOfUnity_prod_norm_sub_sharp`,
  `prod_norm_sub_rootsOfUnity_le`.
-/

open Finset

namespace LaplacianGrowth.Continuum.ExercisesElementary

/-! ### The polynomial `p` of the solution -/

section Poly

variable {n : ℕ} (z : Fin n → ℂ)

/-- `p(w) = ∏_k (w - z_k)` (solution of `x.circleproduct`, line 1130). -/
theorem eval_prod_X_sub_C (w : ℂ) :
    (∏ k, (Polynomial.X - Polynomial.C (z k))).eval w = ∏ k, (w - z k) := by
  simp [Polynomial.eval_prod]

/-- `p` is monic. -/
theorem monic_prod_X_sub_C : (∏ k, (Polynomial.X - Polynomial.C (z k))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (z k)

/-- `p` has degree `n`. -/
theorem natDegree_prod_X_sub_C : (∏ k, (Polynomial.X - Polynomial.C (z k))).natDegree = n := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (z k)]
  simp

/-- `|p(w)| = ∏_k |w - z_k|`. -/
theorem norm_eval_prod_X_sub_C (w : ℂ) :
    ‖(∏ k, (Polynomial.X - Polynomial.C (z k))).eval w‖ = ∏ k, ‖w - z k‖ := by
  rw [eval_prod_X_sub_C, norm_prod]

end Poly

/-! ### Part (a) -/

/-- Solution of `x.circleproduct` (a), lines 1132-1133 ("we may assume that `p(0) = 1`, since
`|p(0)| = ∏_k |z_k| = 1` and a common rotation of the points and of `z` does not change `|p(z)|`"): a lower bound
`c` for `max_{|w| = 1} ∏_k |w - z_k|` that holds for all points of the unit circle with `p(0) = ∏_k (-z_k) = 1` holds
for all points of the unit circle. FILL: the rotation is the multiplication by `u` with `u^n = p(0)⁻¹`. -/
theorem exists_of_normalized {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (H : ∀ z : Fin n → ℂ, (∀ k, ‖z k‖ = 1) → ∏ k, (-z k) = 1 → ∃ w : ℂ, ‖w‖ = 1 ∧ c ≤ ∏ k, ‖w - z k‖)
    (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ = 1) : ∃ w : ℂ, ‖w‖ = 1 ∧ c ≤ ∏ k, ‖w - z k‖ := by
  have ha1 : ‖∏ k, (-z k)‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun k _ => by rw [norm_neg, hz k]
  have ha0 : ∏ k, (-z k) ≠ 0 := fun h => by
    rw [h, norm_zero] at ha1
    exact zero_ne_one ha1
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (∏ k, (-z k))⁻¹ (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hu1 : ‖u‖ = 1 := by
    have h : ‖u‖ ^ n = 1 := by rw [← norm_pow, hu, norm_inv, ha1, inv_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) (by omega)).1 h
  have hu0 : u ≠ 0 := fun h => by
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  have hprod : ∏ k, (-(u * z k)) = 1 := by
    have hneg : ∀ k, -(u * z k) = u * -z k := fun k => (mul_neg u (z k)).symm
    simp only [hneg]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hu]
    exact inv_mul_cancel₀ ha0
  obtain ⟨w', hw', hc⟩ := H (fun k => u * z k) (fun k => by rw [norm_mul, hu1, hz k, one_mul]) hprod
  refine ⟨u⁻¹ * w', by rw [norm_mul, norm_inv, hu1, hw', inv_one, one_mul], ?_⟩
  have hk : ∀ k, ‖u⁻¹ * w' - z k‖ = ‖w' - u * z k‖ := fun k => by
    have h : w' - u * z k = u * (u⁻¹ * w' - z k) := by rw [mul_sub, mul_inv_cancel_left₀ hu0]
    rw [h, norm_mul, hu1, one_mul]
  simp only [hk]
  exact hc

/-- `x.circleproduct` (a) (solution lines 1132-1135): for points `z_1, …, z_n` of the unit circle, `n ≥ 1`, there is
a point `w` of the unit circle with `∏_k |w - z_k| ≥ 1`. After the normalization `p(0) = 1` (`exists_of_normalized`),
the maximum principle for `Re p` gives `w` with `Re p(w) ≥ 1` (`exists_one_le_re_eval`, in
`LaplacianGrowth.Continuum.ExercisesElementaryCircleMax`), "hence `|p(w)| ≥ 1`". -/
theorem exists_one_le_prod_norm_sub {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ 1 ≤ ∏ k, ‖w - z k‖ := by
  refine exists_of_normalized hn 1 (fun z _ hz1 => ?_) z hz
  have h0 : (∏ k, (Polynomial.X - Polynomial.C (z k))).eval 0 = 1 := by
    rw [eval_prod_X_sub_C]
    simp only [zero_sub]
    exact hz1
  obtain ⟨w, hw, hre⟩ := exists_one_le_re_eval _ h0
  refine ⟨w, hw, ?_⟩
  calc (1 : ℝ) ≤ ((∏ k, (Polynomial.X - Polynomial.C (z k))).eval w).re := hre
    _ ≤ ‖(∏ k, (Polynomial.X - Polynomial.C (z k))).eval w‖ := Complex.re_le_norm _
    _ = ∏ k, ‖w - z k‖ := norm_eval_prod_X_sub_C z w

/-! ### Part (b) -/

/-- Solution of `x.circleproduct` (b), line 1143 ("all intermediate powers average to zero"): for a primitive `n`-th
root of unity `ζ`, `∑_{j=0}^{n-1} (ζ^j)^m` is `n` if `n` divides `m`, and `0` otherwise. -/
theorem sum_pow_primitiveRoot {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (m : ℕ) :
    ∑ j ∈ Finset.range n, (ζ ^ j) ^ m = if n ∣ m then (n : ℂ) else 0 := by
  rw [Finset.sum_congr rfl fun j _ => pow_right_comm ζ j m]
  split_ifs with hdvd
  · have h1 : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).2 hdvd
    simp [h1]
  · have h1 : ζ ^ m ≠ 1 := fun h => hdvd ((hζ.pow_eq_one_iff_dvd m).1 h)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

/-- Solution of `x.circleproduct` (b), lines 1138-1143: for a monic polynomial `p` of degree `n ≥ 1` with constant
coefficient `1` and a primitive `n`-th root of unity `ζ`, `∑_{j=0}^{n-1} p(ζ^j) = 2n` ("the leading and constant
coefficients of `p` are both `1` and all intermediate powers average to zero"). -/
theorem sum_eval_primitiveRoot {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (P : Polynomial ℂ)
    (hmonic : P.Monic) (hdeg : P.natDegree = n) (h0 : P.coeff 0 = 1) :
    ∑ j ∈ Finset.range n, P.eval (ζ ^ j) = 2 * n := by
  have hn1 : P.coeff n = 1 := by
    rw [← hdeg]
    exact hmonic.coeff_natDegree
  simp only [Polynomial.eval_eq_sum_range, hdeg]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_pow_primitiveRoot hζ]
  rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
  · rw [if_pos (dvd_zero n), if_pos (dvd_refl n), h0, hn1]
    ring
  · intro m hm hm0
    rw [if_neg fun hd => hm0 (Nat.eq_zero_of_dvd_of_lt hd (Finset.mem_range.1 hm)), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- Solution of `x.circleproduct` (b), lines 1143-1145: a monic polynomial `p` of degree `n ≥ 1` with constant
coefficient `1` has a point `w` of the unit circle (an `n`-th root of unity) with `Re p(w) ≥ 2` ("at least one of the
terms in the average has real part at least `2`"). -/
theorem exists_two_le_re_eval {n : ℕ} (hn : 1 ≤ n) (P : Polynomial ℂ) (hmonic : P.Monic) (hdeg : P.natDegree = n)
    (h0 : P.coeff 0 = 1) : ∃ w : ℂ, ‖w‖ = 1 ∧ 2 ≤ (P.eval w).re := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n (by omega)⟩
  have hsum := sum_eval_primitiveRoot hn hζ P hmonic hdeg h0
  by_contra hcon0
  have hcon : ∀ w : ℂ, ‖w‖ = 1 → (P.eval w).re < 2 := fun w hw => not_le.1 fun h => hcon0 ⟨w, hw, h⟩
  have hlt : ∑ j ∈ Finset.range n, (P.eval (ζ ^ j)).re < ∑ _j ∈ Finset.range n, (2 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega)) fun j _ =>
      hcon (ζ ^ j) (by rw [norm_pow, hζ.norm'_eq_one (by omega), one_pow])
  have hre := congrArg Complex.re hsum
  have h2n : (2 * (n : ℂ)).re = 2 * (n : ℝ) := by simp
  rw [Complex.re_sum, h2n] at hre
  rw [hre, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  linarith

/-- `x.circleproduct` (b) (solution lines 1137-1145): for points `z_1, …, z_n` of the unit circle, `n ≥ 1`, there is
a point `w` of the unit circle with `∏_k |w - z_k| ≥ 2`. -/
theorem exists_two_le_prod_norm_sub {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ 2 ≤ ∏ k, ‖w - z k‖ := by
  refine exists_of_normalized hn 2 (fun z _ hz1 => ?_) z hz
  have h0 : (∏ k, (Polynomial.X - Polynomial.C (z k))).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod_X_sub_C]
    simp only [zero_sub]
    exact hz1
  obtain ⟨w, hw, hre⟩ := exists_two_le_re_eval hn _ (monic_prod_X_sub_C z) (natDegree_prod_X_sub_C z) h0
  refine ⟨w, hw, ?_⟩
  calc (2 : ℝ) ≤ ((∏ k, (Polynomial.X - Polynomial.C (z k))).eval w).re := hre
    _ ≤ ‖(∏ k, (Polynomial.X - Polynomial.C (z k))).eval w‖ := Complex.re_le_norm _
    _ = ∏ k, ‖w - z k‖ := norm_eval_prod_X_sub_C z w

/-! ### Part (c) -/

/-- Solution of `x.circleproduct` (c), line 1147 ("pick `z_k` to be the `n`-th roots of unity, so that
`p(z) = z^n - 1`"): for a primitive `n`-th root of unity `ζ`, `∏_{k=0}^{n-1} (w - ζ^k) = w^n - 1`. From Mathlib's
factorization of `X^n - 1` over the `n`-th roots of unity, which are the powers `ζ^k`, `0 ≤ k < n`. -/
theorem prod_sub_pow_primitiveRoot {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (w : ℂ) :
    ∏ k : Fin n, (w - ζ ^ (k : ℕ)) = w ^ n - 1 := by
  classical
  have hinj : Function.Injective fun k : Fin n => ζ ^ (k : ℕ) := fun a b hab =>
    Fin.ext (hζ.pow_inj a.2 b.2 hab)
  have himg : (Finset.univ : Finset (Fin n)).image (fun k : Fin n => ζ ^ (k : ℕ)) =
      Polynomial.nthRootsFinset n (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      rw [Polynomial.mem_nthRootsFinset hn (1 : ℂ), ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset]
      exact le_of_eq (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
  have h := congrArg (Polynomial.eval w) (Polynomial.X_pow_sub_one_eq_prod hn hζ)
  rw [Polynomial.eval_prod, ← himg, Finset.prod_image fun a _ b _ hab => hinj hab] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C] at h
  exact h.symm

/-- Solution of `x.circleproduct` (c), lines 1148-1149 ("whose modulus is at most `2` on the unit circle, with equality
when `z^n = -1`"), the equality: for a primitive `n`-th root of unity `ζ` and `w^n = -1`,
`∏_k |w - ζ^k| = |w^n - 1| = 2`. -/
theorem prod_norm_sub_primitiveRoot_eq_two {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {w : ℂ}
    (hw : w ^ n = -1) : ∏ k : Fin n, ‖w - ζ ^ (k : ℕ)‖ = 2 := by
  rw [← norm_prod, prod_sub_pow_primitiveRoot hn hζ w, hw]
  norm_num

/-- FILL for the solution of `x.circleproduct` (c), line 1149: for `n ≥ 1` the point `w = e^{πi/n}` of the unit circle
has `w^n = -1`, so the equality case of line 1149 occurs. -/
theorem exists_pow_eq_neg_one {n : ℕ} (hn : 1 ≤ n) : ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ n = -1 := by
  refine ⟨Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  field_simp

/-- Solution of `x.circleproduct` (c), lines 1147-1149: for `n ≥ 1` the `n`-th roots of unity `z_k = e^{2πik/n}` are
points of the unit circle with `∏_k |w - z_k| = |w^n - 1| ≤ 2` at every point `w` of the unit circle ("pick `z_k` to be
the `n`-th roots of unity, so that `p(z) = z^n - 1`, whose modulus is at most `2` on the unit circle", FILL: the
triangle inequality), "with equality when `z^n = -1`" (`prod_norm_sub_primitiveRoot_eq_two`, at the point of
`exists_pow_eq_neg_one`). -/
theorem rootsOfUnity_prod_norm_sub_sharp {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : Fin n → ℂ, (∀ k, ‖z k‖ = 1) ∧ (∀ w : ℂ, ‖w‖ = 1 → ∏ k, ‖w - z k‖ ≤ 2) ∧
      ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ n = -1 ∧ ∏ k, ‖w - z k‖ = 2 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n (by omega)⟩
  refine ⟨fun k => ζ ^ (k : ℕ), fun k => ?_, fun w hw => ?_, ?_⟩
  · show ‖ζ ^ (k : ℕ)‖ = 1
    rw [norm_pow, hζ.norm'_eq_one (by omega), one_pow]
  · show ∏ k : Fin n, ‖w - ζ ^ (k : ℕ)‖ ≤ 2
    rw [← norm_prod, prod_sub_pow_primitiveRoot (by omega) hζ w]
    calc ‖w ^ n - 1‖ ≤ ‖w ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hw, one_pow, norm_one]; norm_num
  · obtain ⟨w, hw, hwn⟩ := exists_pow_eq_neg_one hn
    exact ⟨w, hw, hwn, prod_norm_sub_primitiveRoot_eq_two (by omega) hζ hwn⟩

/-- `x.circleproduct` (c) (solution lines 1147-1149): for `n ≥ 1` the `n`-th roots of unity are points of the unit
circle with `∏_k |w - z_k| ≤ 2` at every point `w` of the unit circle; the bound of `rootsOfUnity_prod_norm_sub_sharp`,
which also has the printed equality case. -/
theorem prod_norm_sub_rootsOfUnity_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : Fin n → ℂ, (∀ k, ‖z k‖ = 1) ∧ ∀ w : ℂ, ‖w‖ = 1 → ∏ k, ‖w - z k‖ ≤ 2 := by
  obtain ⟨z, hz, hle, -⟩ := rootsOfUnity_prod_norm_sub_sharp hn
  exact ⟨z, hz, hle⟩

end LaplacianGrowth.Continuum.ExercisesElementary
