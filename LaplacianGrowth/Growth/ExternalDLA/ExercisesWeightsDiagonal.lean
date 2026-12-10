import LaplacianGrowth.Potential.Polya
import LaplacianGrowth.Potential.DiagonalPotential
import LaplacianGrowth.Potential.PotentialKernel
import LaplacianGrowth.Potential.ExternalHarmonicMeasure
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Topology.Algebra.Order.Field

/-!
# Harmonic measure of a diagonal segment (`x.diagonal-weights`)

`chapter-solutions.tex` at `65beea4`, solution of `x.diagonal-weights` (lines 3654-3716). With
`b_k = 4^{-k} C(2k, k)` (`Polya.bm k`), `ν_{k+1} = b_k b_{n-1-k}` and `z_j = (j - 1)(𝐞_1 + 𝐞_2)` (`zpt j`):

* `∏_{i=1}^k (i - 1/2) = k! b_k` (`prod_half`, line 3657).
* (a) The residue of `P` at the simple pole `k` is `b_k b_{n-1-k}` (`residue`, lines 3659-3663); partial fractions
  (`partial_fractions`, lines 3663-3670, through the Lagrange interpolation of the numerator at the poles); `s P(s) → 1`
  gives `∑_j ν_j = 1` (`sum_weights_eq_one`, lines 3671-3673).
* (b) `a((r+1)(𝐞_1+𝐞_2)) - a(r(𝐞_1+𝐞_2)) = 1/(π(2r+1))` for every integer `r` (`diag_step`, lines 3674-3684, from
  `l.diagonal-potential` and the evenness of `a`); `W(z_{i+1}) - W(z_i) = P(i - 1/2)/(2π) = 0` (`potential_step`,
  lines 3685-3697).
* (c) The weights are the harmonic measure from infinity of `{z_1, …, z_n}` (`harmonic_measure_diag`, lines 3699-3703,
  by the uniqueness of `l.external-harmonic-measure-exists`(a)); `(2k+1) b_k^2` is nonincreasing and `k b_k^2`
  nondecreasing (`bm_sq_upper`, `bm_sq_lower`), so `½(k+1)^{-1/2} ≤ b_k ≤ (k+1)^{-1/2}` (`bm_bounds_half`) and
  `ℋ(z_1) = b_{n-1}` is between `½ n^{-1/2}` and `n^{-1/2}` (`endpoint_bounds`, lines 3703-3715).
-/

open Finset Filter Topology Polynomial

namespace LaplacianGrowth.WeightsDiagonal

/-! ### The weights -/

/-- `b_{k+1} = b_k (2k+1)/(2k+2)`. -/
theorem bm_succ (k : ℕ) : Polya.bm (k + 1) = Polya.bm k * (2 * k + 1) / (2 * k + 2) := by
  have h : ((k : ℝ) + 1) * Nat.centralBinom (k + 1) = 2 * (2 * k + 1) * Nat.centralBinom k := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hk : (0 : ℝ) < k + 1 := by positivity
  have e : (Nat.centralBinom (k + 1) : ℝ) = 2 * (2 * k + 1) * Nat.centralBinom k / (k + 1) := by
    rw [eq_div_iff hk.ne']
    linarith
  have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  unfold Polya.bm
  rw [e, pow_succ]
  field_simp
  ring

/-- `(2k+2) b_{k+1} = (2k+1) b_k`. -/
theorem bm_succ' (k : ℕ) : (2 * (k : ℝ) + 2) * Polya.bm (k + 1) = (2 * k + 1) * Polya.bm k := by
  have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  rw [bm_succ, mul_div_assoc', mul_div_cancel_left₀ _ h2, mul_comm]

theorem bm_nonneg (k : ℕ) : 0 ≤ Polya.bm k := by
  unfold Polya.bm
  positivity

theorem bm_zero : Polya.bm 0 = 1 := by
  simp [Polya.bm]

/-- `∏_{i=1}^k (i - 1/2) = k! b_k` (line 3657). -/
theorem prod_half (k : ℕ) : ∏ i ∈ range k, ((i : ℝ) + 1 / 2) = k.factorial * Polya.bm k := by
  induction k with
  | zero => simp [bm_zero]
  | succ k ih =>
    have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    rw [prod_range_succ, ih, bm_succ, Nat.factorial_succ]
    push_cast
    field_simp

/-! ### (a) Partial fractions -/

/-- The numerator `∏_{r=0}^{n-2} (s - r - 1/2)` of `P` as a polynomial. -/
noncomputable def numPoly (n : ℕ) : ℝ[X] := Lagrange.nodal (range (n - 1)) (fun r : ℕ => (r : ℝ) + 1 / 2)

/-- The numerator at the pole `k` (with `n - 1 = k + m`), split at `r = k` (lines 3661-3662). -/
theorem num_at (k m : ℕ) :
    ∏ r ∈ range (k + m), ((k : ℝ) - ((r : ℝ) + 1 / 2)) =
      (k.factorial * Polya.bm k) * ((-1) ^ m * (m.factorial * Polya.bm m)) := by
  have h1 : ∏ r ∈ range k, ((k : ℝ) - ((r : ℝ) + 1 / 2)) = ∏ i ∈ range k, ((i : ℝ) + 1 / 2) := by
    rw [← prod_range_reflect (fun i : ℕ => (i : ℝ) + 1 / 2) k]
    refine prod_congr rfl fun r hr => ?_
    have hr' := mem_range.1 hr
    have h := congrArg (Nat.cast : ℕ → ℝ) (show k - 1 - r + r + 1 = k by omega)
    push_cast at h
    show (k : ℝ) - ((r : ℝ) + 1 / 2) = ((k - 1 - r : ℕ) : ℝ) + 1 / 2
    linarith
  have h2 : ∏ x ∈ range m, ((k : ℝ) - (((k + x : ℕ) : ℝ) + 1 / 2)) =
      (-1) ^ m * ∏ i ∈ range m, ((i : ℝ) + 1 / 2) := by
    rw [show ((-1 : ℝ)) ^ m = ∏ _i ∈ range m, (-1 : ℝ) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    push_cast
    ring
  rw [prod_range_add, h1, h2, prod_half, prod_half]

/-- The other factors of the denominator at the pole `k`: `∏_{l ≠ k} (k - l) = (-1)^{n-1-k} k! (n-1-k)!`
(line 3663). -/
theorem den_at (k m : ℕ) :
    ∏ j ∈ (range (k + 1 + m)).erase k, ((k : ℝ) - j) = k.factorial * ((-1) ^ m * m.factorial) := by
  classical
  set g : ℕ → ℝ := fun j => if j = k then 1 else (k : ℝ) - j with hg
  have he : ∏ j ∈ (range (k + 1 + m)).erase k, ((k : ℝ) - j) = ∏ j ∈ range (k + 1 + m), g j := by
    rw [← mul_prod_erase (range (k + 1 + m)) g (mem_range.2 (show k < k + 1 + m by omega))]
    have hgk : g k = 1 := by simp [g]
    rw [hgk, one_mul]
    exact prod_congr rfl fun j hj => by simp [g, ne_of_mem_erase hj]
  rw [he, prod_range_add, prod_range_succ]
  have h1 : ∏ j ∈ range k, g j = k.factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
      ← prod_range_reflect (fun i : ℕ => ((i + 1 : ℕ) : ℝ)) k]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    simp only [g, if_neg (show j ≠ k by omega)]
    have h := congrArg (Nat.cast : ℕ → ℝ) (show k - 1 - j + 1 + j = k by omega)
    push_cast at h ⊢
    linarith
  have h2 : ∏ x ∈ range m, g (k + 1 + x) = (-1) ^ m * m.factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
      show ((-1 : ℝ)) ^ m = ∏ _i ∈ range m, (-1 : ℝ) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    simp only [g, if_neg (show k + 1 + x ≠ k by omega)]
    push_cast
    ring
  rw [h1, h2]
  simp [g]

/-- The residue of `P` at `k` is `b_k b_{n-1-k}` (lines 3659-3663). -/
theorem residue (n k : ℕ) (hk : k < n) :
    Lagrange.nodalWeight (range n) (fun i : ℕ => (i : ℝ)) k * (numPoly n).eval (k : ℝ) =
      Polya.bm k * Polya.bm (n - 1 - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - 1 - k, by omega⟩
  rw [numPoly, Lagrange.nodalWeight, Lagrange.eval_nodal, prod_inv_distrib, show k + 1 + m - 1 = k + m by omega,
    num_at, den_at, Nat.add_sub_cancel_left]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((-1 : ℝ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero h1 (mul_ne_zero h3 h2))]
  ring

/-- (a), lines 3663-3670: `P(s) = ∑_{k=0}^{n-1} b_k b_{n-1-k}/(s - k)` away from the poles. -/
theorem partial_fractions (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (hs : ∀ k : ℕ, k < n → t ≠ k) :
    (∏ r ∈ range (n - 1), (t - r - 1 / 2)) / (∏ k ∈ range n, (t - k)) =
      ∑ k ∈ range n, Polya.bm k * Polya.bm (n - 1 - k) / (t - k) := by
  classical
  have hdeg : (numPoly n).degree < #(range n) := by
    rw [numPoly, Lagrange.degree_nodal, card_range, card_range]
    exact_mod_cast (show n - 1 < n by omega)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℝ)) (range n : Set ℕ) := fun a _ b _ h => Nat.cast_injective h
  have h1 : numPoly n = Lagrange.interpolate (range n) (fun i : ℕ => (i : ℝ)) (fun i => (numPoly n).eval (i : ℝ)) :=
    Lagrange.eq_interpolate hinj hdeg
  have h2 : (numPoly n).eval t = (∏ i ∈ range n, (t - i)) *
      ∑ i ∈ range n, Lagrange.nodalWeight (range n) (fun i : ℕ => (i : ℝ)) i * (t - i)⁻¹ * (numPoly n).eval (i : ℝ) := by
    have := Lagrange.eval_interpolate_not_at_node (fun i : ℕ => (numPoly n).eval (i : ℝ)) (s := range n)
      (v := fun i : ℕ => (i : ℝ)) (x := t) (fun i hi => hs i (mem_range.1 hi))
    rw [← h1, Lagrange.eval_nodal] at this
    exact this
  have hN : (numPoly n).eval t = ∏ r ∈ range (n - 1), (t - r - 1 / 2) := by
    rw [numPoly, Lagrange.eval_nodal]
    exact prod_congr rfl fun r _ => by
      show t - ((r : ℝ) + 1 / 2) = t - r - 1 / 2
      ring
  have hD : ∏ k ∈ range n, (t - k) ≠ 0 :=
    prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2 (hs k (mem_range.1 hk))
  rw [← hN, h2, mul_div_cancel_left₀ _ hD]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_right_comm, residue n k (mem_range.1 hk), div_eq_mul_inv]

/-- `(t - a)/(t - b) → 1` as `t → ∞`. -/
theorem tendsto_ratio (a b : ℝ) : Tendsto (fun t : ℝ => (t - a) / (t - b)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hc.sub (h0.const_mul a)).div (hc.sub (h0.const_mul b)) (by simp)
  simp only [mul_zero, sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 b)] with t ht
  have ht0 : t ≠ 0 := by
    have := le_max_left 0 b
    intro h
    linarith
  have htb : t - b ≠ 0 := by
    have := le_max_right 0 b
    intro h
    linarith
  have e1 : 1 - a * t⁻¹ = (t - a) / t := by rw [← div_eq_mul_inv, one_sub_div ht0]
  have e2 : 1 - b * t⁻¹ = (t - b) / t := by rw [← div_eq_mul_inv, one_sub_div ht0]
  show (1 - a * t⁻¹) / (1 - b * t⁻¹) = (t - a) / (t - b)
  rw [e1, e2, div_div_div_cancel_right₀ ht0]

/-- (a), lines 3671-3673: multiplying by `s` and letting `s → ∞`, `∑_j ν_j = 1`. -/
theorem sum_weights_eq_one (n : ℕ) (hn : 1 ≤ n) : ∑ k ∈ range n, Polya.bm k * Polya.bm (n - 1 - k) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hF : Tendsto (fun t : ℝ => ∑ k ∈ range (m + 1), Polya.bm k * Polya.bm (m - k) * ((t - 0) / (t - k))) atTop
      (𝓝 (∑ k ∈ range (m + 1), Polya.bm k * Polya.bm (m - k) * 1)) :=
    tendsto_finsetSum _ fun k _ => (tendsto_ratio 0 k).const_mul _
  have hG : Tendsto (fun t : ℝ => (∏ r ∈ range m, ((t - ((r : ℝ) + 1 / 2)) / (t - r))) * ((t - 0) / (t - m))) atTop
      (𝓝 ((∏ _r ∈ range m, (1 : ℝ)) * 1)) :=
    (tendsto_finsetProd _ fun r _ => tendsto_ratio _ _).mul (tendsto_ratio 0 m)
  rw [prod_const_one, one_mul] at hG
  simp only [mul_one] at hF
  have hEq : (fun t : ℝ => ∑ k ∈ range (m + 1), Polya.bm k * Polya.bm (m - k) * ((t - 0) / (t - k))) =ᶠ[atTop]
      (fun t : ℝ => (∏ r ∈ range m, ((t - ((r : ℝ) + 1 / 2)) / (t - r))) * ((t - 0) / (t - m))) := by
    filter_upwards [eventually_gt_atTop (m : ℝ)] with t ht
    have hs : ∀ k : ℕ, k < m + 1 → t ≠ k := fun k hk h => by
      have : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hk
      linarith
    have hpf := partial_fractions (m + 1) (by omega) t hs
    simp only [Nat.add_sub_cancel] at hpf
    have e1 : ∑ k ∈ range (m + 1), Polya.bm k * Polya.bm (m - k) * ((t - 0) / (t - k)) =
        t * ∑ k ∈ range (m + 1), Polya.bm k * Polya.bm (m - k) / (t - k) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have e2 : ∏ r ∈ range m, (t - ((r : ℝ) + 1 / 2)) = ∏ r ∈ range m, (t - r - 1 / 2) :=
      prod_congr rfl fun r _ => by ring
    rw [e1, ← hpf, prod_div_distrib, prod_range_succ, e2]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  exact tendsto_nhds_unique (hF.congr' hEq) hG

/-! ### (b) The potential of the weights is constant on the segment -/

theorem potentialKernel_diag_neg (u : ℤ) : potentialKernel 2 ![-u, -u] = potentialKernel 2 ![u, u] := by
  rw [← PotentialKernel.potentialKernel_neg ![u, u]]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Lines 3674-3684: `a((r+1)(𝐞_1+𝐞_2)) - a(r(𝐞_1+𝐞_2)) = 1/(π(2r+1))` for every integer `r`. -/
theorem diag_step (r : ℤ) :
    potentialKernel 2 ![r + 1, r + 1] - potentialKernel 2 ![r, r] = 1 / (Real.pi * (2 * r + 1)) := by
  rcases Int.eq_nat_or_neg r with ⟨t, rfl | rfl⟩
  · rw [Int.cast_natCast]
    exact (DiagonalPotential.diagonal_potential.2 t).1
  · cases t with
    | zero => simpa using (DiagonalPotential.diagonal_potential.2 0).1
    | succ s =>
      have h := (DiagonalPotential.diagonal_potential.2 s).1
      have e1 : (-((s + 1 : ℕ) : ℤ) + 1) = -(s : ℤ) := by push_cast; ring
      have e2 : ((-((s + 1 : ℕ) : ℤ) : ℤ) : ℝ) = -((s : ℝ) + 1) := by push_cast; ring
      have e3 : -((s + 1 : ℕ) : ℤ) = -((s : ℤ) + 1) := by push_cast; ring
      rw [e1, e2, e3, potentialKernel_diag_neg, potentialKernel_diag_neg,
        show 2 * -((s : ℝ) + 1) + 1 = -(2 * s + 1) by ring, mul_neg, div_neg, ← h]
      ring

/-- Lines 3685-3697: `W(z_{i+2}) - W(z_{i+1}) = P(i + 1/2)/(2π) = 0` for `i + 1 < n` (here `z_{k+1} = k(𝐞_1+𝐞_2)`). -/
theorem potential_step (n i : ℕ) (hi : i + 1 < n) :
    ∑ k ∈ range n, Polya.bm k * Polya.bm (n - 1 - k) * potentialKernel 2 ![(i : ℤ) + 1 - k, (i : ℤ) + 1 - k] =
      ∑ k ∈ range n, Polya.bm k * Polya.bm (n - 1 - k) * potentialKernel 2 ![(i : ℤ) - k, (i : ℤ) - k] := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hs : ∀ k : ℕ, k < n → ((i : ℝ) + 1 / 2) ≠ k := by
    intro k _ h
    have h2 : ((2 * (i : ℤ) + 1 : ℤ) : ℝ) = ((2 * (k : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    have := Int.cast_injective h2
    omega
  have hpf := partial_fractions n (by omega) ((i : ℝ) + 1 / 2) hs
  have hnum : ∏ r ∈ range (n - 1), ((i : ℝ) + 1 / 2 - r - 1 / 2) = 0 :=
    prod_eq_zero (mem_range.2 (show i < n - 1 by omega)) (by ring)
  rw [hnum, zero_div] at hpf
  calc ∑ k ∈ range n, (Polya.bm k * Polya.bm (n - 1 - k) *
          potentialKernel 2 ![(i : ℤ) + 1 - k, (i : ℤ) + 1 - k] -
        Polya.bm k * Polya.bm (n - 1 - k) * potentialKernel 2 ![(i : ℤ) - k, (i : ℤ) - k])
      = ∑ k ∈ range n, Polya.bm k * Polya.bm (n - 1 - k) / ((i : ℝ) + 1 / 2 - k) * (1 / (2 * Real.pi)) := by
        refine sum_congr rfl fun k _ => ?_
        have e : (2 * (((i : ℤ) - k : ℤ) : ℝ) + 1) = 2 * ((i : ℝ) + 1 / 2 - k) := by
          push_cast
          ring
        rw [← mul_sub, show (i : ℤ) + 1 - k = ((i : ℤ) - k) + 1 by ring, diag_step, e]
        simp only [div_eq_mul_inv, mul_inv]
        ring
    _ = 0 := by rw [← sum_mul, ← hpf, zero_mul]

/-- (b): `W(z_{i+1}) = W(z_1)` for `i < n` (here `z_{k+1} = k(𝐞_1+𝐞_2)`). -/
theorem potential_const (n : ℕ) : ∀ i, i < n →
    ∑ k ∈ range n, Polya.bm k * Polya.bm (n - 1 - k) * potentialKernel 2 ![(i : ℤ) - k, (i : ℤ) - k] =
      ∑ k ∈ range n, Polya.bm k * Polya.bm (n - 1 - k) * potentialKernel 2 ![(0 : ℤ) - k, (0 : ℤ) - k] := by
  intro i
  induction i with
  | zero => intro _; simp only [Nat.cast_zero]
  | succ i ih =>
    intro hi
    rw [← ih (by omega), ← potential_step n i hi]
    push_cast
    rfl

/-! ### (c) The harmonic measure from infinity of the segment -/

/-- `z_j = (j - 1)(𝐞_1 + 𝐞_2)`. -/
def zpt (j : ℕ) : Fin 2 → ℤ := ![(j : ℤ) - 1, (j : ℤ) - 1]

theorem zpt_injective : Function.Injective zpt := fun i j h => by
  simpa [zpt] using congrFun h 0

theorem zpt_one : zpt 1 = 0 := by
  ext i
  fin_cases i <;> simp [zpt]

theorem zpt_sub (i k : ℕ) (hi : 1 ≤ i) : zpt i - zpt (k + 1) = ![((i - 1 : ℕ) : ℤ) - k, ((i - 1 : ℕ) : ℤ) - k] := by
  ext l
  fin_cases l <;> simp [zpt] <;> omega

theorem sum_Icc_eq (n : ℕ) (f : ℕ → ℝ) : ∑ j ∈ Icc 1 n, f j = ∑ k ∈ range n, f (k + 1) := by
  refine sum_nbij' (fun j => j - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_Icc, mem_range] at ha ⊢
    omega
  · intro a ha
    simp only [mem_Icc, mem_range] at ha ⊢
    omega
  · intro a ha
    simp only [mem_Icc] at ha
    show a - 1 + 1 = a
    omega
  · intro a _
    show a + 1 - 1 = a
    omega
  · intro a ha
    simp only [mem_Icc] at ha
    show f a = f (a - 1 + 1)
    rw [Nat.sub_add_cancel ha.1]

/-- (a) in the indexing `j = 1, …, n`: `∑_{j=1}^n b_{j-1} b_{n-j} = 1`. -/
theorem sum_Icc_weights (n : ℕ) (hn : 1 ≤ n) : ∑ j ∈ Icc 1 n, Polya.bm (j - 1) * Polya.bm (n - j) = 1 := by
  rw [sum_Icc_eq, ← sum_weights_eq_one n hn]
  exact sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel, show n - (k + 1) = n - 1 - k by omega]

/-- (b) in the indexing `j = 1, …, n`: `W(z_i) = ∑_j b_{j-1} b_{n-j} a(z_i - z_j)` is the same for `1 ≤ i ≤ n`. -/
theorem potential_const_zpt (n : ℕ) : ∃ c : ℝ, ∀ i ∈ Icc 1 n,
    ∑ j ∈ Icc 1 n, Polya.bm (j - 1) * Polya.bm (n - j) * potentialKernel 2 (zpt i - zpt j) = c := by
  refine ⟨∑ k ∈ range n, Polya.bm k * Polya.bm (n - 1 - k) * potentialKernel 2 ![(0 : ℤ) - k, (0 : ℤ) - k],
    fun i hi => ?_⟩
  have hi1 := (mem_Icc.1 hi).1
  rw [sum_Icc_eq, ← potential_const n (i - 1) (by have := (mem_Icc.1 hi).2; omega)]
  exact sum_congr rfl fun k _ => by
    rw [Nat.add_sub_cancel, show n - (k + 1) = n - 1 - k by omega, zpt_sub i k hi1]

/-- (c), lines 3699-3703: `ℋ_L(z_j) = b_{j-1} b_{n-j}`, by the uniqueness in `l.external-harmonic-measure-exists`(a). -/
theorem harmonic_measure_diag (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : j ∈ Icc 1 n) :
    extHarmonicMeasure (((Icc 1 n).image zpt : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) (zpt j) =
      Polya.bm (j - 1) * Polya.bm (n - j) := by
  classical
  have hKne : ((Icc 1 n).image zpt).Nonempty := ⟨zpt 1, mem_image_of_mem _ (mem_Icc.2 ⟨le_rfl, hn⟩)⟩
  obtain ⟨⟨-, -, -, -, huniq⟩, -⟩ := ExternalHarmonicMeasure.external_harmonic_measure_exists _ hKne
  let w : ℕ → ℝ := fun i => Polya.bm (i - 1) * Polya.bm (n - i)
  let ν : (Fin 2 → ℤ) → ℝ := fun x => ∑ i ∈ Icc 1 n, if x = zpt i then w i else 0
  have hν : ∀ i ∈ Icc 1 n, ν (zpt i) = w i := by
    intro i hi
    simp only [ν, zpt_injective.eq_iff]
    rw [sum_ite_eq, if_pos hi]
  have hsum : ∑ z ∈ (Icc 1 n).image zpt, ν z = 1 := by
    rw [sum_image zpt_injective.injOn, sum_congr rfl hν]
    exact sum_Icc_weights n hn
  have hconst : ∃ c : ℝ, ∀ x ∈ (Icc 1 n).image zpt,
      ∑ v ∈ (Icc 1 n).image zpt, ν v * potentialKernel 2 (x - v) = c := by
    obtain ⟨c, hc⟩ := potential_const_zpt n
    refine ⟨c, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [sum_image zpt_injective.injOn, sum_congr rfl fun i' hi' => by rw [hν i' hi'], ← hc i hi]
  have hnn : ∀ z ∈ (Icc 1 n).image zpt, 0 ≤ ν z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    rw [hν i hi]
    exact mul_nonneg (bm_nonneg _) (bm_nonneg _)
  rw [← huniq ν hnn hsum hconst (zpt j) (mem_image_of_mem _ hj), hν j hj]

/-- Line 3705: `(2k+1) b_k^2 ≤ (2·0+1) b_0^2 = 1`, the sequence being nonincreasing. -/
theorem bm_sq_upper (k : ℕ) : (2 * (k : ℝ) + 1) * Polya.bm k ^ 2 ≤ 1 := by
  induction k with
  | zero => simp [bm_zero]
  | succ k ih =>
    have e := bm_succ' k
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    set x := Polya.bm k
    set y := Polya.bm (k + 1)
    have h1 : (2 * (k : ℝ) + 2) ^ 2 * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * y ^ 2) ≤ (2 * (k : ℝ) + 2) ^ 2 * 1 := by
      calc (2 * (k : ℝ) + 2) ^ 2 * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * y ^ 2)
          = (2 * (k : ℝ) + 3) * (2 * k + 1) * ((2 * (k : ℝ) + 1) * x ^ 2) := by
            push_cast
            linear_combination (2 * (k : ℝ) + 3) * ((2 * k + 2) * y + (2 * k + 1) * x) * e
        _ ≤ (2 * (k : ℝ) + 3) * (2 * k + 1) * 1 := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ (2 * (k : ℝ) + 2) ^ 2 * 1 := by nlinarith
    exact le_of_mul_le_mul_left h1 (by positivity)

/-- Line 3705: `k b_k^2` is nondecreasing. -/
theorem bm_sq_mono (k : ℕ) : (k : ℝ) * Polya.bm k ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * Polya.bm (k + 1) ^ 2 := by
  have e := bm_succ' k
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  set x := Polya.bm k
  set y := Polya.bm (k + 1)
  have h1 : (2 * (k : ℝ) + 2) ^ 2 * ((k : ℝ) * x ^ 2) ≤ (2 * (k : ℝ) + 2) ^ 2 * (((k + 1 : ℕ) : ℝ) * y ^ 2) := by
    have e2 : (2 * (k : ℝ) + 2) ^ 2 * (((k + 1 : ℕ) : ℝ) * y ^ 2) = ((k : ℝ) + 1) * ((2 * k + 1) ^ 2 * x ^ 2) := by
      push_cast
      linear_combination ((k : ℝ) + 1) * ((2 * k + 2) * y + (2 * k + 1) * x) * e
    rw [e2]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ k + 1 by linarith) (sq_nonneg x)]
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- Lines 3706-3711: `1/4 = 1·b_1^2 ≤ k b_k^2` for `k ≥ 1`. -/
theorem bm_sq_lower (k : ℕ) (hk : 1 ≤ k) : 1 / 4 ≤ (k : ℝ) * Polya.bm k ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have := bm_succ 0
    rw [bm_zero] at this
    rw [this]
    norm_num
  | succ k _ ih => exact ih.trans (bm_sq_mono k)

/-- Line 3713: `½(k+1)^{-1/2} ≤ b_k ≤ (k+1)^{-1/2}`. -/
theorem bm_bounds_half (k : ℕ) :
    1 / 2 / Real.sqrt ((k : ℝ) + 1) ≤ Polya.bm k ∧ Polya.bm k ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hy : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  have hy2 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hb := bm_nonneg k
  have hby : 0 ≤ Polya.bm k * Real.sqrt ((k : ℝ) + 1) := mul_nonneg hb hy.le
  have hsq : (Polya.bm k * Real.sqrt ((k : ℝ) + 1)) ^ 2 = Polya.bm k ^ 2 * ((k : ℝ) + 1) := by
    rw [mul_pow, hy2]
  have hup := bm_sq_upper k
  have hlow : 1 / 4 ≤ Polya.bm k ^ 2 * ((k : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      norm_num [bm_zero]
    · have := bm_sq_lower k hpos
      nlinarith [sq_nonneg (Polya.bm k)]
  have h1 : (Polya.bm k * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ 1 := by
    rw [hsq]
    nlinarith [mul_nonneg hk (sq_nonneg (Polya.bm k))]
  have h2 : 1 / 4 ≤ (Polya.bm k * Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
    rw [hsq]
    exact hlow
  constructor
  · rw [div_le_iff₀ hy]
    nlinarith
  · rw [le_div_iff₀ hy]
    nlinarith

/-- (c), lines 3714-3715: `ℋ_L(z_1) = b_{n-1}` lies between `½ n^{-1/2}` and `n^{-1/2}`. -/
theorem endpoint_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 / 2 / Real.sqrt n ≤ extHarmonicMeasure (((Icc 1 n).image zpt : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) 0 ∧
      extHarmonicMeasure (((Icc 1 n).image zpt : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) 0 ≤ 1 / Real.sqrt n := by
  rw [← zpt_one, harmonic_measure_diag n hn 1 (mem_Icc.2 ⟨le_rfl, hn⟩), Nat.sub_self, bm_zero, one_mul]
  have e : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    have := Nat.sub_add_cancel hn
    exact_mod_cast this
  have := bm_bounds_half (n - 1)
  rw [e] at this
  exact this

end LaplacianGrowth.WeightsDiagonal
