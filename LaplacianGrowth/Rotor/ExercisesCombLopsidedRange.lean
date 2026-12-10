import LaplacianGrowth.Rotor.CombDiamond
import LaplacianGrowth.Rotor.ExercisesCombLopsidedVolume
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The comb with lopsided cyclic orders (`x.comb-lopsided`): circuit times and range growth

`chapter-solutions.tex` (pin `65beea4`), lines 5435-5450. From the shape theorem (`lop_shape`) and the lattice-point
count (`lattice_count_tendsto`), `#A_n = Leb(K) n^d (1 + o(1))` (`lop_card_tendsto`). Then the circuit-time formula
`T(n) = 2 ∑_{k=1}^n (#A_k - 1)` (`eq:comb-circuit-time`, library `comb_circuits`) gives
`T(n) = 2/(d+1) Leb(K) n^{d+1} (1 + o(1))` by summing the asymptotics (`sum_pow_asymp`); for `T(n) ≤ t < T(n+1)`,
`A_n ⊆ R_t ⊆ A_{n+1}` (library `comb_range_sandwich`), and `#R_t / t^{d/(d+1)}` has the limit of
`#A_n / T(n)^{d/(d+1)}` (`lop_range_limit`, with the library's `comb_exists_index` and `comb_core`), which is
`((d+1)/2)^{d/(d+1)} Leb(K)^{1/(d+1)}` (`lop_const_identity`).
-/

namespace LaplacianGrowth

namespace CombLopsided

variable {d : ℕ}

open MeasureTheory Filter Topology Asymptotics
open scoped Pointwise

/-- A sum over `range (n + 1)` is the `0` term plus the sum over `Icc 1 n`. -/
theorem sum_range_succ_eq_Icc {M : Type*} [AddCommMonoid M] (u : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), u k = u 0 + ∑ k ∈ Finset.Icc 1 n, u k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rfl

/-- `∑_{k=1}^n k^d / n^{d+1} → 1/(d+1)` (library `cte_sum_pow`). -/
theorem sum_pow_div_tendsto (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ d) / (n : ℝ) ^ (d + 1)) atTop
      (𝓝 (1 / ((d : ℝ) + 1))) := by
  have hup : Tendsto (fun n : ℕ => 1 / ((d : ℝ) + 1) + 1 / (n : ℝ)) atTop (𝓝 (1 / ((d : ℝ) + 1) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) ^ (d + 1) := by positivity
    rw [le_div_iff₀ hn']
    have := (cte_sum_pow d n).1
    rw [div_eq_mul_inv] at this
    linarith [show 1 / ((d : ℝ) + 1) * (n : ℝ) ^ (d + 1) = (n : ℝ) ^ (d + 1) * ((d : ℝ) + 1)⁻¹ by ring]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn' : (0 : ℝ) < (n : ℝ) ^ (d + 1) := by positivity
    rw [div_le_iff₀ hn']
    have h2 := (cte_sum_pow d n).2
    have e : (1 / ((d : ℝ) + 1) + 1 / (n : ℝ)) * (n : ℝ) ^ (d + 1) =
        (n : ℝ) ^ (d + 1) / ((d : ℝ) + 1) + (n : ℝ) ^ d := by
      rw [pow_succ]; field_simp
    rw [e]; exact h2

/-- Solution lines 5436-5442, "summing these asymptotics" (FILL, first part of `sum_pow_asymp`): if
`a_k / k^d → c`, the error `a_k - c k^d = o(k^d)` sums to `o(∑_{k=1}^n k^d)` (`Asymptotics.IsLittleO.sum_range`), and
`∑_{k=1}^n k^d = O(n^{d+1})` (`sum_pow_div_tendsto`), so the summed error is `o(n^{d+1})`. -/
theorem sum_pow_err_tendsto (d : ℕ) (hd : 1 ≤ d) (a : ℕ → ℕ) (c : ℝ)
    (h : Tendsto (fun k : ℕ => (a k : ℝ) / (k : ℝ) ^ d) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, ((a k : ℝ) - c * (k : ℝ) ^ d)) / (n : ℝ) ^ (d + 1)) atTop
      (𝓝 0) := by
  set f : ℕ → ℝ := fun k => (a k : ℝ) - c * (k : ℝ) ^ d with hf
  set g : ℕ → ℝ := fun k => (k : ℝ) ^ d with hg
  -- `f = o(g)`
  have hfg : f =o[atTop] g := by
    rw [isLittleO_iff_tendsto']
    · have : Tendsto (fun k : ℕ => (a k : ℝ) / (k : ℝ) ^ d - c) atTop (𝓝 (c - c)) := h.sub tendsto_const_nhds
      rw [sub_self] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have : (0 : ℝ) < (k : ℝ) ^ d := by positivity
      simp only [hf, hg]
      field_simp
    · filter_upwards [eventually_gt_atTop 0] with k hk hgk
      exfalso
      have : (0 : ℝ) < (k : ℝ) ^ d := by positivity
      simp only [hg] at hgk
      linarith
  have hg0 : 0 ≤ g := fun k => by simp only [hg]; positivity
  have hgsum : Tendsto (fun n => ∑ i ∈ Finset.range n, g i) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨⌈b⌉₊ + 2, fun n hn => ?_⟩
    have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.2 (by omega)
    have h1 : g (n - 1) ≤ ∑ i ∈ Finset.range n, g i := Finset.single_le_sum (fun i _ => hg0 i) hmem
    have h2 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    have h3 : ((n - 1 : ℕ) : ℝ) ≤ g (n - 1) := by
      simp only [hg]
      calc ((n - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ ((n - 1 : ℕ) : ℝ) ^ d := pow_le_pow_right₀ h2 hd
    have h4 : b ≤ ((n - 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil b
      have : ((⌈b⌉₊ : ℕ) : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈b⌉₊ + 1 ≤ n - 1)
      linarith
    linarith
  -- the error sums to `o(∑ k^d)`, over `range (n + 1)` and then over `Icc 1 n`
  have hsum := (hfg.sum_range hg0 hgsum).comp_tendsto (tendsto_add_atTop_nat 1)
  have hg00 : g 0 = 0 := by simp only [hg]; push_cast; exact zero_pow (by omega)
  have hgI : (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), g i) = fun n => ∑ k ∈ Finset.Icc 1 n, g k := by
    funext n; rw [sum_range_succ_eq_Icc, hg00, zero_add]
  have hsumI : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =o[atTop] fun n => ∑ k ∈ Finset.Icc 1 n, g k := by
    have h1 : (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) =o[atTop] fun n => ∑ k ∈ Finset.Icc 1 n, g k := by
      rw [← hgI]; exact hsum
    have hgt : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, g k) atTop atTop := by
      rw [← hgI]; exact hgsum.comp (tendsto_add_atTop_nat 1)
    have h2 : (fun _ : ℕ => f 0) =o[atTop] fun n => ∑ k ∈ Finset.Icc 1 n, g k :=
      isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hgt))
    refine (h1.sub h2).congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
    simp only [sum_range_succ_eq_Icc]
    ring
  -- `∑ k^d = O(n^{d+1})`
  have hratio := sum_pow_div_tendsto d hd
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, g k) =O[atTop] fun n => (n : ℝ) ^ (d + 1) := by
    have h2 := (hratio.isBigO_one ℝ).mul (isBigO_refl (fun n : ℕ => (n : ℝ) ^ (d + 1)) atTop)
    refine h2.congr' ?_ (Eventually.of_forall fun n => one_mul _)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < (n : ℝ) ^ (d + 1) := by positivity
    simp only [hg]
    field_simp
  have herr : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, f k) / (n : ℝ) ^ (d + 1)) atTop (𝓝 0) :=
    (hsumI.trans_isBigO hO).tendsto_div_nhds_zero
  exact herr

/-- Solution lines 5436-5442, "summing these asymptotics" (FILL: the book does not spell it out): if
`a_k = c k^d (1 + o(1))`, then `2 ∑_{k=1}^n (a_k - 1) = 2/(d+1) c n^{d+1} (1 + o(1))`. The error `a_k - c k^d = o(k^d)`
sums to `o(∑ k^d)` (`Asymptotics.IsLittleO.sum_range`, in `sum_pow_err_tendsto`), `∑_{k=1}^n k^d ~ n^{d+1}/(d+1)`
(`sum_pow_div_tendsto`), and the `-1` terms are at most `n = o(n^{d+1})`. -/
theorem sum_pow_asymp (d : ℕ) (hd : 1 ≤ d) (a : ℕ → ℕ) (c : ℝ)
    (h : Tendsto (fun k : ℕ => (a k : ℝ) / (k : ℝ) ^ d) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ((2 * ∑ k ∈ Finset.Icc 1 n, (a k - 1) : ℕ) : ℝ) / (n : ℝ) ^ (d + 1)) atTop
      (𝓝 (2 / ((d : ℝ) + 1) * c)) := by
  set f : ℕ → ℝ := fun k => (a k : ℝ) - c * (k : ℝ) ^ d with hf
  set g : ℕ → ℝ := fun k => (k : ℝ) ^ d with hg
  have hratio := sum_pow_div_tendsto d hd
  -- the error `a_k - c k^d` sums to `o(n^{d+1})`
  have herr : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, f k) / (n : ℝ) ^ (d + 1)) atTop (𝓝 0) :=
    sum_pow_err_tendsto d hd a c h
  -- `∑ a_k / n^{d+1} → c/(d+1)`
  have hmain : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) / (n : ℝ) ^ (d + 1)) atTop
      (𝓝 (c * (1 / ((d : ℝ) + 1)))) := by
    have := (hratio.const_mul c).add herr
    rw [add_zero] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    have e : ∑ k ∈ Finset.Icc 1 n, (a k : ℝ) = c * ∑ k ∈ Finset.Icc 1 n, g k + ∑ k ∈ Finset.Icc 1 n, f k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hf, hg]
      ring
    simp only [hg] at e ⊢
    rw [e, add_div, mul_div_assoc]
  -- the `-1` terms
  have hn0 : Tendsto (fun n : ℕ => 2 * (n : ℝ) / (n : ℝ) ^ (d + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * (1 / (n : ℝ))) atTop (𝓝 (2 * 0)) :=
      tendsto_one_div_atTop_nhds_zero_nat.const_mul 2
    rw [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (d + 1) := pow_le_pow_right₀ h1n (by omega)
    have hn' : (0 : ℝ) < n := by linarith
    rw [div_le_iff₀ (by positivity)]
    have e : 2 * (1 / (n : ℝ)) * (n : ℝ) ^ (d + 1) = 2 * (n : ℝ) ^ d := by rw [pow_succ]; field_simp
    have hnd : (n : ℝ) ≤ (n : ℝ) ^ d := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ d := pow_le_pow_right₀ h1n hd
    rw [e]; linarith
  have hlow := ((hmain.const_mul 2).sub hn0)
  have hup := hmain.const_mul 2
  have hlim : 2 * (c * (1 / ((d : ℝ) + 1))) = 2 / ((d : ℝ) + 1) * c := by ring
  rw [sub_zero, hlim] at hlow
  rw [hlim] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0 : ℝ) < (n : ℝ) ^ (d + 1) := by positivity
    have hb : ∑ k ∈ Finset.Icc 1 n, (a k : ℝ) - n ≤ ((∑ k ∈ Finset.Icc 1 n, (a k - 1) : ℕ) : ℝ) := by
      push_cast
      have : ∀ k ∈ Finset.Icc 1 n, (a k : ℝ) - 1 ≤ ((a k - 1 : ℕ) : ℝ) := fun k _ => by
        have : (a k : ℝ) ≤ ((a k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : a k ≤ a k - 1 + 1)
        linarith
      have h2 := Finset.sum_le_sum this
      rw [Finset.sum_sub_distrib] at h2
      simpa using h2
    rw [mul_div_assoc', ← sub_div, div_le_div_iff_of_pos_right hp]
    push_cast at hb ⊢
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0 : ℝ) < (n : ℝ) ^ (d + 1) := by positivity
    have hb : ((∑ k ∈ Finset.Icc 1 n, (a k - 1) : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (a k : ℝ) := by
      push_cast
      exact Finset.sum_le_sum fun k _ => by exact_mod_cast Nat.sub_le (a k) 1
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hp]
    push_cast at hb ⊢
    linarith

/-- Solution lines 5443-5446: with `A_n ⊆ R_t ⊆ A_{n+1}` for `T(n) ≤ t < T(n+1)`, `#A_n / n^d → c0` and
`T(n) / n^{d+1} → c1 > 0`, the ratio `#R_t / t^{d/(d+1)}` tends to `c0 c1^{-d/(d+1)}`: the index `n(t)` with
`T(n) ≤ t < T(n+1)` is chosen by the library's `comb_exists_index`, and the limit is the library's `comb_core` (the
general form of `comb_squeeze`). -/
theorem lop_range_limit (d : ℕ) (hd : 1 ≤ d) (A T R : ℕ → ℕ) (N0 : ℕ) (c0 c1 : ℝ) (hc1 : 0 < c1)
    (hT : ∀ n, N0 ≤ n → T n < T (n + 1))
    (hsq : ∀ n t, N0 ≤ n → T n ≤ t → t < T (n + 1) → A n ≤ R t ∧ R t ≤ A (n + 1))
    (hA : Tendsto (fun n : ℕ => (A n : ℝ) / (n : ℝ) ^ d) atTop (𝓝 c0))
    (hTl : Tendsto (fun n : ℕ => (T n : ℝ) / (n : ℝ) ^ (d + 1)) atTop (𝓝 c1)) :
    Tendsto (fun t : ℕ => (R t : ℝ) / (t : ℝ) ^ ((d : ℝ) / (d + 1))) atTop
      (𝓝 (c0 * (c1⁻¹) ^ ((d : ℝ) / (d + 1)))) := by
  classical
  have hex := comb_exists_index T N0 hT
  have hex' : ∀ t, ∃ n, T N0 ≤ t → N0 ≤ n ∧ T n ≤ t ∧ t < T (n + 1) := by
    intro t
    by_cases ht : T N0 ≤ t
    · obtain ⟨n, hn⟩ := hex t ht
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose n hn using hex'
  have hmono : StrictMono (fun k => T (N0 + k)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have := hT (N0 + k) (Nat.le_add_right _ _)
    simpa [← add_assoc] using this
  have hn_tend : Tendsto n atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨T (N0 + K), fun t ht => ?_⟩
    have h0 : T N0 ≤ T (N0 + K) := by
      have := hmono.monotone (Nat.zero_le K)
      simpa using this
    obtain ⟨h1, h2, h3⟩ := hn t (le_trans h0 ht)
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h1
    have h4 : T (N0 + (j + 1)) ≤ T (N0 + K) := hmono.monotone (by omega)
    have h5 : n t + 1 = N0 + (j + 1) := by omega
    rw [h5] at h3
    omega
  exact comb_core d hd A T R n N0 c0 c1 hc1 hn_tend
    (fun t ht => by
      obtain ⟨h1, h2, h3⟩ := hn t ht
      exact ⟨h2, h3, hsq (n t) t h1 h2 h3⟩) hA hTl

/-- Solution lines 5446-5450: `Leb(K) · (2/(d+1) Leb(K))^{-d/(d+1)} = ((d+1)/2)^{d/(d+1)} Leb(K)^{1/(d+1)}`. -/
theorem lop_const_identity (d : ℕ) (L : ℝ) (hL : 0 < L) :
    L * ((2 / ((d : ℝ) + 1) * L)⁻¹) ^ ((d : ℝ) / (d + 1)) =
      (((d : ℝ) + 1) / 2) ^ ((d : ℝ) / (d + 1)) * L ^ ((1 : ℝ) / (d + 1)) := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [mul_inv, inv_div, Real.mul_rpow (by positivity) (inv_pos.2 hL).le, Real.inv_rpow hL.le]
  have e : L = L ^ ((d : ℝ) / (d + 1)) * L ^ ((1 : ℝ) / (d + 1)) := by
    rw [← Real.rpow_add hL]
    have : (d : ℝ) / (d + 1) + 1 / (d + 1) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hp : 0 < L ^ ((d : ℝ) / (d + 1)) := Real.rpow_pos_of_pos hL _
  set A := (((d : ℝ) + 1) / 2) ^ ((d : ℝ) / (d + 1))
  calc L * (A * (L ^ ((d : ℝ) / (d + 1)))⁻¹)
      = A * ((L ^ ((d : ℝ) / (d + 1)) * L ^ ((1 : ℝ) / (d + 1))) * (L ^ ((d : ℝ) / (d + 1)))⁻¹) := by
        rw [← e]; ring
    _ = A * L ^ ((1 : ℝ) / (d + 1)) := by field_simp

/-! ### `#A_n`, `T(n)` and the range, almost surely -/

/-- `Leb(K) > 0`. -/
theorem volume_lopK_pos (hd : 1 ≤ d) (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val)) :
    0 < (volume (lopK m)).toReal := by
  have hq : ∀ j b, 0 < lopQ m j b := fun j b => (lopQ_bounds m hb j b).1
  have hp : 0 < 1 / (d.factorial : ℝ) * ∏ j, ((lopQ m j true)⁻¹ + (lopQ m j false)⁻¹) := by
    refine mul_pos (by positivity) (Finset.prod_pos fun j _ => ?_)
    have := hq j true
    have := hq j false
    positivity
  rw [volume_lopK hd m hb, ENNReal.toReal_ofReal hp.le]
  exact hp

/-- Solution line 5435, at `t = c n`: `#(c n K ∩ ℤ^d) / n^d → c^d Leb(K)` (from `lattice_count_tendsto`). -/
theorem lattice_count_nat (hd : 1 ≤ d) (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val))
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => ({x : Fin d → ℤ | lopF m x ≤ c * n}.ncard : ℝ) / (n : ℝ) ^ d) atTop
      (𝓝 (c ^ d * (volume (lopK m)).toReal)) := by
  have ht : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have h := ((lattice_count_tendsto hd m hb).comp ht).const_mul (c ^ d)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, mul_pow]
  field_simp

/-- Almost surely every `{h ≤ n}` is finite (from `lop_ae_eventually` and `lop_squeeze_det`). -/
theorem lop_finite_ae (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (m : Fin d → Bool → ℕ)
    (hm : LopOffsets G m) :
    ∀ᵐ ρ ∂G.uniformRotorLaw, ∀ n : ℕ, {x : Fin d → ℤ | G.combLabel ρ x ≤ n}.Finite := by
  have hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val) := fun j s => ⟨(hm j s).1, (hm j s).2.1⟩
  filter_upwards [lop_ae_eventually hd G hG m hm] with ρ hρ
  obtain ⟨R, hR⟩ := hρ
  exact (lop_squeeze_det hd G m hb ρ R hR (1 / 2) (by norm_num) (by norm_num)).1

/-- Solution lines 5435-5436: since `#(tK ∩ ℤ^d) = Leb(K) t^d (1 + o(1))` and `ε` is arbitrary,
`#A_n = Leb(K) n^d (1 + o(1))` almost surely. The shape theorem `lop_shape` is used for `ε = 1/(k+2)`, all `k` at once. -/
theorem lop_card_tendsto (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (m : Fin d → Bool → ℕ)
    (hm : LopOffsets G m) :
    ∀ᵐ ρ ∂G.uniformRotorLaw, Tendsto (fun n : ℕ => ((G.circuitRange ρ 0 n).ncard : ℝ) / (n : ℝ) ^ d) atTop
      (𝓝 (volume (lopK m)).toReal) := by
  have hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val) := fun j s => ⟨(hm j s).1, (hm j s).2.1⟩
  set V := (volume (lopK m)).toReal with hV
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2) with he
  have he0 : ∀ k, 0 < e k := fun k => by simp only [he]; positivity
  have he1 : ∀ k, e k < 1 := fun k => by
    simp only [he]; rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have het : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hae : ∀ᵐ ρ ∂G.uniformRotorLaw, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (∀ x : Fin d → ℤ, (fun i => (x i : ℝ)) ∈ ((1 - e k) * n) • lopK m → x ∈ G.circuitRange ρ 0 n) ∧
      (∀ x ∈ G.circuitRange ρ 0 n, (fun i => (x i : ℝ)) ∈ ((1 + e k) * n) • lopK m) :=
    ae_all_iff.2 fun k => lop_shape hd G hG m hm (e k) (he0 k) (he1 k)
  filter_upwards [hae] with ρ hρ
  -- the squeeze for one `ε = e k`
  have hsq : ∀ k, ∀ᶠ n : ℕ in atTop,
      ({x : Fin d → ℤ | lopF m x ≤ (1 - e k) * n}.ncard : ℝ) ≤ (G.circuitRange ρ 0 n).ncard ∧
      ((G.circuitRange ρ 0 n).ncard : ℝ) ≤ ({x : Fin d → ℤ | lopF m x ≤ (1 + e k) * n}.ncard : ℝ) := by
    intro k
    filter_upwards [hρ k, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp : 0 < (1 + e k) * n := mul_pos (by linarith [he0 k]) hn0
    have hm' : 0 < (1 - e k) * n := mul_pos (by linarith [he1 k]) hn0
    have hup : G.circuitRange ρ 0 n ⊆ {x : Fin d → ℤ | lopF m x ≤ (1 + e k) * n} := fun x hx =>
      (mem_lopK_smul m hp x).1 (hn.2 x hx)
    have hfin : (G.circuitRange ρ 0 n).Finite := (lattice_finite hd m hb _).subset hup
    have hlo : {x : Fin d → ℤ | lopF m x ≤ (1 - e k) * n} ⊆ G.circuitRange ρ 0 n := fun x hx =>
      hn.1 x ((mem_lopK_smul m hm' x).2 hx)
    exact ⟨by exact_mod_cast Set.ncard_le_ncard hlo hfin,
      by exact_mod_cast Set.ncard_le_ncard hup (lattice_finite hd m hb _)⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    have hc : Tendsto (fun k => (1 - e k) ^ d * V) atTop (𝓝 ((1 - 0) ^ d * V)) :=
      ((tendsto_const_nhds.sub het).pow d).mul_const V
    rw [sub_zero, one_pow, one_mul] at hc
    obtain ⟨k, hk⟩ := (hc.eventually (lt_mem_nhds ha)).exists
    have hl := lattice_count_nat hd m hb (1 - e k) (by linarith [he1 k])
    filter_upwards [hl.eventually (lt_mem_nhds hk), hsq k, eventually_gt_atTop 0] with n h1 h2 hn
    have : (0 : ℝ) < (n : ℝ) ^ d := by positivity
    exact lt_of_lt_of_le h1 (div_le_div_of_nonneg_right h2.1 this.le)
  · intro b hb'
    have hc : Tendsto (fun k => (1 + e k) ^ d * V) atTop (𝓝 ((1 + 0) ^ d * V)) :=
      ((tendsto_const_nhds.add het).pow d).mul_const V
    rw [add_zero, one_pow, one_mul] at hc
    obtain ⟨k, hk⟩ := (hc.eventually (gt_mem_nhds hb')).exists
    have hl := lattice_count_nat hd m hb (1 + e k) (by linarith [he0 k])
    filter_upwards [hl.eventually (gt_mem_nhds hk), hsq k, eventually_gt_atTop 0] with n h1 h2 hn
    have : (0 : ℝ) < (n : ℝ) ^ d := by positivity
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right h2.2 this.le) h1

/-- Solution lines 5436-5442: `T(n) = 2 ∑_{k=1}^n (#A_k - 1)` (`eq:comb-circuit-time`, library `comb_circuits`) and,
summing the asymptotics of `#A_k` (`sum_pow_asymp`), `T(n) = 2/(d+1) Leb(K) n^{d+1} (1 + o(1))` almost surely. -/
theorem lop_time_tendsto (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (m : Fin d → Bool → ℕ)
    (hm : LopOffsets G m) :
    ∀ᵐ ρ ∂G.uniformRotorLaw, (∀ᶠ n : ℕ in atTop, G.circuitTime ρ 0 n < ⊤) ∧
      Tendsto (fun n : ℕ => ((G.circuitTime ρ 0 n).toNat : ℝ) / (n : ℝ) ^ (d + 1)) atTop
        (𝓝 (2 / ((d : ℝ) + 1) * (volume (lopK m)).toReal)) := by
  filter_upwards [lop_card_tendsto hd G hG m hm, lop_finite_ae hd G hG m hm] with ρ hA hF
  have hT : ∀ n, G.circuitTime ρ 0 n =
      ((2 * ∑ k ∈ Finset.Icc 1 n, ((G.circuitRange ρ 0 k).ncard - 1) : ℕ) : ℕ∞) := fun n =>
    (comb_circuits G hG ρ n (hF n)).2.2.2
  refine ⟨Eventually.of_forall fun n => by rw [hT n]; exact ENat.coe_lt_top _, ?_⟩
  refine (sum_pow_asymp d hd (fun k => (G.circuitRange ρ 0 k).ncard) _ hA).congr fun n => ?_
  rw [hT n, ENat.toNat_coe]

/-- Solution lines 5443-5450: almost surely `#R_t / t^{d/(d+1)} → ((d+1)/2)^{d/(d+1)} Leb(K)^{1/(d+1)}`, by
`A_n ⊆ R_t ⊆ A_{n+1}` for `T(n) ≤ t < T(n+1)` (library `comb_range_sandwich`), `lop_range_limit` and
`lop_const_identity`. -/
theorem lop_range_tendsto (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (m : Fin d → Bool → ℕ)
    (hm : LopOffsets G m) :
    ∀ᵐ ρ ∂G.uniformRotorLaw,
      Tendsto (fun t : ℕ => ((G.rotorRange ρ 0 t).ncard : ℝ) / (t : ℝ) ^ ((d : ℝ) / (d + 1))) atTop
        (𝓝 ((((d : ℝ) + 1) / 2) ^ ((d : ℝ) / (d + 1)) * (volume (lopK m)).toReal ^ ((1 : ℝ) / (d + 1)))) := by
  have hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val) := fun j s => ⟨(hm j s).1, (hm j s).2.1⟩
  have hV := volume_lopK_pos hd m hb
  filter_upwards [lop_card_tendsto hd G hG m hm, lop_time_tendsto hd G hG m hm, lop_finite_ae hd G hG m hm]
    with ρ hA hT hF
  obtain ⟨h1, h2⟩ := comb_range_sandwich hd G hG ρ hF
  have := lop_range_limit d hd (fun n => (G.circuitRange ρ 0 n).ncard) (fun n => (G.circuitTime ρ 0 n).toNat)
    (fun t => (G.rotorRange ρ 0 t).ncard) 0 _ _ (by positivity) (fun n _ => h1 n)
    (fun n t _ ha hb => h2 n t ha hb) hA hT.2
  rwa [lop_const_identity d _ hV] at this

/-- `x.comb-lopsided` (b) (solution lines 5375-5450): the shape theorem (`lop_shape`), the volume of `K`
(`volume_lopK`), the circuit times (`lop_time_tendsto`) and the range (`lop_range_tendsto`). -/
theorem lop_part_b (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (m : Fin d → Bool → ℕ)
    (hm : LopOffsets G m) :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᵐ ρ ∂G.uniformRotorLaw, ∀ᶠ n : ℕ in atTop,
        (∀ x : Fin d → ℤ, (fun i => (x i : ℝ)) ∈ ((1 - ε) * n) • lopK m → x ∈ G.circuitRange ρ 0 n) ∧
        (∀ x ∈ G.circuitRange ρ 0 n, (fun i => (x i : ℝ)) ∈ ((1 + ε) * n) • lopK m)) ∧
    volume (lopK m) = ENNReal.ofReal (1 / (d.factorial : ℝ) * ∏ j, ((lopQ m j true)⁻¹ + (lopQ m j false)⁻¹)) ∧
    (∀ᵐ ρ ∂G.uniformRotorLaw, (∀ᶠ n : ℕ in atTop, G.circuitTime ρ 0 n < ⊤) ∧
      Tendsto (fun n : ℕ => ((G.circuitTime ρ 0 n).toNat : ℝ) / (n : ℝ) ^ (d + 1)) atTop
        (𝓝 (2 / ((d : ℝ) + 1) * (volume (lopK m)).toReal))) ∧
    (∀ᵐ ρ ∂G.uniformRotorLaw,
      Tendsto (fun t : ℕ => ((G.rotorRange ρ 0 t).ncard : ℝ) / (t : ℝ) ^ ((d : ℝ) / (d + 1))) atTop
        (𝓝 ((((d : ℝ) + 1) / 2) ^ ((d : ℝ) / (d + 1)) * (volume (lopK m)).toReal ^ ((1 : ℝ) / (d + 1))))) :=
  ⟨fun ε h0 h1 => lop_shape hd G hG m hm ε h0 h1,
    volume_lopK hd m (fun j s => ⟨(hm j s).1, (hm j s).2.1⟩),
    lop_time_tendsto hd G hG m hm, lop_range_tendsto hd G hG m hm⟩
end CombLopsided

end LaplacianGrowth
