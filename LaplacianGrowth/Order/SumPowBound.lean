import Mathlib

/-!
# A sum of powers is at least a constant times the next power (`t.rotor-lowerbound-range-main`)

`chapter-rotor-basic.tex`, lines 1257-1262: "Comparing the sum with an integral gives a constant `c₂ = c₂(c, d) > 0` with
`W(r) ≥ c₂ r^{d+1}` for every integer `r ≥ 1`, and hence a constant `C = C(c, d)` with `W⁻¹(t) ≤ C t^{1/(d+1)}`."
-/

namespace LaplacianGrowth

/-- `∫_0^m x^d dx = m^{d+1}/(d+1)` for `d > 0`. -/
theorem sumPow_integral_rpow (d : ℝ) (hd : 0 < d) (m : ℕ) :
    ∫ x in (0:ℝ)..(m:ℝ), x ^ d = (m:ℝ) ^ (d + 1) / (d + 1) := by
  have hd1 : (0:ℝ) < d + 1 := by linarith
  rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow hd1.ne', sub_zero]

/-- Comparing the sum with the integral: `c ∑_{i<m} (i+1)^d ≥ c m^{d+1}/(d+1)` for `c ≥ 0`, `d > 0`. -/
theorem sumPow_sum_ge_integral (c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (w : ℕ → ℝ)
    (hw : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ d ≤ w n) (m : ℕ) :
    c * ((m : ℝ) ^ (d + 1) / (d + 1)) ≤ ∑ i ∈ Finset.range m, w (i + 1) := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ d) (Set.Icc 0 (0 + (m : ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow hx.1 hxy hd.le
  have h1 := hmono.integral_le_sum
  simp only [zero_add] at h1
  rw [sumPow_integral_rpow d hd m] at h1
  calc c * ((m : ℝ) ^ (d + 1) / (d + 1))
      ≤ c * ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ d := mul_le_mul_of_nonneg_left h1 hc
    _ = ∑ i ∈ Finset.range m, c * ((i + 1 : ℕ) : ℝ) ^ d := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range m, w (i + 1) := by
        apply Finset.sum_le_sum
        intro i _
        exact hw (i + 1) (by omega)

/-- If `w(0) ≥ 1` and `w(n) ≥ c n^d` for `n ≥ 1`, then `∑_{n<r} w(n) ≥ c₂ r^{d+1}` for `r ≥ 1`. -/
theorem exists_sum_ge_pow (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ w : ℕ → ℝ, 1 ≤ w 0 → (∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ d ≤ w n) →
      ∀ r : ℕ, 1 ≤ r → c₂ * (r : ℝ) ^ (d + 1) ≤ ∑ n ∈ Finset.range r, w n := by
  have hd1 : (0:ℝ) < d + 1 := by linarith
  have hK : (0:ℝ) < 2 ^ (d + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos : (0:ℝ) < min 1 (c / ((d + 1) * 2 ^ (d + 1))) :=
    lt_min one_pos (div_pos hc (mul_pos hd1 hK))
  refine ⟨min 1 (c / ((d + 1) * 2 ^ (d + 1))), hpos, ?_⟩
  intro w hw0 hw r hr
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · -- r = 1: the sum is just w 0 ≥ 1 ≥ c₂
    have hr1 : r = 1 := by omega
    subst hr1
    rw [Finset.sum_range_one, Nat.cast_one, Real.one_rpow, mul_one]
    exact le_trans (min_le_left _ _) hw0
  · -- r = m + 1 with m ≥ 1: sum = w 0 + ∑_{i<m} w(i+1), and m + 1 ≤ 2m
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hsum := sumPow_sum_ge_integral c d hc.le hd w hw m
    rw [Finset.sum_range_succ']
    have hmul : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
    have hpow : ((m + 1 : ℕ) : ℝ) ^ (d + 1) ≤ 2 ^ (d + 1) * (m : ℝ) ^ (d + 1) := by
      calc ((m + 1 : ℕ) : ℝ) ^ (d + 1) ≤ (2 * (m : ℝ)) ^ (d + 1) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hmul hd1.le
        _ = 2 ^ (d + 1) * (m : ℝ) ^ (d + 1) := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    have hc2le : min 1 (c / ((d + 1) * 2 ^ (d + 1))) ≤ c / ((d + 1) * 2 ^ (d + 1)) := min_le_right _ _
    have hc2nn : 0 ≤ min 1 (c / ((d + 1) * 2 ^ (d + 1))) := hpos.le
    have hP : 0 ≤ (m : ℝ) ^ (d + 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hd1ne : d + 1 ≠ 0 := hd1.ne'
    have hKne : (2:ℝ) ^ (d + 1) ≠ 0 := hK.ne'
    have key : c / ((d + 1) * 2 ^ (d + 1)) * (2 ^ (d + 1) * (m : ℝ) ^ (d + 1))
        = c * ((m : ℝ) ^ (d + 1) / (d + 1)) := by
      field_simp
    calc min 1 (c / ((d + 1) * 2 ^ (d + 1))) * ((m + 1 : ℕ) : ℝ) ^ (d + 1)
        ≤ min 1 (c / ((d + 1) * 2 ^ (d + 1))) * (2 ^ (d + 1) * (m : ℝ) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left hpow hc2nn
      _ ≤ c / ((d + 1) * 2 ^ (d + 1)) * (2 ^ (d + 1) * (m : ℝ) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_right hc2le (mul_nonneg hK.le hP)
      _ = c * ((m : ℝ) ^ (d + 1) / (d + 1)) := key
      _ ≤ ∑ i ∈ Finset.range m, w (i + 1) := hsum
      _ ≤ ∑ i ∈ Finset.range m, w (i + 1) + w 0 := by linarith

/-- Inverting the bound: if `W(r) ≥ c₂ r^{d+1}` for `r ≥ 1`, the least `r` with `W(r) > t` is at most `C t^{1/(d+1)}`
for `t ≥ 1`. -/
theorem exists_inv_le_rpow (c₂ d : ℝ) (hc₂ : 0 < c₂) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℕ → ℕ, (∀ r : ℕ, 1 ≤ r → c₂ * (r : ℝ) ^ (d + 1) ≤ ((W r : ℕ) : ℝ)) →
      ∀ t : ℕ, 1 ≤ t → ((sInf {r : ℕ | t < W r} : ℕ) : ℝ) ≤ C * (t : ℝ) ^ (1 / (d + 1)) := by
  have hd1 : (0:ℝ) < d + 1 := by linarith
  have hs0 : (0:ℝ) < 1 / (d + 1) := one_div_pos.mpr hd1
  have hA : (0:ℝ) < c₂ ^ (1 / (d + 1)) := Real.rpow_pos_of_pos hc₂ _
  refine ⟨1 / c₂ ^ (1 / (d + 1)) + 1, add_pos (one_div_pos.mpr hA) one_pos, ?_⟩
  intro W hW t ht
  have ht1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  have htT : (1:ℝ) ≤ (t:ℝ) ^ (1 / (d + 1)) := Real.one_le_rpow ht1 hs0.le
  have htT0 : (0:ℝ) ≤ (t:ℝ) ^ (1 / (d + 1)) := by linarith
  have hprod : 0 ≤ 1 / c₂ ^ (1 / (d + 1)) * (t:ℝ) ^ (1 / (d + 1)) :=
    mul_nonneg (one_div_pos.mpr hA).le htT0
  rcases Nat.lt_or_ge (sInf {r : ℕ | t < W r}) 2 with h2 | h2
  · -- the least r is 0 or 1 (or the set is empty, sInf = 0): bounded by 1 ≤ t^{1/(d+1)} ≤ C t^{1/(d+1)}
    have h1 : ((sInf {r : ℕ | t < W r} : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : sInf {r : ℕ | t < W r} ≤ 1)
    nlinarith [hprod, h1, htT]
  · -- r₀ = sInf ≥ 2: r := r₀ - 1 ≥ 1 is not in the set, so W r ≤ t
    obtain ⟨r, hr⟩ : ∃ r, sInf {r' : ℕ | t < W r'} = r + 1 := ⟨sInf {r' : ℕ | t < W r'} - 1, by omega⟩
    have hr1 : 1 ≤ r := by omega
    have hnot : r ∉ {r' : ℕ | t < W r'} := Nat.notMem_of_lt_sInf (by omega)
    have hWr : W r ≤ t := by
      have hnot' := hnot
      simp only [Set.mem_setOf_eq, not_lt] at hnot'
      exact hnot'
    have hcr : c₂ * (r : ℝ) ^ (d + 1) ≤ (t : ℝ) := by
      have hlow := hW r hr1
      have hWt : ((W r : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hWr
      linarith
    have hr_pow : (r : ℝ) ^ (d + 1) ≤ (t : ℝ) / c₂ := by
      rw [le_div_iff₀ hc₂]
      linarith
    have hr_eq : ((r : ℝ) ^ (d + 1)) ^ (1 / (d + 1)) = (r : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg r), mul_one_div_cancel hd1.ne', Real.rpow_one]
    have hr_le : (r : ℝ) ≤ (t : ℝ) ^ (1 / (d + 1)) / c₂ ^ (1 / (d + 1)) := by
      calc (r : ℝ) = ((r : ℝ) ^ (d + 1)) ^ (1 / (d + 1)) := hr_eq.symm
        _ ≤ ((t : ℝ) / c₂) ^ (1 / (d + 1)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg r) _) hr_pow hs0.le
        _ = (t : ℝ) ^ (1 / (d + 1)) / c₂ ^ (1 / (d + 1)) :=
          Real.div_rpow (Nat.cast_nonneg t) hc₂.le _
    have hdiv : (t : ℝ) ^ (1 / (d + 1)) / c₂ ^ (1 / (d + 1))
        = 1 / c₂ ^ (1 / (d + 1)) * (t : ℝ) ^ (1 / (d + 1)) := by
      ring
    rw [hr]
    push_cast
    nlinarith [hr_le, hdiv, htT, hprod]

end LaplacianGrowth
