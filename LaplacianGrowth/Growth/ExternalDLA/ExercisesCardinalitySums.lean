import LaplacianGrowth.Growth.ExternalDLA.HighDimLawler
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# `x.hd-cardinality` (b): the sums of the solution, `d ≥ 3`

`chapter-solutions.tex` (pin `65beea4`) lines 3880-3890.

* lines 3882-3884: the `ℓ`th power of `∑_{j ≤ n} f(j)` counts each increasing `ℓ`-tuple of times `ℓ!` times
  (`sum_timeChoices_prod_le`);
* line 3883: `∑_{j ≤ n} j^{-α} ≤ C n^{2/d}`, `α = (d - 2)/d` (`sum_rpow_le`; FILL: by Bernoulli's inequality
  `(1 - 1/j)^β ≤ 1 - β/j`, `β = 2/d`, the terms are at most `(j^β - (j - 1)^β)/β`, and the sum telescopes);
* line 3884: `ℓ! ≥ (ℓ/e)^ℓ` (Mathlib `Real.pow_div_factorial_le_exp`);
* line 3889: `2^{-ℓ_n}` with `ℓ_n ≥ a n^{2/d}` is summable in `n` (`summable_two_pow_neg`; FILL: `2^ℓ ≥ (ℓ log 2)^d/d!`,
  so the terms are at most `C n^{-2}`).
-/

namespace LaplacianGrowth.ExternalDLA.ExercisesCardinality

open LaplacianGrowth HighDimLawler

/-- Lines 3882-3884: the `ℓ`th power of `∑_{1 ≤ j ≤ n} f(j)` counts each increasing `ℓ`-tuple `j_1 < ⋯ < j_ℓ` of times
`ℓ!` times (once for each order of its entries), and its other terms are nonnegative, so
`∑_{j_1 < ⋯ < j_ℓ} ∏_i f(j_i) ≤ (∑_j f(j))^ℓ/ℓ!`. -/
theorem sum_timeChoices_prod_le (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (ℓ n : ℕ) :
    ∑ j ∈ timeChoices ℓ n, ∏ i, f (j i) ≤ (∑ j ∈ Finset.Icc 1 n, f j) ^ ℓ / ℓ.factorial := by
  classical
  have hfac : (0 : ℝ) < ℓ.factorial := by exact_mod_cast ℓ.factorial_pos
  rw [le_div_iff₀ hfac]
  -- `(∑ f)^ℓ = ∑_{σ} ∏_i f(σ_i)` over all `ℓ`-tuples of times
  have hpow : (∑ j ∈ Finset.Icc 1 n, f j) ^ ℓ =
      ∑ σ ∈ Fintype.piFinset (fun _ : Fin ℓ => Finset.Icc 1 n), ∏ i, f (σ i) := by
    rw [← Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the reorderings `j ∘ e` of the increasing tuples are distinct tuples of times
  set g : Equiv.Perm (Fin ℓ) × (Fin ℓ → ℕ) → (Fin ℓ → ℕ) := fun p => p.2 ∘ p.1 with hg
  have hinj : Set.InjOn g ((Finset.univ ×ˢ timeChoices ℓ n : Finset (Equiv.Perm (Fin ℓ) × (Fin ℓ → ℕ))) :
      Set (Equiv.Perm (Fin ℓ) × (Fin ℓ → ℕ))) := by
    rintro ⟨e, j⟩ hj ⟨e', j'⟩ hj' hjj
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hj hj'
    have hm := (of_mem_timeChoices hj.2).1
    have hm' := (of_mem_timeChoices hj'.2).1
    simp only [hg] at hjj
    have hrange : Set.range j = Set.range j' := by
      rw [← e.surjective.range_comp j, ← e'.surjective.range_comp j', hjj]
    have hjj' : j = j' := (hm.range_inj hm').1 hrange
    subst hjj'
    refine Prod.ext (Equiv.ext fun i => hm.injective ?_) rfl
    exact congrFun hjj i
  have hsub : (Finset.univ ×ˢ timeChoices ℓ n).image g ⊆ Fintype.piFinset (fun _ : Fin ℓ => Finset.Icc 1 n) := by
    intro σ hσ
    obtain ⟨⟨e, j⟩, hp, rfl⟩ := Finset.mem_image.1 hσ
    rw [Finset.mem_product] at hp
    obtain ⟨-, hj⟩ := hp
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hj
    rw [Fintype.mem_piFinset]
    intro i
    have := Finset.orderEmbOfFin_mem s.1 (Finset.mem_powersetCard.1 s.2).2 (e i)
    exact (Finset.mem_powersetCard.1 s.2).1 this
  calc (∑ j ∈ timeChoices ℓ n, ∏ i, f (j i)) * ℓ.factorial
      = ∑ p ∈ Finset.univ ×ˢ timeChoices ℓ n, ∏ i, f (g p i) := by
        rw [Finset.sum_product_right, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : ∀ e : Equiv.Perm (Fin ℓ), ∏ i, f (g (e, j) i) = ∏ i, f (j i) :=
          fun e => Equiv.prod_comp e fun i => f (j i)
        rw [Finset.sum_congr rfl fun e _ => he e, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ = ∑ σ ∈ (Finset.univ ×ˢ timeChoices ℓ n).image g, ∏ i, f (σ i) := (Finset.sum_image (f := fun σ => ∏ i, f (σ i)) hinj).symm
    _ ≤ _ := by
        rw [hpow]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun σ _ _ => Finset.prod_nonneg fun i _ => hf _

/-- Line 3883 (FILL): for `0 < β ≤ 1`, `∑_{1 ≤ j ≤ n} j^{β - 1} ≤ n^β/β`. By Bernoulli's inequality
`(1 - 1/j)^β ≤ 1 - β/j`, so `j^{β - 1} ≤ (j^β - (j - 1)^β)/β`, and the sum telescopes. -/
theorem sum_rpow_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (β - 1) ≤ (n : ℝ) ^ β / β := by
  induction n with
  | zero => simp [Real.zero_rpow hβ0.ne']
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    set x : ℝ := ((n + 1 : ℕ) : ℝ) with hx
    have hx0 : 0 < x := by rw [hx]; positivity
    have hn : (n : ℝ) = x * (1 + (-1 / x)) := by
      rw [hx]
      field_simp
      push_cast
      ring
    -- Bernoulli: `(1 - 1/x)^β ≤ 1 - β/x`
    have hb := rpow_one_add_le_one_add_mul_self (s := -1 / x) (by
      rw [neg_div, neg_le_neg_iff, div_le_one hx0, hx]
      exact_mod_cast Nat.succ_pos n) hβ0.le hβ1
    have hstep : (n : ℝ) ^ β ≤ x ^ β - β * x ^ (β - 1) := by
      rw [hn, Real.mul_rpow hx0.le (by
        have : 1 ≤ x := by rw [hx]; exact_mod_cast Nat.succ_pos n
        rw [neg_div]
        linarith [div_le_one_of_le₀ this hx0.le])]
      rw [Real.rpow_sub_one hx0.ne']
      calc x ^ β * (1 + -1 / x) ^ β ≤ x ^ β * (1 + β * (-1 / x)) :=
            mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx0.le _)
        _ = x ^ β - β * (x ^ β / x) := by ring
    have h1 : x ^ (β - 1) ≤ (x ^ β - (n : ℝ) ^ β) / β := by
      rw [le_div_iff₀ hβ0]
      linarith
    calc ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (β - 1) + x ^ (β - 1)
        ≤ (n : ℝ) ^ β / β + (x ^ β - (n : ℝ) ^ β) / β := add_le_add ih h1
      _ = x ^ β / β := by ring

/-- Line 3883: `∑_{1 ≤ j ≤ n} j^{-(d - 2)/d} ≤ (d/2) n^{2/d}` for `d ≥ 2` (`sum_rpow_le` with `β = 2/d`). -/
theorem sum_rpow_neg_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-((d : ℝ) - 2) / d) ≤ (d / 2) * (n : ℝ) ^ (2 / (d : ℝ)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hexp : -((d : ℝ) - 2) / d = 2 / d - 1 := by field_simp; ring
  rw [hexp]
  have h := sum_rpow_le (β := 2 / d) (by positivity) (by rw [div_le_one hd0]; exact hdR) n
  calc _ ≤ (n : ℝ) ^ (2 / (d : ℝ)) / (2 / d) := h
    _ = (d / 2) * (n : ℝ) ^ (2 / (d : ℝ)) := by field_simp

/-- Line 3884: `x^ℓ/ℓ! ≤ (e x/ℓ)^ℓ` for `x ≥ 0` and `ℓ ≥ 1`, from `ℓ^ℓ/ℓ! ≤ e^ℓ`
(`Real.pow_div_factorial_le_exp`). -/
theorem pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    x ^ ℓ / ℓ.factorial ≤ (Real.exp 1 * x / ℓ) ^ ℓ := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hfac : (0 : ℝ) < ℓ.factorial := by exact_mod_cast ℓ.factorial_pos
  have h := Real.pow_div_factorial_le_exp _ hℓ0.le ℓ
  rw [← Real.exp_one_pow, div_le_iff₀ hfac] at h
  rw [div_pow, mul_pow, div_le_div_iff₀ hfac (by positivity)]
  calc x ^ ℓ * (ℓ : ℝ) ^ ℓ ≤ x ^ ℓ * (Real.exp 1 ^ ℓ * ℓ.factorial) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Line 3889 (FILL): for `a > 0`, `d ≥ 1` and naturals `ℓ_n ≥ a n^{2/d}`, `∑_n 2^{-ℓ_n}` converges: `2^ℓ ≥ (ℓ log 2)^d/d!`
(`Real.pow_div_factorial_le_exp`), so `2^{-ℓ_n} ≤ d!/(a log 2)^d n^{-2}` for `n ≥ 1`. -/
theorem summable_two_pow_neg {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) (ℓ : ℕ → ℕ)
    (hℓ : ∀ n : ℕ, a * (n : ℝ) ^ (2 / (d : ℝ)) ≤ ℓ n) : Summable fun n => (1 / 2 : ℝ) ^ ℓ n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := d.factorial / (a * Real.log 2) ^ d with hK
  have hK0 : 0 ≤ K := by positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  -- `2^{-ℓ_{n+1}} ≤ K/(n + 1)^2`
  have hb : ∀ n : ℕ, (1 / 2 : ℝ) ^ ℓ (n + 1) ≤ K * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    intro n
    set m : ℝ := ((n + 1 : ℕ) : ℝ) with hm
    have hm0 : 0 < m := by rw [hm]; positivity
    have hy0 : 0 < a * m ^ (2 / (d : ℝ)) := by positivity
    have hpow : (a * m ^ (2 / (d : ℝ))) ^ d = a ^ d * m ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (m ^ (2 / (d : ℝ))), ← Real.rpow_mul hm0.le,
        div_mul_cancel₀ _ hdR.ne', Real.rpow_two]
    -- `(ℓ log 2)^d/d! ≤ 2^ℓ`
    have he := Real.pow_div_factorial_le_exp _ (mul_nonneg (Nat.cast_nonneg (ℓ (n + 1))) hl2.le) d
    rw [Real.exp_nat_mul, Real.exp_log two_pos] at he
    have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
    rw [div_le_iff₀ hfac] at he
    have h1 : (a * m ^ (2 / (d : ℝ)) * Real.log 2) ^ d ≤ (ℓ (n + 1) * Real.log 2) ^ d :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hℓ _) hl2.le) d
    have hKm : K * (1 / m ^ 2) = d.factorial / ((a * Real.log 2) ^ d * m ^ 2) := by
      rw [hK]
      field_simp
    rw [hKm, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (a * Real.log 2) ^ d * m ^ 2 = (a * m ^ (2 / (d : ℝ)) * Real.log 2) ^ d := by
          rw [mul_pow (a * m ^ (2 / (d : ℝ))), hpow]
          ring
      _ ≤ (ℓ (n + 1) * Real.log 2) ^ d := h1
      _ ≤ (2 : ℝ) ^ ℓ (n + 1) * d.factorial := he
      _ = _ := mul_comm _ _
  have hs : Summable fun n : ℕ => K * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left K
  exact (summable_nat_add_iff 1).1 (hs.of_nonneg_of_le (fun n => by positivity) hb)

end LaplacianGrowth.ExternalDLA.ExercisesCardinality
