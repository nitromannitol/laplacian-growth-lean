import LaplacianGrowth.Growth.ExternalDLA.HighDimKesten
import LaplacianGrowth.Growth.ExternalDLA.HighDimBudget

/-!
# `x.hd-cardinality` (a): harmonic measure and capacity against the number of sites, `d ≥ 3`

`chapter-external-dla.tex` (pin `65beea4`) lines 1388-1407; solution `chapter-solutions.tex` lines 3858-3872.

* lines 3858-3863: with `s = n^{1/d}`, the sites `x ∈ K` with `|x - y| < s` contribute at most `C s²` (shell count and
  `eq:hd-green-bounds`; library `HighDimKesten.two_mul_sum_ballFinset_le`, which counts the shells of the maximum norm,
  with `sum_filter_lt_le_sum_ballFinset`), and each of the at most `n` other sites at most `C s^{2-d}`, so
  `2d ∑_{x ∈ K} 𝒢(x - y) ≤ C n^{2/d}` (`two_mul_sum_green_le`);
* lines 3863-3870: summing `eq:hd-last-exit` (library `zdHitFiniteProb_eq_sum`) over `y ∈ K`, where its left side is `1`,
  `n = 2d ∑_z esc_K(z) ∑_y 𝒢(y - z) ≤ C n^{2/d} cap(K)` (`one_div_zdCap_le`);
* lines 3870-3872: `ℋ_K = esc_K/cap(K) ≤ 1/cap(K)` by `p.hd-harmonic` (b) (library `hd_harmonic`,
  `HighDimBudget.zdHarmonicMeasureInf_eq`) (`zdHarmonicMeasureInf_le_one_div_zdCap`).

FILL: `𝒢 ≥ 0` (from the lower bound of `eq:hd-green-bounds`), `C₀ ≥ 0`, `s ≥ 1`, the real-power arithmetic
`n s^{2-d} = s² = n^{2/d}` and `n^{2/d}/n = n^{-(d-2)/d}`, `𝒢(x - y) = 𝒢(y - x)`, the explicit constant
`C = 8d²2^d C₀ + 2d C₀`.
-/

namespace LaplacianGrowth.ExternalDLA.ExercisesCardinality

open LaplacianGrowth HighDimHarmonic HighDimKesten

variable {d : ℕ}

/-- `𝒢 ≥ 0` (FILL: from the lower bound of `eq:hd-green-bounds`, library `zdGreen_lower_bound`). -/
theorem zdGreen_nonneg (hd : 3 ≤ d) (x : Fin d → ℤ) : 0 ≤ zdGreen d x := by
  obtain ⟨c, hc, h⟩ := zdGreen_lower_bound hd
  have hn : 0 ≤ 1 + zdNorm x := add_nonneg zero_le_one (Real.sqrt_nonneg _)
  exact le_trans (mul_nonneg hc.le (Real.rpow_nonneg hn _)) (h x)

/-- `n s^{2-d} = n^{2/d}` for `s = n^{1/d}`, `n > 0` (FILL, line 3862). -/
theorem mul_rpow_one_div_rpow (hd : 1 ≤ d) {n : ℝ} (hn : 0 < n) :
    n * (n ^ (1 / (d : ℝ))) ^ (2 - (d : ℝ)) = n ^ (2 / (d : ℝ)) := by
  have hdR : (d : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_mul hn.le]
  conv_lhs => arg 1; rw [← Real.rpow_one n]
  rw [← Real.rpow_add hn]
  congr 1
  field_simp
  ring

/-- `s² = n^{2/d}` for `s = n^{1/d}`, `n ≥ 0` (FILL, line 3861). -/
theorem rpow_one_div_sq {n : ℝ} (hn : 0 ≤ n) : (n ^ (1 / (d : ℝ))) ^ 2 = n ^ (2 / (d : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
  congr 1
  push_cast
  ring

/-- Lines 3858-3863: there is `C = C(d)` with `2d ∑_{x ∈ K} 𝒢(x - y) ≤ C n^{2/d}` for every finite nonempty `K` with
`|K| = n` and every `y`. With `s = n^{1/d} ≥ 1`: the sites with `|x - y| < s` contribute at most `8d²2^d C₀ s²` (shell
count with `eq:hd-green-bounds`, library `two_mul_sum_ballFinset_le` and `sum_filter_lt_le_sum_ballFinset`), each of the
at most `n` other sites at most `C₀ s^{2-d}`, and `n s^{2-d} = s² = n^{2/d}`. -/
theorem two_mul_sum_green_le (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Finset (Fin d → ℤ), K.Nonempty →
    ∀ y : Fin d → ℤ, 2 * d * ∑ x ∈ K, zdGreen d (x - y) ≤ C * (K.card : ℝ) ^ (2 / (d : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := zdGreen_upper_bound hd
  have hd1 : 1 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp : 2 - (d : ℝ) ≤ 0 := by linarith
  have hG0 := zdGreen_nonneg hd
  -- `C₀ ≥ 0`: at `x = 0`, `0 ≤ 𝒢(0) ≤ C₀ (1 + 0)^{2-d} = C₀`
  have hC₀0 : 0 ≤ C₀ := by
    have h := hC₀ 0
    have hz : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
    rw [hz, add_zero, Real.one_rpow, mul_one] at h
    exact (hG0 0).trans h
  refine ⟨8 * d ^ 2 * 2 ^ d * C₀ + 2 * d * C₀, by positivity, fun K hK y => ?_⟩
  set n : ℝ := (K.card : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn]
    exact_mod_cast Finset.card_pos.2 hK
  set s : ℝ := n ^ (1 / (d : ℝ)) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hn1 (by positivity)
  have hs0 : 0 < s := by linarith
  -- `𝒢(x - y) = 𝒢(y - x)`
  have hsum : ∑ x ∈ K, zdGreen d (x - y) = ∑ x ∈ K, zdGreen d (y - x) :=
    Finset.sum_congr rfl fun x _ => zdGreen_sub_comm hd1 x y
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not K (fun x => zdNorm (y - x) < s)]
  -- the near sites (lines 3858-3861)
  have hnear : 2 * d * ∑ x ∈ K with zdNorm (y - x) < s, zdGreen d (y - x) ≤ 8 * d ^ 2 * 2 ^ d * C₀ * s ^ 2 := by
    have h1 := sum_filter_lt_le_sum_ballFinset hG0 y K s
    have h2 := two_mul_sum_ballFinset_le (by omega) hC₀0 hC₀ hs1
    have h2d : (0 : ℝ) ≤ 2 * d := by positivity
    linarith [mul_le_mul_of_nonneg_left h1 h2d]
  -- the far sites (lines 3861-3863)
  have hfar : ∑ x ∈ K with ¬ zdNorm (y - x) < s, zdGreen d (y - x) ≤ n * (C₀ * s ^ (2 - (d : ℝ))) := by
    have hterm : ∀ x ∈ K.filter (fun x => ¬ zdNorm (y - x) < s), zdGreen d (y - x) ≤ C₀ * s ^ (2 - (d : ℝ)) := by
      intro x hx
      have hxs : s ≤ zdNorm (y - x) := not_lt.1 (Finset.mem_filter.1 hx).2
      calc zdGreen d (y - x) ≤ C₀ * (1 + zdNorm (y - x)) ^ (2 - (d : ℝ)) := hC₀ _
        _ ≤ C₀ * s ^ (2 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs0 (by linarith) hexp) hC₀0
    calc ∑ x ∈ K with ¬ zdNorm (y - x) < s, zdGreen d (y - x)
        ≤ ((K.filter fun x => ¬ zdNorm (y - x) < s).card : ℝ) * (C₀ * s ^ (2 - (d : ℝ))) := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ hterm
      _ ≤ n * (C₀ * s ^ (2 - (d : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC₀0 (Real.rpow_nonneg hs0.le _))
          rw [hn]
          exact_mod_cast Finset.card_filter_le _ _
  -- `s² = n^{2/d}` and `n s^{2-d} = n^{2/d}`
  have hs2 : s ^ 2 = n ^ (2 / (d : ℝ)) := rpow_one_div_sq (by linarith)
  have hns : n * s ^ (2 - (d : ℝ)) = n ^ (2 / (d : ℝ)) := mul_rpow_one_div_rpow hd1 (by linarith)
  have h2d : (0 : ℝ) ≤ 2 * d := by positivity
  have hfar' := mul_le_mul_of_nonneg_left hfar h2d
  rw [hs2] at hnear
  calc 2 * d * (∑ x ∈ K with zdNorm (y - x) < s, zdGreen d (y - x) +
        ∑ x ∈ K with ¬ zdNorm (y - x) < s, zdGreen d (y - x))
      ≤ 8 * d ^ 2 * 2 ^ d * C₀ * n ^ (2 / (d : ℝ)) + 2 * d * (n * (C₀ * s ^ (2 - (d : ℝ)))) := by
        rw [mul_add]
        exact add_le_add hnear hfar'
    _ = (8 * d ^ 2 * 2 ^ d * C₀ + 2 * d * C₀) * n ^ (2 / (d : ℝ)) := by
        rw [show 2 * (d : ℝ) * (n * (C₀ * s ^ (2 - (d : ℝ)))) = 2 * d * C₀ * (n * s ^ (2 - (d : ℝ))) by ring, hns]
        ring

/-- Lines 3863-3870: `1/cap(K) ≤ C n^{-(d-2)/d}`. Summing `eq:hd-last-exit` (library `zdHitFiniteProb_eq_sum`) over
`y ∈ K`, where its left side is `1` (`zdHitFiniteProb_of_mem`), gives `n = 2d ∑_{z ∈ K} esc_K(z) ∑_{y ∈ K} 𝒢(y - z)`,
which is at most `C n^{2/d} cap(K)` by `two_mul_sum_green_le`; so `cap(K) ≥ c n^{(d-2)/d}`. -/
theorem one_div_zdCap_le (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Finset (Fin d → ℤ), K.Nonempty →
    (∀ y : Fin d → ℤ, 2 * d * ∑ x ∈ K, zdGreen d (x - y) ≤ C * (K.card : ℝ) ^ (2 / (d : ℝ))) ∧
      1 / zdCap d (K : Set (Fin d → ℤ)) ≤ C * (K.card : ℝ) ^ (-((d : ℝ) - 2) / d) := by
  obtain ⟨C, hC0, hC⟩ := two_mul_sum_green_le hd
  have hd1 : 1 ≤ d := by omega
  refine ⟨C, hC0, fun K hK => ⟨hC K hK, ?_⟩⟩
  set n : ℝ := (K.card : ℝ) with hn
  have hn0 : 0 < n := by
    rw [hn]
    exact_mod_cast Finset.card_pos.2 hK
  have hcap : 0 < zdCap d (K : Set (Fin d → ℤ)) := HighDimBudget.zdCap_pos hd (one_div_le_zdCap hd K hK)
  -- `eq:hd-last-exit` at `y ∈ K`, left side `1`
  have h1 : ∀ y ∈ K, (1 : ℝ) = 2 * d * ∑ x ∈ K, zdGreen d (x - y) * zdEsc d K x := fun y hy => by
    rw [← zdHitFiniteProb_eq_sum hd K y, zdHitFiniteProb_of_mem (Finset.mem_coe.2 hy)]
  -- summing over `y ∈ K`
  have hsum : n = ∑ x ∈ K, zdEsc d K x * (2 * d * ∑ y ∈ K, zdGreen d (y - x)) := by
    calc n = ∑ _y ∈ K, (1 : ℝ) := by simp [hn]
      _ = ∑ y ∈ K, 2 * d * ∑ x ∈ K, zdGreen d (x - y) * zdEsc d K x := Finset.sum_congr rfl h1
      _ = ∑ y ∈ K, ∑ x ∈ K, zdEsc d K x * (2 * d * zdGreen d (y - x)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [zdGreen_sub_comm hd1 x y]
          ring
      _ = ∑ x ∈ K, ∑ y ∈ K, zdEsc d K x * (2 * d * zdGreen d (y - x)) := Finset.sum_comm
      _ = ∑ x ∈ K, zdEsc d K x * (2 * d * ∑ y ∈ K, zdGreen d (y - x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  -- `n ≤ C n^{2/d} cap(K)`
  have hle : n ≤ C * n ^ (2 / (d : ℝ)) * zdCap d (K : Set (Fin d → ℤ)) := by
    rw [zdCap_coe_finset, Finset.mul_sum]
    calc n = _ := hsum
      _ ≤ _ := Finset.sum_le_sum fun x _ => by
          rw [mul_comm (C * n ^ (2 / (d : ℝ)))]
          exact mul_le_mul_of_nonneg_left (hC K hK x) (zdEsc_nonneg _ x)
  have hexp : -((d : ℝ) - 2) / d = 2 / d - 1 := by
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hexp, Real.rpow_sub_one hn0.ne', ← mul_div_assoc, div_le_div_iff₀ hcap hn0, one_mul]
  exact hle

/-- Lines 3870-3872: `ℋ_K(x) = esc_K(x)/cap(K) ≤ 1/cap(K)` for `x ∈ K`, by `p.hd-harmonic` (b) (library `hd_harmonic`,
`HighDimBudget.zdHarmonicMeasureInf_eq`) and `esc_K ≤ 1`. -/
theorem zdHarmonicMeasureInf_le_one_div_zdCap (hd : 3 ≤ d) {K : Finset (Fin d → ℤ)} (hK : K.Nonempty)
    {x : Fin d → ℤ} (hx : x ∈ K) :
    zdHarmonicMeasureInf d (K : Set (Fin d → ℤ)) x ≤ 1 / zdCap d (K : Set (Fin d → ℤ)) := by
  have hcap : 0 < zdCap d (K : Set (Fin d → ℤ)) := HighDimBudget.zdCap_pos hd (one_div_le_zdCap hd K hK)
  rw [HighDimBudget.zdHarmonicMeasureInf_eq (by omega) ((hd_harmonic d hd K hK).2 x hx)]
  exact div_le_div_of_nonneg_right (zdEsc_le_one _ x) hcap.le

end LaplacianGrowth.ExternalDLA.ExercisesCardinality
