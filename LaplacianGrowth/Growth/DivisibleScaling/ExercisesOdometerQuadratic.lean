import LaplacianGrowth.Growth.DivisibleScaling.ExercisesOdometerDefs

/-!
# The direct calculations for the explicit odometers on `ℤ`

`chapter-solutions.tex`, lines 2803-2829 (`x.interval-odometer`) and 2884-2921 (`x.sampled-continuum-odometer`). The
odometers of these two exercises are even functions on `ℤ` of one shape: `A - x²/2` for `|x| ≤ p`,
`(q - |x|)²/2 + b (q - |x|)` for `p < |x| ≤ q` and `0` beyond, the two formulas agreeing at `|x| = p`
(`profile p q A b`); the initial masses are `2` for `|x| ≤ p - 1`, `s` at `|x| = p` and `0` beyond (`source p s`).
The "direct calculation" of `σ + Δu` of both solutions is done once here, for the second difference
`u(x+1) + u(x-1) - 2u(x)`, which is the discrete Laplacian on `ℤ`.
-/

namespace LaplacianGrowth.OdometerQuadratic

/-- The second difference `F(m+1) + F(m-1) - 2F(m)`, the discrete Laplacian on `ℤ`. -/
def secondDiff (F : ℤ → ℝ) (m : ℤ) : ℝ := F (m + 1) + F (m - 1) - 2 * F m

/-- The common shape of the odometers: `A - m²/2` for `|m| ≤ p`, `(q - |m|)²/2 + b (q - |m|)` for `p < |m| ≤ q`,
`0` for `|m| > q`. -/
noncomputable def profile (p q : ℤ) (A b : ℝ) (m : ℤ) : ℝ :=
  if |m| ≤ p then A - (m : ℝ) ^ 2 / 2
  else if |m| ≤ q then ((q : ℝ) - (|m| : ℤ)) ^ 2 / 2 + b * ((q : ℝ) - (|m| : ℤ)) else 0

/-- The common shape of the initial masses: `2` for `|m| ≤ p - 1`, `s` for `|m| = p`, `0` for `|m| > p`. -/
noncomputable def source (p : ℤ) (s : ℝ) (m : ℤ) : ℝ := if |m| ≤ p - 1 then 2 else if |m| = p then s else 0

variable (p q : ℤ) (A b s : ℝ)

theorem profile_neg (m : ℤ) : profile p q A b (-m) = profile p q A b m := by
  simp only [profile, abs_neg, Int.cast_neg, neg_sq]

theorem profile_abs (m : ℤ) : profile p q A b |m| = profile p q A b m := by
  rcases abs_choice m with h | h
  · rw [h]
  · rw [h, profile_neg]

theorem source_neg (m : ℤ) : source p s (-m) = source p s m := by
  simp only [source, abs_neg]

theorem source_abs (m : ℤ) : source p s |m| = source p s m := by
  rcases abs_choice m with h | h
  · rw [h]
  · rw [h, source_neg]

theorem profile_inner (m : ℤ) (h1 : -p ≤ m) (h2 : m ≤ p) : profile p q A b m = A - (m : ℝ) ^ 2 / 2 := by
  have h : |m| ≤ p := abs_le.2 ⟨h1, h2⟩
  unfold profile
  rw [if_pos h]

/-- Where the two formulas agree at `p`, the outer formula holds on `p ≤ m ≤ q`. -/
theorem profile_outer (hp : 1 ≤ p) (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p)) (m : ℤ)
    (h1 : p ≤ m) (h2 : m ≤ q) : profile p q A b m = ((q : ℝ) - m) ^ 2 / 2 + b * ((q : ℝ) - m) := by
  have hm : |m| = m := abs_of_nonneg (by omega)
  by_cases hmp : m = p
  · rw [hmp, profile_inner p q A b p (by omega) le_rfl]
    exact hC
  · have hn1 : ¬ |m| ≤ p := by
      rw [hm]
      omega
    have hn2 : |m| ≤ q := by
      rw [hm]
      exact h2
    unfold profile
    rw [if_neg hn1, if_pos hn2, hm]

theorem profile_far (hp : 1 ≤ p) (hpq : p + 1 ≤ q)
    (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p)) (m : ℤ) (h : q ≤ m) :
    profile p q A b m = 0 := by
  have hm : |m| = m := abs_of_nonneg (by omega)
  by_cases hmq : m = q
  · rw [hmq, profile_outer p q A b hp hC q (by omega) le_rfl]
    ring
  · have hn1 : ¬ |m| ≤ p := by
      rw [hm]
      omega
    have hn2 : ¬ |m| ≤ q := by
      rw [hm]
      omega
    unfold profile
    rw [if_neg hn1, if_neg hn2]

/-- The profile vanishes for `|m| ≥ q`. -/
theorem profile_eq_zero (hp : 1 ≤ p) (hpq : p + 1 ≤ q)
    (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p)) (m : ℤ) (h : q ≤ |m|) :
    profile p q A b m = 0 := by
  rw [← profile_abs]
  exact profile_far p q A b hp hpq hC |m| h

/-- The profile is nonnegative when `b ≥ 0`. -/
theorem profile_nonneg (hp : 1 ≤ p) (hpq : p + 1 ≤ q)
    (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p)) (hb : 0 ≤ b) (m : ℤ) :
    0 ≤ profile p q A b m := by
  rw [← profile_abs]
  have hk : 0 ≤ |m| := abs_nonneg m
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast (by omega : p ≤ q)
  by_cases h1 : |m| ≤ p
  · rw [profile_inner p q A b |m| (by omega) h1]
    have hk0 : (0 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast hk
    have hkp : ((|m| : ℤ) : ℝ) ≤ p := by exact_mod_cast h1
    have hsq : ((|m| : ℤ) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hkp) hk0, mul_nonneg (sub_nonneg.2 hkp) (hk0.trans hkp)]
    have hr : 0 ≤ b * ((q : ℝ) - p) := mul_nonneg hb (by linarith)
    have hr2 : 0 ≤ ((q : ℝ) - p) ^ 2 := sq_nonneg _
    linarith
  · by_cases h2 : |m| ≤ q
    · rw [profile_outer p q A b hp hC |m| (by omega) h2]
      have hkq : ((|m| : ℤ) : ℝ) ≤ q := by exact_mod_cast h2
      have hr : 0 ≤ b * ((q : ℝ) - ((|m| : ℤ) : ℝ)) := mul_nonneg hb (by linarith)
      have hr2 : 0 ≤ ((q : ℝ) - ((|m| : ℤ) : ℝ)) ^ 2 := sq_nonneg _
      linarith
    · exact le_of_eq (profile_far p q A b hp hpq hC |m| (by omega)).symm

/-! ### The second difference of the profile at `m ≥ 0` -/

theorem secondDiff_profile_neg (m : ℤ) : secondDiff (profile p q A b) (-m) = secondDiff (profile p q A b) m := by
  have e1 : -m + 1 = -(m - 1) := by ring
  have e2 : -m - 1 = -(m + 1) := by ring
  unfold secondDiff
  rw [e1, e2, profile_neg p q A b (m - 1), profile_neg p q A b (m + 1), profile_neg p q A b m]
  ring

theorem secondDiff_profile_abs (m : ℤ) : secondDiff (profile p q A b) |m| = secondDiff (profile p q A b) m := by
  rcases abs_choice m with h | h
  · rw [h]
  · rw [h, secondDiff_profile_neg]

/-- `Δu = -1` on `0 ≤ m ≤ p - 1`, where `u` is the quadratic `A - m²/2`. -/
theorem secondDiff_profile_inner (hp : 1 ≤ p) (m : ℤ) (h0 : 0 ≤ m) (h1 : m ≤ p - 1) :
    secondDiff (profile p q A b) m = -1 := by
  unfold secondDiff
  rw [profile_inner p q A b (m + 1) (by omega) (by omega), profile_inner p q A b (m - 1) (by omega) (by omega),
    profile_inner p q A b m (by omega) (by omega)]
  push_cast
  ring

/-- `Δu(p) = 2p - q - b` at the site `p` where the two formulas meet. -/
theorem secondDiff_profile_at (hp : 1 ≤ p) (hpq : p + 1 ≤ q)
    (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p)) :
    secondDiff (profile p q A b) p = 2 * (p : ℝ) - q - b := by
  unfold secondDiff
  rw [profile_outer p q A b hp hC (p + 1) (by omega) (by omega),
    profile_inner p q A b (p - 1) (by omega) (by omega), profile_inner p q A b p (by omega) le_rfl]
  push_cast
  linear_combination (-1 : ℝ) * hC

/-- `Δu = 1` on `p + 1 ≤ m ≤ q - 1`, where `u` is `(q - m)²/2 + b (q - m)`, whose second difference is `1`. -/
theorem secondDiff_profile_mid (hp : 1 ≤ p)
    (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p)) (m : ℤ) (h1 : p + 1 ≤ m)
    (h2 : m ≤ q - 1) : secondDiff (profile p q A b) m = 1 := by
  unfold secondDiff
  rw [profile_outer p q A b hp hC (m + 1) (by omega) (by omega),
    profile_outer p q A b hp hC (m - 1) (by omega) (by omega), profile_outer p q A b hp hC m (by omega) (by omega)]
  push_cast
  ring

/-- `Δu(q) = 1/2 + b`: the neighbour values are `u(q-1) = 1/2 + b` and `u(q+1) = 0`. -/
theorem secondDiff_profile_at_q (hp : 1 ≤ p) (hpq : p + 1 ≤ q)
    (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p)) :
    secondDiff (profile p q A b) q = 1 / 2 + b := by
  unfold secondDiff
  rw [profile_far p q A b hp hpq hC (q + 1) (by omega), profile_outer p q A b hp hC (q - 1) (by omega) (by omega),
    profile_far p q A b hp hpq hC q le_rfl]
  push_cast
  ring

/-- `Δu = 0` for `m ≥ q + 1`. -/
theorem secondDiff_profile_far (hp : 1 ≤ p) (hpq : p + 1 ≤ q)
    (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p)) (m : ℤ) (h : q + 1 ≤ m) :
    secondDiff (profile p q A b) m = 0 := by
  unfold secondDiff
  rw [profile_far p q A b hp hpq hC (m + 1) (by omega), profile_far p q A b hp hpq hC (m - 1) (by omega),
    profile_far p q A b hp hpq hC m (by omega)]
  ring

/-! ### The final mass `σ + Δu` -/

theorem source_inner (m : ℤ) (h0 : 0 ≤ m) (h1 : m ≤ p - 1) : source p s m = 2 := by
  have h : |m| ≤ p - 1 := by
    rw [abs_of_nonneg h0]
    exact h1
  unfold source
  rw [if_pos h]

theorem source_at (hp : 1 ≤ p) : source p s p = s := by
  have hm : |p| = p := abs_of_nonneg (by omega)
  have h1 : ¬ |p| ≤ p - 1 := by
    rw [hm]
    omega
  unfold source
  rw [if_neg h1, if_pos hm]

theorem source_far (m : ℤ) (h : p + 1 ≤ m) (hp : 1 ≤ p) : source p s m = 0 := by
  have hm : |m| = m := abs_of_nonneg (by omega)
  have h1 : ¬ |m| ≤ p - 1 := by
    rw [hm]
    omega
  have h2 : ¬ |m| = p := by
    rw [hm]
    omega
  unfold source
  rw [if_neg h1, if_neg h2]

theorem total_abs (m : ℤ) : source p s |m| + secondDiff (profile p q A b) |m|
    = source p s m + secondDiff (profile p q A b) m := by
  rw [source_abs, secondDiff_profile_abs]

/-- The final mass at `p`: `σ(p) + Δu(p) = s + 2p - q - b`. -/
theorem total_at (hp : 1 ≤ p) (hpq : p + 1 ≤ q)
    (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p)) :
    source p s p + secondDiff (profile p q A b) p = s + 2 * (p : ℝ) - q - b := by
  rw [source_at p s hp, secondDiff_profile_at p q A b hp hpq hC]
  ring

/-- The direct calculation of both solutions (lines 2813-2820 and 2887-2894, 2907-2914): `σ + Δu ≤ 1` everywhere,
when `b ≤ 1/2` and the final mass at `|m| = p` is at most `1`. -/
theorem total_le_one (hp : 1 ≤ p) (hpq : p + 1 ≤ q)
    (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p)) (hb2 : b ≤ 1 / 2)
    (hs : s + 2 * (p : ℝ) - q - b ≤ 1) (m : ℤ) : source p s m + secondDiff (profile p q A b) m ≤ 1 := by
  rw [← total_abs]
  have hk : 0 ≤ |m| := abs_nonneg m
  by_cases h1 : |m| ≤ p - 1
  · rw [source_inner p s |m| hk h1, secondDiff_profile_inner p q A b hp |m| hk h1]
    norm_num
  · by_cases h2 : |m| = p
    · rw [h2, total_at p q A b s hp hpq hC]
      exact hs
    · rw [source_far p s |m| (by omega) hp]
      by_cases h3 : |m| ≤ q - 1
      · rw [secondDiff_profile_mid p q A b hp hC |m| (by omega) h3]
        norm_num
      · by_cases h4 : |m| = q
        · rw [h4, secondDiff_profile_at_q p q A b hp hpq hC]
          linarith
        · rw [secondDiff_profile_far p q A b hp hpq hC |m| (by omega)]
          norm_num

/-- The direct calculation of the solutions (lines 2813-2820 and 2887-2894): `σ + Δu = 1` for `|m| ≤ q - 1`, when the
final mass at `|m| = p` is `1`. -/
theorem total_eq_one (hp : 1 ≤ p) (hpq : p + 1 ≤ q)
    (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p))
    (hs : s + 2 * (p : ℝ) - q - b = 1) (m : ℤ) (hm : |m| ≤ q - 1) :
    source p s m + secondDiff (profile p q A b) m = 1 := by
  rw [← total_abs]
  have hk : 0 ≤ |m| := abs_nonneg m
  by_cases h1 : |m| ≤ p - 1
  · rw [source_inner p s |m| hk h1, secondDiff_profile_inner p q A b hp |m| hk h1]
    norm_num
  · by_cases h2 : |m| = p
    · rw [h2, total_at p q A b s hp hpq hC]
      exact hs
    · rw [source_far p s |m| (by omega) hp, secondDiff_profile_mid p q A b hp hC |m| (by omega) hm]
      norm_num

/-! ### The functions of the two exercises are profiles -/

/-- `2·1_{[-p,p]}` is the source with `s = 2`. -/
theorem source_two (m : ℤ) : source p 2 m = if |m| ≤ p then 2 else 0 := by
  unfold source
  by_cases h1 : |m| ≤ p - 1
  · have h : |m| ≤ p := by omega
    rw [if_pos h1, if_pos h]
  · by_cases h2 : |m| = p
    · have h : |m| ≤ p := by omega
      rw [if_neg h1, if_pos h2, if_pos h]
    · have h : ¬ |m| ≤ p := by omega
      rw [if_neg h1, if_neg h2, if_neg h]

/-- `2·1_{[-p+1,p-1]} + 1_{{-p,p}}` is the source with `s = 1`. -/
theorem source_one (m : ℤ) :
    source p 1 m = (if |m| ≤ p - 1 then (2 : ℝ) else 0) + (if |m| = p then (1 : ℝ) else 0) := by
  unfold source
  by_cases h1 : |m| ≤ p - 1
  · have h : ¬ |m| = p := by omega
    simp only [h1, h, ↓reduceIte, add_zero]
  · by_cases h2 : |m| = p
    · have hp : ¬ p ≤ p - 1 := by omega
      simp only [h2, hp, ↓reduceIte, zero_add]
    · simp only [h1, h2, ↓reduceIte, add_zero]

/-- `ν_{n,a}` (book line 751) is the profile with `p = n`, `q = 2n`, `A = n²(1 + a)`, `b = an`. -/
theorem sampledNuScaled_eq_profile (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (m : ℤ) :
    sampledNuScaled n a m = profile (n : ℤ) (2 * (n : ℤ)) ((n : ℝ) ^ 2 * (1 + a)) (a * n) m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : (n : ℝ) ≠ 0 := hn0.ne'
  have habs : |(m : ℝ) / n| = |(m : ℝ)| / n := by rw [abs_div, abs_of_pos hn0]
  have hc1 : |(m : ℝ) / n| ≤ 1 ↔ |m| ≤ (n : ℤ) := by
    rw [habs, div_le_one hn0]
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  have hc2 : |(m : ℝ) / n| ≤ 2 ↔ |m| ≤ 2 * (n : ℤ) := by
    rw [habs, div_le_iff₀ hn0]
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  unfold sampledNuScaled sampledNu profile
  by_cases h1 : |m| ≤ (n : ℤ)
  · rw [if_pos (hc1.2 h1), if_pos h1]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (m : ℝ) = r * n := ⟨(m : ℝ) / n, by field_simp⟩
    have hdiv : (m : ℝ) / n = r := by
      rw [hr]
      field_simp
    rw [hdiv, hr]
    ring
  · rw [if_neg (fun h => h1 (hc1.1 h)), if_neg h1]
    by_cases h2 : |m| ≤ 2 * (n : ℤ)
    · rw [if_pos (hc2.2 h2), if_pos h2, habs]
      push_cast
      obtain ⟨t, ht⟩ : ∃ t : ℝ, |(m : ℝ)| = t * n := ⟨|(m : ℝ)| / n, by field_simp⟩
      have hdiv : |(m : ℝ)| / n = t := by
        rw [ht]
        field_simp
      rw [hdiv, ht]
      ring
    · rw [if_neg (fun h => h2 (hc2.1 h)), if_neg h2, mul_zero]

end LaplacianGrowth.OdometerQuadratic
