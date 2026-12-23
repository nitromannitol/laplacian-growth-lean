import LaplacianGrowth.Rotor.Aligned.Direction

/-!
# The model in the chart

`ModelGeometry`: with `e` near `-ν`, the height in the direction `e` of the chart point `X(t,h)` differs from `h` by a small
amount, the radius satisfies `r - |X| = 2 D + h` up to a small amount, and the radial solution is `(r - |X|)² / 2` up to a
cubic term. Together they give the quadratic of the cylinder plus `2 D²` as `P + (σ - 2 D) h` up to `C ε h`.
-/

namespace AlignedRotor

open LaplacianGrowth Set
open scoped ComplexConjugate

namespace Model

/-- The radial solution is `u² / 2` up to `u³ / r` at distance `u ≤ r / 2` inside the circle. -/
lemma abs_radial_sub_le {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hur : u ≤ r / 2) (z : ℂ) (hz : ‖z‖ = r - u) :
    |radial r z - u ^ 2 / 2| ≤ u ^ 3 / r := by
  set x : ℝ := u / r with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ hr]; linarith
  have hux : u = r * x := by rw [hx]; field_simp
  have h1 := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_of_nonneg hx0] at h1
  norm_num at h1
  set E : ℝ := x + x ^ 2 / 2 + Real.log (1 - x) with hE
  have h2 : |E| ≤ 2 * x ^ 3 := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h3 : 0 ≤ x ^ 3 := by positivity
    nlinarith
  have h3 : radial r z - u ^ 2 / 2 = -(r ^ 2 / 2 * E) := by
    have h4 : Real.log (r / (r - u)) = -Real.log (1 - x) := by
      rw [← Real.log_inv]
      congr 1
      rw [hux, show r - r * x = r * (1 - x) by ring]
      field_simp
    unfold radial
    rw [hz, h4, hE, hux]
    ring
  rw [h3, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  calc r ^ 2 / 2 * |E| ≤ r ^ 2 / 2 * (2 * x ^ 3) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = u ^ 3 / r := by rw [hux]; field_simp

/-- The error terms of the expansion, added up. -/
lemma abs_assembly {h D κ m σ E0 E1 R : ℝ} (_hκ : 0 ≤ κ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (h1h : 1 ≤ h) (hD : 0 ≤ D)
    (hDh : 2 * D ≤ h) (hE0 : |E0| ≤ κ * m) (hσ : |σ| ≤ h) (hE1 : |E1| ≤ m) (hR : |R| ≤ h * m) :
    |h * E0 + E0 ^ 2 / 2 + σ * E0 - (2 * D + h) * E1 - E1 ^ 2 / 2 - R| ≤ (κ ^ 2 / 2 + 2 * κ + 4) * m * h := by
  have hh0 : 0 ≤ h := by linarith
  have h1 : |h * E0| ≤ h * (κ * m) := by
    rw [abs_mul, abs_of_nonneg hh0]; exact mul_le_mul_of_nonneg_left hE0 hh0
  have h2 : |E0 ^ 2 / 2| ≤ κ ^ 2 / 2 * m * h := by
    rw [abs_of_nonneg (by positivity), ← sq_abs]
    have h3 : |E0| ^ 2 ≤ (κ * m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hE0 2
    have h4 : m * m ≤ m * h := mul_le_mul_of_nonneg_left (by linarith) hm0
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg κ)
    nlinarith only [h3, h5]
  have h3 : |σ * E0| ≤ h * (κ * m) := by
    rw [abs_mul]; exact mul_le_mul hσ hE0 (abs_nonneg _) hh0
  have h4 : |(2 * D + h) * E1| ≤ 2 * h * m := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) hE1 (abs_nonneg _) (by linarith)
  have h5 : |E1 ^ 2 / 2| ≤ h * m := by
    rw [abs_of_nonneg (by positivity), ← sq_abs]
    have h6 : |E1| ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hE1 2
    have h7 : m * m ≤ h * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have h8 : 0 ≤ h * m := mul_nonneg hh0 hm0
    nlinarith only [h6, h7, h8]
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 h3
  have a4 := abs_le.1 h4
  have a5 := abs_le.1 h5
  have a6 := abs_le.1 hR
  rw [abs_le]
  constructor <;>
    linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]

/-- The height of a chart point in a direction near `-ν` differs from the height coordinate by `O(1 / M)`. -/
lemma abs_height_chart_sub_le {C₀ a r M T L t h : ℝ} {e ν : ℂ} (hC₀ : 0 < C₀) (hM : 1 ≤ M) (ha0 : 0 < a)
    (har : r / 2 ≤ a) (hr0 : 0 < r) (hν : ‖ν‖ = 1) (hh0 : 0 < h) (hh2L : h ≤ 2 * L) (ht2L : |t| ≤ 2 * L)
    (h4L : 4 * L ≤ a) (hT0 : 0 < T) (hL : L = T / (100 * M) ^ 10) (hT2 : T ^ 2 / r ≤ 2 * M)
    (heν : ‖e + ν‖ ≤ C₀ * M / T) :
    |height e ((a : ℂ) * ν) (chart a ((a : ℂ) * ν) t h) - h| ≤ (64 + 8 * C₀) / M := by
  set κ : ℝ := 64 + 8 * C₀ with hκ
  have hq : (1 : ℝ) ≤ 100 * M := by linarith
  have hpow : ∀ k n : ℕ, k ≤ n → (100 : ℝ) ^ k * M ^ k ≤ (100 * M) ^ n := fun k n hkn => by
    rw [← mul_pow]; exact pow_le_pow_right₀ hq hkn
  set q10 : ℝ := (100 * M) ^ 10 with hq10
  have hq0 : 0 < q10 := by positivity
  have hL0 : 0 < L := by rw [hL]; positivity
  set z : ℂ := (Complex.I * t - h) / (a : ℂ) with hz
  have haz : (a : ℂ) * z = Complex.I * t - h := by
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    rw [hz]; field_simp
  have hnum : ‖Complex.I * t - h‖ ≤ 4 * L := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hh0.le]
    linarith
  have hazn : a * ‖z‖ = ‖Complex.I * t - h‖ := by
    have h1 := congrArg norm haz
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le] at h1
  have hz1 : ‖z‖ ≤ 1 := by
    have h1 : a * ‖z‖ ≤ a * 1 := by rw [hazn]; linarith
    exact le_of_mul_le_mul_left h1 ha0
  set X : ℂ := chart a ((a : ℂ) * ν) t h with hX
  have hXz : X = (a : ℂ) * ν * Complex.exp z := rfl
  set h0 : ℝ := height e ((a : ℂ) * ν) X with hh0d
  set δ : ℂ := e + ν with hδ
  have h1 : h0 - h = -(a * (Complex.exp z - 1 - z).re) + a * (conj δ * ν * (Complex.exp z - 1)).re := by
    have h2 : conj e * ν = -1 + conj δ * ν := by
      have h3 : conj ν * ν = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hν]; norm_num
      rw [hδ, map_add]
      linear_combination (-1 : ℂ) * h3
    have h3 : conj e * (X - (a : ℂ) * ν) =
        -((a : ℂ) * (Complex.exp z - 1 - z)) + (a : ℂ) * (conj δ * ν * (Complex.exp z - 1)) - (a : ℂ) * z := by
      rw [hXz]
      linear_combination ((a : ℂ) * (Complex.exp z - 1)) * h2
    have h4 : ((a : ℂ) * z).re = -h := by rw [haz]; simp
    rw [hh0d]
    unfold height
    rw [h3, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h4]
    ring
  have h2 : |a * (Complex.exp z - 1 - z).re| ≤ 32 * L ^ 2 / r := by
    rw [abs_mul, abs_of_pos ha0]
    have h3 := (Complex.abs_re_le_norm _).trans (Complex.norm_exp_sub_one_sub_id_le hz1)
    calc a * |(Complex.exp z - 1 - z).re| ≤ a * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left h3 ha0.le
      _ = (a * ‖z‖) ^ 2 / a := by field_simp
      _ ≤ (4 * L) ^ 2 / (r / 2) := by
          rw [hazn]
          exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hnum 2) (by positivity) har
      _ = 32 * L ^ 2 / r := by ring
  have h3 : |a * (conj δ * ν * (Complex.exp z - 1)).re| ≤ 8 * C₀ * M * L / T := by
    rw [abs_mul, abs_of_pos ha0]
    have h4 : |(conj δ * ν * (Complex.exp z - 1)).re| ≤ ‖δ‖ * (2 * ‖z‖) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, hν, mul_one]
      exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hz1) (norm_nonneg _)
    calc a * |(conj δ * ν * (Complex.exp z - 1)).re| ≤ a * (‖δ‖ * (2 * ‖z‖)) :=
          mul_le_mul_of_nonneg_left h4 ha0.le
      _ = 2 * ‖δ‖ * (a * ‖z‖) := by ring
      _ ≤ 2 * (C₀ * M / T) * (4 * L) := by
          rw [hazn]
          exact mul_le_mul (by linarith) hnum (norm_nonneg _) (by positivity)
      _ = 8 * C₀ * M * L / T := by ring
  have h4 : 32 * L ^ 2 / r ≤ 64 / M := by
    have h5 : L ^ 2 / r = T ^ 2 / r / q10 ^ 2 := by rw [hL]; field_simp
    have h6 : 2 * M / q10 ^ 2 ≤ 2 / M := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have h7 := hpow 2 20 (by norm_num)
      have h8 : q10 ^ 2 = (100 * M) ^ 20 := by rw [hq10, ← pow_mul]
      have h9 : 0 ≤ M ^ 2 := sq_nonneg M
      rw [h8]; linarith
    have h7 : L ^ 2 / r ≤ 2 / M := by
      rw [h5]
      exact (div_le_div_of_nonneg_right hT2 (by positivity)).trans h6
    calc 32 * L ^ 2 / r = 32 * (L ^ 2 / r) := by ring
      _ ≤ 32 * (2 / M) := by linarith
      _ = 64 / M := by ring
  have h5 : 8 * C₀ * M * L / T ≤ 8 * C₀ / M := by
    have h6 : 8 * C₀ * M * L / T = 8 * C₀ * (M / q10) := by rw [hL]; field_simp
    have h7 : M / q10 ≤ 1 / M := by
      rw [div_le_div_iff₀ hq0 (by linarith)]
      have h8 := hpow 2 10 (by norm_num)
      have h9 : 0 ≤ M ^ 2 := sq_nonneg M
      linarith
    rw [h6, show 8 * C₀ / M = 8 * C₀ * (1 / M) by ring]
    exact mul_le_mul_of_nonneg_left h7 (by positivity)
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, hκ, add_div]
  exact add_le_add (h2.trans h4) (h3.trans h5)

end Model

set_option maxHeartbeats 400000 in
-- one long chain of estimates with shared notation
theorem ModelGeometry_holds : ModelGeometry := by
  intro C₀ hC₀
  set κ : ℝ := 64 + 8 * C₀ with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ ^ 2 / 2 + 2 * κ + 4, 1, by positivity, fun r D ν M lo hi hD hS e _ heν σ hσ t h ht hh1 hh2 => ?_⟩
  obtain ⟨hlo, hhiQ, hr, -, hT2⟩ := Direction.scales_basic hS hD
  have hM := hS.one_le
  have hν := hS.unit
  have hq : (1 : ℝ) ≤ 100 * M := by linarith
  have hhi0 : 0 < hi := lt_of_lt_of_le (by positivity) hhiQ
  have hr0 : 0 < r := lt_of_lt_of_le (mul_pos (by linarith) hhi0) hr
  set T : ℝ := hi / 8 with hT
  have hT0 : 0 < T := by positivity
  have hrT : 8 * T ≤ r := by
    have h1 : hi ≤ M * hi := le_mul_of_one_le_left hhi0.le hM
    rw [hT]; linarith
  have hpow : ∀ k n : ℕ, k ≤ n → (100 : ℝ) ^ k * M ^ k ≤ (100 * M) ^ n := fun k n hkn => by
    rw [← mul_pow]; exact pow_le_pow_right₀ hq hkn
  -- the size of `D`
  have hDlo : D ≤ lo := (le_self_pow₀ hD (by norm_num)).trans hS.lo_ge
  have hDr : 4 * D ≤ r := by
    have h1 := hpow 1 100 (by norm_num)
    have h2 : 4 * lo ≤ (100 * M) ^ 100 * lo := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 := h2.trans hS.long
    have h4 : hi ≤ M * hi := le_mul_of_one_le_left hhi0.le hM
    linarith
  set a : ℝ := r - 2 * D with ha
  have har : r / 2 ≤ a := by rw [ha]; linarith
  have ha0 : 0 < a := by linarith
  -- the heights
  set q10 : ℝ := (100 * M) ^ 10 with hq10
  have hq100 : (100 : ℝ) ≤ q10 := by
    have h1 := hpow 1 10 (by norm_num)
    linarith
  have hq0 : 0 < q10 := by linarith
  set L : ℝ := T / q10 with hL
  have hLdef : topHeight M hi = L := rfl
  have hL0 : 0 < L := by positivity
  have hLq : L * q10 = T := by rw [hL]; field_simp
  have hL10 : 10 ≤ L := by
    rw [hL, le_div_iff₀ hq0]
    have h1 : 80 ≤ (100 * M) ^ 90 := by
      have h2 := hpow 1 90 (by norm_num)
      linarith
    have h2 : 80 * q10 ≤ (100 * M) ^ 100 := by
      have h3 : (100 * M) ^ 100 = (100 * M) ^ 90 * q10 := by rw [hq10, ← pow_add]
      rw [h3]
      exact mul_le_mul_of_nonneg_right h1 hq0.le
    have h3 := h2.trans hhiQ
    rw [hT]; linarith
  have hLT : 100 * L ≤ T := by
    rw [← hLq, mul_comm L]
    exact mul_le_mul_of_nonneg_right hq100 hL0.le
  have hb : lowHeight M D = (100 * M) ^ 20 * D ^ 2 := rfl
  have hhD : 4 * D + 1 ≤ h := by
    have h1 := hpow 1 20 (by norm_num)
    have h2 : 100 * D ^ 2 ≤ (100 * M) ^ 20 * D ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg D)
    have h3 : D ≤ D ^ 2 := le_self_pow₀ hD (by norm_num)
    rw [hb] at hh1
    linarith
  have hh0 : 0 < h := by linarith
  rw [hLdef] at ht hh2
  have hh2L : h ≤ 2 * L := by linarith
  have ht2L : |t| ≤ 2 * L := by linarith
  have hha : h ≤ a := by linarith
  -- the chart
  set z : ℂ := (Complex.I * t - h) / (a : ℂ) with hz
  set X : ℂ := chart a ((a : ℂ) * ν) t h with hX
  have hXz : X = (a : ℂ) * ν * Complex.exp z := rfl
  -- the height in the direction `e`
  set h0 : ℝ := height e ((a : ℂ) * ν) X with hh0d
  have hE0 : |h0 - h| ≤ κ / M :=
    Model.abs_height_chart_sub_le hC₀ hM ha0 har hr0 hν hh0 hh2L ht2L (by linarith only [hLT, hrT, har, hT0]) hT0
      hL hT2 heν
  -- the radius
  set s : ℝ := h / a with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one ha0]; exact hha
  have has : a * s = h := by rw [hs]; field_simp
  have hXn : ‖X‖ = a * Real.exp (-s) := by
    have h1 : z.re = -s := by
      rw [hz, Complex.div_ofReal_re]
      simp [hs, neg_div]
    rw [hXz, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le, hν, mul_one, Complex.norm_exp, h1]
  set u : ℝ := r - ‖X‖ with hu
  have hE1 : |u - 2 * D - h| ≤ h ^ 2 / a := by
    have h1 : u - 2 * D - h = -(a * (Real.exp (-s) - 1 - -s)) := by
      rw [hu, hXn, ← has, ha]; ring
    have h2 := Real.abs_exp_sub_one_sub_id_le (x := -s) (by rw [abs_neg, abs_of_nonneg hs0]; exact hs1)
    rw [h1, abs_neg, abs_mul, abs_of_pos ha0]
    calc a * |Real.exp (-s) - 1 - -s| ≤ a * (-s) ^ 2 := mul_le_mul_of_nonneg_left h2 ha0.le
      _ = h ^ 2 / a := by rw [hs]; field_simp
  have hhr : h ^ 2 / r ≤ 8 * M / q10 ^ 2 := by
    have h1 : h ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hh0.le hh2L 2
    have h2 : (2 * L) ^ 2 / r = 4 * (T ^ 2 / r) / q10 ^ 2 := by rw [hL]; field_simp; ring
    refine (div_le_div_of_nonneg_right h1 hr0.le).trans ?_
    rw [h2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsmall : ∀ c : ℝ, 0 ≤ c → c ≤ 1000 → c * M / q10 ^ 2 ≤ 1 / M := by
    intro c _ hc
    rw [div_le_div_iff₀ (by positivity) (by linarith), one_mul]
    have h1 := hpow 2 20 (by norm_num)
    have h2 : q10 ^ 2 = (100 * M) ^ 20 := by rw [hq10, ← pow_mul]
    have h3 : c * M ^ 2 ≤ 1000 * M ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg M)
    have h4 : 0 ≤ M ^ 2 := sq_nonneg M
    rw [h2]; linarith
  have hE1' : |u - 2 * D - h| ≤ 1 / M := by
    refine hE1.trans ?_
    have h1 : h ^ 2 / a ≤ 2 * (h ^ 2 / r) := by
      refine (div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) har).trans_eq ?_
      field_simp
    have h2 := hsmall 16 (by norm_num) (by norm_num)
    calc h ^ 2 / a ≤ 2 * (8 * M / q10 ^ 2) := h1.trans (by linarith)
      _ = 16 * M / q10 ^ 2 := by ring
      _ ≤ 1 / M := h2
  have hM1 : 1 / M ≤ 1 := by rw [div_le_one (by linarith)]; exact hM
  have hu0 : 0 ≤ u := by
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : a * Real.exp (-s) ≤ a := mul_le_of_le_one_right ha0.le h1
    rw [hu, hXn]; linarith
  have hu3 : u ≤ 3 * h := by
    have h1 := (abs_le.1 hE1').2
    linarith
  have hur : u ≤ r / 2 := by linarith
  have hR := Model.abs_radial_sub_le hr0 hu0 hur X (by rw [hu]; ring)
  have hR' : |radial r X - u ^ 2 / 2| ≤ h / M := by
    refine hR.trans ?_
    have h1 : u ^ 3 ≤ (3 * h) ^ 3 := pow_le_pow_left₀ hu0 hu3 3
    have h2 := hsmall 216 (by norm_num) (by norm_num)
    have h3 : (3 * h) ^ 3 / r = 27 * h * (h ^ 2 / r) := by ring
    refine (div_le_div_of_nonneg_right h1 hr0.le).trans ?_
    rw [h3, show h / M = h * (1 / M) by ring]
    have h4 : 27 * (h ^ 2 / r) ≤ 1 / M := by
      refine le_trans ?_ h2
      rw [show 216 * M / q10 ^ 2 = 27 * (8 * M / q10 ^ 2) by ring]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hh0.le
    linarith
  -- assembly
  have hσ0 : |σ| ≤ h := by
    have h1 := abs_le.1 hσ
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  set E0 : ℝ := h0 - h with hE0d
  set E1 : ℝ := u - 2 * D - h with hE1d
  set R : ℝ := radial r X - u ^ 2 / 2 with hRd
  have hmain : quad σ h0 + 2 * D ^ 2 - radial r X - (σ - 2 * D) * h =
      h * E0 + E0 ^ 2 / 2 + σ * E0 - (2 * D + h) * E1 - E1 ^ 2 / 2 - R := by
    have h1 : h0 = h + E0 := by rw [hE0d]; ring
    have h2 : u = 2 * D + h + E1 := by rw [hE1d]; ring
    have h3 : radial r X = u ^ 2 / 2 + R := by rw [hRd]; ring
    rw [h3, h1, h2]; unfold quad; ring
  have hsm : 1 / M ≤ smallness M := by
    unfold smallness
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have hbound : |quad σ h0 + 2 * D ^ 2 - radial r X - (σ - 2 * D) * h| ≤ (κ ^ 2 / 2 + 2 * κ + 4) * (1 / M) * h := by
    rw [hmain]
    refine Model.abs_assembly hκ0.le (by positivity) hM1 (by linarith only [hhD, hD]) (by linarith only [hD])
      (by linarith only [hhD, hD]) ?_ hσ0 hE1' ?_
    · rw [mul_one_div]; exact hE0
    · rw [mul_one_div]; exact hR'
  refine hbound.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm (by positivity)) hh0.le

end AlignedRotor
