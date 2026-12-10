import LaplacianGrowth.Potential.GreenIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# `t.greenasymp`, stage G: the estimates on `γ(θ)` and `eq:green-integrand-error`

`chapter-discrete-potential-theory.tex` (pin `65beea4`), lines 2166-2173 (the definition of `γ`, `eq:green-gamma`) and 2303-2321 (the first part of the proof of
`t.greenasymp`): for `θ ∈ [-π, π]^e` and `t = |θ|` the Euclidean norm,

* `γ(θ) = t + O(t³)` and `1/sinh γ(θ) = 1/t + O(t)` (book 2303-2309: "Taylor expansion in `eq:green-gamma`");
* `γ(θ) ≥ c t` on the cube (book 2310);
* `eq:green-integrand-error`: `|e^{-mγ}/sinh γ - e^{-mt}/t| ≤ C e^{-cmt}(t + m t²)` for `θ ≠ 0` (book 2311-2319, "the mean value theorem, applied to the
  exponential"); the final sentence of the book (2320-2321, "the estimates extend from a neighborhood of zero to the rest of the cube by enlarging `C` and
  decreasing `c`") is proved here directly on the whole cube: all the elementary bounds below hold on the cube with constants depending only on `e`.

FILL (the book says "Taylor expansion"): the Taylor step is done through the half-angle identity `sinh²(γ/2) = ∑_j sin²(θ_j/2)` (from `cosh γ - 1 = 2 sinh²(γ/2)`
and `1 - cos θ_j = 2 sin²(θ_j/2)`), which has the same content as expanding `eq:green-gamma` to fourth order.

All statements are for `e` coordinates (`d = e + 1`), `e ≥ 0` arbitrary, so that they cover both the planar case `e = 1` and the case `e ≥ 2`.
-/

namespace LaplacianGrowth.GreenAsymptotics

open LaplacianGrowth GreenIntegral

/-! ### The Euclidean norm `t = |θ|` of a vector `θ ∈ ℝ^e` given as a function -/

/-- `t = |θ|`, the Euclidean norm of `θ ∈ ℝ^e` (the norm on `Fin e → ℝ` of Mathlib is the sup norm). -/
noncomputable def tn {e : ℕ} (θ : Fin e → ℝ) : ℝ := Real.sqrt (∑ j, θ j ^ 2)

theorem tn_nonneg {e : ℕ} (θ : Fin e → ℝ) : 0 ≤ tn θ := Real.sqrt_nonneg _

theorem tn_sq {e : ℕ} (θ : Fin e → ℝ) : tn θ ^ 2 = ∑ j, θ j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem tn_eq_zero_iff {e : ℕ} (θ : Fin e → ℝ) : tn θ = 0 ↔ θ = 0 := by
  unfold tn
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (θ i))).1 h j (Finset.mem_univ j)
    simpa using this
  · rintro rfl
    simp

theorem tn_pos {e : ℕ} {θ : Fin e → ℝ} (h : θ ≠ 0) : 0 < tn θ :=
  lt_of_le_of_ne (tn_nonneg θ) (fun h0 => h ((tn_eq_zero_iff θ).1 h0.symm))

/-- `|θ|` is the norm of `θ` in `EuclideanSpace ℝ (Fin e)`. -/
theorem tn_eq_norm {e : ℕ} (θ : Fin e → ℝ) : tn θ = ‖(WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin e))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [tn]

/-- On the cube `[-π, π]^e`, `|θ| ≤ π √e`. -/
theorem tn_le {e : ℕ} (θ : Fin e → ℝ) (hθ : ∀ j, |θ j| ≤ Real.pi) : tn θ ≤ Real.pi * Real.sqrt e := by
  have h : ∑ j, θ j ^ 2 ≤ ∑ _j : Fin e, Real.pi ^ 2 :=
    Finset.sum_le_sum fun j _ => by
      have := abs_le.1 (hθ j)
      nlinarith
  have h2 : ∑ _j : Fin e, Real.pi ^ 2 = e * Real.pi ^ 2 := by simp
  unfold tn
  calc Real.sqrt (∑ j, θ j ^ 2) ≤ Real.sqrt (e * Real.pi ^ 2) := Real.sqrt_le_sqrt (h.trans h2.le)
    _ = Real.pi * Real.sqrt e := by
      rw [Real.sqrt_mul (Nat.cast_nonneg e), Real.sqrt_sq Real.pi_pos.le, mul_comm]

theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  nlinarith

/-! ### Elementary hyperbolic and trigonometric bounds -/

/-- `sinh y ≤ y + K y³` for `0 ≤ y ≤ Y` (third-order Taylor bound of `sinh`, from `Real.exp_bound` on `[0, 1]` and monotonicity beyond). -/
theorem sinh_le_add_cube (Y : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, 0 ≤ y → y ≤ Y → Real.sinh y ≤ y + K * y ^ 3 := by
  refine ⟨1 + |Real.sinh Y|, by positivity, fun y hy0 hyY => ?_⟩
  by_cases h1 : y ≤ 1
  · have hy : |y| ≤ 1 := by rwa [abs_of_nonneg hy0]
    have hy' : |-y| ≤ 1 := by rwa [abs_neg]
    have a := Real.exp_bound hy (n := 4) (by norm_num)
    have b := Real.exp_bound hy' (n := 4) (by norm_num)
    rw [abs_of_nonneg hy0] at a
    rw [abs_neg, abs_of_nonneg hy0] at b
    norm_num [Finset.sum_range_succ, Nat.factorial] at a b
    rw [Real.sinh_eq]
    have a' := abs_le.1 a
    have b' := abs_le.1 b
    have h43 : y ^ 4 ≤ y ^ 3 := by nlinarith [pow_nonneg hy0 3]
    have h3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    nlinarith [abs_nonneg (Real.sinh Y)]
  · push Not at h1
    have h2 : Real.sinh y ≤ Real.sinh Y := Real.sinh_le_sinh.2 hyY
    have h3 : 1 ≤ y ^ 3 := one_le_pow₀ h1.le
    have hs : Real.sinh Y ≤ |Real.sinh Y| := le_abs_self _
    nlinarith [mul_nonneg (abs_nonneg (Real.sinh Y)) (sub_nonneg.2 h3), pow_nonneg hy0 3]

theorem sq_sub_sin_sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 - Real.sin x ^ 2 :=
  sub_nonneg.2 (sq_le_sq.2 Real.abs_sin_le_abs)

theorem sq_sub_sin_sq_le (x : ℝ) : x ^ 2 - Real.sin x ^ 2 ≤ x ^ 4 / 3 := by
  have h1 := Real.abs_sub_sin_le x
  have h2 := Real.abs_sin_le_abs (x := x)
  have h3 : |x + Real.sin x| ≤ 2 * |x| := (abs_add_le _ _).trans (by linarith)
  have h4 : x ^ 2 - Real.sin x ^ 2 = (x - Real.sin x) * (x + Real.sin x) := by ring
  rw [h4]
  calc (x - Real.sin x) * (x + Real.sin x) ≤ |(x - Real.sin x) * (x + Real.sin x)| := le_abs_self _
    _ = |x - Real.sin x| * |x + Real.sin x| := abs_mul _ _
    _ ≤ (|x| ^ 3 / 6) * (2 * |x|) := mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
    _ = |x| ^ 4 / 3 := by ring
    _ = x ^ 4 / 3 := by rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring

/-- `sin²(x/2) ≥ x²/π²` for `|x| ≤ π` (Jordan's inequality `sin y ≥ 2y/π`). -/
theorem sin_half_sq_ge (x : ℝ) (hx : |x| ≤ Real.pi) : x ^ 2 / Real.pi ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
  have hπ := Real.pi_pos
  have hs : 2 / Real.pi * (|x| / 2) ≤ Real.sin (|x| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h0 : 0 ≤ 2 / Real.pi * (|x| / 2) := by positivity
  have h1 := pow_le_pow_left₀ h0 hs 2
  have e1 : (2 / Real.pi * (|x| / 2)) ^ 2 = x ^ 2 / Real.pi ^ 2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]; field_simp
  have e2 : Real.sin (|x| / 2) ^ 2 = Real.sin (x / 2) ^ 2 := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
  rw [e1, e2] at h1
  exact h1

/-! ### The half-angle identity and the facts on `s = sinh(γ/2)` -/

/-- FILL for the Taylor step: `sinh²(γ/2) = ∑_j sin²(θ_j/2)` when `cosh γ = 1 + ∑_j (1 - cos θ_j)` (book 2170-2172). -/
theorem sinh_half_sq {e : ℕ} (θ : Fin e → ℝ) (γ : ℝ) (hγ : Real.cosh γ = 1 + lam θ) :
    Real.sinh (γ / 2) ^ 2 = ∑ j, Real.sin (θ j / 2) ^ 2 := by
  have h1 : Real.cosh γ = 1 + 2 * Real.sinh (γ / 2) ^ 2 := by
    have : γ = 2 * (γ / 2) := by ring
    conv_lhs => rw [this]
    rw [Real.cosh_two_mul]
    have := Real.cosh_sq (γ / 2)
    nlinarith
  have h2 : lam θ = 2 * ∑ j, Real.sin (θ j / 2) ^ 2 := by
    unfold lam
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : Real.cos (θ j) = Real.cos (2 * (θ j / 2)) := by congr 1; ring
    rw [e1, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (θ j / 2)
    nlinarith
  linarith

/-- `0 ≤ t²/4 - ∑_j sin²(θ_j/2) ≤ t⁴/48`. -/
theorem sum_sq_sub_sin_sq {e : ℕ} (θ : Fin e → ℝ) :
    0 ≤ tn θ ^ 2 / 4 - ∑ j, Real.sin (θ j / 2) ^ 2 ∧
      tn θ ^ 2 / 4 - ∑ j, Real.sin (θ j / 2) ^ 2 ≤ tn θ ^ 4 / 48 := by
  have hT : tn θ ^ 2 / 4 = ∑ j, (θ j / 2) ^ 2 := by
    rw [tn_sq, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hT, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun j _ => sq_sub_sin_sq_nonneg _
  · calc ∑ j, ((θ j / 2) ^ 2 - Real.sin (θ j / 2) ^ 2) ≤ ∑ j, (θ j / 2) ^ 4 / 3 :=
          Finset.sum_le_sum fun j _ => sq_sub_sin_sq_le _
      _ = (1 / 3) * ∑ j, ((θ j / 2) ^ 2) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (1 / 3) * (∑ j, (θ j / 2) ^ 2) ^ 2 := by
          gcongr
          exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => sq_nonneg _)
      _ = tn θ ^ 4 / 48 := by rw [← hT]; ring

/-- `sinh(γ/2) ≤ t/2` (hence `γ ≤ t`; FILL, used for the estimates of book 2303-2310). -/
theorem sinh_half_le {e : ℕ} (θ : Fin e → ℝ) (γ : ℝ) (hγ : Real.cosh γ = 1 + lam θ) :
    Real.sinh (γ / 2) ≤ tn θ / 2 := by
  have h2 := sinh_half_sq θ γ hγ
  have h3 := (sum_sq_sub_sin_sq θ).1
  refine le_of_sq_le (by have := tn_nonneg θ; positivity) ?_
  rw [h2]
  nlinarith

/-- `γ ≤ t`. -/
theorem gamma_le_tn {e : ℕ} (θ : Fin e → ℝ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ : Real.cosh γ = 1 + lam θ) :
    γ ≤ tn θ := by
  have h1 : γ / 2 ≤ Real.sinh (γ / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have := sinh_half_le θ γ hγ
  linarith

/-- On the cube, `sinh(γ/2) ≥ t/π`. -/
theorem sinh_half_ge {e : ℕ} (θ : Fin e → ℝ) (γ : ℝ) (hθ : ∀ j, |θ j| ≤ Real.pi) (hγ0 : 0 ≤ γ)
    (hγ : Real.cosh γ = 1 + lam θ) : tn θ / Real.pi ≤ Real.sinh (γ / 2) := by
  have hπ := Real.pi_pos
  have h2 := sinh_half_sq θ γ hγ
  have h3 : tn θ ^ 2 / Real.pi ^ 2 ≤ ∑ j, Real.sin (θ j / 2) ^ 2 := by
    rw [tn_sq, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => sin_half_sq_ge (θ j) (hθ j)
  have hs0 : 0 ≤ Real.sinh (γ / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  refine le_of_sq_le hs0 ?_
  rw [h2, div_pow]
  exact h3

/-- `t/2 - sinh(γ/2) ≤ t³/24` (the fourth-order Taylor bound of `sin`). -/
theorem tn_half_sub_sinh_le {e : ℕ} (θ : Fin e → ℝ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ : Real.cosh γ = 1 + lam θ) :
    tn θ / 2 - Real.sinh (γ / 2) ≤ tn θ ^ 3 / 24 := by
  have h2 := sinh_half_sq θ γ hγ
  have h3 := (sum_sq_sub_sin_sq θ).2
  have hs := sinh_half_le θ γ hγ
  have hs0 : 0 ≤ Real.sinh (γ / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  have ht := tn_nonneg θ
  rcases eq_or_lt_of_le ht with h0 | hpos
  · have : tn θ = 0 := h0.symm
    rw [this]
    nlinarith
  · by_contra hlt
    push Not at hlt
    -- (t/2 - s)(t/2 + s) = t²/4 - s² ≤ t⁴/48, and t/2 + s ≥ t/2
    have h4 : (tn θ / 2 - Real.sinh (γ / 2)) * (tn θ / 2) ≤ tn θ ^ 4 / 48 := by
      have : (tn θ / 2 - Real.sinh (γ / 2)) * (tn θ / 2 + Real.sinh (γ / 2)) = tn θ ^ 2 / 4 - Real.sinh (γ / 2) ^ 2 := by
        ring
      nlinarith
    nlinarith

/-! ### The estimates of the book (lines 2303-2310) -/

/-- Book 2303-2310: for `θ ∈ [-π, π]^e` and `γ ≥ 0` with `cosh γ = 1 + ∑ (1 - cos θ_j)`, `t = |θ|`:
`γ ≤ t`, `γ ≥ c t`, `t - γ ≤ C t³` (so `γ = t + O(t³)`), and `|1/sinh γ - 1/t| ≤ C t` for `θ ≠ 0` (so `1/sinh γ = 1/t + O(t)`);
`c, C > 0` depend only on `e`. -/
theorem gamma_estimates (e : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (θ : Fin e → ℝ) (γ : ℝ),
    (∀ j, |θ j| ≤ Real.pi) → 0 ≤ γ → Real.cosh γ = 1 + lam θ →
      γ ≤ tn θ ∧ c * tn θ ≤ γ ∧ tn θ - γ ≤ C * tn θ ^ 3 ∧
        (θ ≠ 0 → |1 / Real.sinh γ - 1 / tn θ| ≤ C * tn θ) := by
  have hπ := Real.pi_pos
  set Y : ℝ := Real.pi * Real.sqrt e with hY
  have hY0 : 0 ≤ Y := by positivity
  obtain ⟨K, hK0, hK⟩ := sinh_le_add_cube Y
  -- the constant `c`
  set c : ℝ := 2 / (Real.pi * (1 + K * Y ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  -- the constant `C₄` for `t - γ ≤ C₄ t³`
  set C₄ : ℝ := 1 / 12 + K / 4 with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  refine ⟨c, (K + C₄) / c + C₄ + K + 1, hc0, by positivity, fun θ γ hθ hγ0 hγ => ?_⟩
  have ht0 := tn_nonneg θ
  have htY : tn θ ≤ Y := tn_le θ hθ
  have hγt : γ ≤ tn θ := gamma_le_tn θ γ hγ0 hγ
  have hz0 : 0 ≤ γ / 2 := by linarith
  have hs1 : γ / 2 ≤ Real.sinh (γ / 2) := Real.self_le_sinh_iff.2 hz0
  have hs2 := sinh_half_le θ γ hγ
  have hs3 := sinh_half_ge θ γ hθ hγ0 hγ
  have hs4 := tn_half_sub_sinh_le θ γ hγ0 hγ
  have hzY : γ / 2 ≤ Y := by linarith
  have hK1 := hK (γ / 2) hz0 hzY
  -- `c t ≤ γ`
  have hcg : c * tn θ ≤ γ := by
    have hz2 : (γ / 2) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hz0 hzY 2
    have h7 : K * (γ / 2) ^ 3 ≤ K * Y ^ 2 * (γ / 2) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz2 hK0.le) hz0
      calc K * (γ / 2) ^ 3 = K * (γ / 2) ^ 2 * (γ / 2) := by ring
        _ ≤ K * Y ^ 2 * (γ / 2) := this
    have h1 : tn θ / Real.pi ≤ γ / 2 * (1 + K * Y ^ 2) := by nlinarith
    have h2 : tn θ ≤ γ / 2 * (1 + K * Y ^ 2) * Real.pi := by
      rwa [div_le_iff₀ hπ] at h1
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- `t - γ ≤ C₄ t³`
  have hz3 : (γ / 2) ^ 3 ≤ (tn θ / 2) ^ 3 := pow_le_pow_left₀ hz0 (by linarith) 3
  have hC4 : tn θ - γ ≤ C₄ * tn θ ^ 3 := by
    have : Real.sinh (γ / 2) - γ / 2 ≤ K * (tn θ / 2) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hz3 hK0.le]
    rw [hC₄]
    nlinarith
  have hCle : C₄ ≤ (K + C₄) / c + C₄ + K + 1 := by
    have : 0 ≤ (K + C₄) / c := by positivity
    linarith
  refine ⟨hγt, hcg, hC4.trans (mul_le_mul_of_nonneg_right hCle (pow_nonneg ht0 3)), fun hne => ?_⟩
  -- `|1/sinh γ - 1/t| ≤ C t`
  have htpos : 0 < tn θ := tn_pos hne
  have hγpos : 0 < γ := lt_of_lt_of_le (by positivity) hcg
  have hsg : γ ≤ Real.sinh γ := Real.self_le_sinh_iff.2 hγ0
  have hspos : 0 < Real.sinh γ := lt_of_lt_of_le hγpos hsg
  have hsg2 : Real.sinh γ ≤ γ + K * γ ^ 3 := hK γ hγ0 (by linarith)
  have hγ3 : γ ^ 3 ≤ tn θ ^ 3 := pow_le_pow_left₀ hγ0 hγt 3
  have hdiff : |Real.sinh γ - tn θ| ≤ (K + C₄) * tn θ ^ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hγ3 hK0.le, pow_nonneg ht0 3]
  have hden : c * tn θ ^ 2 ≤ Real.sinh γ * tn θ := by
    nlinarith [mul_le_mul_of_nonneg_right (hcg.trans hsg) ht0]
  have hs0' := hspos.ne'
  have ht0' := htpos.ne'
  have hcne : c ≠ 0 := hc0.ne'
  have heq : 1 / Real.sinh γ - 1 / tn θ = (tn θ - Real.sinh γ) / (Real.sinh γ * tn θ) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos hspos htpos), div_le_iff₀ (mul_pos hspos htpos), abs_sub_comm]
  have h5 : (K + C₄) * tn θ ^ 3 ≤ ((K + C₄) / c + C₄ + K + 1) * tn θ * (Real.sinh γ * tn θ) := by
    have h6 : (K + C₄) * tn θ ^ 3 = (K + C₄) / c * tn θ * (c * tn θ ^ 2) := by field_simp
    rw [h6]
    have h7 : 0 ≤ (K + C₄) / c * tn θ := by positivity
    have := mul_le_mul_of_nonneg_left hden h7
    have h8 : 0 ≤ (C₄ + K + 1) * tn θ * (Real.sinh γ * tn θ) := by positivity
    have h9 : ((K + C₄) / c + C₄ + K + 1) * tn θ * (Real.sinh γ * tn θ) =
        (K + C₄) / c * tn θ * (Real.sinh γ * tn θ) + (C₄ + K + 1) * tn θ * (Real.sinh γ * tn θ) := by ring
    rw [h9]
    linarith
  exact hdiff.trans h5

/-! ### `eq:green-integrand-error` (book 2311-2319) -/

/-- The mean value inequality for the exponential (tangent line at `b`): `e^b - e^a ≤ (b - a) e^b` for `a ≤ b`. -/
theorem exp_sub_exp_le (a b : ℝ) : Real.exp b - Real.exp a ≤ (b - a) * Real.exp b := by
  have h1 := Real.add_one_le_exp (a - b)
  have h2 : Real.exp (a - b) * Real.exp b = Real.exp a := by rw [← Real.exp_add]; ring_nf
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos b).le
  nlinarith

/-- `eq:green-integrand-error` (book 2311-2319): for `θ ≠ 0` in the cube and `m ≥ 0`,
`|e^{-mγ}/sinh γ - e^{-mt}/t| ≤ C e^{-cmt}(t + m t²)`, with `c, C > 0` depending only on `e`. -/
theorem integrand_error (e : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (θ : Fin e → ℝ) (γ m : ℝ),
    (∀ j, |θ j| ≤ Real.pi) → 0 ≤ γ → Real.cosh γ = 1 + lam θ → 0 ≤ m → θ ≠ 0 →
      |Real.exp (-m * γ) / Real.sinh γ - Real.exp (-m * tn θ) / tn θ| ≤
        C * Real.exp (-c * m * tn θ) * (tn θ + m * tn θ ^ 2) := by
  obtain ⟨c, C, hc, hC, h⟩ := gamma_estimates e
  refine ⟨c, C, hc, hC, fun θ γ m hθ hγ0 hγ hm hne => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h θ γ hθ hγ0 hγ
  have h5 := h4 hne
  have htpos : 0 < tn θ := tn_pos hne
  have hγpos : 0 < γ := lt_of_lt_of_le (by positivity) h2
  have hspos : 0 < Real.sinh γ := Real.sinh_pos_iff.2 hγpos
  -- `e^{-mγ} ≤ e^{-cmt}`
  have hexp : Real.exp (-m * γ) ≤ Real.exp (-c * m * tn θ) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left h2 hm]
  have hexp0 : 0 < Real.exp (-m * γ) := Real.exp_pos _
  have hs0' := hspos.ne'
  have ht0' := htpos.ne'
  have hsplit : Real.exp (-m * γ) / Real.sinh γ - Real.exp (-m * tn θ) / tn θ =
      Real.exp (-m * γ) * (1 / Real.sinh γ - 1 / tn θ) + (Real.exp (-m * γ) - Real.exp (-m * tn θ)) / tn θ := by
    field_simp
    ring
  -- the mean value step
  have hmv : Real.exp (-m * γ) - Real.exp (-m * tn θ) ≤ m * (C * tn θ ^ 3) * Real.exp (-m * γ) := by
    have := exp_sub_exp_le (-m * tn θ) (-m * γ)
    have h6 : -m * γ - -m * tn θ = m * (tn θ - γ) := by ring
    rw [h6] at this
    refine this.trans ?_
    have h7 : m * (tn θ - γ) ≤ m * (C * tn θ ^ 3) := mul_le_mul_of_nonneg_left h3 hm
    exact mul_le_mul_of_nonneg_right h7 hexp0.le
  have hmv0 : 0 ≤ Real.exp (-m * γ) - Real.exp (-m * tn θ) := by
    have : -m * tn θ ≤ -m * γ := by nlinarith
    linarith [Real.exp_le_exp.2 this]
  have hA : |Real.exp (-m * γ) * (1 / Real.sinh γ - 1 / tn θ)| ≤ C * tn θ * Real.exp (-c * m * tn θ) := by
    rw [abs_mul, abs_of_pos hexp0]
    calc Real.exp (-m * γ) * |1 / Real.sinh γ - 1 / tn θ| ≤ Real.exp (-c * m * tn θ) * (C * tn θ) :=
          mul_le_mul hexp h5 (abs_nonneg _) (Real.exp_pos _).le
      _ = C * tn θ * Real.exp (-c * m * tn θ) := by ring
  have hB : |(Real.exp (-m * γ) - Real.exp (-m * tn θ)) / tn θ| ≤ C * (m * tn θ ^ 2) * Real.exp (-c * m * tn θ) := by
    rw [abs_of_nonneg (div_nonneg hmv0 htpos.le), div_le_iff₀ htpos]
    calc Real.exp (-m * γ) - Real.exp (-m * tn θ) ≤ m * (C * tn θ ^ 3) * Real.exp (-m * γ) := hmv
      _ ≤ m * (C * tn θ ^ 3) * Real.exp (-c * m * tn θ) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C * (m * tn θ ^ 2) * Real.exp (-c * m * tn θ) * tn θ := by ring
  rw [hsplit]
  calc _ ≤ |Real.exp (-m * γ) * (1 / Real.sinh γ - 1 / tn θ)| +
        |(Real.exp (-m * γ) - Real.exp (-m * tn θ)) / tn θ| := abs_add_le _ _
    _ ≤ C * tn θ * Real.exp (-c * m * tn θ) + C * (m * tn θ ^ 2) * Real.exp (-c * m * tn θ) := add_le_add hA hB
    _ = C * Real.exp (-c * m * tn θ) * (tn θ + m * tn θ ^ 2) := by ring

end LaplacianGrowth.GreenAsymptotics
