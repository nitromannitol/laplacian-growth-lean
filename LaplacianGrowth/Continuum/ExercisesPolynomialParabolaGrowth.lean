import LaplacianGrowth.Continuum.ExercisesPolynomialParabola
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `x.vanishing-on-parabola`, part (b): polynomial growth (`chapter-continuous-potential-theory.tex`, pin `65beea4`)

Part (b) of Exercise `x.vanishing-on-parabola` (chapter line 2448): if `u` is harmonic in `W`, continuous on the
closure of `W`, `u = 0` on `∂W` and `|u(x)| ≤ C (1 + |x|)^k`, then `u = 0`. The proof is the book's
(`chapter-solutions.tex`, lines 748-764; the lines cited below are lines of that file).

* Lines 748-753 ("on `W ∩ {x_d = M}` we have `|x| ≤ 2M` for `M ≥ 1`, so there is a constant `C_1` such that
  `|u(x)| ≤ C_1 M^k` when `x_d = M`"): `norm_le_two_mul`, `abs_le_top`, with `C_1 = (|C| + 1) 3^k`.
* Lines 755-763 ("applying part (a) to both `u/(C_1 M^k)` and `-u/(C_1 M^k)`"): `abs_le_of_top_bound`, `abs_le_exp`.
  FILL: a constant multiple of a harmonic function is harmonic (`isMVHarmonicOn_const_mul`).
* Line 764 ("the right side tends to zero as `M → ∞`, so `u = 0`"): `exp_neg_le`, `rpow_eq_sqrt_rpow`,
  `tendsto_bound`, `eq_zero_of_polynomial_growth`. FILL: `M^k exp(-(M - x_d)/√M) ≤ e^{|x_d|} (√M)^{2k} e^{-√M}` for
  `M ≥ 1`, and `t^{2k} e^{-t} → 0`.
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Continuum.Parabola

open LaplacianGrowth LaplacianGrowth.Continuum

variable {d : ℕ}

/-- FILL (line 755, "applying part (a) to `u/(C_1 M^k)`"): a constant multiple of a harmonic function is harmonic
(the average is linear). -/
theorem isMVHarmonicOn_const_mul {Ω : Set (EucSpace d)} {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn Ω h) (c : ℝ) :
    IsMVHarmonicOn Ω (fun x => c * h x) := by
  intro x hx
  obtain ⟨U, hU, hint, hmv⟩ := hh x hx
  refine ⟨U, hU, Integrable.const_mul hint c, fun y r hr hsub => ?_⟩
  show c * h y = ⨍ z in Metric.ball y r, c * h z
  rw [hmv y r hr hsub, setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Line 748: on `W ∩ {x_d = M}` we have `|x| ≤ 2M` for `M ≥ 1`. -/
theorem norm_le_two_mul {l : Fin d} {x : EucSpace d} {M : ℝ} (hM : 1 ≤ M) (hx : x ∈ parabolaSet l)
    (hl : x l = M) : ‖x‖ ≤ 2 * M := by
  have h1 := mem_parabolaSet.1 hx
  have hn := norm_sq_eq_add l x
  rw [hl] at hn h1
  rcases le_or_gt ‖x‖ (2 * M) with h | h
  · exact h
  · exfalso
    have e1 := mul_pos (show (0 : ℝ) < ‖x‖ - 2 * M by linarith) (show (0 : ℝ) < ‖x‖ + 2 * M by linarith)
    have e2 := mul_nonneg (show (0 : ℝ) ≤ M - 1 by linarith) (show (0 : ℝ) ≤ M by linarith)
    nlinarith

/-- Lines 748-753: there is a constant `C_1` (here `(|C| + 1) 3^k`) with `|u(x)| ≤ C_1 M^k` on `W ∩ {x_d = M}`, for
`M ≥ 1`. -/
theorem abs_le_top {l : Fin d} {u : EucSpace d → ℝ} {C k : ℝ} (hk : 0 ≤ k)
    (hgrow : ∀ x ∈ closure (parabolaSet l), |u x| ≤ C * (1 + ‖x‖) ^ k) {M : ℝ} (hM : 1 ≤ M) {x : EucSpace d}
    (hx : x ∈ parabolaSet l) (hl : x l = M) : |u x| ≤ (|C| + 1) * (3 : ℝ) ^ k * M ^ k := by
  have hn := norm_le_two_mul hM hx hl
  have hM0 : 0 ≤ M := by linarith
  have hx0 := norm_nonneg x
  calc |u x| ≤ C * (1 + ‖x‖) ^ k := hgrow x (subset_closure hx)
    _ ≤ (|C| + 1) * (1 + ‖x‖) ^ k :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.rpow_nonneg (by linarith) k)
    _ ≤ (|C| + 1) * (3 * M) ^ k :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hk)
          (by linarith [abs_nonneg C])
    _ = (|C| + 1) * (3 : ℝ) ^ k * M ^ k := by rw [Real.mul_rpow (by norm_num) hM0, mul_assoc]

/-- Lines 755-763: if `|u| ≤ A` on `W ∩ {x_d = M}` (`A > 0`), then part (a) applied to both `u/A` and `-u/A` gives
`|u(x)| ≤ (A/cos 1) exp(-(M - x_d)/√M)` in `W_M`. -/
theorem abs_le_of_top_bound {i0 l : Fin d} (h0l : i0 ≠ l) {u : EucSpace d → ℝ}
    (hu : IsMVHarmonicOn (parabolaSet l) u) (huc : ContinuousOn u (closure (parabolaSet l)))
    (hbd : ∀ x ∈ frontier (parabolaSet l), u x = 0) {M : ℝ} (hM : 0 < M) {A : ℝ} (hA : 0 < A)
    (htop : ∀ y ∈ parabolaSet l, y l = M → |u y| ≤ A) {x : EucSpace d} (hx : x ∈ parabolaSet l)
    (hxM : x l < M) : |u x| ≤ A * (1 / Real.cos 1 * Real.exp (-((M - x l) / Real.sqrt M))) := by
  have key : ∀ c : ℝ, |c| = 1 / A →
      c * u x ≤ 1 / Real.cos 1 * Real.exp (-((M - x l) / Real.sqrt M)) := by
    intro c hc
    refine le_of_boundary h0l hM (u := fun y => c * u y)
      (isMVHarmonicOn_const_mul (fun y hy => hu y hy.1) c)
      (continuousOn_const.mul (huc.mono (closure_mono Set.inter_subset_left)))
      (fun y hy _ => ?_) (fun y hy hyl => ?_) x ⟨hx, hxM⟩
    · show c * u y ≤ 0
      rw [hbd y hy, mul_zero]
    · show c * u y ≤ 1
      calc c * u y ≤ |c * u y| := le_abs_self _
        _ = 1 / A * |u y| := by rw [abs_mul, hc]
        _ ≤ 1 / A * A := mul_le_mul_of_nonneg_left (htop y hy hyl) (one_div_pos.2 hA).le
        _ = 1 := one_div_mul_cancel hA.ne'
  have h1 := mul_le_mul_of_nonneg_left (key (1 / A) (abs_of_pos (one_div_pos.2 hA))) hA.le
  have h2 := mul_le_mul_of_nonneg_left
    (key (-(1 / A)) (by rw [abs_neg, abs_of_pos (one_div_pos.2 hA)])) hA.le
  have e1 : A * (1 / A * u x) = u x := by rw [← mul_assoc, mul_one_div_cancel hA.ne', one_mul]
  have e2 : A * (-(1 / A) * u x) = -u x := by
    rw [neg_mul, mul_neg, ← mul_assoc, mul_one_div_cancel hA.ne', one_mul]
  rw [e1] at h1
  rw [e2] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- Lines 755-763: for `M ≥ 1` and `x ∈ W` with `x_d < M`,
`|u(x)| ≤ (C_1 M^k/cos 1) exp(-(M - x_d)/√M)`, with `C_1 = (|C| + 1) 3^k`. -/
theorem abs_le_exp {i0 l : Fin d} (h0l : i0 ≠ l) {u : EucSpace d → ℝ}
    (hu : IsMVHarmonicOn (parabolaSet l) u) (huc : ContinuousOn u (closure (parabolaSet l)))
    (hbd : ∀ x ∈ frontier (parabolaSet l), u x = 0) {C k : ℝ} (hk : 0 ≤ k)
    (hgrow : ∀ x ∈ closure (parabolaSet l), |u x| ≤ C * (1 + ‖x‖) ^ k) {M : ℝ} (hM : 1 ≤ M) {x : EucSpace d}
    (hx : x ∈ parabolaSet l) (hxM : x l < M) :
    |u x| ≤ (|C| + 1) * (3 : ℝ) ^ k * M ^ k * (1 / Real.cos 1 * Real.exp (-((M - x l) / Real.sqrt M))) := by
  have hM0 : 0 < M := by linarith
  have hA : 0 < (|C| + 1) * (3 : ℝ) ^ k * M ^ k :=
    mul_pos (mul_pos (by linarith [abs_nonneg C]) (Real.rpow_pos_of_pos (by norm_num) k))
      (Real.rpow_pos_of_pos hM0 k)
  exact abs_le_of_top_bound h0l hu huc hbd hM0 hA (fun y hy hyl => abs_le_top hk hgrow hM hy hyl) hx hxM

/-! ### The limit `M → ∞` (line 764) -/

/-- FILL (line 764): `exp(-(M - b)/√M) ≤ e^{|b|} e^{-√M}` for `M ≥ 1`. -/
theorem exp_neg_le (M b : ℝ) (hM : 1 ≤ M) :
    Real.exp (-((M - b) / Real.sqrt M)) ≤ Real.exp |b| * Real.exp (-1 * Real.sqrt M) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hs1 : 1 ≤ Real.sqrt M := by
    have h := Real.abs_le_sqrt (x := 1) (y := M) (by rw [one_pow]; exact hM)
    rwa [abs_one] at h
  have hdiv : (M - b) / Real.sqrt M = Real.sqrt M - b / Real.sqrt M := by rw [sub_div, Real.div_sqrt]
  have hb : b / Real.sqrt M ≤ |b| :=
    (div_le_div_of_nonneg_right (le_abs_self b) (Real.sqrt_nonneg M)).trans (div_le_self (abs_nonneg b) hs1)
  rw [hdiv]
  linarith

/-- FILL (line 764): `M^k = (√M)^{2k}` for `M ≥ 0`. -/
theorem rpow_eq_sqrt_rpow {M : ℝ} (hM : 0 ≤ M) (k : ℝ) : M ^ k = Real.sqrt M ^ (2 * k) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM]
  congr 1
  ring

/-- FILL (line 764, "the right side tends to zero as `M → ∞`"): `K (√M)^{2k} e^{-√M} → 0`. -/
theorem tendsto_bound (K k : ℝ) :
    Tendsto (fun M : ℝ => K * (Real.sqrt M ^ (2 * k) * Real.exp (-1 * Real.sqrt M))) atTop (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b ^ 2, fun a ha => (le_abs_self b).trans (Real.abs_le_sqrt ha)⟩
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * k) 1 one_pos).comp hsqrt
  have h2 := h.const_mul K
  rw [mul_zero] at h2
  exact h2

/-- `x.vanishing-on-parabola` (b) (lines 748-764): if `u` is harmonic in `W`, continuous on the closure of `W`,
`u = 0` on `∂W` and `|u(x)| ≤ C (1 + |x|)^k` for some `k ≥ 0`, then `u = 0` in `W`. For fixed `x ∈ W` and all large
`M`, `|u(x)| ≤ (C_1 M^k/cos 1) exp(-(M - x_d)/√M)` (`abs_le_exp`), and the right side tends to zero as `M → ∞`. -/
theorem eq_zero_of_polynomial_growth {i0 l : Fin d} (h0l : i0 ≠ l) {u : EucSpace d → ℝ}
    (hu : IsMVHarmonicOn (parabolaSet l) u) (huc : ContinuousOn u (closure (parabolaSet l)))
    (hbd : ∀ x ∈ frontier (parabolaSet l), u x = 0) (C k : ℝ) (hk : 0 ≤ k)
    (hgrow : ∀ x ∈ closure (parabolaSet l), |u x| ≤ C * (1 + ‖x‖) ^ k) : ∀ x ∈ parabolaSet l, u x = 0 := by
  intro x hx
  have hlim := tendsto_bound ((|C| + 1) * (3 : ℝ) ^ k * (1 / Real.cos 1) * Real.exp |x l|) k
  have hev : ∀ᶠ M : ℝ in atTop, |u x| ≤ (|C| + 1) * (3 : ℝ) ^ k * (1 / Real.cos 1) * Real.exp |x l| *
      (Real.sqrt M ^ (2 * k) * Real.exp (-1 * Real.sqrt M)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (x l)] with M hM1 hMx
    have h1 := abs_le_exp h0l hu huc hbd hk hgrow hM1 hx hMx
    have h2 := exp_neg_le M (x l) hM1
    have h3 : M ^ k = Real.sqrt M ^ (2 * k) := rpow_eq_sqrt_rpow (by linarith) k
    have h4 : (0 : ℝ) ≤ (|C| + 1) * (3 : ℝ) ^ k * M ^ k :=
      mul_nonneg (mul_nonneg (by linarith [abs_nonneg C]) (Real.rpow_nonneg (by norm_num) k))
        (Real.rpow_nonneg (by linarith) k)
    calc |u x| ≤ (|C| + 1) * (3 : ℝ) ^ k * M ^ k *
          (1 / Real.cos 1 * Real.exp (-((M - x l) / Real.sqrt M))) := h1
      _ ≤ (|C| + 1) * (3 : ℝ) ^ k * M ^ k *
          (1 / Real.cos 1 * (Real.exp |x l| * Real.exp (-1 * Real.sqrt M))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (one_div_pos.2 Real.cos_one_pos).le) h4
      _ = (|C| + 1) * (3 : ℝ) ^ k * (1 / Real.cos 1) * Real.exp |x l| *
          (Real.sqrt M ^ (2 * k) * Real.exp (-1 * Real.sqrt M)) := by
        rw [h3]
        ring
  have h0 : |u x| ≤ 0 := ge_of_tendsto hlim hev
  exact abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))

end LaplacianGrowth.Continuum.Parabola
