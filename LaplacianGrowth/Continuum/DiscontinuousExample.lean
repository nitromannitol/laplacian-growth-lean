import LaplacianGrowth.Continuum.NewtonShell
import LaplacianGrowth.Continuum.GreenIntegrable

/-!
# A discontinuous superharmonic function (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Example `E.discontinuous` (lines 1284-1303): for `d ≥ 2`, points `y_n ∈ ℝ^d ∖ {0}` with `y_n → 0` and weights `m_n > 0` with
`∑ m_n 𝒢(y_n) < 1`, the function `u(x) = min(1, ∑ m_n 𝒢(x - y_n))` (lines 1293-1295) is superharmonic on `ℝ^d` (Exercise
`x.discontinuous-superharmonic`, lines 2694-2697) and discontinuous at `0` (lines 1296-1298). The book's argument is the
printed solution of the exercise, `chapter-solutions.tex` lines 1212-1248, which is followed step by step:

* Lines 1213-1217, `v(x) = ∑ m_n 𝒢(x - y_n)`: `seriesV`. The function `u` is `exampleU`.
* Line 1218, "The assumption there implies `∑ m_n < ∞`" (example lines 1291-1292, "`𝒢(y_n) → ∞`"): `summable_m`
  (`eventually_one_le_contGreen`, from `BallGreenContinuous.tendsto_contGreen_nhdsNE_zero`).
* Lines 1218-1220, "Given a compact ball `D`, since `(y_n)` is bounded there is a constant `C_D < ∞` such that
  `𝒢(x - y_n) + C_D ≥ 0` for `x ∈ D` and every `n`": `exists_lower_bound` (`NewtonShell.exists_le_contGreen`; the ball
  is `𝔹(0, ρ)`).
* Lines 1220-1225, "By local integrability of `𝒢`, `sup_n ∫_D (𝒢(x - y_n) + C_D) dx < ∞`": `exists_integral_bound`
  (`GreenIntegrable.integral_abs_mul_contGreen_sub_le_of_norm_le`, the book's displayed inequality of lines 1104-1110
  for `σ = 1_D`, and `GreenIntegrable.integrableOn_ball_contGreen`, the local integrability of `𝒢`).
* Line 1226, "By Tonelli's theorem it follows that `v` is locally integrable": `integrable_shift`, the integral
  of the nonnegative functions `m_n (𝒢(· - y_n) + C_D)` over `D` is `∑ ∫ ≤ (sup) ∑ m_n`, and `∑ m_n < ∞`; the
  summation under the integral sign for nonnegative terms (Tonelli's theorem, monotone convergence) is Mathlib's
  `integral_tsum_of_summable_integral_norm` and `lintegral_tsum`.
* Lines 1227-1228, "by monotone convergence, applied to these nonnegative functions, the mean value inequality for `v`
  follows from the one for each term": `setIntegral_contGreen_sub_le` (the mean value inequality for each term, from
  `c.greensuperharmonic` lines 1031-1042, `NewtonShell.ballAvg_le_of_sphereAvg_le_of_integrableOn` and
  `NewtonShell.sphereAvg_contGreen_sub_le`) and `setAverage_seriesV_le` (the mean value inequality for `v`).
* Lines 1230-1239, `Avg_r min(1, v)(x) ≤ min(1, Avg_r v(x)) ≤ min(1, v(x))`: `setAverage_exampleU_le`, and
  `isSuperharmonicOn_exampleU`.
* Lines 1246-1247, "`u(y_n) = 1` for every `n` whereas `u(0) < 1`, so `u` is discontinuous at the origin":
  `not_continuousAt_exampleU`.
* The lower semicontinuity of `v` (lines 1239-1246) is not part of the frozen statement and is not formalized.

Lean readings (FILL, a step the book leaves implicit): the library's `𝒢(0) = 0` replaces the book's `𝒢(0) = +∞`
(`NewtonShell.contGreen_zero`), so `u` is defined with the value `1` at the points `y_n` (`exampleU`, as in the frozen
statement), and elsewhere by the `tsum`. The `tsum` is the book's sum: the series `∑ m_n 𝒢(x - y_n)` is summable at every
`x` (`summable_mul_contGreen_sub`: for `x ≠ 0`, `x - y_n → x ≠ 0` and `𝒢` is continuous off `0`, so `𝒢(x - y_n)` is
bounded; for `x = 0` it is the hypothesis, `𝒢` being even). The library's `IsSuperharmonicOn` (`Continuum/Basic.lean`;
book `d.superharmonic`, definition at line 155, the neighbourhood `W` and `u ∈ L¹(W)` at lines 157-159) asks for the
ball average inequality for the balls in a neighbourhood `W` of each point on which `u ∈ L¹(W)`: here `W = 𝔹(z, 1)`,
and `u` is measurable (`measurable_exampleU`) with `-C_D ∑ m_n ≤ u ≤ 1` on `W`.
At a point `a` where `u(a) = 1` (a point `y_n`) the inequality is `Avg_r u(a) ≤ 1`, from `u ≤ 1`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.DiscontinuousExample

variable {d : ℕ}

/-- The sum `v(x) = ∑_n m_n 𝒢(x - y_n)` (`chapter-solutions.tex` lines 1213-1217), a `tsum` of real numbers (the series
is summable at every `x`, `summable_mul_contGreen_sub`). -/
noncomputable def seriesV (d : ℕ) (y : ℕ → EucSpace d) (m : ℕ → ℝ) (x : EucSpace d) : ℝ :=
  ∑' n, m n * contGreen d (x - y n)

open scoped Classical in
/-- The function `u(x) = min(1, ∑_n m_n 𝒢(x - y_n))` of Example `E.discontinuous` (65beea4 lines 1293-1295), with the value
`1` at the points `y_n` where the book's sum is `+∞` (the library's `𝒢(0) = 0` replaces the book's `𝒢(0) = +∞`). -/
noncomputable def exampleU (d : ℕ) (y : ℕ → EucSpace d) (m : ℕ → ℝ) (x : EucSpace d) : ℝ :=
  if ∃ n, x = y n then 1 else min 1 (seriesV d y m x)

/-- `u = 1` at the points `y_n` (65beea4 line 1297, "`u(y_n) = 1`"). -/
theorem exampleU_of_pole {y : ℕ → EucSpace d} {m : ℕ → ℝ} {x : EucSpace d} (h : ∃ n, x = y n) :
    exampleU d y m x = 1 := by
  unfold exampleU
  rw [if_pos h]

/-- Off the points `y_n`, `u = min(1, v)` (65beea4 lines 1293-1295). -/
theorem exampleU_of_not_pole {y : ℕ → EucSpace d} {m : ℕ → ℝ} {x : EucSpace d} (h : ¬ ∃ n, x = y n) :
    exampleU d y m x = min 1 (seriesV d y m x) := by
  unfold exampleU
  rw [if_neg h]

/-- `u ≤ 1` (the book: "`min(1, v)` is at most `1`", `chapter-solutions.tex` line 1230). -/
theorem exampleU_le_one {y : ℕ → EucSpace d} {m : ℕ → ℝ} (x : EucSpace d) : exampleU d y m x ≤ 1 := by
  by_cases h : ∃ n, x = y n
  · rw [exampleU_of_pole h]
  · rw [exampleU_of_not_pole h]
    exact min_le_left _ _

section Series

variable {y : ℕ → EucSpace d} {m : ℕ → ℝ}

/-! ### `∑ m_n < ∞` and the series `∑ m_n 𝒢(x - y_n)` (65beea4 lines 1291-1292; `chapter-solutions.tex` line 1218) -/

/-- "`𝒢(y_n) → ∞`" (65beea4 line 1292; FILL, from `BallGreenContinuous.tendsto_contGreen_nhdsNE_zero`, `𝒢 → +∞` at `0`,
and `y_n → 0` with `y_n ≠ 0`): eventually `𝒢(y_n) ≥ 1`. -/
theorem eventually_one_le_contGreen (hd : 2 ≤ d) (hy0 : ∀ n, y n ≠ 0) (hyt : Tendsto y atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 1 ≤ contGreen d (y n) := by
  have h : Tendsto y atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hyt, Eventually.of_forall hy0⟩
  exact ((BallGreenContinuous.tendsto_contGreen_nhdsNE_zero hd).comp h).eventually_ge_atTop 1

/-- "`∑ m_n < ∞`, since `𝒢(y_n) → ∞`" (65beea4 lines 1291-1292; `chapter-solutions.tex` line 1218): `m_n ≤ m_n 𝒢(y_n)`
for large `n`, and `∑ m_n 𝒢(y_n) < ∞`. -/
theorem summable_m (hd : 2 ≤ d) (hy0 : ∀ n, y n ≠ 0) (hyt : Tendsto y atTop (𝓝 0)) (hm : ∀ n, 0 < m n)
    (hs : Summable fun n => m n * contGreen d (y n)) : Summable m := by
  refine Summable.of_norm_bounded_eventually (g := fun n => m n * contGreen d (y n)) hs ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_one_le_contGreen hd hy0 hyt] with n hn
  rw [Real.norm_of_nonneg (hm n).le]
  exact le_mul_of_one_le_right (hm n).le hn

/-- FILL (the `tsum` is the book's sum): the series `∑ m_n 𝒢(x - y_n)` is summable at every `x`. For `x = 0` it is the
hypothesis (`𝒢(-y_n) = 𝒢(y_n)`). For `x ≠ 0`, `x - y_n → x ≠ 0` and `𝒢` is continuous off `0`
(`BallGreenContinuous.continuousOn_contGreen`), so `𝒢(x - y_n)` is bounded, and `∑ m_n < ∞`. -/
theorem summable_mul_contGreen_sub (hyt : Tendsto y atTop (𝓝 0)) (hsm : Summable m) (hm : ∀ n, 0 < m n)
    (hs : Summable fun n => m n * contGreen d (y n)) (x : EucSpace d) :
    Summable fun n => m n * contGreen d (x - y n) := by
  by_cases hx : x = 0
  · subst hx
    have h : ∀ n, contGreen d (0 - y n) = contGreen d (y n) := fun n => by
      rw [zero_sub]
      exact NewtonShell.contGreen_congr_norm (norm_neg _)
    simpa only [h] using hs
  · have hc : ContinuousAt (contGreen d) x :=
      BallGreenContinuous.continuousOn_contGreen.continuousAt (isOpen_compl_singleton.mem_nhds hx)
    have h0 : Tendsto (fun n => x - y n) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub hyt
    obtain ⟨B, hB⟩ := ((hc.tendsto.comp h0).norm).bddAbove_range
    refine (hsm.mul_right B).of_norm_bounded fun n => ?_
    rw [norm_mul, Real.norm_of_nonneg (hm n).le]
    exact mul_le_mul_of_nonneg_left (hB (mem_range_self n)) (hm n).le

/-- Measurability of a series of measurable real functions which is summable at every point (a limit of the measurable
partial sums). -/
theorem measurable_tsum_of_summable {α : Type*} [MeasurableSpace α] {F : ℕ → α → ℝ} (hF : ∀ n, Measurable (F n))
    (hs : ∀ x, Summable fun n => F n x) : Measurable fun x => ∑' n, F n x := by
  refine measurable_of_tendsto_metrizable (f := fun N x => ∑ n ∈ Finset.range N, F n x)
    (fun N => Finset.measurable_sum _ fun n _ => hF n) (tendsto_pi_nhds.2 fun x => ?_)
  exact (hs x).hasSum.tendsto_sum_nat

/-- Each term `x ↦ m_n 𝒢(x - y_n)` is measurable (`GreenIntegrable.measurable_contGreen`). -/
theorem measurable_term (n : ℕ) : Measurable fun x : EucSpace d => m n * contGreen d (x - y n) :=
  ((GreenIntegrable.measurable_contGreen d).comp (measurable_id.sub_const (y n))).const_mul (m n)

/-- `v` is measurable. -/
theorem measurable_seriesV (hsum : ∀ x, Summable fun n => m n * contGreen d (x - y n)) :
    Measurable (seriesV d y m) :=
  measurable_tsum_of_summable (fun n => measurable_term n) hsum

end Series

section Integrals

variable {y : ℕ → EucSpace d} {m : ℕ → ℝ}

/-! ### The constant `C_D` and the bound `sup_n ∫_D (𝒢(x - y_n) + C_D) dx < ∞`
(`chapter-solutions.tex` lines 1218-1225) -/

/-- "Given a compact ball `D`, since `(y_n)` is bounded there is a constant `C_D < ∞` such that `𝒢(x - y_n) + C_D ≥ 0` for
`x ∈ D` and every `n`" (`chapter-solutions.tex` lines 1218-1220): for the ball `D = 𝔹(0, ρ)`, with the constant also
nonnegative. The value `𝒢(0) = 0` of the library is covered by `C_D ≥ 0`. -/
theorem exists_lower_bound (hd : 2 ≤ d) (hyt : Tendsto y atTop (𝓝 0)) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EucSpace d, ‖x‖ ≤ ρ → ∀ n, -C ≤ contGreen d (x - y n) := by
  obtain ⟨B, hB⟩ := (hyt.norm).bddAbove_range
  obtain ⟨c, hc⟩ := NewtonShell.exists_le_contGreen hd (ρ + B)
  refine ⟨max (-c) 0, le_max_right _ _, fun x hx n => ?_⟩
  have hyn : ‖y n‖ ≤ B := hB (mem_range_self n)
  have hxy : ‖x - y n‖ ≤ ρ + B := (norm_sub_le _ _).trans (add_le_add hx hyn)
  by_cases h0 : x - y n = 0
  · rw [h0, NewtonShell.contGreen_zero]
    exact neg_nonpos.2 (le_max_right _ _)
  · have := hc _ h0 hxy
    linarith [le_max_left (-c) 0]

/-- "By local integrability of `𝒢`" (`chapter-solutions.tex` line 1221; FILL: the shift by `y_n` and the bound of
`‖y_n‖`): `∫_{𝔹(0, ρ)} |𝒢(x - y_n)| dx ≤ ∫_{𝔹(0, ρ + B)} |𝒢|` for every `n`, `B` a bound of `‖y_n‖`. This is the book's
displayed inequality of lines 1104-1110 (`GreenIntegrable.integral_abs_mul_contGreen_sub_le_of_norm_le`) for `σ` the
indicator of `𝔹(0, ρ)`. -/
theorem exists_integral_bound (hd : 2 ≤ d) (hyt : Tendsto y atTop (𝓝 0)) (ρ : ℝ) :
    ∃ K : ℝ, ∀ n, ∫ x in ball (0 : EucSpace d) ρ, |contGreen d (x - y n)| ≤ K := by
  obtain ⟨B, hB⟩ := (hyt.norm).bddAbove_range
  refine ⟨∫ w in ball (0 : EucSpace d) (ρ + B), |contGreen d w|, fun n => ?_⟩
  have hσm : Measurable ((ball (0 : EucSpace d) ρ).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_ball
  have hM : ∀ x, |(ball (0 : EucSpace d) ρ).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ ball (0 : EucSpace d) ρ <;> simp [hx]
  have hL : ∀ x, x ∉ ball (0 : EucSpace d) ρ → (ball (0 : EucSpace d) ρ).indicator (fun _ => (1 : ℝ)) x = 0 :=
    fun x hx => by simp [hx]
  have h := GreenIntegrable.integral_abs_mul_contGreen_sub_le_of_norm_le hd hσm hM hL (z := y n) (R := B)
    (hB (mem_range_self n))
  have e : ∫ x, |(ball (0 : EucSpace d) ρ).indicator (fun _ => (1 : ℝ)) x * contGreen d (y n - x)| =
      ∫ x in ball (0 : EucSpace d) ρ, |contGreen d (x - y n)| := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    by_cases hx : x ∈ ball (0 : EucSpace d) ρ
    · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul, contGreen_sub_comm x (y n)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp
  rw [← e]
  simpa using h

/-- Each term `x ↦ 𝒢(x - y_n)` is integrable on every ball (`NewtonShell.integrableOn_contGreen_sub_ball`, local integrability
of `𝒢`, `chapter-solutions.tex` line 1221). -/
theorem integrableOn_term (hd : 2 ≤ d) (n : ℕ) (a : EucSpace d) (ρ : ℝ) :
    IntegrableOn (fun x => contGreen d (x - y n)) (ball a ρ) :=
  (NewtonShell.integrableOn_contGreen_sub_ball hd (y n) a ρ).congr_fun
    (fun x _ => contGreen_sub_comm (y n) x) measurableSet_ball

/-- `∑_n m_n (𝒢(x - y_n) + C) = v(x) + C ∑_n m_n`, at every `x` (the series is summable at every `x`). -/
theorem tsum_shift_eq (hsm : Summable m) (hsum : ∀ x, Summable fun n => m n * contGreen d (x - y n)) (C : ℝ)
    (x : EucSpace d) :
    ∑' n, m n * (contGreen d (x - y n) + C) = seriesV d y m x + (∑' n, m n) * C := by
  simp only [mul_add]
  rw [Summable.tsum_add (hsum x) (hsm.mul_right C), tsum_mul_right]
  rfl


/-- Summation under the integral sign, integrability half (Tonelli's theorem for the nonnegative terms `‖F n‖`): if the
`F n` are integrable, the series is measurable and `∑ ∫ ‖F n‖ < ∞`, then `∑ F n` is integrable. Mathlib has the
integral half, `integral_tsum_of_summable_integral_norm`. -/
theorem integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℕ → α → ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hmeas : Measurable fun x => ∑' n, F n x)
    (hs : Summable fun n => ∫ x, ‖F n x‖ ∂μ) : Integrable (fun x => ∑' n, F n x) μ := by
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc ∫⁻ x, ‖∑' n, F n x‖ₑ ∂μ ≤ ∫⁻ x, ∑' n, ‖F n x‖ₑ ∂μ := lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    _ = ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ := lintegral_tsum fun n => (hF n).1.enorm
    _ = ∑' n, ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) := by
        refine tsum_congr fun n => ?_
        exact (ofReal_integral_norm_eq_lintegral_enorm (hF n)).symm
    _ = ENNReal.ofReal (∑' n, ∫ x, ‖F n x‖ ∂μ) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun x => norm_nonneg _) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Each shifted term `x ↦ m_n (𝒢(x - y_n) + C)` is measurable. -/
theorem measurable_term_shift (C : ℝ) (n : ℕ) :
    Measurable fun x : EucSpace d => m n * (contGreen d (x - y n) + C) :=
  (((GreenIntegrable.measurable_contGreen d).comp (measurable_id.sub_const (y n))).add_const C).const_mul (m n)

/-- "By Tonelli's theorem it follows that `v` is locally integrable" (`chapter-solutions.tex` line 1226): for the ball
`D = 𝔹(0, ρ)` and `C_D = C` as in `exists_lower_bound`, the nonnegative functions `m_n (𝒢(· - y_n) + C_D)` are integrable
on `D` with `∑ ∫_D ≤ (sup_n ∫_D (𝒢(x - y_n) + C_D) dx) ∑ m_n < ∞` (lines 1220-1225), and `x ↦ ∑ m_n (𝒢(x - y_n) + C_D)`,
equal to `v + C_D ∑ m_n` (`tsum_shift_eq`), is integrable on `D`. Mathlib's `lintegral_tsum` is Tonelli's theorem for
the nonnegative terms (`integrable_tsum_of_summable_integral_norm`). -/
theorem integrable_shift (hd : 2 ≤ d) (hyt : Tendsto y atTop (𝓝 0)) (hm : ∀ n, 0 < m n) (hsm : Summable m)
    (hsum : ∀ x, Summable fun n => m n * contGreen d (x - y n)) {ρ C : ℝ}
    (hC : ∀ x : EucSpace d, ‖x‖ ≤ ρ → ∀ n, -C ≤ contGreen d (x - y n)) :
    (∀ n, Integrable (fun x => m n * (contGreen d (x - y n) + C)) (volume.restrict (ball (0 : EucSpace d) ρ))) ∧
    Integrable (fun x => ∑' n, m n * (contGreen d (x - y n) + C)) (volume.restrict (ball (0 : EucSpace d) ρ)) ∧
    Summable (fun n => ∫ x in ball (0 : EucSpace d) ρ, ‖m n * (contGreen d (x - y n) + C)‖) := by
  obtain ⟨K, hK⟩ := exists_integral_bound hd hyt ρ
  have hfin : volume (ball (0 : EucSpace d) ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have hnn : ∀ n, ∀ x ∈ ball (0 : EucSpace d) ρ, 0 ≤ m n * (contGreen d (x - y n) + C) := fun n x hx =>
    mul_nonneg (hm n).le (by linarith [hC x (mem_ball_zero_iff.1 hx).le n])
  have hgint : ∀ n, Integrable (fun x => m n * (contGreen d (x - y n) + C))
      (volume.restrict (ball (0 : EucSpace d) ρ)) := fun n =>
    ((integrableOn_term hd n 0 ρ).add (integrableOn_const hfin)).const_mul (m n)
  have hnorm : Summable (fun n => ∫ x in ball (0 : EucSpace d) ρ, ‖m n * (contGreen d (x - y n) + C)‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
      (hsm.mul_right (K + volume.real (ball (0 : EucSpace d) ρ) * C))
    calc ∫ x in ball (0 : EucSpace d) ρ, ‖m n * (contGreen d (x - y n) + C)‖
        ≤ ∫ x in ball (0 : EucSpace d) ρ, m n * (|contGreen d (x - y n)| + C) := by
          refine setIntegral_mono_on (hgint n).norm
            (((integrableOn_term hd n 0 ρ).abs.add (integrableOn_const hfin)).const_mul (m n))
            measurableSet_ball fun x hx => ?_
          rw [Real.norm_of_nonneg (hnn n x hx)]
          exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (contGreen d (x - y n))]) (hm n).le
      _ = m n * ((∫ x in ball (0 : EucSpace d) ρ, |contGreen d (x - y n)|) +
            volume.real (ball (0 : EucSpace d) ρ) * C) := by
          rw [integral_const_mul, integral_add (integrableOn_term hd n 0 ρ).abs (integrableOn_const hfin),
            setIntegral_const, smul_eq_mul]
      _ ≤ m n * (K + volume.real (ball (0 : EucSpace d) ρ) * C) :=
          mul_le_mul_of_nonneg_left (add_le_add (hK n) le_rfl) (hm n).le
  have hsumC : ∀ x, Summable fun n => m n * (contGreen d (x - y n) + C) := fun x => by
    simpa only [mul_add] using (hsum x).add (hsm.mul_right C)
  have hmeas : Measurable fun x => ∑' n, m n * (contGreen d (x - y n) + C) :=
    measurable_tsum_of_summable (fun n => measurable_term_shift C n) hsumC
  exact ⟨hgint, integrable_tsum_of_summable_integral_norm hgint hmeas hnorm, hnorm⟩


/-! ### The mean value inequality for `v` (`chapter-solutions.tex` lines 1227-1228) -/

/-- "the mean value inequality for each term" (`chapter-solutions.tex` line 1228; `c.greensuperharmonic`, 65beea4 lines
1031-1042): for `a ≠ w` and `r > 0`, `∫_{𝔹(a, r)} 𝒢(x - w) dx ≤ |𝔹(a, r)| 𝒢(a - w)`, that is `Avg_r[𝒢(· - w)](a) ≤ 𝒢(a - w)`
(`NewtonShell.ballAvg_le_of_sphereAvg_le_of_integrableOn` and `NewtonShell.sphereAvg_contGreen_sub_le`, with `𝒢(x - w) =
𝒢(w - x)`). -/
theorem setIntegral_contGreen_sub_le (hd : 2 ≤ d) {a w : EucSpace d} (haw : a ≠ w) {r : ℝ} (hr : 0 < r) :
    ∫ x in ball a r, contGreen d (x - w) ≤ volume.real (ball a r) * contGreen d (a - w) := by
  have hpos : 0 < volume.real (ball a r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume a hr).ne' measure_ball_lt_top.ne
  have h := NewtonShell.ballAvg_le_of_sphereAvg_le_of_integrableOn (by omega) hr
    (NewtonShell.integrableOn_contGreen_sub_ball hd w a r) (c := contGreen d (w - a))
    fun s hs => NewtonShell.sphereAvg_contGreen_sub_le hd haw hs.1
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos] at h
  rw [contGreen_sub_comm a w]
  exact (setIntegral_congr_fun measurableSet_ball fun x _ => contGreen_sub_comm x w).le.trans h

/-- "by monotone convergence, applied to these nonnegative functions, the mean value inequality for `v` follows from the
one for each term" (`chapter-solutions.tex` lines 1227-1228): if `𝔹(a, r) ⊂ 𝔹(0, ρ)` and `a ≠ y_n` for every `n`, then `v`
is integrable on `𝔹(a, r)` and `Avg_r v(a) ≤ v(a)`. The proof sums the mean value inequalities of the nonnegative terms
`m_n (𝒢(· - y_n) + C_D)` (`setIntegral_contGreen_sub_le`), `∫_B ∑ = ∑ ∫_B` being monotone convergence
(`integral_tsum_of_summable_integral_norm`, with `integrable_shift`), and subtracts the constant `C_D ∑ m_n`. -/
theorem setAverage_seriesV_le (hd : 2 ≤ d) (hy0 : ∀ n, y n ≠ 0) (hyt : Tendsto y atTop (𝓝 0)) (hm : ∀ n, 0 < m n)
    (hs : Summable fun n => m n * contGreen d (y n)) {a : EucSpace d} {r ρ : ℝ} (hr : 0 < r)
    (hsub : ball a r ⊆ ball 0 ρ) (ha : ∀ n, a ≠ y n) :
    IntegrableOn (seriesV d y m) (ball a r) ∧ ⨍ x in ball a r, seriesV d y m x ≤ seriesV d y m a := by
  have hsm : Summable m := summable_m hd hy0 hyt hm hs
  have hsum := summable_mul_contGreen_sub hyt hsm hm hs
  obtain ⟨C, hC0, hC⟩ := exists_lower_bound hd hyt ρ
  obtain ⟨hgD, hint, hnorm⟩ := integrable_shift hd hyt hm hsm hsum hC
  have hle : volume.restrict (ball a r) ≤ volume.restrict (ball (0 : EucSpace d) ρ) :=
    Measure.restrict_mono hsub le_rfl
  have hfinB : volume (ball a r) ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : 0 < volume.real (ball a r) := ENNReal.toReal_pos (Metric.measure_ball_pos volume a hr).ne' hfinB
  have hgB : ∀ n, Integrable (fun x => m n * (contGreen d (x - y n) + C)) (volume.restrict (ball a r)) :=
    fun n => (hgD n).mono_measure hle
  have hnormB : Summable (fun n => ∫ x in ball a r, ‖m n * (contGreen d (x - y n) + C)‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
      (fun n => integral_mono_measure hle (Eventually.of_forall fun x => norm_nonneg _) (hgD n).norm) hnorm
  have heq := integral_tsum_of_summable_integral_norm hgB hnormB
  have hintB : Integrable (fun x => ∑' n, m n * (contGreen d (x - y n) + C)) (volume.restrict (ball a r)) :=
    hint.mono_measure hle
  have hveq : ∀ x, ∑' n, m n * (contGreen d (x - y n) + C) = seriesV d y m x + (∑' n, m n) * C :=
    tsum_shift_eq hsm hsum C
  have hvB : IntegrableOn (seriesV d y m) (ball a r) := by
    refine (hintB.sub (integrableOn_const (C := (∑' n, m n) * C) hfinB)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    rw [hveq]
    ring
  have hterm : ∀ n, ∫ x in ball a r, m n * (contGreen d (x - y n) + C) ≤
      volume.real (ball a r) * (m n * (contGreen d (a - y n) + C)) := by
    intro n
    rw [integral_const_mul, integral_add (integrableOn_term hd n a r) (integrableOn_const hfinB), setIntegral_const,
      smul_eq_mul]
    calc m n * ((∫ x in ball a r, contGreen d (x - y n)) + volume.real (ball a r) * C)
        ≤ m n * (volume.real (ball a r) * contGreen d (a - y n) + volume.real (ball a r) * C) :=
          mul_le_mul_of_nonneg_left (add_le_add (setIntegral_contGreen_sub_le hd (ha n) hr) le_rfl) (hm n).le
      _ = volume.real (ball a r) * (m n * (contGreen d (a - y n) + C)) := by ring
  have hsumI : Summable (fun n => ∫ x in ball a r, m n * (contGreen d (x - y n) + C)) :=
    (hasSum_integral_of_summable_integral_norm hgB hnormB).summable
  have hsumA : Summable fun n => m n * (contGreen d (a - y n) + C) := by
    simpa only [mul_add] using (hsum a).add (hsm.mul_right C)
  have h5 := Summable.tsum_le_tsum hterm hsumI (hsumA.mul_left (volume.real (ball a r)))
  rw [heq, tsum_mul_left, hveq a] at h5
  have h6 : ∫ x in ball a r, ∑' n, m n * (contGreen d (x - y n) + C) =
      (∫ x in ball a r, seriesV d y m x) + volume.real (ball a r) * ((∑' n, m n) * C) := by
    simp_rw [hveq]
    rw [integral_add hvB (integrableOn_const hfinB), setIntegral_const, smul_eq_mul]
  rw [h6] at h5
  have h7 : ∫ x in ball a r, seriesV d y m x ≤ volume.real (ball a r) * seriesV d y m a := by linarith
  refine ⟨hvB, ?_⟩
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos]
  exact h7

end Integrals

section Superharmonic

variable {y : ℕ → EucSpace d} {m : ℕ → ℝ}

/-! ### `u = min(1, v)` is superharmonic (`chapter-solutions.tex` lines 1230-1239) -/

/-- `u` is measurable (the points `y_n` form a countable set). -/
theorem measurable_exampleU (hv : Measurable (seriesV d y m)) : Measurable (exampleU d y m) := by
  have hpole : MeasurableSet {x : EucSpace d | ∃ n, x = y n} := by
    have : {x : EucSpace d | ∃ n, x = y n} = range y := by
      ext x
      simp [eq_comm]
    rw [this]
    exact (countable_range y).measurableSet
  unfold exampleU
  exact Measurable.ite hpole measurable_const (measurable_const.min hv)

/-- On the ball `𝔹(0, ρ)`, `u ≥ -C_D ∑ m_n` (FILL: the bound which makes `u` locally integrable; at the points `y_n`,
`u = 1`, and elsewhere `v + C_D ∑ m_n = ∑ m_n (𝒢(· - y_n) + C_D) ≥ 0`, `chapter-solutions.tex` lines 1219-1220). -/
theorem neg_le_exampleU (hm : ∀ n, 0 < m n) (hsm : Summable m)
    (hsum : ∀ x, Summable fun n => m n * contGreen d (x - y n)) {ρ C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : EucSpace d, ‖x‖ ≤ ρ → ∀ n, -C ≤ contGreen d (x - y n)) {x : EucSpace d} (hx : ‖x‖ ≤ ρ) :
    -((∑' n, m n) * C) ≤ exampleU d y m x := by
  have hS : 0 ≤ (∑' n, m n) * C := mul_nonneg (tsum_nonneg fun n => (hm n).le) hC0
  by_cases hpole : ∃ n, x = y n
  · rw [exampleU_of_pole hpole]
    linarith
  · rw [exampleU_of_not_pole hpole]
    refine le_min (by linarith) ?_
    have h0 : 0 ≤ ∑' n, m n * (contGreen d (x - y n) + C) :=
      tsum_nonneg fun n => mul_nonneg (hm n).le (by linarith [hC x hx n])
    rw [tsum_shift_eq hsm hsum C x] at h0
    linarith

/-- Monotonicity of ball averages: if `f ≤ g` almost everywhere on the ball and both are integrable there,
`Avg_r f(a) ≤ Avg_r g(a)`. -/
theorem setAverage_mono_ae {f g : EucSpace d → ℝ} {a : EucSpace d} {r : ℝ} (hf : IntegrableOn f (ball a r))
    (hg : IntegrableOn g (ball a r)) (h : ∀ᵐ x ∂volume.restrict (ball a r), f x ≤ g x) :
    ⨍ x in ball a r, f x ≤ ⨍ x in ball a r, g x := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hf hg h) (inv_nonneg.2 measureReal_nonneg)

/-- An average of a function at most `1` is at most `1`. -/
theorem setAverage_le_one {f : EucSpace d → ℝ} {a : EucSpace d} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (ball a r)) (h : ∀ x, f x ≤ 1) : ⨍ x in ball a r, f x ≤ 1 := by
  have h1 := setAverage_mono_ae hf (integrableOn_const measure_ball_lt_top.ne : IntegrableOn (fun _ => (1 : ℝ)) (ball a r))
    (Eventually.of_forall h)
  rwa [setAverage_const (Metric.measure_ball_pos volume a hr).ne' measure_ball_lt_top.ne] at h1

/-- "`Avg_r min(1, v)(x) ≤ min(1, Avg_r v(x)) ≤ min(1, v(x))`" (`chapter-solutions.tex` lines 1230-1237): the ball average
inequality for `u`, for `u` integrable on the ball `𝔹(a, r) ⊂ 𝔹(0, ρ)`. At a point `a = y_n` it is `Avg_r u(a) ≤ 1 = u(a)`
(`u ≤ 1`). Otherwise `u(a) = min(1, v(a))`, `Avg_r u(a) ≤ 1` since `u ≤ 1`, and `Avg_r u(a) ≤ Avg_r v(a) ≤ v(a)` since
`u ≤ v` off the countable set of the points `y_n` (`setAverage_seriesV_le`). -/
theorem setAverage_exampleU_le (hd : 2 ≤ d) (hy0 : ∀ n, y n ≠ 0) (hyt : Tendsto y atTop (𝓝 0)) (hm : ∀ n, 0 < m n)
    (hs : Summable fun n => m n * contGreen d (y n)) {a : EucSpace d} {r ρ : ℝ} (hr : 0 < r)
    (hsub : ball a r ⊆ ball 0 ρ) (hu : IntegrableOn (exampleU d y m) (ball a r)) :
    ⨍ x in ball a r, exampleU d y m x ≤ exampleU d y m a := by
  have h1 : ⨍ x in ball a r, exampleU d y m x ≤ 1 := setAverage_le_one hr hu exampleU_le_one
  by_cases hpole : ∃ n, a = y n
  · rw [exampleU_of_pole hpole]
    exact h1
  · rw [exampleU_of_not_pole hpole]
    refine le_min h1 ?_
    obtain ⟨hvint, hv⟩ := setAverage_seriesV_le hd hy0 hyt hm hs hr hsub (fun n h => hpole ⟨n, h⟩)
    refine le_trans (setAverage_mono_ae hu hvint ?_) hv
    haveI := nontrivial_eucSpace (by omega : 1 ≤ d)
    have hnull : ∀ᵐ x ∂(volume : Measure (EucSpace d)), x ∉ range y := (countable_range y).ae_notMem volume
    filter_upwards [ae_restrict_of_ae (s := ball a r) hnull] with x hx
    rw [exampleU_of_not_pole (fun ⟨n, hn⟩ => hx ⟨n, hn.symm⟩)]
    exact min_le_right _ _

/-- `u = min(1, v)` is superharmonic on `ℝ^d` (Exercise `x.discontinuous-superharmonic`, 65beea4 lines 2694-2697; the
printed solution, `chapter-solutions.tex` lines 1212-1239, "so `u = min(1, v)` is superharmonic"). For `z ∈ ℝ^d`, take
`W = 𝔹(z, 1) ⊂ 𝔹(0, ‖z‖ + 1)` and `C_D` for `D = 𝔹(0, ‖z‖ + 1)`: `u` is measurable, `-C_D ∑ m_n ≤ u ≤ 1` on `W`
(`neg_le_exampleU`, `exampleU_le_one`), hence in `L¹(W)`, and the ball average inequality is `setAverage_exampleU_le`. -/
theorem isSuperharmonicOn_exampleU (hd : 2 ≤ d) (hy0 : ∀ n, y n ≠ 0) (hyt : Tendsto y atTop (𝓝 0))
    (hm : ∀ n, 0 < m n) (hs : Summable fun n => m n * contGreen d (y n)) :
    IsSuperharmonicOn (Set.univ : Set (EucSpace d)) (fun x => (exampleU d y m x : EReal)) := by
  have hsm := summable_m hd hy0 hyt hm hs
  have hsum := summable_mul_contGreen_sub hyt hsm hm hs
  have hu := measurable_exampleU (measurable_seriesV hsum)
  refine ⟨fun _ _ => EReal.coe_ne_bot _, fun z _ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_lower_bound hd hyt (‖z‖ + 1)
  have hW : ball z 1 ⊆ ball (0 : EucSpace d) (‖z‖ + 1) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖(x - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
      _ < ‖z‖ + 1 := by linarith
  have hS : 0 ≤ (∑' n, m n) * C := mul_nonneg (tsum_nonneg fun n => (hm n).le) hC0
  have hbound : ∀ x ∈ ball z 1, ‖exampleU d y m x‖ ≤ 1 + (∑' n, m n) * C := by
    intro x hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_le_exampleU hm hsm hsum hC0 hC (mem_ball_zero_iff.1 (hW hx)).le],
      by linarith [exampleU_le_one (d := d) (y := y) (m := m) x]⟩
  have hintW : IntegrableOn (exampleU d y m) (ball z 1) :=
    Measure.integrableOn_of_bounded measure_ball_lt_top.ne hu.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_ball hbound)
  refine ⟨ball z 1, ball_mem_nhds z one_pos, ⟨Eventually.of_forall fun x => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, ?_⟩
  · simpa only [EReal.toReal_coe] using hintW
  · intro a r hr hsub
    simp only [eBallAvg, EReal.toReal_coe]
    refine EReal.coe_le_coe_iff.2 ?_
    exact setAverage_exampleU_le hd hy0 hyt hm hs hr (hsub.trans hW) (hintW.mono_set hsub)

end Superharmonic

section Discontinuity

variable {y : ℕ → EucSpace d} {m : ℕ → ℝ}

/-- "`u(y_n) = 1` for every `n` whereas `u(0) < 1`, so `u` is discontinuous at the origin" (`chapter-solutions.tex`
lines 1246-1247 and `chapter-continuous-potential-theory.tex` lines 1296-1298 at `65beea4`): `u(0) = ∑ m_n 𝒢(y_n) < 1` (`0` is not one of the points `y_n`, and `𝒢(-y_n) =
𝒢(y_n)`), while `u(y_n) = 1` and `y_n → 0`. -/
theorem not_continuousAt_exampleU (hy0 : ∀ n, y n ≠ 0) (hyt : Tendsto y atTop (𝓝 0))
    (hlt : ∑' n, m n * contGreen d (y n) < 1) : ¬ ContinuousAt (exampleU d y m) 0 := by
  intro hcont
  have h1 : Tendsto (fun n => exampleU d y m (y n)) atTop (𝓝 (exampleU d y m 0)) := hcont.tendsto.comp hyt
  have h2 : ∀ n, exampleU d y m (y n) = 1 := fun n => exampleU_of_pole ⟨n, rfl⟩
  have h3 : exampleU d y m 0 = 1 := tendsto_nhds_unique h1 (by simpa only [h2] using tendsto_const_nhds)
  have hnp : ¬ ∃ n, (0 : EucSpace d) = y n := fun ⟨n, hn⟩ => hy0 n hn.symm
  have h4 : seriesV d y m 0 = ∑' n, m n * contGreen d (y n) := by
    refine tsum_congr fun n => ?_
    rw [zero_sub]
    exact congrArg (m n * ·) (NewtonShell.contGreen_congr_norm (norm_neg _))
  -- the printed value `u(0) = ∑ m_n 𝒢(y_n)` (CPT 1298), the minimum with `1` being the series since it is `< 1`
  have h5 : exampleU d y m 0 = ∑' n, m n * contGreen d (y n) := by
    rw [exampleU_of_not_pole hnp, ← h4]
    exact min_eq_right (h4 ▸ hlt.le)
  linarith

end Discontinuity

/-- Example `E.discontinuous` (65beea4 lines 1284-1303): for `d ≥ 2`, `y_n ∈ ℝ^d ∖ {0}` with `y_n → 0`, `m_n > 0` and
`∑ m_n 𝒢(y_n) < 1` (a convergent series), `u = min(1, ∑ m_n 𝒢(· - y_n))`, with the value `1` at the points `y_n`, is
superharmonic on `ℝ^d` (`isSuperharmonicOn_exampleU`) and discontinuous at `0` (`not_continuousAt_exampleU`). -/
theorem isSuperharmonicOn_and_not_continuousAt {y : ℕ → EucSpace d} {m : ℕ → ℝ} (hd : 2 ≤ d) (hy0 : ∀ n, y n ≠ 0)
    (hyt : Tendsto y atTop (𝓝 0)) (hm : ∀ n, 0 < m n) (hs : Summable fun n => m n * contGreen d (y n))
    (hlt : ∑' n, m n * contGreen d (y n) < 1) :
    IsSuperharmonicOn (Set.univ : Set (EucSpace d)) (fun x => (exampleU d y m x : EReal)) ∧
      ¬ ContinuousAt (exampleU d y m) 0 :=
  ⟨isSuperharmonicOn_exampleU hd hy0 hyt hm hs, not_continuousAt_exampleU hy0 hyt hlt⟩

end LaplacianGrowth.Continuum.DiscontinuousExample
