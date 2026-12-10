import LaplacianGrowth.Continuum.ExercisesPolyGrowthTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Harmonic functions of polynomial growth are polynomials (Exercise `x.harmonic-polynomial-growth`)

Book: `chapter-continuous-potential-theory.tex`, Exercise `x.harmonic-polynomial-growth` (line 2604); solution in
`chapter-solutions.tex`, lines 1025-1048 (book pin `65beea4`). The steps of the solution, in its order:

* lines 1026-1033, `h = h * η_R`: `convolution_mollifierScaled_eq` (file `ExercisesPolyGrowthMean`);
* lines 1034-1039, `|D^α h(x)| ≤ sup_{𝔹(x,R)} |h| ∫ |D^α η_R|`: `abs_mixedPartial_le_iSup` (file `ExercisesPolyGrowthDeriv`);
* lines 1040-1044, `≤ C_{α,x} R^{k-|α|}` for all large `R`: `integral_abs_mixedPartial_mollifierScaled` (file
  `ExercisesPolyGrowthDeriv`) and `exists_bound_ball_of_isBigO` (this file), together `abs_mixedPartial_le_rpow`;
* lines 1044-1045, `m = ⌊k⌋ + 1 > k`, `R → ∞`: `mixedPartial_eq_zero`;
* lines 1045-1047, Taylor's theorem: `exists_mvPolynomial_of_mixedPartial_eq_zero` (file `ExercisesPolyGrowthTaylor`);
  the whole: `exists_mvPolynomial_of_isBigO`.
-/

open MeasureTheory Set Metric Filter Topology

namespace LaplacianGrowth.Continuum.PolyGrowth

variable {d : ℕ}

/-- The growth bound of lines 1040-1043 ("for all sufficiently large `R`"): if `h` is continuous and `h(y) = O(|y|^k)` as
`|y| → ∞` (`k ≥ 0`), then for every `x` there is `C` with `|h| ≤ C R^k` on `𝔹(x, R)` whenever `R ≥ 1` and `R ≥ |x|`.
FILL (the solution states the bound): on `𝔹(x, R)`, `|y| ≤ |x| + R ≤ 2R`; for `|y| ≥ R₀` the hypothesis gives
`|h(y)| ≤ c|y|^k ≤ |c| 2^k R^k`, and on the compact `𝔹̄(0, R₀)` `|h| ≤ B ≤ |B| R^k`. -/
theorem exists_bound_ball_of_isBigO {h : EucSpace d → ℝ} (hcont : Continuous h) {k : ℝ} (hk : 0 ≤ k)
    (hO : Asymptotics.IsBigO (Bornology.cobounded (EucSpace d)) h (fun x => ‖x‖ ^ k)) (x : EucSpace d) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ‖x‖ ≤ R → ∀ y ∈ ball x R, |h y| ≤ C * R ^ k := by
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨R₀, -, hR₀⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1 hc
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EucSpace d) R₀).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨|c| * 2 ^ k + |B|, fun R hR1 hxR y hy => ?_⟩
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hRk : 1 ≤ R ^ k := Real.one_le_rpow hR1 hk
  have h2k : 0 ≤ (2 : ℝ) ^ k := Real.rpow_nonneg zero_le_two k
  have hy2 : ‖y‖ ≤ 2 * R := by
    have h1 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
    have h2 : ‖y - x‖ < R := by rwa [mem_ball, dist_eq_norm] at hy
    linarith
  by_cases hyR₀ : R₀ ≤ ‖y‖
  · have h1 := hR₀ (show y ∈ {z : EucSpace d | R₀ ≤ ‖z‖} from hyR₀)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) k), Real.norm_eq_abs] at h1
    have h3 : ‖y‖ ^ k ≤ 2 ^ k * R ^ k := by
      rw [← Real.mul_rpow zero_le_two hR0]
      exact Real.rpow_le_rpow (norm_nonneg y) hy2 hk
    have h4 : c * ‖y‖ ^ k ≤ |c| * (2 ^ k * R ^ k) :=
      (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg (norm_nonneg y) k)).trans
        (mul_le_mul_of_nonneg_left h3 (abs_nonneg c))
    have h5 : 0 ≤ |B| * R ^ k := mul_nonneg (abs_nonneg B) (zero_le_one.trans hRk)
    nlinarith
  · have hyB : y ∈ closedBall (0 : EucSpace d) R₀ := by
      rw [mem_closedBall, dist_zero_right]
      exact (not_le.1 hyR₀).le
    have h1 := hB y hyB
    rw [Real.norm_eq_abs] at h1
    have h4 : |B| ≤ |B| * R ^ k := le_mul_of_one_le_right (abs_nonneg B) hRk
    have h5 : 0 ≤ |c| * 2 ^ k * R ^ k := mul_nonneg (mul_nonneg (abs_nonneg c) h2k) (zero_le_one.trans hRk)
    nlinarith [le_abs_self B]

/-- Solution of `x.harmonic-polynomial-growth`, lines 1034-1044: for `h` harmonic in `ℝ^d` with `h = O(|x|^k)`, every `x`
and every `α` of order `m` have a constant `C_{α,x}`, not depending on `R`, with `|D^α h(x)| ≤ C_{α,x} R^{k-m}` for all
`R ≥ max(1, |x|)`. The printed chain: `|D^α h(x)| ≤ sup_{𝔹(x,R)} |h| ∫ |D^α η_R|` (`abs_mixedPartial_le_iSup`), the
supremum is at most `C R^k` (`exists_bound_ball_of_isBigO`), and `∫ |D^α η_R| = R^{-m} ∫ |D^α η|`
(`integral_abs_mixedPartial_mollifierScaled`), so `C_{α,x} = C ∫ |D^α η|`. -/
theorem abs_mixedPartial_le_rpow (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn univ h) {k : ℝ}
    (hk : 0 ≤ k) (hO : Asymptotics.IsBigO (Bornology.cobounded (EucSpace d)) h (fun x => ‖x‖ ^ k))
    {m : ℕ} (α : Fin m → Fin d) (x : EucSpace d) :
    ∃ C : ℝ, ∀ R : ℝ, max 1 ‖x‖ ≤ R → |mixedPartial α h x| ≤ C * R ^ (k - m) := by
  have hcont : Continuous h := contDiffOn_univ.1 (hh.contDiffOn hd) |>.continuous
  obtain ⟨C, hC⟩ := exists_bound_ball_of_isBigO hcont hk hO x
  refine ⟨C * ∫ y, |mixedPartial α (mollifier d) y|, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := le_of_max_le_left hR
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hsup : (⨆ y : ball x R, |h (y : EucSpace d)|) ≤ C * R ^ k := by
    haveI : Nonempty (ball x R) := ⟨⟨x, mem_ball_self hRpos⟩⟩
    exact ciSup_le fun y => hC R hR1 (le_of_max_le_right hR) y y.2
  have hint : 0 ≤ ∫ y, |mixedPartial α (mollifierScaled d R) y| := integral_nonneg fun _ => abs_nonneg _
  have hpow : R ^ k * R⁻¹ ^ m = R ^ (k - m) := by
    rw [Real.rpow_sub hRpos, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  rw [← hpow]
  calc |mixedPartial α h x|
      ≤ (⨆ y : ball x R, |h (y : EucSpace d)|) * ∫ y, |mixedPartial α (mollifierScaled d R) y| :=
        abs_mixedPartial_le_iSup hd hh hRpos α x
    _ ≤ C * R ^ k * ∫ y, |mixedPartial α (mollifierScaled d R) y| := mul_le_mul_of_nonneg_right hsup hint
    _ = C * R ^ k * (R⁻¹ ^ m * ∫ y, |mixedPartial α (mollifier d) y|) := by
        rw [integral_abs_mixedPartial_mollifierScaled hRpos]
    _ = (C * ∫ y, |mixedPartial α (mollifier d) y|) * (R ^ k * R⁻¹ ^ m) := by ring

/-- Solution of `x.harmonic-polynomial-growth`, lines 1044-1045: "Let `m = ⌊k⌋ + 1`, so that `m > k`. Letting `R → ∞`
shows that every derivative of order `m` vanishes at every point": for `m > k`, `D^α h(x) = 0` for every `α` of order `m`
and every `x`, since `C_{α,x} R^{k-m} → 0` (`tendsto_rpow_neg_atTop`). -/
theorem mixedPartial_eq_zero (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn univ h) {k : ℝ} (hk : 0 ≤ k)
    (hO : Asymptotics.IsBigO (Bornology.cobounded (EucSpace d)) h (fun x => ‖x‖ ^ k))
    {m : ℕ} (hkm : k < m) (α : Fin m → Fin d) (x : EucSpace d) : mixedPartial α h x = 0 := by
  obtain ⟨C, hC⟩ := abs_mixedPartial_le_rpow hd hh hk hO α x
  have hlim : Tendsto (fun R : ℝ => C * R ^ (k - m)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (y := (m : ℝ) - k) (by linarith)).const_mul C
    rw [mul_zero] at h1
    refine h1.congr fun R => ?_
    rw [neg_sub]
  have h2 : |mixedPartial α h x| ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨max 1 ‖x‖, hC⟩)
  exact abs_nonpos_iff.1 h2

/-- Exercise `x.harmonic-polynomial-growth` (solution lines 1025-1048): a harmonic function `h` on `ℝ^d` (`d ≥ 1`) with
`h(x) = O(|x|^k)` as `|x| → ∞` (`k ≥ 0`) is a polynomial in `x_1, …, x_d` of total degree at most `⌊k⌋`. With
`m = ⌊k⌋ + 1 > k` (line 1044), every `D^α h` of order `m` vanishes (`mixedPartial_eq_zero`), and Taylor's theorem
(`exists_mvPolynomial_of_mixedPartial_eq_zero`) gives the polynomial; `h` is smooth by `t.harmonicsmooth`
(`IsMVHarmonicOn.contDiffOn`). -/
theorem exists_mvPolynomial_of_isBigO (hd : 1 ≤ d) {k : ℝ} (hk : 0 ≤ k) {h : EucSpace d → ℝ}
    (hh : IsMVHarmonicOn univ h)
    (hO : Asymptotics.IsBigO (Bornology.cobounded (EucSpace d)) h (fun x => ‖x‖ ^ k)) :
    ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ ⌊k⌋₊ ∧ ∀ x, h x = MvPolynomial.eval (fun i => x i) p :=
  exists_mvPolynomial_of_mixedPartial_eq_zero (contDiffOn_univ.1 (hh.contDiffOn hd)) fun α y =>
    mixedPartial_eq_zero hd hh hk hO (by push_cast; exact Nat.lt_floor_add_one k) α y

end LaplacianGrowth.Continuum.PolyGrowth
