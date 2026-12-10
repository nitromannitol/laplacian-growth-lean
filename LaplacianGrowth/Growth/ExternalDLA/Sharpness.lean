import LaplacianGrowth.Growth.ExternalDLA.Beurling

/-!
# `p.horizontal-beurling-sharpness` (book pin `65beea4`, `chapter-external-dla.tex`)

The harmonic measure from infinity at an endpoint of the horizontal segment `𝒥_n = {0, 𝐞_1, …, (n-1)𝐞_1}` is of order
`n^{-1/2}`, so the exponent `1/2` of `t.beurling` cannot be improved (Proposition `p.horizontal-beurling-sharpness`,
statement lines 493-507, proof lines 509-564). Unless said otherwise, line numbers are lines of
`chapter-external-dla.tex`; `DP` is `chapter-discrete-potential-theory.tex`.

Readings as in `Beurling.lean`: `ℤ²` is `Fin 2 → ℤ`, `|x|` is `zdNorm x`, `ℋ_K` is `extHarmonicMeasure K`, `a` and `κ`
are `potentialKernel 2` and `potentialKappa`, `μ_{0,n}` (the book's arcsine law on `[0, n]`) is `arcsineLaw 0 n`,
`𝒥_n` is `horizontalSegment n`, `k𝐞_1` is `![k, 0]`. The function `U_{𝒥_n}` of `l.external-harmonic-measure-exists`(b)
(DP lines 2476-2479), the potential of `ℋ_{𝒥_n}` minus its value on `𝒥_n`, is a function `U` given with the defining
identity of the library form `ExternalHarmonicMeasure.external_harmonic_measure_exists` (the value on `𝒥_n` taken at
the origin).

Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* Lines 511-516, the function `F(w) = ∑_{j=1}^n μ_{0,n}([j - 1, j]) a(w - (j - 1)𝐞_1)`: the function `beurlingF` of
  the proof of `t.beurling` (`Beurling.lean`) at the points `y_j = (j - 1)𝐞_1` (`horizontalPoint`), whose set is `𝒥_n`
  (`image_horizontalPoint`).
* Line 517, "As there, `F` is harmonic off `𝒥_n` and `F - a` is bounded": `laplacian_beurlingF`,
  `beurlingF_sub_bounded` of `Beurling.lean`, used in `horizontal_U_lower`.
* Lines 517-526, `eq:horizontal-potential`, `|F(k𝐞_1) - (1/2π) ∫ log|k - t| μ_{0,n}(dt) - κ| ≤ 4C₁/√n` for every
  integer `k`: `horizontal_potential`, from the second assertion of `l.kernel-log-error` with `r = |k - t|` and
  `l.arcsine-log-error` (library `arcsine_log_error`); `||k - (j - 1)| - |k - t|| < 1` for `j - 1 < t < j`
  (lines 518-519) through `zdNorm_horizontal` (FILL: `|k𝐞_1| = |k|`) and `horizontal_sub`.
* Lines 527-529, for `0 ≤ k ≤ n - 1` the integral is `log(n/4) = ∫ log t μ_{0,n}(dt)`, by `l.arcsine-potential`(a)
  (library `ArcsinePotential.arcsine_potential_a`, with `circle_identity` of `LogError.lean`):
  `horizontal_integral_eq`.
* Lines 531-541, the first two inequalities of the display, `U_{𝒥_n}(-M𝐞_1) ≥ F(-M𝐞_1) - max_{𝒥_n} F ≥
  (1/2π) ∫ log(1 + M/t) μ_{0,n}(dt) - 8C₁/√n`: `horizontal_U_lower`, from `eq:external-potential-comparison`
  (`external_potential_comparison` of `Beurling.lean`) and `eq:horizontal-potential` at `k = -M` and on `𝒥_n`; the
  integrand identity `log(M + t) - log t = log(1 + M/t)` for `t > 0` is `integral_log_one_add_div`.
* Lines 539 and 542-544, the last inequality of the display, "we kept only `0 < t < 1`, on which the density
  `1/(π√(t(n - t)))` of `μ_{0,n}` is at least `1/(π√(nt))` and `log(1 + M/t) ≥ log(1 + M)`, and used
  `∫_0^1 t^{-1/2} dt = 2`": `arcsineLaw_Ioo_zero_one_ge` (the density bound and `∫_0^1 t^{-1/2} dt = 2` give
  `μ_{0,n}((0, 1)) ≥ 2/(π√n)`) and `integral_log_one_add_div_ge` (keep only `0 < t < 1`, where
  `log(1 + M/t) ≥ log(1 + M)`; elsewhere the integrand is nonnegative).
* Lines 544-545, "Now choose `M` so that the numerator is at least one": in `horizontal_beurling_sharpness`,
  `M = ⌈exp(π²(1 + 8C₁))⌉ + 2 ≥ 2`.
* Lines 547-549, "Since `U_{𝒥_n}` is nonnegative and harmonic off `𝒥_n`, its value at `-k𝐞_1` is at least a quarter
  of its value at `-(k + 1)𝐞_1`, for every `k ≥ 1`": `quarter_le_of_harmonic`, `neg_horizontal_not_mem`,
  `neg_horizontal_sub_single`; "iterating for `1 ≤ k < M`" (line 552), `U(-𝐞_1) ≥ 4^{1-M} U(-M𝐞_1)`:
  `horizontal_iterate`.
* Lines 549-555, "By part (b) of `l.external-harmonic-measure-exists`, `ℋ_{𝒥_n}(0)` is the sum of `U_{𝒥_n}` over the
  four neighbors of the origin", so `ℋ_{𝒥_n}(0) ≥ U_{𝒥_n}(-𝐞_1)`: `U_neg_le_extHarmonicMeasure`.
* Lines 560-561, "The reflection through the midpoint of the segment exchanges its endpoints, so their harmonic
  measures are equal": FILL, reflection invariance of the harmonic measure from infinity,
  `extHarmonicMeasure_reflect` (for a finite nonempty `K` with `c - K = K`, `ℋ_K(c - z) = ℋ_K(z)`: the measure
  `z ↦ ℋ_K(c - z)` is a probability measure on `K` whose potential is constant on `K`, because `a` is even, so it is
  `ℋ_K` by the uniqueness of part (a) of `l.external-harmonic-measure-exists`), with `c = (n - 1)𝐞_1`
  (`horizontalSegment_reflect`).
* Lines 561-563, "The upper bound follows from Theorem `t.beurling`, since `𝒥_n` has a point at distance `j - 1`
  from the origin for every `1 ≤ j ≤ n`": in `horizontal_beurling_sharpness`, from the library `beurling` with
  `y = (j - 1)𝐞_1` (`zdNorm_horizontalPoint`); the constant is `max(C, 1)`, so that it is positive.
* The constant `C₁ = 2C₀ + 2/π ≥ 0` of `l.kernel-log-error` (line 361; `exists_kernel_log_two_add`,
  `kernel_log_error_of_two_add`), nonnegative as lines 519-524 use (they bound `C₁` times an integral by `C₁` times
  `4/√n`). The proposition holds with `c = 4^{1-M}` and `C = max(C_B, 1)`, `C_B` the constant of `t.beurling`:
  `horizontal_beurling_sharpness`, the body of the frozen statement `p_horizontal_beurling_sharpness`.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace LaplacianGrowth.ExternalDLA

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### The points `(j - 1)𝐞_1` and the segment (lines 496 and 513) -/

/-- The point `y_j = (j - 1)𝐞_1` that carries the mass `μ_{0,n}([j - 1, j])` in `F` (line 513). -/
def horizontalPoint (j : ℕ) : Fin 2 → ℤ := ![(j : ℤ) - 1, 0]

/-- Lines 511-516: the points `(j - 1)𝐞_1`, `1 ≤ j ≤ n`, form the segment `𝒥_n`. -/
theorem image_horizontalPoint (n : ℕ) : (Finset.Icc 1 n).image horizontalPoint = horizontalSegment n := by
  ext x
  rw [Finset.mem_image, mem_horizontalSegment]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
    refine ⟨j - 1, by omega, ?_⟩
    rw [horizontalPoint, Nat.cast_sub hj1, Nat.cast_one]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    rw [horizontalPoint]
    push_cast
    rw [add_sub_cancel_right]

/-- FILL (line 519): `|k𝐞_1| = |k|`. -/
theorem zdNorm_horizontal (a : ℤ) : zdNorm (![a, 0] : Fin 2 → ℤ) = |(a : ℝ)| := by
  unfold zdNorm
  simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

/-- `k𝐞_1 - (j - 1)𝐞_1 = (k - (j - 1))𝐞_1`. -/
theorem horizontal_sub (k : ℤ) (j : ℕ) :
    (![k, 0] : Fin 2 → ℤ) - horizontalPoint j = ![k - ((j : ℤ) - 1), 0] := by
  ext i
  fin_cases i <;> simp [horizontalPoint]

/-- Lines 562-563: the point `(j - 1)𝐞_1` is at distance `j - 1` from the origin, for `j ≥ 1`. -/
theorem zdNorm_horizontalPoint {j : ℕ} (hj : 1 ≤ j) : zdNorm (horizontalPoint j) = (j : ℝ) - 1 := by
  rw [horizontalPoint, zdNorm_horizontal]
  push_cast
  exact abs_of_nonneg (by have : (1 : ℝ) ≤ j := by exact_mod_cast hj
                          linarith)

/-! ### `eq:horizontal-potential` (lines 517-529) -/

/-- Lines 517-526, `eq:horizontal-potential`: for every integer `k`,
`|F(k𝐞_1) - (1/2π) ∫ log|k - t| μ_{0,n}(dt) - κ| ≤ 4C₁/√n`, where `F` is `beurlingF` at the points `(j - 1)𝐞_1`. For
almost every `t` (in `(0, n)`, not an integer, `t ≠ k`), with `j = ⌊t⌋ + 1` we have `j - 1 < t < j`, so
`||k - (j - 1)| - |k - t|| < 1` (lines 518-519), and the second assertion of `l.kernel-log-error` (`hker`, constant
`C₁ ≥ 0`) with `r = |k - t|` (lines 519-520) bounds `|a(k𝐞_1 - (j - 1)𝐞_1) - (1/2π) log|k - t| - κ|` by
`C₁ log(1 + 1/|k - t|)`. Integrating against `μ_{0,n}` (`F(k𝐞_1) = ∫ a(k𝐞_1 - y(t)) μ_{0,n}(dt)`,
`beurlingF_eq_integral`) and using `l.arcsine-log-error` at `s = k` (line 521) gives the bound. -/
theorem horizontal_potential {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hker : ∀ r : ℝ, 0 < r → ∀ z : Fin 2 → ℤ, |zdNorm z - r| ≤ 2 →
      |potentialKernel 2 z - (1 / (2 * π)) * Real.log r - potentialKappa| ≤ C₁ * Real.log (1 + 1 / r))
    {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    |beurlingF n horizontalPoint ![k, 0] - (1 / (2 * π)) * ∫ t, Real.log |(k : ℝ) - t| ∂arcsineLaw 0 n -
      potentialKappa| ≤ 4 * C₁ / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  haveI := ArcsinePotential.isProbabilityMeasure_arcsineLaw (α := 0) (β := (n : ℝ)) hn0
  obtain ⟨hIF, hF⟩ := beurlingF_eq_integral hn horizontalPoint ![k, 0]
  obtain ⟨hIlog, -, -⟩ := ArcsinePotential.arcsine_potential_a circle_identity hn0 (k : ℝ)
  obtain ⟨hIerr, hEerr⟩ := arcsine_log_error hn0 (k : ℝ)
  have hpt : ∀ᵐ t ∂arcsineLaw 0 n,
      ‖potentialKernel 2 (![k, 0] - horizontalPoint (⌊t⌋₊ + 1)) - (1 / (2 * π)) * Real.log |(k : ℝ) - t| -
        potentialKappa‖ ≤ C₁ * Real.log (1 + 1 / |(k : ℝ) - t|) := by
    filter_upwards [ae_mem_Ioo_ne_nat (n : ℝ), ArcsinePotential.ae_ne 0 n (k : ℝ)] with t htn htk
    obtain ⟨ht1, ht2⟩ := floor_bounds htn.1.1.le
    have hr : 0 < |(k : ℝ) - t| := abs_pos.2 (sub_ne_zero.2 htk.symm)
    have hz : zdNorm (![k, 0] - horizontalPoint (⌊t⌋₊ + 1)) =
        |(k : ℝ) - (((⌊t⌋₊ + 1 : ℕ) : ℝ) - 1)| := by
      rw [horizontal_sub, zdNorm_horizontal]
      push_cast
      ring_nf
    have hdist : abs (zdNorm (![k, 0] - horizontalPoint (⌊t⌋₊ + 1)) - |(k : ℝ) - t|) ≤ 2 := by
      rw [hz]
      have h1 := abs_abs_sub_abs_le_abs_sub ((k : ℝ) - (((⌊t⌋₊ + 1 : ℕ) : ℝ) - 1)) ((k : ℝ) - t)
      have h2 : |((k : ℝ) - (((⌊t⌋₊ + 1 : ℕ) : ℝ) - 1)) - ((k : ℝ) - t)| ≤ 1 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    rw [Real.norm_eq_abs]
    exact hker _ hr _ hdist
  have hg : Integrable (fun t => C₁ * Real.log (1 + 1 / |(k : ℝ) - t|)) (arcsineLaw 0 n) := hIerr.const_mul _
  have hbound := norm_integral_le_of_norm_le hg hpt
  have hsplit : ∫ t, (potentialKernel 2 (![k, 0] - horizontalPoint (⌊t⌋₊ + 1)) -
      (1 / (2 * π)) * Real.log |(k : ℝ) - t| - potentialKappa) ∂arcsineLaw 0 n =
      beurlingF n horizontalPoint ![k, 0] - (1 / (2 * π)) * ∫ t, Real.log |(k : ℝ) - t| ∂arcsineLaw 0 n -
        potentialKappa := by
    have hA : Integrable (fun t => potentialKernel 2 (![k, 0] - horizontalPoint (⌊t⌋₊ + 1)) -
        (1 / (2 * π)) * Real.log |(k : ℝ) - t|) (arcsineLaw 0 n) := hIF.sub (hIlog.const_mul _)
    rw [integral_sub hA (integrable_const _), integral_sub hIF (hIlog.const_mul _),
      integral_const_mul, integral_const, hF]
    simp
  rw [hsplit, Real.norm_eq_abs, integral_const_mul] at hbound
  calc _ ≤ C₁ * ∫ t, Real.log (1 + 1 / |(k : ℝ) - t|) ∂arcsineLaw 0 n := hbound
    _ ≤ C₁ * (4 / Real.sqrt n) := mul_le_mul_of_nonneg_left hEerr hC₁
    _ = 4 * C₁ / Real.sqrt n := by ring

/-- Lines 527-529: for `0 ≤ k ≤ n - 1` the integral of `eq:horizontal-potential` equals
`log(n/4) = ∫ log t μ_{0,n}(dt)`, by `l.arcsine-potential`(a) (`ArcsinePotential.arcsine_potential_a` at `s = k` and
at `s = 0`, where `log|0 - t| = log t`). -/
theorem horizontal_integral_eq {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk0 : 0 ≤ k) (hkn : k ≤ (n : ℤ) - 1) :
    ∫ t, Real.log |(k : ℝ) - t| ∂arcsineLaw 0 n = Real.log (n / 4) ∧
      Real.log (n / 4) = ∫ t, Real.log t ∂arcsineLaw 0 n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hk : (k : ℝ) ∈ Icc (0 : ℝ) n := by
    constructor
    · exact_mod_cast hk0
    · have : (k : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hkn
      linarith
  obtain ⟨-, -, hEk⟩ := ArcsinePotential.arcsine_potential_a circle_identity hn0 (k : ℝ)
  obtain ⟨-, -, hE0⟩ := ArcsinePotential.arcsine_potential_a circle_identity hn0 0
  refine ⟨by rw [hEk hk, sub_zero], ?_⟩
  have h0 := hE0 ⟨le_rfl, hn0.le⟩
  simp only [zero_sub, abs_neg, Real.log_abs, sub_zero] at h0
  exact h0.symm

/-! ### The lower bound at `-M𝐞_1` (lines 531-545) -/

/-- Line 537: for `M ≥ 0`, `t ↦ log(1 + M/t)` is integrable under `μ_{0,n}` and
`∫ log(1 + M/t) μ_{0,n}(dt) = ∫ log|-M - t| μ_{0,n}(dt) - ∫ log t μ_{0,n}(dt)`: for `t > 0` (almost every `t`),
`log|-M - t| - log t = log((M + t)/t) = log(1 + M/t)`; both integrands are integrable by `l.arcsine-potential`(a). -/
theorem integral_log_one_add_div {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (fun t => Real.log (1 + M / t)) (arcsineLaw 0 n) ∧
      ∫ t, Real.log (1 + M / t) ∂arcsineLaw 0 n =
        ∫ t, Real.log |-M - t| ∂arcsineLaw 0 n - ∫ t, Real.log t ∂arcsineLaw 0 n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨hIM, -, -⟩ := ArcsinePotential.arcsine_potential_a circle_identity hn0 (-M)
  obtain ⟨hI0, -, -⟩ := ArcsinePotential.arcsine_potential_a circle_identity hn0 0
  have hI0' : Integrable (fun t => Real.log t) (arcsineLaw 0 n) :=
    hI0.congr (Eventually.of_forall fun t => by simp only [zero_sub, abs_neg, Real.log_abs])
  have hae : (fun t => Real.log |-M - t| - Real.log t) =ᵐ[arcsineLaw 0 n] fun t => Real.log (1 + M / t) := by
    filter_upwards [ArcsinePotential.ae_mem_Ioo 0 n] with t ht
    have ht0 : 0 < t := ht.1
    rw [show -M - t = -(M + t) by ring, abs_neg, abs_of_pos (by linarith), ← Real.log_div (by linarith) ht0.ne',
      add_div, div_self ht0.ne', add_comm]
  refine ⟨(hIM.sub hI0').congr hae, ?_⟩
  rw [← integral_sub hIM hI0', integral_congr_ae hae]

/-- Lines 531-538, the first two inequalities of the display: `U_{𝒥_n}(-M𝐞_1) ≥ F(-M𝐞_1) - max_{𝒥_n} F ≥
(1/2π) ∫ log(1 + M/t) μ_{0,n}(dt) - 8C₁/√n`. The first is `eq:external-potential-comparison`
(`external_potential_comparison`, `F` harmonic off `𝒥_n` with `F - a` bounded, line 517); the second is
`eq:horizontal-potential` at `k = -M` (`F(-M𝐞_1) ≥ (1/2π) ∫ log|-M - t| μ_{0,n}(dt) + κ - 4C₁/√n`) and on `𝒥_n`
(`F ≤ (1/2π) ∫ log t μ_{0,n}(dt) + κ + 4C₁/√n` there, lines 527-529), with `integral_log_one_add_div`. -/
theorem horizontal_U_lower {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hker : ∀ r : ℝ, 0 < r → ∀ z : Fin 2 → ℤ, |zdNorm z - r| ≤ 2 →
      |potentialKernel 2 z - (1 / (2 * π)) * Real.log r - potentialKappa| ≤ C₁ * Real.log (1 + 1 / r))
    {n : ℕ} (hn : 1 ≤ n) {U : (Fin 2 → ℤ) → ℝ}
    (hU : ∀ x, U x = ∑ v ∈ horizontalSegment n,
        extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
      ∑ v ∈ horizontalSegment n,
        extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) v * potentialKernel 2 (0 - v))
    (M : ℕ) :
    (1 / (2 * π)) * ∫ t, Real.log (1 + M / t) ∂arcsineLaw 0 n - 8 * C₁ / Real.sqrt n ≤ U ![-(M : ℤ), 0] := by
  have h0 : (0 : Fin 2 → ℤ) ∈ horizontalSegment n :=
    mem_horizontalSegment.2 ⟨0, by omega, by ext i; fin_cases i <;> simp⟩
  have hK : (horizontalSegment n).Nonempty := ⟨0, h0⟩
  have hharm : ∀ x ∉ horizontalSegment n, (zd 2).laplacian (beurlingF n horizontalPoint) x = 0 :=
    fun x hx => laplacian_beurlingF n horizontalPoint (by rwa [image_horizontalPoint])
  have hcomp := (external_potential_comparison (horizontalSegment n) hK h0 hU (beurlingF n horizontalPoint) hharm
    (beurlingF_sub_bounded hn horizontalPoint) ![-(M : ℤ), 0]).2
  have hmax : (horizontalSegment n).sup' hK (beurlingF n horizontalPoint) ≤
      (1 / (2 * π)) * ∫ t, Real.log t ∂arcsineLaw 0 n + potentialKappa + 4 * C₁ / Real.sqrt n := by
    refine Finset.sup'_le _ _ fun v hv => ?_
    obtain ⟨k, hk, rfl⟩ := mem_horizontalSegment.1 hv
    have h := abs_le.1 (horizontal_potential hC₁ hker hn (k : ℤ))
    obtain ⟨hI, hI'⟩ := horizontal_integral_eq hn (Int.natCast_nonneg k) (by omega)
    rw [Int.cast_natCast] at hI h
    rw [hI, hI'] at h
    linarith [h.2]
  have hM := abs_le.1 (horizontal_potential hC₁ hker hn (-(M : ℤ)))
  obtain ⟨-, hE⟩ := integral_log_one_add_div hn (Nat.cast_nonneg (α := ℝ) M)
  have hcast : ((-(M : ℤ) : ℤ) : ℝ) = -(M : ℝ) := by push_cast; ring
  rw [hcast] at hM
  rw [hE, mul_sub]
  have e : 8 * C₁ / Real.sqrt n = 4 * C₁ / Real.sqrt n + 4 * C₁ / Real.sqrt n := by ring
  linarith [hM.1]

/-- Lines 542-544, "the density `1/(π√(t(n - t)))` of `μ_{0,n}` is at least `1/(π√(nt))`" on `0 < t < 1`, "and used
`∫_0^1 t^{-1/2} dt = 2`": `μ_{0,n}((0, 1)) ≥ 2/(π√n)` for `n ≥ 1` (`ArcsinePotential.arcsineLaw_apply`, Mathlib's
`integral_rpow` with exponent `-1/2`). -/
theorem arcsineLaw_Ioo_zero_one_ge {n : ℕ} (hn : 1 ≤ n) :
    2 / (π * Real.sqrt n) ≤ (arcsineLaw 0 n).real (Ioo 0 1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  haveI := ArcsinePotential.isProbabilityMeasure_arcsineLaw (α := 0) (β := (n : ℝ)) hn0
  have hrpow : ∫ t in Ioo (0 : ℝ) 1, t ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num), Real.one_rpow]
    norm_num
  have hint : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num : (-1 : ℝ) < -(1 / 2))).1).mono_set
      Ioo_subset_Ioc_self
  have hset : Ioo (0 : ℝ) n ∩ Ioo 0 1 = Ioo 0 1 :=
    inter_eq_right.2 (Ioo_subset_Ioo_right hn1)
  have key : ENNReal.ofReal (2 / (π * Real.sqrt n)) ≤ arcsineLaw 0 n (Ioo 0 1) := by
    rw [ArcsinePotential.arcsineLaw_apply measurableSet_Ioo, hset]
    have hpos : 0 < π * Real.sqrt n := by positivity
    calc ENNReal.ofReal (2 / (π * Real.sqrt n))
        = ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, (π * Real.sqrt n)⁻¹ * t ^ (-(1 / 2 : ℝ))) := by
          rw [integral_const_mul, hrpow, div_eq_inv_mul, mul_comm]
      _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((π * Real.sqrt n)⁻¹ * t ^ (-(1 / 2 : ℝ))) := by
          refine ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact mul_nonneg (inv_nonneg.2 hpos.le) (Real.rpow_nonneg ht.1.le _)
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (π * Real.sqrt ((t - 0) * (n - t)))) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ENNReal.ofReal_le_ofReal ?_
          have ht0 : 0 < t := ht.1
          have hnt : 0 < n - t := by linarith [ht.2]
          have hle : Real.sqrt (t * (n - t)) ≤ Real.sqrt n * Real.sqrt t := by
            rw [← Real.sqrt_mul hn0.le]
            exact Real.sqrt_le_sqrt (by nlinarith)
          have hsq : 0 < Real.sqrt (t * (n - t)) := Real.sqrt_pos.2 (mul_pos ht0 hnt)
          rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow, sub_zero]
          calc (π * Real.sqrt n)⁻¹ * (Real.sqrt t)⁻¹ = 1 / (π * (Real.sqrt n * Real.sqrt t)) := by
                rw [one_div, ← mul_assoc]
                exact (mul_inv (π * Real.sqrt n) (Real.sqrt t)).symm
            _ ≤ 1 / (π * Real.sqrt (t * (n - t))) :=
                one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hle Real.pi_pos.le)
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 key

/-- Lines 539 and 542-544, the last inequality of the display (before the factor `1/2π`): for `M ≥ 0`,
`∫ log(1 + M/t) μ_{0,n}(dt) ≥ log(1 + M) · 2/(π√n)`. "We kept only `0 < t < 1`", on which
`log(1 + M/t) ≥ log(1 + M)` (the integrand is nonnegative elsewhere), and `μ_{0,n}((0, 1)) ≥ 2/(π√n)`
(`arcsineLaw_Ioo_zero_one_ge`). -/
theorem integral_log_one_add_div_ge {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 0 ≤ M) :
    Real.log (1 + M) * (2 / (π * Real.sqrt n)) ≤ ∫ t, Real.log (1 + M / t) ∂arcsineLaw 0 n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  haveI := ArcsinePotential.isProbabilityMeasure_arcsineLaw (α := 0) (β := (n : ℝ)) hn0
  have hlog : 0 ≤ Real.log (1 + M) := Real.log_nonneg (by linarith)
  have hle : ∀ᵐ t ∂arcsineLaw 0 n, (Ioo 0 1).indicator (fun _ => Real.log (1 + M)) t ≤ Real.log (1 + M / t) := by
    filter_upwards [ArcsinePotential.ae_mem_Ioo 0 n] with t ht
    by_cases h1 : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem h1]
      exact Real.log_le_log (by linarith) (by linarith [le_div_self hM h1.1 h1.2.le])
    · rw [indicator_of_notMem h1]
      exact Real.log_nonneg (by have := div_nonneg hM ht.1.le; linarith)
  have h := integral_mono_ae ((integrable_const _).indicator measurableSet_Ioo)
    (integral_log_one_add_div hn hM).1 hle
  rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul] at h
  calc Real.log (1 + M) * (2 / (π * Real.sqrt n)) ≤ Real.log (1 + M) * (arcsineLaw 0 n).real (Ioo 0 1) :=
        mul_le_mul_of_nonneg_left (arcsineLaw_Ioo_zero_one_ge hn) hlog
    _ = (arcsineLaw 0 n).real (Ioo 0 1) * Real.log (1 + M) := mul_comm _ _
    _ ≤ _ := h

/-! ### From `-M𝐞_1` to the origin (lines 547-559) -/

/-- Lines 547-549: if `U ≥ 0` is harmonic at `x`, then `U(x) ≥ U(x - 𝐞_1)/4` (the four neighbours of `x` add up to
`4U(x)`). -/
theorem quarter_le_of_harmonic {U : (Fin 2 → ℤ) → ℝ} (hU0 : ∀ x, 0 ≤ U x) {x : Fin 2 → ℤ}
    (hx : (zd 2).laplacian U x = 0) : U (x - Pi.single 0 1) / 4 ≤ U x := by
  rw [zd_laplacian_apply, Fin.sum_univ_two] at hx
  have := hU0 (x + Pi.single 0 1)
  have := hU0 (x + Pi.single 1 1)
  have := hU0 (x - Pi.single 1 1)
  linarith

/-- Lines 547-549: `-k𝐞_1 ∉ 𝒥_n` for `k ≥ 1`. -/
theorem neg_horizontal_not_mem {n k : ℕ} (hk : 1 ≤ k) : (![-(k : ℤ), 0] : Fin 2 → ℤ) ∉ horizontalSegment n := by
  rw [mem_horizontalSegment]
  rintro ⟨m, -, h⟩
  have := congrFun h 0
  simp at this
  omega

/-- Line 549: `-k𝐞_1 - 𝐞_1 = -(k + 1)𝐞_1`. -/
theorem neg_horizontal_sub_single (k : ℕ) :
    (![-(k : ℤ), 0] : Fin 2 → ℤ) - Pi.single 0 1 = ![-((k + 1 : ℕ) : ℤ), 0] := by
  ext i
  fin_cases i <;> simp
  ring

/-- Lines 547-556, "iterating for `1 ≤ k < M`": if `U ≥ 0` is harmonic off `𝒥_n`, then
`U(-𝐞_1) ≥ 4^{1-M} U(-M𝐞_1)` for every `M ≥ 1` (here `U(-M𝐞_1)/4^{M-1}`), from `quarter_le_of_harmonic` at
`-k𝐞_1 ∉ 𝒥_n`. -/
theorem horizontal_iterate {n : ℕ} {U : (Fin 2 → ℤ) → ℝ} (hU0 : ∀ x, 0 ≤ U x)
    (hharm : ∀ x ∉ (horizontalSegment n : Set (Fin 2 → ℤ)), (zd 2).laplacian U x = 0) {M : ℕ} (hM : 1 ≤ M) :
    U ![-(M : ℤ), 0] / 4 ^ (M - 1) ≤ U ![-1, 0] := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hq := quarter_le_of_harmonic hU0 (hharm _ (by
      rw [Finset.mem_coe]; exact neg_horizontal_not_mem (n := n) hk))
    rw [neg_horizontal_sub_single] at hq
    have e : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [e, pow_succ]
    calc U ![-((k + 1 : ℕ) : ℤ), 0] / (4 ^ (k - 1) * 4) = U ![-((k + 1 : ℕ) : ℤ), 0] / 4 / 4 ^ (k - 1) := by
          rw [div_div, mul_comm]
      _ ≤ U ![-(k : ℤ), 0] / 4 ^ (k - 1) := div_le_div_of_nonneg_right hq (by positivity)
      _ ≤ U ![-1, 0] := ih

/-- Lines 549-555: "By part (b) of `l.external-harmonic-measure-exists`, `ℋ_{𝒥_n}(0)` is the sum of `U_{𝒥_n}` over
the four neighbors of the origin" (`Δ U(0) = ℋ(0)`, `U(0) = 0`), so `ℋ_{𝒥_n}(0) ≥ U_{𝒥_n}(-𝐞_1)` (`U ≥ 0`). Stated
for any finite `K ∋ 0`. -/
theorem U_neg_le_extHarmonicMeasure (K : Finset (Fin 2 → ℤ)) (h0 : (0 : Fin 2 → ℤ) ∈ K) {U : (Fin 2 → ℤ) → ℝ}
    (hU : ∀ x, U x = ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
      ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (0 - v)) :
    U ![-1, 0] ≤ extHarmonicMeasure (K : Set (Fin 2 → ℤ)) 0 := by
  obtain ⟨hU0, hzero, -, hlap, -⟩ :=
    (ExternalHarmonicMeasure.external_harmonic_measure_exists K ⟨0, h0⟩).2.1 0 h0 U hU
  rw [← hlap 0 h0, zd_laplacian_apply, Fin.sum_univ_two, hzero 0 h0, zero_add, zero_add]
  have e : (0 : Fin 2 → ℤ) - Pi.single 0 1 = ![-1, 0] := by
    ext i
    fin_cases i <;> simp
  rw [e]
  have := hU0 (Pi.single 0 1)
  have := hU0 (Pi.single 1 1)
  have := hU0 (0 - Pi.single 1 1)
  linarith

/-! ### Reflection (lines 560-561) -/

/-- FILL (lines 560-561, "The reflection through the midpoint of the segment exchanges its endpoints, so their harmonic
measures are equal"): reflection invariance of the harmonic measure from infinity. Let `K ⊂ ℤ²` be finite and nonempty
with `c - z ∈ K` for every `z ∈ K` (`K` is invariant under the reflection `z ↦ c - z` through the point `c/2`). Then
`ℋ_K(c - z) = ℋ_K(z)` for `z ∈ K`: the measure `ν(z) = ℋ_K(c - z)` is a probability measure on `K`, and its potential
at `x ∈ K` is `∑_w ℋ_K(w) a(x - (c - w)) = (a * ℋ_K)(c - x)` (`a` is even, `ExternalHarmonicMeasure.pk_sub_comm`),
constant on `K`; so `ν = ℋ_K` by the uniqueness of part (a) of `l.external-harmonic-measure-exists`. -/
theorem extHarmonicMeasure_reflect (K : Finset (Fin 2 → ℤ)) (hK : K.Nonempty) (c : Fin 2 → ℤ)
    (hKc : ∀ z ∈ K, c - z ∈ K) {z : Fin 2 → ℤ} (hz : z ∈ K) :
    extHarmonicMeasure (K : Set (Fin 2 → ℤ)) (c - z) = extHarmonicMeasure (K : Set (Fin 2 → ℤ)) z := by
  obtain ⟨⟨-, h0, h1, ⟨c₀, hc₀⟩, huniq⟩, -, -⟩ := ExternalHarmonicMeasure.external_harmonic_measure_exists K hK
  set H := extHarmonicMeasure (K : Set (Fin 2 → ℤ)) with hH
  have hsum : ∀ g : (Fin 2 → ℤ) → ℝ, ∑ v ∈ K, g (c - v) = ∑ w ∈ K, g w := fun g =>
    Finset.sum_nbij' (fun v => c - v) (fun w => c - w) (fun v hv => hKc v hv) (fun w hw => hKc w hw)
      (fun v _ => sub_sub_cancel c v) (fun w _ => sub_sub_cancel c w) (fun v _ => rfl)
  refine huniq (fun v => H (c - v)) (fun v hv => h0 _ (hKc v hv)) (by rw [hsum H]; exact h1) ⟨c₀, fun x hx => ?_⟩
    z hz
  calc ∑ v ∈ K, H (c - v) * potentialKernel 2 (x - v)
      = ∑ w ∈ K, H w * potentialKernel 2 (x - (c - w)) := by
        rw [← hsum (fun w => H w * potentialKernel 2 (x - (c - w)))]
        simp only [sub_sub_cancel]
    _ = ∑ w ∈ K, H w * potentialKernel 2 ((c - x) - w) := Finset.sum_congr rfl fun w _ => by
        rw [ExternalHarmonicMeasure.pk_sub_comm, show c - w - x = c - x - w by abel]
    _ = c₀ := hc₀ _ (hKc x hx)

/-- Line 560: the reflection `z ↦ (n - 1)𝐞_1 - z` through the midpoint of `𝒥_n` maps `𝒥_n` to itself. -/
theorem horizontalSegment_reflect (n : ℕ) :
    ∀ z ∈ horizontalSegment n, (![(n : ℤ) - 1, 0] : Fin 2 → ℤ) - z ∈ horizontalSegment n := by
  intro z hz
  obtain ⟨m, hm, rfl⟩ := mem_horizontalSegment.1 hz
  refine mem_horizontalSegment.2 ⟨n - 1 - m, by omega, ?_⟩
  ext i
  fin_cases i <;> simp
  omega

/-! ### `p.horizontal-beurling-sharpness` (lines 493-564) -/

/-- `p.horizontal-beurling-sharpness` (lines 493-507, proof lines 509-564): there are absolute constants `c, C > 0`
such that, for every integer `n ≥ 1`, with `𝒥_n = {0, 𝐞_1, …, (n-1)𝐞_1}` (`horizontalSegment n`),
`c/√n ≤ ℋ_{𝒥_n}(0) = ℋ_{𝒥_n}((n-1)𝐞_1) ≤ C/√n`. The body of the frozen statement
`p_horizontal_beurling_sharpness`. With `C₁ = 2C₀ + 2/π ≥ 0` (line 361) and `M ≥ 2` such that
`log(1 + M)/π² - 8C₁ ≥ 1` (lines 544-545), `U_{𝒥_n}(-M𝐞_1) ≥ 1/√n` (`horizontal_U_lower`,
`integral_log_one_add_div_ge`), so `ℋ_{𝒥_n}(0) ≥ U_{𝒥_n}(-𝐞_1) ≥ 4^{1-M}/√n` (lines 553-559,
`U_neg_le_extHarmonicMeasure`, `horizontal_iterate`); the equality is the reflection through the midpoint
(`extHarmonicMeasure_reflect`, lines 560-561), and the upper bound is `t.beurling` at the origin (`beurling`,
lines 561-563). -/
theorem horizontal_beurling_sharpness : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    c / Real.sqrt n ≤ extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) 0 ∧
      extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) 0 =
        extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) ![(n : ℤ) - 1, 0] ∧
      extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) ![(n : ℤ) - 1, 0] ≤ C / Real.sqrt n := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_kernel_log_two_add
  have hC₁ : 0 ≤ 2 * C₀ + 2 / π := by positivity
  have hker := fun (r : ℝ) (hr : 0 < r) (z : Fin 2 → ℤ) => (kernel_log_error_of_two_add hC₀ h₀ hr z).2
  obtain ⟨CB, hCB⟩ := beurling
  -- lines 544-545: choose `M ≥ 2` with `log(1 + M)/π² - 8C₁ ≥ 1`
  set M : ℕ := ⌈Real.exp (π ^ 2 * (1 + 8 * (2 * C₀ + 2 / π)))⌉₊ + 2 with hM_def
  have hM2 : 2 ≤ M := by omega
  have hMnum : 1 ≤ Real.log (1 + M) / π ^ 2 - 8 * (2 * C₀ + 2 / π) := by
    have hπ2 : 0 < π ^ 2 := by positivity
    have hexp : Real.exp (π ^ 2 * (1 + 8 * (2 * C₀ + 2 / π))) ≤ 1 + M := by
      have := Nat.le_ceil (Real.exp (π ^ 2 * (1 + 8 * (2 * C₀ + 2 / π))))
      rw [hM_def]
      push_cast
      linarith
    have hlog := (Real.le_log_iff_exp_le (by positivity)).2 hexp
    rw [le_sub_iff_add_le, le_div_iff₀ hπ2]
    linarith
  refine ⟨1 / 4 ^ (M - 1), max CB 1, by positivity, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have h0 : (0 : Fin 2 → ℤ) ∈ horizontalSegment n :=
    mem_horizontalSegment.2 ⟨0, by omega, by ext i; fin_cases i <;> simp⟩
  have hK : (horizontalSegment n).Nonempty := ⟨0, h0⟩
  set U : (Fin 2 → ℤ) → ℝ := fun x => ∑ v ∈ horizontalSegment n,
      extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
    ∑ v ∈ horizontalSegment n,
      extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) v * potentialKernel 2 (0 - v) with hU_def
  have hU : ∀ x, U x = ∑ v ∈ horizontalSegment n,
      extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
    ∑ v ∈ horizontalSegment n,
      extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) v * potentialKernel 2 (0 - v) := fun _ => rfl
  obtain ⟨hU0, -, hharm, -, -⟩ :=
    (ExternalHarmonicMeasure.external_harmonic_measure_exists (horizontalSegment n) hK).2.1 0 h0 U hU
  -- lines 531-545: `U(-M𝐞_1) ≥ (log(1 + M)/π² - 8C₁)/√n ≥ 1/√n`
  have hlow := horizontal_U_lower hC₁ hker hn hU M
  have hint := integral_log_one_add_div_ge hn (Nat.cast_nonneg (α := ℝ) M)
  have hUM : 1 / Real.sqrt n ≤ U ![-(M : ℤ), 0] := by
    have e : (1 / (2 * π)) * (Real.log (1 + M) * (2 / (π * Real.sqrt n))) - 8 * (2 * C₀ + 2 / π) / Real.sqrt n =
        (Real.log (1 + M) / π ^ 2 - 8 * (2 * C₀ + 2 / π)) / Real.sqrt n := by
      field_simp
    have h1 : 1 / Real.sqrt n ≤ (Real.log (1 + M) / π ^ 2 - 8 * (2 * C₀ + 2 / π)) / Real.sqrt n :=
      div_le_div_of_nonneg_right hMnum hsq.le
    have h2 : (1 / (2 * π)) * (Real.log (1 + M) * (2 / (π * Real.sqrt n))) ≤
        (1 / (2 * π)) * ∫ t, Real.log (1 + M / t) ∂arcsineLaw 0 n :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    linarith
  -- lines 547-559: `ℋ(0) ≥ U(-𝐞_1) ≥ 4^{1-M} U(-M𝐞_1) ≥ 4^{1-M}/√n`
  have hiter := horizontal_iterate hU0 hharm (by omega : 1 ≤ M)
  have hH := U_neg_le_extHarmonicMeasure (horizontalSegment n) h0 hU
  have hlower : 1 / 4 ^ (M - 1) / Real.sqrt n ≤ extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) 0 := by
    calc 1 / 4 ^ (M - 1) / Real.sqrt n = 1 / Real.sqrt n / 4 ^ (M - 1) := by ring
      _ ≤ U ![-(M : ℤ), 0] / 4 ^ (M - 1) := div_le_div_of_nonneg_right hUM (by positivity)
      _ ≤ U ![-1, 0] := hiter
      _ ≤ _ := hH
  -- lines 560-561: the reflection through the midpoint
  have heq : extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) 0 =
      extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) ![(n : ℤ) - 1, 0] := by
    have h := extHarmonicMeasure_reflect (horizontalSegment n) hK ![(n : ℤ) - 1, 0] (horizontalSegment_reflect n) h0
    rw [sub_zero] at h
    exact h.symm
  -- lines 561-563: the upper bound from `t.beurling`
  have hup : extHarmonicMeasure (horizontalSegment n : Set (Fin 2 → ℤ)) 0 ≤ CB / Real.sqrt n := by
    refine hCB n hn (horizontalSegment n) 0 h0 fun j hj1 hjn => ⟨horizontalPoint j, ?_, ?_⟩
    · rw [← image_horizontalPoint]
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hj1, hjn⟩)
    · rw [sub_zero, zdNorm_horizontalPoint hj1]
      exact ⟨le_rfl, by linarith⟩
  refine ⟨hlower, heq, ?_⟩
  rw [← heq]
  exact hup.trans (div_le_div_of_nonneg_right (le_max_left _ _) hsq.le)

end LaplacianGrowth.ExternalDLA
