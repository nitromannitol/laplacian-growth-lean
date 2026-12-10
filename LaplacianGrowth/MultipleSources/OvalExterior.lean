import LaplacianGrowth.MultipleSources.OvalDisks
import LaplacianGrowth.MultipleSources.PotentialC1
import LaplacianGrowth.Continuum.Planar
import LaplacianGrowth.Continuum.SuperharmonicPotential
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# `t.ms-oval`, Step 2: outside the oval `w_a` and `∇w_a` vanish (`chapter-multiple-sources.tex`, book pin `65beea4`)

Theorem `t.ms-oval` (statement lines 157-167), the conjunct "`w_a` and `∇w_a` vanish on `ℂ ∖ 𝒪_a`" (lines 160-161) for
`0 ≤ a < r₀`, following Step 2 of its proof (lines 232-265). The moments `eq:ms-moments` (lines 247-252),
`∫_{𝒪_a} w^ℓ dA(w) = a^ℓ + (-a)^ℓ`, and the measurability of `𝒪_a` are hypotheses here (`hmom`, `hmeas`). Map of the Lean
names to the book (FILL = a step the book leaves to the reader):

* Lines 253-257, the expansion `log|z - w| = log|z| - Re Σ_{ℓ ≥ 1} w^ℓ/(ℓ z^ℓ)` for `|w| < |z|`: `hasSum_log_expansion`
  and `log_norm_sub_eq` (FILL: Mathlib's `Complex.hasSum_taylorSeries_neg_log`, `Σ u^ℓ/ℓ = -log(1 - u)`, at `u = w/z`).
* Lines 253-258, "the uniformly convergent expansion and `eq:ms-moments` give `w_a(z) = 0`" for `|z| > R ≥ sup |w|`:
  `hasSum_integral_oval` (FILL: the term-by-term integration, the terms being bounded by `(R/|z|)^ℓ` on `𝒪_a`),
  `integral_neg_log_oval` (the moments turn the integrated series into the expansion at `w = ±a`),
  `volume_real_oval_eq_two` (line 252, the zeroth moment is the area `2`), `integral_log_norm_sub_oval`
  (`∫_{𝒪_a} log|z - w| dA(w) = log|z - a| + log|z + a|`), and `potentialW_eq_zero_of_lt_norm`.
* Lines 259-260, "The exterior of `cl 𝒪_a` is connected, since `𝒪_a` is star-shaped about the origin" (FILL):
  `starConvex_oval`, `smul_notMem_closure_oval` (the closure is star-shaped too) and
  `isPreconnected_compl_closure_oval` (each point of the exterior is joined along its ray to a large circle).
* Lines 260-262, "There `w_a` is harmonic": `isMVHarmonicOn_potentialW`, from `isMVHarmonicOn_cGreen_sub` (`𝒢` is
  harmonic off `0`, `chapter-continuous-potential-theory.tex` line 977), `isMVHarmonicOn_cPotential_oval` (FILL: Lemma
  `l.superharmonicpotential` (b), `chapter-continuous-potential-theory.tex` lines 1093-1098, `𝒢σ` is harmonic off the
  closed support of `σ`), and `isMVHarmonicAt_add`, `isMVHarmonicAt_sub` (FILL: sums and differences of harmonic
  functions are harmonic). "`∂ₓw_a - i∂ᵧw_a` is holomorphic by Subsection `ss.planar-harmonic`": the library's
  `Planar.differentiableOn_partialXSubIPartialY` (`chapter-continuous-potential-theory.tex` lines 397-401).
* Lines 262-264, "This function vanishes near infinity, so by the identity theorem it vanishes on the entire exterior,
  and `w_a` is constant there, hence zero": `potentialW_eq_zero_of_notMem_closure` (the identity theorem is Mathlib's
  `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`; FILL: `∂ₓu - i∂ᵧu = 0` gives `Du = 0`,
  `fderiv_eq_zero_of_partialXSubIPartialY_eq_zero`, and a function with zero derivative on a connected open set is
  constant, Mathlib's `IsOpen.is_const_of_fderiv_eq_zero`).
* Lines 264-265, "By Lemma `l.ms-potential-c1`, `w_a` and its gradient are continuous, so they also vanish on the
  boundary": `potentialW_eq_zero_and_hasFDerivAt_of_lt`, with `mem_closure_compl_closure_oval` (FILL: each point of
  `ℂ ∖ 𝒪_a` is a limit of points `t z`, `t ↓ 1`, of the exterior of `cl 𝒪_a`). Lemma `l.ms-potential-c1` (lines 187-194)
  is the library's `PotentialC1.contDiff_cPotential`, and `C¹` away from the sources is `OvalDisks.contDiffOn_potentialW`.

The value `𝒢(0)` of the library is never used: every point where `𝒢(· ∓ a)` is evaluated in a harmonicity or
differentiability argument lies off the sources `±a ∈ 𝒪_a` (lines 233-234, `ofReal_mem_oval`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.MultipleSources.OvalExterior

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.MultipleSources

/-! ### The expansion of `log|z - w|` (lines 253-257) -/

/-- Lines 253-257, the series of the expansion: `Σ_{ℓ ≥ 1} w^ℓ/(ℓ z^ℓ) = -log(1 - w/z)` for `|w| < |z|` (FILL: Mathlib's
`Complex.hasSum_taylorSeries_neg_log` at `u = w/z`; the term `ℓ = 0` is `w⁰/(0 · z⁰) = 0` in Lean). -/
theorem hasSum_log_expansion {z w : ℂ} (hw : ‖w‖ < ‖z‖) :
    HasSum (fun ℓ : ℕ => w ^ ℓ / (ℓ * z ^ ℓ)) (-Complex.log (1 - w / z)) := by
  have hz : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg w).trans_lt hw)
  have hu : ‖w / z‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hz)]
    exact hw
  convert Complex.hasSum_taylorSeries_neg_log hu using 1
  funext ℓ
  rw [div_pow, div_div, mul_comm (ℓ : ℂ)]

/-- Lines 253-257, the expansion `log|z - w| = log|z| - Re Σ_{ℓ ≥ 1} w^ℓ/(ℓ z^ℓ)` for `|w| < |z|`, the sum being
`-log(1 - w/z)` (`hasSum_log_expansion`; FILL: `|z - w| = |z| |1 - w/z|` and `Re log u = log|u|`). -/
theorem log_norm_sub_eq {z w : ℂ} (hw : ‖w‖ < ‖z‖) :
    Real.log ‖z - w‖ = Real.log ‖z‖ - (-Complex.log (1 - w / z)).re := by
  have hz : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg w).trans_lt hw)
  have hu : ‖w / z‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hz)]
    exact hw
  have h1 : 1 - w / z ≠ 0 := by
    intro h
    have h' : w / z = 1 := by linear_combination -h
    rw [h', norm_one] at hu
    exact lt_irrefl _ hu
  have he : z - w = z * (1 - w / z) := by field_simp
  rw [he, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 h1), Complex.neg_re, Complex.log_re]
  ring

/-! ### Term-by-term integration over `𝒪_a` and the moments (lines 247-258) -/

variable {a : ℝ}

/-- `𝒪_a` lies in a closed disk `𝔹̄(0, R)`, `R ≥ 0` (`isBounded_oval`; `R ≥ 0` since `0 ∈ 𝒪_a` for `a < r₀`). -/
theorem exists_oval_subset_closedBall (ha : a < r₀) : ∃ R : ℝ, 0 ≤ R ∧ oval a ⊆ closedBall (0 : ℂ) R := by
  obtain ⟨R, hR⟩ := (isBounded_oval a).subset_closedBall 0
  exact ⟨R, by simpa using hR (zero_mem_oval ha), hR⟩

/-- `𝒪_a` has finite area (it is bounded, `isBounded_oval`). -/
theorem isFiniteMeasure_restrict_oval (a : ℝ) : IsFiniteMeasure (volume.restrict (oval a)) :=
  isFiniteMeasure_restrict.2 (isBounded_oval a).measure_lt_top.ne

/-- Line 252, "the zeroth moment is `2`": the area of `𝒪_a` is the moment `ℓ = 0` of `eq:ms-moments`, `|𝒪_a| = 2`. -/
theorem volume_real_oval_eq_two (hmom : ∀ ℓ : ℕ, ∫ z in oval a, z ^ ℓ = (a : ℂ) ^ ℓ + (-(a : ℂ)) ^ ℓ) :
    volume.real (oval a) = 2 := by
  have h0 := hmom 0
  simp only [pow_zero, setIntegral_const, Complex.real_smul, mul_one] at h0
  have h2 : ((volume.real (oval a) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by rw [h0]; norm_num
  exact_mod_cast h2

/-- Lines 253-258, FILL (the term-by-term integration of the uniformly convergent expansion): for `|z| > R` with
`𝒪_a ⊂ 𝔹̄(0, R)`, `∫_{𝒪_a} -log(1 - w/z) dA(w) = Σ_ℓ (∫_{𝒪_a} w^ℓ dA(w))/(ℓ z^ℓ)`. On `𝒪_a` the terms are bounded by
`(R/|z|)^ℓ`, a convergent geometric series, and `𝒪_a` has finite area (Mathlib's
`hasSum_integral_of_summable_integral_norm`). -/
theorem hasSum_integral_oval (hmeas : MeasurableSet (oval a)) {R : ℝ} (hR0 : 0 ≤ R)
    (hO : oval a ⊆ closedBall 0 R) {z : ℂ} (hz : R < ‖z‖) :
    HasSum (fun ℓ : ℕ => (∫ w in oval a, w ^ ℓ) / (ℓ * z ^ ℓ)) (∫ w in oval a, -Complex.log (1 - w / z)) := by
  haveI := isFiniteMeasure_restrict_oval a
  have hz0 : 0 < ‖z‖ := hR0.trans_lt hz
  have hint : ∀ ℓ : ℕ, Integrable (fun w : ℂ => w ^ ℓ / (ℓ * z ^ ℓ)) (volume.restrict (oval a)) := fun ℓ =>
    (((continuous_pow ℓ).div_const _).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hO
  have hq0 : 0 ≤ R / ‖z‖ := div_nonneg hR0 hz0.le
  have hq1 : R / ‖z‖ < 1 := (div_lt_one hz0).2 hz
  have hbound : ∀ ℓ : ℕ, ∀ w ∈ oval a, ‖w ^ ℓ / (ℓ * z ^ ℓ)‖ ≤ (R / ‖z‖) ^ ℓ := by
    intro ℓ w hw
    have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 (hO hw)
    have e : w ^ ℓ / (ℓ * z ^ ℓ) = (w / z) ^ ℓ / ℓ := by rw [div_pow, div_div, mul_comm (ℓ : ℂ)]
    rw [e, norm_div, norm_pow, Complex.norm_natCast, norm_div]
    have h1 : (‖w‖ / ‖z‖) ^ ℓ ≤ (R / ‖z‖) ^ ℓ :=
      pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hz0.le) (div_le_div_of_nonneg_right hwR hz0.le) ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · exact (div_le_self (pow_nonneg (div_nonneg (norm_nonneg _) hz0.le) _) (Nat.one_le_cast.2 hℓ)).trans h1
  have hsum : Summable fun ℓ : ℕ => ∫ w in oval a, ‖w ^ ℓ / (ℓ * z ^ ℓ)‖ := by
    refine Summable.of_nonneg_of_le (fun ℓ => integral_nonneg fun w => norm_nonneg _) (fun ℓ => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (volume.real (oval a)))
    calc ∫ w in oval a, ‖w ^ ℓ / (ℓ * z ^ ℓ)‖ ≤ ∫ w in oval a, (R / ‖z‖) ^ ℓ :=
          setIntegral_mono_on (hint ℓ).norm (integrable_const _) hmeas (hbound ℓ)
      _ = volume.real (oval a) * (R / ‖z‖) ^ ℓ := by rw [setIntegral_const, smul_eq_mul]
  have key := hasSum_integral_of_summable_integral_norm hint hsum
  have e1 : (fun ℓ : ℕ => ∫ w in oval a, w ^ ℓ / (ℓ * z ^ ℓ)) =
      fun ℓ : ℕ => (∫ w in oval a, w ^ ℓ) / (ℓ * z ^ ℓ) := by
    funext ℓ
    exact integral_div _ _
  have e2 : ∫ w in oval a, ∑' ℓ : ℕ, w ^ ℓ / (ℓ * z ^ ℓ) = ∫ w in oval a, -Complex.log (1 - w / z) :=
    setIntegral_congr_fun hmeas fun w hw =>
      (hasSum_log_expansion ((mem_closedBall_zero_iff.1 (hO hw)).trans_lt hz)).tsum_eq
  rw [e1, e2] at key
  exact key

/-- Lines 247-258: with the moments `eq:ms-moments`, the integrated series is the expansion at the two sources,
`∫_{𝒪_a} -log(1 - w/z) dA(w) = -log(1 - a/z) - log(1 - (-a)/z)`, for `|z| > R ≥ sup_{𝒪_a} |w|` (the sources lie in
`𝒪_a`, lines 233-234, so `|±a| < |z|`). -/
theorem integral_neg_log_oval (ha0 : 0 ≤ a) (hmeas : MeasurableSet (oval a))
    (hmom : ∀ ℓ : ℕ, ∫ z in oval a, z ^ ℓ = (a : ℂ) ^ ℓ + (-(a : ℂ)) ^ ℓ) {R : ℝ} (hR0 : 0 ≤ R)
    (hO : oval a ⊆ closedBall 0 R) {z : ℂ} (hz : R < ‖z‖) :
    ∫ w in oval a, -Complex.log (1 - w / z) = -Complex.log (1 - a / z) + -Complex.log (1 - (-(a : ℂ)) / z) := by
  have h1 := hasSum_integral_oval hmeas hR0 hO hz
  simp only [hmom] at h1
  have haR : ‖(a : ℂ)‖ < ‖z‖ := (mem_closedBall_zero_iff.1 (hO (ofReal_mem_oval ha0).1)).trans_lt hz
  have haR' : ‖-(a : ℂ)‖ < ‖z‖ := by rwa [norm_neg]
  refine h1.unique ?_
  convert (hasSum_log_expansion haR).add (hasSum_log_expansion haR') using 1
  funext ℓ
  rw [add_div]

/-- Lines 253-258: `∫_{𝒪_a} log|z - w| dA(w) = log|z - a| + log|z + a|` for `|z| > R ≥ sup_{𝒪_a} |w|`. The expansion
(`log_norm_sub_eq`) integrated over `𝒪_a`, of area `2` (`volume_real_oval_eq_two`), and the integrated series
(`integral_neg_log_oval`), which is the expansion at `w = a` and `w = -a`. FILL: `-log(1 - w/z)` is continuous on
`𝔹̄(0, R)` (`1 - w/z` lies in the slit plane), hence integrable on `𝒪_a`. -/
theorem integral_log_norm_sub_oval (ha0 : 0 ≤ a) (hmeas : MeasurableSet (oval a))
    (hmom : ∀ ℓ : ℕ, ∫ z in oval a, z ^ ℓ = (a : ℂ) ^ ℓ + (-(a : ℂ)) ^ ℓ) {R : ℝ} (hR0 : 0 ≤ R)
    (hO : oval a ⊆ closedBall 0 R) {z : ℂ} (hz : R < ‖z‖) :
    ∫ w in oval a, Real.log ‖z - w‖ = Real.log ‖z - a‖ + Real.log ‖z + a‖ := by
  haveI := isFiniteMeasure_restrict_oval a
  have hz0 : 0 < ‖z‖ := hR0.trans_lt hz
  have hint : Integrable (fun w : ℂ => -Complex.log (1 - w / z)) (volume.restrict (oval a)) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 R) fun w hw => ?_).mono_set hO
    have hwz : ‖-(w / z)‖ < 1 := by
      rw [norm_neg, norm_div, div_lt_one hz0]
      exact (mem_closedBall_zero_iff.1 hw).trans_lt hz
    have hsl : 1 - w / z ∈ Complex.slitPlane := by
      have := Complex.mem_slitPlane_of_norm_lt_one hwz
      rwa [← sub_eq_add_neg] at this
    have hc : ContinuousAt (fun v : ℂ => 1 - v / z) w := by fun_prop
    exact (hc.clog hsl).neg.continuousWithinAt
  have hre_int : Integrable (fun w : ℂ => (-Complex.log (1 - w / z)).re) (volume.restrict (oval a)) := hint.re
  have hre : ∫ w in oval a, (-Complex.log (1 - w / z)).re = (∫ w in oval a, -Complex.log (1 - w / z)).re :=
    integral_re hint
  have hcongr : ∫ w in oval a, Real.log ‖z - w‖ =
      ∫ w in oval a, (Real.log ‖z‖ - (-Complex.log (1 - w / z)).re) :=
    setIntegral_congr_fun hmeas fun w hw => log_norm_sub_eq ((mem_closedBall_zero_iff.1 (hO hw)).trans_lt hz)
  have haR : ‖(a : ℂ)‖ < ‖z‖ := (mem_closedBall_zero_iff.1 (hO (ofReal_mem_oval ha0).1)).trans_lt hz
  have haR' : ‖-(a : ℂ)‖ < ‖z‖ := by rwa [norm_neg]
  rw [hcongr, integral_sub (integrable_const _) hre_int, setIntegral_const, hre,
    integral_neg_log_oval ha0 hmeas hmom hR0 hO hz, smul_eq_mul, volume_real_oval_eq_two hmom, log_norm_sub_eq haR,
    show z + (a : ℂ) = z - -(a : ℂ) by ring, log_norm_sub_eq haR', Complex.add_re]
  ring

/-- Lines 253-258: "For `|z| > sup_{w ∈ 𝒪_a} |w|`, the uniformly convergent expansion ... and `eq:ms-moments` give
`w_a(z) = 0`". Here `𝒪_a ⊂ 𝔹̄(0, R)` and `|z| > R`; `𝒢1_{𝒪_a}(z) = -(2π)⁻¹ ∫_{𝒪_a} log|z - w| dA(w)`
(`integral_log_norm_sub_oval`) equals `𝒢(z - a) + 𝒢(z + a)`. -/
theorem potentialW_eq_zero_of_lt_norm (ha0 : 0 ≤ a) (hmeas : MeasurableSet (oval a))
    (hmom : ∀ ℓ : ℕ, ∫ z in oval a, z ^ ℓ = (a : ℂ) ^ ℓ + (-(a : ℂ)) ^ ℓ) {R : ℝ} (hR0 : 0 ≤ R)
    (hO : oval a ⊆ closedBall 0 R) {z : ℂ} (hz : R < ‖z‖) : potentialW a z = 0 := by
  have hpot : cPotential ((oval a).indicator fun _ => (1 : ℝ)) z = ∫ w in oval a, cGreen (z - w) := by
    rw [cPotential_apply, ← integral_indicator hmeas]
    congr 1
    funext w
    by_cases hw : w ∈ oval a <;> simp [hw]
  rw [potentialW, hpot]
  simp only [cGreen_apply]
  rw [integral_const_mul, integral_log_norm_sub_oval ha0 hmeas hmom hR0 hO hz]
  ring

/-! ### The exterior of the closure is connected (lines 259-260) -/

/-- Lines 259-260, "`𝒪_a` is star-shaped about the origin" (FILL): for `a < r₀`, `t z ∈ 𝒪_a` for `z ∈ 𝒪_a` and
`0 ≤ t ≤ 1` (in the polar description of lines 34-38 the radius `t r ≤ r` keeps its angle). -/
theorem starConvex_oval (ha : a < r₀) : StarConvex ℝ 0 (oval a) := by
  rw [starConvex_zero_iff]
  intro z hz t ht0 ht1
  rw [oval_of_lt ha] at hz ⊢
  obtain ⟨r, θ, hr0, hr, rfl⟩ := hz
  refine ⟨t * r, θ, mul_nonneg ht0 hr0, (mul_le_of_le_one_left hr0 ht1).trans_lt hr, ?_⟩
  rw [Complex.real_smul]
  push_cast
  ring

/-- FILL (lines 259-260): the closure of `𝒪_a` is star-shaped about the origin too, so the ray `{t z : t ≥ 1}` from a
point `z` outside the closure stays outside (`v ↦ t⁻¹ v` is continuous and maps `𝒪_a` into itself). -/
theorem smul_notMem_closure_oval (ha : a < r₀) {z : ℂ} (hz : z ∉ closure (oval a)) {t : ℝ} (ht : 1 ≤ t) :
    t • z ∉ closure (oval a) := by
  intro h
  apply hz
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hmaps : MapsTo (fun v : ℂ => t⁻¹ • v) (oval a) (oval a) := fun v hv =>
    starConvex_zero_iff.1 (starConvex_oval ha) hv (inv_nonneg.2 ht0.le) (inv_le_one_of_one_le₀ ht)
  have := map_mem_closure (continuous_const_smul t⁻¹) h hmaps
  rwa [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] at this

/-- Lines 259-260, "The exterior of `cl 𝒪_a` is connected, since `𝒪_a` is star-shaped about the origin" (FILL): a
point `y` of the exterior is joined inside the exterior to the circle `|w| = ρ`, `ρ > R`, by the segment from `y` to
`(ρ/|y|) y` on its ray (`smul_notMem_closure_oval` for the points `t y`, `t ≥ 1`, and `|t y| ≥ ρ` for the others); the
circle is connected and lies outside `𝔹̄(0, R) ⊃ cl 𝒪_a`. -/
theorem isPreconnected_compl_closure_oval (ha : a < r₀) {R : ℝ} (hR0 : 0 ≤ R) (hO : oval a ⊆ closedBall 0 R) :
    IsPreconnected (closure (oval a))ᶜ := by
  have hcl : closure (oval a) ⊆ closedBall 0 R := closure_minimal hO isClosed_closedBall
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, R < ρ := ⟨R + 1, by linarith⟩
  have hsph : sphere (0 : ℂ) ρ ⊆ (closure (oval a))ᶜ := fun w hw hwc => by
    have h1 := mem_closedBall_zero_iff.1 (hcl hwc)
    rw [mem_sphere_zero_iff_norm] at hw
    linarith
  have hsc : IsPreconnected (sphere (0 : ℂ) ρ) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 ρ
  refine isPreconnected_of_forall (ρ : ℂ) fun y hy => ?_
  have hy0 : y ≠ 0 := fun h => hy (subset_closure (by rw [h]; exact zero_mem_oval ha))
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ρ / ‖y‖ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos (by linarith) hyn
  have hcy : c * ‖y‖ = ρ := by rw [hc, div_mul_cancel₀ _ hyn.ne']
  have hcys : c • y ∈ sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hc0.le, hcy]
  refine ⟨segment ℝ y (c • y) ∪ sphere 0 ρ, ?_, ?_, ?_, ?_⟩
  · refine union_subset ?_ hsph
    rintro p ⟨s, t, hs, ht, hst, rfl⟩ hp
    have hp' : s • y + t • c • y = (s + t * c) • y := by rw [smul_smul, ← add_smul]
    rw [hp'] at hp
    by_cases h1 : 1 ≤ s + t * c
    · exact smul_notMem_closure_oval ha hy h1 hp
    · replace h1 := not_le.1 h1
      have hnorm := mem_closedBall_zero_iff.1 (hcl hp)
      rw [norm_smul, Real.norm_of_nonneg (add_nonneg hs (mul_nonneg ht hc0.le))] at hnorm
      have hc1 : c < 1 := by nlinarith
      have hge : c ≤ s + t * c := by nlinarith
      have : ρ ≤ (s + t * c) * ‖y‖ := by
        rw [← hcy]
        exact mul_le_mul_of_nonneg_right hge hyn.le
      linarith
  · refine Or.inr ?_
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  · exact Or.inl (left_mem_segment ℝ y (c • y))
  · exact (convex_segment y (c • y)).isPreconnected.union (c • y) (right_mem_segment ℝ y (c • y)) hcys hsc

/-! ### `w_a` is harmonic on the exterior (lines 260-262) -/

/-- FILL: the difference of two functions harmonic at `x` is harmonic at `x`. -/
theorem isMVHarmonicAt_sub {u v : ℂ → ℝ} {x : ℂ} (hu : IsMVHarmonicAt u x) (hv : IsMVHarmonicAt v x) :
    IsMVHarmonicAt (fun z => u z - v z) x := by
  obtain ⟨U, hU, hUi, hUm⟩ := hu
  obtain ⟨V, hV, hVi, hVm⟩ := hv
  refine ⟨U ∩ V, inter_mem hU hV, (hUi.mono_set inter_subset_left).sub (hVi.mono_set inter_subset_right),
    fun y r hr hsub => ?_⟩
  have h1 := hUm y r hr (hsub.trans inter_subset_left)
  have h2 := hVm y r hr (hsub.trans inter_subset_right)
  simp only [setAverage_eq] at h1 h2 ⊢
  rw [integral_sub (hUi.mono_set (hsub.trans inter_subset_left)) (hVi.mono_set (hsub.trans inter_subset_right)),
    smul_sub, ← h1, ← h2]

/-- `𝒢(· - c)` is harmonic on `ℂ ∖ {c}` (`chapter-continuous-potential-theory.tex` line 977, "it is harmonic on
`ℝ^d ∖ {0}`": the library's `NewtonShell.isMVHarmonicOn_contGreen_sub`, read on `ℂ` through `Continuum.Planar.planarEquiv` with
`Planar.isMVHarmonicOn_planarEquiv_image_iff`). -/
theorem isMVHarmonicOn_cGreen_sub (c : ℂ) : IsMVHarmonicOn ({c}ᶜ : Set ℂ) (fun w => cGreen (w - c)) := by
  rw [← Planar.isMVHarmonicOn_planarEquiv_image_iff]
  have hpe : Planar.planarEquiv = Continuum.Planar.planarEquiv := rfl
  have himg : Planar.planarEquiv '' ({c}ᶜ : Set ℂ) = {Continuum.Planar.planarEquiv c}ᶜ := by
    rw [hpe, Set.image_compl_eq Continuum.Planar.planarEquiv.bijective, Set.image_singleton]
  have hfun : (fun w : ℂ => cGreen (w - c)) ∘ Planar.planarEquiv.symm = fun x => contGreen 2 (Continuum.Planar.planarEquiv c - x) := by
    funext x
    simp only [Function.comp_apply, cGreen, map_sub, LinearIsometryEquiv.apply_symm_apply]
    exact NewtonShell.contGreen_congr_norm (norm_sub_rev _ _)
  rw [himg, hfun]
  exact NewtonShell.isMVHarmonicOn_contGreen_sub le_rfl (Continuum.Planar.planarEquiv c)

/-- Lines 260-262, `𝒢1_{𝒪_a}` is harmonic off the closure of `𝒪_a`: FILL, Lemma `l.superharmonicpotential` (b)
(`chapter-continuous-potential-theory.tex` lines 1093-1098, "The potential `𝒢σ` is harmonic off the closed support of
`σ`"; the library's `SuperharmonicPotential.isMVHarmonicOn_contPotential`) for `σ = 1_{𝒪_a}`, read on `ℂ` through
`Continuum.Planar.planarEquiv`. The indicator is bounded, measurable, with compact support (`𝒪_a` is bounded), and it vanishes on the
open set `ℂ ∖ cl 𝒪_a`, which is therefore off its closed support. -/
theorem isMVHarmonicOn_cPotential_oval (hmeas : MeasurableSet (oval a)) :
    IsMVHarmonicOn (closure (oval a))ᶜ (cPotential ((oval a).indicator fun _ => (1 : ℝ))) := by
  have hpe : Planar.planarEquiv = Continuum.Planar.planarEquiv := rfl
  obtain ⟨R, hR⟩ := (isBounded_oval a).subset_closedBall 0
  set σ : EucSpace 2 → ℝ := fun x => (oval a).indicator (fun _ => (1 : ℝ)) (Continuum.Planar.planarEquiv.symm x) with hσ
  have hσm : Measurable σ := (measurable_const.indicator hmeas).comp Continuum.Planar.planarEquiv.symm.continuous.measurable
  have hσM : ∀ y, |σ y| ≤ 1 := fun y => by
    by_cases h : Continuum.Planar.planarEquiv.symm y ∈ oval a
    · simp [hσ, indicator_of_mem h]
    · simp [hσ, indicator_of_notMem h]
  have hσc : HasCompactSupport σ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EucSpace 2) R) fun x hx => ?_
    have hx' : Continuum.Planar.planarEquiv.symm x ∉ oval a := fun h => hx (by
      have := mem_closedBall_zero_iff.1 (hR h)
      rw [LinearIsometryEquiv.norm_map] at this
      exact mem_closedBall_zero_iff.2 this)
    simp [hσ, indicator_of_notMem hx']
  have hh := SuperharmonicPotential.isMVHarmonicOn_contPotential (d := 2) le_rfl hσm hσM hσc
  rw [← Planar.isMVHarmonicOn_planarEquiv_image_iff]
  have hfun : cPotential ((oval a).indicator fun _ => (1 : ℝ)) ∘ Planar.planarEquiv.symm = contPotential 2 σ := by
    funext x
    simp only [Function.comp_apply, cPotential, LinearIsometryEquiv.apply_symm_apply, hσ]
  rw [hfun]
  rintro _ ⟨z, hz, rfl⟩
  apply hh
  rw [mem_compl_iff, notMem_tsupport_iff_eventuallyEq, hpe]
  have hU : ∀ᶠ y in 𝓝 (Continuum.Planar.planarEquiv z), Continuum.Planar.planarEquiv.symm y ∈ (closure (oval a))ᶜ := by
    refine Continuum.Planar.planarEquiv.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact isClosed_closure.isOpen_compl.mem_nhds hz
  filter_upwards [hU] with y hy
  simp [hσ, indicator_of_notMem (fun h => hy (subset_closure h))]

/-- Lines 260-262, "There `w_a` is harmonic": `w_a = 𝒢(· - a) + 𝒢(· + a) - 𝒢1_{𝒪_a}` is harmonic on the exterior of
`cl 𝒪_a`, which contains neither source (`±a ∈ 𝒪_a`, lines 233-234, `ofReal_mem_oval`). -/
theorem isMVHarmonicOn_potentialW (ha0 : 0 ≤ a) (hmeas : MeasurableSet (oval a)) :
    IsMVHarmonicOn (closure (oval a))ᶜ (potentialW a) := by
  intro z hz
  have hza : z ≠ (a : ℂ) := fun h => hz (subset_closure (by rw [h]; exact (ofReal_mem_oval ha0).1))
  have hzb : z ≠ -(a : ℂ) := fun h => hz (subset_closure (by rw [h]; exact (ofReal_mem_oval ha0).2))
  have h1 := isMVHarmonicOn_cGreen_sub (a : ℂ) z hza
  have h2 := isMVHarmonicOn_cGreen_sub (-(a : ℂ)) z hzb
  have h3 := isMVHarmonicOn_cPotential_oval hmeas z hz
  convert isMVHarmonicAt_sub (isMVHarmonicAt_add h1 h2) h3 using 1
  funext w
  simp only [potentialW, sub_neg_eq_add]

/-! ### The identity theorem: `w_a` vanishes on the exterior (lines 262-264) -/

/-- FILL (lines 263-264, "`w_a` is constant there"): if `∂ₓu - i∂ᵧu = 0` at `z`, then `Du(z) = 0`. The real and
imaginary parts give `∂ₓu(z) = Du(z)(1) = 0` and `∂ᵧu(z) = Du(z)(i) = 0`, and an `ℝ`-linear form on `ℂ` that vanishes
at `1` and `i` is `0`. -/
theorem fderiv_eq_zero_of_partialXSubIPartialY_eq_zero {u : ℂ → ℝ} {z : ℂ}
    (h : Planar.partialXSubIPartialY u z = 0) : fderiv ℝ u z = 0 := by
  have h1 : fderiv ℝ u z 1 = 0 := by
    have := congrArg Complex.re h
    simpa [Planar.partialXSubIPartialY] using this
  have h2 : fderiv ℝ u z Complex.I = 0 := by
    have := congrArg Complex.im h
    simpa [Planar.partialXSubIPartialY] using this
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  rw [hv, map_add, map_smul, map_smul, h1, h2]
  simp

/-- Lines 258-264: `w_a` vanishes on the exterior `ℂ ∖ cl 𝒪_a`. It vanishes for `|z| > R` (lines 253-258,
`potentialW_eq_zero_of_lt_norm`), hence so does `g = ∂ₓw_a - i∂ᵧw_a` ("This function vanishes near infinity"); `g` is
holomorphic on the connected exterior (`isMVHarmonicOn_potentialW`, `Planar.differentiableOn_partialXSubIPartialY`,
`isPreconnected_compl_closure_oval`), so "by the identity theorem it vanishes on the entire exterior"
(`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`); then `Dw_a = 0` there
(`fderiv_eq_zero_of_partialXSubIPartialY_eq_zero`), "and `w_a` is constant there" (`IsOpen.is_const_of_fderiv_eq_zero`;
`w_a` is `C²` there, being harmonic), "hence zero". -/
theorem potentialW_eq_zero_of_notMem_closure (ha0 : 0 ≤ a) (ha : a < r₀) (hmeas : MeasurableSet (oval a))
    (hmom : ∀ ℓ : ℕ, ∫ z in oval a, z ^ ℓ = (a : ℂ) ^ ℓ + (-(a : ℂ)) ^ ℓ) {z : ℂ} (hz : z ∉ closure (oval a)) :
    potentialW a z = 0 := by
  obtain ⟨R, hR0, hO⟩ := exists_oval_subset_closedBall ha
  have hcl : closure (oval a) ⊆ closedBall 0 R := closure_minimal hO isClosed_closedBall
  have hEo : IsOpen (closure (oval a))ᶜ := isClosed_closure.isOpen_compl
  have hEc : IsPreconnected (closure (oval a))ᶜ := isPreconnected_compl_closure_oval ha hR0 hO
  have hharm := isMVHarmonicOn_potentialW ha0 hmeas
  have hg : DifferentiableOn ℂ (Planar.partialXSubIPartialY (potentialW a)) (closure (oval a))ᶜ :=
    Planar.differentiableOn_partialXSubIPartialY hEo hharm
  have hVo : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hfd : ∀ w : ℂ, R < ‖w‖ → fderiv ℝ (potentialW a) w = 0 := by
    intro w hw
    have h : potentialW a =ᶠ[𝓝 w] fun _ => 0 :=
      Filter.eventually_of_mem (hVo.mem_nhds hw) fun v hv => potentialW_eq_zero_of_lt_norm ha0 hmeas hmom hR0 hO hv
    rw [h.fderiv_eq]
    simp
  have hz₀ : R < ‖((R + 1 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hz₀E : ((R + 1 : ℝ) : ℂ) ∈ (closure (oval a))ᶜ := fun h => by
    have := mem_closedBall_zero_iff.1 (hcl h)
    linarith
  have hgz : Planar.partialXSubIPartialY (potentialW a) =ᶠ[𝓝 ((R + 1 : ℝ) : ℂ)] 0 := by
    filter_upwards [hVo.mem_nhds hz₀] with w hw
    simp [Planar.partialXSubIPartialY, hfd w hw]
  have hg0 := (hg.analyticOnNhd hEo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hEc hz₀E hgz
  have hC2 := ((Planar.isMVHarmonicOn_iff_contDiffOn_laplacian hEo).1 hharm).1
  have hdiff : DifferentiableOn ℝ (potentialW a) (closure (oval a))ᶜ := hC2.differentiableOn (by norm_num)
  have hfE : (closure (oval a))ᶜ.EqOn (fderiv ℝ (potentialW a)) 0 := fun w hw =>
    fderiv_eq_zero_of_partialXSubIPartialY_eq_zero (hg0 hw)
  rw [hEo.is_const_of_fderiv_eq_zero hEc hdiff hfE hz hz₀E]
  exact potentialW_eq_zero_of_lt_norm ha0 hmeas hmom hR0 hO hz₀

/-! ### The boundary, by continuity (lines 264-265) -/

/-- FILL (lines 264-265, "so they also vanish on the boundary"): for `a < r₀`, every `z ∉ 𝒪_a` is a limit of points of
the exterior of `cl 𝒪_a`, namely of `t z` as `t ↓ 1`. The closure of `𝒪_a` lies in the closed set
`{(x² + y²)² ≤ 2 r₀² (x² + y²) + 2 a² (x² - y²)}` (`mem_oval_iff_of_lt`, and `0 ∈ 𝒪_a`); `z ≠ 0` fails the strict
inequality, and then `t z`, `t > 1`, fails the weak one (the left side scales by `t⁴`, the right side by `t²`). -/
theorem mem_closure_compl_closure_oval (ha : a < r₀) {z : ℂ} (hz : z ∉ oval a) : z ∈ closure (closure (oval a))ᶜ := by
  have hz0 : z ≠ 0 := fun h => hz (by rw [h]; exact zero_mem_oval ha)
  have hOQ : oval a ⊆ {w : ℂ | (w.re ^ 2 + w.im ^ 2) ^ 2 ≤
      2 * r₀ ^ 2 * (w.re ^ 2 + w.im ^ 2) + 2 * a ^ 2 * (w.re ^ 2 - w.im ^ 2)} := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact ((mem_oval_iff_of_lt ha hw0).1 hw).le
  have hclQ := closure_minimal hOQ (isClosed_le (by fun_prop) (by fun_prop))
  have hzQ := not_lt.1 ((mem_oval_iff_of_lt ha hz0).not.1 hz)
  have hs : 0 < z.re ^ 2 + z.im ^ 2 := by
    have := Complex.normSq_pos.2 hz0
    rw [Complex.normSq_apply] at this
    nlinarith
  have hray : ∀ t : ℝ, 1 < t → (t : ℂ) * z ∈ (closure (oval a))ᶜ := by
    intro t ht hmem
    have h := hclQ hmem
    simp only [mem_setOf_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h
    have e1 : (t * z.re) ^ 2 + (t * z.im) ^ 2 = t ^ 2 * (z.re ^ 2 + z.im ^ 2) := by ring
    have e2 : (t * z.re) ^ 2 - (t * z.im) ^ 2 = t ^ 2 * (z.re ^ 2 - z.im ^ 2) := by ring
    rw [e1, e2] at h
    have ht2 : 1 < t ^ 2 := by nlinarith
    have h1 : t ^ 2 * (2 * r₀ ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * a ^ 2 * (z.re ^ 2 - z.im ^ 2)) ≤
        t ^ 2 * (z.re ^ 2 + z.im ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hzQ (sq_nonneg t)
    have h3 : 0 < t ^ 2 * (z.re ^ 2 + z.im ^ 2) ^ 2 * (t ^ 2 - 1) := by
      have : 0 < (z.re ^ 2 + z.im ^ 2) ^ 2 := by positivity
      have : 0 < t ^ 2 := by positivity
      exact mul_pos (mul_pos ‹_› ‹_›) (by linarith)
    nlinarith
  refine mem_closure_of_tendsto (b := 𝓝[>] (1 : ℝ)) (f := fun t : ℝ => (t : ℂ) * z) ?_ ?_
  · have h : Tendsto (fun t : ℝ => (t : ℂ) * z) (𝓝 1) (𝓝 z) := by
      have hc : Continuous (fun t : ℝ => (t : ℂ) * z) := by fun_prop
      have h1 := hc.tendsto 1
      simp only [Complex.ofReal_one, one_mul] at h1
      exact h1
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using hray t ht

/-- `t.ms-oval` (lines 160-161), Step 2 (lines 232-265), for `0 ≤ a < r₀`: `w_a` and `∇w_a` vanish on `ℂ ∖ 𝒪_a`. On
the exterior of `cl 𝒪_a` this is `potentialW_eq_zero_of_notMem_closure` (and the zero derivative of a function vanishing
on an open set). Lines 264-265, "By Lemma `l.ms-potential-c1`, `w_a` and its gradient are continuous, so they also vanish
on the boundary": `w_a` is `C¹` away from the sources (`OvalDisks.contDiffOn_potentialW`, with `𝒢1_{𝒪_a}` `C¹` by
`l.ms-potential-c1`, the library's `PotentialC1.contDiff_cPotential`), the points of `ℂ ∖ 𝒪_a` are off the sources and
are limits of exterior points (`mem_closure_compl_closure_oval`), so `w_a` and `Dw_a` vanish there too. The hypotheses are
the moments `eq:ms-moments` (lines 247-252) and the measurability of `𝒪_a`. -/
theorem potentialW_eq_zero_and_hasFDerivAt_of_lt (ha0 : 0 ≤ a) (ha : a < r₀) (hmeas : MeasurableSet (oval a))
    (hmom : ∀ ℓ : ℕ, ∫ z in oval a, z ^ ℓ = (a : ℂ) ^ ℓ + (-(a : ℂ)) ^ ℓ) :
    ∀ z ∉ oval a, potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z := by
  intro z hz
  have hEo : IsOpen (closure (oval a))ᶜ := isClosed_closure.isOpen_compl
  have h0E : ∀ w ∈ (closure (oval a))ᶜ, potentialW a w = 0 := fun w hw =>
    potentialW_eq_zero_of_notMem_closure ha0 ha hmeas hmom hw
  have hdE : ∀ w ∈ (closure (oval a))ᶜ, HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) w := fun w hw =>
    (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq (Filter.eventually_of_mem (hEo.mem_nhds hw) h0E)
  have hzE := mem_closure_compl_closure_oval ha hz
  have hza : z ≠ (a : ℂ) := fun h => hz (by rw [h]; exact (ofReal_mem_oval ha0).1)
  have hzb : z ≠ -(a : ℂ) := fun h => hz (by rw [h]; exact (ofReal_mem_oval ha0).2)
  have hc1 : ContDiff ℝ 1 (cPotential ((oval a).indicator fun _ => (1 : ℝ))) := by
    refine PotentialC1.contDiff_cPotential (measurable_const.indicator hmeas) (M := 1) (fun w => ?_)
      ((isBounded_oval a).subset support_indicator_subset)
    by_cases h : w ∈ oval a
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  have hs : {w : ℂ | w ≠ (a : ℂ) ∧ w ≠ -(a : ℂ)} ∈ 𝓝 z := (isOpen_ne.inter isOpen_ne).mem_nhds ⟨hza, hzb⟩
  have hCz : ContDiffAt ℝ 1 (potentialW a) z := (OvalDisks.contDiffOn_potentialW hc1).contDiffAt hs
  have hval : potentialW a z = 0 := by
    have h := mem_closure_image hCz.continuousAt hzE
    have hsub : potentialW a '' (closure (oval a))ᶜ ⊆ {0} := by
      rintro _ ⟨w, hw, rfl⟩
      exact h0E w hw
    simpa using closure_mono hsub h
  have hfz : fderiv ℝ (potentialW a) z = 0 := by
    have h := mem_closure_image (hCz.continuousAt_fderiv one_ne_zero) hzE
    have hsub : fderiv ℝ (potentialW a) '' (closure (oval a))ᶜ ⊆ {0} := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hdE w hw).fderiv
    simpa using closure_mono hsub h
  refine ⟨hval, ?_⟩
  rw [← hfz]
  exact (hCz.differentiableAt one_ne_zero).hasFDerivAt

end LaplacianGrowth.MultipleSources.OvalExterior
