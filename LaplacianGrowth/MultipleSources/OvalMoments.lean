import LaplacianGrowth.MultipleSources.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# `t.ms-oval`, Step 2, first half: the moments of the oval (`chapter-multiple-sources.tex`, book pin `65beea4`)

For `0 ≤ a < r₀` the shape `𝒪_a` is the oval `r² < 2 r₀² + 2 a² cos 2θ` (lines 37-38, the library's `oval a`). Step 2
of the proof of Theorem `t.ms-oval` (lines 232-252) first checks that the oval contains both sources and then computes
its moments, `eq:ms-moments` (lines 247-251): `∫_{𝒪_a} z^ℓ dA(z) = a^ℓ + (-a)^ℓ` for every `ℓ ≥ 0`, the zeroth moment
being `2`, also when `a = 0`. Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* Lines 233-234, "The oval contains both sources, since `2r₀² + 2a² > a²`": `sources_mem_oval`.
* Lines 235-240, polar coordinates for the even moments: `integral_oval_pow_two_mul_eq`, the book's display
  `∫_{𝒪_a} z^{2j} dA = (2j+2)⁻¹ ∫_0^{2π} e^{2jiθ} (2r₀² + a² e^{2iθ} + a² e^{-2iθ})^{j+1} dθ`. It is the case `ℓ = 2j`
  of `integral_oval_pow_eq_polar` (`∫_{𝒪_a} z^ℓ dA = (ℓ+2)⁻¹ ∫_0^{2π} e^{iℓθ} ρ(θ)^{ℓ+2} dθ` with
  `ρ(θ) = √(2r₀² + 2a² cos 2θ)` the boundary radius), proved with Mathlib's polar coordinates
  (`Complex.integral_comp_polarCoord_symm`, angles in `(-π, π)`) and Fubini, with these FILLs: the oval in polar
  coordinates, `polar_mem_oval_iff` (from the cartesian form `mem_oval_iff_of_lt`); the radial integral
  `∫_0^ρ r^{ℓ+1} dr = ρ^{ℓ+2}/(ℓ+2)`, `integral_Ioo_pow` and `integral_radial_oval`; the boundedness of the integrand
  in polar coordinates, `integrableOn_polar`; the move of the angle window `(-π, π)` to the book's `(0, 2π)` by
  `2π`-periodicity, `periodic_polarIntegrand`; and `2a² cos 2θ = a² e^{2iθ} + a² e^{-2iθ}`.
* Lines 241-245, "Only the terms of the expanded power that contain `e^{-2jiθ}` contribute ...":
  `integral_exp_mul_expandedPower`. The power is expanded as a sum over its terms (Mathlib's `Fintype.sum_pow`): a term
  is a choice `f : Fin (j+1) → Fin 3` of one of the three summands `2r₀²` (`0`), `a² e^{2iθ}` (`1`), `a² e^{-2iθ}`
  (`2`) in each of the `j+1` factors, and the book's `n₀, n₊, n₋` are the numbers `#{i | f i = 0}`, `#{i | f i = 1}`,
  `#{i | f i = 2}` of factors of each kind (`term_eq`). The FILL `integral_exp_int_mul_I`: `∫_0^{2π} e^{imθ} dθ` is
  `2π` for `m = 0` and `0` otherwise, so only the terms with `n₋ - n₊ = j` contribute. The book's count
  (`n₋ - n₊ = j` and `n₋ + n₊ + n₀ = j + 1` force `2n₊ + n₀ = 1`) is `count_iff`, with `n₋ + n₊ + n₀ = j + 1` from
  `card_factors` (FILL); the `j + 1` terms with `n₀ = 1`, `n₊ = 0` (the position of the factor `2r₀²`) are counted by
  `card_terms` (FILL), so the coefficient is `(j+1) 2r₀² a^{2j}`.
* Line 246, "Odd moments vanish by symmetry": `integral_oval_pow_of_odd`, from the FILL `neg_mem_oval_iff` (`𝒪_a` is
  symmetric under `z ↦ -z`) and the invariance of the area measure under `z ↦ -z`.
* Lines 247-252, `eq:ms-moments`: `integral_oval_pow`; the zeroth moment, "the zeroth moment is `2`, also when `a = 0`":
  `integral_oval_one`, `measureReal_oval`, `volume_oval_of_lt` (`𝒪_a` has area two, line 158; with `π r₀² = 1`,
  line 31).
* For the expansion of lines 253-258 (next step), with `|z| > sup_{w ∈ 𝒪_a} |w|`: `MultipleSources.DomainContinuity.measurableSet_oval`,
  `oval_subset_closedBall` (`|w| ≤ √(2r₀² + 2a²)` on `𝒪_a`) and `integrableOn_oval_pow` (`w ↦ w^ℓ` is integrable on
  `𝒪_a`).
-/

open MeasureTheory
open scoped Finset

namespace LaplacianGrowth.MultipleSources.OvalMoments

open LaplacianGrowth LaplacianGrowth.MultipleSources

variable {a : ℝ}

/-! ### The sources, measurability and boundedness of the oval -/

/-- Lines 233-234: for `0 ≤ a < r₀` the oval `𝒪_a` contains both sources `a` and `-a`, since `2r₀² + 2a² > a²`
(the sources are `a e^{i0}` and `a e^{iπ}`, and `cos 0 = cos 2π = 1`). -/
theorem sources_mem_oval (ha : 0 ≤ a) (h : a < r₀) : (a : ℂ) ∈ oval a ∧ -(a : ℂ) ∈ oval a := by
  have hineq : a ^ 2 < 2 * r₀ ^ 2 + 2 * a ^ 2 := by nlinarith [pow_pos r₀_pos 2, sq_nonneg a]
  rw [oval_of_lt h]
  refine ⟨⟨a, 0, ha, ?_, by simp⟩, ⟨a, Real.pi, ha, ?_, by simp [Complex.exp_pi_mul_I]⟩⟩
  · rw [mul_zero, Real.cos_zero, mul_one]
    exact (Real.lt_sqrt ha).2 hineq
  · rw [Real.cos_two_pi, mul_one]
    exact (Real.lt_sqrt ha).2 hineq

/-- For `a < r₀`, every point of `𝒪_a` has modulus at most `√(2r₀² + 2a²)` (the boundary radius
`√(2r₀² + 2a² cos 2θ)` is at most this). Used with `|z| > sup_{w ∈ 𝒪_a} |w|` in the expansion of lines 253-258. -/
theorem oval_subset_closedBall (h : a < r₀) :
    oval a ⊆ Metric.closedBall 0 (Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2)) := by
  rw [oval_of_lt h]
  rintro z ⟨r, θ, hr0, hlt, rfl⟩
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr0]
  refine hlt.le.trans (Real.sqrt_le_sqrt ?_)
  nlinarith [Real.cos_le_one (2 * θ), sq_nonneg a]

/-- FILL: `w ↦ w^ℓ` is integrable on `𝒪_a` (a bounded measurable set, `isBounded_oval`), for every `a`. -/
theorem integrableOn_oval_pow (a : ℝ) (ℓ : ℕ) : IntegrableOn (fun z : ℂ => z ^ ℓ) (oval a) :=
  ((continuous_pow ℓ).continuousOn.integrableOn_compact (isBounded_oval a).isCompact_closure).mono_set
    subset_closure

/-! ### Odd moments vanish by symmetry (line 246) -/

/-- Line 246, FILL: `𝒪_a` is symmetric under `z ↦ -z` (the cartesian inequality of `mem_oval_iff_of_lt` only involves
`x²` and `y²`). -/
theorem neg_mem_oval_iff (h : a < r₀) (z : ℂ) : -z ∈ oval a ↔ z ∈ oval a := by
  by_cases hz : z = 0
  · rw [hz, neg_zero]
  · rw [mem_oval_iff_of_lt h (neg_ne_zero.2 hz), mem_oval_iff_of_lt h hz, Complex.neg_re, Complex.neg_im, neg_sq,
      neg_sq]

/-- Line 246, "Odd moments vanish by symmetry": for `a < r₀` and `ℓ` odd, `∫_{𝒪_a} z^ℓ dA = 0` (FILL: the area measure
is invariant under `z ↦ -z`, `𝒪_a` is symmetric, `neg_mem_oval_iff`, and `(-z)^ℓ = -z^ℓ`). -/
theorem integral_oval_pow_of_odd (h : a < r₀) {ℓ : ℕ} (hℓ : Odd ℓ) : ∫ z in oval a, z ^ ℓ = 0 := by
  rw [← integral_indicator (MultipleSources.DomainContinuity.measurableSet_oval a)]
  have hsym : ∀ z : ℂ, (oval a).indicator (fun z => z ^ ℓ) (-z) = -(oval a).indicator (fun z => z ^ ℓ) z := by
    intro z
    by_cases hz : z ∈ oval a
    · rw [Set.indicator_of_mem ((neg_mem_oval_iff h z).2 hz), Set.indicator_of_mem hz, hℓ.neg_pow]
    · rw [Set.indicator_of_notMem (mt (neg_mem_oval_iff h z).1 hz), Set.indicator_of_notMem hz, neg_zero]
  have hinv := integral_neg_eq_self (fun z => (oval a).indicator (fun z : ℂ => z ^ ℓ) z) volume
  simp only [hsym, integral_neg] at hinv
  linear_combination (-(1 : ℂ) / 2) * hinv

/-! ### Polar coordinates (lines 235-240) -/

/-- Mathlib's inverse polar coordinates on `ℂ`: `(r, θ) ↦ r e^{iθ}`. -/
theorem polarCoord_symm_eq (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- FILL (lines 37-38 read in polar coordinates): for `a < r₀` and `r > 0`, `r e^{iθ} ∈ 𝒪_a` iff
`r² < 2r₀² + 2a² cos 2θ` (from the cartesian form `mem_oval_iff_of_lt`, dividing by `r² > 0`). -/
theorem polar_mem_oval_iff (h : a < r₀) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (r : ℂ) * Complex.exp (θ * Complex.I) ∈ oval a ↔ r ^ 2 < 2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ) := by
  have hz : (r : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  rw [mem_oval_iff_of_lt h hz]
  have hre : ((r : ℂ) * Complex.exp (θ * Complex.I)).re = r * Real.cos θ := by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : ((r : ℂ) * Complex.exp (θ * Complex.I)).im = r * Real.sin θ := by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hc : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have e1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  have e2 : (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2 = r ^ 2 * Real.cos (2 * θ) := by
    linear_combination (-r ^ 2) * hc
  rw [e1, e2]
  have hr2 : 0 < r ^ 2 := by positivity
  constructor
  · intro H
    by_contra hge
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hge) hr2.le]
  · intro H
    nlinarith [mul_lt_mul_of_pos_left H hr2]

/-- FILL, the radial integral: `∫_0^ρ r^n dr = ρ^{n+1}/(n+1)` for `ρ ≥ 0`. -/
theorem integral_Ioo_pow {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) : ∫ r in Set.Ioo 0 ρ, r ^ n = ρ ^ (n + 1) / (n + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ, integral_pow]
  simp

/-- The inner (radial) integral of the polar formula, for a fixed angle `θ`: with `ρ(θ) = √(2r₀² + 2a² cos 2θ)`,
`∫_0^∞ r 1_{𝒪_a}(r e^{iθ}) (r e^{iθ})^ℓ dr = ρ(θ)^{ℓ+2}/(ℓ+2) e^{iℓθ}` (FILL: `polar_mem_oval_iff` and
`integral_Ioo_pow`). -/
theorem integral_radial_oval (h : a < r₀) (ℓ : ℕ) (θ : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), r • (oval a).indicator (fun z : ℂ => z ^ ℓ) (Complex.polarCoord.symm (r, θ)) =
      ((Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ)) ^ (ℓ + 2) / (ℓ + 2) : ℝ) : ℂ) *
        Complex.exp (ℓ * θ * Complex.I) := by
  set ρ := Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ))
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have key : ∀ r ∈ Set.Ioi (0 : ℝ),
      r • (oval a).indicator (fun z : ℂ => z ^ ℓ) (Complex.polarCoord.symm (r, θ)) =
        (Set.Iio ρ).indicator (fun r => ((r ^ (ℓ + 1) : ℝ) : ℂ) * Complex.exp (ℓ * θ * Complex.I)) r := by
    intro r hr
    have hr : 0 < r := hr
    have hp : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp (θ * Complex.I) := polarCoord_symm_eq (r, θ)
    rw [hp]
    by_cases hmem : r < ρ
    · have hm : (r : ℂ) * Complex.exp (θ * Complex.I) ∈ oval a :=
        (polar_mem_oval_iff h hr θ).2 ((Real.lt_sqrt hr.le).1 hmem)
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show r ∈ Set.Iio ρ from hmem), Complex.real_smul, mul_pow,
        ← Complex.exp_nat_mul, show (ℓ : ℂ) * (θ * Complex.I) = ℓ * θ * Complex.I by ring]
      push_cast
      ring
    · have hm : (r : ℂ) * Complex.exp (θ * Complex.I) ∉ oval a :=
        fun hm => hmem ((Real.lt_sqrt hr.le).2 ((polar_mem_oval_iff h hr θ).1 hm))
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show r ∉ Set.Iio ρ from hmem), smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi key, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
    integral_mul_const, integral_complex_ofReal, integral_Ioo_pow hρ0]
  push_cast
  ring

/-- FILL: the integrand of the polar formula is integrable on Mathlib's polar target `(0, ∞) × (-π, π)` (it vanishes
for `r > √(2r₀² + 2a²)`, `oval_subset_closedBall`, and is bounded). -/
theorem integrableOn_polar (h : a < r₀) (ℓ : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • (oval a).indicator (fun z : ℂ => z ^ ℓ) (Complex.polarCoord.symm p))
      (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
  set R := Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  set K : Set (ℝ × ℝ) := Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hpolar : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) = fun p => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) :=
      funext polarCoord_symm_eq
    rw [this]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)).measurable
  have hind : Measurable ((oval a).indicator (fun z : ℂ => z ^ ℓ)) :=
    (measurable_id.pow_const ℓ).indicator (MultipleSources.DomainContinuity.measurableSet_oval a)
  refine Integrable.mono' (g := K.indicator fun _ => R ^ (ℓ + 1)) ?_
    (measurable_fst.smul (hind.comp hpolar)).aestronglyMeasurable ?_
  · exact ((integrableOn_const hKc.measure_lt_top.ne).integrable_indicator hKc.measurableSet).restrict
  · refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    obtain ⟨hr, hθ⟩ := hp
    have hr : 0 < p.1 := hr
    by_cases hm : Complex.polarCoord.symm p ∈ oval a
    · have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
      have hrR : p.1 ≤ R := hn ▸ mem_closedBall_zero_iff.1 (oval_subset_closedBall h hm)
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show p ∈ K from ⟨⟨hr.le, hrR⟩, ⟨hθ.1.le, hθ.2.le⟩⟩),
        norm_smul, norm_pow, hn, Real.norm_of_nonneg hr.le, ← pow_succ']
      exact pow_le_pow_left₀ hr.le hrR _
    · rw [Set.indicator_of_notMem hm, smul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => pow_nonneg hR0 _) _

/-- The `2π`-periodicity of the angular integrand `θ ↦ ρ(θ)^{ℓ+2}/(ℓ+2) e^{iℓθ}` (FILL, used to move Mathlib's angle
window `(-π, π)` to the book's `(0, 2π)`). -/
theorem periodic_polarIntegrand (ℓ : ℕ) :
    Function.Periodic (fun θ : ℝ => ((Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ)) ^ (ℓ + 2) /
      (ℓ + 2) : ℝ) : ℂ) * Complex.exp (ℓ * θ * Complex.I)) (2 * Real.pi) := by
  intro θ
  have hc : Real.cos (2 * (θ + 2 * Real.pi)) = Real.cos (2 * θ) := by
    rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_add_two_pi]
  have he : Complex.exp (ℓ * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (ℓ * θ * Complex.I) := by
    rw [show (ℓ : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        ℓ * θ * Complex.I + ℓ * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  simp only [hc, he]

/-- Polar coordinates, for every `ℓ` (lines 235-240 before the expansion): for `a < r₀`,
`∫_{𝒪_a} z^ℓ dA = (ℓ+2)⁻¹ ∫_0^{2π} e^{iℓθ} ρ(θ)^{ℓ+2} dθ` with `ρ(θ) = √(2r₀² + 2a² cos 2θ)`. -/
theorem integral_oval_pow_eq_polar (h : a < r₀) (ℓ : ℕ) :
    ∫ z in oval a, z ^ ℓ = ((ℓ : ℂ) + 2)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp (ℓ * θ * Complex.I) *
        ((Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ)) ^ (ℓ + 2) : ℝ) : ℂ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hper := (periodic_polarIntegrand (a := a) ℓ).intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hper
  have hswap : IntegrableOn (fun q : ℝ × ℝ => (fun p : ℝ × ℝ =>
      p.1 • (oval a).indicator (fun z : ℂ => z ^ ℓ) (Complex.polarCoord.symm p)) q.swap)
      (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi 0) (volume.prod volume) := by
    have h1 := integrableOn_polar h ℓ
    rw [IntegrableOn, ← Measure.prod_restrict] at h1
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact h1.swap
  rw [← integral_indicator (MultipleSources.DomainContinuity.measurableSet_oval a), ← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl, Measure.volume_eq_prod,
    ← setIntegral_prod_swap, setIntegral_prod _ hswap]
  simp only [Prod.swap_prod_mk]
  rw [setIntegral_congr_fun measurableSet_Ioo fun θ _ => integral_radial_oval h ℓ θ, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hpi, hper, ← intervalIntegral.integral_const_mul]
  congr 1
  funext θ
  push_cast
  ring

/-- Lines 235-240, the book's display: for `0 ≤ a < r₀` and `j ≥ 0`,
`∫_{𝒪_a} z^{2j} dA = (2j+2)⁻¹ ∫_0^{2π} e^{2jiθ} (2r₀² + a² e^{2iθ} + a² e^{-2iθ})^{j+1} dθ` (FILL:
`ρ(θ)^{2j+2} = (2r₀² + 2a² cos 2θ)^{j+1}` since `2r₀² + 2a² cos 2θ ≥ 2r₀² - 2a² > 0`, and
`2 cos 2θ = e^{2iθ} + e^{-2iθ}`). -/
theorem integral_oval_pow_two_mul_eq (ha : 0 ≤ a) (h : a < r₀) (j : ℕ) :
    ∫ z in oval a, z ^ (2 * j) = (2 * (j : ℂ) + 2)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp (2 * j * θ * Complex.I) *
        (2 * (r₀ : ℂ) ^ 2 + (a : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I) +
          (a : ℂ) ^ 2 * Complex.exp (-2 * θ * Complex.I)) ^ (j + 1) := by
  rw [integral_oval_pow_eq_polar h, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hpos : 0 ≤ 2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ) := by
    nlinarith [mul_nonneg (sq_nonneg a) (by linarith [Real.neg_one_le_cos (2 * θ)] : 0 ≤ Real.cos (2 * θ) + 1),
      mul_self_lt_mul_self ha h]
  have hsq : Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ)) ^ (2 * j + 2) =
      (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ)) ^ (j + 1) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul, Real.sq_sqrt hpos]
  have hcos : (2 : ℂ) * Complex.cos (2 * θ) =
      Complex.exp (2 * θ * Complex.I) + Complex.exp (-2 * θ * Complex.I) := by
    rw [Complex.two_cos]
    congr 2
    ring
  have hρ : (((2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ)) : ℝ) : ℂ) = 2 * (r₀ : ℂ) ^ 2 +
      (a : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I) + (a : ℂ) ^ 2 * Complex.exp (-2 * θ * Complex.I) := by
    push_cast
    linear_combination (a : ℂ) ^ 2 * hcos
  try dsimp only
  rw [hsq, Complex.ofReal_pow, hρ]

/-! ### The expanded power (lines 241-245) -/

/-- FILL (line 241, "Only the terms ... that contain `e^{-2jiθ}` contribute"): `∫_0^{2π} e^{imθ} dθ` is `2π` for
`m = 0` and `0` for every other integer `m`. -/
theorem integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (m * θ * Complex.I) = if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hm) Complex.I_ne_zero
    simp_rw [show ∀ θ : ℝ, (m : ℂ) * θ * Complex.I = (m * Complex.I) * θ from fun θ => by ring]
    rw [integral_exp_mul_complex hc, show (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
      m * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- Lines 242-243: a term of the expanded power `(2r₀² + a² e^{2iθ} + a² e^{-2iθ})^{j+1}` is a choice
`f : Fin (j+1) → Fin 3` of one of the summands `2r₀²` (`0`), `a² e^{2iθ}` (`1`), `a² e^{-2iθ}` (`2`) in each of the
`j+1` factors. With `n₀ = #{i | f i = 0}` factors `2r₀²`, `n₊ = #{i | f i = 1}` factors `a² e^{2iθ}` and
`n₋ = #{i | f i = 2}` factors `a² e^{-2iθ}`, the term times `e^{2jiθ}` is
`(2r₀²)^{n₀} (a²)^{n₊ + n₋} e^{2(j + n₊ - n₋)iθ}`. -/
theorem term_eq (j : ℕ) (f : Fin (j + 1) → Fin 3) (θ : ℝ) :
    Complex.exp (2 * j * θ * Complex.I) * ∏ i, ![2 * (r₀ : ℂ) ^ 2, (a : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I),
      (a : ℂ) ^ 2 * Complex.exp (-2 * θ * Complex.I)] (f i) =
    (2 * (r₀ : ℂ) ^ 2) ^ #{i | f i = 0} * ((a : ℂ) ^ 2) ^ (#{i | f i = 1} + #{i | f i = 2}) *
      Complex.exp (((2 * ((j : ℤ) + #{i | f i = 1} - #{i | f i = 2}) : ℤ) : ℂ) * θ * Complex.I) := by
  set v : Fin 3 → ℂ := ![2 * (r₀ : ℂ) ^ 2, (a : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I),
    (a : ℂ) ^ 2 * Complex.exp (-2 * θ * Complex.I)]
  have hprod : ∏ i, v (f i) = ∏ c, v c ^ #{i | f i = c} := by
    rw [← Finset.prod_fiberwise Finset.univ f (fun i => v (f i))]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hc : ∀ i ∈ ({i | f i = c} : Finset (Fin (j + 1))), v (f i) = v c := fun i hi => by
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.prod_congr rfl hc, Finset.prod_const]
  have hexp : Complex.exp (2 * j * θ * Complex.I) * Complex.exp (2 * θ * Complex.I) ^ #{i | f i = 1} *
      Complex.exp (-2 * θ * Complex.I) ^ #{i | f i = 2} =
      Complex.exp (((2 * ((j : ℤ) + #{i | f i = 1} - #{i | f i = 2}) : ℤ) : ℂ) * θ * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h0 : v 0 = 2 * (r₀ : ℂ) ^ 2 := rfl
  have h1 : v 1 = (a : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I) := rfl
  have h2 : v 2 = (a : ℂ) ^ 2 * Complex.exp (-2 * θ * Complex.I) := rfl
  rw [hprod, Fin.prod_univ_three, ← hexp, h0, h1, h2]
  ring

/-- FILL: a term has `n₋ + n₊ + n₀ = j + 1` factors. -/
theorem card_factors (j : ℕ) (f : Fin (j + 1) → Fin 3) :
    #{i | f i = 2} + #{i | f i = 1} + #{i | f i = 0} = j + 1 := by
  have hc := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at hc
  omega

/-- Lines 243-245, the book's count: if a term has `n₋ = nMinus` factors `a² e^{-2iθ}`, `n₊ = nPlus` factors
`a² e^{2iθ}` and `n₀` factors `2r₀²`, then `n₋ - n₊ = j` and `n₋ + n₊ + n₀ = j + 1` force `2n₊ + n₀ = 1`, that is
`n₊ = 0` and `n₀ = 1` (and conversely). -/
theorem count_iff {j n₀ nPlus nMinus : ℕ} (hsum : nMinus + nPlus + n₀ = j + 1) :
    (nMinus : ℤ) - nPlus = j ↔ nPlus = 0 ∧ n₀ = 1 := by
  constructor
  · intro hdiff
    have h2 : 2 * nPlus + n₀ = 1 := by omega
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h0⟩
    omega

/-- FILL (line 245, the factor `j + 1` of the coefficient): exactly `j + 1` terms have `n₊ = 0` and `n₀ = 1`, one for
each position of the factor `2r₀²` (all other factors are `a² e^{-2iθ}`). -/
theorem card_terms (j : ℕ) :
    #{f : Fin (j + 1) → Fin 3 | #{i | f i = 1} = 0 ∧ #{i | f i = 0} = 1} = j + 1 := by
  have hginj : Function.Injective fun i : Fin (j + 1) => Function.update (fun _ => (2 : Fin 3)) i 0 := by
    intro i i' hii'
    have hi := congr_fun hii' i
    simp only [Function.update_apply] at hi
    by_contra hne
    simp [hne] at hi
  have hset : ({f : Fin (j + 1) → Fin 3 | #{i | f i = 1} = 0 ∧ #{i | f i = 0} = 1} : Finset _) =
      Finset.univ.image fun i : Fin (j + 1) => Function.update (fun _ => (2 : Fin 3)) i 0 := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h0⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h0
      have hk0 : ∀ k, f k = 0 ↔ k = i := fun k => by
        simpa using Finset.ext_iff.1 hi k
      have hk1 : ∀ k, f k ≠ 1 := fun k hf => by
        have hmem : k ∈ ({i | f i = 1} : Finset (Fin (j + 1))) := by simp [hf]
        rw [Finset.card_eq_zero.1 h1] at hmem
        exact Finset.notMem_empty k hmem
      refine ⟨i, funext fun k => ?_⟩
      simp only [Function.update_apply]
      split_ifs with hk
      · exact ((hk0 k).2 hk).symm
      · have hk0' : f k ≠ 0 := fun hf => hk ((hk0 k).1 hf)
        have h3 : ∀ x : Fin 3, x ≠ 0 → x ≠ 1 → 2 = x := by decide
        exact h3 _ hk0' (hk1 k)
    · rintro ⟨i, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _
        simp only [Function.update_apply]
        split_ifs <;> decide
      · rw [Finset.card_eq_one]
        refine ⟨i, ?_⟩
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Function.update_apply]
        split_ifs with hki
        · simp [hki]
        · simp [hki]
  rw [hset, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]

/-- Lines 241-245: `∫_0^{2π} e^{2jiθ} (2r₀² + a² e^{2iθ} + a² e^{-2iθ})^{j+1} dθ = 2π (j+1) 2r₀² a^{2j}`. Expanding
the power into its terms (`term_eq`), only the terms with `n₋ - n₊ = j` contribute (`integral_exp_int_mul_I`); by
the count `count_iff` these have `n₊ = 0`, `n₀ = 1`, `n₋ = j`, each equal to `2r₀² a^{2j}`, and there are `j + 1` of
them (`card_terms`): the coefficient is `(j+1) 2r₀² a^{2j}`. -/
theorem integral_exp_mul_expandedPower (j : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (2 * j * θ * Complex.I) *
        (2 * (r₀ : ℂ) ^ 2 + (a : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I) +
          (a : ℂ) ^ 2 * Complex.exp (-2 * θ * Complex.I)) ^ (j + 1) =
      2 * Real.pi * ((j + 1) * (2 * (r₀ : ℂ) ^ 2 * (a : ℂ) ^ (2 * j))) := by
  have hexp : ∀ θ : ℝ, Complex.exp (2 * j * θ * Complex.I) *
      (2 * (r₀ : ℂ) ^ 2 + (a : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I) +
        (a : ℂ) ^ 2 * Complex.exp (-2 * θ * Complex.I)) ^ (j + 1) =
      ∑ f : Fin (j + 1) → Fin 3, (2 * (r₀ : ℂ) ^ 2) ^ #{i | f i = 0} *
        ((a : ℂ) ^ 2) ^ (#{i | f i = 1} + #{i | f i = 2}) *
          Complex.exp (((2 * ((j : ℤ) + #{i | f i = 1} - #{i | f i = 2}) : ℤ) : ℂ) * θ * Complex.I) := by
    intro θ
    rw [show 2 * (r₀ : ℂ) ^ 2 + (a : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I) +
        (a : ℂ) ^ 2 * Complex.exp (-2 * θ * Complex.I) = ∑ c, ![2 * (r₀ : ℂ) ^ 2,
          (a : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I), (a : ℂ) ^ 2 * Complex.exp (-2 * θ * Complex.I)] c by
        rw [Fin.sum_univ_three]; rfl,
      Fintype.sum_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => term_eq j f θ
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro f _
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
  have hterm : ∀ f : Fin (j + 1) → Fin 3, (2 * (r₀ : ℂ) ^ 2) ^ #{i | f i = 0} *
      ((a : ℂ) ^ 2) ^ (#{i | f i = 1} + #{i | f i = 2}) *
        (if (2 * ((j : ℤ) + #{i | f i = 1} - #{i | f i = 2}) : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
      if #{i | f i = 1} = 0 ∧ #{i | f i = 0} = 1 then
        2 * Real.pi * (2 * (r₀ : ℂ) ^ 2 * (a : ℂ) ^ (2 * j)) else 0 := by
    intro f
    have hc := card_factors j f
    have hm : (2 * ((j : ℤ) + #{i | f i = 1} - #{i | f i = 2}) : ℤ) = 0 ↔
        (#{i | f i = 1} = 0 ∧ #{i | f i = 0} = 1) := by
      rw [← count_iff hc]
      constructor <;> intro <;> omega
    by_cases hf : #{i | f i = 1} = 0 ∧ #{i | f i = 0} = 1
    · have h2 : #{i | f i = 2} = j := by
        obtain ⟨h1', h0'⟩ := hf
        omega
      rw [if_pos (hm.2 hf), if_pos hf, hf.1, hf.2, h2, zero_add, pow_one, ← pow_mul]
      ring
    · rw [if_neg (mt hm.1 hf), if_neg hf, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, card_terms, nsmul_eq_mul]
  push_cast
  ring

/-! ### The moments, `eq:ms-moments` (lines 246-252) -/

/-- Lines 241-245 and 247-251, the even moments: `∫_{𝒪_a} z^{2j} dA = 2 a^{2j}` for `0 ≤ a < r₀` (the coefficient
`(j+1) 2r₀² a^{2j}` times `2π`, divided by `2j+2`, with `π r₀² = 1`, line 31). -/
theorem integral_oval_pow_two_mul (ha : 0 ≤ a) (h : a < r₀) (j : ℕ) :
    ∫ z in oval a, z ^ (2 * j) = 2 * (a : ℂ) ^ (2 * j) := by
  rw [integral_oval_pow_two_mul_eq ha h, integral_exp_mul_expandedPower]
  have hpr : (Real.pi : ℂ) * (r₀ : ℂ) ^ 2 = 1 := by exact_mod_cast pi_mul_r₀_sq
  have h2j : (2 * (j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show 2 * j + 2 ≠ 0 by omega)
  rw [inv_mul_eq_iff_eq_mul₀ h2j]
  linear_combination (4 * ((j : ℂ) + 1) * (a : ℂ) ^ (2 * j)) * hpr

/-- `eq:ms-moments` (lines 247-251): for `0 ≤ a < r₀` and every `ℓ ≥ 0`, `∫_{𝒪_a} z^ℓ dA(z) = a^ℓ + (-a)^ℓ`, the
moments of the two sources of mass one at `±a`. Even `ℓ`: `integral_oval_pow_two_mul`; odd `ℓ`: both sides vanish
(`integral_oval_pow_of_odd`). The case `a = 0` is included. -/
theorem integral_oval_pow (ha : 0 ≤ a) (h : a < r₀) (ℓ : ℕ) :
    ∫ z in oval a, z ^ ℓ = (a : ℂ) ^ ℓ + (-(a : ℂ)) ^ ℓ := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' ℓ
  · rw [integral_oval_pow_two_mul ha h, (even_two_mul j).neg_pow]
    ring
  · rw [integral_oval_pow_of_odd h (odd_two_mul_add_one j), (odd_two_mul_add_one j).neg_pow]
    ring

/-- Line 252, "the zeroth moment is `2`, also when `a = 0`": `∫_{𝒪_a} 1 dA = 2` for `0 ≤ a < r₀`. -/
theorem integral_oval_one (ha : 0 ≤ a) (h : a < r₀) : ∫ _z in oval a, (1 : ℂ) = 2 := by
  have h0 := integral_oval_pow ha h 0
  simp only [pow_zero] at h0
  rw [h0]
  norm_num

/-- `𝒪_a` has area two (line 158) for `0 ≤ a < r₀`, from the zeroth moment (`volume.real`). -/
theorem measureReal_oval (ha : 0 ≤ a) (h : a < r₀) : volume.real (oval a) = 2 := by
  have h1 := integral_oval_one ha h
  rw [setIntegral_const, Complex.real_smul, mul_one] at h1
  exact_mod_cast h1

/-- `𝒪_a` has area two (line 158) for `0 ≤ a < r₀`, from the zeroth moment. -/
theorem volume_oval_of_lt (ha : 0 ≤ a) (h : a < r₀) : volume (oval a) = 2 := by
  have hfin : volume (oval a) ≠ ⊤ := (isBounded_oval a).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, measureReal_oval ha h, ENNReal.ofReal_ofNat]

end LaplacianGrowth.MultipleSources.OvalMoments
