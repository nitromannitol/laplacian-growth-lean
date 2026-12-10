import LaplacianGrowth.Continuum.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# `l.arcsine-potential`: the logarithmic potential of the arcsine law
(`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Lemma `l.arcsine-potential` (statement lines 1344-1364, proof lines 1382-1424; the arcsine law is defined on lines
1315-1323): for `α < β` and `μ_{α,β}` the arcsine law on `[α, β]`, (a) `∫ log|s - t| μ_{α,β}(dt) ≥ log((β - α)/4)` for
every real `s`, with equality for `α ≤ s ≤ β`, and (b) `∫ log(1 + q/(t - α)) μ_{α,β}(dt) ≤ 2 √(q/(β - α))` for every
`q ≥ 0`. The integrands are integrable.

The proof is the book's (lines 1382-1424), in the book's order. The one input that the book takes from another lemma is the
circle identity `(2π)⁻¹ ∫_0^{2π} log|w - e^{±iθ}| dθ = log|w|` for `|w| ≥ 1` (lines 1399-1402, Newton's shell theorem
`l.newtonshell` for the unit circle, `d = 2`). It is the hypothesis `hcirc` of the theorems below; nothing else is assumed.
Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* Lines 1383-1385, "The map `t ↦ α + (β - α) t` sends the arcsine law on `[0, 1]` to the arcsine law on `[α, β]`":
  `map_affine_arcsineLaw`; "the integral in (a) increases by `log(β - α)`, and `q` in (b) is replaced by `q/(β - α)`":
  `log_potential_affine` (a) and `arcsine_potential_b` (b).
* Lines 1387-1390, "If `θ` is uniformly distributed on `[0, 2π]`, then `(1 + cos θ)/2` has law `μ_{0,1}`, since each
  `t ∈ (0, 1)` has two preimages and `|dt/dθ| = |sin θ|/2 = √(t(1 - t))`": `map_restrict_Ioo_zero_pi` (the change of
  variables `t = (1 + cos θ)/2` on `(0, π)`, from Mathlib's `lintegral_image_eq_lintegral_abs_deriv_mul`), and
  `integral_arcsineLaw_circle` (FILL: the second preimage, `θ ↦ 2π - θ` on `[π, 2π]`). FILL: `μ_{0,1}` has total mass one
  (`isProbabilityMeasure_arcsineLaw`, from the same change of variables), the book calls it a probability measure on line 1316.
* Lines 1390-1392, "the roots of `w² - (4s - 2) w + 1 = 0` have product 1, so one of them, `w`, satisfies `|w| ≥ 1` (when
  `0 ≤ s ≤ 1`, both roots have modulus 1)": `exists_root` (FILL: a root exists, `ℂ` is algebraically closed, and `w ↦ 1/w` swaps
  the roots), `norm_eq_one_of_mem_Icc` (FILL: the modulus of a root is `1` for `0 ≤ s ≤ 1`).
* Lines 1393-1398, "Expanding the product, we find that `s - (1 + cos θ)/2 = (w - e^{iθ})(w - e^{-iθ})/(4w)`":
  `sub_cos_eq` (and `sub_cos_mul_eq`, the same with the denominator cleared).
* Lines 1399-1402, `(2π)⁻¹ ∫_0^{2π} log|w - e^{±iθ}| dθ = log|w|` for `|w| ≥ 1`: the hypothesis `hcirc` (for the sign `-`
  through `w ↦ w̄`, `norm_sub_exp_neg`). FILL: the integrability of the integrands, `intervalIntegrable_log_norm_sub_exp` (from
  Mathlib's `MeromorphicOn.circleIntegrable_log_norm`; the circle identity itself is not taken from Mathlib).
* Lines 1402-1407, `eq:arcsine-potential-root`: `integral_log_abs_sub_arcsineLaw` (FILL: the exceptional `θ` with
  `cos θ = 2s - 1` is a countable set, `ae_cos_ne`, `log_abs_sub_cos_ae`).
* Line 1409, (a): `arcsine_potential_a` (with `log_potential_affine`).
* Lines 1411-1422, (b), `s = -q`, `w = -(√(1 + q) + √q)²`: `arcsine_potential_b_unit` (FILL: `w` is a root,
  `-(√(1 + q) + √q)²`, `(√(1 + q) + √q)² ≥ 1`), then `arcsine_potential_b`.
* Lines 1423-1424, "the second equality follows by differentiating `log(b + √(1 + b²))`": `log_add_sqrt_eq_integral`
  (`Real.arsinh b = log(b + √(1 + b²))`, `Real.hasDerivAt_arsinh`), and `integral_inv_sqrt_le`, the bound `≤ 2 √q`.
* The last section identifies the circle average of lines 1399-1402 (Newton's shell theorem for the unit circle in `ℝ²`) with
  the average over the angle. The surface measure of the circle (lines 306-315, `S(A) = d r^{d-1} f_A(1)`, the cone
  `{R x : R ≥ 0, x ∈ A}`) is arc length: `unitSphereMeasure_two_apply`, `map_circlePoint` (polar coordinates in the plane,
  `volume_cone`; FILL: `measurableSet_cone`). Then `average_unitSphereMeasure_two`, `average_log_norm_sub_unitSphereMeasure`,
  and `circle_identity_of_shell`, which gives `hcirc` from the case `d = 2`, `r = 1`, `|x| ≥ 1` of `l.newtonshell`.
-/

open MeasureTheory Set
open scoped Real ENNReal

namespace LaplacianGrowth.Continuum.ArcsinePotential

open LaplacianGrowth.Continuum

/-! ### The arcsine law: its density and its null sets (lines 1315-1323) -/

/-- The mass of a measurable set `A` under the arcsine law (lines 1315-1323): the integral of the density `1/(π √((x - α)(β - x)))`
over `(α, β) ∩ A`. -/
theorem arcsineLaw_apply {α β : ℝ} {A : Set ℝ} (hA : MeasurableSet A) :
    arcsineLaw α β A =
      ∫⁻ x in Ioo α β ∩ A, ENNReal.ofReal (1 / (π * Real.sqrt ((x - α) * (β - x)))) := by
  unfold arcsineLaw
  rw [withDensity_apply _ hA, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]

/-- The arcsine law lives on the open interval `(α, β)`. -/
theorem ae_mem_Ioo (α β : ℝ) : ∀ᵐ t ∂arcsineLaw α β, t ∈ Ioo α β := by
  have hg : Measurable (fun t : ℝ => ENNReal.ofReal (1 / (π * Real.sqrt ((t - α) * (β - t))))) := by fun_prop
  unfold arcsineLaw
  rw [ae_withDensity_iff (hg.indicator measurableSet_Ioo)]
  refine Filter.Eventually.of_forall fun t ht => ?_
  by_contra hmem
  exact ht (indicator_of_notMem hmem _)

/-- The arcsine law has no atoms: it is absolutely continuous with respect to Lebesgue measure. -/
theorem ae_ne (α β x : ℝ) : ∀ᵐ t ∂arcsineLaw α β, t ≠ x := by
  have h : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({x} : Set ℝ) := (Set.countable_singleton x).ae_notMem volume
  unfold arcsineLaw
  exact Filter.Eventually.filter_mono (withDensity_absolutelyContinuous (volume : Measure ℝ) _).ae_le
    (h.mono fun t ht => by simpa using ht)

/-! ### Lines 1383-1385: the map `t ↦ α + (β - α) t` -/

/-- Lines 1383-1384, "The map `t ↦ α + (β - α) t` sends the arcsine law on `[0, 1]` to the arcsine law on `[α, β]`". -/
theorem map_affine_arcsineLaw {α β : ℝ} (h : α < β) :
    (arcsineLaw 0 1).map (fun t : ℝ => α + (β - α) * t) = arcsineLaw α β := by
  have hc : 0 < β - α := sub_pos.2 h
  have hφm : Measurable (fun t : ℝ => α + (β - α) * t) := by fun_prop
  ext A hA
  rw [Measure.map_apply hφm hA, arcsineLaw_apply (hφm hA), arcsineLaw_apply hA]
  have hs : MeasurableSet (Ioo (0:ℝ) 1 ∩ (fun t : ℝ => α + (β - α) * t) ⁻¹' A) :=
    measurableSet_Ioo.inter (hφm hA)
  have himage : (fun t : ℝ => α + (β - α) * t) '' (Ioo (0:ℝ) 1 ∩ (fun t : ℝ => α + (β - α) * t) ⁻¹' A)
      = Ioo α β ∩ A := by
    rw [Set.image_inter_preimage]
    congr 1
    ext x
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      constructor <;> nlinarith
    · rintro ⟨h0, h1⟩
      refine ⟨(x - α) / (β - α), ⟨?_, ?_⟩, ?_⟩
      · exact div_pos (by linarith) hc
      · rw [div_lt_one hc]; linarith
      · field_simp; ring
  have hd : ∀ t ∈ Ioo (0:ℝ) 1 ∩ (fun t : ℝ => α + (β - α) * t) ⁻¹' A,
      HasDerivWithinAt (fun t : ℝ => α + (β - α) * t) ((β - α) * 1)
        (Ioo (0:ℝ) 1 ∩ (fun t : ℝ => α + (β - α) * t) ⁻¹' A) t := fun t _ =>
    (((hasDerivAt_id t).const_mul (β - α)).const_add α).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => α + (β - α) * t) (Ioo (0:ℝ) 1 ∩ (fun t : ℝ => α + (β - α) * t) ⁻¹' A) := by
    intro x _ y _ hxy
    have hxy' : α + (β - α) * x = α + (β - α) * y := hxy
    exact mul_left_cancel₀ hc.ne' (by linarith)
  have key := lintegral_image_eq_lintegral_abs_deriv_mul hs hd hinj
    (fun t => ENNReal.ofReal (1 / (π * Real.sqrt ((t - α) * (β - t)))))
  rw [himage] at key
  rw [key]
  refine setLIntegral_congr_fun hs fun t ht => ?_
  have ht' := ht.1
  have hy : 0 < (t - 0) * (1 - t) := mul_pos (by linarith [ht'.1]) (by linarith [ht'.2])
  have e1 : (α + (β - α) * t - α) * (β - (α + (β - α) * t)) = (β - α) ^ 2 * ((t - 0) * (1 - t)) := by ring
  rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le, mul_one, abs_of_pos hc, ← ENNReal.ofReal_mul hc.le]
  congr 1
  have hsq : 0 < Real.sqrt ((t - 0) * (1 - t)) := Real.sqrt_pos.2 hy
  field_simp

/-- The integral under the arcsine law on `[α, β]`, through the map `t ↦ α + (β - α) t` (lines 1383-1385). -/
theorem integral_arcsineLaw_affine {α β : ℝ} (h : α < β) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ t, g t ∂arcsineLaw α β = ∫ t, g (α + (β - α) * t) ∂arcsineLaw 0 1 := by
  have hφm : Measurable (fun t : ℝ => α + (β - α) * t) := by fun_prop
  rw [← map_affine_arcsineLaw h, integral_map hφm.aemeasurable hg.aestronglyMeasurable]

/-- Integrability under the arcsine law on `[α, β]`, through the map `t ↦ α + (β - α) t` (lines 1383-1385). -/
theorem integrable_arcsineLaw_affine {α β : ℝ} (h : α < β) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable g (arcsineLaw α β) ↔ Integrable (fun t => g (α + (β - α) * t)) (arcsineLaw 0 1) := by
  have hφm : Measurable (fun t : ℝ => α + (β - α) * t) := by fun_prop
  rw [← map_affine_arcsineLaw h, integrable_map_measure hg.aestronglyMeasurable hφm.aemeasurable]
  rfl

/-! ### Lines 1387-1390: `(1 + cos θ)/2` has law `μ_{0,1}` -/

/-- The image of `(0, π)` under `θ ↦ (1 + cos θ)/2` is `(0, 1)`. -/
theorem cos_image_Ioo :
    (fun θ : ℝ => (1 + Real.cos θ) / 2) '' Ioo 0 π = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
    have h1 : Real.cos θ < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hπ.le h0
      simpa using this
    have h2 : -1 < Real.cos θ := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (le_refl π) hπ
      simpa using this
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨Real.arccos (2 * t - 1), ⟨?_, ?_⟩, ?_⟩
    · exact Real.arccos_pos.mpr (by linarith)
    · exact Real.arccos_lt_pi.mpr (by linarith)
    · simp only
      rw [Real.cos_arccos (by linarith) (by linarith)]
      ring

/-- Lines 1388-1390: the image of the Lebesgue measure on `(0, π)` under `θ ↦ (1 + cos θ)/2` is `π` times the arcsine law
`μ_{0,1}`. The change of variables `t = (1 + cos θ)/2`, `|dt/dθ| = sin θ/2 = √(t(1 - t))` for `0 < θ < π`. -/
theorem map_restrict_Ioo_zero_pi :
    (volume.restrict (Ioo 0 π)).map (fun θ : ℝ => (1 + Real.cos θ) / 2) =
      ENNReal.ofReal π • arcsineLaw 0 1 := by
  have hfm : Measurable (fun θ : ℝ => (1 + Real.cos θ) / 2) := by fun_prop
  ext A hA
  rw [Measure.map_apply hfm hA, Measure.restrict_apply (hfm hA), Measure.smul_apply, smul_eq_mul]
  have hs : MeasurableSet (Ioo 0 π ∩ (fun θ : ℝ => (1 + Real.cos θ) / 2) ⁻¹' A) :=
    measurableSet_Ioo.inter (hfm hA)
  have himage : (fun θ : ℝ => (1 + Real.cos θ) / 2) '' (Ioo 0 π ∩ (fun θ : ℝ => (1 + Real.cos θ) / 2) ⁻¹' A)
      = Ioo 0 1 ∩ A := by
    rw [Set.image_inter_preimage, cos_image_Ioo]
  have hd : ∀ θ ∈ Ioo 0 π ∩ (fun θ : ℝ => (1 + Real.cos θ) / 2) ⁻¹' A,
      HasDerivWithinAt (fun θ : ℝ => (1 + Real.cos θ) / 2) (-Real.sin θ / 2)
        (Ioo 0 π ∩ (fun θ : ℝ => (1 + Real.cos θ) / 2) ⁻¹' A) θ := fun θ _ =>
    (((Real.hasDerivAt_cos θ).const_add 1).div_const 2).hasDerivWithinAt
  have hinj : InjOn (fun θ : ℝ => (1 + Real.cos θ) / 2) (Ioo 0 π ∩ (fun θ : ℝ => (1 + Real.cos θ) / 2) ⁻¹' A) := by
    intro x hx y hy hxy
    have : Real.cos x = Real.cos y := by simp only at hxy; linarith
    exact Real.injOn_cos ⟨hx.1.1.le, hx.1.2.le⟩ ⟨hy.1.1.le, hy.1.2.le⟩ this
  have key := lintegral_image_eq_lintegral_abs_deriv_mul hs hd hinj
    (fun t => ENNReal.ofReal (1 / (π * Real.sqrt ((t - 0) * (1 - t)))))
  rw [himage] at key
  have hconst : ∀ θ ∈ Ioo 0 π ∩ (fun θ : ℝ => (1 + Real.cos θ) / 2) ⁻¹' A,
      ENNReal.ofReal |(-Real.sin θ / 2)| *
        ENNReal.ofReal (1 / (π * Real.sqrt (((1 + Real.cos θ) / 2 - 0) * (1 - (1 + Real.cos θ) / 2))))
        = ENNReal.ofReal (1 / π) := by
    intro θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1.1 hθ.1.2
    have h1 : |(-Real.sin θ / 2)| = Real.sin θ / 2 := by
      rw [abs_of_neg (by linarith)]; ring
    have h2 : ((1 + Real.cos θ) / 2 - 0) * (1 - (1 + Real.cos θ) / 2) = (Real.sin θ / 2) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [h1, h2, Real.sqrt_sq (by linarith), ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    have := Real.pi_pos
    field_simp
  have key2 : ∫⁻ x in Ioo 0 1 ∩ A, ENNReal.ofReal (1 / (π * Real.sqrt ((x - 0) * (1 - x))))
      = ∫⁻ _ in Ioo 0 π ∩ (fun θ : ℝ => (1 + Real.cos θ) / 2) ⁻¹' A, ENNReal.ofReal (1 / π) := by
    rw [key]
    exact setLIntegral_congr_fun hs fun θ hθ => hconst θ hθ
  rw [arcsineLaw_apply hA, key2, setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le,
    mul_one_div_cancel Real.pi_pos.ne', ENNReal.ofReal_one, one_mul, Set.inter_comm]

/-- FILL (line 1316, "the arcsine law is a probability measure"): `μ_{0,1}` has total mass one, by the change of variables
`map_restrict_Ioo_zero_pi` applied to the whole line. -/
theorem isProbabilityMeasure_arcsineLaw_zero_one : IsProbabilityMeasure (arcsineLaw 0 1) := by
  have hfm : Measurable (fun θ : ℝ => (1 + Real.cos θ) / 2) := by fun_prop
  have h := congrArg (fun μ : Measure ℝ => μ univ) map_restrict_Ioo_zero_pi
  simp only [Measure.map_apply hfm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    Measure.smul_apply, smul_eq_mul, Real.volume_Ioo, sub_zero] at h
  refine ⟨?_⟩
  have h1 : ENNReal.ofReal π ≠ 0 := by simp [Real.pi_pos]
  exact (ENNReal.mul_right_inj h1 ENNReal.ofReal_ne_top).1 (by rw [mul_one]; exact h.symm)

instance : IsProbabilityMeasure (arcsineLaw 0 1) := isProbabilityMeasure_arcsineLaw_zero_one

/-- FILL (line 1316): `μ_{α,β}` is a probability measure, by `map_affine_arcsineLaw`. -/
theorem isProbabilityMeasure_arcsineLaw {α β : ℝ} (h : α < β) : IsProbabilityMeasure (arcsineLaw α β) := by
  rw [← map_affine_arcsineLaw h]
  exact Measure.isProbabilityMeasure_map (by fun_prop : Measurable (fun t : ℝ => α + (β - α) * t)).aemeasurable

/-- Lines 1387-1390: integrability under `μ_{0,1}` is integrability of `g((1 + cos θ)/2)` on `(0, π)`. -/
theorem integrable_arcsineLaw_iff {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable g (arcsineLaw 0 1) ↔ IntegrableOn (fun θ => g ((1 + Real.cos θ) / 2)) (Ioo 0 π) := by
  have hfm : Measurable (fun θ : ℝ => (1 + Real.cos θ) / 2) := by fun_prop
  have h1 : ENNReal.ofReal π ≠ 0 := by simp [Real.pi_pos]
  rw [← integrable_smul_measure h1 ENNReal.ofReal_ne_top, ← map_restrict_Ioo_zero_pi,
    integrable_map_measure hg.aestronglyMeasurable hfm.aemeasurable]
  rfl

/-- Lines 1387-1390: `∫ g dμ_{0,1} = π⁻¹ ∫_0^π g((1 + cos θ)/2) dθ`. -/
theorem integral_arcsineLaw {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ t, g t ∂arcsineLaw 0 1 = π⁻¹ * ∫ θ in Ioo 0 π, g ((1 + Real.cos θ) / 2) := by
  have hfm : Measurable (fun θ : ℝ => (1 + Real.cos θ) / 2) := by fun_prop
  have h := integral_map (μ := volume.restrict (Ioo 0 π)) hfm.aemeasurable hg.aestronglyMeasurable
  rw [map_restrict_Ioo_zero_pi, integral_smul_measure, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul] at h
  rw [← h]
  field_simp [Real.pi_pos.ne']

/-- Lines 1387-1390, `θ` uniform on `[0, 2π]`: if `g((1 + cos θ)/2)` is integrable on `[0, 2π]`, then `g` is integrable
under `μ_{0,1}` and `∫ g dμ_{0,1} = (2π)⁻¹ ∫_0^{2π} g((1 + cos θ)/2) dθ`. FILL: the second preimage of `t`, the substitution
`θ ↦ 2π - θ` carrying `[π, 2π]` to `[0, π]`, `cos(2π - θ) = cos θ`. -/
theorem integral_arcsineLaw_circle {g : ℝ → ℝ} (hg : Measurable g)
    (hint : IntervalIntegrable (fun θ => g ((1 + Real.cos θ) / 2)) volume 0 (2 * π)) :
    Integrable g (arcsineLaw 0 1) ∧
      ∫ t, g t ∂arcsineLaw 0 1 = (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, g ((1 + Real.cos θ) / 2) := by
  set h : ℝ → ℝ := fun θ => g ((1 + Real.cos θ) / 2) with hh
  have hpi := Real.pi_pos
  have h0π : IntervalIntegrable h volume 0 π := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le hpi.le, Set.uIcc_of_le (by positivity)]
    exact Icc_subset_Icc (le_refl 0) (by linarith)
  have hπ2π : IntervalIntegrable h volume π (2 * π) := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by positivity)]
    exact Icc_subset_Icc (by linarith) (le_refl _)
  have hint0 : IntegrableOn h (Ioo 0 π) := (intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le).mp h0π
  refine ⟨(integrable_arcsineLaw_iff hg).mpr hint0, ?_⟩
  rw [integral_arcsineLaw hg]
  have hsym : ∫ x in (0:ℝ)..π, h (2 * π - x) = ∫ x in (0:ℝ)..π, h x := by
    congr 1
    ext x
    simp only [hh, Real.cos_two_pi_sub]
  have hsub := intervalIntegral.integral_comp_sub_left h (a := 0) (b := π) (2 * π)
  have e1 : 2 * π - π = π := by ring
  have e2 : 2 * π - 0 = 2 * π := by ring
  rw [e1, e2, hsym] at hsub
  have hI : ∫ θ in Ioo 0 π, h θ = ∫ θ in (0:ℝ)..π, h θ := by
    rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_add_adjacent_intervals h0π hπ2π, ← hsub, hI]
  field_simp
  ring

/-! ### Lines 1390-1392: the roots of `w² - (4s - 2) w + 1 = 0` -/

/-- FILL (lines 1390-1392, "the roots have product 1, so one of them, `w`, satisfies `|w| ≥ 1`"): for every real `s` there is a
root `w` of `w² - (4s - 2) w + 1 = 0` with `|w| ≥ 1`. The complex quadratic has a root (`ℂ` is algebraically closed); if
`|w| < 1`, then `1/w` is a root of modulus `> 1`. -/
theorem exists_root (s : ℝ) : ∃ w : ℂ, 1 ≤ ‖w‖ ∧ w ^ 2 - (4 * (s : ℂ) - 2) * w + 1 = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self ((4 * (s : ℂ) - 2) ^ 2 - 4)
  set b : ℂ := 4 * (s : ℂ) - 2 with hb
  have hroot : ((b + z) / 2) ^ 2 - b * ((b + z) / 2) + 1 = 0 := by
    linear_combination (-1 / 4 : ℂ) * hz
  set w : ℂ := (b + z) / 2 with hw
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hroot
    norm_num at hroot
  by_cases h1 : 1 ≤ ‖w‖
  · exact ⟨w, h1, hroot⟩
  · refine ⟨w⁻¹, ?_, ?_⟩
    · rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.2 hw0)).2 (not_le.1 h1).le
    · field_simp
      linear_combination hroot

/-- FILL (line 1392, "when `0 ≤ s ≤ 1`, both roots have modulus 1"): a root `w` of `w² - (4s - 2) w + 1 = 0` with `0 ≤ s ≤ 1`
and `|w| ≥ 1` has `|w| = 1` (in fact every root has modulus 1). Put `a = 2s - 1 ∈ [-1, 1]`, so that the equation is
`w² - 2a w + 1 = 0`. If `Im w ≠ 0`, the imaginary part of the equation gives `Re w = a`, and its real part gives
`(Im w)² = 1 - a²`. If `Im w = 0`, then `(Re w - a)² = a² - 1 ≤ 0`, so `Re w = a` and `a² = 1`. In both cases `|w|² = 1`. -/
theorem norm_eq_one_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {w : ℂ} (hw : 1 ≤ ‖w‖)
    (hroot : w ^ 2 - (4 * (s : ℂ) - 2) * w + 1 = 0) : ‖w‖ = 1 := by
  have hre : w.re * w.re - w.im * w.im - (4 * s - 2) * w.re + 1 = 0 := by
    have := congrArg Complex.re hroot
    simp [pow_two] at this
    linarith
  have him : w.re * w.im + w.im * w.re - (4 * s - 2) * w.im = 0 := by
    have := congrArg Complex.im hroot
    simp [pow_two] at this
    linarith
  have key : w.re * w.re + w.im * w.im = 1 := by
    by_cases him0 : w.im = 0
    · rw [him0] at hre ⊢
      have h1 : (w.re - (2 * s - 1)) ^ 2 = (2 * s - 1) ^ 2 - 1 := by nlinarith
      have h2 : (2 * s - 1) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have h3 : (w.re - (2 * s - 1)) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have h4 : w.re = 2 * s - 1 := by
        have := pow_eq_zero_iff (two_ne_zero) |>.1 h3
        linarith
      rw [h4]
      nlinarith
    · have hre_eq : w.re = 2 * s - 1 := by
        have : w.im * (2 * w.re - (4 * s - 2)) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h him0
        · linarith
      rw [hre_eq] at hre ⊢
      linear_combination (-1 : ℝ) * hre
  have hn : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    exact key
  nlinarith [norm_nonneg w]

/-! ### Lines 1393-1398: the identity `s - (1 + cos θ)/2 = (w - e^{iθ})(w - e^{-iθ})/(4w)` -/

/-- Lines 1393-1398 with the denominator cleared: if `w² - (4s - 2) w + 1 = 0`, then
`(s - (1 + cos θ)/2) · 4w = (w - e^{iθ})(w - e^{-iθ})`. -/
theorem sub_cos_mul_eq {s : ℝ} {w : ℂ} (hroot : w ^ 2 - (4 * (s : ℂ) - 2) * w + 1 = 0) (θ : ℝ) :
    ((s - (1 + Real.cos θ) / 2 : ℝ) : ℂ) * (4 * w) =
      (w - Complex.exp (θ * Complex.I)) * (w - Complex.exp (-(θ * Complex.I))) := by
  have e1 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have e2 : Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) = 2 * Complex.cos θ := by
    rw [Complex.cos, neg_mul]; ring
  push_cast
  linear_combination (-1 : ℂ) * hroot + w * e2 - e1

/-- Lines 1393-1398: for a root `w ≠ 0` of `w² - (4s - 2) w + 1 = 0`,
`s - (1 + cos θ)/2 = (w - e^{iθ})(w - e^{-iθ})/(4w)`. -/
theorem sub_cos_eq {s : ℝ} {w : ℂ} (hw0 : w ≠ 0) (hroot : w ^ 2 - (4 * (s : ℂ) - 2) * w + 1 = 0) (θ : ℝ) :
    ((s - (1 + Real.cos θ) / 2 : ℝ) : ℂ) =
      (w - Complex.exp (θ * Complex.I)) * (w - Complex.exp (-(θ * Complex.I))) / (4 * w) := by
  rw [eq_div_iff (mul_ne_zero (by norm_num) hw0)]
  exact sub_cos_mul_eq hroot θ

/-- The norms of the identity of lines 1393-1398: `|s - (1 + cos θ)/2| · 4|w| = |w - e^{iθ}| |w - e^{-iθ}|`. -/
theorem abs_sub_cos_mul_eq {s : ℝ} {w : ℂ} (hroot : w ^ 2 - (4 * (s : ℂ) - 2) * w + 1 = 0) (θ : ℝ) :
    |s - (1 + Real.cos θ) / 2| * (4 * ‖w‖) =
      ‖w - Complex.exp (θ * Complex.I)‖ * ‖w - Complex.exp (-(θ * Complex.I))‖ := by
  have := congrArg norm (sub_cos_mul_eq hroot θ)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
  simpa using this

/-! ### Lines 1399-1402: the circle -/

/-- The integrability of the integrands of the circle identity (the book's lines 1399-1402 use it silently), from Mathlib's
`MeromorphicOn.circleIntegrable_log_norm`: for every `w`, `θ ↦ log|w - e^{iθ}|` is integrable on `[0, 2π]`. -/
theorem intervalIntegrable_log_norm_sub_exp (w : ℂ) :
    IntervalIntegrable (fun θ : ℝ => Real.log ‖w - Complex.exp (θ * Complex.I)‖) volume 0 (2 * π) := by
  have h : CircleIntegrable (fun z : ℂ => Real.log ‖z - w‖) 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm (f := fun z : ℂ => z - w) (fun z _ => by fun_prop)
  refine IntervalIntegrable.congr (fun θ _ => ?_) h
  simp [circleMap, norm_sub_rev]

/-- `e^{-iθ}` is the conjugate of `e^{iθ}`, so `|w - e^{-iθ}| = |w̄ - e^{iθ}|` (the sign `-` of the `±` on line 1402). -/
theorem norm_sub_exp_neg (w : ℂ) (θ : ℝ) :
    ‖w - Complex.exp (-(θ * Complex.I))‖ = ‖(starRingEnd ℂ) w - Complex.exp (θ * Complex.I)‖ := by
  have e : (starRingEnd ℂ) (w - Complex.exp (-(θ * Complex.I))) =
      (starRingEnd ℂ) w - Complex.exp (θ * Complex.I) := by
    rw [map_sub, ← Complex.exp_conj]
    simp
  rw [← e]
  exact (RCLike.norm_conj _).symm

/-- The integrability for the sign `-` of the `±` on line 1402. -/
theorem intervalIntegrable_log_norm_sub_exp_neg (w : ℂ) :
    IntervalIntegrable (fun θ : ℝ => Real.log ‖w - Complex.exp (-(θ * Complex.I))‖) volume 0 (2 * π) := by
  simp_rw [norm_sub_exp_neg w]
  exact intervalIntegrable_log_norm_sub_exp _

/-- FILL: the set of `θ` with `cos θ = c` is countable (`θ = ±θ₀ + 2πk`), hence null. This is the exceptional set where
`log |s - (1 + cos θ)/2|` is not the sum of the logarithms of the factors of line 1396. -/
theorem ae_cos_ne (c : ℝ) : ∀ᵐ θ ∂(volume : Measure ℝ), Real.cos θ ≠ c := by
  by_cases h : ∃ θ₀, Real.cos θ₀ = c
  · obtain ⟨θ₀, hθ₀⟩ := h
    have hc : {θ : ℝ | Real.cos θ = c}.Countable := by
      refine ((countable_range (fun k : ℤ => θ₀ - 2 * k * π)).union
        (countable_range (fun k : ℤ => 2 * k * π - θ₀))).mono ?_
      intro θ hθ
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp ((show Real.cos θ = c from hθ).trans hθ₀.symm)
      · exact Or.inl ⟨k, by simp only; linarith⟩
      · exact Or.inr ⟨k, by simp only; linarith⟩
    filter_upwards [hc.ae_notMem volume] with θ hθ hcos
    exact hθ hcos
  · exact Filter.Eventually.of_forall fun θ hθ => h ⟨θ, hθ⟩

/-- Lines 1393-1398, in logarithms: for almost every `θ`,
`log|s - (1 + cos θ)/2| = log|w - e^{iθ}| + log|w - e^{-iθ}| - log 4 - log|w|`. -/
theorem log_abs_sub_cos_ae {s : ℝ} {w : ℂ} (hw : 1 ≤ ‖w‖) (hroot : w ^ 2 - (4 * (s : ℂ) - 2) * w + 1 = 0) :
    ∀ᵐ θ ∂(volume : Measure ℝ), Real.log |s - (1 + Real.cos θ) / 2| =
      Real.log ‖w - Complex.exp (θ * Complex.I)‖ + Real.log ‖w - Complex.exp (-(θ * Complex.I))‖ -
        (Real.log 4 + Real.log ‖w‖) := by
  filter_upwards [ae_cos_ne (2 * s - 1)] with θ hθ
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le one_pos hw
  have hx : s - (1 + Real.cos θ) / 2 ≠ 0 := by
    intro h
    apply hθ
    linarith
  have hprod := abs_sub_cos_mul_eq hroot θ
  have hax : |s - (1 + Real.cos θ) / 2| ≠ 0 := abs_ne_zero.2 hx
  have h4w : 4 * ‖w‖ ≠ 0 := by positivity
  have hab : ‖w - Complex.exp (θ * Complex.I)‖ * ‖w - Complex.exp (-(θ * Complex.I))‖ ≠ 0 := by
    rw [← hprod]
    exact mul_ne_zero hax h4w
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hab
  have h := congrArg Real.log hprod
  rw [Real.log_mul hax h4w, Real.log_mul ha hb, Real.log_mul (by norm_num) hw0.ne'] at h
  linarith

/-! ### Lines 1402-1407: `eq:arcsine-potential-root` -/

/-- Lines 1402-1407, `eq:arcsine-potential-root`: given the circle identity `hcirc` (lines 1399-1402), for every real `s` and
every root `w` of `w² - (4s - 2) w + 1 = 0` with `|w| ≥ 1`, the function `t ↦ log|s - t|` is integrable under `μ_{0,1}` and
`∫ log|s - t| μ_{0,1}(dt) = log|w| - log 4`. -/
theorem integral_log_abs_sub_arcsineLaw
    (hcirc : ∀ w : ℂ, 1 ≤ ‖w‖ →
      (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, Real.log ‖w - Complex.exp (θ * Complex.I)‖ = Real.log ‖w‖)
    {s : ℝ} {w : ℂ} (hw : 1 ≤ ‖w‖) (hroot : w ^ 2 - (4 * (s : ℂ) - 2) * w + 1 = 0) :
    Integrable (fun t : ℝ => Real.log |s - t|) (arcsineLaw 0 1) ∧
      ∫ t, Real.log |s - t| ∂arcsineLaw 0 1 = Real.log ‖w‖ - Real.log 4 := by
  have hg : Measurable (fun t : ℝ => Real.log |s - t|) := by fun_prop
  have hpi := Real.pi_pos
  have h2π : (2 * π) ≠ 0 := by positivity
  have hI₁ := intervalIntegrable_log_norm_sub_exp w
  have hI₂ := intervalIntegrable_log_norm_sub_exp_neg w
  have hae := log_abs_sub_cos_ae hw hroot
  have hint : IntervalIntegrable (fun θ : ℝ => Real.log |s - (1 + Real.cos θ) / 2|) volume 0 (2 * π) := by
    have h3 := (hI₁.add hI₂).sub (intervalIntegrable_const (c := Real.log 4 + Real.log ‖w‖) (μ := volume)
      (a := 0) (b := 2 * π))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at h3 ⊢
    exact h3.congr (ae_restrict_of_ae (hae.mono fun θ h => h.symm))
  obtain ⟨hint', heq⟩ := integral_arcsineLaw_circle hg hint
  refine ⟨hint', ?_⟩
  rw [heq]
  have hc₁ : ∫ θ in (0:ℝ)..2 * π, Real.log ‖w - Complex.exp (θ * Complex.I)‖ = 2 * π * Real.log ‖w‖ :=
    (inv_mul_eq_iff_eq_mul₀ h2π).mp (hcirc w hw)
  have hc₂ : ∫ θ in (0:ℝ)..2 * π, Real.log ‖w - Complex.exp (-(θ * Complex.I))‖ = 2 * π * Real.log ‖w‖ := by
    simp_rw [norm_sub_exp_neg w]
    have hnorm : ‖(starRingEnd ℂ) w‖ = ‖w‖ := RCLike.norm_conj w
    have := (inv_mul_eq_iff_eq_mul₀ h2π).mp (hcirc ((starRingEnd ℂ) w) (by rw [hnorm]; exact hw))
    rw [hnorm] at this
    exact this
  have hcongr : ∫ θ in (0:ℝ)..2 * π, Real.log |s - (1 + Real.cos θ) / 2| =
      ∫ θ in (0:ℝ)..2 * π, (Real.log ‖w - Complex.exp (θ * Complex.I)‖ +
        Real.log ‖w - Complex.exp (-(θ * Complex.I))‖ - (Real.log 4 + Real.log ‖w‖)) :=
    intervalIntegral.integral_congr_ae (hae.mono fun θ h _ => h)
  rw [hcongr, intervalIntegral.integral_sub (hI₁.add hI₂) intervalIntegrable_const,
    intervalIntegral.integral_add hI₁ hI₂, hc₁, hc₂]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp
  ring

/-! ### Lines 1383-1385 and 1409: (a) -/

/-- Lines 1383-1385 and 1402-1407: the integral of `log|s - t|` under `μ_{α,β}`, for `s' = (s - α)/(β - α)` and a root `w` of
`w² - (4s' - 2) w + 1 = 0` with `|w| ≥ 1`, is `log((β - α)/4) + log|w|` ("the integral in (a) increases by `log(β - α)`"). -/
theorem log_potential_affine
    (hcirc : ∀ w : ℂ, 1 ≤ ‖w‖ →
      (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, Real.log ‖w - Complex.exp (θ * Complex.I)‖ = Real.log ‖w‖)
    {α β : ℝ} (h : α < β) (s : ℝ) {w : ℂ} (hw : 1 ≤ ‖w‖)
    (hroot : w ^ 2 - (4 * (((s - α) / (β - α) : ℝ) : ℂ) - 2) * w + 1 = 0) :
    Integrable (fun t : ℝ => Real.log |s - t|) (arcsineLaw α β) ∧
      ∫ t, Real.log |s - t| ∂arcsineLaw α β = Real.log ((β - α) / 4) + Real.log ‖w‖ := by
  have hc : 0 < β - α := sub_pos.2 h
  have hg : Measurable (fun t : ℝ => Real.log |s - t|) := by fun_prop
  obtain ⟨hI, hE⟩ := integral_log_abs_sub_arcsineLaw hcirc hw hroot
  have hae : ∀ᵐ t ∂arcsineLaw 0 1, Real.log |s - (α + (β - α) * t)| =
      Real.log (β - α) + Real.log |(s - α) / (β - α) - t| := by
    filter_upwards [ae_ne 0 1 ((s - α) / (β - α))] with t ht
    have e : s - (α + (β - α) * t) = (β - α) * ((s - α) / (β - α) - t) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos hc, Real.log_mul hc.ne' (abs_ne_zero.2 (sub_ne_zero.2 ht.symm))]
  refine ⟨?_, ?_⟩
  · rw [integrable_arcsineLaw_affine h hg]
    exact ((integrable_const (Real.log (β - α))).add hI).congr (hae.mono fun t ht => ht.symm)
  · rw [integral_arcsineLaw_affine h hg]
    rw [integral_congr_ae hae, integral_add (integrable_const _) hI, integral_const, hE]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [Real.log_div hc.ne' (by norm_num)]
    ring

/-- Line 1409, (a), for `μ_{α,β}`: the integrability, the bound `∫ log|s - t| μ_{α,β}(dt) ≥ log((β - α)/4)`, and the equality for
`α ≤ s ≤ β`. -/
theorem arcsine_potential_a
    (hcirc : ∀ w : ℂ, 1 ≤ ‖w‖ →
      (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, Real.log ‖w - Complex.exp (θ * Complex.I)‖ = Real.log ‖w‖)
    {α β : ℝ} (h : α < β) (s : ℝ) :
    Integrable (fun t : ℝ => Real.log |s - t|) (arcsineLaw α β) ∧
      Real.log ((β - α) / 4) ≤ ∫ t, Real.log |s - t| ∂arcsineLaw α β ∧
      (s ∈ Icc α β → ∫ t, Real.log |s - t| ∂arcsineLaw α β = Real.log ((β - α) / 4)) := by
  have hc : 0 < β - α := sub_pos.2 h
  obtain ⟨w, hw, hroot⟩ := exists_root ((s - α) / (β - α))
  obtain ⟨hI, hE⟩ := log_potential_affine hcirc h s hw (by exact_mod_cast hroot)
  refine ⟨hI, ?_, ?_⟩
  · rw [hE]
    have := Real.log_nonneg hw
    linarith
  · intro hs
    have hs' : (s - α) / (β - α) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith [hs.1]) hc.le, (div_le_one hc).2 (by linarith [hs.2])⟩
    have hw1 : ‖w‖ = 1 := norm_eq_one_of_mem_Icc hs' hw hroot
    rw [hE, hw1, Real.log_one, add_zero]

/-! ### Lines 1411-1424: (b) -/

/-- Lines 1423-1424, "the second equality follows by differentiating `log(b + √(1 + b²))`":
`log(√(1 + q) + √q) = ∫_0^{√q} db/√(1 + b²)`, since `Real.arsinh b = log(b + √(1 + b²))` has derivative `1/√(1 + b²)`
(`Real.hasDerivAt_arsinh`) and vanishes at `0`. -/
theorem log_add_sqrt_eq_integral {q : ℝ} (hq : 0 ≤ q) :
    Real.log (Real.sqrt (1 + q) + Real.sqrt q) =
      ∫ b in (0:ℝ)..Real.sqrt q, (Real.sqrt (1 + b ^ 2))⁻¹ := by
  have hderiv : ∀ x ∈ uIcc (0:ℝ) (Real.sqrt q), HasDerivAt Real.arsinh (Real.sqrt (1 + x ^ 2))⁻¹ x :=
    fun x _ => Real.hasDerivAt_arsinh x
  have hcont : Continuous fun x : ℝ => (Real.sqrt (1 + x ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => (Real.sqrt_pos.2 (by positivity)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _), Real.arsinh_zero,
    sub_zero, Real.arsinh, Real.sq_sqrt hq, add_comm]

/-- Line 1420, `∫_0^{√q} db/√(1 + b²) ≤ √q` (the integrand is at most `1`). -/
theorem integral_inv_sqrt_le (q : ℝ) :
    ∫ b in (0:ℝ)..Real.sqrt q, (Real.sqrt (1 + b ^ 2))⁻¹ ≤ Real.sqrt q := by
  have hcont : Continuous fun x : ℝ => (Real.sqrt (1 + x ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => (Real.sqrt_pos.2 (by positivity)).ne'
  have := intervalIntegral.integral_mono_on (Real.sqrt_nonneg q) (hcont.intervalIntegrable _ _)
    (intervalIntegrable_const (c := (1:ℝ)) (μ := volume) (a := 0) (b := Real.sqrt q))
    (fun x _ => inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x])))
  simpa using this

/-- Lines 1411-1422, (b) for `α = 0` and `β = 1`: for `q ≥ 0`, `t ↦ log(1 + q/t)` is integrable under `μ_{0,1}` and
`∫ log(1 + q/t) μ_{0,1}(dt) = 2 log(√(1 + q) + √q)`. Take `s = -q`, `w = -(√(1 + q) + √q)²` and `s = 0`, `w = -1`, and subtract
`eq:arcsine-potential-root` at `s = 0` from `eq:arcsine-potential-root` at `s = -q` (lines 1414-1415). -/
theorem arcsine_potential_b_unit
    (hcirc : ∀ w : ℂ, 1 ≤ ‖w‖ →
      (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, Real.log ‖w - Complex.exp (θ * Complex.I)‖ = Real.log ‖w‖)
    {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun t : ℝ => Real.log (1 + q / t)) (arcsineLaw 0 1) ∧
      ∫ t, Real.log (1 + q / t) ∂arcsineLaw 0 1 = 2 * Real.log (Real.sqrt (1 + q) + Real.sqrt q) := by
  set a : ℝ := Real.sqrt (1 + q) with ha
  set b : ℝ := Real.sqrt q with hb
  have ha2 : a ^ 2 = 1 + q := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = q := Real.sq_sqrt hq
  have ha1 : 1 ≤ a := Real.one_le_sqrt.2 (by linarith)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg q
  have hu1 : 1 ≤ a + b := by linarith
  -- the root `w = -(a + b)²` of `w² - (4(-q) - 2) w + 1 = 0` (line 1411-1412)
  have hrootR : (-((a + b) ^ 2)) ^ 2 - (4 * (-q) - 2) * (-((a + b) ^ 2)) + 1 = 0 := by
    have hab : (a * b) ^ 2 = (1 + q) * q := by rw [mul_pow, ha2, hb2]
    have h2 : (a + b) ^ 2 = 1 + 2 * q + 2 * (a * b) := by nlinarith
    have h4 : (-((a + b) ^ 2)) ^ 2 = ((a + b) ^ 2) ^ 2 := by ring
    rw [h4, h2]
    linear_combination 4 * hab
  have hroot₁ : ((((-((a + b) ^ 2) : ℝ)) : ℂ)) ^ 2 - (4 * (((-q : ℝ)) : ℂ) - 2) * (((-((a + b) ^ 2) : ℝ)) : ℂ) + 1 = 0 := by
    exact_mod_cast hrootR
  have hnorm₁ : ‖(((-((a + b) ^ 2) : ℝ)) : ℂ)‖ = (a + b) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have hw₁ : 1 ≤ ‖(((-((a + b) ^ 2) : ℝ)) : ℂ)‖ := by
    rw [hnorm₁]; nlinarith
  have hroot₀ : ((-1 : ℂ)) ^ 2 - (4 * (((0 : ℝ)) : ℂ) - 2) * (-1 : ℂ) + 1 = 0 := by
    push_cast; ring
  have hw₀ : 1 ≤ ‖(-1 : ℂ)‖ := by simp
  obtain ⟨hI₁, hE₁⟩ := integral_log_abs_sub_arcsineLaw hcirc hw₁ hroot₁
  obtain ⟨hI₀, hE₀⟩ := integral_log_abs_sub_arcsineLaw hcirc hw₀ hroot₀
  have hae : (fun t : ℝ => Real.log (1 + q / t)) =ᵐ[arcsineLaw 0 1]
      fun t => Real.log |(-q) - t| - Real.log |(0:ℝ) - t| := by
    filter_upwards [ae_mem_Ioo 0 1] with t ht
    have ht0 : 0 < t := ht.1
    have e1 : |(-q) - t| = t + q := by
      rw [abs_of_neg (by linarith)]; ring
    have e2 : |(0:ℝ) - t| = t := by
      rw [zero_sub, abs_neg, abs_of_pos ht0]
    have e3 : 1 + q / t = (t + q) / t := by field_simp
    rw [e1, e2, e3, Real.log_div (by linarith) ht0.ne']
  refine ⟨(hI₁.sub hI₀).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub hI₁ hI₀, hE₁, hE₀, hnorm₁]
  simp only [norm_neg, norm_one, Real.log_one]
  rw [Real.log_pow]
  push_cast
  ring

/-- Lines 1383-1385 and 1411-1422, (b) for `μ_{α,β}`: for `q ≥ 0`, the integrand is integrable and
`∫ log(1 + q/(t - α)) μ_{α,β}(dt) ≤ 2 √(q/(β - α))` ("`q` in (b) is replaced by `q/(β - α)`", then
`2 log(√(1 + q) + √q) = 2 ∫_0^{√q} db/√(1 + b²) ≤ 2 √q`). -/
theorem arcsine_potential_b
    (hcirc : ∀ w : ℂ, 1 ≤ ‖w‖ →
      (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, Real.log ‖w - Complex.exp (θ * Complex.I)‖ = Real.log ‖w‖)
    {α β : ℝ} (h : α < β) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun t : ℝ => Real.log (1 + q / (t - α))) (arcsineLaw α β) ∧
      ∫ t, Real.log (1 + q / (t - α)) ∂arcsineLaw α β ≤ 2 * Real.sqrt (q / (β - α)) := by
  have hc : 0 < β - α := sub_pos.2 h
  have hq' : 0 ≤ q / (β - α) := div_nonneg hq hc.le
  have hg : Measurable (fun t : ℝ => Real.log (1 + q / (t - α))) := by fun_prop
  obtain ⟨hI, hE⟩ := arcsine_potential_b_unit hcirc hq'
  have hfun : ∀ t : ℝ, Real.log (1 + q / (α + (β - α) * t - α)) = Real.log (1 + q / (β - α) / t) := by
    intro t
    rw [add_sub_cancel_left, div_div]
  refine ⟨?_, ?_⟩
  · rw [integrable_arcsineLaw_affine h hg]
    simp only [hfun]
    exact hI
  · rw [integral_arcsineLaw_affine h hg]
    simp only [hfun]
    rw [hE, log_add_sqrt_eq_integral hq']
    have := integral_inv_sqrt_le (q / (β - α))
    linarith

/-! ### The statement of `l.arcsine-potential` (lines 1344-1364) -/

/-- `l.arcsine-potential` (lines 1344-1364, proved on lines 1382-1424) from the circle identity of lines 1399-1402
(Newton's shell theorem for the unit circle): the body of the frozen statement. Let `α < β` and `μ_{α,β}` the arcsine law.
(a) For every real `s`, `t ↦ log|s - t|` is integrable, `∫ log|s - t| μ_{α,β}(dt) ≥ log((β - α)/4)`, with equality when
`α ≤ s ≤ β`. (b) For every `q ≥ 0`, `t ↦ log(1 + q/(t - α))` is integrable and
`∫ log(1 + q/(t - α)) μ_{α,β}(dt) ≤ 2 √(q/(β - α))`. -/
theorem arcsine_potential
    (hcirc : ∀ w : ℂ, 1 ≤ ‖w‖ →
      (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, Real.log ‖w - Complex.exp (θ * Complex.I)‖ = Real.log ‖w‖) :
    ∀ α β : ℝ, α < β →
      (∀ s : ℝ, Integrable (fun t => Real.log |s - t|) (arcsineLaw α β) ∧
        Real.log ((β - α) / 4) ≤ ∫ t, Real.log |s - t| ∂arcsineLaw α β ∧
        (s ∈ Set.Icc α β → ∫ t, Real.log |s - t| ∂arcsineLaw α β = Real.log ((β - α) / 4))) ∧
      ∀ q : ℝ, 0 ≤ q → Integrable (fun t => Real.log (1 + q / (t - α))) (arcsineLaw α β) ∧
        ∫ t, Real.log (1 + q / (t - α)) ∂arcsineLaw α β ≤ 2 * Real.sqrt (q / (β - α)) :=
  fun _ _ h => ⟨fun s => arcsine_potential_a hcirc h s, fun _ hq => arcsine_potential_b hcirc h hq⟩


/-! ### The circle average as an average over the angle (lines 306-315, 1399-1402) -/

open Metric
open scoped Pointwise

/-- The point `(cos θ, sin θ)` of the unit circle `∂𝔹(0, 1) ⊂ ℝ²` (`EucSpace 2 = ℝ²`), the position of the angle `θ`. -/
noncomputable def circlePoint (θ : ℝ) : sphere (0 : EucSpace 2) 1 :=
  ⟨!₂[Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩

/-- The coordinates of `circlePoint θ`. -/
theorem coe_circlePoint (θ : ℝ) : (circlePoint θ : EucSpace 2) = !₂[Real.cos θ, Real.sin θ] := rfl

/-- `θ ↦ (cos θ, sin θ)` is continuous. -/
theorem continuous_circlePoint : Continuous circlePoint := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- Mathlib's polar coordinates of `ℂ`, `(r, θ) ↦ r e^{iθ}`, read in `ℝ²` through `z ↦ (Re z, Im z)`, are
`(r, θ) ↦ r (cos θ, sin θ)`. -/
theorem repr_polarCoord_symm (r θ : ℝ) :
    Complex.orthonormalBasisOneI.repr (Complex.polarCoord.symm (r, θ)) = r • (circlePoint θ : EucSpace 2) := by
  ext i
  fin_cases i <;> simp [Complex.polarCoord_symm_apply, coe_circlePoint, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- The cone of book lines 306-309: the point `r (cos θ, sin θ)` with `r > 0` lies in `{R x : 0 < R < 1, x ∈ A}` (the cone of
`A ⊂ ∂𝔹(0, 1)` cut at radius `1`) iff `r < 1` and `(cos θ, sin θ) ∈ A`. -/
theorem smul_circlePoint_mem_cone {A : Set (sphere (0 : EucSpace 2) 1)} {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r • (circlePoint θ : EucSpace 2) ∈ Ioo (0:ℝ) 1 • ((↑) '' A : Set (EucSpace 2)) ↔
      r ∈ Ioo (0:ℝ) 1 ∧ circlePoint θ ∈ A := by
  constructor
  · intro h
    obtain ⟨s, hs, _, ⟨y, hy, rfl⟩, hsy⟩ := Set.mem_smul.1 h
    have hn : s = r := by
      have := congrArg norm hsy
      rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 y.2, mem_sphere_zero_iff_norm.1 (circlePoint θ).2] at this
      simpa [abs_of_pos hs.1, abs_of_pos hr] using this
    subst hn
    have hyc : (y : EucSpace 2) = circlePoint θ := smul_right_injective _ hs.1.ne' hsy
    exact ⟨hs, by rwa [← Subtype.ext hyc]⟩
  · rintro ⟨hr', hA⟩
    exact Set.mem_smul.2 ⟨r, hr', _, ⟨circlePoint θ, hA, rfl⟩, rfl⟩

/-- FILL (line 311, `f_A(t) = Leb(Cone(A) ∩ 𝔹(0, t))` presupposes it): the cone `{R x : 0 < R < 1, x ∈ A}` of a Borel set `A` of
the unit circle is Borel. It is the image of the Borel set `(0, 1) × A` under the map `(R, x) ↦ R x`, which is continuous and
injective there (Lusin-Souslin). -/
theorem measurableSet_cone {A : Set (sphere (0 : EucSpace 2) 1)} (hA : MeasurableSet A) :
    MeasurableSet (Ioo (0:ℝ) 1 • ((↑) '' A : Set (EucSpace 2))) := by
  have hA' : MeasurableSet ((↑) '' A : Set (EucSpace 2)) :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurableSet_image.2 hA
  have : Ioo (0:ℝ) 1 • ((↑) '' A : Set (EucSpace 2)) =
      (fun p : ℝ × EucSpace 2 => p.1 • p.2) '' (Ioo (0:ℝ) 1 ×ˢ ((↑) '' A)) := by
    rw [← Set.image2_smul, ← Set.image_prod]
  rw [this]
  refine MeasurableSet.image_of_continuousOn_injOn (measurableSet_Ioo.prod hA') (by fun_prop) ?_
  rintro ⟨r, x⟩ ⟨hr, ⟨y, hy, rfl⟩⟩ ⟨r', x'⟩ ⟨hr', ⟨y', hy', rfl⟩⟩ h
  simp only at h hr hr'
  have hn : r = r' := by
    have := congrArg norm h
    rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 y.2, mem_sphere_zero_iff_norm.1 y'.2] at this
    simpa [abs_of_pos hr.1, abs_of_pos hr'.1] using this
  subst hn
  have := smul_right_injective _ hr.1.ne' h
  simp [this]


/-- Lines 311-315 with `d = 2`, `r = 1`: `f_A(1) = Leb(Cone(A) ∩ 𝔹(0, 1)) = (1/2) Leb{θ ∈ (-π, π) : (cos θ, sin θ) ∈ A}`.
Polar coordinates in the plane (Mathlib's `Complex.lintegral_comp_polarCoord_symm`, `∫_0^1 r dr = 1/2`). -/
theorem volume_cone {A : Set (sphere (0 : EucSpace 2) 1)} (hA : MeasurableSet A) :
    volume (Ioo (0:ℝ) 1 • ((↑) '' A : Set (EucSpace 2))) =
      ENNReal.ofReal (1 / 2) * volume (Ioo (-π) π ∩ circlePoint ⁻¹' A) := by
  have hCm := measurableSet_cone hA
  set C := Ioo (0:ℝ) 1 • ((↑) '' A : Set (EucSpace 2)) with hC
  set S : Set ℂ := Complex.orthonormalBasisOneI.repr ⁻¹' C with hS
  have hSm : MeasurableSet S := Complex.orthonormalBasisOneI.repr.continuous.measurable hCm
  have h1 : volume S = volume C :=
    Complex.orthonormalBasisOneI.measurePreserving_repr.measure_preimage hCm.nullMeasurableSet
  rw [← h1, ← lintegral_indicator_one hSm, ← Complex.lintegral_comp_polarCoord_symm]
  have hpt : ∀ p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 • S.indicator 1 (Complex.polarCoord.symm p) =
      (Ioo (0:ℝ) 1 ×ˢ (circlePoint ⁻¹' A)).indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) p := by
    rintro ⟨r, θ⟩ hp
    have hr : 0 < r := hp.1
    have hmem : Complex.polarCoord.symm (r, θ) ∈ S ↔ r ∈ Ioo (0:ℝ) 1 ∧ circlePoint θ ∈ A := by
      rw [hS, mem_preimage, repr_polarCoord_symm]
      exact smul_circlePoint_mem_cone hr θ
    by_cases h : r ∈ Ioo (0:ℝ) 1 ∧ circlePoint θ ∈ A
    · have h' : (r, θ) ∈ Ioo (0:ℝ) 1 ×ˢ (circlePoint ⁻¹' A) := ⟨h.1, h.2⟩
      rw [Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h']
      simp
    · have h' : (r, θ) ∉ Ioo (0:ℝ) 1 ×ˢ (circlePoint ⁻¹' A) := fun hh => h ⟨hh.1, hh.2⟩
      rw [Set.indicator_of_notMem (fun hh => h (hmem.1 hh)), Set.indicator_of_notMem h']
      simp
  have hT : MeasurableSet (Ioo (0:ℝ) 1 ×ˢ (circlePoint ⁻¹' A)) :=
    measurableSet_Ioo.prod (continuous_circlePoint.measurable hA)
  rw [show (_root_.polarCoord.target : Set (ℝ × ℝ)) = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl,
    setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => hpt p hp),
    lintegral_indicator hT, Measure.restrict_restrict hT]
  have hset : Ioo (0:ℝ) 1 ×ˢ (circlePoint ⁻¹' A) ∩ Ioi (0:ℝ) ×ˢ Ioo (-π) π =
      Ioo (0:ℝ) 1 ×ˢ (Ioo (-π) π ∩ circlePoint ⁻¹' A) := by
    ext ⟨r, θ⟩
    constructor
    · rintro ⟨⟨hr, hA'⟩, _, hθ⟩
      exact ⟨hr, hθ, hA'⟩
    · rintro ⟨hr, hθ, hA'⟩
      exact ⟨⟨hr, hA'⟩, hr.1, hθ⟩
  rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by fun_prop : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1) _)]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ (by fun_prop)]
  congr 1
  have hi : Integrable (fun x : ℝ => x) (volume.restrict (Ioo (0:ℝ) 1)) :=
    (continuous_id.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun x => x :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun x hx => hx.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp [integral_id]

/-- Lines 306-315, `S(A) = d r^{d-1} f_A(1)` with `d = 2`, `r = 1`: the surface measure of the unit circle is arc length,
`S(A) = Leb{θ ∈ (-π, π) : (cos θ, sin θ) ∈ A}` for Borel `A`. (`unitSphereMeasure 2` is Mathlib's `toSphere`, whose cone formula
`toSphere_apply'` is the book's `S(A) = d f_A(1)`.) -/
theorem unitSphereMeasure_two_apply {A : Set (sphere (0 : EucSpace 2) 1)} (hA : MeasurableSet A) :
    unitSphereMeasure 2 A = volume (Ioo (-π) π ∩ circlePoint ⁻¹' A) := by
  unfold unitSphereMeasure
  rw [Measure.toSphere_apply' _ hA, volume_cone hA, finrank_euclideanSpace_fin, ← mul_assoc]
  have h2 : ((2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h2, one_mul]

/-- The surface measure of the unit circle is the image of Lebesgue measure on `(-π, π)` under `θ ↦ (cos θ, sin θ)`. -/
theorem map_circlePoint :
    (volume.restrict (Ioo (-π) π)).map circlePoint = unitSphereMeasure 2 := by
  ext A hA
  rw [Measure.map_apply continuous_circlePoint.measurable hA,
    Measure.restrict_apply (continuous_circlePoint.measurable hA), unitSphereMeasure_two_apply hA, Set.inter_comm]


/-- The integral over the unit circle `∂𝔹(0, 1) ⊂ ℝ²` as an integral over `θ ∈ (-π, π)`. -/
theorem integral_unitSphereMeasure_two {F : sphere (0 : EucSpace 2) 1 → ℝ}
    (hF : AEStronglyMeasurable F (unitSphereMeasure 2)) :
    ∫ y, F y ∂unitSphereMeasure 2 = ∫ θ in Ioo (-π) π, F (circlePoint θ) := by
  rw [← map_circlePoint] at hF ⊢
  exact integral_map continuous_circlePoint.aemeasurable hF

/-- The average over the unit circle `∂𝔹(0, 1) ⊂ ℝ²` is the average over the angle: for a measurable `f` on `ℝ²`,
`⨍_{∂𝔹(0,1)} f dS = (2π)⁻¹ ∫_0^{2π} f(cos θ, sin θ) dθ` (no integrability is assumed: both sides vanish together). With the
surface measure of lines 306-315 this is the identification of the circle average in the use of Newton's shell theorem on lines
1399-1402. -/
theorem average_unitSphereMeasure_two {f : EucSpace 2 → ℝ} (hf : Measurable f) :
    ⨍ y, f (y : EucSpace 2) ∂unitSphereMeasure 2 =
      (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, f !₂[Real.cos θ, Real.sin θ] := by
  have hpi := Real.pi_pos
  have huniv : (unitSphereMeasure 2).real univ = 2 * π := by
    rw [measureReal_def, unitSphereMeasure_two_apply MeasurableSet.univ, preimage_univ, inter_univ,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hF : AEStronglyMeasurable (fun y : sphere (0 : EucSpace 2) 1 => f (y : EucSpace 2)) (unitSphereMeasure 2) :=
    (hf.comp measurable_subtype_coe).aestronglyMeasurable
  rw [average_eq, huniv, integral_unitSphereMeasure_two hF, smul_eq_mul]
  congr 1
  have hper : Function.Periodic (fun θ : ℝ => f !₂[Real.cos θ, Real.sin θ]) (2 * π) := by
    intro θ
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h := hper.intervalIntegral_add_eq (-π) 0
  have e : -π + 2 * π = π := by ring
  rw [e, zero_add] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  exact h

/-- For `w ∈ ℂ` read as `(Re w, Im w) ∈ ℝ²`: `|(Re w, Im w) - (cos θ, sin θ)| = |w - e^{iθ}|`. -/
theorem norm_sub_circlePoint (w : ℂ) (θ : ℝ) :
    ‖(!₂[w.re, w.im] : EucSpace 2) - !₂[Real.cos θ, Real.sin θ]‖ = ‖w - Complex.exp (θ * Complex.I)‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
  simp [Fin.sum_univ_two, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The circle average of `log|x - y|`, `x = (Re w, Im w)`, over `y ∈ ∂𝔹(0, 1) ⊂ ℝ²` is the `θ`-average `(2π)⁻¹ ∫_0^{2π} log|w - e^{iθ}| dθ`
of lines 1399-1402. -/
theorem average_log_norm_sub_unitSphereMeasure (w : ℂ) :
    ⨍ y, Real.log ‖(!₂[w.re, w.im] : EucSpace 2) - (y : EucSpace 2)‖ ∂unitSphereMeasure 2 =
      (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, Real.log ‖w - Complex.exp (θ * Complex.I)‖ := by
  rw [average_unitSphereMeasure_two (f := fun x : EucSpace 2 => Real.log ‖(!₂[w.re, w.im] : EucSpace 2) - x‖)
    (by fun_prop)]
  simp_rw [norm_sub_circlePoint]

/-- Lines 1399-1402, “since `𝒢` is a negative multiple of the logarithm in the plane and `|w| ≥ 1`, by Newton's shell theorem for the unit
circle `(2π)⁻¹ ∫_0^{2π} log|w - e^{±iθ}| dθ = log|w|`”: the circle identity `hcirc` of the theorems above follows from the case
`d = 2`, `r = 1`, `|x| ≥ 1` of Newton's shell theorem `l.newtonshell` (line 992, displayed on lines 994-998), for which the library
statement is `⨍ 𝒢(x - r y) dS(y) = 𝒢(x)`, `𝒢 = -(1/2π) log` in the plane. Here `hshell` is that case. -/
theorem circle_identity_of_shell
    (hshell : ∀ x : EucSpace 2, 1 ≤ ‖x‖ →
      ⨍ y, contGreen 2 (x - (1 : ℝ) • (y : EucSpace 2)) ∂unitSphereMeasure 2 = contGreen 2 x) :
    ∀ w : ℂ, 1 ≤ ‖w‖ →
      (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, Real.log ‖w - Complex.exp (θ * Complex.I)‖ = Real.log ‖w‖ := by
  intro w hw
  have hpi := Real.pi_pos
  have hx : ‖(!₂[w.re, w.im] : EucSpace 2)‖ = ‖w‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [Fin.sum_univ_two]
  have h := hshell !₂[w.re, w.im] (by rw [hx]; exact hw)
  have hfun : ∀ z : EucSpace 2, contGreen 2 z = -(1 / (2 * π)) * Real.log ‖z‖ := fun z => by simp [contGreen]
  simp_rw [one_smul, hfun] at h
  rw [hx] at h
  rw [← average_log_norm_sub_unitSphereMeasure]
  have hc : -(1 / (2 * π)) ≠ 0 := by
    have : 0 < 1 / (2 * π) := by positivity
    linarith
  refine mul_left_cancel₀ hc ?_
  rw [← h, average_eq, average_eq, smul_eq_mul, smul_eq_mul, integral_const_mul]
  ring

end LaplacianGrowth.Continuum.ArcsinePotential
