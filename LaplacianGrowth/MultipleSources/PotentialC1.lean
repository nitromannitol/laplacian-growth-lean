import LaplacianGrowth.MultipleSources.Defs
import LaplacianGrowth.Continuum.GreenIntegrable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The logarithmic potential of a bounded density is `C¹` (`chapter-multiple-sources.tex`, book pin `65beea4`)

Lemma `l.ms-potential-c1` (statement lines 187-194, proof lines 196-213): for `σ` bounded, measurable, with bounded
support on `ℝ² = ℂ`, the potential `𝒢σ` (`cPotential σ`) is continuously differentiable and
`∇𝒢σ(x) = ∫ ∇𝒢(x - y) σ(y) dy`. The gradient is the derivative `fderiv ℝ`, a linear form `ℂ →L[ℝ] ℝ`, and the
book's `h · F(x)` is `F(x) h`. Throughout, `σ` is measurable, `|σ| ≤ M` (the book's `‖σ‖_∞`) and `σ = 0` off `𝔹(0, L)`.
The proof is the book's, in the book's order (FILL = a step the book leaves to the reader):

* Lines 197-198, "The kernel satisfies `|∇𝒢(z)| = (2π|z|)⁻¹`": `hasFDerivAt_cGreen`, `fderiv_cGreen` and
  `norm_fderiv_cGreen` (FILL: the derivative of `-(2π)⁻¹ log |z|` is `-(2π)⁻¹ |z|⁻² ⟨z, ·⟩`, and at `z = 0`, where `𝒢`
  is not differentiable (`not_differentiableAt_cGreen_zero`), `fderiv` is `0`); `continuousAt_fderiv_cGreen` (the kernel
  is continuous off `0`) and `stronglyMeasurable_fderiv_cGreen`.
* Lines 197-198, "which is locally integrable": `integrableOn_inv_norm_ball` and `integrableOn_ball_fderiv_cGreen`;
  `integral_inv_norm_ball` (FILL, polar coordinates: `∫_{𝔹(0, ρ)} |w|⁻¹ dw = 2πρ`) and
  `setIntegral_norm_fderiv_cGreen_ball` (`∫_{𝔹(0, ρ)} |∇𝒢| = ρ`).
* Line 198, "Let `F(x) := ∫ ∇𝒢(x - y) σ(y) dy`": the integral exists, `integrable_smul_fderiv_cGreen_sub` (from the
  domination `norm_smul_comp_sub_le`, `integrable_smul_comp_sub`, as for `𝒢` in `Continuum/GreenIntegrable.lean`).
* Lines 199-201, "we split this integral into a small disk and its complement; the disk contributes at most `C‖σ‖_∞`
  times its radius": `setIntegral_norm_smul_sub_ball_le` (with `C = 3`; FILL: the disk `𝔹(x, r)` lies in `𝔹(x', 2r)`,
  and the change of variables `w = c - y`, `setIntegral_comp_sub_ball`).
* Lines 201-202, "the kernel is uniformly continuous on the bounded remainder": `exists_norm_smul_sub_le_indicator`
  (uniform continuity on the compact annulus `r/2 ≤ |z| ≤ |x| + L + r`); continuity of `F`:
  `continuous_integral_smul_fderiv_cGreen_sub`.
* Lines 202-205, "Integrating along a segment and using Fubini's theorem (which applies because the integral of `|∇𝒢|`
  over a bounded set is bounded uniformly over translates in a bounded set)": the bound
  `integral_norm_smul_fderiv_cGreen_sub_le` (`∫ |σ(y)| |∇𝒢(z - y)| dy ≤ ‖σ‖_∞ (L + |z|)`) and the integrability on
  `[0, 1] × ℂ`, `integrable_segment_prod`. FILL: the segment `[x, x + h]` is a null set of `ℂ` (`volume_segment`), and
  for `y` off it the fundamental theorem of calculus gives `𝒢(x + h - y) - 𝒢(x - y) = ∫_0^1 ∇𝒢(x + th - y) h dt`
  (`cGreen_sub_eq_integral`).
* Line 207, the first equality `𝒢σ(x + h) - 𝒢σ(x) = ∫_0^1 h · F(x + th) dt`: `cPotential_add_sub_eq_integral`.
* Lines 208 and 211, "`= h · F(x) + o(|h|)`, where the last equality uses the continuity of `F`":
  `hasFDerivAt_cPotential_of_ball`.
* Lines 211-212, "Thus `F` is the continuous gradient of `𝒢σ`": `hasFDerivAt_cPotential`, `fderiv_cPotential`,
  `contDiff_cPotential`, with `L` from the bounded support (`exists_pos_notMem_ball_eq_zero`).

The integrability of `𝒢` on balls of `ℂ` (`integrableOn_ball_cGreen`) is `GreenIntegrable.integrableOn_ball_contGreen`
read through `Continuum.Planar.planarEquiv`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.MultipleSources.PotentialC1

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.MultipleSources

/-! ### The kernel `∇𝒢` (book lines 197-198) -/

/-- The derivative of `𝒢(z) = -(2π)⁻¹ log |z|` at `z ≠ 0` is `-(2π)⁻¹ |z|⁻² ⟨z, ·⟩` (book line 197, FILL):
`log |z| = ½ log |z|²` and the derivative of `|z|²` is `2 ⟨z, ·⟩`. -/
theorem hasFDerivAt_cGreen {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt cGreen ((-(1 / (2 * Real.pi)) * (‖z‖ ^ 2)⁻¹) • innerSL ℝ z) z := by
  have hfun : cGreen = fun w : ℂ => (-(1 / (2 * Real.pi)) * (1 / 2)) * Real.log (‖w‖ ^ 2) := by
    funext w
    rw [cGreen_apply, Real.log_pow]
    push_cast
    ring
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log hz2).const_mul
    (-(1 / (2 * Real.pi)) * (1 / 2))
  rw [hfun]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- `𝒢` is differentiable off the singularity (book line 197). -/
theorem differentiableAt_cGreen {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℝ cGreen z :=
  (hasFDerivAt_cGreen hz).differentiableAt

/-- `𝒢` is not differentiable at the singularity `0` (FILL: `𝒢(t) = -(2π)⁻¹ log t → +∞` as `t → 0⁺`, so `𝒢` is not
even continuous at `0`); hence the Lean `fderiv` of `𝒢` at `0` is `0`. -/
theorem not_differentiableAt_cGreen_zero : ¬ DifferentiableAt ℝ cGreen 0 := by
  intro h
  have h1 : ContinuousAt (fun t : ℝ => -(2 * Real.pi) * cGreen (t : ℂ)) 0 :=
    continuousAt_const.mul (h.continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp))
  have h2 : (fun t : ℝ => -(2 * Real.pi) * cGreen (t : ℂ)) = Real.log := by
    funext t
    rw [cGreen_apply, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
    field_simp
  rw [h2] at h1
  exact Real.continuousAt_log_iff.1 h1 rfl

/-- The kernel `∇𝒢(z) = -(2π)⁻¹ |z|⁻² ⟨z, ·⟩` at every `z` (book line 197; at `z = 0` both sides are `0`). -/
theorem fderiv_cGreen (z : ℂ) :
    fderiv ℝ cGreen z = (-(1 / (2 * Real.pi)) * (‖z‖ ^ 2)⁻¹) • innerSL ℝ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [fderiv_zero_of_not_differentiableAt not_differentiableAt_cGreen_zero, map_zero, smul_zero]
  · exact (hasFDerivAt_cGreen hz).fderiv

/-- The book's `|∇𝒢(z)| = (2π|z|)⁻¹` (book line 197, FILL: `‖⟨z, ·⟩‖ = |z|`; at `z = 0` both sides are `0`). -/
theorem norm_fderiv_cGreen (z : ℂ) : ‖fderiv ℝ cGreen z‖ = (2 * Real.pi * ‖z‖)⁻¹ := by
  rw [fderiv_cGreen, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖z‖ ^ 2)⁻¹), mul_inv, one_div]
  rcases eq_or_ne ‖z‖ 0 with h | h
  · rw [h]
    simp
  · have h' : (‖z‖ ^ 2)⁻¹ * ‖z‖ = ‖z‖⁻¹ := by
      rw [pow_two, mul_inv, mul_assoc, inv_mul_cancel₀ h, mul_one]
    rw [mul_assoc, h']

/-- The kernel is continuous off the singularity (book lines 201-202, used for "the kernel is uniformly continuous on
the bounded remainder"). -/
theorem continuousAt_fderiv_cGreen {z : ℂ} (hz : z ≠ 0) : ContinuousAt (fderiv ℝ cGreen) z := by
  rw [show fderiv ℝ cGreen = fun w : ℂ => (-(1 / (2 * Real.pi)) * (‖w‖ ^ 2)⁻¹) • innerSL ℝ w from
    funext fderiv_cGreen]
  exact (continuousAt_const.mul ((continuous_norm.pow 2).continuousAt.inv₀
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hz)))).smul (innerSL ℝ (E := ℂ)).continuous.continuousAt

/-- The kernel is strongly measurable (it is given by the formula `fderiv_cGreen`). -/
theorem stronglyMeasurable_fderiv_cGreen : StronglyMeasurable (fderiv ℝ cGreen) := by
  rw [show fderiv ℝ cGreen = fun w : ℂ => (-(1 / (2 * Real.pi)) * (‖w‖ ^ 2)⁻¹) • innerSL ℝ w from
    funext fderiv_cGreen]
  exact (measurable_const.mul ((continuous_norm.pow 2).measurable.inv)).stronglyMeasurable.smul
    (innerSL ℝ (E := ℂ)).continuous.stronglyMeasurable

/-- `z ↦ ∇𝒢(z) h` is measurable, for every `h`. -/
theorem measurable_fderiv_cGreen_apply (h : ℂ) : Measurable fun z => fderiv ℝ cGreen z h :=
  ((ContinuousLinearMap.apply ℝ ℝ h).continuous.comp_stronglyMeasurable
    stronglyMeasurable_fderiv_cGreen).measurable

/-! ### Local integrability of the kernel (book lines 197-198) -/

/-- `|w|⁻¹` is integrable on every disk `𝔹(0, ρ)` of `ℂ` (book lines 197-198, "locally integrable"): Mathlib's
`integrableOn_ball_of_norm_le_rpow` with exponent `1 < 2`. -/
theorem integrableOn_inv_norm_ball (ρ : ℝ) : IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (ball 0 ρ) := by
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) (by rw [Complex.finrank_real_complex]; norm_num)
    (C := 1) (α := 1) (by rw [Complex.finrank_real_complex]; norm_num) (ae_of_all _ fun w => ?_)
    (continuous_norm.measurable.inv).aestronglyMeasurable
  rw [Real.rpow_neg_one, one_mul, norm_inv, norm_norm]

/-- FILL (polar coordinates, Mathlib's `integral_fun_norm_addHaar`): `∫_{𝔹(0, ρ)} |w|⁻¹ dw = 2πρ` on `ℂ`. -/
theorem integral_inv_norm_ball {ρ : ℝ} (hρ : 0 ≤ ρ) : ∫ w in ball (0 : ℂ) ρ, ‖w‖⁻¹ = 2 * Real.pi * ρ := by
  have h1 : ∫ w in ball (0 : ℂ) ρ, ‖w‖⁻¹ = ∫ w : ℂ, (Iio ρ).indicator (fun t : ℝ => t⁻¹) ‖w‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext w
    by_cases hw : ‖w‖ < ρ
    · rw [indicator_of_mem (mem_ball_zero_iff.2 hw), indicator_of_mem (show ‖w‖ ∈ Iio ρ from hw)]
    · rw [indicator_of_notMem (fun h => hw (mem_ball_zero_iff.1 h)),
        indicator_of_notMem (show ‖w‖ ∉ Iio ρ from hw)]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) • (Iio ρ).indicator (fun t : ℝ => t⁻¹) y = ρ := by
    have h3 : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ ℂ - 1) • (Iio ρ).indicator (fun t : ℝ => t⁻¹) y)
        ((Iio ρ).indicator fun _ => (1 : ℝ)) (Ioi 0) := by
      intro y hy
      simp only [Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl, pow_one, smul_eq_mul]
      by_cases hyρ : y < ρ
      · rw [indicator_of_mem (show y ∈ Iio ρ from hyρ), indicator_of_mem (show y ∈ Iio ρ from hyρ),
          mul_inv_cancel₀ (ne_of_gt hy)]
      · rw [indicator_of_notMem (show y ∉ Iio ρ from hyρ), indicator_of_notMem (show y ∉ Iio ρ from hyρ),
          mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi h3, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Ioi_inter_Iio, setIntegral_const, smul_eq_mul,
      mul_one, Real.volume_real_Ioo_of_le hρ, sub_zero]
  have hvol : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [h1, integral_fun_norm_addHaar, h2, Complex.finrank_real_complex, hvol, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_ofNat]
  ring

/-- The kernel `∇𝒢` is integrable on every disk `𝔹(0, ρ)` (book lines 197-198). -/
theorem integrableOn_ball_fderiv_cGreen (ρ : ℝ) : IntegrableOn (fderiv ℝ cGreen) (ball (0 : ℂ) ρ) :=
  ((integrableOn_inv_norm_ball ρ).const_mul (2 * Real.pi)⁻¹).mono'
    stronglyMeasurable_fderiv_cGreen.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [norm_fderiv_cGreen, mul_inv])

/-- `∫_{𝔹(0, ρ)} |∇𝒢(w)| dw = ρ` (book lines 197-198 and `integral_inv_norm_ball`). -/
theorem setIntegral_norm_fderiv_cGreen_ball {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ w in ball (0 : ℂ) ρ, ‖fderiv ℝ cGreen w‖ = ρ := by
  have h : ∀ w : ℂ, ‖fderiv ℝ cGreen w‖ = (2 * Real.pi)⁻¹ * ‖w‖⁻¹ := fun w => by
    rw [norm_fderiv_cGreen, mul_inv]
  simp_rw [h]
  rw [integral_const_mul, integral_inv_norm_ball hρ, inv_mul_cancel_left₀ (by positivity)]

/-- `𝒢` is integrable on every disk `𝔹(0, ρ)` of `ℂ`: `GreenIntegrable.integrableOn_ball_contGreen` read through the
measure preserving isometry `Continuum.Planar.planarEquiv`. -/
theorem integrableOn_ball_cGreen (ρ : ℝ) : IntegrableOn cGreen (ball (0 : ℂ) ρ) := by
  have h := (planeEquiv_measurePreserving.integrableOn_comp_preimage
    Continuum.Planar.planarEquiv.toHomeomorph.measurableEmbedding).2 (GreenIntegrable.integrableOn_ball_contGreen le_rfl ρ)
  rwa [LinearIsometryEquiv.preimage_ball, map_zero] at h

/-- `𝒢` is measurable on `ℂ`. -/
theorem measurable_cGreen : Measurable cGreen :=
  (GreenIntegrable.measurable_contGreen 2).comp Continuum.Planar.planarEquiv.continuous.measurable

/-! ### Integrals of `σ(y) g(z - y)` for `g` integrable on disks -/

section Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The change of variables `w = c - y`: `∫_{𝔹(c, ρ)} g(c - y) dy = ∫_{𝔹(0, ρ)} g(w) dw` (FILL). -/
theorem setIntegral_comp_sub_ball (g : ℂ → E) (c : ℂ) (ρ : ℝ) :
    ∫ y in ball c ρ, g (c - y) = ∫ w in ball (0 : ℂ) ρ, g w := by
  have hmem : ∀ y, y ∈ ball c ρ ↔ c - y ∈ ball (0 : ℂ) ρ := fun y => by
    rw [mem_ball, mem_ball_zero_iff, dist_eq_norm, norm_sub_rev]
  calc ∫ y in ball c ρ, g (c - y) = ∫ y, (ball (0 : ℂ) ρ).indicator g (c - y) := by
        rw [← integral_indicator measurableSet_ball]
        congr 1
        funext y
        by_cases hy : y ∈ ball c ρ
        · rw [indicator_of_mem hy, indicator_of_mem ((hmem y).1 hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy ((hmem y).2 h))]
    _ = ∫ w, (ball (0 : ℂ) ρ).indicator g w := integral_sub_left_eq_self _ volume c
    _ = ∫ w in ball (0 : ℂ) ρ, g w := integral_indicator measurableSet_ball

omit [NormedSpace ℝ E] in
/-- If `g` is integrable on `𝔹(0, ρ)`, then `y ↦ g(c - y)` is integrable on `𝔹(c, ρ)`. -/
theorem integrableOn_comp_sub_ball {g : ℂ → E} {c : ℂ} {ρ : ℝ} (hg : IntegrableOn g (ball (0 : ℂ) ρ)) :
    IntegrableOn (fun y => g (c - y)) (ball c ρ) := by
  have hi : Integrable ((ball (0 : ℂ) ρ).indicator g) := (integrable_indicator_iff measurableSet_ball).2 hg
  refine (hi.comp_sub_left c).integrableOn.congr_fun (fun y hy => ?_) measurableSet_ball
  have hy' : c - y ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_sub_rev, ← dist_eq_norm]
    exact hy
  simp only [indicator_of_mem hy']

variable {σ : ℂ → ℝ} {M L : ℝ}

/-- The domination `|σ(y)| |g(z - y)| ≤ M 1_{𝔹(0, L + |z|)}(z - y) |g(z - y)|` for `|σ| ≤ M`, `σ = 0` off `𝔹(0, L)`
(as `GreenIntegrable.abs_mul_contGreen_sub_le` for `g = 𝒢`). -/
theorem norm_smul_comp_sub_le (g : ℂ → E) (hM : ∀ y, |σ y| ≤ M) (hL : ∀ y, y ∉ ball (0 : ℂ) L → σ y = 0)
    (z y : ℂ) :
    ‖σ y • g (z - y)‖ ≤ M * (ball (0 : ℂ) (L + ‖z‖)).indicator (fun w => ‖g w‖) (z - y) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y)
  by_cases hy : y ∈ ball (0 : ℂ) L
  · have hzy : z - y ∈ ball (0 : ℂ) (L + ‖z‖) := by
      rw [mem_ball_zero_iff] at hy ⊢
      calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le _ _
        _ < L + ‖z‖ := by linarith
    rw [indicator_of_mem hzy, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  · rw [hL y hy, zero_smul, norm_zero]
    exact mul_nonneg hM0 (indicator_nonneg (fun w _ => norm_nonneg _) _)

/-- For `g` integrable on disks, `y ↦ σ(y) g(z - y)` is integrable. -/
theorem integrable_smul_comp_sub {g : ℂ → E} (hg : ∀ ρ, IntegrableOn g (ball (0 : ℂ) ρ))
    (hgm : AEStronglyMeasurable g volume) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : ℂ) L → σ y = 0) (z : ℂ) :
    Integrable (fun y => σ y • g (z - y)) := by
  have hi : Integrable ((ball (0 : ℂ) (L + ‖z‖)).indicator (fun w => ‖g w‖)) :=
    (integrable_indicator_iff measurableSet_ball).2 (hg _).norm
  have hmeas : AEStronglyMeasurable (fun y => σ y • g (z - y)) volume :=
    hσ.aestronglyMeasurable.smul
      (hgm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume z))
  exact ((hi.comp_sub_left z).const_mul M).mono' hmeas
    (Eventually.of_forall (norm_smul_comp_sub_le g hM hL z))

/-- `∫ |σ(y)| |g(z - y)| dy ≤ M ∫_{𝔹(0, L + |z|)} |g|`. -/
theorem integral_norm_smul_comp_sub_le {g : ℂ → E} (hg : ∀ ρ, IntegrableOn g (ball (0 : ℂ) ρ))
    (hgm : AEStronglyMeasurable g volume) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : ℂ) L → σ y = 0) (z : ℂ) :
    ∫ y, ‖σ y • g (z - y)‖ ≤ M * ∫ w in ball (0 : ℂ) (L + ‖z‖), ‖g w‖ := by
  have hi : Integrable ((ball (0 : ℂ) (L + ‖z‖)).indicator (fun w => ‖g w‖)) :=
    (integrable_indicator_iff measurableSet_ball).2 (hg _).norm
  calc ∫ y, ‖σ y • g (z - y)‖
      ≤ ∫ y, M * (ball (0 : ℂ) (L + ‖z‖)).indicator (fun w => ‖g w‖) (z - y) :=
        integral_mono (integrable_smul_comp_sub hg hgm hσ hM hL z).norm ((hi.comp_sub_left z).const_mul M)
          (norm_smul_comp_sub_le g hM hL z)
    _ = M * ∫ w in ball (0 : ℂ) (L + ‖z‖), ‖g w‖ := by
        rw [integral_const_mul, integral_sub_left_eq_self
          ((ball (0 : ℂ) (L + ‖z‖)).indicator fun w => ‖g w‖) volume z, integral_indicator measurableSet_ball]

end Translate

/-! ### The function `F(x) = ∫ ∇𝒢(x - y) σ(y) dy` and its continuity (book lines 198-202) -/

variable {σ : ℂ → ℝ} {M L : ℝ}

/-- `F(x) = ∫ ∇𝒢(x - y) σ(y) dy` exists: the integrand is integrable (book line 198). -/
theorem integrable_smul_fderiv_cGreen_sub (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : ℂ) L → σ y = 0) (z : ℂ) :
    Integrable (fun y => σ y • fderiv ℝ cGreen (z - y)) :=
  integrable_smul_comp_sub integrableOn_ball_fderiv_cGreen
    stronglyMeasurable_fderiv_cGreen.aestronglyMeasurable hσ hM hL z

/-- Book lines 203-205, "the integral of `|∇𝒢|` over a bounded set is bounded uniformly over translates in a bounded
set": `∫ |σ(y)| |∇𝒢(z - y)| dy ≤ ‖σ‖_∞ (L + |z|)`. -/
theorem integral_norm_smul_fderiv_cGreen_sub_le (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : ℂ) L → σ y = 0) (hL0 : 0 ≤ L) (z : ℂ) :
    ∫ y, ‖σ y • fderiv ℝ cGreen (z - y)‖ ≤ M * (L + ‖z‖) := by
  have h := integral_norm_smul_comp_sub_le integrableOn_ball_fderiv_cGreen
    stronglyMeasurable_fderiv_cGreen.aestronglyMeasurable hσ hM hL z
  rwa [setIntegral_norm_fderiv_cGreen_ball (add_nonneg hL0 (norm_nonneg z))] at h

/-- `∫_{𝔹(c, ρ)} |∇𝒢(c - y)| dy = ρ`. -/
theorem setIntegral_norm_fderiv_cGreen_sub_ball (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ y in ball c ρ, ‖fderiv ℝ cGreen (c - y)‖ = ρ := by
  rw [setIntegral_comp_sub_ball (fun w => ‖fderiv ℝ cGreen w‖) c ρ, setIntegral_norm_fderiv_cGreen_ball hρ]

/-- Book lines 199-201, "the disk contributes at most `C‖σ‖_∞` times its radius": for `|x' - x| < r`,
`∫_{𝔹(x, r)} |σ(y)| |∇𝒢(x' - y) - ∇𝒢(x - y)| dy ≤ 3 ‖σ‖_∞ r` (FILL: `𝔹(x, r) ⊂ 𝔹(x', 2r)`). -/
theorem setIntegral_norm_smul_sub_ball_le (hM : ∀ y, |σ y| ≤ M) {x x' : ℂ} {r : ℝ} (hr : 0 < r)
    (hx' : ‖x' - x‖ < r) :
    ∫ y in ball x r, ‖σ y • (fderiv ℝ cGreen (x' - y) - fderiv ℝ cGreen (x - y))‖ ≤ 3 * M * r := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hsub : ball x r ⊆ ball x' (2 * r) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    calc dist y x' ≤ dist y x + dist x x' := dist_triangle _ _ _
      _ < r + r := add_lt_add hy (by rwa [dist_comm, dist_eq_norm])
      _ = 2 * r := by ring
  have h1 : IntegrableOn (fun y => ‖fderiv ℝ cGreen (x' - y)‖) (ball x' (2 * r)) :=
    integrableOn_comp_sub_ball (integrableOn_ball_fderiv_cGreen _).norm
  have h2 : IntegrableOn (fun y => ‖fderiv ℝ cGreen (x - y)‖) (ball x r) :=
    integrableOn_comp_sub_ball (integrableOn_ball_fderiv_cGreen _).norm
  have h3 : ∫ y in ball x r, ‖fderiv ℝ cGreen (x' - y)‖ ≤ 2 * r :=
    calc ∫ y in ball x r, ‖fderiv ℝ cGreen (x' - y)‖
        ≤ ∫ y in ball x' (2 * r), ‖fderiv ℝ cGreen (x' - y)‖ :=
          setIntegral_mono_set h1 (Eventually.of_forall fun y => norm_nonneg _) hsub.eventuallyLE
      _ = 2 * r := setIntegral_norm_fderiv_cGreen_sub_ball x' (by linarith)
  have h4 : ∫ y in ball x r, ‖fderiv ℝ cGreen (x - y)‖ = r := setIntegral_norm_fderiv_cGreen_sub_ball x hr.le
  calc ∫ y in ball x r, ‖σ y • (fderiv ℝ cGreen (x' - y) - fderiv ℝ cGreen (x - y))‖
      ≤ ∫ y in ball x r, M * (‖fderiv ℝ cGreen (x' - y)‖ + ‖fderiv ℝ cGreen (x - y)‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
          (((h1.mono_set hsub).add h2).const_mul M) (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hM y) (norm_sub_le _ _) (norm_nonneg _) hM0
    _ = M * ((∫ y in ball x r, ‖fderiv ℝ cGreen (x' - y)‖) + ∫ y in ball x r, ‖fderiv ℝ cGreen (x - y)‖) := by
        rw [integral_const_mul, integral_add (h1.mono_set hsub) h2]
    _ ≤ M * (2 * r + r) := mul_le_mul_of_nonneg_left (by rw [h4]; linarith) hM0
    _ = 3 * M * r := by ring

/-- Book lines 201-202, "the kernel is uniformly continuous on the bounded remainder": given `r, η > 0` there is `δ > 0`
such that for `|x' - x| < δ` and `y ∉ 𝔹(x, r)`, `|σ(y)| |∇𝒢(x' - y) - ∇𝒢(x - y)| ≤ ‖σ‖_∞ η 1_{𝔹(0, L)}(y)`. The
points `x - y`, `x' - y` (`y ∈ 𝔹(0, L)`) lie in the compact annulus `r/2 ≤ |z| ≤ |x| + L + r`, which avoids `0`. -/
theorem exists_norm_smul_sub_le_indicator (hM : ∀ y, |σ y| ≤ M) (hL : ∀ y, y ∉ ball (0 : ℂ) L → σ y = 0)
    (x : ℂ) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ δ > 0, ∀ x' : ℂ, ‖x' - x‖ < δ → ∀ y, y ∉ ball x r →
      ‖σ y • (fderiv ℝ cGreen (x' - y) - fderiv ℝ cGreen (x - y))‖ ≤
        M * η * (ball (0 : ℂ) L).indicator 1 y := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hAc : IsCompact (closedBall (0 : ℂ) (‖x‖ + L + r) \ ball 0 (r / 2)) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  have hKc : ContinuousOn (fderiv ℝ cGreen) (closedBall (0 : ℂ) (‖x‖ + L + r) \ ball 0 (r / 2)) := by
    intro z hz
    refine (continuousAt_fderiv_cGreen ?_).continuousWithinAt
    rintro rfl
    exact hz.2 (mem_ball_self (half_pos hr))
  obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff.1 (hAc.uniformContinuousOn_of_continuous hKc) η hη
  refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), fun x' hx' y hy => ?_⟩
  by_cases hyL : y ∈ ball (0 : ℂ) L
  · have hxy : r ≤ ‖x - y‖ := by
      rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hy
      exact hy
    have hyL' : ‖y‖ < L := mem_ball_zero_iff.1 hyL
    have hx1 : ‖x' - x‖ < δ := hx'.trans_le (min_le_left _ _)
    have hx2 : ‖x' - x‖ < r / 2 := hx'.trans_le (min_le_right _ _)
    have hxy' : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    have h1 : x' - y ∈ closedBall (0 : ℂ) (‖x‖ + L + r) \ ball 0 (r / 2) := by
      have h5 : ‖x' - y‖ ≤ ‖x' - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h6 : ‖x - y‖ ≤ ‖x - x'‖ + ‖x' - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev x x'] at h6
      refine ⟨mem_closedBall_zero_iff.2 (by linarith), fun hb => ?_⟩
      rw [mem_ball_zero_iff] at hb
      linarith
    have h2 : x - y ∈ closedBall (0 : ℂ) (‖x‖ + L + r) \ ball 0 (r / 2) := by
      refine ⟨mem_closedBall_zero_iff.2 (by linarith), fun hb => ?_⟩
      rw [mem_ball_zero_iff] at hb
      linarith
    have hK : ‖fderiv ℝ cGreen (x' - y) - fderiv ℝ cGreen (x - y)‖ < η := by
      have h7 := hδK _ h1 _ h2 (by rw [dist_eq_norm, sub_sub_sub_cancel_right]; exact hx1)
      rwa [dist_eq_norm] at h7
    rw [indicator_of_mem hyL, Pi.one_apply, mul_one, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hM y) hK.le (norm_nonneg _) hM0
  · rw [hL y hyL, zero_smul, norm_zero, indicator_of_notMem hyL, mul_zero]

/-- `F(x) = ∫ ∇𝒢(x - y) σ(y) dy` is continuous (book lines 199-202): `|F(x') - F(x)|` is at most the integral over
the disk `𝔹(x, r)`, at most `3 ‖σ‖_∞ r` (`setIntegral_norm_smul_sub_ball_le`), plus the integral over its complement, at
most `‖σ‖_∞ η |𝔹(0, L)|` for `x'` close to `x` (`exists_norm_smul_sub_le_indicator`). -/
theorem continuous_integral_smul_fderiv_cGreen_sub (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : ℂ) L → σ y = 0) :
    Continuous fun x => ∫ y, σ y • fderiv ℝ cGreen (x - y) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hK := integrable_smul_fderiv_cGreen_sub hσ hM hL
  have hI : Integrable ((ball (0 : ℂ) L).indicator (1 : ℂ → ℝ)) :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  refine continuous_iff_continuousAt.2 fun x => Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨r, hr, hrε⟩ := exists_pos_mul_lt (half_pos hε) (3 * M)
  obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt (half_pos hε) (M * volume.real (ball (0 : ℂ) L))
  obtain ⟨δ, hδ, hδK⟩ := exists_norm_smul_sub_le_indicator hM hL x hr hη
  refine ⟨min δ r, lt_min hδ hr, fun {x'} hx' => ?_⟩
  rw [dist_eq_norm] at hx' ⊢
  have hgi : Integrable fun y => σ y • (fderiv ℝ cGreen (x' - y) - fderiv ℝ cGreen (x - y)) :=
    ((hK x').sub (hK x)).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply, smul_sub])
  have hdisk := setIntegral_norm_smul_sub_ball_le hM hr (hx'.trans_le (min_le_right _ _))
  have hrest : ∫ y in (ball x r)ᶜ, ‖σ y • (fderiv ℝ cGreen (x' - y) - fderiv ℝ cGreen (x - y))‖ ≤
      M * η * volume.real (ball (0 : ℂ) L) :=
    calc ∫ y in (ball x r)ᶜ, ‖σ y • (fderiv ℝ cGreen (x' - y) - fderiv ℝ cGreen (x - y))‖
        ≤ ∫ y in (ball x r)ᶜ, M * η * (ball (0 : ℂ) L).indicator 1 y :=
          setIntegral_mono_on hgi.norm.integrableOn (hI.const_mul _).integrableOn measurableSet_ball.compl
            fun y hy => hδK x' (hx'.trans_le (min_le_left _ _)) y hy
      _ ≤ ∫ y, M * η * (ball (0 : ℂ) L).indicator 1 y :=
          setIntegral_le_integral (hI.const_mul _) (Eventually.of_forall fun y =>
            mul_nonneg (mul_nonneg hM0 hη.le) (indicator_nonneg (fun _ _ => zero_le_one) _))
      _ = M * η * volume.real (ball (0 : ℂ) L) := by
          rw [integral_const_mul, integral_indicator_one measurableSet_ball]
  have hlt : 3 * M * r + M * η * volume.real (ball (0 : ℂ) L) < ε := by
    have : M * η * volume.real (ball (0 : ℂ) L) = M * volume.real (ball (0 : ℂ) L) * η := by ring
    linarith
  calc ‖(∫ y, σ y • fderiv ℝ cGreen (x' - y)) - ∫ y, σ y • fderiv ℝ cGreen (x - y)‖
      = ‖∫ y, σ y • (fderiv ℝ cGreen (x' - y) - fderiv ℝ cGreen (x - y))‖ := by
        rw [← integral_sub (hK x') (hK x)]
        simp only [smul_sub]
    _ ≤ ∫ y, ‖σ y • (fderiv ℝ cGreen (x' - y) - fderiv ℝ cGreen (x - y))‖ := norm_integral_le_integral_norm _
    _ = (∫ y in ball x r, ‖σ y • (fderiv ℝ cGreen (x' - y) - fderiv ℝ cGreen (x - y))‖) +
          ∫ y in (ball x r)ᶜ, ‖σ y • (fderiv ℝ cGreen (x' - y) - fderiv ℝ cGreen (x - y))‖ :=
        (integral_add_compl measurableSet_ball hgi.norm).symm
    _ ≤ 3 * M * r + M * η * volume.real (ball (0 : ℂ) L) := add_le_add hdisk hrest
    _ < ε := hlt

/-! ### Integrating along a segment, Fubini's theorem (book lines 202-207) -/

/-- FILL: a segment of `ℂ` is a null set (it lies in a line, a strict affine subspace). -/
theorem volume_segment (x y : ℂ) : volume (segment ℝ x y) = 0 := by
  have hne : affineSpan ℝ ({x, y} : Set ℂ) ≠ ⊤ := by
    intro htop
    have h1 := congrArg AffineSubspace.direction htop
    rw [direction_affineSpan, AffineSubspace.direction_top, vectorSpan_pair] at h1
    have h2 : Module.finrank ℝ (⊤ : Submodule ℝ ℂ) ≤ 1 := by
      rw [← h1]
      exact (finrank_span_le_card ({x -ᵥ y} : Set ℂ)).trans (by simp)
    rw [finrank_top, Complex.finrank_real_complex] at h2
    omega
  exact measure_mono_null ((affineSpan ℝ ({x, y} : Set ℂ)).convex.segment_subset
    (subset_affineSpan ℝ _ (mem_insert x {y})) (subset_affineSpan ℝ _ (mem_insert_of_mem x rfl)))
    (Measure.addHaar_affineSubspace volume _ hne)

/-- FILL, the fundamental theorem of calculus along the segment off the singularity: for `y ∉ [x, x + h]`,
`𝒢(x + h - y) - 𝒢(x - y) = ∫_0^1 ∇𝒢(x + th - y) h dt` (book lines 202, 207). -/
theorem cGreen_sub_eq_integral {x h y : ℂ} (hy : y ∉ segment ℝ x (x + h)) :
    cGreen (x + h - y) - cGreen (x - y) = ∫ t in (0 : ℝ)..1, fderiv ℝ cGreen (x + t • h - y) h := by
  have hne : ∀ t ∈ uIcc (0 : ℝ) 1, x + t • h - y ≠ 0 := by
    intro t ht h0
    apply hy
    rw [segment_eq_image', add_sub_cancel_left]
    exact ⟨t, by rwa [uIcc_of_le zero_le_one] at ht, sub_eq_zero.1 h0⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => cGreen (x + t • h - y)) (fderiv ℝ cGreen (x + t • h - y) h) t := by
    intro t ht
    have hin : HasDerivAt (fun t : ℝ => x + t • h - y) h t := by
      simpa using (((hasDerivAt_id t).smul_const h).const_add x).sub_const y
    exact (differentiableAt_cGreen (hne t ht)).hasFDerivAt.comp_hasDerivAt t hin
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ cGreen (x + t • h - y) h) (uIcc 0 1) := by
    intro t ht
    have h1 : ContinuousAt (fun s : ℝ => fderiv ℝ cGreen (x + s • h - y)) t :=
      ContinuousAt.comp (f := fun s : ℝ => x + s • h - y) (continuousAt_fderiv_cGreen (hne t ht))
        (by fun_prop : Continuous fun s : ℝ => x + s • h - y).continuousAt
    exact (h1.clm_apply continuousAt_const).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp

/-- Fubini's theorem applies (book lines 203-205): `(t, y) ↦ σ(y) ∇𝒢(x + th - y) h` is integrable on `[0, 1] × ℂ`,
since `∫ |σ(y)| |∇𝒢(x + th - y)| dy ≤ ‖σ‖_∞ (L + |x| + |h|)` for `t ∈ [0, 1]`
(`integral_norm_smul_fderiv_cGreen_sub_le`). -/
theorem integrable_segment_prod (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : ℂ) L → σ y = 0) (hL0 : 0 ≤ L) (x h : ℂ) :
    Integrable (Function.uncurry fun (t : ℝ) (y : ℂ) => σ y * fderiv ℝ cGreen (x + t • h - y) h)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (y : ℂ) =>
      σ y * fderiv ℝ cGreen (x + t • h - y) h) ((volume.restrict (uIoc (0 : ℝ) 1)).prod volume) :=
    ((hσ.comp measurable_snd).mul ((measurable_fderiv_cGreen_apply h).comp
      (by fun_prop : Continuous fun p : ℝ × ℂ => x + p.1 • h - p.2).measurable)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
  · exact ((integrable_smul_fderiv_cGreen_sub hσ hM hL (x + t • h)).apply_continuousLinearMap h).congr
      (Eventually.of_forall fun y => by simp)
  · haveI : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) := by
      rw [uIoc_of_le zero_le_one]
      infer_instance
    refine Integrable.of_bound hmeas.norm.integral_prod_right' (M * (L + ‖x‖ + ‖h‖) * ‖h‖) ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    simp only [Function.uncurry_apply_pair]
    have hz : ‖x + t • h‖ ≤ ‖x‖ + ‖h‖ := by
      calc ‖x + t • h‖ ≤ ‖x‖ + ‖t • h‖ := norm_add_le _ _
        _ = ‖x‖ + t * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        _ ≤ ‖x‖ + 1 * ‖h‖ := by gcongr; exact ht.2
        _ = ‖x‖ + ‖h‖ := by ring
    have hint := integrable_smul_fderiv_cGreen_sub hσ hM hL (x + t • h)
    have hle : ∫ y, ‖σ y * fderiv ℝ cGreen (x + t • h - y) h‖ ≤
        (∫ y, ‖σ y • fderiv ℝ cGreen (x + t • h - y)‖) * ‖h‖ := by
      rw [← integral_mul_const]
      refine integral_mono (hint.apply_continuousLinearMap h).norm (hint.norm.mul_const _) fun y => ?_
      simpa [_root_.smul_apply] using
        (σ y • fderiv ℝ cGreen (x + t • h - y)).le_opNorm h
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    calc ∫ y, ‖σ y * fderiv ℝ cGreen (x + t • h - y) h‖
        ≤ (∫ y, ‖σ y • fderiv ℝ cGreen (x + t • h - y)‖) * ‖h‖ := hle
      _ ≤ (M * (L + ‖x + t • h‖)) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (integral_norm_smul_fderiv_cGreen_sub_le hσ hM hL hL0 _) (norm_nonneg _)
      _ ≤ M * (L + ‖x‖ + ‖h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM0) (norm_nonneg _)

/-- The first equality of book line 207, `𝒢σ(x + h) - 𝒢σ(x) = ∫_0^1 h · F(x + th) dt` (book lines 202-207): the
fundamental theorem of calculus along the segment for `y` off it (`cGreen_sub_eq_integral`, a null set of `y` is left
out, `volume_segment`), then Fubini's theorem (`integrable_segment_prod`). -/
theorem cPotential_add_sub_eq_integral (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : ℂ) L → σ y = 0) (hL0 : 0 ≤ L) (x h : ℂ) :
    cPotential σ (x + h) - cPotential σ x =
      ∫ t in (0 : ℝ)..1, (∫ y, σ y • fderiv ℝ cGreen (x + t • h - y)) h := by
  have hG : ∀ z, Integrable (fun y => cGreen (z - y) * σ y) := fun z =>
    (integrable_smul_comp_sub integrableOn_ball_cGreen measurable_cGreen.aestronglyMeasurable hσ hM hL z).congr
      (Eventually.of_forall fun y => by simp only [smul_eq_mul, mul_comm])
  have hnull : ∀ᵐ y : ℂ, y ∉ segment ℝ x (x + h) :=
    measure_eq_zero_iff_ae_notMem.1 (volume_segment x (x + h))
  calc cPotential σ (x + h) - cPotential σ x
      = ∫ y, (cGreen (x + h - y) - cGreen (x - y)) * σ y := by
        rw [cPotential_apply, cPotential_apply, ← integral_sub (hG _) (hG _)]
        simp only [sub_mul]
    _ = ∫ y, ∫ t in (0 : ℝ)..1, σ y * fderiv ℝ cGreen (x + t • h - y) h := by
        refine integral_congr_ae (hnull.mono fun y hy => ?_)
        dsimp only
        rw [cGreen_sub_eq_integral hy, intervalIntegral.integral_const_mul]
        exact mul_comm _ _
    _ = ∫ t in (0 : ℝ)..1, ∫ y, σ y * fderiv ℝ cGreen (x + t • h - y) h :=
        (intervalIntegral_integral_swap (integrable_segment_prod hσ hM hL hL0 x h)).symm
    _ = ∫ t in (0 : ℝ)..1, (∫ y, σ y • fderiv ℝ cGreen (x + t • h - y)) h := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [ContinuousLinearMap.integral_apply (integrable_smul_fderiv_cGreen_sub hσ hM hL (x + t • h))]
        simp

/-! ### `F` is the continuous gradient of `𝒢σ` (book lines 207-212) -/

/-- Book lines 207-212: `𝒢σ(x + h) - 𝒢σ(x) = ∫_0^1 h · F(x + th) dt = h · F(x) + o(|h|)`, the last equality by the
continuity of `F` (`continuous_integral_smul_fderiv_cGreen_sub`); so `F(x)` is the derivative of `𝒢σ` at `x`. -/
theorem hasFDerivAt_cPotential_of_ball (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : ℂ) L → σ y = 0) (hL0 : 0 ≤ L) (x : ℂ) :
    HasFDerivAt (cPotential σ) (∫ y, σ y • fderiv ℝ cGreen (x - y)) x := by
  have hF := continuous_integral_smul_fderiv_cGreen_sub hσ hM hL
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.1 hF.continuousAt c hc
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  have hcont : Continuous fun t : ℝ => (∫ y, σ y • fderiv ℝ cGreen (x + t • h - y)) h :=
    (hF.comp (by fun_prop : Continuous fun t : ℝ => x + t • h)).clm_apply continuous_const
  have heq : cPotential σ (x + h) - cPotential σ x - (∫ y, σ y • fderiv ℝ cGreen (x - y)) h =
      ∫ t in (0 : ℝ)..1,
        ((∫ y, σ y • fderiv ℝ cGreen (x + t • h - y)) - ∫ y, σ y • fderiv ℝ cGreen (x - y)) h := by
    rw [cPotential_add_sub_eq_integral hσ hM hL hL0 x h]
    simp only [_root_.sub_apply]
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp
  rw [heq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c * ‖h‖) fun t ht => ?_).trans
    (by simp)
  rw [uIoc_of_le zero_le_one] at ht
  have hdist : dist (x + t • h) x < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < δ := by rw [one_mul]; exact hh
  have hlt := hδF hdist
  rw [dist_eq_norm] at hlt
  calc ‖((∫ y, σ y • fderiv ℝ cGreen (x + t • h - y)) - ∫ y, σ y • fderiv ℝ cGreen (x - y)) h‖
      ≤ ‖(∫ y, σ y • fderiv ℝ cGreen (x + t • h - y)) - ∫ y, σ y • fderiv ℝ cGreen (x - y)‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)

/-- A function with bounded support vanishes outside some disk `𝔹(0, L)`, `L > 0` (book lines 188-189,
"bounded support"). -/
theorem exists_pos_notMem_ball_eq_zero (hs : Bornology.IsBounded (Function.support σ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ y, y ∉ ball (0 : ℂ) L → σ y = 0 := by
  obtain ⟨L, hL0, hL⟩ := hs.subset_ball_lt 0 0
  exact ⟨L, hL0, fun y hy => Function.notMem_support.1 fun h => hy (hL h)⟩

/-- `F(x) = ∫ ∇𝒢(x - y) σ(y) dy` exists for `σ` bounded, measurable, with bounded support (book lines 191, 198). -/
theorem integrable_smul_fderiv_cGreen_sub_of_isBounded (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hs : Bornology.IsBounded (Function.support σ)) (x : ℂ) :
    Integrable (fun y => σ y • fderiv ℝ cGreen (x - y)) := by
  obtain ⟨L, -, hL⟩ := exists_pos_notMem_ball_eq_zero hs
  exact integrable_smul_fderiv_cGreen_sub hσ hM hL x

/-- `F(x)` is the derivative of `𝒢σ` at `x`, for `σ` bounded, measurable, with bounded support (book lines 191,
211-212). -/
theorem hasFDerivAt_cPotential (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hs : Bornology.IsBounded (Function.support σ)) (x : ℂ) :
    HasFDerivAt (cPotential σ) (∫ y, σ y • fderiv ℝ cGreen (x - y)) x := by
  obtain ⟨L, hL0, hL⟩ := exists_pos_notMem_ball_eq_zero hs
  exact hasFDerivAt_cPotential_of_ball hσ hM hL hL0.le x

/-- The formula of book line 191, `∇𝒢σ(x) = ∫ ∇𝒢(x - y) σ(y) dy`. -/
theorem fderiv_cPotential (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hs : Bornology.IsBounded (Function.support σ)) (x : ℂ) :
    fderiv ℝ (cPotential σ) x = ∫ y, σ y • fderiv ℝ cGreen (x - y) :=
  (hasFDerivAt_cPotential hσ hM hs x).fderiv

/-- Book lines 189 and 211-212: `𝒢σ` is continuously differentiable, its derivative `F` being continuous
(`continuous_integral_smul_fderiv_cGreen_sub`). -/
theorem contDiff_cPotential (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hs : Bornology.IsBounded (Function.support σ)) : ContDiff ℝ 1 (cPotential σ) := by
  obtain ⟨L, -, hL⟩ := exists_pos_notMem_ball_eq_zero hs
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_cPotential hσ hM hs x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (cPotential σ) = fun x => ∫ y, σ y • fderiv ℝ cGreen (x - y) from
    funext (fderiv_cPotential hσ hM hs)]
  exact continuous_integral_smul_fderiv_cGreen_sub hσ hM hL

end LaplacianGrowth.MultipleSources.PotentialC1
