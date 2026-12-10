import LaplacianGrowth.Continuum.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Local integrability of the Green function `𝒢` of `ℝ^d` and local boundedness of the potentials `𝒢σ`
(`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

The book's proof of `l.superharmonicpotential` (lines 1102-1112) opens with: "Choose `L > 0` so that `σ` vanishes outside
`𝔹(0, L)`" (line 1103); "For every `M > 0` and `|z| ≤ M`, since `𝒢` is locally integrable we have
`∫ |σ(y) 𝒢(z - y)| dy ≤ ‖σ‖_∞ ∫_{𝔹(0, L+M)} |𝒢(w)| dw < ∞`" (lines 1104-1110); "Thus `𝒢σ` is locally bounded, and
Fubini's theorem applies to the integrals below" (lines 1111-1112). The book gives no proof that `𝒢` is locally integrable
(FILL), and does not write out the change of variables `w = z - y` in the displayed inequality (FILL).

Map of the Lean names to the book (here `M` is the bound of `σ`, the book's `‖σ‖_∞`, and `R` is the book's `M`, the bound
of `|z|`; `d ≥ 2` throughout):

* Line 1104, "`𝒢` is locally integrable" (FILL, no proof in the book): `integrableOn_ball_contGreen` (`𝒢` is integrable on
  every ball `𝔹(0, ρ)`) and `locallyIntegrable_contGreen`. For `d ≥ 3`, `|𝒢(x)| = a_d |x|^{-(d-2)}` and `d - 2 < d`; for
  `d = 2`, `|𝒢(x)| = (1/2π) |log |x||` and `|log t| ≤ 2 max(1, ρ) t^{-1/2}` for `0 < t < ρ` (`abs_log_le`, from
  `Real.log_le_rpow_div`). Both cases are Mathlib's `integrableOn_ball_of_norm_le_rpow` (integrability of `|x|^{-α}`
  near `0` for `α < d`, through polar coordinates, `integral_fun_norm_addHaar`).
* Lines 1104-1110, the displayed inequality (`σ` vanishes off `𝔹(0, L)`, `|σ| ≤ M`, `‖z‖ ≤ R`):
  `integral_abs_mul_contGreen_sub_le` gives `∫ |σ(y) 𝒢(z - y)| dy ≤ M ∫_{𝔹(0, L + ‖z‖)} |𝒢(w)| dw`, and
  `integral_abs_mul_contGreen_sub_le_of_norm_le` the same with `L + R` for `‖z‖ ≤ R`, the book's `𝔹(0, L + M)`. The finiteness
  of the integral is `integrable_mul_contGreen_sub`. FILL: the change of variables `w = z - y`
  (`integral_sub_left_eq_self`, `Integrable.comp_sub_left`) and the inclusion `z - 𝔹(0, L) ⊂ 𝔹(0, L + ‖z‖)`.
* Line 1111, "`𝒢σ` is locally bounded": `abs_contPotential_le` (the pointwise bound), `abs_contPotential_le_of_norm_le`
  (uniform for `‖z‖ ≤ R`), `isBounded_image_contPotential` (bounded on every bounded set) and
  `exists_isBounded_image_contPotential` (every point has a neighbourhood on which `𝒢σ` is bounded).
* Lines 1111-1112, "Fubini's theorem applies to the integrals below": `convolutionExistsAt_contPotential`,
  `convolutionExists_contPotential`, the form `ConvolutionExistsAt σ 𝒢 z` that Mathlib's convolution lemmas take.
* Line 1103, "Choose `L > 0` so that `σ` vanishes outside `𝔹(0, L)`": `exists_notMem_ball_eq_zero` for `σ` with compact
  support (FILL: the support is bounded), and the corollaries `*_of_hasCompactSupport`.

The statements use `σ` measurable with `|σ y| ≤ M` for all `y` and `σ y = 0` for `y ∉ 𝔹(0, L)`.
-/

open MeasureTheory Metric Set Filter

namespace LaplacianGrowth.Continuum.GreenIntegrable

variable {d : ℕ}

/-! ### The Green function `𝒢` of `ℝ^d` is locally integrable (book line 1104) -/

/-- The elementary bound behind the `d = 2` case of the local integrability of `𝒢` (book line 1104, FILL):
`|log t| ≤ 2 max(1, ρ) t^{-1/2}` for `0 ≤ t < ρ` (both sides vanish at `t = 0`). For `t < 1`, `|log t| = log t⁻¹ ≤ 2 (t⁻¹)^{1/2}`;
for `t ≥ 1`, `|log t| = log t ≤ 2 t^{1/2} = 2 t · t^{-1/2}` and `t < ρ`; both from `Real.log_le_rpow_div`. -/
theorem abs_log_le (ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) (htρ : t < ρ) :
    |Real.log t| ≤ 2 * max 1 ρ * t ^ (-(1 / 2 : ℝ)) := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  have hpow : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos htpos _
  have hmax : 1 ≤ max 1 ρ := le_max_left _ _
  rcases lt_or_ge t 1 with h1 | h1
  · have hlog : |Real.log t| = Real.log t⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos ht h1.le), Real.log_inv]
    rw [hlog]
    calc Real.log t⁻¹ ≤ t ^ (-(1 / 2 : ℝ)) / (1 / 2) := by
          have : t⁻¹ ^ (1 / 2 : ℝ) = t ^ (-(1 / 2 : ℝ)) := by
            rw [Real.inv_rpow ht, Real.rpow_neg ht]
          rw [← this]
          exact Real.log_le_rpow_div (inv_nonneg.2 ht) (by norm_num)
      _ = 2 * t ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ 2 * max 1 ρ * t ^ (-(1 / 2 : ℝ)) := by nlinarith
  · have hlog : |Real.log t| = Real.log t := abs_of_nonneg (Real.log_nonneg h1)
    have hb := Real.log_le_rpow_div ht (show (0 : ℝ) < 1 / 2 by norm_num)
    have hsplit : t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => rw [show (1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) by norm_num, Real.rpow_add htpos, Real.rpow_one]
    have htmax : t ≤ max 1 ρ := (htρ.le).trans (le_max_right _ _)
    rw [hlog]
    calc Real.log t ≤ t ^ (1 / 2 : ℝ) / (1 / 2) := hb
      _ = 2 * (t * t ^ (-(1 / 2 : ℝ))) := by rw [hsplit]; ring
      _ ≤ 2 * max 1 ρ * t ^ (-(1 / 2 : ℝ)) := by nlinarith

/-- `𝒢` is integrable on every ball `𝔹(0, ρ)` of `ℝ^d`, `d ≥ 2` (book line 1104, "`𝒢` is locally integrable", FILL).
For `d ≥ 3` use `|𝒢(x)| = a_d |x|^{-(d-2)}` with `d - 2 < d`; for `d = 2` use `|𝒢(x)| = (1/2π) |log |x||` and `abs_log_le`
with exponent `1/2 < 2`; in both cases Mathlib's `integrableOn_ball_of_norm_le_rpow`.
The same fact is proved again, by polar coordinates, as `NewtonShell.integrableOn_contGreen_ball` (`Continuum/NewtonShell.lean`). -/
theorem integrableOn_ball_contGreen (hd : 2 ≤ d) (ρ : ℝ) : IntegrableOn (contGreen d) (ball 0 ρ) := by
  have hfin : Module.finrank ℝ (EucSpace d) = d := by simp
  have hmeas : AEStronglyMeasurable (contGreen d) volume := (measurable_contGreen d).aestronglyMeasurable
  by_cases h : d = 2
  · subst h
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (by rw [hfin]; omega)
      (C := (1 / (2 * Real.pi)) * (2 * max 1 ρ)) (α := 1 / 2) (by rw [hfin]; norm_num)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_) hmeas
    have hx' : ‖x‖ < ρ := by simpa using hx
    have hb := abs_log_le ρ (norm_nonneg x) hx'
    have hpi : 0 < 1 / (2 * Real.pi) := by positivity
    simp only [contGreen, if_true, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos hpi]
    calc 1 / (2 * Real.pi) * |Real.log ‖x‖|
        ≤ 1 / (2 * Real.pi) * (2 * max 1 ρ * ‖x‖ ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hb hpi.le
      _ = 1 / (2 * Real.pi) * (2 * max 1 ρ) * ‖x‖ ^ (-(1 / 2 : ℝ)) := by ring
  · refine integrableOn_ball_of_norm_le_rpow (μ := volume) (by rw [hfin]; omega)
      (C := |greenConstAd d|) (α := (d : ℝ) - 2) (by rw [hfin]; linarith)
      (ae_restrict_of_forall_mem measurableSet_ball fun x _ => ?_) hmeas
    have hexp : (2 - (d : ℝ)) = -((d : ℝ) - 2) := by ring
    simp only [contGreen, h, if_false, norm_mul, Real.norm_eq_abs, hexp]
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]

/-- `𝒢` is locally integrable on `ℝ^d`, `d ≥ 2` (book line 1104, FILL): a compact set lies in some ball `𝔹(0, ρ)`
(`integrableOn_ball_contGreen`). -/
theorem locallyIntegrable_contGreen (hd : 2 ≤ d) : LocallyIntegrable (contGreen d) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_ball (0 : EucSpace d)
  exact (integrableOn_ball_contGreen hd ρ).mono_set hρ

/-! ### The integral `∫ |σ(y) 𝒢(z - y)| dy` (book lines 1104-1110) -/

section Sigma

variable {σ : EucSpace d → ℝ} {M L : ℝ}

/-- The integrand `σ(y) 𝒢(z - y)` is dominated by `M` times `|𝒢|` restricted to `𝔹(0, L + ‖z‖)` and shifted:
`|σ(y) 𝒢(z - y)| ≤ M · 1_{𝔹(0, L+‖z‖)}(z - y) |𝒢(z - y)|` (book lines 1104-1108; FILL: for `y ∈ 𝔹(0, L)` one has
`z - y ∈ 𝔹(0, L + ‖z‖)`, and for `y ∉ 𝔹(0, L)` the left side is `0`). -/
theorem abs_mul_contGreen_sub_le (hM : ∀ y, |σ y| ≤ M) (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0)
    (z y : EucSpace d) :
    |σ y * contGreen d (z - y)|
      ≤ M * (ball (0 : EucSpace d) (L + ‖z‖)).indicator (fun w => |contGreen d w|) (z - y) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y)
  by_cases hy : y ∈ ball (0 : EucSpace d) L
  · have hzy : z - y ∈ ball (0 : EucSpace d) (L + ‖z‖) := by
      rw [mem_ball_zero_iff] at hy ⊢
      calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le _ _
        _ < L + ‖z‖ := by linarith
    rw [indicator_of_mem hzy, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
  · rw [hL y hy]
    simp only [zero_mul, abs_zero]
    exact mul_nonneg hM0 (indicator_nonneg (fun w _ => abs_nonneg _) _)

/-- The integrand `y ↦ σ(y) 𝒢(z - y)` of the potential `𝒢σ(z)` is integrable, for `σ` measurable, bounded by `M`, vanishing off
`𝔹(0, L)`, at every point `z` (book lines 1104-1110, "`< ∞`"). The domination is `abs_mul_contGreen_sub_le`; the dominating
function `y ↦ M · 1_{𝔹(0, L+‖z‖)}(z - y) |𝒢(z - y)|` is integrable by `integrableOn_ball_contGreen` and the change of
variables `w = z - y` (`Integrable.comp_sub_left`). -/
theorem integrable_mul_contGreen_sub (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) (z : EucSpace d) :
    Integrable (fun y => σ y * contGreen d (z - y)) := by
  have hg : Integrable ((ball (0 : EucSpace d) (L + ‖z‖)).indicator (fun w => |contGreen d w|)) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (integrableOn_ball_contGreen hd _).abs
  have hmeas : AEStronglyMeasurable (fun y => σ y * contGreen d (z - y)) volume :=
    (hσ.mul ((measurable_contGreen d).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  refine ((hg.comp_sub_left z).const_mul M).mono' hmeas (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  exact abs_mul_contGreen_sub_le hM hL z y

/-- The book's displayed inequality (lines 1104-1110) with the exact radius: for every `z`,
`∫ |σ(y) 𝒢(z - y)| dy ≤ M ∫_{𝔹(0, L + ‖z‖)} |𝒢(w)| dw`, `σ` measurable, `|σ| ≤ M`, `σ = 0` off `𝔹(0, L)`. -/
theorem integral_abs_mul_contGreen_sub_le (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) (z : EucSpace d) :
    ∫ y, |σ y * contGreen d (z - y)| ≤ M * ∫ w in ball (0 : EucSpace d) (L + ‖z‖), |contGreen d w| := by
  have hg : Integrable ((ball (0 : EucSpace d) (L + ‖z‖)).indicator (fun w => |contGreen d w|)) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (integrableOn_ball_contGreen hd _).abs
  calc ∫ y, |σ y * contGreen d (z - y)|
      ≤ ∫ y, M * (ball (0 : EucSpace d) (L + ‖z‖)).indicator (fun w => |contGreen d w|) (z - y) :=
        integral_mono (integrable_mul_contGreen_sub hd hσ hM hL z).abs ((hg.comp_sub_left z).const_mul M)
          fun y => abs_mul_contGreen_sub_le hM hL z y
    _ = M * ∫ w, (ball (0 : EucSpace d) (L + ‖z‖)).indicator (fun w => |contGreen d w|) w := by
        rw [integral_const_mul, integral_sub_left_eq_self
          ((ball (0 : EucSpace d) (L + ‖z‖)).indicator fun w => |contGreen d w|) volume z]
    _ = M * ∫ w in ball (0 : EucSpace d) (L + ‖z‖), |contGreen d w| := by
        rw [integral_indicator measurableSet_ball]

/-- The book's displayed inequality (lines 1104-1110) in its printed form: for `‖z‖ ≤ R` (the book's `|z| ≤ M`),
`∫ |σ(y) 𝒢(z - y)| dy ≤ M ∫_{𝔹(0, L + R)} |𝒢(w)| dw`. FILL: monotonicity of the integral of `|𝒢|` in the radius. -/
theorem integral_abs_mul_contGreen_sub_le_of_norm_le (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) {R : ℝ} {z : EucSpace d} (hz : ‖z‖ ≤ R) :
    ∫ y, |σ y * contGreen d (z - y)| ≤ M * ∫ w in ball (0 : EucSpace d) (L + R), |contGreen d w| := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine (integral_abs_mul_contGreen_sub_le hd hσ hM hL z).trans (mul_le_mul_of_nonneg_left ?_ hM0)
  exact setIntegral_mono_set (integrableOn_ball_contGreen hd _).abs
    (Eventually.of_forall fun w => abs_nonneg _)
    (ball_subset_ball (by linarith) : ball (0 : EucSpace d) (L + ‖z‖) ⊆ ball 0 (L + R)).eventuallyLE

/-! ### The potential `𝒢σ` is locally bounded (book line 1111) and Mathlib's convolution exists -/

/-- `ConvolutionExistsAt σ 𝒢 z`: the convolution `(σ ⋆ 𝒢)(z) = ∫ σ(y) 𝒢(z - y) dy` of Mathlib exists at every point `z`
(book lines 1111-1112, the form needed to apply Fubini's theorem). -/
theorem convolutionExistsAt_contPotential (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) (z : EucSpace d) :
    ConvolutionExistsAt σ (contGreen d) z (ContinuousLinearMap.mul ℝ ℝ) volume :=
  integrable_mul_contGreen_sub hd hσ hM hL z

/-- `ConvolutionExists σ 𝒢`: the convolution exists at every point (book lines 1111-1112). -/
theorem convolutionExists_contPotential (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) :
    ConvolutionExists σ (contGreen d) (ContinuousLinearMap.mul ℝ ℝ) volume :=
  fun z => convolutionExistsAt_contPotential hd hσ hM hL z

/-- The pointwise bound for the potential: `|𝒢σ(z)| ≤ M ∫_{𝔹(0, L + ‖z‖)} |𝒢(w)| dw` (book lines 1104-1111). -/
theorem abs_contPotential_le (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) (z : EucSpace d) :
    |contPotential d σ z| ≤ M * ∫ w in ball (0 : EucSpace d) (L + ‖z‖), |contGreen d w| := by
  rw [contPotential_apply]
  calc |∫ y, contGreen d (z - y) * σ y| ≤ ∫ y, |contGreen d (z - y) * σ y| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => contGreen d (z - y) * σ y)
    _ = ∫ y, |σ y * contGreen d (z - y)| := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [mul_comm]
    _ ≤ _ := integral_abs_mul_contGreen_sub_le hd hσ hM hL z

/-- The uniform bound for the potential on `‖z‖ ≤ R`: `|𝒢σ(z)| ≤ M ∫_{𝔹(0, L + R)} |𝒢(w)| dw` (book lines 1104-1111,
"`𝒢σ` is locally bounded"). -/
theorem abs_contPotential_le_of_norm_le (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) {R : ℝ} {z : EucSpace d} (hz : ‖z‖ ≤ R) :
    |contPotential d σ z| ≤ M * ∫ w in ball (0 : EucSpace d) (L + R), |contGreen d w| := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine (abs_contPotential_le hd hσ hM hL z).trans (mul_le_mul_of_nonneg_left ?_ hM0)
  exact setIntegral_mono_set (integrableOn_ball_contGreen hd _).abs
    (Eventually.of_forall fun w => abs_nonneg _)
    (ball_subset_ball (by linarith) : ball (0 : EucSpace d) (L + ‖z‖) ⊆ ball 0 (L + R)).eventuallyLE

/-- `𝒢σ` is bounded on every bounded set (book line 1111, "`𝒢σ` is locally bounded"). -/
theorem isBounded_image_contPotential (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) {s : Set (EucSpace d)} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (contPotential d σ '' s) := by
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M * ∫ w in ball (0 : EucSpace d) (L + R), |contGreen d w|, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [Real.norm_eq_abs]
  exact abs_contPotential_le_of_norm_le hd hσ hM hL (hR z hz)

/-- Every point has a neighbourhood on which `𝒢σ` is bounded (book line 1111, "`𝒢σ` is locally bounded"). -/
theorem exists_isBounded_image_contPotential (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) (z : EucSpace d) :
    ∃ U ∈ nhds z, Bornology.IsBounded (contPotential d σ '' U) :=
  ⟨ball z 1, ball_mem_nhds z one_pos, isBounded_image_contPotential hd hσ hM hL isBounded_ball⟩

end Sigma

/-! ### Compactly supported `σ` (book line 1103, "Choose `L > 0` so that `σ` vanishes outside `𝔹(0, L)`") -/

/-- A function with compact support vanishes outside some ball `𝔹(0, L)` (book line 1103; FILL: the support is bounded). -/
theorem exists_notMem_ball_eq_zero {σ : EucSpace d → ℝ} (hσ : HasCompactSupport σ) :
    ∃ L : ℝ, ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0 := by
  obtain ⟨L, hL⟩ := hσ.isCompact.isBounded.subset_ball (0 : EucSpace d)
  exact ⟨L, fun y hy => image_eq_zero_of_notMem_tsupport fun hmem => hy (hL hmem)⟩

section CompactSupport

variable {σ : EucSpace d → ℝ} {M : ℝ}

/-- For `σ` measurable, bounded by `M` and of compact support, `y ↦ σ(y) 𝒢(z - y)` is integrable at every `z`
(book lines 1103-1110, with `L` chosen by `exists_notMem_ball_eq_zero`). -/
theorem integrable_mul_contGreen_sub_of_hasCompactSupport (hd : 2 ≤ d) (hσ : Measurable σ)
    (hM : ∀ y, |σ y| ≤ M) (hc : HasCompactSupport σ) (z : EucSpace d) :
    Integrable (fun y => σ y * contGreen d (z - y)) := by
  obtain ⟨L, hL⟩ := exists_notMem_ball_eq_zero hc
  exact integrable_mul_contGreen_sub hd hσ hM hL z

/-- For `σ` measurable, bounded and of compact support, Mathlib's convolution `σ ⋆ 𝒢` exists at every point
(book lines 1103-1112). -/
theorem convolutionExists_contPotential_of_hasCompactSupport (hd : 2 ≤ d) (hσ : Measurable σ)
    (hM : ∀ y, |σ y| ≤ M) (hc : HasCompactSupport σ) :
    ConvolutionExists σ (contGreen d) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  obtain ⟨L, hL⟩ := exists_notMem_ball_eq_zero hc
  exact convolutionExists_contPotential hd hσ hM hL

/-- For `σ` measurable, bounded and of compact support, `𝒢σ` is bounded on every bounded set
(book lines 1103-1111). -/
theorem isBounded_image_contPotential_of_hasCompactSupport (hd : 2 ≤ d) (hσ : Measurable σ)
    (hM : ∀ y, |σ y| ≤ M) (hc : HasCompactSupport σ) {s : Set (EucSpace d)} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (contPotential d σ '' s) := by
  obtain ⟨L, hL⟩ := exists_notMem_ball_eq_zero hc
  exact isBounded_image_contPotential hd hσ hM hL hs

end CompactSupport

end LaplacianGrowth.Continuum.GreenIntegrable
