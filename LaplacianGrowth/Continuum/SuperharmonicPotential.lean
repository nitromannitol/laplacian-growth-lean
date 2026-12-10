import LaplacianGrowth.Continuum.NewtonShell
import LaplacianGrowth.Continuum.GreenIntegrable

/-!
# Potentials of bounded compactly supported densities (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Lemma `l.superharmonicpotential` (statement lines 1092-1100, proof lines 1102-1129): for `d ≥ 2` and `σ` bounded,
measurable, with compact support, (a) `𝒢σ` is superharmonic in every open set `Ω` on which `σ ≥ 0`, and (b) `𝒢σ` is
harmonic off the closed support of `σ`. The potential `𝒢σ` is the library's `contPotential d σ` (`eq:thepotential`,
lines 966-968). The proof is the book's, in the book's order. Map of the Lean names to the book (FILL = a step the book
leaves to the reader):

* Line 1103, "Choose `L > 0` so that `σ` vanishes outside `𝔹(0, L)`": `GreenIntegrable.exists_notMem_ball_eq_zero`.
* Lines 1104-1110, the bound `∫ |σ(y) 𝒢(z - y)| dy ≤ ‖σ‖_∞ ∫_{𝔹(0, L+M)} |𝒢(w)| dw < ∞` for `|z| ≤ M`:
  `GreenIntegrable.integrable_mul_contGreen_sub` and `GreenIntegrable.integral_abs_mul_contGreen_sub_le_of_norm_le`.
* Lines 1111-1112, "Thus `𝒢σ` is locally bounded, and Fubini's theorem applies to the integrals below":
  `integrable_prod_mul_contGreen_sub` (`(z, y) ↦ σ(y) 𝒢(z - y)` is integrable on `𝔹(x, r) × ℝ^d`: the bound of lines
  1104-1110 is uniform in `z ∈ 𝔹(x, r)`), and `integrableOn_contPotential_ball` (FILL: `𝒢σ ∈ L¹(𝔹(x, r))`, the condition
  `u ∈ L¹(W)` of `d.superharmonic`, line 157, and `u ∈ L¹(U)` of `d.harmonic`, line 39).
* Lines 1114-1120, "by Fubini's theorem `𝒢σ(x) - Avg_r(𝒢σ)(x) = ∫ σ(y) (𝒢(x - y) - ⨍_{𝔹(x, r)} 𝒢(z - y) dz) dy`":
  `contPotential_sub_ballAvg` (`integral_integral_swap`; the potential written as `∫ σ(y) 𝒢(z - y) dy`,
  `contPotential_eq_integral`).
* Lines 1121-1123, "By Newton's shell theorem and `eq:mixtureofspheres`, the term in parentheses vanishes when
  `|x - y| ≥ r`": `ballAvg_contGreen_sub_eq` (`NewtonShell.sphereAvg_contGreen_sub` for each radius `s < r ≤ |x - y|`,
  and `eq:mixtureofspheres`, lines 327-333, in the form `ballAvg_eq_of_sphereAvg_eq_of_integrableOn`; FILL: the
  library's mixture of spheres for integrable functions is a comparison,
  `NewtonShell.ballAvg_le_of_sphereAvg_le_of_integrableOn`, applied to `u` and `-u`). "and it is nonnegative since
  `𝒢(w)` is decreasing in `|w|`": `ballAvg_contGreen_sub_le` (the ball average of `c.greensuperharmonic`, lines
  1037-1041: `NewtonShell.sphereAvg_contGreen_sub_le` and `NewtonShell.ballAvg_le_of_sphereAvg_le_of_integrableOn`), for
  `y ≠ x`.
* Lines 1124-1125, "Since `σ ≥ 0` on `𝔹(x, r)`, the integral is nonnegative. Hence `𝒢σ` obeys the mean value inequality
  on `Ω`": `ballAvg_contPotential_le` (FILL: the point `y = x`, where the book's bracket is `+∞` and the library's value
  `𝒢(0) = 0` is used, is a Lebesgue null set).
* Line 1125, "This shows part (a)": `isSuperharmonicOn_contPotential` (the neighbourhood `W` of `d.superharmonic` is a
  ball about the point inside `Ω`).
* Lines 1127-1128, "(b) Apply (a) to `σ` and to `-σ`, both of which vanish off the closed support of `σ`":
  `isMVHarmonicOn_contPotential`, with `contPotential_neg` (FILL: `𝒢(-σ) = -𝒢σ`) and line 162 ("if `u` is both
  superharmonic and subharmonic, then `u` ... is harmonic"): the two mean value inequalities give the mean value
  property.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.SuperharmonicPotential

variable {d : ℕ} {σ : EucSpace d → ℝ} {M L : ℝ}

/-- The potential `𝒢σ(z) = ∫ σ(y) 𝒢(z - y) dy` (`eq:thepotential`, lines 966-968, with the factors in the order of
line 1106): Mathlib's convolution `σ ⋆ 𝒢` for the product of reals. -/
theorem contPotential_eq_integral (σ : EucSpace d → ℝ) (z : EucSpace d) :
    contPotential d σ z = ∫ y, σ y * contGreen d (z - y) := by
  simp only [contPotential, convolution_def, ContinuousLinearMap.mul_apply']

/-- Lines 1111-1112, "Fubini's theorem applies to the integrals below": for `σ` measurable, `|σ| ≤ M`, `σ = 0` off
`𝔹(0, L)`, the function `(z, y) ↦ σ(y) 𝒢(z - y)` is integrable on `𝔹(x, r) × ℝ^d`. For each `z` it is integrable in `y`
(lines 1104-1110, `GreenIntegrable.integrable_mul_contGreen_sub`), and for `z ∈ 𝔹(x, r)`, `|z| ≤ |x| + r`, so
`∫ |σ(y) 𝒢(z - y)| dy ≤ M ∫_{𝔹(0, L + |x| + r)} |𝒢|` (the displayed bound of lines 1105-1110,
`GreenIntegrable.integral_abs_mul_contGreen_sub_le_of_norm_le`) is bounded on the ball, which has finite measure. -/
theorem integrable_prod_mul_contGreen_sub (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) (x : EucSpace d) (r : ℝ) :
    Integrable (fun p : EucSpace d × EucSpace d => σ p.2 * contGreen d (p.1 - p.2))
      ((volume.restrict (ball x r)).prod volume) := by
  have hmeas : Measurable (fun p : EucSpace d × EucSpace d => σ p.2 * contGreen d (p.1 - p.2)) :=
    (hσ.comp measurable_snd).mul
      ((GreenIntegrable.measurable_contGreen d).comp (measurable_fst.sub measurable_snd))
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨Eventually.of_forall fun z => ?_, ?_⟩
  · exact GreenIntegrable.integrable_mul_contGreen_sub hd hσ hM hL z
  · refine IntegrableOn.of_bound measure_ball_lt_top hmeas.norm.aestronglyMeasurable.integral_prod_right'
      (M * ∫ w in ball (0 : EucSpace d) (L + (‖x‖ + r)), |contGreen d w|) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz' : ‖z‖ ≤ ‖x‖ + r := by
      rw [mem_ball, dist_eq_norm] at hz
      calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + r := by linarith
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    simpa only [Real.norm_eq_abs] using
      GreenIntegrable.integral_abs_mul_contGreen_sub_le_of_norm_le hd hσ hM hL hz'

/-- FILL (lines 1111-1112; the condition `u ∈ L¹` of `d.superharmonic`, line 157, and of `d.harmonic`, line 39): `𝒢σ`
is integrable on every ball `𝔹(x, r)`, by Fubini's theorem from `integrable_prod_mul_contGreen_sub`. -/
theorem integrableOn_contPotential_ball (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) (x : EucSpace d) (r : ℝ) :
    IntegrableOn (contPotential d σ) (ball x r) :=
  (integrable_prod_mul_contGreen_sub hd hσ hM hL x r).integral_prod_left.congr
    (Eventually.of_forall fun z => (contPotential_eq_integral σ z).symm)

/-- Lines 1114-1120, "by Fubini's theorem
`𝒢σ(x) - Avg_r(𝒢σ)(x) = ∫ σ(y) (𝒢(x - y) - ⨍_{𝔹(x, r)} 𝒢(z - y) dz) dy`" (`integral_integral_swap`, justified by
`integrable_prod_mul_contGreen_sub`). -/
theorem contPotential_sub_ballAvg (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) (x : EucSpace d) (r : ℝ) :
    contPotential d σ x - ⨍ z in ball x r, contPotential d σ z =
      ∫ y, σ y * (contGreen d (x - y) - ⨍ z in ball x r, contGreen d (z - y)) := by
  have hF := integrable_prod_mul_contGreen_sub hd hσ hM hL x r
  have hswap : ∫ z in ball x r, contPotential d σ z = ∫ y, σ y * ∫ z in ball x r, contGreen d (z - y) := by
    simp only [contPotential_eq_integral]
    rw [integral_integral_swap (f := fun z y => σ y * contGreen d (z - y)) hF]
    simp only [integral_const_mul]
  have havg : ⨍ z in ball x r, contPotential d σ z = ∫ y, σ y * ⨍ z in ball x r, contGreen d (z - y) := by
    rw [setAverage_eq, hswap, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [setAverage_eq, smul_eq_mul]
    ring
  have hint : Integrable (fun y => σ y * ⨍ z in ball x r, contGreen d (z - y)) := by
    refine (hF.integral_prod_right.const_mul (volume.real (ball x r))⁻¹).congr
      (Eventually.of_forall fun y => ?_)
    simp only [setAverage_eq, smul_eq_mul, integral_const_mul]
    ring
  rw [havg, contPotential_eq_integral,
    ← integral_sub (GreenIntegrable.integrable_mul_contGreen_sub hd hσ hM hL x) hint]
  simp only [mul_sub]

/-- `eq:mixtureofspheres` (lines 327-333) for `u ∈ L¹(𝔹(x, R))`, equality form (FILL: from the comparison form
`NewtonShell.ballAvg_le_of_sphereAvg_le_of_integrableOn` applied to `u` and to `-u`): if `avg_ρ u(x) = c` for
`0 < ρ < R`, then `⨍_{𝔹(x, R)} u = c`. -/
theorem ballAvg_eq_of_sphereAvg_eq_of_integrableOn (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ}
    (hR : 0 < R) (hIu : IntegrableOn u (ball x R)) {c : ℝ} (h : ∀ ρ ∈ Ioo 0 R, sphereAvg u x ρ = c) :
    ⨍ y in ball x R, u y = c := by
  refine le_antisymm (NewtonShell.ballAvg_le_of_sphereAvg_le_of_integrableOn hd hR hIu fun ρ hρ => (h ρ hρ).le) ?_
  have hneg := NewtonShell.ballAvg_le_of_sphereAvg_le_of_integrableOn (u := fun y => -u y) (c := -c) hd hR hIu.neg
    fun ρ hρ => by rw [sphereAvg_neg, h ρ hρ]
  rw [average_neg] at hneg
  linarith

/-- Lines 1121-1123, "By Newton's shell theorem and `eq:mixtureofspheres`, the term in parentheses vanishes when
`|x - y| ≥ r`": for `|x - y| ≥ r > 0`, `⨍_{𝔹(x, r)} 𝒢(z - y) dz = 𝒢(x - y)`. For `0 < s < r`, Newton's shell theorem
about the centre `x` (`NewtonShell.sphereAvg_contGreen_sub`) gives `avg_s[𝒢(y - ·)](x) = 𝒢(y - x)`, since `|y - x| ≥ s`;
then `eq:mixtureofspheres` (`ballAvg_eq_of_sphereAvg_eq_of_integrableOn`). -/
theorem ballAvg_contGreen_sub_eq (hd : 2 ≤ d) {x y : EucSpace d} {r : ℝ} (hr : 0 < r) (hxy : r ≤ ‖x - y‖) :
    ⨍ z in ball x r, contGreen d (z - y) = contGreen d (x - y) := by
  haveI := nontrivial_eucSpace (by omega : 1 ≤ d)
  simp only [Continuum.DiscontinuousExample.contGreen_sub_comm _ y]
  refine ballAvg_eq_of_sphereAvg_eq_of_integrableOn (by omega) hr
    (NewtonShell.integrableOn_contGreen_sub_ball hd y x r) fun s hs => ?_
  obtain ⟨w, hw⟩ := exists_norm_eq (EucSpace d) hs.1.le
  rw [NewtonShell.sphereAvg_contGreen_sub hd hs.1 x y hw, if_neg]
  rw [norm_sub_rev, not_lt]
  exact hs.2.le.trans hxy

/-- Lines 1121-1123, "and it is nonnegative since `𝒢(w)` is decreasing in `|w|`": for `y ≠ x` and `r > 0`,
`⨍_{𝔹(x, r)} 𝒢(z - y) dz ≤ 𝒢(x - y)`. This is the ball average of `c.greensuperharmonic` (lines 1037-1041): Newton's
shell theorem and the monotonicity of `𝒢` (`NewtonShell.sphereAvg_contGreen_sub_le`), then `eq:mixtureofspheres`
(`NewtonShell.ballAvg_le_of_sphereAvg_le_of_integrableOn`). -/
theorem ballAvg_contGreen_sub_le (hd : 2 ≤ d) {x y : EucSpace d} (hxy : y ≠ x) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball x r, contGreen d (z - y) ≤ contGreen d (x - y) := by
  simp only [Continuum.DiscontinuousExample.contGreen_sub_comm _ y]
  exact NewtonShell.ballAvg_le_of_sphereAvg_le_of_integrableOn (by omega) hr
    (NewtonShell.integrableOn_contGreen_sub_ball hd y x r)
    fun s hs => NewtonShell.sphereAvg_contGreen_sub_le hd hxy.symm hs.1

/-- Lines 1124-1125, "Since `σ ≥ 0` on `𝔹(x, r)`, the integral is nonnegative. Hence `𝒢σ` obeys the mean value
inequality": if `σ ≥ 0` on `𝔹(x, r)`, `r > 0`, then `Avg_r(𝒢σ)(x) ≤ 𝒢σ(x)`. The integrand of
`contPotential_sub_ballAvg` vanishes for `|x - y| ≥ r` (`ballAvg_contGreen_sub_eq`) and is a product of two nonnegative
factors for `y ∈ 𝔹(x, r)`, `y ≠ x` (`ballAvg_contGreen_sub_le`). FILL: the point `y = x` is a null set. -/
theorem ballAvg_contPotential_le (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hL : ∀ y, y ∉ ball (0 : EucSpace d) L → σ y = 0) {x : EucSpace d} {r : ℝ} (hr : 0 < r)
    (hσx : ∀ y ∈ ball x r, 0 ≤ σ y) :
    ⨍ z in ball x r, contPotential d σ z ≤ contPotential d σ x := by
  haveI := nontrivial_eucSpace (by omega : 1 ≤ d)
  rw [← sub_nonneg, contPotential_sub_ballAvg hd hσ hM hL x r]
  have hx : ∀ᵐ y ∂(volume : Measure (EucSpace d)), y ≠ x := by
    rw [ae_iff]
    simp
  refine integral_nonneg_of_ae ?_
  filter_upwards [hx] with y hy
  show 0 ≤ σ y * (contGreen d (x - y) - ⨍ z in ball x r, contGreen d (z - y))
  by_cases hyb : y ∈ ball x r
  · exact mul_nonneg (hσx y hyb) (sub_nonneg.2 (ballAvg_contGreen_sub_le hd hy hr))
  · have hr' : r ≤ ‖x - y‖ := by
      rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hyb
      exact hyb
    rw [ballAvg_contGreen_sub_eq hd hr hr', sub_self, mul_zero]

/-- `l.superharmonicpotential` (a) (lines 1097, 1114-1125): for `d ≥ 2` and `σ` bounded, measurable, with compact
support, if `σ ≥ 0` on an open set `Ω`, then `𝒢σ` is superharmonic in `Ω`. At `x ∈ Ω` the neighbourhood `W` of
`d.superharmonic` (line 157) is a ball `𝔹(x, ε) ⊂ Ω`: `𝒢σ ∈ L¹(W)` (`integrableOn_contPotential_ball`), and every ball
`𝔹(y, r) ⊂ W` lies in `Ω`, where `σ ≥ 0`, so `Avg_r(𝒢σ)(y) ≤ 𝒢σ(y)` (`ballAvg_contPotential_le`). -/
theorem isSuperharmonicOn_contPotential (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hc : HasCompactSupport σ) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) (hσΩ : ∀ x ∈ Ω, 0 ≤ σ x) :
    IsSuperharmonicOn Ω (fun x => (contPotential d σ x : EReal)) := by
  obtain ⟨L, hL⟩ := GreenIntegrable.exists_notMem_ball_eq_zero hc
  refine ⟨fun x _ => EReal.coe_ne_bot _, fun x hx => ?_⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  refine ⟨ball x ε, ball_mem_nhds x hε,
    ⟨Eventually.of_forall fun y => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, ?_⟩
  · simpa only [EReal.toReal_coe] using integrableOn_contPotential_ball hd hσ hM hL x ε
  · intro y r hr hyr
    simp only [eBallAvg, EReal.toReal_coe]
    exact EReal.coe_le_coe_iff.2
      (ballAvg_contPotential_le hd hσ hM hL hr fun z hz => hσΩ z (hεΩ (hyr hz)))

/-- FILL (lines 1127-1128, "Apply (a) ... to `-σ`"): `𝒢(-σ) = -𝒢σ`. -/
theorem contPotential_neg (σ : EucSpace d → ℝ) (z : EucSpace d) : contPotential d (-σ) z = -contPotential d σ z := by
  simp only [contPotential_eq_integral, Pi.neg_apply, neg_mul, integral_neg]

/-- `l.superharmonicpotential` (b) (lines 1098, 1127-1128): for `d ≥ 2` and `σ` bounded, measurable, with compact
support, `𝒢σ` is harmonic off the closed support `tsupport σ` of `σ`. "Apply (a) to `σ` and to `-σ`, both of which
vanish off the closed support of `σ`": on every ball `𝔹(y, r)` off `tsupport σ` both `σ` and `-σ` are `≥ 0`, so
`Avg_r(𝒢σ)(y) ≤ 𝒢σ(y)` and `Avg_r(𝒢(-σ))(y) ≤ 𝒢(-σ)(y)` (`ballAvg_contPotential_le`); with `𝒢(-σ) = -𝒢σ`
(`contPotential_neg`) the two give `𝒢σ(y) = Avg_r(𝒢σ)(y)` (line 162: superharmonic and subharmonic is harmonic). The
neighbourhood `U` of `d.harmonic` (line 39) is a ball `𝔹(x, ε)` off `tsupport σ`, and `𝒢σ ∈ L¹(U)`
(`integrableOn_contPotential_ball`). -/
theorem isMVHarmonicOn_contPotential (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hc : HasCompactSupport σ) : IsMVHarmonicOn (tsupport σ)ᶜ (contPotential d σ) := by
  obtain ⟨L, hL⟩ := GreenIntegrable.exists_notMem_ball_eq_zero hc
  have hL' : ∀ y, y ∉ ball (0 : EucSpace d) L → (-σ) y = 0 := fun y hy => by
    rw [Pi.neg_apply, hL y hy, neg_zero]
  have hM' : ∀ y, |(-σ) y| ≤ M := fun y => by
    rw [Pi.neg_apply, abs_neg]
    exact hM y
  intro x hx
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 (isClosed_tsupport σ).isOpen_compl x hx
  refine ⟨ball x ε, ball_mem_nhds x hε, integrableOn_contPotential_ball hd hσ hM hL x ε, fun y r hr hyr => ?_⟩
  have h0 : ∀ z ∈ ball y r, σ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport (hεΩ (hyr hz))
  have h1 := ballAvg_contPotential_le hd hσ hM hL hr fun z hz => (h0 z hz).ge
  have h2 := ballAvg_contPotential_le hd hσ.neg hM' hL' hr fun z hz => by
    rw [Pi.neg_apply, h0 z hz, neg_zero]
  simp only [contPotential_neg] at h2
  rw [average_neg] at h2
  linarith

end LaplacianGrowth.Continuum.SuperharmonicPotential
