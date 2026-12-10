import LaplacianGrowth.Continuum.Planar
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# `x.log`: the example `log |z|` in the punctured disk (`chapter-continuous-potential-theory.tex`, pin `65beea4`)

Exercise `x.log` (chapter line 2385): find a function harmonic in the punctured disk `Ω = 𝔹(0, 1) ∖ {0}` of `ℝ² = ℂ`
which is not the real part of a holomorphic function in `Ω`. The example and the proof are the book's
(`chapter-solutions.tex`, lines 593-602; the lines cited below are lines of that file).

* Line 594 ("the function `u(z) = log |z|` is harmonic in the punctured disk"): `isMVHarmonicOn_log_norm`. FILL: near
  a point `z ≠ 0`, `log |w|` is the real part of the holomorphic function `log w` or `log(-w)` (a branch of the
  logarithm), which is harmonic by the library's `Planar.isMVHarmonicOn_re` (lines 379-389 of the chapter).
* Lines 594-596 ("if it were the real part of a holomorphic function `F`, then the Cauchy-Riemann equations would give
  `F'(z) = 1/z`"): `deriv_eq_zero_of_re_eventuallyEq_zero` (a holomorphic function with vanishing real part has
  derivative `0`, by the Cauchy-Riemann equations in the form `Planar.fderiv_re_apply`), `hasDerivAt_of_re_eq`,
  `hasDerivAt_inv_of_re_eq_log`.
* Lines 596-601 ("this is impossible, because the integral of a derivative around a circle vanishes, whereas
  `∫_{|z|=r} dz/z = 2πi`"): `not_exists_re_eq_log_norm`, on the circle of radius `1/2`, by Mathlib's
  `circleIntegral.integral_eq_zero_of_hasDerivWithinAt'` and `circleIntegral.integral_sub_center_inv`.
-/

open Filter Topology

namespace LaplacianGrowth.Continuum.LogExample

open LaplacianGrowth LaplacianGrowth.Continuum

/-- Line 594: `log |z|` is harmonic off the origin. FILL: near `z ≠ 0` it is the real part of a branch of the
logarithm, `log w` (if `z` is off the negative real axis) or `log(-w)`. -/
theorem isMVHarmonicOn_log_norm : IsMVHarmonicOn {z : ℂ | z ≠ 0} (fun z => Real.log ‖z‖) := by
  intro z hz
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h | h
  · have hd : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun w hw =>
      (Complex.differentiableAt_log hw).differentiableWithinAt
    have key := Planar.isMVHarmonicOn_re Complex.isOpen_slitPlane hd z h
    have e : (fun w : ℂ => (Complex.log w).re) = fun w => Real.log ‖w‖ := funext fun w => Complex.log_re w
    rwa [e] at key
  · have hopen : IsOpen {w : ℂ | -w ∈ Complex.slitPlane} := Complex.isOpen_slitPlane.preimage continuous_neg
    have hd : DifferentiableOn ℂ (fun w => Complex.log (-w)) {w : ℂ | -w ∈ Complex.slitPlane} := fun w hw =>
      ((Complex.differentiableAt_log hw).comp w differentiableAt_id.neg).differentiableWithinAt
    have key := Planar.isMVHarmonicOn_re hopen hd z h
    have e : (fun w : ℂ => (Complex.log (-w)).re) = fun w => Real.log ‖w‖ := funext fun w => by
      rw [Complex.log_re, norm_neg]
    rwa [e] at key

/-- The Cauchy-Riemann equations (line 595): a function holomorphic at `z` whose real part vanishes near `z` has
derivative `0` at `z` (`Re G'(z) = ∂ₓ Re G = 0` and `Im G'(z) = -∂ᵧ Re G = 0`). -/
theorem deriv_eq_zero_of_re_eventuallyEq_zero {G : ℂ → ℂ} {z : ℂ} (hG : DifferentiableAt ℂ G z)
    (h : (fun w => (G w).re) =ᶠ[𝓝 z] fun _ => 0) : deriv G z = 0 := by
  have hf : fderiv ℝ (fun w => (G w).re) z = 0 := by
    rw [h.fderiv_eq]
    simp
  have h1 := Planar.fderiv_re_apply hG 1
  have hI := Planar.fderiv_re_apply hG Complex.I
  rw [hf, mul_one] at h1
  rw [hf, Complex.mul_I_re] at hI
  have h1' : (deriv G z).re = 0 := by
    linarith [show ((0 : ℂ →L[ℝ] ℝ) 1) = 0 from rfl]
  have hI' : (deriv G z).im = 0 := by
    linarith [show ((0 : ℂ →L[ℝ] ℝ) Complex.I) = 0 from rfl]
  exact Complex.ext (by rw [h1']; rfl) (by rw [hI']; rfl)

/-- Lines 594-596: if `Re F = log |·|` near `z`, and `L` is holomorphic near `z` with `L'(w) = 1/w` and
`Re L = log |·|` (a branch of the logarithm), then `F'(z) = 1/z`, by the Cauchy-Riemann equations for `F - L`. -/
theorem hasDerivAt_of_re_eq {F L : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z)
    (hre : ∀ᶠ w in 𝓝 z, Real.log ‖w‖ = (F w).re) (hL : HasDerivAt L z⁻¹ z)
    (hLre : ∀ᶠ w in 𝓝 z, (L w).re = Real.log ‖w‖) : HasDerivAt F z⁻¹ z := by
  have hG : DifferentiableAt ℂ (fun w => F w - L w) z := hF.sub hL.differentiableAt
  have hev : (fun w => (F w - L w).re) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hre, hLre] with w h1 h2
    rw [Complex.sub_re, ← h1, h2, sub_self]
  have h0 := deriv_eq_zero_of_re_eventuallyEq_zero hG hev
  have e : deriv (fun w => F w - L w) z = deriv F z - z⁻¹ := (hF.hasDerivAt.sub hL).deriv
  have hd : deriv F z = z⁻¹ := sub_eq_zero.1 (e.symm.trans h0)
  have key := hF.hasDerivAt
  rwa [hd] at key

/-- Lines 594-596: if `log |z|` is the real part of a holomorphic function `F` in the punctured disk, then
`F'(z) = 1/z` there. -/
theorem hasDerivAt_inv_of_re_eq_log {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1 \ {0}))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, Real.log ‖z‖ = (F z).re) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) : HasDerivAt F z⁻¹ z := by
  have hΩ : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hFz : DifferentiableAt ℂ F z := hF.differentiableAt (hΩ.mem_nhds hz)
  have hre' : ∀ᶠ w in 𝓝 z, Real.log ‖w‖ = (F w).re := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact hre w hw
  have hz0 : z ≠ 0 := hz.2
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz0 with h | h
  · exact hasDerivAt_of_re_eq hFz hre' (Complex.hasDerivAt_log h)
      (Eventually.of_forall fun w => Complex.log_re w)
  · have hL : HasDerivAt (fun w : ℂ => Complex.log (-w)) z⁻¹ z :=
      ((Complex.hasDerivAt_log h).comp z (hasDerivAt_id z).neg).congr_deriv (by
        rw [inv_neg, neg_mul_neg, mul_one])
    exact hasDerivAt_of_re_eq hFz hre' hL
      (Eventually.of_forall fun w => by rw [Complex.log_re, norm_neg])

/-- Lines 594-601: `log |z|` is not the real part of a holomorphic function in the punctured disk: such an `F` would
have `F'(z) = 1/z`, but the integral of a derivative around the circle `|z| = 1/2` vanishes, whereas
`∫_{|z|=1/2} dz/z = 2πi`. -/
theorem not_exists_re_eq_log_norm :
    ¬ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1 \ {0}) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, Real.log ‖z‖ = (F z).re := by
  rintro ⟨F, hF, hre⟩
  have hmem : ∀ z ∈ Metric.sphere (0 : ℂ) |(1 / 2 : ℝ)|, z ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
    intro z hz
    have hn : ‖z‖ = 1 / 2 := (mem_sphere_zero_iff_norm.1 hz).trans (abs_of_pos (by norm_num))
    refine ⟨mem_ball_zero_iff.2 (by rw [hn]; norm_num), fun h0 => ?_⟩
    rw [Set.mem_singleton_iff.1 h0, norm_zero] at hn
    norm_num at hn
  have hint : circleIntegral (fun z : ℂ => z⁻¹) 0 (1 / 2) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt' fun z hz =>
      (hasDerivAt_inv_of_re_eq_log hF hre (hmem z hz)).hasDerivWithinAt
  have h2 := circleIntegral.integral_sub_center_inv (0 : ℂ) (R := 1 / 2) (by norm_num)
  simp only [sub_zero] at h2
  exact Complex.two_pi_I_ne_zero (h2.symm.trans hint)

end LaplacianGrowth.Continuum.LogExample
