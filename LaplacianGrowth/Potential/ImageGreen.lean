import LaplacianGrowth.Potential.ContGreenCalculus
import LaplacianGrowth.Potential.LaplacianRadial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The image Green function `h_η` of a ball (method of images)

Book: `chapter-discrete-potential-theory.tex` ("DP"), proof of `l.killed-green-convergence`, Step 2 (lines 1372-1411), and the
proof of `l.continuous-killed-green` (a), lines 1503-1508.

For `r > 0` and `η ∈ ℝ^d`, `|η| < r`, the book writes down the function `h_η` of the statement by the method of images: with
`η* = r² η / |η|²`,

`h_η(z) = 𝒢((|η|/r)(z - η*))` for `η ≠ 0`, and `h_0 ≡ 𝒢(r 𝐞₁)`.

In the library `h_η` is `imageGreen d r η` and `η*` is `imagePoint r η`; the constant `𝒢(r 𝐞₁)` is `greenProfile d (r²)` (it avoids
the vector `𝐞₁`, so no hypothesis `1 ≤ d` is needed).

Book-line map:
* `imagePoint`, `imageGreen`, `norm_imagePoint_mul_norm` (DP 1383-1388).
* `mul_norm_sub_imagePoint_of_norm_eq`, `imageGreen_sphere` (DP 1388-1389, Figure `fig:kelvin-image`): if `|z| = r` then
  `|η||z - η*|/r = |z - η|`, so `h_η = 𝒢(· - η)` on the sphere `|z| = r`.
* `rhoSq`, `norm_sq_smul_sub_imagePoint`, `imageGreen_eq_profile` (DP 1392-1400, `eq:image-formula`): "expanding `|z - η*|²`
  shows that `h_η(z) = 𝒢(ρ 𝐞₁)`, `ρ² = r² - 2 z·η + |z|²|η|²/r²`", for every `η`, written `greenProfile d (ρ²)`.
* `sq_le_rhoSq`, `rhoSq_ge`, `rhoSq_pos` (DP 1401-1406): `ρ ≥ r - |z||η|/r ≥ ε` when `|z| ≤ r + ε`, `|η| ≤ r - 2ε`.
* `imageGreen_isHarmonicR_of_mul_lt`, `imageGreen_isHarmonicR`, `imageGreen_isHarmonicR_ball` (DP 1390-1392 and 1407-1409):
  `𝒢` is harmonic off the origin, so `h_η` is harmonic off `η*` (`isHarmonicR_comp_sq_off`, with the scaled profile
  `s ↦ greenProfile d ((|η|/r)² s)`), and `η* ∉ 𝔹(0, r + ε)` since `|η*| |η| = r²`.
* `contDiff_rhoSq`, `imageGreen_contDiffOn_top_of_mul_lt`, `imageGreen_contDiffOn_top`, `imageGreen_continuousOn_closedBall`,
  `imageGreen_continuousOn_prod` (DP 1407-1409 and 1505-1508): `ρ²` is a polynomial in `z` and `η`, and `𝒢(ρ 𝐞₁)` is a smooth function
  of `ρ² > 0`, so `h_η` is smooth in `𝔹(0, r + ε)` and `(z, η) ↦ h_η(z)` is continuous for `|z| ≤ r`, `|η| < r`.

FILLs (the book states them without proof): the identity `|η||z - η*|/r = |z - η|` on `|z| = r` is read off from the formula for
`ρ²` (the book points to a figure); the computation of `|z - η*|²` behind `eq:image-formula` (the inner product of `z` with
`η*` and `|η*|² = r⁴/|η|²`); the Cauchy-Schwarz and arithmetic steps behind `ρ ≥ ε`; and the positivity `ρ² > 0` for `|z| ≤ r`,
`|η| < r` (DP 1505-1506, "positive for `z, η ∈ B`"), stated here for `|z||η| < r²`, which contains both cases.
-/

open Set Metric
open LaplacianGrowth.ContGreenCalculus LaplacianGrowth.LaplacianRadial

namespace LaplacianGrowth.ImageGreen

variable {d : ℕ} {r ε : ℝ}

/-- The image point `η* = r² η / |η|²` of `η` in the sphere of radius `r` (DP 1383). -/
noncomputable def imagePoint (r : ℝ) (η : EucSpace d) : EucSpace d := (r ^ 2 / ‖η‖ ^ 2) • η

/-- The function `h_η` of the method of images (DP 1383-1388): `h_η(z) = 𝒢((|η|/r)(z - η*))` for `η ≠ 0`, and
`h_0 ≡ 𝒢(r 𝐞₁) = greenProfile d (r²)` (the Green function at any point of norm `r`). -/
noncomputable def imageGreen (d : ℕ) (r : ℝ) (η z : EucSpace d) : ℝ :=
  if η = 0 then greenProfile d (r ^ 2) else contGreen d ((‖η‖ / r) • (z - imagePoint r η))

/-- `ρ² = r² - 2 z·η + |z|²|η|²/r²` of `eq:image-formula` (DP 1398). -/
noncomputable def rhoSq (r : ℝ) (η z : EucSpace d) : ℝ :=
  r ^ 2 - 2 * inner ℝ z η + ‖z‖ ^ 2 * ‖η‖ ^ 2 / r ^ 2

/-- `|η*| |η| = r²` (so `|η*| = r²/|η|`; DP 1383). -/
theorem norm_imagePoint_mul_norm {η : EucSpace d} (hη : η ≠ 0) (r : ℝ) : ‖imagePoint r η‖ * ‖η‖ = r ^ 2 := by
  have hn : 0 < ‖η‖ := norm_pos_iff.2 hη
  unfold imagePoint
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

/-- Expanding `|z - η*|²` (DP 1392-1393): `|(|η|/r)(z - η*)|² = ρ²`, for `η ≠ 0`. -/
theorem norm_sq_smul_sub_imagePoint (hr : 0 < r) {η : EucSpace d} (hη : η ≠ 0) (z : EucSpace d) :
    ‖(‖η‖ / r) • (z - imagePoint r η)‖ ^ 2 = rhoSq r η z := by
  have hn : 0 < ‖η‖ := norm_pos_iff.2 hη
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real]
  unfold imagePoint rhoSq
  rw [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- `eq:image-formula` (DP 1394-1400): for every `η`, `h_η(z) = 𝒢(ρ 𝐞₁)`, that is `greenProfile d (ρ²)`. -/
theorem imageGreen_eq_profile (hr : 0 < r) (η z : EucSpace d) :
    imageGreen d r η z = greenProfile d (rhoSq r η z) := by
  by_cases hη : η = 0
  · subst hη
    simp [imageGreen, rhoSq]
  · rw [imageGreen, if_neg hη, contGreen_eq_profile, norm_sq_smul_sub_imagePoint hr hη]

/-- On the sphere `|z| = r`, `ρ² = |z - η|²` (the expansion of `|z - η|²`; used for DP 1388-1389). -/
theorem rhoSq_sphere (hr : 0 < r) (η : EucSpace d) {z : EucSpace d} (hz : ‖z‖ = r) :
    rhoSq r η z = ‖z - η‖ ^ 2 := by
  rw [norm_sub_sq_real]
  unfold rhoSq
  rw [hz]
  field_simp

/-- If `|z| = r` then `|η||z - η*|/r = |z - η|` (DP 1388-1389, Figure `fig:kelvin-image`). FILL: from the formula for
`ρ²`. -/
theorem mul_norm_sub_imagePoint_of_norm_eq (hr : 0 < r) {η : EucSpace d} (hη : η ≠ 0) {z : EucSpace d}
    (hz : ‖z‖ = r) : ‖η‖ / r * ‖z - imagePoint r η‖ = ‖z - η‖ := by
  have hn : 0 < ‖η‖ := norm_pos_iff.2 hη
  have h := norm_sq_smul_sub_imagePoint hr hη z
  rw [rhoSq_sphere hr η hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  exact (sq_eq_sq₀ (by positivity) (norm_nonneg _)).1 h

/-- `h_η = 𝒢(· - η)` on the sphere `|z| = r` (DP 1388-1389, 1392: "so it is the function `h_η` of the statement": the boundary
values of `h_η` are those of `𝒢(· - η)`). -/
theorem imageGreen_sphere (hr : 0 < r) (η : EucSpace d) {z : EucSpace d} (hz : ‖z‖ = r) :
    imageGreen d r η z = contGreen d (z - η) := by
  by_cases hη : η = 0
  · subst hη
    simp [imageGreen, contGreen_eq_profile, hz]
  · rw [imageGreen, if_neg hη, contGreen_eq_profile, contGreen_eq_profile, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_norm_sub_imagePoint_of_norm_eq hr hη hz]

/-- `ρ² ≥ (r - |z||η|/r)²` (the first inequality of DP 1403, by Cauchy-Schwarz `z·η ≤ |z||η|`). -/
theorem sq_le_rhoSq (hr : 0 < r) (η z : EucSpace d) : (r - ‖z‖ * ‖η‖ / r) ^ 2 ≤ rhoSq r η z := by
  have h := real_inner_le_norm z η
  have h2 : (r - ‖z‖ * ‖η‖ / r) ^ 2 = r ^ 2 - 2 * (‖z‖ * ‖η‖) + ‖z‖ ^ 2 * ‖η‖ ^ 2 / r ^ 2 := by
    field_simp
    ring
  rw [h2]
  unfold rhoSq
  linarith

/-- `ρ ≥ ε`, that is `ρ² ≥ ε²`, when `|z| ≤ r + ε` and `|η| ≤ r - 2ε` (DP 1403-1405). -/
theorem rhoSq_ge (hr : 0 < r) (hε : 0 < ε) {η z : EucSpace d} (hz : ‖z‖ ≤ r + ε) (hη : ‖η‖ ≤ r - 2 * ε) :
    ε ^ 2 ≤ rhoSq r η z := by
  have h1 : ‖z‖ * ‖η‖ ≤ (r + ε) * (r - 2 * ε) := mul_le_mul hz hη (norm_nonneg _) (by linarith)
  have h2 : ‖z‖ * ‖η‖ / r ≤ r - ε := by
    rw [div_le_iff₀ hr]
    nlinarith [sq_nonneg ε]
  have h3 : ε ≤ r - ‖z‖ * ‖η‖ / r := by linarith
  exact (pow_le_pow_left₀ hε.le h3 2).trans (sq_le_rhoSq hr η z)

/-- `ρ² > 0` whenever `|z||η| < r²` (DP 1403-1406 and 1505-1506: "`ρ²` is positive for `z, η ∈ B`"). -/
theorem rhoSq_pos (hr : 0 < r) {η z : EucSpace d} (h : ‖z‖ * ‖η‖ < r ^ 2) : 0 < rhoSq r η z := by
  have h1 : ‖z‖ * ‖η‖ / r < r := by
    rw [div_lt_iff₀ hr]
    nlinarith
  have h2 : 0 < r - ‖z‖ * ‖η‖ / r := by linarith
  exact (pow_pos h2 2).trans_le (sq_le_rhoSq hr η z)

/-- `|z||η| < r²` for `|z| < r + ε` and `|η| ≤ r - 2ε` (DP 1403-1405). -/
theorem mul_norm_lt_of_lt_add (hr : 0 < r) (hε : 0 < ε) {η z : EucSpace d} (hz : ‖z‖ < r + ε)
    (hη : ‖η‖ ≤ r - 2 * ε) : ‖z‖ * ‖η‖ < r ^ 2 := by
  have h1 : ‖z‖ * ‖η‖ ≤ (r + ε) * (r - 2 * ε) := mul_le_mul hz.le hη (norm_nonneg _) (by linarith)
  nlinarith [mul_pos hr hε, sq_nonneg ε]

/-- `|z||η| < r²` for `|z| ≤ r` and `|η| < r`. -/
theorem mul_norm_lt_of_le_of_lt (hr : 0 < r) {η z : EucSpace d} (hz : ‖z‖ ≤ r) (hη : ‖η‖ < r) :
    ‖z‖ * ‖η‖ < r ^ 2 := by
  nlinarith [norm_nonneg z, norm_nonneg η]

/-- `h_η` is harmonic on every set `Ω` on which `|z||η| < r²` (DP 1390-1392 and 1407-1409): for `η ≠ 0`, `𝒢` is harmonic off
the origin, so `h_η` is harmonic off `η*` (`isHarmonicR_comp_sq_off`, the profile of `h_η` being `s ↦ greenProfile d ((|η|/r)² s)`
of `|z - η*|²`), and `η* ∉ Ω` since `|η*||η| = r²`; `h_0` is constant. -/
theorem imageGreen_isHarmonicR_of_mul_lt (hr : 0 < r) {η : EucSpace d} {Ω : Set (EucSpace d)}
    (hΩ : ∀ z ∈ Ω, ‖z‖ * ‖η‖ < r ^ 2) : IsHarmonicR d Ω (imageGreen d r η) := by
  by_cases hη : η = 0
  · subst hη
    have hfun : imageGreen d r 0 = fun x : EucSpace d => (fun _ : ℝ => greenProfile d (r ^ 2)) (‖x - 0‖ ^ 2) := by
      funext z
      simp [imageGreen]
    rw [hfun]
    exact isHarmonicR_comp_sq isOpen_univ contDiffOn_const (fun s _ => by simp) 0 fun z _ => mem_univ _
  · have hn : 0 < ‖η‖ := norm_pos_iff.2 hη
    have hc : 0 < (‖η‖ / r) ^ 2 := by positivity
    have hfun : imageGreen d r η =
        fun x : EucSpace d => (fun t : ℝ => greenProfile d ((‖η‖ / r) ^ 2 * t)) (‖x - imagePoint r η‖ ^ 2) := by
      funext z
      rw [imageGreen, if_neg hη, contGreen_eq_profile, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hfun]
    refine isHarmonicR_comp_sq_off ((greenProfile_scale_contDiffOn d hc).of_le (WithTop.coe_le_coe.2 le_top))
      (fun s hs => greenProfile_scale_ode d hc hs) (imagePoint r η) fun hmem => ?_
    have h := hΩ _ hmem
    rw [norm_imagePoint_mul_norm hη] at h
    exact lt_irrefl _ h

/-- `h_η` is harmonic in `𝔹(0, r + ε)` for `|η| ≤ r - 2ε` (DP 1409). -/
theorem imageGreen_isHarmonicR (hr : 0 < r) (hε : 0 < ε) {η : EucSpace d} (hη : ‖η‖ ≤ r - 2 * ε) :
    IsHarmonicR d (ball 0 (r + ε)) (imageGreen d r η) :=
  imageGreen_isHarmonicR_of_mul_lt hr fun z hz =>
    mul_norm_lt_of_lt_add hr hε (by simpa using hz) hη

/-- `h_η` is harmonic in `𝔹(0, r)` for `|η| < r` (DP 1390-1392). -/
theorem imageGreen_isHarmonicR_ball (hr : 0 < r) {η : EucSpace d} (hη : ‖η‖ < r) :
    IsHarmonicR d (ball 0 r) (imageGreen d r η) :=
  imageGreen_isHarmonicR_of_mul_lt hr fun _ hz => mul_norm_lt_of_le_of_lt hr (mem_ball_zero_iff.1 hz).le hη

/-- `ρ²` is a polynomial in `z` and `η` (DP 1407), hence smooth jointly in `(z, η)`; the pair is written `(z, η)`. -/
theorem contDiff_rhoSq (r : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : EucSpace d × EucSpace d => rhoSq r p.2 p.1) := by
  unfold rhoSq
  exact (contDiff_const.sub (contDiff_const.mul (ContDiff.inner ℝ contDiff_fst contDiff_snd))).add
    (((contDiff_fst.norm_sq ℝ).mul (contDiff_snd.norm_sq ℝ)).div_const _)

/-- `ρ²` is smooth in `z` for fixed `η`. -/
theorem contDiff_rhoSq_left (r : ℝ) (η : EucSpace d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : EucSpace d => rhoSq r η z) :=
  (contDiff_rhoSq (n := n) r).comp (contDiff_id.prodMk contDiff_const)

/-- `h_η` is `C^∞` on every set `Ω` on which `|z||η| < r²`: `h_η(z) = 𝒢(ρ 𝐞₁)` is a smooth function of `ρ² > 0` and `ρ²` is a
polynomial (DP 1407-1408). -/
theorem imageGreen_contDiffOn_top_of_mul_lt (hr : 0 < r) {η : EucSpace d} {Ω : Set (EucSpace d)}
    (hΩ : ∀ z ∈ Ω, ‖z‖ * ‖η‖ < r ^ 2) : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (imageGreen d r η) Ω := by
  have hfun : imageGreen d r η = fun z => greenProfile d (rhoSq r η z) := funext (imageGreen_eq_profile hr η)
  rw [hfun]
  exact (greenProfile_contDiffOn d).comp (contDiff_rhoSq_left r η).contDiffOn fun z hz => rhoSq_pos hr (hΩ z hz)

/-- `h_η` is `C^∞` in `𝔹(0, r + ε)` for `|η| ≤ r - 2ε` (DP 1407-1409; `ContDiffOn ℝ 4` follows by `.of_le`). -/
theorem imageGreen_contDiffOn_top (hr : 0 < r) (hε : 0 < ε) {η : EucSpace d} (hη : ‖η‖ ≤ r - 2 * ε) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (imageGreen d r η) (ball 0 (r + ε)) :=
  imageGreen_contDiffOn_top_of_mul_lt hr fun z hz => mul_norm_lt_of_lt_add hr hε (by simpa using hz) hη

/-- `h_η` is continuous (indeed `C^∞`) on the closed ball `𝔹̄(0, r)` for `|η| < r`. -/
theorem imageGreen_continuousOn_closedBall (hr : 0 < r) {η : EucSpace d} (hη : ‖η‖ < r) :
    ContinuousOn (imageGreen d r η) (closedBall 0 r) :=
  (imageGreen_contDiffOn_top_of_mul_lt hr fun z hz =>
    mul_norm_lt_of_le_of_lt hr (by simpa using hz) hη).continuousOn

/-- `(z, η) ↦ h_η(z)` is continuous on `𝔹̄(0, r) × 𝔹(0, r)` (DP 1505-1508: `ρ²` is a polynomial that is positive for `z, η ∈ B`).
The pair is written `(z, η)`. -/
theorem imageGreen_continuousOn_prod (hr : 0 < r) :
    ContinuousOn (fun p : EucSpace d × EucSpace d => imageGreen d r p.2 p.1) (closedBall 0 r ×ˢ ball 0 r) := by
  have hfun : (fun p : EucSpace d × EucSpace d => imageGreen d r p.2 p.1) =
      fun p => greenProfile d (rhoSq r p.2 p.1) := funext fun p => imageGreen_eq_profile hr p.2 p.1
  rw [hfun]
  refine (greenProfile_contDiffOn d).continuousOn.comp (contDiff_rhoSq (n := 0) r).continuous.continuousOn
    fun p hp => rhoSq_pos hr (mul_norm_lt_of_le_of_lt hr (by simpa using hp.1) (by simpa using hp.2))

end LaplacianGrowth.ImageGreen
