import LaplacianGrowth.Continuum.DivergenceBall
import LaplacianGrowth.Continuum.EquivalentDefs

/-!
# Convexity of spherical averages, smooth case: the derivative and the divergence theorem on an annulus

Exercise `x.convexity` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter line 2505; solution in
`chapter-solutions.tex`, lines 819-865). This file is the first paragraph of the solution (lines 822-842), for `u` of
class `C²` on the annulus `𝔹(0, R₁) ∖ 𝔹̄(0, R₀)`, `0 ≤ R₀ < R₁` (the case `R₀ = 0` is the punctured ball of part (a),
lines 820-822), and `m(r) = avg_r u(0)` (`sphereAvg u 0 r`). In the order of the solution:

* `hasDerivAt_sphereAvg_annulus` (lines 823-832, `eq:herecomesthenormal`):
  `r^{d-1} m'(r) = (d ω_d)⁻¹ ∫_{∂𝔹(0, r)} ∂u/∂n dS`, the surface integral written on the unit sphere as in the
  library (`DivergenceBall.sphereIntegralNormalDeriv`);
* `setIntegral_annulus_laplacian` (lines 833-842, "by the divergence theorem"): for `R₀ < r₁ < r₂ < R₁`,
  `∫_{𝔹(0, r₂) ∖ 𝔹̄(0, r₁)} Δu = ∫_{∂𝔹(0, r₂)} ∂u/∂n dS - ∫_{∂𝔹(0, r₁)} ∂u/∂n dS`;
* `monotoneOn_pow_mul_deriv` (lines 833-842, "`≥ 0`"): with `Δu ≥ 0`, `r ↦ r^{d-1} m'(r)` is nondecreasing on
  `(R₀, R₁)`.

FILL (the book uses both without proof): the library has the derivative of `m` and the divergence theorem on balls
for functions of class `C²` near a closed ball (`hasDerivAt_sphereAvg`,
`DivergenceBall.setIntegral_ball_zero_laplacian`). On the annulus they are applied to `v = χ u`, `χ` a smooth radial
cutoff (`cutoff`), `0` on `𝔹̄(0, ρ)` and `1` off `𝔹(0, c)`, `R₀ < ρ < c`: `v` is `C²` on `𝔹(0, R₁)` and equals `u`
near every sphere `∂𝔹(0, s)`, `c < s < R₁`. The divergence theorem on the annulus is the difference of the two
divergence theorems for `v` on the balls `𝔹(0, r₂)` and `𝔹(0, r₁)`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesConvexity

open DivergenceBall

variable {d : ℕ}

/-- The annulus `𝔹(0, R₁) ∖ 𝔹̄(0, R₀)` of part (b) of the exercise (chapter line 2523). -/
def annulus (d : ℕ) (R₀ R₁ : ℝ) : Set (EucSpace d) := ball 0 R₁ \ closedBall 0 R₀

theorem mem_annulus {R₀ R₁ : ℝ} {z : EucSpace d} : z ∈ annulus d R₀ R₁ ↔ R₀ < ‖z‖ ∧ ‖z‖ < R₁ := by
  simp only [annulus, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
  exact and_comm

theorem isOpen_annulus (R₀ R₁ : ℝ) : IsOpen (annulus d R₀ R₁) :=
  isOpen_ball.sdiff isClosed_closedBall

/-- The point `r y` of the sphere `∂𝔹(0, r)`, `y` on the unit sphere, has norm `r`. -/
theorem norm_zero_add_smul {r : ℝ} (hr : 0 ≤ r) (y : sphere (0 : EucSpace d) 1) :
    ‖(0 : EucSpace d) + r • (y : EucSpace d)‖ = r := by
  rw [zero_add, norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]

/-! ### FILL: the cutoff `χ` and the extension `v = χ u` -/

/-- FILL: the smooth radial cutoff `χ(z) = S((|z|² - ρ²)/(c² - ρ²))`, `S` Mathlib's `Real.smoothTransition`. -/
noncomputable def cutoff (ρ c : ℝ) (z : EucSpace d) : ℝ :=
  Real.smoothTransition ((‖z‖ ^ 2 - ρ ^ 2) / (c ^ 2 - ρ ^ 2))

theorem contDiff_cutoff (ρ c : ℝ) : ContDiff ℝ 2 (cutoff (d := d) ρ c) :=
  (Real.smoothTransition.contDiff (n := 2)).comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem cutoff_eq_zero {ρ c : ℝ} (hρ : 0 ≤ ρ) (hρc : ρ < c) {z : EucSpace d} (hz : ‖z‖ ≤ ρ) :
    cutoff ρ c z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
  · nlinarith [norm_nonneg z]
  · nlinarith

theorem cutoff_eq_one {ρ c : ℝ} (hρ : 0 ≤ ρ) (hρc : ρ < c) {z : EucSpace d} (hz : c ≤ ‖z‖) :
    cutoff ρ c z = 1 := by
  have hden : 0 < c ^ 2 - ρ ^ 2 := by nlinarith
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ hden]
  nlinarith [norm_nonneg z]

/-- FILL: the extension `v = χ u` of `u` from the annulus (its value `0` on `𝔹̄(0, ρ)` does not depend on `u`). -/
noncomputable def extend (ρ c : ℝ) (u : EucSpace d → ℝ) (z : EucSpace d) : ℝ := cutoff ρ c z * u z

/-- FILL: `v = u` near every point `z` with `|z| > c`. -/
theorem extend_eventuallyEq {ρ c : ℝ} (hρ : 0 ≤ ρ) (hρc : ρ < c) (u : EucSpace d → ℝ) {z : EucSpace d}
    (hz : c < ‖z‖) : extend ρ c u =ᶠ[𝓝 z] u := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
  rw [extend, cutoff_eq_one hρ hρc (le_of_lt hw), one_mul]

/-- FILL: for `u` of class `C²` on the annulus and `R₀ < ρ < c`, `v = χ u` is of class `C²` on `𝔹(0, R₁)`. -/
theorem contDiffOn_extend {R₀ R₁ ρ c : ℝ} (hR₀ : 0 ≤ R₀) (hR₀ρ : R₀ < ρ) (hρc : ρ < c) {u : EucSpace d → ℝ}
    (hu : ContDiffOn ℝ 2 u (annulus d R₀ R₁)) : ContDiffOn ℝ 2 (extend ρ c u) (ball 0 R₁) := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  rcases le_or_gt ‖z‖ R₀ with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (h.trans_lt hR₀ρ)] with w hw
    rw [extend, cutoff_eq_zero (hR₀.trans hR₀ρ.le) hρc (le_of_lt hw), zero_mul]
  · have hzA : z ∈ annulus d R₀ R₁ := mem_annulus.2 ⟨h, mem_ball_zero_iff.1 hz⟩
    show ContDiffAt ℝ 2 (fun z => cutoff ρ c z * u z) z
    exact (contDiff_cutoff ρ c).contDiffAt.mul (hu.contDiffAt ((isOpen_annulus R₀ R₁).mem_nhds hzA))

/-- FILL: radii `R₀ < ρ < c < r` for the cutoff. -/
theorem exists_cutoff_radii {R₀ r : ℝ} (hR₀ : 0 ≤ R₀) (h : R₀ < r) :
    ∃ ρ c : ℝ, 0 ≤ ρ ∧ R₀ < ρ ∧ ρ < c ∧ c < r :=
  ⟨R₀ + (r - R₀) / 3, R₀ + 2 * (r - R₀) / 3, by linarith, by linarith, by linarith, by linarith⟩

/-! ### The steps of the solution -/

/-- Solution lines 823-832 (`eq:herecomesthenormal`): for `u` of class `C²` on the annulus and `R₀ < r < R₁`,
`m(r) = avg_r u(0)` has the derivative `m'(r) = (d ω_d r^{d-1})⁻¹ ∫_{∂𝔹(0, r)} ∂u/∂n dS`, that is,
`r^{d-1} m'(r) = (d ω_d)⁻¹ ∫_{∂𝔹(0, r)} ∂u/∂n dS` (the surface integral `sphereIntegralNormalDeriv u r` written on the
unit sphere). The library's `hasDerivAt_sphereAvg` (the first lines of `eq:herecomesthenormal`) is applied to `v = χ u`
(FILL), which agrees with `u` near the spheres `∂𝔹(0, s)`, `s` near `r`. -/
theorem hasDerivAt_sphereAvg_annulus {R₀ R₁ r : ℝ} (hR₀ : 0 ≤ R₀) {u : EucSpace d → ℝ}
    (hu : ContDiffOn ℝ 2 u (annulus d R₀ R₁)) (hr : R₀ < r) (hrR : r < R₁) :
    HasDerivAt (fun s => sphereAvg u 0 s)
      (((d : ℝ) * unitBallVolume d * r ^ (d - 1))⁻¹ * sphereIntegralNormalDeriv u r) r := by
  obtain ⟨ρ, c, hρ0, hR₀ρ, hρc, hcr⟩ := exists_cutoff_radii hR₀ hr
  have hr0 : 0 < r := hρ0.trans_lt (hρc.trans hcr)
  have hv := contDiffOn_extend hR₀ hR₀ρ hρc hu
  have hR' : closedBall (0 : EucSpace d) ((r + R₁) / 2) ⊆ ball 0 R₁ := closedBall_subset_ball (by linarith)
  have key := hasDerivAt_sphereAvg isOpen_ball hR' (hv.of_le (by norm_num)) hr0 (by linarith)
  have heq : (fun s => sphereAvg (extend ρ c u) 0 s) =ᶠ[𝓝 r] fun s => sphereAvg u 0 s := by
    filter_upwards [Ioi_mem_nhds hcr] with s hs
    simp only [sphereAvg]
    congr 1
    funext y
    rw [extend, cutoff_eq_one hρ0 hρc (by rw [norm_zero_add_smul (hρ0.trans (hρc.trans hs).le) y]; exact hs.le),
      one_mul]
  have hfd : ∀ y : sphere (0 : EucSpace d) 1,
      fderiv ℝ (extend ρ c u) ((0 : EucSpace d) + r • (y : EucSpace d)) = fderiv ℝ u (r • (y : EucSpace d)) :=
    fun y => by
      rw [(extend_eventuallyEq hρ0 hρc u (by rw [norm_zero_add_smul hr0.le y]; exact hcr)).fderiv_eq, zero_add]
  have hval : ⨍ y, fderiv ℝ (extend ρ c u) ((0 : EucSpace d) + r • (y : EucSpace d)) (y : EucSpace d)
      ∂(unitSphereMeasure d) =
      ((d : ℝ) * unitBallVolume d * r ^ (d - 1))⁻¹ * sphereIntegralNormalDeriv u r := by
    simp only [hfd]
    have hrd : r ^ (d - 1) ≠ 0 := (pow_pos hr0 _).ne'
    rw [average_eq, unitSphereMeasure_real_univ, smul_eq_mul, sphereIntegralNormalDeriv,
      mul_inv ((d : ℝ) * unitBallVolume d) (r ^ (d - 1)), mul_assoc, inv_mul_cancel_left₀ hrd]
  exact (key.congr_of_eventuallyEq heq.symm).congr_deriv hval

/-- Solution lines 833-842, "by the divergence theorem": the divergence theorem on the annulus (cited at line 833; not
in the library or Mathlib): FILL, proved from the library's ball version
`DivergenceBall.setIntegral_ball_zero_laplacian` applied to `v = χ u`: for `u` of class `C²` on the annulus and
`R₀ < r₁ < r₂ < R₁`,
`∫_{𝔹(0, r₂) ∖ 𝔹̄(0, r₁)} Δu = ∫_{∂𝔹(0, r₂)} ∂u/∂n dS - ∫_{∂𝔹(0, r₁)} ∂u/∂n dS`. -/
theorem setIntegral_annulus_laplacian (hd : 1 ≤ d) {R₀ R₁ r₁ r₂ : ℝ} (hR₀ : 0 ≤ R₀) {u : EucSpace d → ℝ}
    (hu : ContDiffOn ℝ 2 u (annulus d R₀ R₁)) (h₁ : R₀ < r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ < R₁) :
    ∫ z in ball (0 : EucSpace d) r₂ \ closedBall 0 r₁, euclLaplacian d u z =
      sphereIntegralNormalDeriv u r₂ - sphereIntegralNormalDeriv u r₁ := by
  haveI := nontrivial_eucSpace hd
  obtain ⟨ρ, c, hρ0, hR₀ρ, hρc, hcr⟩ := exists_cutoff_radii hR₀ h₁
  have hc0 : 0 < c := hρ0.trans_lt hρc
  have hr₁0 : 0 < r₁ := hc0.trans hcr
  have hv := contDiffOn_extend hR₀ hR₀ρ hρc hu
  have hR' : closedBall (0 : EucSpace d) ((r₂ + R₁) / 2) ⊆ ball 0 R₁ := closedBall_subset_ball (by linarith)
  have k₁ := setIntegral_ball_zero_laplacian hd isOpen_ball hR' hv hr₁0 (by linarith)
  have k₂ := setIntegral_ball_zero_laplacian hd isOpen_ball hR' hv (hr₁0.trans h₁₂) (by linarith)
  -- the fluxes of `v` and `u` through the spheres `∂𝔹(0, s)`, `s > c`, agree
  have hflux : ∀ s, c < s → sphereIntegralNormalDeriv (extend ρ c u) s = sphereIntegralNormalDeriv u s :=
    fun s hs => by
      unfold sphereIntegralNormalDeriv
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hy : c < ‖s • (y : EucSpace d)‖ := by
        rw [norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs, abs_of_pos (hc0.trans hs)]
        exact hs
      simp only [(extend_eventuallyEq hρ0 hρc u hy).fderiv_eq]
  -- `Δv = Δu` off `𝔹̄(0, c)`
  have hlap : ∀ z : EucSpace d, c < ‖z‖ → euclLaplacian d (extend ρ c u) z = euclLaplacian d u z :=
    fun z hz => by
      unfold euclLaplacian
      rw [((extend_eventuallyEq hρ0 hρc u hz).iteratedFDeriv ℝ 2).eq_of_nhds]
  have hint : IntegrableOn (euclLaplacian d (extend ρ c u)) (closedBall 0 r₂) :=
    ((continuousOn_euclLaplacian isOpen_ball hv).mono (closedBall_subset_ball (by linarith))).integrableOn_compact
      (isCompact_closedBall _ _)
  have hae : (closedBall (0 : EucSpace d) r₁ : Set (EucSpace d)) =ᵐ[volume] ball 0 r₁ := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [closedBall_sdiff_ball]
      exact Measure.addHaar_sphere volume 0 r₁
    · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]
  calc ∫ z in ball (0 : EucSpace d) r₂ \ closedBall 0 r₁, euclLaplacian d u z
      = ∫ z in ball (0 : EucSpace d) r₂ \ closedBall 0 r₁, euclLaplacian d (extend ρ c u) z := by
        refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) fun z hz => (hlap z ?_).symm
        have h := hz.2
        rw [mem_closedBall_zero_iff, not_le] at h
        exact hcr.trans h
    _ = (∫ z in ball (0 : EucSpace d) r₂, euclLaplacian d (extend ρ c u) z) -
          ∫ z in closedBall (0 : EucSpace d) r₁, euclLaplacian d (extend ρ c u) z := by
        rw [eq_sub_iff_add_eq, ← setIntegral_union disjoint_sdiff_left measurableSet_closedBall
          (hint.mono_set (sdiff_subset.trans ball_subset_closedBall))
          (hint.mono_set (closedBall_subset_closedBall h₁₂.le)), sdiff_union_of_subset (closedBall_subset_ball h₁₂)]
    _ = (∫ z in ball (0 : EucSpace d) r₂, euclLaplacian d (extend ρ c u) z) -
          ∫ z in ball (0 : EucSpace d) r₁, euclLaplacian d (extend ρ c u) z := by
        rw [setIntegral_congr_set hae]
    _ = sphereIntegralNormalDeriv u r₂ - sphereIntegralNormalDeriv u r₁ := by
        rw [k₁, k₂, hflux r₂ (hcr.trans h₁₂), hflux r₁ hcr]

/-- Solution lines 823-842: if moreover `Δu ≥ 0` on the annulus, then `r^{d-1} m'(r)` is nondecreasing on `(R₀, R₁)`:
`r₂^{d-1} m'(r₂) - r₁^{d-1} m'(r₁) = (d ω_d)⁻¹ ∫_{𝔹(0, r₂) ∖ 𝔹̄(0, r₁)} Δu ≥ 0`. -/
theorem monotoneOn_pow_mul_deriv (hd : 1 ≤ d) {R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀) {u : EucSpace d → ℝ}
    (hu : ContDiffOn ℝ 2 u (annulus d R₀ R₁)) (hΔ : ∀ z ∈ annulus d R₀ R₁, 0 ≤ euclLaplacian d u z) :
    MonotoneOn (fun r => r ^ (d - 1) * deriv (fun s => sphereAvg u 0 s) r) (Ioo R₀ R₁) := by
  have key : ∀ r ∈ Ioo R₀ R₁, r ^ (d - 1) * deriv (fun s => sphereAvg u 0 s) r =
      ((d : ℝ) * unitBallVolume d)⁻¹ * sphereIntegralNormalDeriv u r := fun r hr => by
    rw [(hasDerivAt_sphereAvg_annulus hR₀ hu hr.1 hr.2).deriv]
    have hrd : r ^ (d - 1) ≠ 0 := (pow_pos (hR₀.trans_lt hr.1) _).ne'
    calc r ^ (d - 1) * (((d : ℝ) * unitBallVolume d * r ^ (d - 1))⁻¹ * sphereIntegralNormalDeriv u r)
        = ((d : ℝ) * unitBallVolume d)⁻¹ * sphereIntegralNormalDeriv u r * (r ^ (d - 1) * (r ^ (d - 1))⁻¹) := by
          rw [mul_inv]
          ring
      _ = ((d : ℝ) * unitBallVolume d)⁻¹ * sphereIntegralNormalDeriv u r := by
          rw [mul_inv_cancel₀ hrd, mul_one]
  intro r₁ h₁ r₂ h₂ h12
  show r₁ ^ (d - 1) * deriv (fun s => sphereAvg u 0 s) r₁ ≤ r₂ ^ (d - 1) * deriv (fun s => sphereAvg u 0 s) r₂
  rw [key r₁ h₁, key r₂ h₂]
  rcases h12.eq_or_lt with h | h
  · rw [h]
  have hnonneg : 0 ≤ ∫ z in ball (0 : EucSpace d) r₂ \ closedBall 0 r₁, euclLaplacian d u z := by
    refine setIntegral_nonneg (measurableSet_ball.diff measurableSet_closedBall) fun z hz => hΔ z ?_
    have h1 := hz.2
    rw [mem_closedBall_zero_iff, not_le] at h1
    exact mem_annulus.2 ⟨h₁.1.trans h1, (mem_ball_zero_iff.1 hz.1).trans h₂.2⟩
  rw [setIntegral_annulus_laplacian hd hR₀ hu h₁.1 h h₂.2] at hnonneg
  have hpos : 0 ≤ ((d : ℝ) * unitBallVolume d)⁻¹ :=
    inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (GreenContinuum.unitBallVolume_pos d).le)
  exact mul_le_mul_of_nonneg_left (by linarith) hpos

end LaplacianGrowth.Continuum.ExercisesConvexity
