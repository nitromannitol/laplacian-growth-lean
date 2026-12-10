import LaplacianGrowth.Continuum.AllBalls
import LaplacianGrowth.Continuum.HarmonicSmooth
import Mathlib.Analysis.Convolution

/-!
# A harmonic function equals its convolution with a radial mollifier (Exercise `x.harmonic-polynomial-growth`, step 1)

Book: `chapter-continuous-potential-theory.tex`, Exercise `x.harmonic-polynomial-growth` (line 2604); solution in
`chapter-solutions.tex`, lines 1025-1048 (book pin `65beea4`). This file has lines 1026-1033: "Let `η` be a smooth radial
function supported in `𝔹(0,1)` with integral `1`, and for `R > 0` let `η_R(x) = R^{-d} η(x/R)`. By the spherical mean value
equality and integration in spherical shells, `h = h * η_R`."

`η` is the library mollifier `mollifier d` (smooth, `η(y) = V(|y|)`, zero for `|y| ≥ 1`, integral `1`), and `η_R` is
`mollifierScaled d R`, which is `R^{-d} η(y/R)` by definition, with radial profile `mollifierProfile d R`
(`mollifierScaled_eq`). The convolution is Mathlib's, `(h * g)(x) = ∫ h(y) g(x - y) dy`.

* `integral_sphere_mul_mollifierScaled`: on the sphere of radius `ρ > 0` about `x`, `∫_S h(x + ρω) η_R(ρω) dS(ω) =
  V_R(ρ) d ω_d h(x)` (the spherical mean value equality, `AllBalls.sphereAvg_eq_of_isMVHarmonicOn`, `l.allballsmeanvalue`).
* `convolution_mollifierScaled_eq`: integrating in spherical shells (`integral_polar`) gives `(h * η_R)(x) = h(x) ∫ η_R
  = h(x)`.
-/

open MeasureTheory Set Metric

namespace LaplacianGrowth.Continuum.PolyGrowth

variable {d : ℕ}

/-- `η_R` is radial: on the sphere of radius `ρ ≥ 0` it is the value `V_R(ρ)` of its profile (line 1026, "radial"). -/
theorem mollifierScaled_smul_sphere {R : ℝ} (hR : 0 < R) {ρ : ℝ} (hρ : 0 ≤ ρ) (ω : sphere (0 : EucSpace d) 1) :
    mollifierScaled d R (ρ • (ω : EucSpace d)) = mollifierProfile d R ρ := by
  rw [mollifierScaled_eq hR, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hρ]

/-- `η_R` is even: `η_R(-z) = η_R(z)` (it is radial). -/
theorem mollifierScaled_neg {R : ℝ} (hR : 0 < R) (z : EucSpace d) :
    mollifierScaled d R (-z) = mollifierScaled d R z := by
  rw [mollifierScaled_eq hR, mollifierScaled_eq hR, norm_neg]

/-- The spherical mean value equality on one shell (lines 1028-1029): for `h` harmonic in `ℝ^d` and `ρ > 0`,
`∫_S h(x + ρω) η_R(ρω) dS(ω) = V_R(ρ) · d ω_d · h(x)`, since `η_R` is constant on the sphere and
`avg_ρ h(x) = h(x)` (`AllBalls.sphereAvg_eq_of_isMVHarmonicOn`, `l.allballsmeanvalue`). -/
theorem integral_sphere_mul_mollifierScaled (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn univ h)
    (x : EucSpace d) {R : ℝ} (hR : 0 < R) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ ω, h (x + ρ • (ω : EucSpace d)) * mollifierScaled d R (ρ • (ω : EucSpace d)) ∂(unitSphereMeasure d) =
      mollifierProfile d R ρ * ((d * unitBallVolume d) * h x) := by
  have hc : ∀ ω : sphere (0 : EucSpace d) 1,
      h (x + ρ • (ω : EucSpace d)) * mollifierScaled d R (ρ • (ω : EucSpace d)) =
        mollifierProfile d R ρ * h (x + ρ • (ω : EucSpace d)) := fun ω => by
    rw [mollifierScaled_smul_sphere hR hρ.le ω, mul_comm]
  simp_rw [hc]
  rw [integral_const_mul, integral_sphere_eq_mul_sphereAvg hd,
    AllBalls.sphereAvg_eq_of_isMVHarmonicOn hd isOpen_univ hh (subset_univ (closedBall x ρ)) hρ le_rfl]

/-- The sphere integral of `η_R` itself: `∫_S η_R(ρω) dS(ω) = V_R(ρ) · d ω_d` for `ρ > 0`. -/
theorem integral_sphere_mollifierScaled {R : ℝ} (hR : 0 < R) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ ω, mollifierScaled d R (ρ • (ω : EucSpace d)) ∂(unitSphereMeasure d) =
      mollifierProfile d R ρ * (d * unitBallVolume d) := by
  have hc : ∀ ω : sphere (0 : EucSpace d) 1, mollifierScaled d R (ρ • (ω : EucSpace d)) = mollifierProfile d R ρ :=
    fun ω => mollifierScaled_smul_sphere hR hρ.le ω
  simp_rw [hc]
  rw [integral_const, smul_eq_mul, unitSphereMeasure_real_univ, mul_comm]

/-- Solution of `x.harmonic-polynomial-growth`, lines 1028-1033: "By the spherical mean value equality and integration in
spherical shells, `h = h * η_R`." For `h` harmonic in `ℝ^d` (`d ≥ 1`) and `R > 0`, `(h * η_R)(x) = h(x)`.

FILL: the change of variables `y = x + z` and `η_R(-z) = η_R(z)` bring the convolution to `∫ h(x + z) η_R(z) dz`, which is
integrable (`h` is continuous, `t.harmonicsmooth`, and `η_R` continuous with compact support). Then integration in
spherical shells (`integral_polar`) and the spherical mean value equality on each shell
(`integral_sphere_mul_mollifierScaled`) give `h(x) ∫_0^∞ ρ^{d-1} V_R(ρ) d ω_d dρ`, and the same shells for `η_R` alone
(`integral_sphere_mollifierScaled`) show that this is `h(x) ∫ η_R = h(x)` (`integral_mollifierScaled`). -/
theorem convolution_mollifierScaled_eq (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn univ h)
    {R : ℝ} (hR : 0 < R) (x : EucSpace d) :
    convolution h (mollifierScaled d R) (ContinuousLinearMap.mul ℝ ℝ) volume x = h x := by
  have hcont : Continuous h := contDiffOn_univ.1 (hh.contDiffOn hd) |>.continuous
  -- the change of variables `y = x + z`
  have hconv : convolution h (mollifierScaled d R) (ContinuousLinearMap.mul ℝ ℝ) volume x =
      ∫ z, h (x + z) * mollifierScaled d R z := by
    rw [convolution_mul, ← integral_add_left_eq_self _ x]
    congr 1
    funext z
    rw [show x - (x + z) = -z by abel, mollifierScaled_neg hR]
  -- integrability of `z ↦ h(x + z) η_R(z)` and of `η_R`
  have hηc : Continuous (mollifierScaled d R) := (contDiff_mollifierScaled d R).continuous
  have hFint : Integrable fun z => h (x + z) * mollifierScaled d R z := by
    refine Continuous.integrable_of_hasCompactSupport ((hcont.comp (continuous_const.add continuous_id)).mul hηc) ?_
    exact (hasCompactSupport_mollifierScaled hR).mul_left
  have hηint : Integrable (mollifierScaled d R) :=
    hηc.integrable_of_hasCompactSupport (hasCompactSupport_mollifierScaled hR)
  -- integration in spherical shells
  obtain ⟨-, hpolF⟩ := integral_polar hd hFint
  obtain ⟨-, hpolη⟩ := integral_polar hd hηint
  have hshellF : ∀ ρ ∈ Ioi (0 : ℝ), ρ ^ (d - 1) * ∫ ω, h (x + ρ • (ω : EucSpace d)) *
      mollifierScaled d R (ρ • (ω : EucSpace d)) ∂(unitSphereMeasure d) =
        h x * (ρ ^ (d - 1) * ∫ ω, mollifierScaled d R (ρ • (ω : EucSpace d)) ∂(unitSphereMeasure d)) := by
    intro ρ hρ
    rw [integral_sphere_mul_mollifierScaled hd hh x hR hρ, integral_sphere_mollifierScaled hR hρ]
    ring
  rw [hconv, hpolF, setIntegral_congr_fun measurableSet_Ioi hshellF, integral_const_mul, ← hpolη,
    integral_mollifierScaled hR, mul_one]

end LaplacianGrowth.Continuum.PolyGrowth
