import LaplacianGrowth.Continuum.EquivalentDefs
import LaplacianGrowth.Continuum.DivergenceBall
import LaplacianGrowth.Continuum.HarmonicSmooth
import LaplacianGrowth.Continuum.SphereAverage

/-!
# `l.allballsmeanvalue`: the mean value equality for all spheres and balls
(`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Lemma `l.allballsmeanvalue` (lines 567-578): if `h` is harmonic in an open set `Ω` and `𝔹̄(x, R) ⊂ Ω`, then for every
`r ∈ (0, R]` we have `h(x) = avg_r h(x) = Avg_r h(x)`. The proof is the book's (text 575-578), in the book's order. Map of the
Lean names to the book (FILL = a step the book leaves to the reader):

* Line 575, "`h` is smooth and `Δh = 0` (by Theorem `t.harmonicsmooth` and Lemma `l.equivalentdefs`)": the bridge
  `isMVHarmonicOn_iff_isHarmonicR` (line 375), which gives `h ∈ C²(Ω)` and `Δh = 0` on `Ω`.
* Lines 576-577, "the calculation `eq:herecomesthenormal` and the divergence theorem show that `avg_r h(x)` has derivative
  zero in `r` for `0 < r ≤ R`": `hasDerivAt_sphereAvg_eq_ballAvg_laplacian` (`d/dr avg_r h(x) = (r/d) ⨍_{𝔹(x, r)} Δh`),
  which is `0` since `Δh = 0`; `hasDerivAt_sphereAvg_of_laplacian_eq_zero`. FILL (the endpoint `r = R`): the derivative
  lemmas want `r < R'` with `𝔹̄(x, R') ⊂ Ω`; since `Ω` is open and `𝔹̄(x, R)` is compact there is `R' > R` with
  `𝔹̄(x, R') ⊂ Ω` (`exists_lt_closedBall_subset`), and the derivative is zero on `(0, R')`.
* Lines 577-578, "Since it tends to `h(x)` as `r ↓ 0`, we have `avg_r h(x) = h(x)`": `tendsto_sphereAvg_nhdsGT`
  (`avg_r h(x) → h(x)`) and the constancy of `r ↦ avg_r h(x)` on `(0, R')` (zero derivative on an interval; FILL), so the
  constant is the limit `h(x)`: `sphereAvg_eq_of_isMVHarmonicOn`.
* Line 578, "The equality for `Avg_r h` now follows from `eq:mixtureofspheres`": `ballAvg_eq_of_isMVHarmonicOn`
  (`ballAvg_eq_mixtureOfSpheres`, `∫_0^r ρ^{d-1} dρ = r^d/d`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.AllBalls

variable {d : ℕ}

/-- FILL (line 577, the endpoint `r = R`): if `Ω` is open and `𝔹̄(x, R) ⊂ Ω` (`R ≥ 0`), then `𝔹̄(x, R') ⊂ Ω` for some
`R' > R`. The closed ball is compact, so a closed neighbourhood of it lies in `Ω`. -/
theorem exists_lt_closedBall_subset {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {x : EucSpace d} {R : ℝ} (hR : 0 ≤ R)
    (hxR : closedBall x R ⊆ Ω) : ∃ R' : ℝ, R < R' ∧ closedBall x R' ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x R).exists_cthickening_subset_open hΩ hxR
  refine ⟨δ + R, by linarith, ?_⟩
  rwa [cthickening_closedBall hδ.le hR] at hsub

/-- Lines 576-577, "the calculation `eq:herecomesthenormal` and the divergence theorem show that `avg_r h(x)` has derivative
zero in `r`": if `h` is `C²` with `Δh = 0` on an open set `Ω ⊇ 𝔹̄(x, R')`, then `r ↦ avg_r h(x)` has derivative `0` at every
`r ∈ (0, R')`. -/
theorem hasDerivAt_sphereAvg_of_laplacian_eq_zero (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω)
    {h : EucSpace d → ℝ} (hh : IsHarmonicR d Ω h) {x : EucSpace d} {R' : ℝ} (hxR' : closedBall x R' ⊆ Ω) {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 R') : HasDerivAt (sphereAvg h x) 0 ρ := by
  have h1 := hasDerivAt_sphereAvg_eq_ballAvg_laplacian hd hΩ hxR' hh.1 hρ.1 hρ.2
  have hball : ball x ρ ⊆ Ω := ball_subset_closedBall.trans ((closedBall_subset_closedBall hρ.2.le).trans hxR')
  have h0 : ⨍ z in ball x ρ, euclLaplacian d h z = 0 := by
    rw [setAverage_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_ball
      (Eventually.of_forall fun z hz => hh.2 z (hball hz))]
    simp
  rwa [h0, mul_zero] at h1

/-- Lines 577-578, "`avg_r h(x)` has derivative zero in `r` for `0 < r ≤ R`. Since it tends to `h(x)` as `r ↓ 0`, we have
`avg_r h(x) = h(x)`": the spherical average of a function harmonic in an open set `Ω ⊇ 𝔹̄(x, R)` is `h(x)` for
every `r ∈ (0, R]`. FILL: the endpoint `r = R` through `exists_lt_closedBall_subset`; FILL: constancy of `r ↦ avg_r h(x)` on
`(0, R')` from the zero derivative (`IsOpen.is_const_of_deriv_eq_zero`), so that the limit at `r ↓ 0` is its value. -/
theorem sphereAvg_eq_of_isMVHarmonicOn (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {h : EucSpace d → ℝ}
    (hh : IsMVHarmonicOn Ω h) {x : EucSpace d} {R : ℝ} (hxR : closedBall x R ⊆ Ω) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    sphereAvg h x r = h x := by
  obtain ⟨R', hRR', hxR'⟩ := exists_lt_closedBall_subset hΩ (hr.le.trans hrR) hxR
  have hhR := (isMVHarmonicOn_iff_isHarmonicR hd hΩ).1 hh
  have hR'pos : 0 < R' := hr.trans (lt_of_le_of_lt hrR hRR')
  have hderiv : ∀ ρ ∈ Ioo 0 R', HasDerivAt (sphereAvg h x) 0 ρ := fun ρ hρ =>
    hasDerivAt_sphereAvg_of_laplacian_eq_zero hd hΩ hhR hxR' hρ
  have hconst : ∀ s ∈ Ioo 0 R', ∀ t ∈ Ioo 0 R', sphereAvg h x s = sphereAvg h x t := fun s hs t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun ρ hρ => (hderiv ρ hρ).differentiableAt.differentiableWithinAt)
      (fun ρ hρ => (hderiv ρ hρ).deriv) hs ht
  have hrmem : r ∈ Ioo 0 R' := ⟨hr, lt_of_le_of_lt hrR hRR'⟩
  have hev : (fun _ : ℝ => sphereAvg h x r) =ᶠ[𝓝[>] 0] sphereAvg h x := by
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact hconst r hrmem s ⟨hs.1, hs.2.trans hrmem.2⟩
  have hlim : Tendsto (sphereAvg h x) (𝓝[>] 0) (𝓝 (h x)) :=
    tendsto_sphereAvg_nhdsGT hd hR'pos ((hh.contDiffOn hd).continuousOn.mono hxR')
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim

/-- Line 578, "The equality for `Avg_r h` now follows from `eq:mixtureofspheres`": `⨍_{𝔹(x, r)} h = h(x)` for `r ∈ (0, R]`,
from `⨍_{𝔹(x, r)} h = (d/r^d) ∫_0^r ρ^{d-1} avg_ρ h(x) dρ`, `avg_ρ h(x) = h(x)` and `∫_0^r ρ^{d-1} dρ = r^d/d`. -/
theorem ballAvg_eq_of_isMVHarmonicOn (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {h : EucSpace d → ℝ}
    (hh : IsMVHarmonicOn Ω h) {x : EucSpace d} {R : ℝ} (hxR : closedBall x R ⊆ Ω) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ⨍ y in ball x r, h y = h x := by
  have hcont : ContinuousOn h (closedBall x r) :=
    (hh.contDiffOn hd).continuousOn.mono ((closedBall_subset_closedBall hrR).trans hxR)
  rw [ballAvg_eq_mixtureOfSpheres hd hr hcont]
  have hcongr : ∫ ρ in Ioo 0 r, ρ ^ (d - 1) * sphereAvg h x ρ = ∫ ρ in Ioo 0 r, ρ ^ (d - 1) * h x :=
    setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => by
      show ρ ^ (d - 1) * sphereAvg h x ρ = ρ ^ (d - 1) * h x
      rw [sphereAvg_eq_of_isMVHarmonicOn hd hΩ hh hxR hρ.1 (hρ.2.le.trans hrR)]
  rw [hcongr, integral_mul_const, integral_Ioo_pow_pred hd r hr.le]
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  have hrd : r ^ d ≠ 0 := (pow_pos hr d).ne'
  field_simp

end LaplacianGrowth.Continuum.AllBalls
