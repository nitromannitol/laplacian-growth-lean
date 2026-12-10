import LaplacianGrowth.Continuum.DivergenceBall
import LaplacianGrowth.Continuum.HarmonicSmooth
import LaplacianGrowth.Potential.GreenZd
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# `l.equivalentdefs` and the bridge of line 375 (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Lemma `l.equivalentdefs` (lines 338-369): for `Ω ⊂ ℝ^d` open and `u ∈ C²(Ω)`, `u` is superharmonic in `Ω` (Definition
`d.superharmonic`, the mean value inequality) if and only if `Δu ≤ 0` in `Ω`. Then the remark of line 375: by
`t.harmonicsmooth`, a function on `Ω` is harmonic (Definition `d.harmonic`, the mean value property) if and only if it is in
`C²(Ω)` with vanishing Laplacian (the library's `IsHarmonicR`).

The proof is the book's, in the book's order. The derivative of the spherical averages (lines 343-353,
`eq:herecomesthenormal` and the divergence theorem) is `hasDerivAt_sphereAvg_eq_ballAvg_laplacian`
(`Continuum/DivergenceBall.lean`): `d/dr avg_r u(x) = (r/d) ⨍_{𝔹(x, r)} Δu` for `0 < r < s`, `cball(x, s) ⊂ Ω`; the limit
`avg_r u(x) → u(x)` (line 354) is `tendsto_sphereAvg` with `sphereAvg_zero`; the mixture of spheres (eq. `mixtureofspheres`,
lines 327-333) enters through `ballAvg_le_of_sphereAvg_le` and `lt_ballAvg_of_lt_sphereAvg` (`Continuum/SphereAverage.lean`).

Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* `continuousOn_euclLaplacian` (line 357, "since `Δu` is continuous": `u ∈ C²(Ω)`).
* `continuousOn_sphereAvg_Ico` (lines 343-354): `r ↦ avg_r u(x)` is continuous on `[0, s)` for `cball(x, s) ⊂ Ω`, with
  value `u(x)` at `r = 0` (differentiable for `0 < r < s`, and `avg_r u(x) → u(x)` as `r ↓ 0`).
* `strictMonoOn_sphereAvg_of_laplacian_pos` (lines 359-360): `Δu > 0` on `𝔹(x, s)` makes `avg_r u(x)` strictly increasing
  (here on `[0, s)`, which contains `r = 0` with the value `u(x)`; the book writes `0 < r ≤ s` and uses the value at `0`
  through line 354).
* `antitoneOn_sphereAvg_of_laplacian_nonpos` (lines 364-365): `Δu ≤ 0` makes `avg_r u(x)` weakly decreasing in `r`
  whenever `cball(x, r) ⊂ Ω` (on `[0, s)` for `cball(x, s) ⊂ Ω`).
* `exists_lt_ballAvg_of_laplacian_pos` (lines 357-361): if `Δu(x) > 0`, there is `s > 0` with `cball(x, s) ⊂ Ω` and
  `Avg_r u(x) > u(x)` for all `0 < r ≤ s`.
* `ballAvg_le_of_laplacian_nonpos` (lines 364-368): if `Δu ≤ 0` in `Ω` and `cball(y, r) ⊂ Ω`, then `Avg_r u(y) ≤ u(y)`.
* `laplacian_nonpos_of_isSuperharmonicOn` (lines 356-362, `⟹`). FILL: the mean value inequality of
  Definition `d.superharmonic` holds for the balls inside a neighbourhood `W` of `x`; the contradiction is reached with a
  radius `r ≤ s` small enough for `𝔹(x, r) ⊂ W`.
* `isSuperharmonicOn_of_laplacian_nonpos` (lines 363-369, `⟸`). FILL: the neighbourhood of Definition
  `d.superharmonic` is `W = 𝔹(x, ρ)` with `cball(x, ρ) ⊂ Ω`; `u ∈ L¹(W)` since `u` is continuous on the compact `cball(x, ρ)`;
  a ball `𝔹(y, r) ⊂ W` has `cball(y, r) ⊂ cball(x, ρ) ⊂ Ω`; the values of `u` lie in `ℝ ⊂ [-∞, +∞]`, so the average `eBallAvg`
  of Definition `d.superharmonic` is the real average `⨍_{𝔹(y, r)} u`.
* `isSuperharmonicOn_iff_laplacian_nonpos` (`l.equivalentdefs`, lines 338-369).
* `euclLaplacian_neg` (`Δ(-u) = -Δu`) and `IsSuperharmonicAt.isMVHarmonicAt` (if `u` and `-u` are superharmonic at `x`,
  the mean value inequality holds both ways in a common neighbourhood, so `u` is harmonic at `x`): FILL for line 375.
* `isMVHarmonicOn_iff_isHarmonicR` (line 375): `→` by `t.harmonicsmooth` (`C^∞ ⊂ C²`) and `⟹` for `u` and `-u`
  (`IsMVHarmonicOn.isSuperharmonicOn`, `IsMVHarmonicOn.neg`); `←` by `⟸` for `u` and `-u` (`Δu = 0`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum

variable {d : ℕ}

section Laplacian

/-- `Δu` is continuous on `Ω` for `u ∈ C²(Ω)`, `Ω` open (65beea4 line 357, "since `Δu` is continuous"): `Δu` is the sum of
the second derivatives `D(Du)(z)(𝐞_i)(𝐞_i)`, and `D(Du)` is continuous on `Ω`. -/
theorem continuousOn_euclLaplacian {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) : ContinuousOn (euclLaplacian d u) Ω := by
  have hdu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hddu := hdu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have : euclLaplacian d u = fun z => ∑ i, fderiv ℝ (fderiv ℝ u) z (eucBasis d i) (eucBasis d i) :=
    funext (DivergenceBall.euclLaplacian_eq_sum_fderiv_fderiv u)
  rw [this]
  exact continuousOn_finsetSum _ fun i _ =>
    (hddu.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- `Δ(-u) = -Δu` (FILL for 65beea4 line 375). -/
theorem euclLaplacian_neg (u : EucSpace d → ℝ) (x : EucSpace d) :
    euclLaplacian d (fun y => -u y) x = -euclLaplacian d u x := by
  have h : (fun y => -u y) = -u := rfl
  simp only [euclLaplacian, h, iteratedFDeriv_neg_apply, neg_apply,
    Finset.sum_neg_distrib]

end Laplacian

section Monotone

variable {Ω : Set (EucSpace d)} {u : EucSpace d → ℝ} {x : EucSpace d} {s : ℝ}

/-- The spherical averages `r ↦ avg_r u(x)` are continuous on `[0, s)` when `cball(x, s) ⊂ Ω` (65beea4 lines 343-354): they
are differentiable for `0 < r < s` (`hasDerivAt_sphereAvg_eq_ballAvg_laplacian`), and `avg_r u(x) → u(x) = avg_0 u(x)` as
`r → 0` since `u` is continuous (`tendsto_sphereAvg`, `sphereAvg_zero`). -/
theorem continuousOn_sphereAvg_Ico (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hs : 0 < s)
    (hxs : closedBall x s ⊆ Ω) : ContinuousOn (sphereAvg u x) (Ico 0 s) := by
  intro ρ hρ
  rcases hρ.1.eq_or_lt with h0 | hpos
  · subst h0
    have h : ContinuousAt (sphereAvg u x) 0 := by
      rw [ContinuousAt, sphereAvg_zero hd]
      exact tendsto_sphereAvg hd hs (hu.continuousOn.mono hxs)
    exact h.continuousWithinAt
  · exact (hasDerivAt_sphereAvg_eq_ballAvg_laplacian hd hΩ hxs hu hpos hρ.2).continuousAt.continuousWithinAt

/-- (65beea4 lines 364-365) If `Δu ≤ 0` on `𝔹(x, s)` and `cball(x, s) ⊂ Ω`, then `avg_r u(x)` is weakly decreasing in `r`
on `[0, s)`: its derivative `(r/d) ⨍_{𝔹(x, r)} Δu` is `≤ 0` for `0 < r < s`. -/
theorem antitoneOn_sphereAvg_of_laplacian_nonpos (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hs : 0 < s) (hxs : closedBall x s ⊆ Ω) (hΔ : ∀ z ∈ ball x s, euclLaplacian d u z ≤ 0) :
    AntitoneOn (sphereAvg u x) (Ico 0 s) := by
  have hderiv : ∀ ρ ∈ Ioo 0 s,
      HasDerivAt (sphereAvg u x) (ρ / d * ⨍ z in ball x ρ, euclLaplacian d u z) ρ :=
    fun ρ hρ => hasDerivAt_sphereAvg_eq_ballAvg_laplacian hd hΩ hxs hu hρ.1 hρ.2
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 s) (continuousOn_sphereAvg_Ico hd hΩ hu hs hxs) ?_ ?_
  · rw [interior_Ico]
    exact fun ρ hρ => (hderiv ρ hρ).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro ρ hρ
    rw [(hderiv ρ hρ).deriv]
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
    refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hρ.1.le hd0.le) ?_
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 measureReal_nonneg)
      (setIntegral_nonpos measurableSet_ball fun z hz => hΔ z (ball_subset_ball hρ.2.le hz))

/-- (65beea4 lines 359-360) If `Δu > 0` on `𝔹(x, s)` and `cball(x, s) ⊂ Ω`, then `avg_r u(x)` is strictly increasing in `r`
on `[0, s)`: its derivative `(r/d) ⨍_{𝔹(x, r)} Δu` is `> 0` for `0 < r < s`. -/
theorem strictMonoOn_sphereAvg_of_laplacian_pos (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hs : 0 < s) (hxs : closedBall x s ⊆ Ω) (hΔ : ∀ z ∈ ball x s, 0 < euclLaplacian d u z) :
    StrictMonoOn (sphereAvg u x) (Ico 0 s) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 s) (continuousOn_sphereAvg_Ico hd hΩ hu hs hxs) ?_
  rw [interior_Ico]
  intro ρ hρ
  rw [(hasDerivAt_sphereAvg_eq_ballAvg_laplacian hd hΩ hxs hu hρ.1 hρ.2).deriv]
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  refine mul_pos (div_pos hρ.1 hd0) ?_
  have hsub : ball x ρ ⊆ ball x s := ball_subset_ball hρ.2.le
  have hint : IntegrableOn (euclLaplacian d u) (ball x ρ) :=
    (((continuousOn_euclLaplacian hΩ hu).mono ((closedBall_subset_closedBall hρ.2.le).trans hxs)).integrableOn_compact
      (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
  rw [setAverage_eq, smul_eq_mul]
  refine mul_pos (inv_pos.2 ?_) ?_
  · rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume x hρ.1).ne' measure_ball_lt_top.ne
  · rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have h : Function.support (euclLaplacian d u) ∩ ball x ρ = ball x ρ :=
        inter_eq_right.2 fun z hz => (hΔ z (hsub hz)).ne'
      rw [h]
      exact measure_ball_pos volume x hρ.1
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_ball]
      exact .of_forall fun z hz => (hΔ z (hsub hz)).le

end Monotone

section EquivalentDefs

variable {Ω : Set (EucSpace d)} {u : EucSpace d → ℝ}

/-- (65beea4 lines 357-361) If `Δu(x) > 0`, then since `Δu` is continuous there is `s > 0` with `cball(x, s) ⊂ Ω` and
`Δu > 0` on `cball(x, s)`; then `avg_r u(x)` is strictly increasing, so `avg_r u(x) > u(x)`, and by eq. `mixtureofspheres`
`Avg_r u(x) > u(x)` for all `0 < r ≤ s`. -/
theorem exists_lt_ballAvg_of_laplacian_pos (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) {x : EucSpace d}
    (hx : x ∈ Ω) (hpos : 0 < euclLaplacian d u x) :
    ∃ s > 0, closedBall x s ⊆ Ω ∧ ∀ r ∈ Ioc 0 s, u x < ⨍ z in ball x r, u z := by
  -- since `Δu` is continuous, `Δu > 0` and `z ∈ Ω` near `x`
  have hev : ∀ᶠ z in 𝓝 x, 0 < euclLaplacian d u z ∧ z ∈ Ω :=
    (((continuousOn_euclLaplacian hΩ hu).continuousAt (hΩ.mem_nhds hx)).eventually (lt_mem_nhds hpos)).and
      (hΩ.mem_nhds hx)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set s := ε / 2 with hs_def
  have hs : 0 < s := half_pos hε
  have hsε : closedBall x s ⊆ ball x ε := closedBall_subset_ball (half_lt_self hε)
  -- `cball(x, s) ⊂ Ω` and `Δu > 0` on `cball(x, s)`
  have hxs : closedBall x s ⊆ Ω := fun z hz => (hball z (hsε hz)).2
  have hΔ : ∀ z ∈ closedBall x s, 0 < euclLaplacian d u z := fun z hz => (hball z (hsε hz)).1
  -- `avg_ρ u(x)` is strictly increasing on `[0, s)`, with value `u(x)` at `ρ = 0`
  have hmono := strictMonoOn_sphereAvg_of_laplacian_pos hd hΩ hu hs hxs fun z hz => hΔ z (ball_subset_closedBall hz)
  refine ⟨s, hs, hxs, fun r hr => ?_⟩
  -- eq. `mixtureofspheres`: `avg_ρ u(x) > u(x)` for `0 < ρ < r` gives `Avg_r u(x) > u(x)`
  refine lt_ballAvg_of_lt_sphereAvg hd hr.1 (hu.continuousOn.mono ((closedBall_subset_closedBall hr.2).trans hxs))
    fun ρ hρ => ?_
  rw [← sphereAvg_zero hd u x]
  exact hmono ⟨le_rfl, hs⟩ ⟨hρ.1.le, hρ.2.trans_le hr.2⟩ hρ.1

/-- (65beea4 lines 364-368) If `Δu ≤ 0` in `Ω` and `cball(y, r) ⊂ Ω`, then `avg_ρ u(y)` is weakly decreasing for
`0 ≤ ρ < r`, so `avg_ρ u(y) ≤ u(y)`, which implies `Avg_r u(y) ≤ u(y)` by eq. `mixtureofspheres`. -/
theorem ballAvg_le_of_laplacian_nonpos (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hΔ : ∀ z ∈ Ω, euclLaplacian d u z ≤ 0) {y : EucSpace d} {r : ℝ} (hr : 0 < r) (hyr : closedBall y r ⊆ Ω) :
    ⨍ z in ball y r, u z ≤ u y := by
  have hanti := antitoneOn_sphereAvg_of_laplacian_nonpos hd hΩ hu hr hyr fun z hz =>
    hΔ z (hyr (ball_subset_closedBall hz))
  refine ballAvg_le_of_sphereAvg_le hd hr (hu.continuousOn.mono hyr) fun ρ hρ => ?_
  rw [← sphereAvg_zero hd u y]
  exact hanti ⟨le_rfl, hr⟩ ⟨hρ.1.le, hρ.2⟩ hρ.1.le

/-- `l.equivalentdefs`, `⟹` (65beea4 lines 356-362): if `u ∈ C²(Ω)` is superharmonic in `Ω`, then `Δu ≤ 0` in `Ω`. If
`Δu(x) > 0`, then `Avg_r u(x) > u(x)` for all `0 < r ≤ s` (`exists_lt_ballAvg_of_laplacian_pos`), against the mean value
inequality at `x`. FILL: the mean value inequality holds for the balls inside the neighbourhood `W` of
`x` of Definition `d.superharmonic`, so the radius is taken `≤ s` and small enough for `𝔹(x, r) ⊂ W`. -/
theorem laplacian_nonpos_of_isSuperharmonicOn (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hsup : IsSuperharmonicOn Ω (fun x => (u x : EReal))) : ∀ x ∈ Ω, euclLaplacian d u x ≤ 0 := by
  intro x hx
  refine not_lt.1 fun hpos => ?_
  obtain ⟨s, hs, -, hlt⟩ := exists_lt_ballAvg_of_laplacian_pos hd hΩ hu hx hpos
  -- the mean value inequality at `x`, for a ball `𝔹(x, r) ⊂ W` with `r ≤ s`
  obtain ⟨W, hW, -, hmv⟩ := hsup.2 x hx
  obtain ⟨t, ht, htW⟩ := Metric.mem_nhds_iff.1 hW
  have hr : 0 < min s t := lt_min hs ht
  have hle := hmv x (min s t) hr ((ball_subset_ball (min_le_right s t)).trans htW)
  simp only [eBallAvg, EReal.toReal_coe, EReal.coe_le_coe_iff] at hle
  exact absurd hle (not_le.2 (hlt (min s t) ⟨hr, min_le_left s t⟩))

/-- `l.equivalentdefs`, `⟸` (65beea4 lines 363-369): if `u ∈ C²(Ω)` and `Δu ≤ 0` in `Ω`, then `u` is superharmonic in `Ω`:
`Avg_r u(y) ≤ u(y)` whenever `cball(y, r) ⊂ Ω` (`ballAvg_le_of_laplacian_nonpos`). FILL (Definition `d.superharmonic`): the
neighbourhood of `x ∈ Ω` is `W = 𝔹(x, ρ)` with `cball(x, ρ) ⊂ Ω`; `u ∈ L¹(W)` since `u` is continuous on the compact
`cball(x, ρ)`; a ball `𝔹(y, r) ⊂ W` has `cball(y, r) ⊂ cball(x, ρ) ⊂ Ω`; the values `u(y) ∈ ℝ ⊂ [-∞, +∞]` are finite, and
the average `eBallAvg` of the definition is the real average `⨍_{𝔹(y, r)} u`. -/
theorem isSuperharmonicOn_of_laplacian_nonpos (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hΔ : ∀ x ∈ Ω, euclLaplacian d u x ≤ 0) : IsSuperharmonicOn Ω (fun x => (u x : EReal)) := by
  refine ⟨fun x _ => EReal.coe_ne_bot _, fun x hx => ?_⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hρ : 0 < ε / 2 := half_pos hε
  have hcl : closedBall x (ε / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
  refine ⟨ball x (ε / 2), ball_mem_nhds x hρ,
    ⟨.of_forall fun y => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, fun y r hr hyr => ?_⟩
  · simp only [EReal.toReal_coe]
    exact ((hu.continuousOn.mono hcl).integrableOn_compact (isCompact_closedBall x _)).mono_set
      ball_subset_closedBall
  · have hcl' : closedBall y r ⊆ Ω := by
      rw [← closure_ball y hr.ne']
      exact (closure_mono hyr).trans (closure_ball_subset_closedBall.trans hcl)
    simp only [eBallAvg, EReal.toReal_coe, EReal.coe_le_coe_iff]
    exact ballAvg_le_of_laplacian_nonpos hd hΩ hu hΔ hr hcl'

/-- `l.equivalentdefs` (65beea4 lines 338-369): let `Ω ⊂ ℝ^d` be open and `u ∈ C²(Ω)`. Then `u` is superharmonic in `Ω` if
and only if `Δu ≤ 0` in `Ω`. -/
theorem isSuperharmonicOn_iff_laplacian_nonpos (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    IsSuperharmonicOn Ω (fun x => (u x : EReal)) ↔ ∀ x ∈ Ω, euclLaplacian d u x ≤ 0 :=
  ⟨laplacian_nonpos_of_isSuperharmonicOn hd hΩ hu, isSuperharmonicOn_of_laplacian_nonpos hd hΩ hu⟩

end EquivalentDefs

section Bridge

/-- If `u` and `-u` (real valued) are superharmonic at `x`, then `u` is harmonic at `x` (FILL for 65beea4 line 375): in the
intersection of the two neighbourhoods of Definition `d.superharmonic`, the mean value inequality holds for `u` and for
`-u`, that is, `Avg_r u(y) = u(y)`; `u ∈ L¹` there since its values are finite. -/
theorem IsSuperharmonicAt.isMVHarmonicAt {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] {u : E → ℝ} {x : E}
    (h₁ : IsSuperharmonicAt (fun y => (u y : EReal)) x)
    (h₂ : IsSuperharmonicAt (fun y => ((-u y : ℝ) : EReal)) x) : IsMVHarmonicAt u x := by
  obtain ⟨W₁, hW₁, ⟨-, hint⟩, hmv₁⟩ := h₁
  obtain ⟨W₂, hW₂, -, hmv₂⟩ := h₂
  refine ⟨W₁ ∩ W₂, inter_mem hW₁ hW₂, ?_, fun y r hr hsub => ?_⟩
  · simp only [EReal.toReal_coe] at hint
    exact hint.mono_set inter_subset_left
  · have h1 := hmv₁ y r hr (hsub.trans inter_subset_left)
    have h2 := hmv₂ y r hr (hsub.trans inter_subset_right)
    simp only [eBallAvg, EReal.toReal_coe, EReal.coe_le_coe_iff] at h1 h2
    rw [average_neg] at h2
    linarith

/-- The bridge of 65beea4 line 375: "Recalling that harmonic functions are infinitely differentiable
(`t.harmonicsmooth`) we see from `l.equivalentdefs` that a function on `Ω` is harmonic if and only if it is in `C²(Ω)` and
its Laplacian vanishes on `Ω`." `→`: `u ∈ C^∞(Ω) ⊂ C²(Ω)`, and `u`, `-u` are harmonic, hence superharmonic, so
`Δu ≤ 0` and `Δ(-u) = -Δu ≤ 0` by `⟹`. `←`: `Δu = 0 = Δ(-u)`, so `u` and `-u` are superharmonic by `⟸`, and the mean value
inequality for `u` and `-u` is the mean value property of `u` (`IsSuperharmonicAt.isMVHarmonicAt`). -/
theorem isMVHarmonicOn_iff_isHarmonicR (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → ℝ} :
    IsMVHarmonicOn Ω u ↔ IsHarmonicR d Ω u := by
  constructor
  · intro hu
    -- `t.harmonicsmooth`: `u ∈ C^∞(Ω) ⊂ C²(Ω)`
    have h2 : ContDiffOn ℝ 2 u Ω := (hu.contDiffOn hd).of_le (WithTop.coe_le_coe.2 le_top)
    refine ⟨h2, fun x hx => le_antisymm ?_ ?_⟩
    · exact laplacian_nonpos_of_isSuperharmonicOn hd hΩ h2 hu.isSuperharmonicOn x hx
    · have h := laplacian_nonpos_of_isSuperharmonicOn hd hΩ h2.neg hu.neg.isSuperharmonicOn x hx
      rw [euclLaplacian_neg] at h
      linarith
  · rintro ⟨h2, hΔ⟩ x hx
    have hneg : ∀ z ∈ Ω, euclLaplacian d (fun y => -u y) z ≤ 0 := fun z hz => by
      rw [euclLaplacian_neg, hΔ z hz, neg_zero]
    exact IsSuperharmonicAt.isMVHarmonicAt
      ((isSuperharmonicOn_of_laplacian_nonpos hd hΩ h2 fun z hz => (hΔ z hz).le).2 x hx)
      ((isSuperharmonicOn_of_laplacian_nonpos hd hΩ h2.neg hneg).2 x hx)

end Bridge

end LaplacianGrowth.Continuum
