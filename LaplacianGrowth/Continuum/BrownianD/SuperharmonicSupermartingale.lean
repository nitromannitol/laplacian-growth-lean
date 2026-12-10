import LaplacianGrowth.Continuum.BrownianD.GaussianMartingale
import LaplacianGrowth.Continuum.BrownianD.HittingStop
import LaplacianGrowth.Continuum.BrownianD.Mollify

/-!
# The first assertion of `x.brownian-motion-superharmonic-nonnegative`: `f(Z_{t ∧ τ_{∂D}})` is a supermartingale

Book: `chapter-solutions.tex` (pin `65beea4`), solution of `x.brownian-motion-superharmonic-nonnegative`, lines
1313-1316 (the mollification, `BrownianD.Mollify`) and 1336-1344: "Applying `eq:gaussian-martingale` to `f_ε` times a
smooth compactly supported function equal to `1` near `D̄`, stopped at `t ∧ τ_{∂D}`, we find that `f_ε(Z_{t∧τ_{∂D}})`
is a martingale plus `½ ∫_0^{t∧τ_{∂D}} Δf_ε(Z_r) dr`. The latter is nonincreasing in `t`, so `f_ε(Z_{t∧τ_{∂D}})` is a
supermartingale. By uniform convergence we may let `ε ↓ 0` in the supermartingale inequality, which proves the first
assertion."

Objects. Brownian motion in `ℝ^d`: `IsBrownianEuc P Z x`, measurable values `hm`, continuous paths `hcont`; the
filtration `ℱ = Filtration.natural Z fun t => (hm t).stronglyMeasurable`; `τ = hittingAfter Z (frontier D) 0`;
`Z_{t∧τ}` is `stoppedProcess Z τ t`; `f_ε = uEps f ε` (`BrownianD.Mollify`), the cut-off `χ`, `g_ε = f_ε χ`;
`eq:gaussian-martingale` is `GaussianMartingale.martingale_gaussianMartingale`. The supermartingale inequality for an
event `A` of the past at time `s ≤ t` is `∫_A X_t dP ≤ ∫_A X_s dP`.

Steps, in the printed order.
* `martingale_stoppedProcess_gaussianMartingale` (lines 1336-1338): `eq:gaussian-martingale` for `g` stopped at `t ∧ τ`.
* `comp_stoppedProcess_eq` (lines 1338-1340): `g(Z_{t∧τ}) = M_{t∧τ} + ½ ∫_0^{t∧τ} Δg(Z_r) dr`.
* `integral_laplacian_stopped_antitone` (lines 1340-1341): the integral is nonincreasing in `t` (`Δg ≤ 0` on `D̄`).
* `setIntegral_comp_stoppedProcess_le` (lines 1341-1342): the supermartingale inequality for `g(Z_{t∧τ})`.
* `setIntegral_le_of_tendstoUniformlyOn` (lines 1342-1344): `ε ↓ 0` by uniform convergence.
* `supermartingale_stoppedProcess_indicator` (line 1344, "which proves the first assertion"): the first conjunct of the
  frozen statement.
FILL (not printed): `Z_0 = x` almost surely (`ae_eq_start`), so `Z_{t∧τ} ∈ D̄ ⊆ U` almost surely and the indicator
`1_U f` of the frozen statement is `f` there; adaptedness and integrability; `Δg_ε = Δf_ε` where `g_ε = f_ε`
(`euclLaplacian_eq_of_eqOn`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace LaplacianGrowth.Continuum.BrownianD.SuperMart

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.Continuum.GaussianMartingale
  LaplacianGrowth.Continuum.GaussHeat LaplacianGrowth.Continuum.BrownianD.Mollify
  LaplacianGrowth.Continuum.DistributionalSuper

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℝ≥0 → Ω → EucSpace d} {x : EucSpace d}

/-! ### FILLs: the start point, the Laplacian of functions equal on an open set, measurability -/

omit [IsProbabilityMeasure P] in
/-- FILL: Brownian motion started at `x` is at `x` at time `0`, almost surely. -/
theorem ae_eq_start (hZ : IsBrownianEuc P Z x) : ∀ᵐ ω ∂P, Z 0 ω = x := by
  obtain ⟨B, hB, -, hZB⟩ := hZ
  have h : ∀ᵐ ω ∂P, ∀ i, B i 0 ω = 0 :=
    ae_all_iff.2 fun i => (hB i).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [h] with ω hω
  rw [hZB]
  ext i
  simp [hω]

/-- FILL: functions equal on an open set have the same Laplacian there. -/
theorem euclLaplacian_eq_of_eqOn {O : Set (EucSpace d)} (hO : IsOpen O) {g f : EucSpace d → ℝ} (h : EqOn g f O)
    {y : EucSpace d} (hy : y ∈ O) : euclLaplacian d g y = euclLaplacian d f y := by
  have he : g =ᶠ[𝓝 y] f := Filter.eventuallyEq_of_mem (hO.mem_nhds hy) h
  unfold euclLaplacian
  rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- FILL: the stopped path `Z_{t∧τ_{∂D}}` is measurable for the past at time `t`. -/
theorem stronglyMeasurable_stoppedProcess (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (D : Set (EucSpace d)) (t : ℝ≥0) :
    StronglyMeasurable[Filtration.natural Z (fun t => (hm t).stronglyMeasurable) t]
      (stoppedProcess Z (hittingAfter Z (frontier D) 0) t) := by
  have hZp := (Filtration.stronglyAdapted_natural (fun t => (hm t).stronglyMeasurable)).isStronglyProgressive_of_continuous
    hcont
  exact hZp.stronglyAdapted_stoppedProcess
    (isStoppingTime_hittingAfter_natural (fun t => (hm t).stronglyMeasurable) hcont isClosed_frontier) t

theorem measurable_stoppedProcess (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (D : Set (EucSpace d)) (t : ℝ≥0) : Measurable (stoppedProcess Z (hittingAfter Z (frontier D) 0) t) :=
  ((stronglyMeasurable_stoppedProcess hm hcont D t).measurable).mono
    ((Filtration.natural Z (fun t => (hm t).stronglyMeasurable)).le t) le_rfl

/-- A bounded continuous function of the stopped path is integrable. -/
theorem integrable_comp_stoppedProcess (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (D : Set (EucSpace d)) {g : EucSpace d → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) (t : ℝ≥0) :
    Integrable (fun ω => g (stoppedProcess Z (hittingAfter Z (frontier D) 0) t ω)) P :=
  Integrable.of_bound (hg.measurable.comp (measurable_stoppedProcess hm hcont D t)).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _)

/-! ### Lines 1336-1342: `eq:gaussian-martingale` stopped at `t ∧ τ_{∂D}` -/

/-- Lines 1335-1338, "It is bounded on bounded time intervals, so we may stop it at a stopping time. Applying
`eq:gaussian-martingale` to [`g`] ..., stopped at `t ∧ τ_{∂D}`": the stopped process `M_{t∧τ}` is a martingale.
The bound on bounded time intervals is `abs_gaussianMartingale_le` (`|M_r| ≤ C₀ + (t/2) C₁` for `r ≤ t`, where
`|g| ≤ C₀` and `|Δg| ≤ C₁`); optional stopping under that bound is
`BrownianD.martingale_stoppedProcess_hittingAfter_of_bounded`. -/
theorem martingale_stoppedProcess_gaussianMartingale (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) (D : Set (EucSpace d)) {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) :
    Martingale (stoppedProcess (gaussianMartingale g Z) (hittingAfter Z (frontier D) 0))
      (Filtration.natural Z (fun t => (hm t).stronglyMeasurable)) P :=
  martingale_stoppedProcess_hittingAfter_of_bounded (Filtration.stronglyAdapted_natural _) hcont
    isClosed_frontier (martingale_gaussianMartingale hZ hm hcont hg hgc) (continuous_gaussianMartingale hcont hg)
    (fun t => by
      obtain ⟨C₀, hC₀⟩ := exists_bound hg hgc
      obtain ⟨C₁, hC₁⟩ := exists_bound_euclLaplacian hg hgc
      have hC₀' : ∀ y, |g y| ≤ C₀ := fun y => by simpa [Real.norm_eq_abs] using hC₀ y
      have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
      refine ⟨C₀ + (t : ℝ) / 2 * C₁, fun r hr ω => ?_⟩
      have hrt : (r : ℝ) / 2 * C₁ ≤ (t : ℝ) / 2 * C₁ :=
        mul_le_mul_of_nonneg_right (by have : (r : ℝ) ≤ t := hr; linarith) hC₁0
      exact (abs_gaussianMartingale_le hC₀' hC₁ r ω).trans (by linarith))

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- Lines 1338-1340, "we find that `f_ε(Z_{t∧τ_{∂D}})` is a martingale plus `½ ∫_0^{t∧τ_{∂D}} Δf_ε(Z_r) dr`":
`g(Z_{t∧τ}) = M_{t∧τ} + ½ ∫_0^{t∧τ} Δg(Z_r) dr` (for `g = g_ε`, equal to `f_ε` near `D̄`). -/
theorem comp_stoppedProcess_eq (g : EucSpace d → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    g (stoppedProcess Z τ t ω) = stoppedProcess (gaussianMartingale g Z) τ t ω +
      1 / 2 * ∫ r in (0 : ℝ)..((min (t : WithTop ℝ≥0) (τ ω)).untopA : ℝ), euclLaplacian d g (Z r.toNNReal ω) := by
  simp only [stoppedProcess, gaussianMartingale]
  ring

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- Lines 1340-1341, "The latter is nonincreasing in `t`": if `Z_0 ∈ D` and `Δg ≤ 0` on `D̄`, then
`t ↦ ∫_0^{t∧τ} Δg(Z_r) dr` is nonincreasing (`Z_r ∈ D̄` for `r ≤ τ`). -/
theorem integral_laplacian_stopped_antitone {D : Set (EucSpace d)} (hD : IsOpen D) {ω : Ω}
    (hc : Continuous fun t => Z t ω) (h0 : Z 0 ω ∈ D) {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g)
    (hΔ : ∀ y ∈ closure D, euclLaplacian d g y ≤ 0) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ r in (0 : ℝ)..((min (t : WithTop ℝ≥0) (hittingAfter Z (frontier D) 0 ω)).untopA : ℝ),
        euclLaplacian d g (Z r.toNNReal ω) ≤
      ∫ r in (0 : ℝ)..((min (s : WithTop ℝ≥0) (hittingAfter Z (frontier D) 0 ω)).untopA : ℝ),
        euclLaplacian d g (Z r.toNNReal ω) := by
  set τ := hittingAfter Z (frontier D) 0 ω with hτ
  have hne : ∀ u : ℝ≥0, min (u : WithTop ℝ≥0) τ ≠ ⊤ := fun u =>
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hσ : (min (s : WithTop ℝ≥0) τ).untopA ≤ (min (t : WithTop ℝ≥0) τ).untopA :=
    WithTop.untopA_mono (hne t) (min_le_min_right _ (WithTop.coe_le_coe.2 hst))
  have hf : Continuous fun r : ℝ => euclLaplacian d g (Z r.toNNReal ω) :=
    (continuous_euclLaplacian hg).comp (hc.comp continuous_real_toNNReal)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := ((min (s : WithTop ℝ≥0) τ).untopA : ℝ))
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hneg : 0 ≤ ∫ r in ((min (s : WithTop ℝ≥0) τ).untopA : ℝ)..((min (t : WithTop ℝ≥0) τ).untopA : ℝ),
      -euclLaplacian d g (Z r.toNNReal ω) := by
    refine intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hσ) fun u hu => ?_
    have hu0 : (0 : ℝ) ≤ u := le_trans (NNReal.coe_nonneg _) hu.1
    have hut : u.toNNReal ≤ (min (t : WithTop ℝ≥0) τ).untopA := by
      rw [Real.toNNReal_le_iff_le_coe]
      exact hu.2
    have huτ : (u.toNNReal : WithTop ℝ≥0) ≤ τ :=
      ((WithTop.le_untopA_iff (hne t)).1 hut).trans (min_le_right _ _)
    have hmem : Z u.toNNReal ω ∈ closure D := by
      have h := stoppedProcess_hittingAfter_frontier_mem_closure hD hc h0 u.toNNReal
      rwa [stoppedProcess_eq_of_le (τ := hittingAfter Z (frontier D) 0) huτ] at h
    linarith [hΔ _ hmem]
  rw [intervalIntegral.integral_neg] at hneg
  linarith

/-- Lines 1341-1342, "so `f_ε(Z_{t∧τ_{∂D}})` is a supermartingale": for `g ∈ C_c²` with `Δg ≤ 0` on `D̄`, the
supermartingale inequality `∫_A g(Z_{t∧τ}) dP ≤ ∫_A g(Z_{s∧τ}) dP` for `s ≤ t` and `A` in the past at time `s`
(the martingale part has equal set integrals, the integral part decreases).
This is the supermartingale inequality of 1341-1342, the form used at 1342-1344. -/
theorem setIntegral_comp_stoppedProcess_le (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {D : Set (EucSpace d)} (hD : IsOpen D) (hx : x ∈ D)
    {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hΔ : ∀ y ∈ closure D, euclLaplacian d g y ≤ 0) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[Filtration.natural Z (fun t => (hm t).stronglyMeasurable) s] A) :
    ∫ ω in A, g (stoppedProcess Z (hittingAfter Z (frontier D) 0) t ω) ∂P ≤
      ∫ ω in A, g (stoppedProcess Z (hittingAfter Z (frontier D) 0) s ω) ∂P := by
  set τ := hittingAfter Z (frontier D) 0 with hτ
  set Mτ := stoppedProcess (gaussianMartingale g Z) τ with hMτdef
  have hMτ : Martingale Mτ (Filtration.natural Z (fun t => (hm t).stronglyMeasurable)) P :=
    martingale_stoppedProcess_gaussianMartingale hZ hm hcont D hg hgc
  obtain ⟨C, hC'⟩ := exists_bound hg hgc
  have hC : ∀ y, |g y| ≤ C := fun y => by simpa [Real.norm_eq_abs] using hC' y
  have hgY : ∀ u, Integrable (fun ω => g (stoppedProcess Z τ u ω)) P := fun u =>
    integrable_comp_stoppedProcess hm hcont D hg.continuous hC u
  have hdiff : ∀ u, ∫ ω in A, (g (stoppedProcess Z τ u ω) - Mτ u ω) ∂P =
      ∫ ω in A, g (stoppedProcess Z τ u ω) ∂P - ∫ ω in A, Mτ u ω ∂P := fun u =>
    integral_sub (hgY u).integrableOn (hMτ.integrable u).integrableOn
  have hmono : ∫ ω in A, (g (stoppedProcess Z τ t ω) - Mτ t ω) ∂P ≤
      ∫ ω in A, (g (stoppedProcess Z τ s ω) - Mτ s ω) ∂P := by
    refine setIntegral_mono_ae ((hgY t).sub (hMτ.integrable t)).integrableOn
      ((hgY s).sub (hMτ.integrable s)).integrableOn ?_
    filter_upwards [ae_eq_start hZ] with ω hω
    have h0 : Z 0 ω ∈ D := hω ▸ hx
    have ht := comp_stoppedProcess_eq (Z := Z) g τ t ω
    have hs := comp_stoppedProcess_eq (Z := Z) g τ s ω
    have hle := integral_laplacian_stopped_antitone hD (hcont ω) h0 hg hΔ hst
    simp only [hMτdef]
    linarith
  have hmart : ∫ ω in A, Mτ s ω ∂P = ∫ ω in A, Mτ t ω ∂P := hMτ.setIntegral_eq hst hA
  rw [hdiff t, hdiff s, hmart] at hmono
  linarith

/-! ### Lines 1342-1344: `ε ↓ 0` by uniform convergence -/

/-- Lines 1342-1344, "By uniform convergence we may let `ε ↓ 0` in the supermartingale inequality": if
`φ_ε → f` uniformly on `K`, the stopped values lie in `K` almost surely, and the inequality
`∫_A φ_ε(Y_t) ≤ ∫_A φ_ε(Y_s)` holds for all small `ε`, then `∫_A f(Y_t) ≤ ∫_A f(Y_s)`. -/
theorem setIntegral_le_of_tendstoUniformlyOn {φ : ℝ → EucSpace d → ℝ} {f : EucSpace d → ℝ}
    {K : Set (EucSpace d)} (hunif : TendstoUniformlyOn φ f (𝓝[>] (0 : ℝ)) K) {Ys Yt : Ω → EucSpace d}
    (hYs : ∀ᵐ ω ∂P, Ys ω ∈ K) (hYt : ∀ᵐ ω ∂P, Yt ω ∈ K) (A : Set Ω)
    (hfs : Integrable (fun ω => f (Ys ω)) P) (hft : Integrable (fun ω => f (Yt ω)) P)
    (hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun ω => φ ε (Ys ω)) P ∧ Integrable (fun ω => φ ε (Yt ω)) P ∧
      ∫ ω in A, φ ε (Yt ω) ∂P ≤ ∫ ω in A, φ ε (Ys ω) ∂P) :
    ∫ ω in A, f (Yt ω) ∂P ≤ ∫ ω in A, f (Ys ω) ∂P := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hη : 0 < δ / 2 := by positivity
  obtain ⟨ε, hεu, hφs, hφt, hle⟩ := ((Metric.tendstoUniformlyOn_iff.1 hunif (δ / 2) hη).and hev).exists
  have hPA : P.real A ≤ 1 := measureReal_le_one
  have hPA0 : 0 ≤ P.real A := measureReal_nonneg
  have h1 : ∫ ω in A, f (Yt ω) ∂P ≤ ∫ ω in A, (φ ε (Yt ω) + δ / 2) ∂P := by
    refine setIntegral_mono_ae hft.integrableOn (hφt.add (integrable_const _)).integrableOn ?_
    filter_upwards [hYt] with ω hω
    have := hεu (Yt ω) hω
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have h2 : ∫ ω in A, (φ ε (Ys ω) + δ / 2) ∂P ≤ ∫ ω in A, (f (Ys ω) + δ) ∂P := by
    refine setIntegral_mono_ae (hφs.add (integrable_const _)).integrableOn
      (hfs.add (integrable_const _)).integrableOn ?_
    filter_upwards [hYs] with ω hω
    have := hεu (Ys ω) hω
    rw [Real.dist_eq, abs_lt] at this
    linarith
  rw [integral_add hφt.integrableOn (integrable_const _), setIntegral_const] at h1
  rw [integral_add hφs.integrableOn (integrable_const _), setIntegral_const,
    integral_add hfs.integrableOn (integrable_const _), setIntegral_const] at h2
  simp only [smul_eq_mul] at h1 h2
  nlinarith

/-! ### Line 1344: the first assertion -/

/-- Line 1344, "which proves the first assertion" (`x.brownian-motion-superharmonic-nonnegative`, first conjunct of
the frozen statement, with its hypotheses; connectedness of `D` is not used): for `f` continuous and superharmonic on
an open `U ⊇ D̄`, `D` open and bounded, and Brownian motion `Z` in `ℝ^d` started at `x ∈ D`, the process
`1_U f(Z_{t∧τ_{∂D}})` is a supermartingale for the natural filtration of `Z`. Lines 1313-1316 give `f_ε`, the
cut-off and the uniform convergence (`Mollify.exists_mollification_cutoff`); the inequality for `g_ε = f_ε χ` is
`setIntegral_comp_stoppedProcess_le`; `ε ↓ 0` is `setIntegral_le_of_tendstoUniformlyOn`. -/
theorem supermartingale_stoppedProcess_indicator (hd : 1 ≤ d) {D : Set (EucSpace d)} (hDo : IsOpen D)
    (_hDc : IsConnected D) (hDb : Bornology.IsBounded D) {U : Set (EucSpace d)} (hU : IsOpen U)
    (hDU : closure D ⊆ U) {f : EucSpace d → ℝ} (hf : ContinuousOn f U)
    (hsup : IsSuperharmonicOn U (fun y => (f y : EReal))) (hx : x ∈ D) (hZ : IsBrownianEuc P Z x)
    (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω) :
    Supermartingale (stoppedProcess (fun t ω => U.indicator f (Z t ω)) (hittingAfter Z (frontier D) 0))
      (Filtration.natural Z fun t => (hm t).stronglyMeasurable) P := by
  classical
  obtain ⟨V, W, ε₀, hε₀, -, -, hDV, hVW, -, -, -, -, hsmooth, hunif, χ, -, -, -, O, hOo, hVO, -, hgε⟩ :=
    exists_mollification_cutoff hd hDb hU hDU hf hsup
  set ℱ := Filtration.natural Z fun t => (hm t).stronglyMeasurable with hℱ
  set τ := hittingAfter Z (frontier D) 0 with hτ
  set X := stoppedProcess (fun t ω => U.indicator f (Z t ω)) τ with hX
  have hDcl : closure D ⊆ closure V := hDV.trans subset_closure
  have hDW : closure D ⊆ W := hDcl.trans hVW
  have hDO : closure D ⊆ O := hDcl.trans hVO
  have hYD : ∀ᵐ ω ∂P, ∀ u, stoppedProcess Z τ u ω ∈ closure D := by
    filter_upwards [ae_eq_start hZ] with ω hω u
    exact stoppedProcess_hittingAfter_frontier_mem_closure hDo (hcont ω) (hω ▸ hx) u
  obtain ⟨K, hK⟩ := hDb.isCompact_closure.exists_bound_of_continuousOn (hf.mono hDU)
  have hind : Measurable (U.indicator f) := by
    rw [← Set.piecewise_eq_indicator]
    exact hf.measurable_piecewise continuousOn_const hU.measurableSet
  have hXeq : ∀ᵐ ω ∂P, ∀ u, X u ω = f (stoppedProcess Z τ u ω) := by
    filter_upwards [hYD] with ω hω u
    exact Set.indicator_of_mem (hDU (hω u)) f
  have hadp : StronglyAdapted ℱ X := fun u =>
    (hind.comp (stronglyMeasurable_stoppedProcess hm hcont D u).measurable).stronglyMeasurable
  have hint : ∀ u, Integrable (X u) P := fun u =>
    Integrable.of_bound ((hadp u).mono (ℱ.le u)).aestronglyMeasurable K (by
      filter_upwards [hXeq, hYD] with ω h1 h2
      rw [h1 u]
      exact hK _ (h2 u))
  have hfY : ∀ u, Integrable (fun ω => f (stoppedProcess Z τ u ω)) P := fun u =>
    (hint u).congr (by filter_upwards [hXeq] with ω h; exact h u)
  have hineq : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      ∫ ω in A, X t ω ∂P ≤ ∫ ω in A, X s ω ∂P := by
    intro s t hst A hA
    have hφ : TendstoUniformlyOn (fun ε y => uEps f ε y * χ y) f (𝓝[>] (0 : ℝ)) (closure D) := by
      refine (hunif.mono hDW).congr ?_
      filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
      exact fun y hy => ((hgε ε hε.1 hε.2).2.2 (hDO hy)).symm
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Integrable (fun ω => uEps f ε (stoppedProcess Z τ s ω) * χ (stoppedProcess Z τ s ω)) P ∧
        Integrable (fun ω => uEps f ε (stoppedProcess Z τ t ω) * χ (stoppedProcess Z τ t ω)) P ∧
        ∫ ω in A, uEps f ε (stoppedProcess Z τ t ω) * χ (stoppedProcess Z τ t ω) ∂P ≤
          ∫ ω in A, uEps f ε (stoppedProcess Z τ s ω) * χ (stoppedProcess Z τ s ω) ∂P := by
      filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
      obtain ⟨hgs, hgc, hgeq⟩ := hgε ε hε.1 hε.2
      have hg2 : ContDiff ℝ 2 (fun y => uEps f ε y * χ y) := hgs.of_le (natCast_le_top 2)
      obtain ⟨C, hC'⟩ := exists_bound hg2 hgc
      have hC : ∀ y, |uEps f ε y * χ y| ≤ C := fun y => by simpa [Real.norm_eq_abs] using hC' y
      have hΔ : ∀ y ∈ closure D, euclLaplacian d (fun y => uEps f ε y * χ y) y ≤ 0 := fun y hy => by
        rw [euclLaplacian_eq_of_eqOn hOo hgeq (hDO hy)]
        exact (hsmooth ε hε.1 hε.2).2.2 y (hDW hy)
      exact ⟨integrable_comp_stoppedProcess hm hcont D hg2.continuous hC s,
        integrable_comp_stoppedProcess hm hcont D hg2.continuous hC t,
        setIntegral_comp_stoppedProcess_le hZ hm hcont hDo hx hg2 hgc hΔ hst hA⟩
    have hmain := setIntegral_le_of_tendstoUniformlyOn hφ (by filter_upwards [hYD] with ω h; exact h s)
      (by filter_upwards [hYD] with ω h; exact h t) A (hfY s) (hfY t) hev
    have ht : ∫ ω in A, X t ω ∂P = ∫ ω in A, f (stoppedProcess Z τ t ω) ∂P :=
      integral_congr_ae (ae_restrict_of_ae (by filter_upwards [hXeq] with ω h; exact h t))
    have hs : ∫ ω in A, X s ω ∂P = ∫ ω in A, f (stoppedProcess Z τ s ω) ∂P :=
      integral_congr_ae (ae_restrict_of_ae (by filter_upwards [hXeq] with ω h; exact h s))
    rw [ht, hs]
    exact hmain
  rw [← neg_neg X]
  refine (submartingale_of_setIntegral_le hadp.neg (fun i => (hint i).neg) fun i j hij A hA => ?_).neg
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
  exact hineq i j hij A hA

end LaplacianGrowth.Continuum.BrownianD.SuperMart
