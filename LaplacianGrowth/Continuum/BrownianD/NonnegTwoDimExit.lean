import LaplacianGrowth.Continuum.BrownianD.NonnegTwoDimAnnulus
import LaplacianGrowth.Continuum.BrownianD.GaussianMartingale
import LaplacianGrowth.Continuum.BrownianD.Mollify
import LaplacianGrowth.Potential.LaplacianRadial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# `l.superharmonic-nonnegative-two-dimensions` by Brownian motion: the exit time of a disk (step 2)

Solution of `x.brownian-motion-superharmonic-nonnegative`, `chapter-solutions.tex` (pin 65beea4), lines 1350-1355:
"the exit time `τ` of `𝔹(y,R)`, which is almost surely finite. Indeed, applying `eq:gaussian-martingale` to `|z-y|²`
times a smooth compactly supported function equal to `1` near `𝔹̄(y,R)`, stopped at `t∧τ`, gives
`2 E_x[t∧τ] = E_x|Z_{t∧τ}-y|² - |x-y|² ≤ R²`, so `E_x τ ≤ R²/2` by monotone convergence."

* "`|z-y|²` times a smooth compactly supported function equal to `1` near `𝔹̄(y,R)`": `exists_norm_sub_sq_cutoff`
  (the cut-off is `Mollify.exists_cutoff`); on `𝔹̄(y,R)` it equals `|z-y|²` and its Laplacian is `2d = 4`.
* "applying `eq:gaussian-martingale` ..., stopped at `t∧τ`": `stopped_gaussianMartingale_eq` (on each path,
  `M_{t∧τ} = |Z_{t∧τ}-y|² - 2(t∧τ)`), `integral_stopped_gaussianMartingale` (`E M_{t∧τ} = E M_0 = |x-y|²`, from
  `martingale_gaussianMartingale` and, under the bound on bounded time intervals of lines 1335-1336,
  `martingale_stoppedProcess_gaussianMartingale_ball`).
* "gives `2 E_x[t∧τ] = E_x|Z_{t∧τ}-y|² - |x-y|² ≤ R²`": `two_mul_integral_minExit_eq`.
* "so `E_x τ ≤ R²/2` by monotone convergence": `lintegral_iSup_minExit_le` (`τ = sup_n (n∧τ)`), and the almost sure
  finiteness (lines 1350-1351): `ae_exit_ne_top`.

`t∧τ` is `minExit Z y R t ω = (min t τ(ω)).untopA` (a real number); `Z_{t∧τ}` is Mathlib's `stoppedProcess Z τ t`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.BrownianD

open GaussianMartingale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {y : EucSpace 2} {R : ℝ}

/-! ### The function `|z-y|²` times a cut-off (lines 1352-1353) -/

/-- Lines 1352-1353, "`|z-y|²` times a smooth compactly supported function equal to `1` near `𝔹̄(y,R)`": a `C²`
compactly supported `g` with `g(z) = |z-y|²` and `Δg(z) = 4` (`= 2d`, `d = 2`) on `𝔹̄(y,R)`. The cut-off `χ` is
`Mollify.exists_cutoff` (equal to `1` on an open set `O ⊇ 𝔹̄(y,R)`); `Δ(|z-y|²) = 2d` is
`LaplacianRadial.euclLaplacian_comp_sq`; FILL: `Δg = Δ(|z-y|²)` on `O`, as the two functions agree near each point. -/
theorem exists_norm_sub_sq_cutoff (y : EucSpace 2) (R : ℝ) :
    ∃ g : EucSpace 2 → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      ∀ z ∈ closedBall y R, g z = ‖z - y‖ ^ 2 ∧ euclLaplacian 2 g z = 4 := by
  obtain ⟨χ, hχ, hχc, -, O, hO, hKO, hχ1⟩ := Mollify.exists_cutoff (isCompact_closedBall y R)
    (isOpen_ball (x := y) (ε := R + 1)) (closedBall_subset_ball (by linarith))
  have hsq : ContDiff ℝ 2 fun z : EucSpace 2 => ‖z - y‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have h2 := DistributionalSuper.natCast_le_top 2
  refine ⟨fun z => ‖z - y‖ ^ 2 * χ z, hsq.mul (hχ.of_le h2), hχc.mul_left, fun z hz => ⟨?_, ?_⟩⟩
  · simp [hχ1 (hKO hz)]
  · have heq : (fun z => ‖z - y‖ ^ 2 * χ z) =ᶠ[𝓝 z] fun z => ‖z - y‖ ^ 2 := by
      filter_upwards [hO.mem_nhds (hKO hz)] with w hw
      simp [hχ1 hw]
    have hcongr : euclLaplacian 2 (fun z => ‖z - y‖ ^ 2 * χ z) z = euclLaplacian 2 (fun z => ‖z - y‖ ^ 2) z := by
      unfold euclLaplacian
      rw [(heq.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
    have h := LaplacianRadial.euclLaplacian_comp_sq (d := 2) (f := fun s : ℝ => s) (S := univ) isOpen_univ
      contDiff_id.contDiffOn y z (mem_univ _)
    rw [hcongr, h, deriv_id'']
    simp
    norm_num

/-! ### `t∧τ` -/

/-- `t∧τ` as a real number: `(min t τ(ω)).untopA`, `τ = τ_{∂𝔹(y,R)}` the exit time of `𝔹(y,R)`. -/
def minExit (Z : ℝ≥0 → Ω → EucSpace 2) (y : EucSpace 2) (R : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ((min (t : WithTop ℝ≥0) (hittingAfter Z (frontier (ball y R)) 0 ω)).untopA : ℝ≥0)

omit [MeasurableSpace Ω] in
/-- FILL: `t∧τ` is a finite value of `WithTop ℝ≥0`. -/
theorem coe_untopA_min (t : ℝ≥0) (a : WithTop ℝ≥0) :
    (((min (t : WithTop ℝ≥0) a).untopA : ℝ≥0) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) a :=
  coe_untopA_of_ne_top ((min_le_left _ _).trans_lt (WithTop.coe_lt_top t)).ne

omit [MeasurableSpace Ω] in
/-- FILL: `0 ≤ t∧τ ≤ t`. -/
theorem minExit_le (Z : ℝ≥0 → Ω → EucSpace 2) (t : ℝ≥0) (ω : Ω) : minExit Z y R t ω ≤ t := by
  unfold minExit
  have h' := min_le_left (t : WithTop ℝ≥0) (hittingAfter Z (frontier (ball y R)) 0 ω)
  rw [← coe_untopA_min] at h'
  exact_mod_cast WithTop.coe_le_coe.1 h'

omit [MeasurableSpace Ω] in
/-- FILL: `t∧τ` is nondecreasing in `t`. -/
theorem minExit_mono (Z : ℝ≥0 → Ω → EucSpace 2) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    minExit Z y R s ω ≤ minExit Z y R t ω := by
  unfold minExit
  have h : (((min (s : WithTop ℝ≥0) (hittingAfter Z (frontier (ball y R)) 0 ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤
      (((min (t : WithTop ℝ≥0) (hittingAfter Z (frontier (ball y R)) 0 ω)).untopA : ℝ≥0) : WithTop ℝ≥0) := by
    rw [coe_untopA_min, coe_untopA_min]
    exact min_le_min_right _ (WithTop.coe_le_coe.2 hst)
  exact_mod_cast WithTop.coe_le_coe.1 h

/-- FILL (measurability): `t∧τ` is measurable, `τ` being a stopping time (`IsStoppingTime.measurable'`). -/
theorem measurable_minExit {Z : ℝ≥0 → Ω → EucSpace 2} (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (t : ℝ≥0) : Measurable (minExit Z y R t) := by
  have hτ := (isStoppingTime_hittingAfter_natural (fun t => (hm t).stronglyMeasurable) hc
    (isClosed_frontier : IsClosed (frontier (ball y R)))).measurable'
  exact ((measurable_const.min hτ).untopA).coe_nnreal_real

/-! ### `eq:gaussian-martingale` stopped at `t∧τ` (lines 1351-1353) -/

omit [MeasurableSpace Ω] in
/-- Lines 1351-1353, `eq:gaussian-martingale` for `g` stopped at `t∧τ`, on one path: for a continuous path started in
`𝔹(y,R)`, `M_{t∧τ} = g(Z_{t∧τ}) - ½ ∫_0^{t∧τ} Δg(Z_r) dr = |Z_{t∧τ}-y|² - 2(t∧τ)`. FILL: up to time `t∧τ` the path
stays in `𝔹̄(y,R)` (`stoppedProcess_hittingAfter_frontier_mem_closure`), where `g = |z-y|²` and `Δg = 4`. -/
theorem stopped_gaussianMartingale_eq {g : EucSpace 2 → ℝ}
    (hg : ∀ z ∈ closedBall y R, g z = ‖z - y‖ ^ 2 ∧ euclLaplacian 2 g z = 4) {Z : ℝ≥0 → Ω → EucSpace 2} {ω : Ω}
    (hc : Continuous fun t => Z t ω) (h0 : Z 0 ω ∈ ball y R) (t : ℝ≥0) :
    stoppedProcess (gaussianMartingale g Z) (hittingAfter Z (frontier (ball y R)) 0) t ω =
      ‖stoppedProcess Z (hittingAfter Z (frontier (ball y R)) 0) t ω - y‖ ^ 2 - 2 * minExit Z y R t ω := by
  set τ := hittingAfter Z (frontier (ball y R)) 0 with hτ
  set s : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA with hs
  have hsle : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by
    rw [hs, coe_untopA_min]
    exact min_le_right _ _
  have hmem : ∀ q : ℝ≥0, q ≤ s → Z q ω ∈ closedBall y R := by
    intro q hq
    have h := stoppedProcess_hittingAfter_frontier_mem_closure isOpen_ball hc h0 q
    rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hq).trans hsle)] at h
    exact closure_ball_subset_closedBall h
  have hint : ∫ r in (0 : ℝ)..(s : ℝ), euclLaplacian 2 g (Z r.toNNReal ω) = 4 * s := by
    rw [intervalIntegral.integral_congr (g := fun _ => (4 : ℝ)) ?_, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm]
    intro r hr
    rw [Set.uIcc_of_le (NNReal.coe_nonneg s)] at hr
    exact (hg _ (hmem _ (Real.toNNReal_le_iff_le_coe.2 hr.2))).2
  have hZs : stoppedProcess Z τ t ω = Z s ω := rfl
  show gaussianMartingale g Z s ω = _
  rw [hZs, gaussianMartingale, hint, (hg _ (hmem s le_rfl)).1]
  simp only [minExit, ← hτ, ← hs]
  ring

/-- Lines 1335-1336, "It is bounded on bounded time intervals, so we may stop it at a stopping time", used at
lines 1351-1353 ("stopped at `t∧τ`"): for `g ∈ C²_c`, the process `M` of `eq:gaussian-martingale` stopped at the
exit time `τ` of `𝔹(y,R)` is a martingale. The bound on bounded time intervals is `abs_gaussianMartingale_le`
(`|M_r| ≤ C₀ + (t/2) C₁` for `r ≤ t`); optional stopping under that bound is
`martingale_stoppedProcess_hittingAfter_of_bounded`. -/
theorem martingale_stoppedProcess_gaussianMartingale_ball [IsProbabilityMeasure P] {g : EucSpace 2 → ℝ}
    (hg2 : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) {Z : ℝ≥0 → Ω → EucSpace 2} {x : EucSpace 2}
    (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    Martingale (stoppedProcess (gaussianMartingale g Z) (hittingAfter Z (frontier (ball y R)) 0))
      (Filtration.natural Z (fun t => (hm t).stronglyMeasurable)) P :=
  martingale_stoppedProcess_hittingAfter_of_bounded (Filtration.stronglyAdapted_natural _) hc
    (isClosed_frontier (s := ball y R)) (martingale_gaussianMartingale hZ hm hc hg2 hgc)
    (continuous_gaussianMartingale hc hg2)
    (fun t => by
      obtain ⟨C₀, hC₀⟩ := GaussHeat.exists_bound hg2 hgc
      obtain ⟨C₁, hC₁⟩ := GaussHeat.exists_bound_euclLaplacian hg2 hgc
      have hC₀' : ∀ z, |g z| ≤ C₀ := fun z => by simpa [Real.norm_eq_abs] using hC₀ z
      have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
      refine ⟨C₀ + (t : ℝ) / 2 * C₁, fun r hr ω => ?_⟩
      have hrt : (r : ℝ) / 2 * C₁ ≤ (t : ℝ) / 2 * C₁ :=
        mul_le_mul_of_nonneg_right (by have : (r : ℝ) ≤ t := hr; linarith) hC₁0
      exact (abs_gaussianMartingale_le hC₀' hC₁ r ω).trans (by linarith))

/-- Lines 1351-1353: `E M_{t∧τ} = E M_0 = |x-y|²`. The process `M` of `eq:gaussian-martingale` is a martingale
(`martingale_gaussianMartingale`, `g ∈ C²_c`) with continuous paths, so stopped at the exit time `τ` it is a martingale
(`martingale_stoppedProcess_gaussianMartingale_ball`, via `martingale_stoppedProcess_hittingAfter_of_bounded`); `M_0 = g(Z_0) = g(x) = |x-y|²` almost surely. -/
theorem integral_stopped_gaussianMartingale [IsProbabilityMeasure P] {g : EucSpace 2 → ℝ} (hg2 : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (hg : ∀ z ∈ closedBall y R, g z = ‖z - y‖ ^ 2 ∧ euclLaplacian 2 g z = 4)
    {Z : ℝ≥0 → Ω → EucSpace 2} {x : EucSpace 2} (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (hx : x ∈ ball y R) (t : ℝ≥0) :
    ∫ ω, stoppedProcess (gaussianMartingale g Z) (hittingAfter Z (frontier (ball y R)) 0) t ω ∂P = ‖x - y‖ ^ 2 := by
  have hM := martingale_stoppedProcess_gaussianMartingale_ball (y := y) (R := R) hg2 hgc hZ hm hc
  have h := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  rw [← h]
  have h0 : stoppedProcess (gaussianMartingale g Z) (hittingAfter Z (frontier (ball y R)) 0) 0 =ᵐ[P]
      fun _ => ‖x - y‖ ^ 2 := by
    filter_upwards [hZ.ae_eq_start] with ω hω
    rw [stoppedProcess_eq_of_le (by simp), gaussianMartingale, hω]
    simp [(hg x (ball_subset_closedBall hx)).1]
  rw [integral_congr_ae h0]
  simp

/-- Lines 1353-1354, "gives `2 E_x[t∧τ] = E_x|Z_{t∧τ}-y|² - |x-y|² ≤ R²`": from `E M_{t∧τ} = |x-y|²` and
`M_{t∧τ} = |Z_{t∧τ}-y|² - 2(t∧τ)`. FILL: `t∧τ` is bounded and measurable, `|Z_{t∧τ}-y|² = M_{t∧τ} + 2(t∧τ)` is
integrable, and `|Z_{t∧τ}-y| ≤ R` as the stopped path stays in `𝔹̄(y,R)`. -/
theorem two_mul_integral_minExit_eq [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → EucSpace 2} {x : EucSpace 2}
    (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hx : x ∈ ball y R) (t : ℝ≥0) :
    Integrable (minExit Z y R t) P ∧
    2 * ∫ ω, minExit Z y R t ω ∂P =
      ∫ ω, ‖stoppedProcess Z (hittingAfter Z (frontier (ball y R)) 0) t ω - y‖ ^ 2 ∂P - ‖x - y‖ ^ 2 ∧
    ∫ ω, ‖stoppedProcess Z (hittingAfter Z (frontier (ball y R)) 0) t ω - y‖ ^ 2 ∂P - ‖x - y‖ ^ 2 ≤ R ^ 2 := by
  obtain ⟨g, hg2, hgc, hg⟩ := exists_norm_sub_sq_cutoff y R
  set τ := hittingAfter Z (frontier (ball y R)) 0 with hτ
  have hM := martingale_stoppedProcess_gaussianMartingale_ball (y := y) (R := R) hg2 hgc hZ hm hc
  have hNint := hM.integrable t
  have hAint : Integrable (minExit Z y R t) P := by
    refine Integrable.mono' (integrable_const (t : ℝ)) (measurable_minExit hm hc t).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    have h0 : 0 ≤ minExit Z y R t ω := NNReal.coe_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact minExit_le Z t ω
  have hsq : (fun ω => ‖stoppedProcess Z τ t ω - y‖ ^ 2) =ᵐ[P]
      fun ω => stoppedProcess (gaussianMartingale g Z) τ t ω + 2 * minExit Z y R t ω := by
    filter_upwards [hZ.ae_eq_start] with ω hω
    rw [stopped_gaussianMartingale_eq hg (hc ω) (hω ▸ hx) t]
    ring
  have hbd : ∀ᵐ ω ∂P, ‖stoppedProcess Z τ t ω - y‖ ^ 2 ≤ R ^ 2 := by
    filter_upwards [hZ.ae_eq_start] with ω hω
    have h := closure_ball_subset_closedBall
      (stoppedProcess_hittingAfter_frontier_mem_closure isOpen_ball (hc ω) (hω ▸ hx) t)
    rw [mem_closedBall, dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_of_lt (by simpa [dist_eq_norm] using hx))
  have hsqint : Integrable (fun ω => ‖stoppedProcess Z τ t ω - y‖ ^ 2) P :=
    (hNint.add (hAint.const_mul 2)).congr hsq.symm
  have heq : ∫ ω, ‖stoppedProcess Z τ t ω - y‖ ^ 2 ∂P = ‖x - y‖ ^ 2 + 2 * ∫ ω, minExit Z y R t ω ∂P := by
    rw [integral_congr_ae hsq, integral_add hNint (hAint.const_mul 2), integral_const_mul,
      integral_stopped_gaussianMartingale hg2 hgc hg hZ hm hc hx t]
  have hle : ∫ ω, ‖stoppedProcess Z τ t ω - y‖ ^ 2 ∂P ≤ R ^ 2 := by
    calc ∫ ω, ‖stoppedProcess Z τ t ω - y‖ ^ 2 ∂P ≤ ∫ _, R ^ 2 ∂P :=
          integral_mono_ae hsqint (integrable_const _) hbd
      _ = R ^ 2 := by simp
  refine ⟨hAint, by linarith, by nlinarith [sq_nonneg ‖x - y‖]⟩

/-! ### Monotone convergence (lines 1354-1355) -/

/-- Lines 1354-1355, "so `E_x τ ≤ R²/2` by monotone convergence": `τ = sup_n (n∧τ)` and `E[n∧τ] ≤ R²/2`, so by the
monotone convergence theorem (`lintegral_iSup`) `E τ = sup_n E[n∧τ] ≤ R²/2`. -/
theorem lintegral_iSup_minExit_le [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → EucSpace 2} {x : EucSpace 2}
    (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hx : x ∈ ball y R) :
    ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (minExit Z y R n ω) ∂P ≤ ENNReal.ofReal (R ^ 2 / 2) := by
  rw [lintegral_iSup (fun n => (measurable_minExit hm hc n).ennreal_ofReal)
    (fun n m hnm ω => ENNReal.ofReal_le_ofReal (minExit_mono Z (Nat.cast_le.2 hnm) ω))]
  refine iSup_le fun n => ?_
  obtain ⟨hAint, heq, hle⟩ := two_mul_integral_minExit_eq hZ hm hc hx n
  rw [← ofReal_integral_eq_lintegral_ofReal hAint (ae_of_all _ fun ω => NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Lines 1350-1351, "which is almost surely finite": `E τ < ∞` gives `τ < ∞` almost surely. FILL: if `τ(ω) = ∞` then
`n∧τ = n` for every `n`, and `sup_n n = ∞`. -/
theorem ae_exit_ne_top [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → EucSpace 2} {x : EucSpace 2}
    (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hx : x ∈ ball y R) : ∀ᵐ ω ∂P, hittingAfter Z (frontier (ball y R)) 0 ω ≠ ⊤ := by
  have hmeas : Measurable fun ω => ⨆ n : ℕ, ENNReal.ofReal (minExit Z y R n ω) :=
    Measurable.iSup fun n => (measurable_minExit hm hc n).ennreal_ofReal
  have hfin := ae_lt_top hmeas ((lintegral_iSup_minExit_le hZ hm hc hx).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hfin] with ω hω htop
  have hn : ∀ n : ℕ, minExit Z y R n ω = n := fun n => by
    have e : ((n : ℝ≥0) : WithTop ℝ≥0).untopA = (n : ℝ≥0) := by
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have e' : ((n : WithTop ℝ≥0)).untopA = (n : ℝ≥0) := by
      rw [← WithTop.coe_natCast, e]
    simp [minExit, htop, e']
  simp_rw [hn, ENNReal.ofReal_natCast, ENNReal.iSup_natCast] at hω
  exact lt_irrefl _ hω

end LaplacianGrowth.Continuum.BrownianD
