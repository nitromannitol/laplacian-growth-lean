import LaplacianGrowth.Continuum.Brownian.HarmonicExit
import LaplacianGrowth.Continuum.Brownian.HittingProbability

/-!
# The function `h(z) = E_z[f(Z_{τ_K})]` of Exercise `x.harmonic-measure-infinity`

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.harmonic-measure-infinity`, lines 1406-1411: "For a
continuous function `f` on `K`, let `h(z) := E_z[f(Z_{τ_K})]` for `z ∉ K`." The book has one probability `P_z` for
each starting point; the library has the law `brownianLaw` of the path of a planar Brownian motion from `0`, and the
motion from `y` is the path `y + w` with `w` of law `brownianLaw`. So:

* `hitPos K w`: the place where a path `w` first meets `K`, as a measurable function of the path (FILL, measurability;
  for a continuous path it is `w (τ_K)`, `hitPos_eq`);
* `exitVal f K w = f(w(τ_K))` if `τ_K < ∞` and `0` otherwise (the integrand of `E[f(Z_{τ_K})]` in the reading of the
  statements: the integral over `{τ_K < ∞}`);
* `exitFun f K y = ∫ exitVal f K (y + w) d brownianLaw(w)`: the function `h`;
* `setIntegral_exit_eq`: for every planar Brownian motion `Z` from `z`, `E_z[f(Z_{τ_K})] = exitFun f K z`;
* `integral_exitVal_strongMarkov`: the strong Markov property at a stopping time `σ < ∞` before which the path does
  not meet `K`: `E_z[f(Z_{τ_K})] = E_z[h(Z_σ)]` (lines 1412-1413 and 1418-1422 use it at the first visit to a circle
  and at the first hitting time of `∂D`).
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.ExercisesBrownianInfinity

open LaplacianGrowth.Continuum.Brownian

/-! ### The place of the first visit to `K` -/

/-- FILL (measurability): the value of the path at the time `⌈(m+1) τ⌉/(m+1)`, `τ = pathHit F w` (taken as `0` if
`τ = ∞`); these times take countably many values and tend to `τ` from the right. -/
noncomputable def hitApprox (m : ℕ) (F : Set ℂ) (w : ℝ≥0 → ℂ) : ℂ :=
  w ((⌈((m : ℝ≥0) + 1) * (pathHit F w).toNNReal⌉₊ : ℝ≥0) / ((m : ℝ≥0) + 1))

open Classical in
/-- FILL (measurability; "`Z_{τ_K}`", line 1408): the place where the path `w` first meets `F`, defined for every
function `w` as the limit of `hitApprox m F w` if it exists and `0` otherwise. For a continuous path it is `w(τ_F)`
(`hitPos_eq`). -/
noncomputable def hitPos (F : Set ℂ) (w : ℝ≥0 → ℂ) : ℂ :=
  if ∃ c, Tendsto (fun m => hitApprox m F w) atTop (𝓝 c) then limUnder atTop (fun m => hitApprox m F w) else 0

theorem measurable_hitApprox (m : ℕ) (F : Set ℂ) : Measurable (hitApprox m F) := by
  have hF : Measurable fun p : (ℝ≥0 → ℂ) × ℕ => p.1 ((p.2 : ℝ≥0) / ((m : ℝ≥0) + 1)) :=
    measurable_from_prod_countable_left fun k =>
      show Measurable fun x : ℝ≥0 → ℂ => x ((k : ℝ≥0) / ((m : ℝ≥0) + 1)) from measurable_pi_apply _
  have hk : Measurable fun w : ℝ≥0 → ℂ => ⌈((m : ℝ≥0) + 1) * (pathHit F w).toNNReal⌉₊ :=
    (measurable_const.mul (ENNReal.measurable_toNNReal.comp (measurable_pathHit F))).nat_ceil
  exact hF.comp (measurable_id.prodMk hk)

/-- FILL (measurability): `hitPos F` is measurable for the product σ-algebra on paths. -/
theorem measurable_hitPos (F : Set ℂ) : Measurable (hitPos F) := by
  have hs : ∀ m, StronglyMeasurable (hitApprox m F) := fun m => (measurable_hitApprox m F).stronglyMeasurable
  unfold hitPos
  exact Measurable.ite (StronglyMeasurable.measurableSet_exists_tendsto hs)
    (StronglyMeasurable.limUnder hs).measurable measurable_const

/-- FILL: for a continuous path, `hitPos F w = w(τ_F)` (at time `0` if `τ_F = ∞`). -/
theorem hitPos_eq {w : ℝ≥0 → ℂ} (hw : Continuous w) (F : Set ℂ) : hitPos F w = w (pathHit F w).toNNReal := by
  have h : Tendsto (fun m => hitApprox m F w) atTop (𝓝 (w (pathHit F w).toNNReal)) :=
    (hw.tendsto _).comp (tendsto_ceil_div _)
  rw [hitPos, if_pos ⟨_, h⟩, h.limUnder_eq]

/-! ### The integrand and the function `h` -/

open Classical in
/-- The integrand of `E[f(Z_{τ_K})]` as a function of the path: `f(w(τ_K))` on `{τ_K < ∞}` and `0` off it. -/
noncomputable def exitVal (f : ℂ → ℝ) (K : Set ℂ) (w : ℝ≥0 → ℂ) : ℝ :=
  if pathHit K w < ⊤ then f (hitPos K w) else 0

theorem measurable_exitVal {f : ℂ → ℝ} (hf : Measurable f) (K : Set ℂ) : Measurable (exitVal f K) := by
  unfold exitVal
  exact Measurable.ite (measurableSet_pathHit_lt_top K) (hf.comp (measurable_hitPos K)) measurable_const

theorem abs_exitVal_le {f : ℂ → ℝ} {C : ℝ} (hC : ∀ y, |f y| ≤ C) (hC0 : 0 ≤ C) (K : Set ℂ)
    (w : ℝ≥0 → ℂ) : |exitVal f K w| ≤ C := by
  unfold exitVal
  split_ifs
  · exact hC _
  · simpa using hC0

/-- Solution line 1408, "`h(z) := E_z[f(Z_{τ_K})]`": the expectation for the motion `y + w` started at `y`, `w` of
law `brownianLaw`. -/
noncomputable def exitFun (f : ℂ → ℝ) (K : Set ℂ) (y : ℂ) : ℝ :=
  ∫ w, exitVal f K (fun t => y + w t) ∂brownianLaw

theorem measurable_exitFun {f : ℂ → ℝ} (hf : Measurable f) (K : Set ℂ) : Measurable (exitFun f K) := by
  have h : Measurable fun p : ℂ × (ℝ≥0 → ℂ) => exitVal f K (fun t => p.1 + p.2 t) :=
    (measurable_exitVal hf K).comp measurable_add_path_prod
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem abs_exitFun_le {f : ℂ → ℝ} {C : ℝ} (hC : ∀ y, |f y| ≤ C) (hC0 : 0 ≤ C) (K : Set ℂ) (y : ℂ) :
    |exitFun f K y| ≤ C := by
  unfold exitFun
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall fun w => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact abs_exitVal_le hC hC0 K _
  · simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}

/-- FILL: the expectation of a measurable function of the path of a planar Brownian motion from `z` is the integral
against `brownianLaw` of its value at the path `z + w`. -/
theorem integral_path_eq_brownianLaw (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t))
    {G : (ℝ≥0 → ℂ) → ℝ} (hG : Measurable G) :
    ∫ ω, G (fun t => Z t ω) ∂P = ∫ w, G (fun t => z + w t) ∂brownianLaw := by
  have hae : ∀ᵐ ω ∂P, G (fun t => Z t ω) = G (fun t => z + (Z t ω - Z 0 ω)) := by
    filter_upwards [hZ.ae_eval_zero] with ω hω
    congr 1
    funext t
    rw [hω]
    ring
  rw [integral_congr_ae hae, ← map_sub_start_eq_brownianLaw hZ hm]
  exact (integral_map (measurable_sub_start hm).aemeasurable
    (hG.comp (measurable_add_path z)).aestronglyMeasurable).symm

/-- Solution line 1408: for every planar Brownian motion `Z` from `z` (with measurable values and continuous paths) and
a closed set `K`, `E_z[f(Z_{τ_K})]`, read as the integral over `{τ_K < ∞}` of `f(Z_{τ_K})`, is `exitFun f K z`. -/
theorem setIntegral_exit_eq (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {K : Set ℂ} (hK : IsClosed K) {f : ℂ → ℝ} (hf : Measurable f) :
    ∫ ω in {ω | hittingAfter Z K 0 ω < ⊤}, f (stoppedValue Z (hittingAfter Z K 0) ω) ∂P = exitFun f K z := by
  rw [← integral_indicator (measurableSet_hittingAfter_lt_top hm hcont hK)]
  have e : (fun ω => {ω | hittingAfter Z K 0 ω < ⊤}.indicator
      (fun ω => f (stoppedValue Z (hittingAfter Z K 0) ω)) ω) = fun ω => exitVal f K (fun t => Z t ω) := by
    funext ω
    have he := hittingAfter_eq_pathHit hcont hK ω
    by_cases h : hittingAfter Z K 0 ω < ⊤
    · rw [Set.indicator_of_mem (show ω ∈ {ω | hittingAfter Z K 0 ω < ⊤} from h)]
      have h' : pathHit K (fun t => Z t ω) < ⊤ := he ▸ h
      have hne : (hittingAfter Z K 0 ω : ℝ≥0∞) ≠ ⊤ := ne_of_lt h
      rw [exitVal, if_pos h', hitPos_eq (hcont ω)]
      show f (Z (WithTop.untopA (hittingAfter Z K 0 ω)) ω) = f (Z (pathHit K (fun t => Z t ω)).toNNReal ω)
      rw [untopA_eq_toNNReal hne, he]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | hittingAfter Z K 0 ω < ⊤} from h), exitVal,
        if_neg (show ¬ pathHit K (fun t => Z t ω) < ⊤ from he ▸ h)]
  rw [e]
  exact integral_path_eq_brownianLaw hZ hm (measurable_exitVal hf K)

/-! ### The strong Markov property before the first visit to `K` -/

/-- FILL (for the strong Markov property, lines 1412-1413 and 1418-1422): if a continuous path does not meet `K` before
a finite time `τ`, then `f(w(τ_K))` (on `τ_K < ∞`) is the same quantity for the path restarted at `τ`. -/
theorem exitVal_shift {K : Set ℂ} (hK : IsClosed K) {w : ℝ≥0 → ℂ} (hw : Continuous w) {τ : ℝ≥0∞} (hτ : τ < ⊤)
    (hle : τ ≤ pathHit K w) (f : ℂ → ℝ) :
    exitVal f K w = exitVal f K (fun t => w τ.toNNReal + (w (τ.toNNReal + t) - w τ.toNNReal)) := by
  set s := τ.toNNReal with hsdef
  have hs : (s : ℝ≥0∞) = τ := ENNReal.coe_toNNReal hτ.ne
  have e1 : (fun t => w s + (w (s + t) - w s)) = fun t => w (s + t) := by
    funext t
    ring
  rw [e1]
  have hw' : Continuous fun t => w (s + t) := hw.comp (continuous_const.add continuous_id)
  have hsplit := pathHit_eq_add_pathHit_shift hK hw (s := s) (hs ▸ hle)
  unfold exitVal
  by_cases htop : pathHit K (fun t => w (s + t)) < ⊤
  · have h1 : pathHit K w < ⊤ := by
      rw [hsplit]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, htop⟩
    rw [if_pos h1, if_pos htop, hitPos_eq hw, hitPos_eq hw', hsplit,
      ENNReal.toNNReal_add ENNReal.coe_ne_top htop.ne, ENNReal.toNNReal_coe]
  · have h1 : ¬ pathHit K w < ⊤ := by
      rw [hsplit]
      intro h
      exact htop (ENNReal.add_lt_top.1 h).2
    rw [if_neg h1, if_neg htop]

/-- The strong Markov property at a stopping time `τ < ∞` before which the path does not meet `K` (used in the solution
at the first visit to a circle, lines 1412-1413, and at the first hitting time of `∂D`, lines 1418-1422):
`E_z[f(Z_{τ_K})] = E_z[h(Z_τ)]` with `h = exitFun f K`. From the library's strong Markov property
`IsPlanarBrownian.integral_restart_of_ae_lt_top`. -/
theorem integral_exitVal_strongMarkov [IsProbabilityMeasure P] (hZ : IsPlanarBrownian P Z z)
    (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (Filtration.natural Z fun t => (hm t).stronglyMeasurable) τ) (hfin : ∀ᵐ ω ∂P, τ ω < ⊤)
    {K : Set ℂ} (hK : IsClosed K) {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C)
    (hbefore : ∀ᵐ ω ∂P, τ ω ≤ pathHit K (fun t => Z t ω)) :
    ∫ ω, exitVal f K (fun t => Z t ω) ∂P = ∫ ω, exitFun f K (Z (τ ω).toNNReal ω) ∂P := by
  obtain ⟨Y, hY, hYeq⟩ := exists_past_measurable_stoppedAt (fun t => (hm t).stronglyMeasurable) hcont hτ hfin
  have hF : Measurable fun p : ℂ × (ℝ≥0 → ℂ) => exitVal f K (fun t => p.1 + p.2 t) :=
    (measurable_exitVal hf K).comp measurable_add_path_prod
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h := hZ.integral_restart_of_ae_lt_top (fun t => (hm t).stronglyMeasurable) hcont hτ hfin hY hF
    (C := C) fun p => abs_exitVal_le hC hC0 K _
  rw [map_sub_start_eq_brownianLaw hZ hm] at h
  calc ∫ ω, exitVal f K (fun t => Z t ω) ∂P
      = ∫ ω, exitVal f K (fun t => Y ω + (Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hfin, hbefore, hYeq] with ω h1 h2 hY'
        rw [hY']
        exact exitVal_shift hK (hcont ω) h1 h2 f
    _ = ∫ ω, exitFun f K (Y ω) ∂P := h
    _ = ∫ ω, exitFun f K (Z (τ ω).toNNReal ω) ∂P := integral_congr_ae (hYeq.mono fun ω h => congrArg (exitFun f K) h)

end LaplacianGrowth.Continuum.ExercisesBrownianInfinity
