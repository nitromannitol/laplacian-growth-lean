import LaplacianGrowth.Continuum.Brownian.BeurlingEstimateSteps
import LaplacianGrowth.Continuum.ArcsinePotential
import LaplacianGrowth.Continuum.NewtonShell
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Beurling estimate, given the harmonic-exit identity

`chapter-continuous-potential-theory.tex` (book pin `65beea4`): Theorem `t.continuum-beurling` (lines 1528-1539, proof
lines 1558-1639) and Corollary `c.continuum-beurling` (lines 1644-1654, proof lines 1656-1662), for one process `Z` of
the class of the frozen statements, from the one consequence `hexit` of Lemma `l.harmonic-exit` (lines 1454-1465) that
the proof uses: its case `E = ∅`, `f = h`, for the process `Z`.

Book-line map (the book's proof, in its order):

* lines 1559-1561, the reductions: `continuum_beurling_of_exit` (`r > R/8`) and `measure_lt_eq_zero_of_mem` (`z ∈ K`);
* lines 1564-1573, `Φ`, `c`, `D_n`, `T_n`: `Φ(s)` is `∫ t, Real.log |s - t| ∂arcsineLaw r (R / 4)`, `c` is
  `Real.log ((R / 4 - r) / 4)`, `D_n` is `{w | ‖w‖ < R ∧ 1 / n < Metric.infDist w K}`, `T_n` is the hitting time of
  `∂D_n` and `Z_{T_n}` is `stoppedValue Z T_n`;
* Step 1, lines 1575-1588: `BeurlingEstimateSteps.integral_log_norm_stoppedValue_sub` (the other file) and
  `ofReal_log_sub_le_lintegral` (`eq:beurling-one-radius` for every `t ∈ [r, R/4]`, shifted by `log R`: difference of
  form E-042, the function `logSubLogAbsSub`);
* Step 2, lines 1590-1613: `log_abs_sub_le_log`, `lintegral_logSubLogAbsSub_eq`, Tonelli's theorem
  (`lintegral_lintegral_swap`) in `integral_potential_sub_le`, `integral_log_add_le` (Lemma
  `l.arcsine-potential` (a) at `s = r` and (b) with `q = 2r`), `integral_potential_sub_le`;
* Step 3, lines 1615-1638: `log_twelve_le_potential_sub`, `log_twelve_mul_measure_le`,
  `exists_forall_hittingAfter_frontier_eq` (lines 1626-1628), `measure_lt_le_of_small` (Fatou's lemma),
  `two_lt_log_twelve` (line 1638);
* the corollary, lines 1656-1662: `continuum_beurling_connected_of_exit`.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.Brownian.BeurlingEstimate

/-- Lines 1399-1402 of the chapter (used through Lemma `l.arcsine-potential`): the circle identity
`(2π)⁻¹ ∫_0^{2π} log|w - e^{iθ}| dθ = log|w|` for `|w| ≥ 1`, from Newton's shell theorem for the unit circle
(`NewtonShell.average_contGreen_sub_smul`), as in the proof of the Book theorem `l_arcsine_potential`. -/
theorem circle_identity (w : ℂ) (hw : 1 ≤ ‖w‖) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖w - Complex.exp (θ * Complex.I)‖ = Real.log ‖w‖ :=
  ArcsinePotential.circle_identity_of_shell (fun x hx => by
    have h := NewtonShell.average_contGreen_sub_smul (d := 2) le_rfl one_pos x (w := eucBasis 2 0)
      (by simp [eucBasis])
    rwa [if_neg (not_lt.2 hx)] at h) w hw

section Analysis

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℂ} {r R : ℝ}

/-- The function `log R - log|s - t|` of Step 2 (lines 1590-1591), as a function with values in `[0, ∞]`: it is
`log R - log|s - t|` (cut off below at `0`) for `s ≠ t`, and `∞` at `s = t` (the book's `log 0 = -∞`). For
`0 ≤ s ≤ R` and `r ≤ t ≤ R/4` with `s ≠ t` the cut-off does nothing (`log_abs_sub_le_log`). -/
noncomputable def logSubLogAbsSub (R s t : ℝ) : ℝ≥0∞ :=
  if s = t then ⊤ else ENNReal.ofReal (Real.log R - Real.log |s - t|)

theorem measurable_logSubLogAbsSub (R : ℝ) : Measurable fun p : ℝ × ℝ => logSubLogAbsSub R p.1 p.2 :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const (by fun_prop)

/-- DIFFERENCE OF FORM (E-042): the [−∞,∞)-valued E_z log||Z_{T_n}| − t| of the book
(lines 1580-1588) is written as ∫⁻ (log R − log||Z_{T_n}| − t|), with value ∞ at |Z_{T_n}| = t (shift by log R as in
lines 1590-1591), because Lean's Real.log 0 = 0 and the Bochner integral cannot express a [−∞,∞)-valued expectation.

`eq:beurling-one-radius`, lines 1580-1588: from `E_z log|Z_{T_n} - y| = log|z - y|` (`heq`; `X` is `Z_{T_n}`), "Since
`||w| - t| ≤ |w - y|` for every `w` and `|z - y| ≤ r + t`, it follows that `E_z log||Z_{T_n}| - t| ≤ log(r + t)`",
here with `t = |y|`, for every such `y`, in the form `log R - log(r + t) ≤ ∫⁻ (log R - log||Z_{T_n}| - t|)`. -/
theorem ofReal_log_sub_le_lintegral [IsProbabilityMeasure P] {z y : ℂ} (hzr : ‖z‖ ≤ r) (hzy : z ≠ y)
    (hint : Integrable (fun ω => Real.log ‖X ω - y‖) P) (heq : ∫ ω, Real.log ‖X ω - y‖ ∂P = Real.log ‖z - y‖) :
    ENNReal.ofReal (Real.log R - Real.log (r + ‖y‖)) ≤ ∫⁻ ω, logSubLogAbsSub R ‖X ω‖ ‖y‖ ∂P := by
  -- "`||w| - t| ≤ |w - y|` for every `w`"
  have hpt : ∀ ω, ENNReal.ofReal (Real.log R - Real.log ‖X ω - y‖) ≤ logSubLogAbsSub R ‖X ω‖ ‖y‖ := by
    intro ω
    unfold logSubLogAbsSub
    split_ifs with h
    · exact le_top
    · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
        (Real.log_le_log (abs_pos.2 (sub_ne_zero.2 h)) (abs_norm_sub_norm_le _ _)) _)
  -- "`|z - y| ≤ r + t`"
  have h2 : Real.log ‖z - y‖ ≤ Real.log (r + ‖y‖) :=
    Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hzy)) ((norm_sub_le z y).trans (by linarith))
  have hF : Integrable (fun ω => Real.log R - Real.log ‖X ω - y‖) P := (integrable_const _).sub hint
  have hE : ∫ ω, (Real.log R - Real.log ‖X ω - y‖) ∂P = Real.log R - Real.log ‖z - y‖ := by
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul, heq]
  calc ENNReal.ofReal (Real.log R - Real.log (r + ‖y‖))
      ≤ ENNReal.ofReal (∫ ω, (Real.log R - Real.log ‖X ω - y‖) ∂P) :=
        ENNReal.ofReal_le_ofReal (by rw [hE]; linarith)
    _ ≤ ENNReal.ofReal (∫ ω, max (Real.log R - Real.log ‖X ω - y‖) 0 ∂P) :=
        ENNReal.ofReal_le_ofReal (integral_mono hF hF.pos_part fun ω => le_max_left _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (max (Real.log R - Real.log ‖X ω - y‖) 0) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hF.pos_part (ae_of_all _ fun ω => le_max_right _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (Real.log R - Real.log ‖X ω - y‖) ∂P :=
        lintegral_congr fun ω => by rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    _ ≤ ∫⁻ ω, logSubLogAbsSub R ‖X ω‖ ‖y‖ ∂P := lintegral_mono hpt

/-- Step 2, lines 1590-1591: "For `0 ≤ s ≤ R` and `r ≤ t ≤ R/4` the function `log R - log|s - t|` is nonnegative"
(for `s ≠ t`; at `s = t` the function `logSubLogAbsSub` is `∞`). -/
theorem log_abs_sub_le_log (hr : 0 ≤ r) {s t : ℝ} (hs0 : 0 ≤ s) (hsR : s ≤ R) (ht : t ∈ Set.Icc r (R / 4))
    (hst : s ≠ t) : 0 ≤ Real.log R - Real.log |s - t| :=
  sub_nonneg.2 (Real.log_le_log (abs_pos.2 (sub_ne_zero.2 hst))
    (abs_le.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩))

/-- Step 2, lines 1590-1592, the inner integral: for `0 ≤ s ≤ R` (the book's `s = |Z_{T_n}| ≤ R`),
`∫⁻ (log R - log|s - t|) μ_{r,R/4}(dt) = log R - Φ(s)`. FILL: the arcsine law has no atoms, so the value `∞` at `t = s`
does not count (`ArcsinePotential.ae_ne`); `log|s - t|` is integrable by Lemma `l.arcsine-potential` (a), and the
function is nonnegative (`log_abs_sub_le_log`). -/
theorem lintegral_logSubLogAbsSub_eq (hr : 0 < r) (hrR : r ≤ R / 8) {s : ℝ} (hs0 : 0 ≤ s) (hsR : s ≤ R) :
    ∫⁻ t, logSubLogAbsSub R s t ∂arcsineLaw r (R / 4) =
      ENNReal.ofReal (Real.log R - ∫ t, Real.log |s - t| ∂arcsineLaw r (R / 4)) := by
  have h : r < R / 4 := by linarith
  haveI := ArcsinePotential.isProbabilityMeasure_arcsineLaw h
  obtain ⟨hI, -, -⟩ := ArcsinePotential.arcsine_potential_a circle_identity h s
  have hae : (fun t => logSubLogAbsSub R s t) =ᵐ[arcsineLaw r (R / 4)]
      fun t => ENNReal.ofReal (Real.log R - Real.log |s - t|) := by
    filter_upwards [ArcsinePotential.ae_ne r (R / 4) s] with t ht
    rw [logSubLogAbsSub, if_neg (Ne.symm ht)]
  have hnn : 0 ≤ᵐ[arcsineLaw r (R / 4)] fun t => Real.log R - Real.log |s - t| := by
    filter_upwards [ArcsinePotential.ae_ne r (R / 4) s, ArcsinePotential.ae_mem_Ioo r (R / 4)] with t ht ht'
    exact log_abs_sub_le_log hr.le hs0 hsR (Set.Ioo_subset_Icc_self ht') (Ne.symm ht)
  have hF : Integrable (fun t => Real.log R - Real.log |s - t|) (arcsineLaw r (R / 4)) := (integrable_const _).sub hI
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hF hnn,
    integral_sub (integrable_const _) hI, integral_const, probReal_univ, one_smul]

/-- Step 2, lines 1600-1613: "By Lemma `l.arcsine-potential` (a) at `s = r` we have `c = ∫ log(t - r) μ_{r,R/4}(dt)`,
so by Lemma `l.arcsine-potential` (b) with `q = 2r`, […] `≤ ∫ log(1 + 2r/(t - r)) μ_{r,R/4}(dt) ≤ 2 √(2r/(R/4 - r))
≤ 8 √(r/R)`, where in the last step we have used `R/4 - r ≥ R/8`": `t ↦ log(r + t)` is integrable for the arcsine law
`μ_{r,R/4}` and `∫ log(r + t) μ_{r,R/4}(dt) - c ≤ 8 √(r/R)`. -/
theorem integral_log_add_le (hr : 0 < r) (hrR : r ≤ R / 8) :
    Integrable (fun t => Real.log (r + t)) (arcsineLaw r (R / 4)) ∧
      ∫ t, Real.log (r + t) ∂arcsineLaw r (R / 4) - Real.log ((R / 4 - r) / 4) ≤ 8 * Real.sqrt (r / R) := by
  have h : r < R / 4 := by linarith
  have hR : 0 < R := by linarith
  obtain ⟨hIa, -, hEa⟩ := ArcsinePotential.arcsine_potential_a circle_identity h r
  obtain ⟨hIb, hEb⟩ := ArcsinePotential.arcsine_potential_b circle_identity h (q := 2 * r) (by linarith)
  have hae : (fun t => Real.log (r + t)) =ᵐ[arcsineLaw r (R / 4)]
      fun t => Real.log |r - t| + Real.log (1 + 2 * r / (t - r)) := by
    filter_upwards [ArcsinePotential.ae_mem_Ioo r (R / 4)] with t ht
    have ht0 : 0 < t - r := sub_pos.2 ht.1
    have e1 : |r - t| = t - r := by rw [abs_sub_comm, abs_of_pos ht0]
    have ht0' : t - r ≠ 0 := ht0.ne'
    have hrt : r + t ≠ 0 := (by linarith : (0 : ℝ) < r + t).ne'
    have e2 : 1 + 2 * r / (t - r) = (r + t) / (t - r) := by
      field_simp
      ring
    rw [e1, e2, Real.log_div hrt ht0']
    ring
  refine ⟨(hIa.add hIb).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add hIa hIb, hEa (Set.left_mem_Icc.2 h.le)]
  have hpos : 0 < R / 4 - r := by linarith
  have h16 : 2 * r / (R / 4 - r) ≤ 16 * (r / R) := by
    rw [div_le_iff₀ hpos, show 16 * (r / R) * (R / 4 - r) = 16 * r * (R / 4 - r) / R by ring, le_div_iff₀ hR]
    nlinarith [mul_nonneg hr.le (sub_nonneg.2 hrR)]
  have hsq : Real.sqrt (16 * (r / R)) = 4 * Real.sqrt (r / R) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16) (r / R), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have := Real.sqrt_le_sqrt h16
  rw [hsq] at this
  linarith

/-- Step 2, lines 1590-1613. Here `X` is `Z_{T_n}`, `hXR` is "`|Z_{T_n}| ≤ R`" (line 1592) and `hone` is
`eq:beurling-one-radius` for every `t ∈ [r, R/4]`, in the form of `ofReal_log_sub_le_lintegral`. Lines 1590-1599: "For
`0 ≤ s ≤ R` and `r ≤ t ≤ R/4` the function `log R - log|s - t|` is nonnegative, and `|Z_{T_n}| ≤ R`, so by
Tonelli's theorem we may integrate `eq:beurling-one-radius` against the arcsine law `μ_{r,R/4}` and exchange the
expectation and the integral, which gives `E_z Φ(|Z_{T_n}|) ≤ ∫ log(r + t) μ_{r,R/4}(dt)`": Tonelli's theorem
(`lintegral_lintegral_swap`) for `(ω, t) ↦ log R - log||X(ω)| - t|`; the inner integral is `log R - Φ(|X|)`
(`lintegral_logSubLogAbsSub_eq`); FILL: passing back to real integrals, `log R - Φ(|X|)` lies between `0` and
`log R - c` (`Φ ≥ c`, Lemma `l.arcsine-potential` (a)), so it is integrable. Lines 1600-1613, "`E_z[Φ(|Z_{T_n}|) - c]
≤ … ≤ 8 √(r/R)`": `integral_log_add_le`. -/
theorem integral_potential_sub_le [IsProbabilityMeasure P] (hr : 0 < r) (hrR : r ≤ R / 8) (hX : Measurable X)
    (hXR : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R)
    (hone : ∀ t ∈ Set.Icc r (R / 4),
      ENNReal.ofReal (Real.log R - Real.log (r + t)) ≤ ∫⁻ ω, logSubLogAbsSub R ‖X ω‖ t ∂P) :
    Integrable (fun ω => ∫ t, Real.log |‖X ω‖ - t| ∂arcsineLaw r (R / 4)) P ∧
      ∫ ω, ((∫ t, Real.log |‖X ω‖ - t| ∂arcsineLaw r (R / 4)) - Real.log ((R / 4 - r) / 4)) ∂P ≤
        8 * Real.sqrt (r / R) := by
  have h : r < R / 4 := by linarith
  haveI := ArcsinePotential.isProbabilityMeasure_arcsineLaw h
  have ha := fun s : ℝ => ArcsinePotential.arcsine_potential_a circle_identity h s
  obtain ⟨hlogI, hlogE⟩ := integral_log_add_le hr hrR
  -- `Φ(s) ≤ log R` for `0 ≤ s ≤ R`, since `log R - log|s - t|` is nonnegative
  have hΦle : ∀ s, 0 ≤ s → s ≤ R → ∫ t, Real.log |s - t| ∂arcsineLaw r (R / 4) ≤ Real.log R := by
    intro s hs0 hsR
    have hm := integral_mono_ae (ha s).1 (integrable_const (Real.log R)) (by
      filter_upwards [ArcsinePotential.ae_ne r (R / 4) s, ArcsinePotential.ae_mem_Ioo r (R / 4)] with t ht ht'
      linarith [log_abs_sub_le_log hr.le hs0 hsR (Set.Ioo_subset_Icc_self ht') (Ne.symm ht)])
    rwa [integral_const, probReal_univ, one_smul] at hm
  -- `ω ↦ Φ(|X(ω)|)` is measurable and lies between `c` and `log R`: it is integrable
  have hΦm : Measurable fun ω => ∫ t, Real.log |‖X ω‖ - t| ∂arcsineLaw r (R / 4) := by
    have hm2 : Measurable fun p : Ω × ℝ => Real.log |‖X p.1‖ - p.2| := by fun_prop
    exact hm2.stronglyMeasurable.integral_prod_right'.measurable
  have hΦ : Integrable (fun ω => ∫ t, Real.log |‖X ω‖ - t| ∂arcsineLaw r (R / 4)) P := by
    refine Integrable.of_bound hΦm.aestronglyMeasurable (|Real.log ((R / 4 - r) / 4)| + |Real.log R|) ?_
    filter_upwards [hXR] with ω hω
    have h1 := (ha ‖X ω‖).2.1
    have h2 := hΦle ‖X ω‖ (norm_nonneg _) hω
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (Real.log ((R / 4 - r) / 4)), le_abs_self (Real.log R),
      abs_nonneg (Real.log R), abs_nonneg (Real.log ((R / 4 - r) / 4))]
  refine ⟨hΦ, ?_⟩
  -- Tonelli's theorem: exchange the expectation and the integral
  have hgm : Measurable fun p : Ω × ℝ => logSubLogAbsSub R ‖X p.1‖ p.2 :=
    (measurable_logSubLogAbsSub R).comp ((hX.comp measurable_fst).norm.prodMk measurable_snd)
  have hswap := lintegral_lintegral_swap (μ := P) (ν := arcsineLaw r (R / 4))
    (f := fun ω t => logSubLogAbsSub R ‖X ω‖ t) hgm.aemeasurable
  -- integrate `eq:beurling-one-radius` against the arcsine law
  have hright : ENNReal.ofReal (Real.log R - ∫ t, Real.log (r + t) ∂arcsineLaw r (R / 4)) ≤
      ∫⁻ t, ∫⁻ ω, logSubLogAbsSub R ‖X ω‖ t ∂P ∂arcsineLaw r (R / 4) := by
    have hnn : 0 ≤ᵐ[arcsineLaw r (R / 4)] fun t => Real.log R - Real.log (r + t) := by
      filter_upwards [ArcsinePotential.ae_mem_Ioo r (R / 4)] with t ht
      exact sub_nonneg.2 (Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2]))
    calc ENNReal.ofReal (Real.log R - ∫ t, Real.log (r + t) ∂arcsineLaw r (R / 4))
        = ENNReal.ofReal (∫ t, (Real.log R - Real.log (r + t)) ∂arcsineLaw r (R / 4)) := by
          rw [integral_sub (integrable_const _) hlogI, integral_const, probReal_univ, one_smul]
      _ = ∫⁻ t, ENNReal.ofReal (Real.log R - Real.log (r + t)) ∂arcsineLaw r (R / 4) :=
          ofReal_integral_eq_lintegral_ofReal ((integrable_const _).sub hlogI) hnn
      _ ≤ ∫⁻ t, ∫⁻ ω, logSubLogAbsSub R ‖X ω‖ t ∂P ∂arcsineLaw r (R / 4) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ArcsinePotential.ae_mem_Ioo r (R / 4)] with t ht
          exact hone t (Set.Ioo_subset_Icc_self ht)
  -- the inner integral is `log R - Φ(|X|)`, nonnegative and integrable
  have hleft : ∫⁻ ω, ∫⁻ t, logSubLogAbsSub R ‖X ω‖ t ∂arcsineLaw r (R / 4) ∂P =
      ENNReal.ofReal (∫ ω, (Real.log R - ∫ t, Real.log |‖X ω‖ - t| ∂arcsineLaw r (R / 4)) ∂P) := by
    have hnn : 0 ≤ᵐ[P] fun ω => Real.log R - ∫ t, Real.log |‖X ω‖ - t| ∂arcsineLaw r (R / 4) := by
      filter_upwards [hXR] with ω hω
      exact sub_nonneg.2 (hΦle _ (norm_nonneg _) hω)
    have hF : Integrable (fun ω => Real.log R - ∫ t, Real.log |‖X ω‖ - t| ∂arcsineLaw r (R / 4)) P :=
      (integrable_const _).sub hΦ
    rw [ofReal_integral_eq_lintegral_ofReal hF hnn]
    refine lintegral_congr_ae ?_
    filter_upwards [hXR] with ω hω
    exact lintegral_logSubLogAbsSub_eq hr hrR (norm_nonneg _) hω
  have hnn0 : 0 ≤ ∫ ω, (Real.log R - ∫ t, Real.log |‖X ω‖ - t| ∂arcsineLaw r (R / 4)) ∂P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hXR] with ω hω
    exact sub_nonneg.2 (hΦle _ (norm_nonneg _) hω)
  have hcomb := hright.trans (hswap.symm.le.trans hleft.le)
  rw [ENNReal.ofReal_le_ofReal_iff hnn0, integral_sub (integrable_const _) hΦ, integral_const, probReal_univ,
    one_smul] at hcomb
  -- `E_z Φ(|Z_{T_n}|) ≤ ∫ log(r + t) μ_{r,R/4}(dt)`, then lines 1600-1613
  rw [integral_sub hΦ (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith

/-- Step 3, lines 1616-1625: "on the event `{T_n = τ_R}` we have `|Z_{T_n}| = R` and `R - t ≥ 3R/4` for all `t ≤ R/4`,
so `Φ(|Z_{T_n}|) - c ≥ log(3R/4) - log(R/16) = log 12`": `Φ(R) - c ≥ log 12`. -/
theorem log_twelve_le_potential_sub (hr : 0 < r) (hrR : r ≤ R / 8) :
    Real.log 12 ≤ (∫ t, Real.log |R - t| ∂arcsineLaw r (R / 4)) - Real.log ((R / 4 - r) / 4) := by
  have h : r < R / 4 := by linarith
  have hR : 0 < R := by linarith
  haveI := ArcsinePotential.isProbabilityMeasure_arcsineLaw h
  obtain ⟨hI, -, -⟩ := ArcsinePotential.arcsine_potential_a circle_identity h R
  have h1 : Real.log (3 * R / 4) ≤ ∫ t, Real.log |R - t| ∂arcsineLaw r (R / 4) := by
    have hm := integral_mono_ae (integrable_const (Real.log (3 * R / 4))) hI (by
      filter_upwards [ArcsinePotential.ae_mem_Ioo r (R / 4)] with t ht
      have hRt : 0 < R - t := by linarith [ht.2]
      have : 3 * R / 4 ≤ |R - t| := by
        rw [abs_of_pos hRt]
        linarith [ht.2]
      exact Real.log_le_log (by linarith) this)
    rwa [integral_const, probReal_univ, one_smul] at hm
  have h2 : Real.log ((R / 4 - r) / 4) ≤ Real.log (R / 16) :=
    Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log 12 = Real.log (3 * R / 4) - Real.log (R / 16) := by
    rw [show 3 * R / 4 = 12 * (R / 16) by ring,
      Real.log_mul (by norm_num : (12 : ℝ) ≠ 0) (div_pos hR (by norm_num : (0 : ℝ) < 16)).ne']
    ring
  linarith

end Analysis

/-- Line 1638, "Since `log 12 > 2`". -/
theorem two_lt_log_twelve : 2 < Real.log 12 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 12)]
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [h2]
  nlinarith [mul_pos (sub_pos.2 h1) h0]

section Process

variable {Ω : Type*} {Z : ℝ≥0 → Ω → ℂ} {z : ℂ} {r R : ℝ}

/-- Line 1573, "note that `T_n ≤ τ_R`", for one continuous path and an open set `D` (the book's `D_n`) inside the open
disk of radius `R`, with the path starting in `D`: the hitting time `τ_{∂D}` of the boundary is at most `τ_R`. At time
`τ_R` the path is on the circle, which lies outside `D`, so it has left `D` by then
(`LatticeProb.openExitTime_le_of_not_mem`), and at its exit time it is on `∂D`
(`LatticeProb.openExitTime_mem_frontier`). -/
theorem hittingAfter_frontier_le_sphere {ω : Ω} {D : Set ℂ} (hD : IsOpen D) (hDR : ∀ w ∈ D, ‖w‖ < R)
    (hc : Continuous fun t => Z t ω) (h0 : Z 0 ω ∈ D) :
    hittingAfter Z (frontier D) 0 ω ≤ hittingAfter Z (Metric.sphere 0 R) 0 ω := by
  by_cases hex : ∃ t, Z t ω ∈ Metric.sphere (0 : ℂ) R
  · obtain ⟨t₀, ht₀, hmem, -⟩ := exists_hittingAfter_eq_coe Metric.isClosed_sphere hc hex
    have hout : Z t₀ ω ∉ D := fun h => (hDR _ h).ne (mem_sphere_zero_iff_norm.1 hmem)
    have hle : LatticeProb.openExitTime Z D ω ≤ t₀ := LatticeProb.openExitTime_le_of_not_mem hout
    have hne : LatticeProb.openExitTime Z D ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    have hfr := LatticeProb.openExitTime_mem_frontier hD hc h0 hne
    have hle' := ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
    rw [ENNReal.toNNReal_coe] at hle'
    rw [ht₀]
    exact (hittingAfter_le_of_mem zero_le hfr).trans (WithTop.coe_le_coe.2 hle')
  · have htop : hittingAfter Z (Metric.sphere 0 R) 0 ω = ⊤ :=
      hittingAfter_eq_top_iff.2 fun j _ hj => hex ⟨j, hj⟩
    rw [htop]
    exact le_top

/-- Line 1592, "`|Z_{T_n}| ≤ R`", from line 1573 ("`T_n ≤ τ_R`"): a continuous path that starts in the closed disk of
radius `R` is in it at every time `s ≤ τ_R`. FILL: otherwise the path is on the circle at a time before `s`
(intermediate value theorem), so `τ_R < s`. -/
theorem norm_le_of_le_hittingAfter_sphere {ω : Ω} (hc : Continuous fun t => Z t ω) (h0 : ‖Z 0 ω‖ ≤ R) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ hittingAfter Z (Metric.sphere 0 R) 0 ω) : ‖Z s ω‖ ≤ R := by
  by_contra hgt
  obtain ⟨u, hu, huR⟩ := intermediate_value_Icc zero_le hc.norm.continuousOn ⟨h0, (not_le.1 hgt).le⟩
  have hus : u < s := lt_of_le_of_ne hu.2 fun e => hgt (by rw [← e]; exact huR.le)
  have hτ : hittingAfter Z (Metric.sphere 0 R) 0 ω ≤ u :=
    hittingAfter_le_of_mem zero_le (mem_sphere_zero_iff_norm.2 huR)
  exact absurd (hs.trans hτ) (not_le.2 (WithTop.coe_lt_coe.2 hus))

/-- Steps 1 to 3 for one set, lines 1575-1626: "Hence `(log 12) P_z{T_n = τ_R} ≤ 8 √(r/R)`". Here `D` (the book's
`D_n`) is a bounded open set inside the disk of radius `R`, containing `z`, with `|z| ≤ r ≤ R/8`, such that for every
`t ∈ [r, R/4]` there is a point `y ∉ \overline D` with `|y| = t` (the book's `y ∈ K`); `T` is `τ_{∂D}`, and `hexit` is
the conclusion of Lemma `l.harmonic-exit` for the process `Z`. Step 1 is `integral_log_norm_stoppedValue_sub` and
`ofReal_log_sub_le_lintegral`, Step 2 is `integral_potential_sub_le` (with `|Z_T| ≤ R` from `T ≤ τ_R`,
`hittingAfter_frontier_le_sphere` and `norm_le_of_le_hittingAfter_sphere`); Step 3: `Φ(|Z_T|) - c ≥ 0` by Lemma
`l.arcsine-potential` (a), and `≥ log 12` on `{T = τ_R}` (`log_twelve_le_potential_sub`), so Markov's inequality
gives the bound. -/
theorem log_twelve_mul_measure_le [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hZ : IsPlanarBrownian
    P Z z) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω)
    (hexit : ∀ D : Set ℂ, IsOpen D → z ∈ D → ∀ h : ℂ → ℝ, IsMVHarmonicOn D h → (∃ C : ℝ, ∀ w ∈ D, |h w| ≤ C) →
      Measurable ((frontier D).restrict h) → (∃ C : ℝ, ∀ y ∈ frontier D, |h y| ≤ C) →
      (∀ y ∈ frontier D, Tendsto h (𝓝[D] y) (𝓝 (h y))) →
      P {ω | hittingAfter Z (frontier D) 0 ω < ⊤} = 1 →
      h z = ∫ ω in {ω | hittingAfter Z (frontier D) 0 ω < ⊤},
        h (stoppedValue Z (hittingAfter Z (frontier D) 0) ω) ∂P)
    (hr : 0 < r) (hrR : r ≤ R / 8) (hzr : ‖z‖ ≤ r) {D : Set ℂ} (hD : IsOpen D) (hDR : ∀ w ∈ D, ‖w‖ < R)
    (hz : z ∈ D) (hy : ∀ t ∈ Set.Icc r (R / 4), ∃ y : ℂ, ‖y‖ = t ∧ y ∉ closure D) :
    Real.log 12 * P.real {ω | hittingAfter Z (frontier D) 0 ω = hittingAfter Z (Metric.sphere 0 R) 0 ω} ≤
      8 * Real.sqrt (r / R) := by
  have h : r < R / 4 := by linarith
  have hb : Bornology.IsBounded D := isBounded_iff_forall_norm_le.2 ⟨R, fun w hw => (hDR w hw).le⟩
  have hae := ae_hittingAfter_frontier_lt_top hZ hc hD hb hz
  have hX := measurable_stoppedValue_hittingAfter (isClosed_frontier (s := D)) hm hc
  have hXfr : ∀ᵐ ω ∂P, stoppedValue Z (hittingAfter Z (frontier D) 0) ω ∈ frontier D := by
    filter_upwards [hae] with ω hω
    exact stoppedValue_hittingAfter_mem isClosed_frontier (hc ω) hω
  -- line 1592, "`|Z_{T_n}| ≤ R`", from line 1573, "`T_n ≤ τ_R`" (`hittingAfter_frontier_le_sphere`)
  have hXR : ∀ᵐ ω ∂P, ‖stoppedValue Z (hittingAfter Z (frontier D) 0) ω‖ ≤ R := by
    filter_upwards [hae, hZ.ae_eval_zero] with ω hω h0
    have hT := hittingAfter_frontier_le_sphere hD hDR (hc ω) (by rw [h0]; exact hz)
    have hex : ∃ t, Z t ω ∈ frontier D := by
      by_contra hno
      exact hω.ne (hittingAfter_eq_top_iff.2 fun j _ hj => hno ⟨j, hj⟩)
    obtain ⟨t₁, ht₁, -, -⟩ := exists_hittingAfter_eq_coe isClosed_frontier (hc ω) hex
    rw [ht₁] at hT
    rw [stoppedValue, ht₁]
    exact norm_le_of_le_hittingAfter_sphere (hc ω) (by rw [h0]; exact (hDR z hz).le) hT
  obtain ⟨hΦ, hE⟩ := integral_potential_sub_le hr hrR hX hXR (by
      intro t ht
      obtain ⟨y, rfl, hyD⟩ := hy t ht
      obtain ⟨hI, hEq⟩ := integral_log_norm_stoppedValue_sub hZ hm hc hexit hD hb hz hyD
      exact ofReal_log_sub_le_lintegral hzr (fun e => hyD (by rw [← e]; exact subset_closure hz)) hI hEq)
  have ha := fun s : ℝ => ArcsinePotential.arcsine_potential_a circle_identity h s
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun ω => (∫ t, Real.log |‖stoppedValue Z (hittingAfter Z (frontier D) 0) ω‖ - t| ∂arcsineLaw r (R / 4)) -
      Real.log ((R / 4 - r) / 4))
    (ae_of_all _ fun ω => sub_nonneg.2 (ha _).2.1) (hΦ.sub (integrable_const _)) (Real.log 12)
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | hittingAfter Z (frontier D) 0 ω = hittingAfter Z (Metric.sphere 0 R) 0 ω} →
      ω ∈ {ω | Real.log 12 ≤
        (∫ t, Real.log |‖stoppedValue Z (hittingAfter Z (frontier D) 0) ω‖ - t| ∂arcsineLaw r (R / 4)) -
          Real.log ((R / 4 - r) / 4)} := by
    filter_upwards [hae] with ω hω heq
    have heq' : hittingAfter Z (frontier D) 0 ω = hittingAfter Z (Metric.sphere 0 R) 0 ω := heq
    have h1 : Z (hittingAfter Z (Metric.sphere 0 R) 0 ω).untopA ω ∈ Metric.sphere (0 : ℂ) R :=
      stoppedValue_hittingAfter_mem (Z := Z) (F := Metric.sphere (0 : ℂ) R) Metric.isClosed_sphere (hc ω)
        (by rw [← heq']; exact hω)
    have hmem : stoppedValue Z (hittingAfter Z (frontier D) 0) ω ∈ Metric.sphere (0 : ℂ) R := by
      show Z (hittingAfter Z (frontier D) 0 ω).untopA ω ∈ Metric.sphere (0 : ℂ) R
      rw [heq']
      exact h1
    rw [mem_sphere_zero_iff_norm.1 hmem]
    exact log_twelve_le_potential_sub hr hrR
  have hle : P.real {ω | hittingAfter Z (frontier D) 0 ω = hittingAfter Z (Metric.sphere 0 R) 0 ω} ≤
      P.real {ω | Real.log 12 ≤
        (∫ t, Real.log |‖stoppedValue Z (hittingAfter Z (frontier D) 0) ω‖ - t| ∂arcsineLaw r (R / 4)) -
          Real.log ((R / 4 - r) / 4)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hlog : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hle hlog]

variable {ω : Ω}

/-- FILL (lines 1572-1573, "the exit time of `Z` from the open set `D_n`", and lines 1626-1628): a continuous path
that is in the
open set `D` before the time `t₀ > 0` and outside `D` at `t₀` has `τ_{∂D} = t₀`: its exit time from `D` is `t₀`, at
which it is on `∂D` (`LatticeProb.openExitTime_mem_frontier`), and before `t₀` it is in `D`, which does not meet
`∂D`. -/
theorem hittingAfter_frontier_eq_coe {D : Set ℂ} (hD : IsOpen D) (hc : Continuous fun t => Z t ω) {t₀ : ℝ≥0}
    (ht₀ : 0 < t₀) (hin : ∀ s < t₀, Z s ω ∈ D) (hout : Z t₀ ω ∉ D) : hittingAfter Z (frontier D) 0 ω = t₀ := by
  have hexit : LatticeProb.openExitTime Z D ω = t₀ :=
    le_antisymm (LatticeProb.openExitTime_le_of_not_mem hout)
      (le_iInf fun t => ENNReal.coe_le_coe.2 (le_of_not_gt fun hlt => t.2 (hin _ hlt)))
  have hfr := LatticeProb.openExitTime_mem_frontier hD hc (hin 0 ht₀) (by rw [hexit]; exact ENNReal.coe_ne_top)
  rw [hexit, ENNReal.toNNReal_coe] at hfr
  obtain ⟨t₁, ht₁, hm₁, hb₁⟩ := exists_hittingAfter_eq_coe isClosed_frontier hc ⟨t₀, hfr⟩
  have h1 : t₁ = t₀ := by
    refine le_antisymm (le_of_not_gt fun hlt => hb₁ t₀ hlt hfr) (le_of_not_gt fun hlt => ?_)
    rw [hD.frontier_eq] at hm₁
    exact hm₁.2 (hin _ hlt)
  rw [ht₁, h1]

/-- Step 3, lines 1626-1628: "On the event `{τ_R < τ_K}`, the compact path `{Z_t : 0 ≤ t ≤ τ_R}` has positive distance
from `K`, so `T_n = τ_R` for all large `n`", for a continuous path that starts inside the circle of radius `R`: there
is `δ > 0` such that `τ_{∂D} = τ_R` for `D = {w : |w| < R, dist(w, K) > ε}`, for every `0 < ε < δ`. FILL: before `τ_R`
the path is inside the circle (intermediate value theorem); the distance to `K` attains its minimum on `[0, τ_R]`;
`hittingAfter_frontier_eq_coe`. -/
theorem exists_forall_hittingAfter_frontier_eq {K : Set ℂ} (hK : IsClosed K) (hKne : K.Nonempty)
    (hc : Continuous fun t => Z t ω) (h0 : ‖Z 0 ω‖ < R)
    (hlt : hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε < δ →
      hittingAfter Z (frontier {w : ℂ | ‖w‖ < R ∧ ε < Metric.infDist w K}) 0 ω =
        hittingAfter Z (Metric.sphere 0 R) 0 ω := by
  have hex : ∃ t, Z t ω ∈ Metric.sphere (0 : ℂ) R := by
    by_contra hno
    have htop : hittingAfter Z (Metric.sphere 0 R) 0 ω = ⊤ := hittingAfter_eq_top_iff.2 fun j _ hj => hno ⟨j, hj⟩
    rw [htop] at hlt
    exact not_top_lt hlt
  obtain ⟨t₀, ht₀, hmem, hbefore⟩ := exists_hittingAfter_eq_coe Metric.isClosed_sphere hc hex
  have hnorm : ‖Z t₀ ω‖ = R := mem_sphere_zero_iff_norm.1 hmem
  have hcn : Continuous fun t => ‖Z t ω‖ := hc.norm
  have hin : ∀ s < t₀, ‖Z s ω‖ < R := by
    intro s hs
    by_contra hge
    obtain ⟨u, hu, huR⟩ := intermediate_value_Icc zero_le hcn.continuousOn ⟨h0.le, not_lt.1 hge⟩
    exact hbefore u (hu.2.trans_lt hs) (mem_sphere_zero_iff_norm.2 huR)
  have ht₀pos : 0 < t₀ := by
    rcases eq_or_lt_of_le (zero_le (a := t₀)) with h | h
    · rw [← h] at hnorm
      exact absurd hnorm h0.ne
    · exact h
  have hlt' : (t₀ : WithTop ℝ≥0) < hittingAfter Z K 0 ω := by
    rw [← ht₀]
    exact hlt
  have hnotK : ∀ s ≤ t₀, Z s ω ∉ K := fun s hs =>
    notMem_of_lt_hittingAfter ((WithTop.coe_le_coe.2 hs).trans_lt hlt') zero_le
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le)
    ((Metric.continuous_infDist_pt K).comp hc).continuousOn
  refine ⟨Metric.infDist (Z x ω) K, (hK.notMem_iff_infDist_pos hKne).1 (hnotK x hx.2), fun ε hε => ?_⟩
  rw [ht₀]
  refine hittingAfter_frontier_eq_coe
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt K)))
    hc ht₀pos (fun s hs => ⟨hin s hs, hε.trans_le (hmin ⟨zero_le, hs.le⟩)⟩) fun hmem' => ?_
  exact hmem'.1.ne hnorm

/-- Lines 1559-1560: "if `z ∈ K`, then the probability in the theorem is zero" (`τ_K = 0`, since `Z_0 = z` almost
surely). -/
theorem measure_lt_eq_zero_of_mem [MeasurableSpace Ω] {P : Measure Ω} (hZ : IsPlanarBrownian P Z z) {K : Set ℂ} (hzK
    : z ∈ K) (F : Set ℂ) :
    P {ω | hittingAfter Z F 0 ω < hittingAfter Z K 0 ω} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hZ.ae_eval_zero] with ω h0 hlt
  have hle : hittingAfter Z K 0 ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem le_rfl (by rw [h0]; exact hzK)
  exact absurd (le_hittingAfter (u := Z) (s := F) (n := 0) ω) (not_le.2 (hlt.trans_le hle))

/-- The proof of Theorem `t.continuum-beurling` after the reductions (lines 1561-1638): for `r ≤ R/8` and `z ∉ K`,
`P_z{τ_R < τ_K} ≤ 8 √(r/R) / log 12`. For each integer `n > 1/dist(z, K)`, with `D_n = {w : |w| < R, dist(w, K) > 1/n}`
and `T_n = τ_{∂D_n}`, Steps 1 to 3 give `(log 12) P_z{T_n = τ_R} ≤ 8 √(r/R)` (`log_twelve_mul_measure_le`); on
`{τ_R < τ_K}` we have `T_n = τ_R` for all large `n` (`exists_forall_hittingAfter_frontier_eq`), and "By Fatou's lemma
it follows that `(log 12) P_z{τ_R < τ_K} ≤ liminf (log 12) P_z{T_n = τ_R} ≤ 8 √(r/R)`" (lines 1628-1637):
Fatou's lemma (`lintegral_liminf_le`) for the indicators of the events `{T_n = τ_R}`, whose liminf is at least the
indicator of `{τ_R < τ_K}` almost surely. -/
theorem measure_lt_le_of_small [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hZ : IsPlanarBrownian P
    Z z) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω)
    (hexit : ∀ D : Set ℂ, IsOpen D → z ∈ D → ∀ h : ℂ → ℝ, IsMVHarmonicOn D h → (∃ C : ℝ, ∀ w ∈ D, |h w| ≤ C) →
      Measurable ((frontier D).restrict h) → (∃ C : ℝ, ∀ y ∈ frontier D, |h y| ≤ C) →
      (∀ y ∈ frontier D, Tendsto h (𝓝[D] y) (𝓝 (h y))) →
      P {ω | hittingAfter Z (frontier D) 0 ω < ⊤} = 1 →
      h z = ∫ ω in {ω | hittingAfter Z (frontier D) 0 ω < ⊤},
        h (stoppedValue Z (hittingAfter Z (frontier D) 0) ω) ∂P)
    (hr : 0 < r) (hrR : r ≤ R / 8) {K : Set ℂ} (hK : IsCompact K)
    (hKR : Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K) (hzr : ‖z‖ ≤ r) (hzK : z ∉ K) :
    P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω} ≤
      ENNReal.ofReal (8 * Real.sqrt (r / R) / Real.log 12) := by
  have hR : 0 < R := by linarith
  have hKne : K.Nonempty := by
    obtain ⟨y, hy, -⟩ := hKR ⟨le_rfl, by linarith⟩
    exact ⟨y, hy⟩
  have hd : 0 < Metric.infDist z K := (hK.isClosed.notMem_iff_infDist_pos hKne).1 hzK
  have hlog : 0 < Real.log 12 := by linarith [two_lt_log_twelve]
  -- the events `{T_n = τ_R}`, and `(log 12) P{T_n = τ_R} ≤ 8 √(r/R)` for `n > 1/dist(z, K)`
  let A : ℕ → Set Ω := fun n =>
    {ω | hittingAfter Z (frontier {w : ℂ | ‖w‖ < R ∧ 1 / (n : ℝ) < Metric.infDist w K}) 0 ω =
      hittingAfter Z (Metric.sphere 0 R) 0 ω}
  have hbound : ∀ n : ℕ, 1 / Metric.infDist z K < n →
      P (A n) ≤ ENNReal.ofReal (8 * Real.sqrt (r / R) / Real.log 12) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := (one_div_pos.2 hd).trans hn
    have hzn : 1 / (n : ℝ) < Metric.infDist z K := by
      rw [div_lt_iff₀ hnpos]
      rw [div_lt_iff₀ hd] at hn
      linarith
    have h1 : Real.log 12 * P.real (A n) ≤ 8 * Real.sqrt (r / R) :=
      log_twelve_mul_measure_le hZ hm hc hexit hr hrR hzr
      (D := {w : ℂ | ‖w‖ < R ∧ 1 / (n : ℝ) < Metric.infDist w K})
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const (Metric.continuous_infDist_pt K)))
      (fun w hw => hw.1) ⟨by linarith, hzn⟩ (by
        intro t ht
        obtain ⟨y, hyK, hyt⟩ := hKR ⟨ht.1, by linarith [ht.2]⟩
        refine ⟨y, hyt, fun hycl => ?_⟩
        have hsub : closure {w : ℂ | ‖w‖ < R ∧ 1 / (n : ℝ) < Metric.infDist w K} ⊆
            {w : ℂ | 1 / (n : ℝ) ≤ Metric.infDist w K} :=
          closure_minimal (fun w hw => hw.2.le) (isClosed_le continuous_const (Metric.continuous_infDist_pt K))
        have h2 : 1 / (n : ℝ) ≤ Metric.infDist y K := hsub hycl
        rw [Metric.infDist_zero_of_mem hyK] at h2
        exact absurd h2 (not_le.2 (one_div_pos.2 hnpos)))
    have hreal : P (A n) = ENNReal.ofReal (P.real (A n)) := (ofReal_measureReal (measure_ne_top _ _)).symm
    rw [hreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hlog]
    linarith
  -- lines 1626-1628: on `{τ_R < τ_K}`, `T_n = τ_R` for all large `n`
  have hev : ∀ᵐ ω ∂P, ω ∈ {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω} →
      ∀ᶠ n : ℕ in atTop, ω ∈ A n := by
    filter_upwards [hZ.ae_eval_zero] with ω h0 hlt
    obtain ⟨δ, hδ, hall⟩ := exists_forall_hittingAfter_frontier_eq hK.isClosed hKne (hc ω)
      (by rw [h0]; linarith) hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine eventually_atTop.2 ⟨N, fun n hn => hall (1 / (n : ℝ)) ?_⟩
    have hNpos : (0 : ℝ) < N := (one_div_pos.2 hδ).trans hN
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hNpos hNn
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδ] at hN
    linarith [mul_le_mul_of_nonneg_left hNn hδ.le]
  -- lines 1628-1637: "By Fatou's lemma it follows that
  -- `(log 12) P_z{τ_R < τ_K} ≤ liminf (log 12) P_z{T_n = τ_R} ≤ 8 √(r/R)`" (divided by `log 12`)
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_eq_fun (measurable_hittingAfter isClosed_frontier hm hc)
      (measurable_hittingAfter Metric.isClosed_sphere hm hc)
  have hind : ∀ᵐ ω ∂P, {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}.indicator 1 ω ≤
      liminf (fun n : ℕ => (A n).indicator (1 : Ω → ℝ≥0∞) ω) atTop := by
    filter_upwards [hev] with ω hω
    by_cases hE : ω ∈ {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}
    · rw [Set.indicator_of_mem hE]
      exact le_liminf_of_le (by isBoundedDefault) ((hω hE).mono fun n hn => by
        rw [Set.indicator_of_mem hn])
    · rw [Set.indicator_of_notMem hE]
      exact zero_le
  have hfatou := lintegral_liminf_le (μ := P) (u := atTop)
    (f := fun n => (A n).indicator (1 : Ω → ℝ≥0∞)) fun n => measurable_one.indicator (hAm n)
  have hlim : liminf (fun n : ℕ => ∫⁻ ω, (A n).indicator (1 : Ω → ℝ≥0∞) ω ∂P) atTop ≤
      ENNReal.ofReal (8 * Real.sqrt (r / R) / Real.log 12) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / Metric.infDist z K)
    refine liminf_le_of_frequently_le' (Eventually.frequently (eventually_atTop.2 ⟨M, fun n hn => ?_⟩))
    rw [lintegral_indicator_one (hAm n)]
    exact hbound n (hM.trans_le (by exact_mod_cast hn))
  calc P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}
      = ∫⁻ ω, {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}.indicator 1 ω ∂P :=
        (lintegral_indicator_one (measurableSet_lt (measurable_hittingAfter Metric.isClosed_sphere hm hc)
          (measurable_hittingAfter hK.isClosed hm hc))).symm
    _ ≤ ∫⁻ ω, liminf (fun n : ℕ => (A n).indicator (1 : Ω → ℝ≥0∞) ω) atTop ∂P := lintegral_mono_ae hind
    _ ≤ liminf (fun n : ℕ => ∫⁻ ω, (A n).indicator (1 : Ω → ℝ≥0∞) ω ∂P) atTop := hfatou
    _ ≤ ENNReal.ofReal (8 * Real.sqrt (r / R) / Real.log 12) := hlim

/-- Theorem `t.continuum-beurling` (lines 1528-1539; proof lines 1558-1639), the Beurling estimate, for one process
`Z` of the class of the frozen statement, given the conclusion `hexit` of Lemma `l.harmonic-exit` for `Z` (its case
`E = ∅`, `f = h`): "Let `0 < r < R`, and let `K ⊂ ℝ²` be a compact set with `[r, R] ⊂ {|y| : y ∈ K}`. Then
`P_z{τ_R < τ_K} ≤ 4 √(r/R)` for every `z` with `|z| ≤ r`." Lines 1559-1561: "If `r > R/8`, then `4 √(r/R) > 1` and
there is nothing to prove, and if `z ∈ K`, then the probability in the theorem is zero. So we may assume that
`r ≤ R/8` and `z ∉ K`" (`measure_lt_eq_zero_of_mem`); then `measure_lt_le_of_small` and "Since `log 12 > 2`, this
proves the theorem" (line 1638, `two_lt_log_twelve`). -/
theorem _root_.LaplacianGrowth.Continuum.Brownian.continuum_beurling_of_exit [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t
    => Z t ω)
    (hexit : ∀ D : Set ℂ, IsOpen D → z ∈ D → ∀ h : ℂ → ℝ, IsMVHarmonicOn D h → (∃ C : ℝ, ∀ w ∈ D, |h w| ≤ C) →
      Measurable ((frontier D).restrict h) → (∃ C : ℝ, ∀ y ∈ frontier D, |h y| ≤ C) →
      (∀ y ∈ frontier D, Tendsto h (𝓝[D] y) (𝓝 (h y))) →
      P {ω | hittingAfter Z (frontier D) 0 ω < ⊤} = 1 →
      h z = ∫ ω in {ω | hittingAfter Z (frontier D) 0 ω < ⊤},
        h (stoppedValue Z (hittingAfter Z (frontier D) 0) ω) ∂P)
    (hr : 0 < r) (hrR : r < R) {K : Set ℂ} (hK : IsCompact K) (hKR : Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K)
    (hzr : ‖z‖ ≤ r) :
    (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal ≤ 4 * Real.sqrt (r / R) := by
  have hR : 0 < R := hr.trans hrR
  have hs : 0 ≤ Real.sqrt (r / R) := Real.sqrt_nonneg _
  by_cases h8 : R / 8 < r
  · have h1 : (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := P) (s := {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}))
      simpa using this
    have h2 : (1 / 4 : ℝ) ≤ Real.sqrt (r / R) := by
      rw [Real.le_sqrt' (by norm_num : (0 : ℝ) < 1 / 4), le_div_iff₀ hR]
      nlinarith
    linarith
  · by_cases hzK : z ∈ K
    · rw [measure_lt_eq_zero_of_mem hZ hzK, ENNReal.toReal_zero]
      positivity
    · have h1 := measure_lt_le_of_small hZ hm hc hexit hr (not_lt.1 h8) hK hKR hzr hzK
      have h2 := two_lt_log_twelve
      have hlog : 0 < Real.log 12 := by linarith
      have hB : 8 * Real.sqrt (r / R) / Real.log 12 ≤ 4 * Real.sqrt (r / R) := by
        rw [div_le_iff₀ hlog]
        nlinarith
      exact (ENNReal.toReal_le_of_le_ofReal (div_nonneg (by positivity) hlog.le) h1).trans hB

/-- Corollary `c.continuum-beurling` (lines 1644-1654; proof lines 1656-1662), for one process `Z` of the class of the
frozen statement, given the conclusion `hexit` of Lemma `l.harmonic-exit` for `Z`: "Let `R > 0`, and let `K ⊂ ℝ²` be a
compact connected set that contains the origin and meets the circle `𝔠_R`. Then for every `z ∈ ℝ²`,
`P_z{τ_R < τ_K} ≤ 4 √(|z|/R)`." Proof, lines 1657-1661: "If `z = 0`, then `z ∈ K` and the probability is zero. If
`|z| ≥ R/16`, then the right side is at least `1`. Otherwise `0 < |z| < R`, and the set `{|y| : y ∈ K}` is a connected
subset of the real line that contains `0` and `R`, so it contains the interval `[|z|, R]`, and the bound follows
from Theorem `t.continuum-beurling` with `r = |z|`." -/
theorem _root_.LaplacianGrowth.Continuum.Brownian.continuum_beurling_connected_of_exit [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω,
    Continuous fun t => Z t ω)
    (hexit : ∀ D : Set ℂ, IsOpen D → z ∈ D → ∀ h : ℂ → ℝ, IsMVHarmonicOn D h → (∃ C : ℝ, ∀ w ∈ D, |h w| ≤ C) →
      Measurable ((frontier D).restrict h) → (∃ C : ℝ, ∀ y ∈ frontier D, |h y| ≤ C) →
      (∀ y ∈ frontier D, Tendsto h (𝓝[D] y) (𝓝 (h y))) →
      P {ω | hittingAfter Z (frontier D) 0 ω < ⊤} = 1 →
      h z = ∫ ω in {ω | hittingAfter Z (frontier D) 0 ω < ⊤},
        h (stoppedValue Z (hittingAfter Z (frontier D) 0) ω) ∂P)
    (hR : 0 < R) {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K) (h0 : (0 : ℂ) ∈ K)
    (hKR : (K ∩ Metric.sphere 0 R).Nonempty) :
    (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal ≤ 4 * Real.sqrt (‖z‖ / R) := by
  by_cases hz0 : z = 0
  · rw [measure_lt_eq_zero_of_mem hZ (by rw [hz0]; exact h0), ENNReal.toReal_zero]
    positivity
  by_cases h16 : R / 16 ≤ ‖z‖
  · have h1 : (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := P) (s := {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}))
      simpa using this
    have h2 : (1 / 4 : ℝ) ≤ Real.sqrt (‖z‖ / R) := by
      rw [Real.le_sqrt' (by norm_num : (0 : ℝ) < 1 / 4), le_div_iff₀ hR]
      nlinarith
    linarith
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hzR : ‖z‖ < R := by linarith [not_le.1 h16]
    have himg : IsPreconnected ((fun y : ℂ => ‖y‖) '' K) := hKc.image _ continuous_norm.continuousOn
    obtain ⟨y, hyK, hyR⟩ := hKR
    have hIcc : Set.Icc (0 : ℝ) R ⊆ (fun y : ℂ => ‖y‖) '' K :=
      himg.Icc_subset ⟨0, h0, norm_zero⟩ ⟨y, hyK, mem_sphere_zero_iff_norm.1 hyR⟩
    exact continuum_beurling_of_exit hZ hm hc hexit hzpos hzR hK
      ((Set.Icc_subset_Icc_left hzpos.le).trans hIcc) le_rfl

end Process

end LaplacianGrowth.Continuum.Brownian.BeurlingEstimate
