import LatticeProb.Prob.BoundedStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Stopping

/-!
# Continuous-time optional stopping: a stopped martingale is a martingale

FILL: standard fact, not printed. The solution of `x.brownian-motion-superharmonic-nonnegative`
(`chapter-solutions.tex`, pin 65beea4, lines 1335-1336) uses it in one sentence: "It is bounded on bounded time
intervals, so we may stop it at a stopping time." This file proves that a real martingale with time `ℝ≥0` and
continuous paths, stopped at any stopping time `τ`, is again a martingale for the same filtration.

Route. The bounded optional sampling of Lattice-Probability (`LatticeProb.bounded_stopping_integrable_and_integral_eq_terminal`,
`Prob/BoundedStopping.lean`: the stopping time is approximated from above on dyadic grids, the stopped values converge
by continuity of the paths, and the expectations pass to the limit) gives `E M_σ = E M_t` for every stopping time
`σ ≤ t`. For `s ≤ t` and `A ∈ ℱ_s`, it is applied to `σ = s ∧ τ` on `A` and `σ = t ∧ τ` off `A`, and to `t ∧ τ`;
subtracting gives `∫_A M_{t∧τ} = ∫_A M_{s∧τ}`. Adaptedness of the stopped process comes from progressive
measurability of a continuous adapted process (Mathlib). The book's bound on bounded time intervals is not needed as
a hypothesis here: the stopped values on a grid are conditional expectations of the terminal value `M_t`, hence
uniformly integrable.

## Main results

* `isStoppingTime_piecewise_min`: `s ∧ τ` on `A ∈ ℱ_s`, `t ∧ τ` off `A`, is a stopping time.
* `integrable_stoppedProcess_of_continuous`: `M_{t∧τ}` is integrable.
* `setIntegral_stoppedProcess_eq`: `∫_A M_{t∧τ} = ∫_A M_{s∧τ}` for `s ≤ t` and `A ∈ ℱ_s`.
* `martingale_stoppedProcess_of_continuous`: `stoppedProcess M τ` is a martingale.
* `integrable_and_integral_stoppedValue_eq_of_bounded`, `setIntegral_stoppedProcess_eq_of_bounded`,
  `martingale_stoppedProcess_of_bounded`: the same under the printed reason, the bound `|M_r| ≤ C_t` for `r ≤ t`,
  which is the dominating function of bounded convergence along dyadic approximations `σ_n ↓ σ`. This is the form
  used for lines 1335-1336.

to upstream: Lattice-Probability
-/

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.BrownianD

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- FILL (lines 1335-1336, "we may stop it at a stopping time"): for `s ≤ t` and an event `A ∈ ℱ_s`, the time equal
to `s ∧ τ` on `A` and to `t ∧ τ` off `A` is a stopping time. Before time `s` both pieces are `τ`. -/
theorem isStoppingTime_piecewise_min {ℱ : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet[ℱ s] A) :
    IsStoppingTime ℱ
      (A.piecewise (fun ω => min (s : WithTop ℝ≥0) (τ ω)) fun ω => min (t : WithTop ℝ≥0) (τ ω)) := by
  have hs' : IsStoppingTime ℱ fun ω => min (s : WithTop ℝ≥0) (τ ω) := by
    simpa only [min_comm] using hτ.min_const s
  have ht' : IsStoppingTime ℱ fun ω => min (t : WithTop ℝ≥0) (τ ω) := by
    simpa only [min_comm] using hτ.min_const t
  intro r
  have e : {ω | A.piecewise (fun ω => min (s : WithTop ℝ≥0) (τ ω))
        (fun ω => min (t : WithTop ℝ≥0) (τ ω)) ω ≤ r} =
      A ∩ {ω | min (s : WithTop ℝ≥0) (τ ω) ≤ r} ∪ Aᶜ ∩ {ω | min (t : WithTop ℝ≥0) (τ ω) ≤ r} := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [Set.piecewise, hω]
  rw [e]
  by_cases hsr : s ≤ r
  · have hAr : MeasurableSet[ℱ r] A := ℱ.mono hsr _ hA
    exact (hAr.inter (hs' r)).union (hAr.compl.inter (ht' r))
  · have hrs : r < s := not_le.mp hsr
    have hs_not : ¬ (s : WithTop ℝ≥0) ≤ r := by exact_mod_cast not_le.mpr hrs
    have ht_not : ¬ (t : WithTop ℝ≥0) ≤ r := by exact_mod_cast not_le.mpr (hrs.trans_le hst)
    have e1 : {ω | min (s : WithTop ℝ≥0) (τ ω) ≤ r} = {ω | τ ω ≤ r} := by
      ext ω
      simp only [Set.mem_setOf_eq, min_le_iff, hs_not, false_or]
    have e2 : {ω | min (t : WithTop ℝ≥0) (τ ω) ≤ r} = {ω | τ ω ≤ r} := by
      ext ω
      simp only [Set.mem_setOf_eq, min_le_iff, ht_not, false_or]
    rw [e1, e2, ← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
    exact hτ r

/-- FILL (lines 1335-1336): the martingale stopped at `t ∧ τ` is integrable, by the bounded optional sampling of
Lattice-Probability. -/
theorem integrable_stoppedProcess_of_continuous {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hc : ∀ ω, Continuous fun t => M t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    Integrable (stoppedProcess M τ t) P := by
  have htτ : IsStoppingTime ℱ fun ω => min (t : WithTop ℝ≥0) (τ ω) := by
    simpa only [min_comm] using hτ.min_const t
  exact (LatticeProb.bounded_stopping_integrable_and_integral_eq_terminal hM htτ t (fun _ => min_le_left _ _)
    (Eventually.of_forall fun ω u => (hc ω).continuousAt.continuousWithinAt)).1

/-- FILL (lines 1335-1336): for `s ≤ t` and `A ∈ ℱ_s`, `∫_A M_{t∧τ} = ∫_A M_{s∧τ}`. Both `E M_σ` for the stopping
time `σ` of `isStoppingTime_piecewise_min` and `E M_{t∧τ}` equal `E M_t` (bounded optional sampling); the two
integrals agree off `A`. -/
theorem setIntegral_stoppedProcess_eq {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hc : ∀ ω, Continuous fun t => M t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, stoppedProcess M τ t ω ∂P = ∫ ω in A, stoppedProcess M τ s ω ∂P := by
  classical
  have hr : ∀ᵐ ω ∂P, ∀ u, ContinuousWithinAt (fun v => M v ω) (Set.Ioi u) u :=
    Eventually.of_forall fun ω u => (hc ω).continuousAt.continuousWithinAt
  have hAm : MeasurableSet A := ℱ.le s A hA
  have hσ := isStoppingTime_piecewise_min hτ hst hA
  have hσt : ∀ ω, A.piecewise (fun ω => min (s : WithTop ℝ≥0) (τ ω))
      (fun ω => min (t : WithTop ℝ≥0) (τ ω)) ω ≤ t := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hω]
      exact (min_le_left _ _).trans (by exact_mod_cast hst)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
      exact min_le_left _ _
  have htτ : IsStoppingTime ℱ fun ω => min (t : WithTop ℝ≥0) (τ ω) := by
    simpa only [min_comm] using hτ.min_const t
  obtain ⟨hσi, hσe⟩ :=
    LatticeProb.bounded_stopping_integrable_and_integral_eq_terminal hM hσ t hσt hr
  obtain ⟨hti, hte⟩ :=
    LatticeProb.bounded_stopping_integrable_and_integral_eq_terminal hM htτ t (fun _ => min_le_left _ _) hr
  have hpw : stoppedValue M (A.piecewise (fun ω => min (s : WithTop ℝ≥0) (τ ω))
      (fun ω => min (t : WithTop ℝ≥0) (τ ω))) =
      A.piecewise (stoppedProcess M τ s) (stoppedProcess M τ t) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [stoppedValue, stoppedProcess, Set.piecewise_eq_of_mem _ _ _ hω]
    · simp only [stoppedValue, stoppedProcess, Set.piecewise_eq_of_notMem _ _ _ hω]
  have hXt : Integrable (stoppedProcess M τ t) P := hti
  have hte' : ∫ ω, stoppedProcess M τ t ω ∂P = ∫ ω, M t ω ∂P := hte
  rw [hpw] at hσi hσe
  have hXs : IntegrableOn (stoppedProcess M τ s) A P :=
    (hσi.integrableOn (s := A)).congr_fun (fun ω hω => by simp [Set.piecewise_eq_of_mem _ _ _ hω]) hAm
  have h1 := integral_piecewise hAm hXs hXt.integrableOn (μ := P)
  have h2 := integral_add_compl hAm hXt (μ := P)
  linarith

/-- FILL (lines 1335-1336, "so we may stop it at a stopping time"): a real martingale with time `ℝ≥0` and
continuous paths, stopped at a stopping time `τ`, is a martingale for the same filtration. -/
theorem martingale_stoppedProcess_of_continuous {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hc : ∀ ω, Continuous fun t => M t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Martingale (stoppedProcess M τ) ℱ P := by
  have hprog := hM.stronglyAdapted.isStronglyProgressive_of_continuous hc
  have hadapt := hprog.stronglyAdapted_stoppedProcess hτ
  refine ⟨hadapt, fun s t hst => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    (integrable_stoppedProcess_of_continuous hM hc hτ t)
    (fun _ _ _ => (integrable_stoppedProcess_of_continuous hM hc hτ s).integrableOn)
    (fun _ hA _ => (setIntegral_stoppedProcess_eq hM hc hτ hst hA).symm)
    (hadapt s).aestronglyMeasurable).symm

/-! ### Lines 1335-1336: the bound on bounded time intervals, "so we may stop it"

The printed reason for stopping: the martingale is bounded on bounded time intervals. Optional stopping at a
stopping time `σ ≤ t` then goes as follows: discrete optional stopping at the dyadic approximations `σ_n ↓ σ`
(Lattice-Probability's `boundedDyadicApprox`, finite-valued), continuity of the paths (`M_{σ_n} → M_σ`), and bounded
convergence with the constant bound on `[0, t]` as the dominating function. -/

/-- Lines 1335-1336, "It is bounded on bounded time intervals, so we may stop it at a stopping time": if
`|M_r| ≤ C` for `r ≤ t`, then for a stopping time `σ ≤ t`, `M_σ` is integrable and `E M_σ = E M_t`.
FILL (optional stopping, standard): discrete optional stopping at the dyadic approximations `σ_n ↓ σ`
(`LatticeProb.finite_stopping_integral_eq_terminal`), continuity of the paths, and bounded convergence
(`tendsto_integral_of_dominated_convergence`) with the constant `C` as the dominating function. -/
theorem integrable_and_integral_stoppedValue_eq_of_bounded {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hc : ∀ ω, Continuous fun t => M t ω)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {t : ℝ≥0} (hσt : ∀ ω, σ ω ≤ t) {C : ℝ}
    (hC : ∀ r ≤ t, ∀ ω, |M r ω| ≤ C) :
    Integrable (stoppedValue M σ) P ∧ ∫ ω, stoppedValue M σ ω ∂P = ∫ ω, M t ω ∂P := by
  have hprog := hM.stronglyAdapted.isStronglyProgressive_of_continuous hc
  -- the bound: `|M_ρ| ≤ C` at every time `ρ ≤ t`
  have hbd : ∀ {ρ : Ω → WithTop ℝ≥0}, (∀ ω, ρ ω ≤ t) → ∀ ω, ‖stoppedValue M ρ ω‖ ≤ C := by
    intro ρ hρ ω
    rw [Real.norm_eq_abs]
    exact hC _ (WithTop.untopA_le (hρ ω)) ω
  have hmeas : ∀ {ρ : Ω → WithTop ℝ≥0}, IsStoppingTime ℱ ρ → (∀ ω, ρ ω ≤ t) →
      AEStronglyMeasurable (stoppedValue M ρ) P := fun hρ hρt =>
    ((stronglyMeasurable_stoppedValue_of_le hprog hρ hρt).mono (ℱ.le t)).aestronglyMeasurable
  have hσn : ∀ n, IsStoppingTime ℱ (LatticeProb.boundedDyadicApprox σ t n) :=
    LatticeProb.isStoppingTime_boundedDyadicApprox hσ t hσt
  have hσnt : ∀ n ω, LatticeProb.boundedDyadicApprox σ t n ω ≤ t := fun n ω =>
    (LatticeProb.boundedDyadicApprox_bounds t hσt n ω).2
  -- discrete optional stopping at `σ_n`
  have h1 : ∀ n, ∫ ω, stoppedValue M (LatticeProb.boundedDyadicApprox σ t n) ω ∂P = ∫ ω, M t ω ∂P := fun n =>
    LatticeProb.finite_stopping_integral_eq_terminal hM (hσn n)
      (LatticeProb.finite_range_boundedDyadicApprox t hσt n) t (hσnt n)
  -- continuity of the paths: `M_{σ_n} → M_σ`
  have h2 : ∀ ω, Tendsto (fun n => stoppedValue M (LatticeProb.boundedDyadicApprox σ t n) ω) atTop
      (nhds (stoppedValue M σ ω)) := fun ω =>
    LatticeProb.boundedDyadicApprox_stoppedValue_tendsto M t hσt ω fun _ =>
      (hc ω).continuousAt.continuousWithinAt
  -- bounded convergence: the constant `C` is the dominating function
  have h3 := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n => stoppedValue M (LatticeProb.boundedDyadicApprox σ t n)) (fun _ => C)
    (fun n => hmeas (hσn n) (hσnt n)) (integrable_const C) (fun n => ae_of_all _ (hbd (hσnt n)))
    (ae_of_all _ h2)
  simp only [h1] at h3
  exact ⟨Integrable.of_bound (hmeas hσ hσt) C (ae_of_all _ (hbd hσt)),
    tendsto_nhds_unique h3 tendsto_const_nhds⟩

/-- Lines 1335-1336 (FILL, as `setIntegral_stoppedProcess_eq`, with the bound): if `|M_r| ≤ C` for `r ≤ t`, then
for `s ≤ t` and `A ∈ ℱ_s`, `∫_A M_{t∧τ} = ∫_A M_{s∧τ}`. Both `E M_σ` for the stopping time `σ` of
`isStoppingTime_piecewise_min` and `E M_{t∧τ}` equal `E M_t` (`integrable_and_integral_stoppedValue_eq_of_bounded`);
the two integrals agree off `A`. -/
theorem setIntegral_stoppedProcess_eq_of_bounded {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hc : ∀ ω, Continuous fun t => M t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {s t : ℝ≥0} (hst : s ≤ t) {C : ℝ}
    (hC : ∀ r ≤ t, ∀ ω, |M r ω| ≤ C) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, stoppedProcess M τ t ω ∂P = ∫ ω in A, stoppedProcess M τ s ω ∂P := by
  classical
  have hAm : MeasurableSet A := ℱ.le s A hA
  have hσ := isStoppingTime_piecewise_min hτ hst hA
  have hσt : ∀ ω, A.piecewise (fun ω => min (s : WithTop ℝ≥0) (τ ω))
      (fun ω => min (t : WithTop ℝ≥0) (τ ω)) ω ≤ t := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hω]
      exact (min_le_left _ _).trans (by exact_mod_cast hst)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
      exact min_le_left _ _
  have htτ : IsStoppingTime ℱ fun ω => min (t : WithTop ℝ≥0) (τ ω) := by
    simpa only [min_comm] using hτ.min_const t
  obtain ⟨hσi, hσe⟩ := integrable_and_integral_stoppedValue_eq_of_bounded hM hc hσ hσt hC
  obtain ⟨hti, hte⟩ :=
    integrable_and_integral_stoppedValue_eq_of_bounded hM hc htτ (fun _ => min_le_left _ _) hC
  have hpw : stoppedValue M (A.piecewise (fun ω => min (s : WithTop ℝ≥0) (τ ω))
      (fun ω => min (t : WithTop ℝ≥0) (τ ω))) =
      A.piecewise (stoppedProcess M τ s) (stoppedProcess M τ t) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [stoppedValue, stoppedProcess, Set.piecewise_eq_of_mem _ _ _ hω]
    · simp only [stoppedValue, stoppedProcess, Set.piecewise_eq_of_notMem _ _ _ hω]
  have hXt : Integrable (stoppedProcess M τ t) P := hti
  have hte' : ∫ ω, stoppedProcess M τ t ω ∂P = ∫ ω, M t ω ∂P := hte
  rw [hpw] at hσi hσe
  have hXs : IntegrableOn (stoppedProcess M τ s) A P :=
    (hσi.integrableOn (s := A)).congr_fun (fun ω hω => by simp [Set.piecewise_eq_of_mem _ _ _ hω]) hAm
  have h1 := integral_piecewise hAm hXs hXt.integrableOn (μ := P)
  have h2 := integral_add_compl hAm hXt (μ := P)
  linarith

/-- Lines 1335-1336, "It is bounded on bounded time intervals, so we may stop it at a stopping time": a real
martingale with time `ℝ≥0` and continuous paths that is bounded on bounded time intervals (`|M_r| ≤ C_t` for
`r ≤ t`), stopped at a stopping time `τ`, is a martingale for the same filtration. The bound enters through
`integrable_and_integral_stoppedValue_eq_of_bounded`, as the dominating function of bounded convergence. -/
theorem martingale_stoppedProcess_of_bounded {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 m}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hc : ∀ ω, Continuous fun t => M t ω)
    (hb : ∀ t : ℝ≥0, ∃ C : ℝ, ∀ r ≤ t, ∀ ω, |M r ω| ≤ C)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Martingale (stoppedProcess M τ) ℱ P := by
  have hprog := hM.stronglyAdapted.isStronglyProgressive_of_continuous hc
  have hadapt := hprog.stronglyAdapted_stoppedProcess hτ
  have hint : ∀ u : ℝ≥0, Integrable (stoppedProcess M τ u) P := fun u => by
    obtain ⟨C, hC⟩ := hb u
    have htτ : IsStoppingTime ℱ fun ω => min (u : WithTop ℝ≥0) (τ ω) := by
      simpa only [min_comm] using hτ.min_const u
    exact (integrable_and_integral_stoppedValue_eq_of_bounded hM hc htτ (fun _ => min_le_left _ _) hC).1
  refine ⟨hadapt, fun s t hst => ?_⟩
  obtain ⟨C, hC⟩ := hb t
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t) (fun _ _ _ => (hint s).integrableOn)
    (fun _ hA _ => (setIntegral_stoppedProcess_eq_of_bounded hM hc hτ hst hC hA).symm)
    (hadapt s).aestronglyMeasurable).symm

end LaplacianGrowth.Continuum.BrownianD
