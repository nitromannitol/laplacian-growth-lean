import LaplacianGrowth.Continuum.ExercisesMuHarmonicMinimum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Adapted

/-!
# A random walk with step law `μ`, stopped at a bounded stopping time

For Exercise `x.mu-stopping-time` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter line 2354;
solution in `chapter-solutions.tex`, lines 525-534): if `h` is continuous with `∫ h(x + r y) dμ(y) = h(x)` for all `x`
and `r > 0`, and `(X_n)` is a random walk from `0` whose increments are independent with law `μ`, then
`(h(x + r X_n))_n` is a martingale for the natural filtration of `(X_n)`, and by optional stopping
`h(x) = E h(x + r X_T)` for a bounded stopping time `T`.
-/

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal

namespace LaplacianGrowth.Continuum.MuHarmonic

variable {d : ℕ} {S : Type*} [MeasurableSpace S]

/-! ### The walk: boundedness and independence of the next increment from the past -/

/-- FILL (integrability, solution line 527): the increments of the walk lie in `supp μ ⊂ 𝔹̄(0, R)` almost surely, so
`|X_n| ≤ n R` almost surely. -/
theorem ae_norm_walk_le {P : Measure S} {μ : Measure (EucSpace d)} {X : ℕ → S → EucSpace d}
    (hX : ∀ n, StronglyMeasurable (X n)) (hX0 : ∀ ω, X 0 ω = 0)
    (hlaw : ∀ n, P.map (fun ω => X (n + 1) ω - X n ω) = μ) {R : ℝ}
    (hR : μ.support ⊆ closedBall (0 : EucSpace d) R) (n : ℕ) : ∀ᵐ ω ∂P, ‖X n ω‖ ≤ n * R := by
  induction n with
  | zero => exact Eventually.of_forall fun ω => by simp [hX0 ω]
  | succ n ih =>
    have hξ : ∀ᵐ ω ∂P, X (n + 1) ω - X n ω ∈ μ.support := by
      have h1 : ∀ᵐ y ∂(P.map (fun ω => X (n + 1) ω - X n ω)), y ∈ μ.support := by
        rw [hlaw n]
        exact Measure.support_mem_ae
      exact ae_of_ae_map ((hX (n + 1)).measurable.sub (hX n).measurable).aemeasurable h1
    filter_upwards [ih, hξ] with ω h1 h2
    have h3 : ‖X (n + 1) ω - X n ω‖ ≤ R := mem_closedBall_zero_iff.1 (hR h2)
    calc ‖X (n + 1) ω‖ = ‖X n ω + (X (n + 1) ω - X n ω)‖ := by rw [add_sub_cancel]
      _ ≤ ‖X n ω‖ + ‖X (n + 1) ω - X n ω‖ := norm_add_le _ _
      _ ≤ n * R + R := add_le_add h1 h3
      _ = ((n + 1 : ℕ) : ℝ) * R := by push_cast; ring

/-- FILL (integrability, solution line 527): `h(x + r X_n)` is integrable, `h` being continuous and `X_n` bounded
almost surely (`ae_norm_walk_le`). -/
theorem integrable_walk {P : Measure S} [IsProbabilityMeasure P] {μ : Measure (EucSpace d)}
    (hK : IsCompact μ.support) {X : ℕ → S → EucSpace d} (hX : ∀ n, StronglyMeasurable (X n))
    (hX0 : ∀ ω, X 0 ω = 0) (hlaw : ∀ n, P.map (fun ω => X (n + 1) ω - X n ω) = μ) {g : EucSpace d → ℝ}
    (hg : Continuous g) (n : ℕ) : Integrable (fun ω => g (X n ω)) P := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EucSpace d)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EucSpace d) (n * R)).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound (hg.measurable.comp (hX n).measurable).aestronglyMeasurable C ?_
  filter_upwards [ae_norm_walk_le hX hX0 hlaw hR n] with ω hω
  exact hC _ (mem_closedBall_zero_iff.2 hω)

omit [MeasurableSpace S] in
/-- The walk up to time `n` is measurable with respect to its first `n` increments (`X_0 = 0` and
`X_{j+1} = X_j + (X_{j+1} - X_j)`). -/
theorem measurable_walk_iSup (X : ℕ → S → EucSpace d) (hX0 : ∀ ω, X 0 ω = 0) (n : ℕ) :
    ∀ j, j ≤ n →
      Measurable[⨆ k ∈ Set.Iio n, MeasurableSpace.comap (fun ω => X (k + 1) ω - X k ω) inferInstance] (X j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : X 0 = fun _ => 0 := funext hX0
    rw [h0]
    exact measurable_const
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 : Measurable[⨆ k ∈ Set.Iio n, MeasurableSpace.comap (fun ω => X (k + 1) ω - X k ω) inferInstance]
        (fun ω => X (j + 1) ω - X j ω) :=
      measurable_iff_comap_le.2 (le_iSup₂_of_le j (Set.mem_Iio.2 (by omega)) le_rfl)
    have h3 : X (j + 1) = fun ω => X j ω + (X (j + 1) ω - X j ω) :=
      funext fun ω => (add_sub_cancel _ _).symm
    rw [h3]
    exact h1.add h2

/-- The increment `X_{n+1} - X_n` is independent of the natural filtration of the walk at time `n` (the increments
being independent, and the walk up to time `n` a function of the first `n` of them, `measurable_walk_iSup`). -/
theorem indep_natural_incr {P : Measure S} {X : ℕ → S → EucSpace d} (hX : ∀ n, StronglyMeasurable (X n))
    (hX0 : ∀ ω, X 0 ω = 0) (hind : iIndepFun (fun n ω => X (n + 1) ω - X n ω) P) (n : ℕ) :
    Indep (Filtration.natural (β := fun _ => EucSpace d) X hX n)
      (MeasurableSpace.comap (fun ω => X (n + 1) ω - X n ω) inferInstance) P := by
  have hi : iIndep (fun k => MeasurableSpace.comap (fun ω => X (k + 1) ω - X k ω) inferInstance) P :=
    (iIndepFun_iff_iIndep (fun _ => inferInstance) _ P).1 hind
  have hle : ∀ k, MeasurableSpace.comap (fun ω => X (k + 1) ω - X k ω) inferInstance ≤ ‹MeasurableSpace S› :=
    fun k => measurable_iff_comap_le.1 ((hX (k + 1)).measurable.sub (hX k).measurable)
  have h := indep_iSup_of_disjoint hle hi (S := Set.Iio n) (T := {n}) (by simp)
  have hT : (⨆ k ∈ ({n} : Set ℕ), MeasurableSpace.comap (fun ω => X (k + 1) ω - X k ω) inferInstance) =
      MeasurableSpace.comap (fun ω => X (n + 1) ω - X n ω) inferInstance := by simp
  rw [hT] at h
  refine indep_of_indep_of_le_left h ?_
  show (⨆ j, ⨆ (_ : j ≤ n), MeasurableSpace.comap (X j) inferInstance) ≤ _
  exact iSup₂_le fun j hj => measurable_iff_comap_le.1 (measurable_walk_iSup X hX0 n j hj)

/-! ### The martingale `h(x + r X_n)` -/

/-- The integrand `(v, z) ↦ 1_A(v) g(v_n + z)` on (paths up to time `n`) × (next increment), whose integral is the
integral of `g(X_{n+1})` over an event of the natural filtration at time `n`. -/
noncomputable def walkKernel (n : ℕ) (A : Set (Set.Iic n → EucSpace d)) (g : EucSpace d → ℝ)
    (p : (Set.Iic n → EucSpace d) × EucSpace d) : ℝ :=
  A.indicator (fun _ => (1 : ℝ)) p.1 * g (p.1 ⟨n, Set.self_mem_Iic⟩ + p.2)

theorem measurable_walkKernel (n : ℕ) {A : Set (Set.Iic n → EucSpace d)} (hA : MeasurableSet A)
    {g : EucSpace d → ℝ} (hg : Continuous g) : Measurable (walkKernel n A g) := by
  show Measurable fun p : (Set.Iic n → EucSpace d) × EucSpace d =>
    A.indicator (fun _ => (1 : ℝ)) p.1 * g (p.1 ⟨n, Set.self_mem_Iic⟩ + p.2)
  exact ((measurable_const.indicator hA).comp measurable_fst).mul
    (hg.measurable.comp (((measurable_pi_apply _).comp measurable_fst).add measurable_snd))

/-- Integrating the next increment: `∫ 1_A(v) g(v_n + z) dμ(z) = 1_A(v) g(v_n)` when `∫ g(w + z) dμ(z) = g(w)`. -/
theorem integral_walkKernel {μ : Measure (EucSpace d)} (n : ℕ) (A : Set (Set.Iic n → EucSpace d))
    {g : EucSpace d → ℝ} (hmv : ∀ w : EucSpace d, ∫ z, g (w + z) ∂μ = g w) (v : Set.Iic n → EucSpace d) :
    ∫ z, walkKernel n A g (v, z) ∂μ = A.indicator (fun _ => (1 : ℝ)) v * g (v ⟨n, Set.self_mem_Iic⟩) := by
  show ∫ z, A.indicator (fun _ => (1 : ℝ)) v * g (v ⟨n, Set.self_mem_Iic⟩ + z) ∂μ = _
  rw [integral_const_mul, hmv]

omit [MeasurableSpace S] in
/-- The indicator of a preimage, as a product. -/
theorem indicator_preimage_eq {β : Type*} (Y : S → β) (A : Set β) (f : S → ℝ) (ω : S) :
    (Y ⁻¹' A).indicator f ω = A.indicator (fun _ => (1 : ℝ)) (Y ω) * f ω := by
  by_cases hω : Y ω ∈ A
  · rw [Set.indicator_of_mem (show ω ∈ Y ⁻¹' A from hω), Set.indicator_of_mem hω, one_mul]
  · rw [Set.indicator_of_notMem (show ω ∉ Y ⁻¹' A from hω), Set.indicator_of_notMem hω, zero_mul]

/-- Solution line 527 ("`(h(x + r X_n))` is a martingale"), on an event `s` of the natural filtration at time `n`:
`∫_s g(X_n) dP = ∫_s g(X_{n+1}) dP` when `∫ g(w + z) dμ(z) = g(w)` for all `w`. FILL: `s = {(X_0, …, X_n) ∈ A}`; the
increment `X_{n+1} - X_n` has law `μ` and is independent of `(X_0, …, X_n)` (`indep_natural_incr`), so the law of the
pair is the product measure, and Fubini's theorem integrates the increment first (`integral_walkKernel`). -/
theorem setIntegral_walk_succ {P : Measure S} [IsProbabilityMeasure P] {μ : Measure (EucSpace d)}
    [IsProbabilityMeasure μ] {X : ℕ → S → EucSpace d} (hX : ∀ n, StronglyMeasurable (X n))
    (hX0 : ∀ ω, X 0 ω = 0) (hind : iIndepFun (fun n ω => X (n + 1) ω - X n ω) P)
    (hlaw : ∀ n, P.map (fun ω => X (n + 1) ω - X n ω) = μ) {g : EucSpace d → ℝ} (hg : Continuous g)
    (hmv : ∀ w : EucSpace d, ∫ z, g (w + z) ∂μ = g w) (hint : ∀ n, Integrable (fun ω => g (X n ω)) P) (n : ℕ)
    {s : Set S} (hs : MeasurableSet[Filtration.natural (β := fun _ => EucSpace d) X hX n] s) :
    ∫ ω in s, g (X n ω) ∂P = ∫ ω in s, g (X (n + 1) ω) ∂P := by
  have hYm : Measurable (fun ω (j : Set.Iic n) => X j ω) :=
    measurable_pi_lambda _ fun j => (hX j).measurable
  have hξm : Measurable (fun ω => X (n + 1) ω - X n ω) := (hX (n + 1)).measurable.sub (hX n).measurable
  have hpair : Measurable (fun ω => ((fun (j : Set.Iic n) => X j ω), X (n + 1) ω - X n ω)) := hYm.prodMk hξm
  have hindep : IndepFun (fun ω (j : Set.Iic n) => X j ω) (fun ω => X (n + 1) ω - X n ω) P := by
    have h1 := indep_natural_incr hX hX0 hind n
    rw [Filtration.natural_eq_comap] at h1
    exact (IndepFun_iff_Indep _ _ _).2 h1
  rw [Filtration.natural_eq_comap] at hs
  obtain ⟨A, hA, rfl⟩ := hs
  have hKm := measurable_walkKernel n hA hg
  have hlawpair : P.map (fun ω => ((fun (j : Set.Iic n) => X j ω), X (n + 1) ω - X n ω)) =
      (P.map (fun ω (j : Set.Iic n) => X j ω)).prod μ := by
    rw [← hlaw n]
    exact (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hξm.aemeasurable).1 hindep
  have hcomp : ∀ ω, walkKernel n A g ((fun (j : Set.Iic n) => X j ω), X (n + 1) ω - X n ω) =
      ((fun ω (j : Set.Iic n) => X j ω) ⁻¹' A).indicator (fun ω => g (X (n + 1) ω)) ω := fun ω => by
    show A.indicator (fun _ => (1 : ℝ)) (fun j : Set.Iic n => X j ω) * g (X n ω + (X (n + 1) ω - X n ω)) = _
    rw [add_sub_cancel, indicator_preimage_eq]
  have hint1 : Integrable (walkKernel n A g) ((P.map (fun ω (j : Set.Iic n) => X j ω)).prod μ) := by
    rw [← hlawpair]
    refine (integrable_map_measure hKm.aestronglyMeasurable hpair.aemeasurable).2 ?_
    have hfun : (walkKernel n A g ∘ fun ω => ((fun (j : Set.Iic n) => X j ω), X (n + 1) ω - X n ω)) =
        ((fun ω (j : Set.Iic n) => X j ω) ⁻¹' A).indicator (fun ω => g (X (n + 1) ω)) := funext hcomp
    rw [hfun]
    exact (hint (n + 1)).indicator (hYm hA)
  have hm2 : Measurable (fun v : Set.Iic n → EucSpace d =>
      A.indicator (fun _ => (1 : ℝ)) v * g (v ⟨n, Set.self_mem_Iic⟩)) :=
    (measurable_const.indicator hA).mul (hg.measurable.comp (measurable_pi_apply _))
  calc ∫ ω in (fun ω (j : Set.Iic n) => X j ω) ⁻¹' A, g (X n ω) ∂P
      = ∫ ω, A.indicator (fun _ => (1 : ℝ)) (fun j : Set.Iic n => X j ω) * g (X n ω) ∂P := by
        rw [← integral_indicator (hYm hA)]
        exact integral_congr_ae (Eventually.of_forall fun ω => indicator_preimage_eq _ A _ ω)
    _ = ∫ v, A.indicator (fun _ => (1 : ℝ)) v * g (v ⟨n, Set.self_mem_Iic⟩)
          ∂(P.map (fun ω (j : Set.Iic n) => X j ω)) :=
        (integral_map hYm.aemeasurable hm2.aestronglyMeasurable).symm
    _ = ∫ v, ∫ z, walkKernel n A g (v, z) ∂μ ∂(P.map (fun ω (j : Set.Iic n) => X j ω)) :=
        integral_congr_ae (Eventually.of_forall fun v => (integral_walkKernel n A hmv v).symm)
    _ = ∫ p, walkKernel n A g p ∂((P.map (fun ω (j : Set.Iic n) => X j ω)).prod μ) :=
        (integral_prod _ hint1).symm
    _ = ∫ ω, walkKernel n A g ((fun (j : Set.Iic n) => X j ω), X (n + 1) ω - X n ω) ∂P := by
        rw [← hlawpair]
        exact integral_map hpair.aemeasurable hKm.aestronglyMeasurable
    _ = ∫ ω in (fun ω (j : Set.Iic n) => X j ω) ⁻¹' A, g (X (n + 1) ω) ∂P := by
        rw [← integral_indicator (hYm hA)]
        exact integral_congr_ae (Eventually.of_forall hcomp)

/-- Solution lines 526-527: let `h` be continuous with `∫ h(x + r y) dμ(y) = h(x)` for all `x` and `r > 0`. Then
`(h(x + r X_n))_{n ≥ 0}` is a martingale for the natural filtration of the walk (`setIntegral_walk_succ` with
`g(w) = h(x + r w)`, `integrable_walk`). -/
theorem martingale_walk {P : Measure S} [IsProbabilityMeasure P] {μ : Measure (EucSpace d)}
    [IsProbabilityMeasure μ] (hK : IsCompact μ.support) {X : ℕ → S → EucSpace d}
    (hX : ∀ n, StronglyMeasurable (X n)) (hX0 : ∀ ω, X 0 ω = 0)
    (hind : iIndepFun (fun n ω => X (n + 1) ω - X n ω) P)
    (hlaw : ∀ n, P.map (fun ω => X (n + 1) ω - X n ω) = μ) {h : EucSpace d → ℝ} (hc : Continuous h)
    (hmv : ∀ x : EucSpace d, ∀ r : ℝ, 0 < r → ∫ y, h (x + r • y) ∂μ = h x) (x : EucSpace d) {r : ℝ}
    (hr : 0 < r) :
    Martingale (fun n ω => h (x + r • X n ω)) (Filtration.natural (β := fun _ => EucSpace d) X hX) P := by
  have hg : Continuous (fun w : EucSpace d => h (x + r • w)) := by fun_prop
  have hmv' : ∀ w : EucSpace d, ∫ z, h (x + r • (w + z)) ∂μ = h (x + r • w) := fun w => by
    have e : ∀ z : EucSpace d, x + r • (w + z) = x + r • w + r • z := fun z => by rw [smul_add, add_assoc]
    simp only [e]
    exact hmv _ r hr
  have hint : ∀ n, Integrable (fun ω => h (x + r • X n ω)) P := fun n =>
    integrable_walk hK hX hX0 hlaw hg n
  exact martingale_of_setIntegral_eq_succ
    (fun n => hg.comp_stronglyMeasurable (Filtration.stronglyAdapted_natural hX n)) hint
    (fun n s hs => setIntegral_walk_succ hX hX0 hind hlaw hg hmv' hint n hs)

/-! ### Optional stopping -/

/-- `X_T` is measurable for a stopping time `T : S → ℕ` of the natural filtration of the walk. -/
theorem measurable_stopped_walk {X : ℕ → S → EucSpace d} (hX : ∀ n, StronglyMeasurable (X n)) {T : S → ℕ}
    (hT : IsStoppingTime (Filtration.natural (β := fun _ => EucSpace d) X hX)
      (fun ω => ((T ω : ℕ) : WithTop ℕ))) : Measurable (fun ω => X (T ω) ω) := by
  have hTm : ∀ n : ℕ, MeasurableSet {ω | T ω = n} := fun n => by
    have h1 : MeasurableSet {ω | ((T ω : ℕ) : WithTop ℕ) = ((n : ℕ) : WithTop ℕ)} :=
      (Filtration.natural (β := fun _ => EucSpace d) X hX).le n _ (hT.measurableSet_eq n)
    have h2 : {ω | T ω = n} = {ω | ((T ω : ℕ) : WithTop ℕ) = ((n : ℕ) : WithTop ℕ)} :=
      Set.ext fun ω => ⟨fun e => congrArg (fun k : ℕ => ((k : ℕ) : WithTop ℕ)) e, fun e => WithTop.coe_injective e⟩
    rw [h2]
    exact h1
  intro s hs
  have hpre : (fun ω => X (T ω) ω) ⁻¹' s = ⋃ n, ({ω | T ω = n} ∩ X n ⁻¹' s) := by
    ext ω
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun n => (hTm n).inter ((hX n).measurable hs)

/-- Solution lines 527-532: since `T` is bounded, by optional stopping `h(x) = E h(x + r X_T)` (Mathlib's optional
stopping inequality for the submartingales `h(x + r X_n)` and `-h(x + r X_n)`, between the stopping times `0` and
`T`; `X_0 = 0`). -/
theorem integral_stopped_walk {P : Measure S} [IsProbabilityMeasure P] {μ : Measure (EucSpace d)}
    [IsProbabilityMeasure μ] (hK : IsCompact μ.support) {X : ℕ → S → EucSpace d}
    (hX : ∀ n, StronglyMeasurable (X n)) (hX0 : ∀ ω, X 0 ω = 0)
    (hind : iIndepFun (fun n ω => X (n + 1) ω - X n ω) P)
    (hlaw : ∀ n, P.map (fun ω => X (n + 1) ω - X n ω) = μ) {h : EucSpace d → ℝ} (hc : Continuous h)
    (hmv : ∀ x : EucSpace d, ∀ r : ℝ, 0 < r → ∫ y, h (x + r • y) ∂μ = h x) (x : EucSpace d) {r : ℝ}
    (hr : 0 < r) {T : S → ℕ}
    (hT : IsStoppingTime (Filtration.natural (β := fun _ => EucSpace d) X hX)
      (fun ω => ((T ω : ℕ) : WithTop ℕ))) {N : ℕ} (hN : ∀ ω, T ω ≤ N) :
    ∫ ω, h (x + r • X (T ω) ω) ∂P = h x := by
  have hM := martingale_walk hK hX hX0 hind hlaw hc hmv x hr
  have h0 : IsStoppingTime (Filtration.natural (β := fun _ => EucSpace d) X hX)
      (fun _ => ((0 : ℕ) : WithTop ℕ)) := isStoppingTime_const _ _
  have hle : (fun _ : S => ((0 : ℕ) : WithTop ℕ)) ≤ fun ω => ((T ω : ℕ) : WithTop ℕ) :=
    fun ω => WithTop.coe_le_coe.2 (Nat.zero_le _)
  have hbdd : ∀ ω, ((T ω : ℕ) : WithTop ℕ) ≤ ((N : ℕ) : ℕ∞) := fun ω => by
    first
    | exact_mod_cast hN ω
    | exact WithTop.coe_le_coe.2 (hN ω)
  have h1 := hM.submartingale.expected_stoppedValue_mono h0 hT hle hbdd
  have h2 := hM.neg.submartingale.expected_stoppedValue_mono h0 hT hle hbdd
  have h1' : ∫ ω, h (x + r • X 0 ω) ∂P ≤ ∫ ω, h (x + r • X (T ω) ω) ∂P := h1
  have h2' : ∫ ω, -h (x + r • X 0 ω) ∂P ≤ ∫ ω, -h (x + r • X (T ω) ω) ∂P := h2
  have hM0 : ∫ ω, h (x + r • X 0 ω) ∂P = h x := by simp [hX0]
  rw [integral_neg, integral_neg] at h2'
  rw [hM0] at h1' h2'
  linarith

/-- `x.mu-stopping-time` (65beea4 chapter line 2354; solution lines 525-534): with `μ_T` the law of `X_T`,
`∫ h(x + r y) dμ_T(y) = E h(x + r X_T) = h(x)`. -/
theorem integral_map_stopped_walk {P : Measure S} [IsProbabilityMeasure P] {μ : Measure (EucSpace d)}
    [IsProbabilityMeasure μ] (hK : IsCompact μ.support) {X : ℕ → S → EucSpace d}
    (hX : ∀ n, StronglyMeasurable (X n)) (hX0 : ∀ ω, X 0 ω = 0)
    (hind : iIndepFun (fun n ω => X (n + 1) ω - X n ω) P)
    (hlaw : ∀ n, P.map (fun ω => X (n + 1) ω - X n ω) = μ) {h : EucSpace d → ℝ} (hc : Continuous h)
    (hmv : ∀ x : EucSpace d, ∀ r : ℝ, 0 < r → ∫ y, h (x + r • y) ∂μ = h x) (x : EucSpace d) {r : ℝ}
    (hr : 0 < r) {T : S → ℕ}
    (hT : IsStoppingTime (Filtration.natural (β := fun _ => EucSpace d) X hX)
      (fun ω => ((T ω : ℕ) : WithTop ℕ))) {N : ℕ} (hN : ∀ ω, T ω ≤ N) :
    ∫ y, h (x + r • y) ∂(P.map (fun ω => X (T ω) ω)) = h x := by
  have hg : Continuous (fun w : EucSpace d => h (x + r • w)) := by fun_prop
  rw [integral_map (measurable_stopped_walk hX hT).aemeasurable hg.aestronglyMeasurable]
  exact integral_stopped_walk hK hX hX0 hind hlaw hc hmv x hr hT hN

end LaplacianGrowth.Continuum.MuHarmonic
