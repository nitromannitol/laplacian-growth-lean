import LaplacianGrowth.Continuum.Basic
import LaplacianGrowth.Continuum.BrownianBridge
import LatticeProb.Prob.BrownianStrongMarkov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Stopping

/-!
# Planar Brownian motion: the strong Markov property at an almost surely finite stopping time

The proof of `l.harmonic-exit` in the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex`) uses "the strong Markov property at `T_k`" (lines 1473-1474), where `T_k`
(lines 1469-1471) are stopping times that are finite almost surely but not surely, and it uses the property "given the
path up to time `T_k`" (line 1475), that is, through an integral over the past at `T_k` and the restarted path.
`Continuum/BrownianBridge.lean` has the strong Markov property at a stopping time that is finite everywhere, as an
identity of probabilities (`IsPlanarBrownian.strongMarkov_restart`). This file passes to a stopping time
`τ : Ω → ℝ≥0∞` of the natural filtration of `Z`, on the event `{τ < ∞}`. The book takes the strong Markov property
as known and gives no proof: every result of this file is a FILL for lines 1473-1475.

The restarted path at `τ` is `t ↦ Z_{τ+t} - Z_τ`, written `fun t => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω`
and read on `{τ < ∞}` only.

* `IsPlanarBrownian.strongMarkov_restart_lt_top` (probability form): for `E` in the past at `τ` and a measurable set
  `Γ` of paths, `P(E ∩ {τ < ∞} ∩ {Z_{τ+·} - Z_τ ∈ Γ}) = P(E ∩ {τ < ∞}) P{Z_· - Z_0 ∈ Γ}`.
* `measurable_indicator_stoppedAt`, `measurable_stoppingTime_past`: the stopped value `Z_τ` on `{τ < ∞}` and `τ`
  itself are measurable with respect to the past at `τ`.
* `IsPlanarBrownian.setIntegral_restart_lt_top` (integrated form): for `Y` measurable with respect to the past at
  `τ`, `E` in the past at `τ` and `F` bounded measurable,
  `E[F(Y, Z_{τ+·} - Z_τ); E ∩ {τ < ∞}] = E[∫ F(Y, w) μ₀(dw); E ∩ {τ < ∞}]`, `μ₀` the law of `Z_· - Z_0`.
* `IsPlanarBrownian.integral_restart_of_ae_lt_top`: the same without the event, for `τ < ∞` almost surely.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

open LaplacianGrowth.Continuum.BrownianBridge

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### The stopping time `min τ n` -/

/-- FILL (for "the strong Markov property at `T_k`", lines 1473-1474 of the chapter on continuous potential theory, pin
65beea4): for a stopping time `τ` with values in `[0, ∞]` and `n < ∞`, `min τ n` is a finite stopping time. -/
theorem isStoppingTime_min_coe {𝔽 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime 𝔽 τ) (n : ℝ≥0) :
    IsStoppingTime 𝔽 fun ω => (((min (τ ω) (n : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ≥0∞) := by
  have e : (fun ω => (((min (τ ω) (n : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ≥0∞)) = fun ω => min (τ ω) (n : ℝ≥0∞) :=
    funext fun ω => ENNReal.coe_toNNReal ((min_le_right _ _).trans_lt ENNReal.coe_lt_top).ne
  rw [e]
  exact hτ.min_const n

/-- FILL (for "the strong Markov property at `T_k`", lines 1473-1474): if `E` is in the past at `τ`, then
`E ∩ {τ ≤ n}` is in the past at `min τ n`. -/
theorem measurableSet_inter_le_min_coe {𝔽 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime 𝔽 τ)
    {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) (n : ℝ≥0) :
    MeasurableSet[(isStoppingTime_min_coe hτ n).measurableSpace] (E ∩ {ω | τ ω ≤ (n : ℝ≥0∞)}) := by
  refine ⟨hE.1.inter (𝔽.le n _ (hτ n)), fun i => ?_⟩
  have h_eq : E ∩ {ω | τ ω ≤ (n : ℝ≥0∞)} ∩
      {ω | (((min (τ ω) (n : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ (i : ℝ≥0∞)} =
      E ∩ {ω | τ ω ≤ ((min n i : ℝ≥0) : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, ENNReal.coe_min, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [min_eq_left h2, ENNReal.coe_toNNReal (h2.trans_lt ENNReal.coe_lt_top).ne] at h3
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rw [min_eq_left h2, ENNReal.coe_toNNReal (h2.trans_lt ENNReal.coe_lt_top).ne]
      exact h3
  have h := 𝔽.mono (min_le_right n i) _ (hE.2 (min n i))
  exact h_eq ▸ h

/-! ### The probability form -/

/-- FILL (for "the strong Markov property at `T_k`", lines 1473-1474 of the chapter on continuous potential theory, pin
65beea4): the restart identity on the event `{τ ≤ n}`, from `IsPlanarBrownian.strongMarkov_restart` at the finite
stopping time `min τ n`, at which the restarted path is the restarted path at `τ` on `{τ ≤ n}`. -/
theorem strongMarkov_restart_le {Z : ℝ≥0 → Ω → ℂ} {z : ℂ} (hZ : IsPlanarBrownian P Z z)
    (hm : ∀ t, StronglyMeasurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (Filtration.natural Z hm) τ)
    {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) {Γ : Set (ℝ≥0 → ℂ)} (hΓ : MeasurableSet Γ) (n : ℝ≥0) :
    P (E ∩ {ω | τ ω ≤ (n : ℝ≥0∞)} ∩
        {ω | (fun t => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω) ∈ Γ}) =
      P (E ∩ {ω | τ ω ≤ (n : ℝ≥0∞)}) * P {ω | (fun t => Z t ω - Z 0 ω) ∈ Γ} := by
  have h := hZ.strongMarkov_restart hm hcont (fun ω => (min (τ ω) (n : ℝ≥0∞)).toNNReal)
    (isStoppingTime_min_coe hτ n) _ (measurableSet_inter_le_min_coe hτ hE n) Γ hΓ
  rw [← h]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  refine and_congr_right fun h2 => ?_
  rw [min_eq_left h2.2]

/-- STRONG MARKOV PROPERTY of planar Brownian motion at a stopping time, on the event that it is finite, probability
form (FILL for "By the strong Markov property at `T_k`", proof of `l.harmonic-exit`, lines 1473-1474 of the chapter on
continuous potential theory, pin 65beea4; the times `T_k` of lines 1469-1471 are finite almost surely, not surely).
Let `Z` be a planar Brownian motion from `z` with measurable values and continuous paths, `τ` a stopping time of its
natural filtration, `E` an event of the past at `τ` and `Γ` a measurable set of paths. Then
`P(E ∩ {τ < ∞} ∩ {Z_{τ+·} - Z_τ ∈ Γ}) = P(E ∩ {τ < ∞}) P{Z_· - Z_0 ∈ Γ}`.
From `strongMarkov_restart_le` and `{τ < ∞} = ⋃ n, {τ ≤ n}` (increasing union). -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.strongMarkov_restart_lt_top {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, StronglyMeasurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (Filtration.natural Z hm) τ)
    {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) {Γ : Set (ℝ≥0 → ℂ)} (hΓ : MeasurableSet Γ) :
    P (E ∩ {ω | τ ω < ⊤} ∩ {ω | (fun t => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω) ∈ Γ}) =
      P (E ∩ {ω | τ ω < ⊤}) * P {ω | (fun t => Z t ω - Z 0 ω) ∈ Γ} := by
  have hU : {ω | τ ω < ⊤} = ⋃ k : ℕ, {ω | τ ω ≤ ((k : ℝ≥0) : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt h.ne
      exact ⟨k, by simpa using hk.le⟩
    · rintro ⟨k, hk⟩
      exact hk.trans_lt ENNReal.coe_lt_top
  have hmono : Monotone fun k : ℕ => E ∩ {ω | τ ω ≤ ((k : ℝ≥0) : ℝ≥0∞)} := fun a b hab ω hω =>
    ⟨hω.1, (show τ ω ≤ ((a : ℝ≥0) : ℝ≥0∞) from hω.2).trans (ENNReal.coe_le_coe.2 (Nat.cast_le.2 hab))⟩
  have hmono' : Monotone fun k : ℕ => E ∩ {ω | τ ω ≤ ((k : ℝ≥0) : ℝ≥0∞)} ∩
      {ω | (fun t => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω) ∈ Γ} := fun a b hab =>
    Set.inter_subset_inter_left _ (hmono hab)
  rw [hU, Set.inter_iUnion, Set.iUnion_inter, hmono.measure_iUnion, hmono'.measure_iUnion, ENNReal.iSup_mul]
  exact iSup_congr fun k => strongMarkov_restart_le hZ hm hcont hτ hE hΓ k

/-! ### The stopped value is in the past -/

/-- FILL (for "given the path up to time `T_k`", line 1475 of the chapter on continuous potential theory, pin
65beea4): a stopping time `τ` is measurable with respect to the past at `τ`. This is Mathlib's
`IsStoppingTime.measurable`. -/
theorem measurable_stoppingTime_past {𝔽 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime 𝔽 τ) :
    Measurable[hτ.measurableSpace] τ :=
  hτ.measurable

/-- FILL (for "given the path up to time `T_k`", line 1475 of the chapter on continuous potential theory, pin
65beea4; the proof of `l.harmonic-exit` uses the point `Z_{T_k}`, line 1471, as part of the path up to time
`T_k`): for a process `Z` with measurable values and continuous paths and a stopping time `τ` of its natural
filtration, the stopped value `Z_τ` on `{τ < ∞}` (and `0` elsewhere) is measurable with respect to the past at `τ`.
From Mathlib's `measurable_stoppedValue` for a continuous adapted process. -/
theorem measurable_indicator_stoppedAt {Z : ℝ≥0 → Ω → ℂ} (hm : ∀ t, StronglyMeasurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (Filtration.natural Z hm) τ) :
    Measurable[hτ.measurableSpace] (Set.indicator {ω | τ ω < ⊤} fun ω => Z (τ ω).toNNReal ω) := by
  have hprog : IsStronglyProgressive (Filtration.natural Z hm) Z :=
    (Filtration.stronglyAdapted_natural hm).isStronglyProgressive_of_continuous hcont
  have hsv : Measurable[hτ.measurableSpace] (stoppedValue Z τ) := measurable_stoppedValue hprog hτ
  have hfin : MeasurableSet[hτ.measurableSpace] {ω | τ ω < ⊤} := hτ.measurable measurableSet_Iio
  have e : (Set.indicator {ω | τ ω < ⊤} fun ω => Z (τ ω).toNNReal ω) =
      Set.indicator {ω | τ ω < ⊤} (stoppedValue Z τ) := by
    funext ω
    by_cases h : ω ∈ {ω | τ ω < ⊤}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt (show τ ω < ⊤ from h))
      show Z (τ ω).toNNReal ω = Z (τ ω).untopA ω
      rw [← hr]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  rw [e]
  exact hsv.indicator hfin

/-! ### The integrated form -/

/-- FILL (for "given the path up to time `T_k`", line 1475 of the chapter on continuous potential theory, pin
65beea4): the restarted path at `τ` is a measurable function of `ω`. -/
theorem measurable_restart_toNNReal {Z : ℝ≥0 → Ω → ℂ} (hm : ∀ t, StronglyMeasurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (Filtration.natural Z hm) τ) :
    Measurable fun ω (t : ℝ≥0) => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω :=
  measurable_restart hm hcont (ENNReal.measurable_toNNReal.comp hτ.measurable')

/-- FILL (for "given the path up to time `T_k`", line 1475 of the chapter on continuous potential theory, pin
65beea4): on an event `E ∩ {τ < ∞}` with `E` in the past at `τ`, the joint law of a quantity `Y` measurable with
respect to the past at `τ` and of the restarted path at `τ` is the product of the law of `Y` on that event and the law
of the centred path `Z_· - Z_0`. From `IsPlanarBrownian.strongMarkov_restart_lt_top` on measurable rectangles. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.map_prod_restart_lt_top {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, StronglyMeasurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (Filtration.natural Z hm) τ)
    {α : Type*} [MeasurableSpace α] {Y : Ω → α} (hY : Measurable[hτ.measurableSpace] Y)
    {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) :
    Measure.map (fun ω => (Y ω, fun t : ℝ≥0 => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω))
        (P.restrict (E ∩ {ω | τ ω < ⊤})) =
      (Measure.map Y (P.restrict (E ∩ {ω | τ ω < ⊤}))).prod (P.map fun ω (t : ℝ≥0) => Z t ω - Z 0 ω) := by
  haveI : IsProbabilityMeasure P := hZ.isBrownianSpace.isProbabilityMeasure
  have hYm : Measurable Y := hY.mono hτ.measurableSpace_le le_rfl
  have hR := measurable_restart_toNNReal hm hcont hτ
  have hX : Measurable fun ω (t : ℝ≥0) => Z t ω - Z 0 ω :=
    measurable_pi_lambda _ fun t => (hm t).measurable.sub (hm 0).measurable
  haveI : IsFiniteMeasure (Measure.map Y (P.restrict (E ∩ {ω | τ ω < ⊤}))) :=
    ⟨by rw [Measure.map_apply hYm MeasurableSet.univ, Set.preimage_univ]
        exact measure_lt_top _ _⟩
  haveI : IsProbabilityMeasure (Measure.map (fun ω (t : ℝ≥0) => Z t ω - Z 0 ω) P) :=
    Measure.isProbabilityMeasure_map hX.aemeasurable
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  have hW : Measurable fun ω => (Y ω, fun t : ℝ≥0 => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω) :=
    hYm.prodMk hR
  rw [Measure.map_apply hW (hs.prod ht), Measure.restrict_apply (hW (hs.prod ht)),
    Measure.map_apply hYm hs, Measure.restrict_apply (hYm hs), Measure.map_apply hX ht]
  have hset : ((fun ω => (Y ω, fun t : ℝ≥0 => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω)) ⁻¹' (s ×ˢ t)) ∩
      (E ∩ {ω | τ ω < ⊤}) =
      (E ∩ (Y ⁻¹' s)) ∩ {ω | τ ω < ⊤} ∩
        {ω | (fun t : ℝ≥0 => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω) ∈ t} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_setOf_eq]
    tauto
  have hset' : Y ⁻¹' s ∩ (E ∩ {ω | τ ω < ⊤}) = (E ∩ (Y ⁻¹' s)) ∩ {ω | τ ω < ⊤} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
    tauto
  rw [hset, hset', hZ.strongMarkov_restart_lt_top hm hcont hτ (hE.inter (hY hs)) ht]
  rfl

/-- STRONG MARKOV PROPERTY of planar Brownian motion at a stopping time, on the event that it is finite, integrated
form (FILL for the strong Markov property in "By the strong Markov property at `T_k` and rotation invariance,
`Z_{T_{k+1}}` is uniformly distributed on that circle given the path up to time `T_k`", proof of `l.harmonic-exit`,
lines 1473-1475 of the chapter on continuous potential theory, pin 65beea4; rotation invariance is in
`Invariance.lean`). Let `Z` be a planar Brownian motion from `z` with measurable values and
continuous paths, `τ` a stopping time of its natural filtration, `Y` measurable with respect to the past at `τ`, `E` an
event of that past and `F` a bounded measurable function of the pair (value of `Y`, path). Then the expectation over
`E ∩ {τ < ∞}` of `F(Y, Z_{τ+·} - Z_τ)` is the expectation over `E ∩ {τ < ∞}` of `∫ F(Y, w) μ₀(dw)`, where `μ₀` is the
law of the centred path `Z_· - Z_0`. From `IsPlanarBrownian.map_prod_restart_lt_top` and Fubini's theorem. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.setIntegral_restart_lt_top {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, StronglyMeasurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (Filtration.natural Z hm) τ)
    {α : Type*} [MeasurableSpace α] {Y : Ω → α} (hY : Measurable[hτ.measurableSpace] Y)
    {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E)
    {F : α × (ℝ≥0 → ℂ) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ p, |F p| ≤ C) :
    ∫ ω in E ∩ {ω | τ ω < ⊤}, F (Y ω, fun t => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω) ∂P =
      ∫ ω in E ∩ {ω | τ ω < ⊤}, (∫ w, F (Y ω, w) ∂(P.map fun ω (t : ℝ≥0) => Z t ω - Z 0 ω)) ∂P := by
  haveI : IsProbabilityMeasure P := hZ.isBrownianSpace.isProbabilityMeasure
  have hYm : Measurable Y := hY.mono hτ.measurableSpace_le le_rfl
  have hX : Measurable fun ω (t : ℝ≥0) => Z t ω - Z 0 ω :=
    measurable_pi_lambda _ fun t => (hm t).measurable.sub (hm 0).measurable
  have hW : Measurable fun ω => (Y ω, fun t : ℝ≥0 => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω) :=
    hYm.prodMk (measurable_restart_toNNReal hm hcont hτ)
  haveI : IsFiniteMeasure (Measure.map Y (P.restrict (E ∩ {ω | τ ω < ⊤}))) :=
    ⟨by rw [Measure.map_apply hYm MeasurableSet.univ, Set.preimage_univ]
        exact measure_lt_top _ _⟩
  haveI : IsProbabilityMeasure (Measure.map (fun ω (t : ℝ≥0) => Z t ω - Z 0 ω) P) :=
    Measure.isProbabilityMeasure_map hX.aemeasurable
  have hint : Integrable F ((Measure.map Y (P.restrict (E ∩ {ω | τ ω < ⊤}))).prod
      (Measure.map (fun ω (t : ℝ≥0) => Z t ω - Z 0 ω) P)) :=
    Integrable.mono' (integrable_const C) hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (Real.norm_eq_abs _).le.trans (hFb p))
  have hG : StronglyMeasurable fun y : α =>
      ∫ w, F (y, w) ∂(Measure.map (fun ω (t : ℝ≥0) => Z t ω - Z 0 ω) P) :=
    hF.stronglyMeasurable.integral_prod_right'
  calc ∫ ω in E ∩ {ω | τ ω < ⊤}, F (Y ω, fun t => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω) ∂P
      = ∫ p, F p ∂(Measure.map
          (fun ω => (Y ω, fun t : ℝ≥0 => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω))
          (P.restrict (E ∩ {ω | τ ω < ⊤}))) :=
        (integral_map hW.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂((Measure.map Y (P.restrict (E ∩ {ω | τ ω < ⊤}))).prod
          (Measure.map (fun ω (t : ℝ≥0) => Z t ω - Z 0 ω) P)) := by
        rw [hZ.map_prod_restart_lt_top hm hcont hτ hY hE]
    _ = ∫ y, (∫ w, F (y, w) ∂(Measure.map (fun ω (t : ℝ≥0) => Z t ω - Z 0 ω) P))
          ∂(Measure.map Y (P.restrict (E ∩ {ω | τ ω < ⊤}))) := integral_prod _ hint
    _ = ∫ ω in E ∩ {ω | τ ω < ⊤}, (∫ w, F (Y ω, w) ∂(Measure.map
          (fun ω (t : ℝ≥0) => Z t ω - Z 0 ω) P)) ∂P :=
        integral_map hYm.aemeasurable hG.aestronglyMeasurable

/-- STRONG MARKOV PROPERTY of planar Brownian motion at an almost surely finite stopping time, integrated form (FILL
for the strong Markov property in "By the strong Markov property at `T_k` and rotation invariance, `Z_{T_{k+1}}` is
uniformly distributed on that circle given the path up to time `T_k`", proof of `l.harmonic-exit`, lines 1473-1475 of
the chapter on continuous potential theory, pin 65beea4; rotation invariance is in `Invariance.lean`). If `τ < ∞` almost
surely, `Y` is measurable with respect to the past at `τ` and `F` is bounded measurable, then
`E[F(Y, Z_{τ+·} - Z_τ)] = E[∫ F(Y, w) μ₀(dw)]`, where `μ₀` is the law of the centred path `Z_· - Z_0`. This is
`IsPlanarBrownian.setIntegral_restart_lt_top` with the sure event for `E`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.integral_restart_of_ae_lt_top {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, StronglyMeasurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (Filtration.natural Z hm) τ) (hfin : ∀ᵐ ω ∂P, τ ω < ⊤)
    {α : Type*} [MeasurableSpace α] {Y : Ω → α} (hY : Measurable[hτ.measurableSpace] Y)
    {F : α × (ℝ≥0 → ℂ) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ p, |F p| ≤ C) :
    ∫ ω, F (Y ω, fun t => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω) ∂P =
      ∫ ω, (∫ w, F (Y ω, w) ∂(P.map fun ω (t : ℝ≥0) => Z t ω - Z 0 ω)) ∂P := by
  have h := hZ.setIntegral_restart_lt_top hm hcont hτ hY (E := Set.univ) MeasurableSet.univ hF hFb
  have hr : P.restrict (Set.univ ∩ {ω | τ ω < ⊤}) = P := by
    rw [Set.univ_inter]
    exact Measure.restrict_eq_self_of_ae_mem hfin
  rwa [hr] at h

end LaplacianGrowth.Continuum.Brownian
