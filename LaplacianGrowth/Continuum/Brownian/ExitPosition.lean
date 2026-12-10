import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.Floor

/-!
# The first time and place at which a path reaches a circle about its starting point

The proof of the lemma `l.harmonic-exit` of the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex`, lines 1469-1471) lets "`T_{k+1}` be the first time after `T_k` at which `Z`
reaches the circle of radius `½ dist(Z_{T_k}, ∂D)` about `Z_{T_k}`", and applies the strong Markov property at `T_k`
(lines 1473-1474) to the path restarted at `T_k`. For that application the first time and the place at which a path
reaches the circle of radius `r` about its starting point must be measurable functions of the pair (radius, path) on
`ℝ × (ℝ≥0 → ℂ)`, where the space of paths `ℝ≥0 → ℂ` carries the product σ-algebra. The book does not discuss this
measurability: every result of this file is a FILL. No probability measure appears here.

* `circleTime r w : ℝ≥0∞`: defined for every function `w : ℝ≥0 → ℂ` through rational times only; for a continuous `w`
  it is the first time `t` with `r ≤ |w_t - w_0|` (`circleTime_eq`, `circleTime_le_iff`, `norm_lt_of_lt_circleTime`),
  and `⊤` if there is no such time.
* `circlePos r w : ℂ`: for a continuous `w`, the displacement `w_σ - w_0` at `σ = circleTime r w` (`circlePos_eq`), of
  modulus `r` if `0 < r` and `σ < ⊤` (`norm_circlePos`).
* `measurable_circleTime`, `measurable_circlePos`: both are measurable in the pair (radius, path).
* `circleTime_mul`, `circlePos_mul`, `circleTime_add`, `circlePos_add`: for every `w`, the behaviour under `w ↦ c w`
  with `|c| = 1` and under translations.
-/

open Filter Topology
open scoped NNReal ENNReal ComplexConjugate

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

variable {r : ℝ} {w : ℝ≥0 → ℂ}

/-! ### The first time on the circle -/

/-- FILL (measurability; book lines 1469-1470, "the first time ... at which `Z` reaches the circle"): the first time at
which the path `w` is at distance at least `r` from its starting point, defined through rational times only. For each
`n` take the infimum of the rational times `q ≥ 0` with `r - 1/(n+1) < |w_q - w_0|`, then the supremum over `n`. For a
continuous path this is the first time `t` with `r ≤ |w_t - w_0|` (`circleTime_eq`). -/
def circleTime (r : ℝ) (w : ℝ≥0 → ℂ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨅ q : ℚ, if r - 1 / ((n : ℝ) + 1) < ‖w (Real.toNNReal q) - w 0‖ then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else ⊤

/-- FILL (measurability): `circleTime` is measurable in the pair (radius, path), for the product σ-algebra on the
space of paths. -/
theorem measurable_circleTime : Measurable fun p : ℝ × (ℝ≥0 → ℂ) => circleTime p.1 p.2 := by
  unfold circleTime
  refine Measurable.iSup fun n => Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
  have h1 : Measurable fun p : ℝ × (ℝ≥0 → ℂ) => p.1 - 1 / ((n : ℝ) + 1) := measurable_fst.sub_const _
  have e1 : Measurable fun p : ℝ × (ℝ≥0 → ℂ) => p.2 (Real.toNNReal q) := (measurable_pi_apply _).comp measurable_snd
  have e0 : Measurable fun p : ℝ × (ℝ≥0 → ℂ) => p.2 0 := (measurable_pi_apply _).comp measurable_snd
  have h2 : Measurable fun p : ℝ × (ℝ≥0 → ℂ) => ‖p.2 (Real.toNNReal q) - p.2 0‖ := (e1.sub e0).norm
  exact measurableSet_lt h1 h2

/-- FILL: if a continuous path is at distance at least `r` from its starting point at time `s`, then
`circleTime r w ≤ s`. -/
theorem circleTime_le_of_le_norm (hw : Continuous w) {s : ℝ≥0} (hs : r ≤ ‖w s - w 0‖) : circleTime r w ≤ s := by
  refine iSup_le fun n => le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hc1 : Continuous fun u : ℝ≥0 => ‖w u - w 0‖ := (hw.sub continuous_const).norm
  have hU : {u : ℝ≥0 | r - 1 / ((n : ℝ) + 1) < ‖w u - w 0‖} ∩ {u : ℝ≥0 | (u : ℝ≥0∞) < b} ∈ 𝓝 s :=
    ((isOpen_lt continuous_const hc1).inter (isOpen_lt ENNReal.continuous_coe continuous_const)).mem_nhds
      ⟨by show r - 1 / ((n : ℝ) + 1) < ‖w s - w 0‖; linarith, hb⟩
  obtain ⟨u, hsu, hu⟩ := exists_Ico_subset_of_mem_nhds hU ⟨s + 1, lt_add_one s⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hsu)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := s.coe_nonneg.trans hq1.le
  have hqc : ((Real.toNNReal q : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
  have hqmem : Real.toNNReal q ∈ Set.Ico s u :=
    ⟨NNReal.coe_le_coe.1 (by rw [hqc]; exact hq1.le), NNReal.coe_lt_coe.1 (by rw [hqc]; exact hq2)⟩
  obtain ⟨h1, h2⟩ := hu hqmem
  have h1' : r - 1 / ((n : ℝ) + 1) < ‖w (Real.toNNReal q) - w 0‖ := h1
  have h2' : ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < b := h2
  exact (iInf_le _ q).trans (by rw [if_pos h1']; exact h2'.le)

/-- FILL: if a continuous path stays at distance less than `r` from its starting point before time `T`, then
`T ≤ circleTime r w`. The maximum of the distance over a compact interval of times is less than `r`. -/
theorem le_circleTime_of_forall_lt (hw : Continuous w) {T : ℝ≥0} (h : ∀ s < T, ‖w s - w 0‖ < r) :
    (T : ℝ≥0∞) ≤ circleTime r w := by
  refine le_of_forall_lt fun c hc => ?_
  lift c to ℝ≥0 using (hc.trans_le le_top).ne
  have hcT : c < T := ENNReal.coe_lt_coe.1 hc
  obtain ⟨c', hcc', hc'T⟩ := exists_between hcT
  have hc1 : Continuous fun u : ℝ≥0 => ‖w u - w 0‖ := (hw.sub continuous_const).norm
  have h0c : (0 : ℝ≥0) ≤ c' := bot_le
  obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := c')).exists_isMaxOn ⟨0, le_rfl, h0c⟩
    hc1.continuousOn
  have hM : ‖w x - w 0‖ < r := h x (hx.2.trans_lt hc'T)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hM)
  unfold circleTime
  refine (ENNReal.coe_lt_coe.2 hcc').trans_le (le_iSup_of_le n (le_iInf fun q => ?_))
  split_ifs with hq
  · by_contra hlt
    have hle : Real.toNNReal q ≤ c' := (ENNReal.coe_lt_coe.1 (not_le.1 hlt)).le
    have hqx : ‖w (Real.toNNReal q) - w 0‖ ≤ ‖w x - w 0‖ := isMaxOn_iff.1 hmax _ ⟨bot_le, hle⟩
    linarith
  · exact le_top

/-- FILL: for a continuous path, `circleTime r w ≤ t` if and only if the path is at distance at least `r` from its
starting point at some time `s ≤ t`. -/
theorem circleTime_le_iff (hw : Continuous w) {t : ℝ≥0} :
    circleTime r w ≤ t ↔ ∃ s ≤ t, r ≤ ‖w s - w 0‖ := by
  refine ⟨fun h => ?_, fun ⟨s, hst, hs⟩ => (circleTime_le_of_le_norm hw hs).trans (ENNReal.coe_le_coe.2 hst)⟩
  by_contra hex
  have hne : ∀ s ≤ t, ‖w s - w 0‖ < r := fun s hs => not_le.1 fun h' => hex ⟨s, hs, h'⟩
  have hU : {u : ℝ≥0 | ‖w u - w 0‖ < r} ∈ 𝓝 t :=
    (isOpen_lt (hw.sub continuous_const).norm continuous_const).mem_nhds (hne t le_rfl)
  obtain ⟨u, htu, hu⟩ := exists_Ico_subset_of_mem_nhds hU ⟨t + 1, lt_add_one t⟩
  have hle : (u : ℝ≥0∞) ≤ circleTime r w := le_circleTime_of_forall_lt hw fun s hs =>
    (le_or_gt s t).elim (hne s) fun hts => hu ⟨hts.le, hs⟩
  exact absurd (ENNReal.coe_le_coe.1 (hle.trans h)) (not_le.2 htu)

/-- FILL: before the time `circleTime r w` a continuous path is in the open disk of radius `r` about its starting
point. -/
theorem norm_lt_of_lt_circleTime (hw : Continuous w) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < circleTime r w) :
    ‖w s - w 0‖ < r := by
  by_contra h
  exact absurd (circleTime_le_of_le_norm hw (not_lt.1 h)) (not_le.2 hs)

/-- FILL (book lines 1469-1470, "the first time ... at which `Z` reaches the circle"): for a continuous path,
`circleTime r w` is the infimum in `ℝ≥0∞` of the times at distance at least `r` from the starting point (`⊤` if there
is no such time). -/
theorem circleTime_eq (hw : Continuous w) :
    circleTime r w = ⨅ t : {t : ℝ≥0 // r ≤ ‖w t - w 0‖}, ((t : ℝ≥0) : ℝ≥0∞) := by
  refine le_antisymm (le_iInf fun t => circleTime_le_of_le_norm hw t.2) ?_
  rcases eq_or_ne (circleTime r w) ⊤ with h | h
  · rw [h]; exact le_top
  · have hT := ENNReal.coe_toNNReal h
    obtain ⟨s, hsT, hs⟩ := (circleTime_le_iff hw).1 hT.ge
    exact (iInf_le _ ⟨s, hs⟩).trans ((ENNReal.coe_le_coe.2 hsT).trans hT.le)

/-- FILL: the infimum is attained. If `circleTime r w` is finite, a continuous path is at distance at least `r` from
its starting point at that time. -/
theorem le_norm_at_circleTime (hw : Continuous w) (h : circleTime r w < ⊤) :
    r ≤ ‖w (circleTime r w).toNNReal - w 0‖ := by
  have hT := ENNReal.coe_toNNReal h.ne
  obtain ⟨s, hsT, hs⟩ := (circleTime_le_iff hw).1 hT.ge
  have hle : (circleTime r w).toNNReal ≤ s := ENNReal.coe_le_coe.1 (hT.trans_le (circleTime_le_of_le_norm hw hs))
  rwa [le_antisymm hle hsT]

/-- FILL: up to the time `circleTime r w` (included, if it is finite) a continuous path is in the closed disk of radius
`r > 0` about its starting point. -/
theorem norm_le_of_le_circleTime (hw : Continuous w) (hr : 0 < r) {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ circleTime r w) :
    ‖w s - w 0‖ ≤ r := by
  have hlt : ∀ u ∈ Set.Iio s, ‖w u - w 0‖ ≤ r := fun u hu =>
    (norm_lt_of_lt_circleTime hw ((ENNReal.coe_lt_coe.2 hu).trans_le hs)).le
  have hs0 : (0 : ℝ≥0) ≤ s := bot_le
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · rw [← h0, sub_self, norm_zero]; exact hr.le
  · have hcl : s ∈ closure (Set.Iio s) := by rw [closure_Iio' (a := s) ⟨0, h0⟩]; exact Set.self_mem_Iic
    exact le_on_closure hlt (hw.sub continuous_const).norm.continuousOn continuous_const.continuousOn hcl

/-- FILL (book line 1470, "reaches the circle"): if `0 < r` and `circleTime r w` is finite, a continuous path is at
distance exactly `r` from its starting point at that time. -/
theorem norm_at_circleTime (hw : Continuous w) (hr : 0 < r) (h : circleTime r w < ⊤) :
    ‖w (circleTime r w).toNNReal - w 0‖ = r :=
  le_antisymm (norm_le_of_le_circleTime hw hr (ENNReal.coe_toNNReal h.ne).le) (le_norm_at_circleTime hw h)

/-! ### The place on the circle -/

/-- FILL (measurability): the displacement of the path from its starting point at the time `⌈(m+1) σ⌉ / (m+1)`, where
`σ = circleTime r w` (taken as `0` if `σ = ⊤`). These times take countably many values and tend to `σ` from the
right. -/
def circleApproxPos (m : ℕ) (r : ℝ) (w : ℝ≥0 → ℂ) : ℂ :=
  w ((⌈((m : ℝ≥0) + 1) * (circleTime r w).toNNReal⌉₊ : ℝ≥0) / ((m : ℝ≥0) + 1)) - w 0

open Classical in
/-- FILL (measurability; book line 1474, "`Z_{T_{k+1}}`"): the displacement of the path from its starting point at the
time `circleTime r w`, defined for every function `w` as the limit of the displacements `circleApproxPos m r w` if they
converge, and `0` otherwise. For a continuous path it is `w_σ - w_0` with `σ = circleTime r w` (`circlePos_eq`). -/
def circlePos (r : ℝ) (w : ℝ≥0 → ℂ) : ℂ :=
  if ∃ c, Tendsto (fun m => circleApproxPos m r w) atTop (𝓝 c) then limUnder atTop (fun m => circleApproxPos m r w)
  else 0

/-- FILL (measurability): `circleApproxPos m` is measurable in the pair (radius, path). -/
theorem measurable_circleApproxPos (m : ℕ) : Measurable fun p : ℝ × (ℝ≥0 → ℂ) => circleApproxPos m p.1 p.2 := by
  have hF : Measurable fun p : (ℝ≥0 → ℂ) × ℕ => p.1 ((p.2 : ℝ≥0) / ((m : ℝ≥0) + 1)) :=
    measurable_from_prod_countable_left fun k =>
      show Measurable fun x : ℝ≥0 → ℂ => x ((k : ℝ≥0) / ((m : ℝ≥0) + 1)) from measurable_pi_apply _
  have hk : Measurable fun p : ℝ × (ℝ≥0 → ℂ) => ⌈((m : ℝ≥0) + 1) * (circleTime p.1 p.2).toNNReal⌉₊ :=
    (measurable_const.mul (ENNReal.measurable_toNNReal.comp measurable_circleTime)).nat_ceil
  exact (hF.comp (measurable_snd.prodMk hk)).sub ((measurable_pi_apply 0).comp measurable_snd)

/-- FILL (measurability): `circlePos` is measurable in the pair (radius, path), for the product σ-algebra on the space
of paths. -/
theorem measurable_circlePos : Measurable fun p : ℝ × (ℝ≥0 → ℂ) => circlePos p.1 p.2 := by
  have hs : ∀ m, MeasureTheory.StronglyMeasurable fun p : ℝ × (ℝ≥0 → ℂ) => circleApproxPos m p.1 p.2 :=
    fun m => (measurable_circleApproxPos m).stronglyMeasurable
  unfold circlePos
  exact Measurable.ite (MeasureTheory.StronglyMeasurable.measurableSet_exists_tendsto hs)
    (MeasureTheory.StronglyMeasurable.limUnder hs).measurable measurable_const

/-- FILL: the times `⌈(m+1) σ⌉ / (m+1)` tend to `σ`. -/
theorem tendsto_ceil_div (σ : ℝ≥0) :
    Tendsto (fun m : ℕ => (⌈((m : ℝ≥0) + 1) * σ⌉₊ : ℝ≥0) / ((m : ℝ≥0) + 1)) atTop (𝓝 σ) := by
  have hpos : ∀ m : ℕ, (0 : ℝ≥0) < (m : ℝ≥0) + 1 := fun m => by positivity
  have hup : Tendsto (fun m : ℕ => σ + 1 / ((m : ℝ≥0) + 1)) atTop (𝓝 σ) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun m => ?_) (fun m => ?_)
  · show σ ≤ _
    rw [le_div_iff₀ (hpos m), mul_comm]
    exact Nat.le_ceil _
  · show _ ≤ σ + 1 / ((m : ℝ≥0) + 1)
    have e : (σ + 1 / ((m : ℝ≥0) + 1)) * ((m : ℝ≥0) + 1) = ((m : ℝ≥0) + 1) * σ + 1 := by
      rw [add_mul, one_div, inv_mul_cancel₀ (hpos m).ne']; ring
    rw [div_le_iff₀ (hpos m), e]
    exact (Nat.ceil_lt_add_one bot_le).le

/-- FILL (book line 1474, "`Z_{T_{k+1}}`"): for a continuous path, `circlePos r w` is the displacement from the
starting point at the time `circleTime r w` (at time `0` if `circleTime r w = ⊤`). -/
theorem circlePos_eq (hw : Continuous w) : circlePos r w = w (circleTime r w).toNNReal - w 0 := by
  have h : Tendsto (fun m => circleApproxPos m r w) atTop (𝓝 (w (circleTime r w).toNNReal - w 0)) :=
    ((hw.tendsto _).comp (tendsto_ceil_div _)).sub_const _
  rw [circlePos, if_pos ⟨_, h⟩, h.limUnder_eq]

/-- FILL (book lines 1470-1471, "the circle of radius ..."): if `0 < r` and `circleTime r w` is finite, the
displacement `circlePos r w` of a continuous path has modulus `r`. -/
theorem norm_circlePos (hw : Continuous w) (hr : 0 < r) (h : circleTime r w < ⊤) : ‖circlePos r w‖ = r := by
  rw [circlePos_eq hw, norm_at_circleTime hw hr h]

/-! ### Rotations, translations and the reflection across the real axis -/

/-- FILL: if `L` is a continuous map of `ℂ` with a continuous left inverse and `L 0 = 0`, and the displacements
`circleApproxPos` of `w'` are the images under `L` of those of `w`, then `circlePos r w' = L (circlePos r w)`. -/
theorem circlePos_map {L L' : ℂ → ℂ} (hL : Continuous L) (hL' : Continuous L') (hinv : ∀ z, L' (L z) = z)
    (hL0 : L 0 = 0) {w w' : ℝ≥0 → ℂ} (h : ∀ m, circleApproxPos m r w' = L (circleApproxPos m r w)) :
    circlePos r w' = L (circlePos r w) := by
  have happ : (fun m => circleApproxPos m r w') = fun m => L (circleApproxPos m r w) := funext h
  unfold circlePos
  rw [happ]
  by_cases hex : ∃ a, Tendsto (fun m => circleApproxPos m r w) atTop (𝓝 a)
  · obtain ⟨a, ha⟩ := hex
    have ha' : Tendsto (fun m => L (circleApproxPos m r w)) atTop (𝓝 (L a)) := (hL.tendsto a).comp ha
    rw [if_pos ⟨L a, ha'⟩, if_pos ⟨a, ha⟩, ha'.limUnder_eq, ha.limUnder_eq]
  · have hex' : ¬ ∃ a, Tendsto (fun m => L (circleApproxPos m r w)) atTop (𝓝 a) := by
      rintro ⟨a, ha⟩
      refine hex ⟨L' a, ?_⟩
      have h2 := (hL'.tendsto a).comp ha
      simpa only [Function.comp_def, hinv] using h2
    rw [if_neg hex', if_neg hex, hL0]

/-- FILL (used for rotation invariance, book line 1474): `circleTime` is invariant under `w ↦ c w` with `|c| = 1`, for
every function `w`. -/
theorem circleTime_mul {c : ℂ} (hc : ‖c‖ = 1) (r : ℝ) (w : ℝ≥0 → ℂ) :
    circleTime r (fun t => c * w t) = circleTime r w := by
  simp only [circleTime, ← mul_sub, norm_mul, hc, one_mul]

/-- FILL (used for rotation invariance, book line 1474): `circlePos r (c w) = c circlePos r w` if `|c| = 1`, for every
function `w`. -/
theorem circlePos_mul {c : ℂ} (hc : ‖c‖ = 1) (r : ℝ) (w : ℝ≥0 → ℂ) :
    circlePos r (fun t => c * w t) = c * circlePos r w := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  refine circlePos_map (L := fun z => c * z) (L' := fun z => c⁻¹ * z) (continuous_const.mul continuous_id)
    (continuous_const.mul continuous_id) (fun z => inv_mul_cancel_left₀ hc0 z) (mul_zero c) fun m => ?_
  simp only [circleApproxPos, circleTime_mul hc, mul_sub]

/-- FILL: `circleTime` is invariant under translations of the path, for every function `w`. -/
theorem circleTime_add (a : ℂ) (r : ℝ) (w : ℝ≥0 → ℂ) : circleTime r (fun t => a + w t) = circleTime r w := by
  simp only [circleTime, add_sub_add_left_eq_sub]

/-- FILL: `circlePos` is invariant under translations of the path, for every function `w`. -/
theorem circlePos_add (a : ℂ) (r : ℝ) (w : ℝ≥0 → ℂ) : circlePos r (fun t => a + w t) = circlePos r w := by
  refine circlePos_map (L := fun z => z) (L' := fun z => z) continuous_id continuous_id (fun _ => rfl) rfl fun m => ?_
  simp only [circleApproxPos, circleTime_add, add_sub_add_left_eq_sub]

end LaplacianGrowth.Continuum.Brownian
