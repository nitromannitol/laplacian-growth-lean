import LaplacianGrowth.Continuum.Brownian.SlitFunction
import LaplacianGrowth.Continuum.Brownian.Recurrence
import Mathlib.Probability.Process.HittingTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Bases

/-!
# Lemma `l.slit-escape`, given the identity of Lemma `l.harmonic-exit` for the process at hand

Chapter on continuous potential theory, book pin `65beea4`, Lemma `l.slit-escape` (lines 2018-2025) and its proof
(lines 2027-2084): for `0 < r < 1`, `P_{-1}{τ_r < τ_{[r,1]}} = (4/π) arctan √(2r/(1 + r²))`.

The analysis of the proof (the function `h = v ∘ √M` on `D = {|z| > r} ∖ [r, 1]`) is in
`Continuum/Brownian/SlitFunction.lean`. This file holds the probability: lines 2028-2029 ("From every point of `D`,
Brownian motion hits `𝔠_r` almost surely, so it leaves `D` almost surely", for every `z ∈ D`:
`ae_exit_slitDomain_lt_top`, `prob_exit_slitDomain`) and lines 2074-2079 ("By Lemma `l.harmonic-exit` with
`E = {r}` and `f` the indicator function of `𝔠_r ∖ {r}`, we conclude [...]", `slit_escape_of_exit`). The conclusion
of Lemma `l.harmonic-exit` for the process at hand is the hypothesis `hexit` of `slit_escape_of_exit`.

FILL, to be replaced by the general module on hitting times of closed sets by continuous paths (`HittingPath`):
`SlitEscape.exists_hittingAfter_eq_coe`, `SlitEscape.exists_mem_of_hittingAfter_ne_top`,
`SlitEscape.stoppedValue_of_eq_coe`, `SlitEscape.hittingAfter_le_iff_dense`, `SlitEscape.measurableSet_hittingAfter_le`,
`SlitEscape.measurableSet_hittingAfter_lt_hittingAfter` (in a namespace of this file: `HittingPath` has its own).
-/

open MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

/-! ### Hitting times of closed sets by a continuous path (FILL, duplicate of HittingPath) -/

namespace SlitEscape

section Path

variable {Ω : Type*} {Z : ℝ≥0 → Ω → ℂ}

/-- FILL, duplicate of HittingPath: a continuous path that visits a closed set `F` first does so at a time `s`, the
value of `τ_F`, and is in `F` at that time. -/
theorem exists_hittingAfter_eq_coe {F : Set ℂ} (hF : IsClosed F) {ω : Ω} (hc : Continuous fun t => Z t ω)
    {j : ℝ≥0} (hj : Z j ω ∈ F) :
    ∃ s : ℝ≥0, hittingAfter Z F 0 ω = (s : WithTop ℝ≥0) ∧ Z s ω ∈ F ∧ ∀ k, Z k ω ∈ F → s ≤ k := by
  have hex : ∃ j, (0 : ℝ≥0) ≤ j ∧ Z j ω ∈ F := ⟨j, zero_le, hj⟩
  have hset : {i : ℝ≥0 | 0 ≤ i ∧ Z i ω ∈ F} = (fun t => Z t ω) ⁻¹' F := by
    ext i
    simp
  have hcl : IsClosed {i : ℝ≥0 | 0 ≤ i ∧ Z i ω ∈ F} := by
    rw [hset]
    exact hF.preimage hc
  have hmem := hcl.csInf_mem ⟨j, zero_le, hj⟩ (OrderBot.bddBelow _)
  refine ⟨sInf {i : ℝ≥0 | 0 ≤ i ∧ Z i ω ∈ F}, ?_, hmem.2,
    fun k hk => csInf_le (OrderBot.bddBelow _) ⟨zero_le, hk⟩⟩
  rw [hittingAfter, if_pos hex]

/-- FILL, duplicate of HittingPath: a path with `τ_F ≠ ∞` visits `F`. -/
theorem exists_mem_of_hittingAfter_ne_top {F : Set ℂ} {ω : Ω} (h : hittingAfter Z F 0 ω ≠ ⊤) :
    ∃ j, Z j ω ∈ F := by
  by_contra hno
  exact h (hittingAfter_eq_top_iff.2 fun j _ hmem => hno ⟨j, hmem⟩)

/-- FILL, duplicate of HittingPath: the value of the process at a finite time `τ`. -/
theorem stoppedValue_of_eq_coe {τ : Ω → WithTop ℝ≥0} {ω : Ω} {s : ℝ≥0} (h : τ ω = s) :
    stoppedValue Z τ ω = Z s ω := by
  show Z (τ ω).untopA ω = Z s ω
  rw [h]
  rfl

/-- FILL, duplicate of HittingPath: for a closed nonempty set `F` and a continuous path, `τ_F ≤ q` is decided by the
values of the path at the times `min(t_k, q)`, `(t_k)` a dense sequence of times. -/
theorem hittingAfter_le_iff_dense {F : Set ℂ} (hF : IsClosed F) (hFne : F.Nonempty) {ω : Ω}
    (hc : Continuous fun t => Z t ω) (q : ℝ≥0) :
    hittingAfter Z F 0 ω ≤ (q : WithTop ℝ≥0) ↔
      ∀ n : ℕ, ∃ k : ℕ, infDist (Z (min (denseSeq ℝ≥0 k) q) ω) F < 1 / ((n : ℝ) + 1) := by
  have hg : Continuous fun t : ℝ≥0 => infDist (Z t ω) F := (continuous_infDist_pt F).comp hc
  constructor
  · intro hle n
    obtain ⟨j, hj⟩ := exists_mem_of_hittingAfter_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    obtain ⟨s, hs, hsF, -⟩ := exists_hittingAfter_eq_coe hF hc hj
    have hsq : s ≤ q := by
      rw [hs] at hle
      exact WithTop.coe_le_coe.1 hle
    have hopen : IsOpen {t : ℝ≥0 | infDist (Z (min t q) ω) F < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt (hg.comp (continuous_id.min continuous_const)) continuous_const
    have hsmem : s ∈ {t : ℝ≥0 | infDist (Z (min t q) ω) F < 1 / ((n : ℝ) + 1)} := by
      rw [mem_setOf_eq, min_eq_left hsq, infDist_zero_of_mem hsF]
      positivity
    exact (denseRange_denseSeq ℝ≥0).exists_mem_open hopen ⟨s, hsmem⟩
  · intro h
    obtain ⟨j, hjI, hjmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le)) hg.continuousOn
    have hle : ∀ n : ℕ, infDist (Z j ω) F < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨k, hk⟩ := h n
      exact lt_of_le_of_lt (isMinOn_iff.1 hjmin _ ⟨zero_le, min_le_right _ _⟩) hk
    have hzero : infDist (Z j ω) F = 0 := by
      by_contra hne
      have hpos : 0 < infDist (Z j ω) F := lt_of_le_of_ne infDist_nonneg (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact lt_asymm hn (hle n)
    exact (hittingAfter_le_of_mem (zero_le) ((hF.mem_iff_infDist_zero hFne).2 hzero)).trans
      (WithTop.coe_le_coe.2 hjI.2)

end Path

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ}

/-- FILL, duplicate of HittingPath: for a closed nonempty set `F` and a process with measurable values and continuous
paths, the event `{τ_F ≤ q}` is measurable. -/
theorem measurableSet_hittingAfter_le {F : Set ℂ} (hF : IsClosed F) (hFne : F.Nonempty)
    (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω) (q : ℝ≥0) :
    MeasurableSet {ω | hittingAfter Z F 0 ω ≤ (q : WithTop ℝ≥0)} := by
  have hset : {ω | hittingAfter Z F 0 ω ≤ (q : WithTop ℝ≥0)} =
      ⋂ n : ℕ, ⋃ k : ℕ, {ω | infDist (Z (min (denseSeq ℝ≥0 k) q) ω) F < 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    exact hittingAfter_le_iff_dense hF hFne (hcont ω) q
  rw [hset]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    measurableSet_lt (measurable_infDist.comp (hm _)) measurable_const

/-- FILL, duplicate of HittingPath: for closed nonempty sets `F`, `G` and a process with measurable values and
continuous paths, the event `{τ_F < τ_G}` is measurable. -/
theorem measurableSet_hittingAfter_lt_hittingAfter {F G : Set ℂ} (hF : IsClosed F) (hFne : F.Nonempty)
    (hG : IsClosed G) (hGne : G.Nonempty) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) :
    MeasurableSet {ω | hittingAfter Z F 0 ω < hittingAfter Z G 0 ω} := by
  have hset : {ω | hittingAfter Z F 0 ω < hittingAfter Z G 0 ω} =
      ⋃ k : ℕ, ({ω | hittingAfter Z F 0 ω ≤ (denseSeq ℝ≥0 k : WithTop ℝ≥0)} ∩
        {ω | hittingAfter Z G 0 ω ≤ (denseSeq ℝ≥0 k : WithTop ℝ≥0)}ᶜ) := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_compl_iff, not_le]
    constructor
    · intro hlt
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
      obtain ⟨b, hsb, hb⟩ : ∃ b : ℝ≥0, s < b ∧ (b : WithTop ℝ≥0) ≤ hittingAfter Z G 0 ω := by
        rcases eq_or_ne (hittingAfter Z G 0 ω) ⊤ with hG' | hG'
        · exact ⟨s + 1, lt_add_one s, by rw [hG']; exact le_top⟩
        · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 hG'
          refine ⟨b, ?_, hb.le⟩
          rw [← hs, ← hb] at hlt
          exact WithTop.coe_lt_coe.1 hlt
      obtain ⟨k, hk⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hsb)
      refine ⟨k, ?_, lt_of_lt_of_le (WithTop.coe_lt_coe.2 hk.2) hb⟩
      rw [← hs]
      exact WithTop.coe_le_coe.2 hk.1.le
    · rintro ⟨k, h1, h2⟩
      exact lt_of_le_of_lt h1 h2
  rw [hset]
  exact MeasurableSet.iUnion fun k => (measurableSet_hittingAfter_le hF hFne hm hcont _).inter
    (measurableSet_hittingAfter_le hG hGne hm hcont _).compl

end SlitEscape

open SlitEscape

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ}

/-! ### Leaving `D` (lines 2028-2029) -/

/-- Lines 2028-2029: "From every point of `D`, Brownian motion hits `𝔠_r` almost surely, so it leaves `D` almost
surely", for planar Brownian motion from any point `z`: it hits `𝔠_r` almost surely
(`IsPlanarBrownian.ae_exists_norm_sub_eq`), and `𝔠_r` is part of `∂D` (`frontier_slitDomain`). -/
theorem ae_exit_slitDomain_lt_top {r : ℝ} (hr0 : 0 < r) {z : ℂ} (hZ : IsPlanarBrownian P Z z) :
    ∀ᵐ ω ∂P, hittingAfter Z (frontier (slitDomain r)) 0 ω < ⊤ := by
  filter_upwards [hZ.ae_exists_norm_sub_eq 0 hr0] with ω hω
  obtain ⟨t, ht⟩ := hω
  rw [sub_zero] at ht
  have hmem : Z t ω ∈ frontier (slitDomain r) := by
    rw [frontier_slitDomain hr0]
    exact Or.inl (mem_sphere_zero_iff_norm.2 ht)
  exact lt_of_le_of_lt (hittingAfter_le_of_mem (zero_le) hmem) (WithTop.coe_lt_top t)

/-- Lines 2028-2029: "From every point of `D`, Brownian motion hits `𝔠_r` almost surely, so it leaves `D` almost
surely": for every `z ∈ D` and every planar Brownian motion from `z` (measurable values, continuous paths),
`P_z{τ_{∂D} < ∞} = 1`. This is the hypothesis of Lemma `l.harmonic-exit` (lines 1454-1456) for this `D`. -/
theorem prob_exit_slitDomain {r : ℝ} (hr0 : 0 < r) :
    ∀ z ∈ slitDomain r, ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (Z' : ℝ≥0 → Ω' → ℂ), IsPlanarBrownian P' Z' z → (∀ t, Measurable (Z' t)) →
        (∀ ω, Continuous fun t => Z' t ω) → P' {ω | hittingAfter Z' (frontier (slitDomain r)) 0 ω < ⊤} = 1 := by
  intro z _ Ω' _ P' _ Z' hZ _ _
  rw [measure_congr (eventuallyEq_univ.2 (ae_exit_slitDomain_lt_top hr0 hZ)), measure_univ]

/-! ### The event `{τ_r < τ_{[r,1]}}` (FILL for lines 2074-2077) -/

omit [MeasurableSpace Ω] in
/-- FILL (lines 2074-2077, the identification of the event): for a continuous path that leaves `D`, the place
`Z_{τ_{∂D}}` where it first meets `∂D = 𝔠_r ∪ [r, 1]` is in `𝔠_r ∖ {r}` exactly when `τ_r < τ_{[r,1]}`
(`τ_{∂D} = min(τ_r, τ_{[r,1]})`; the point `r` is on both sets). -/
theorem exit_mem_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {ω : Ω} (hc : Continuous fun t => Z t ω)
    (hfin : hittingAfter Z (frontier (slitDomain r)) 0 ω < ⊤) :
    stoppedValue Z (hittingAfter Z (frontier (slitDomain r)) 0) ω ∈ sphere (0 : ℂ) r \ {(r : ℂ)} ↔
      hittingAfter Z (sphere (0 : ℂ) r) 0 ω < hittingAfter Z (slitSegment r) 0 ω := by
  rw [frontier_slitDomain hr0] at hfin ⊢
  have hS : IsClosed (sphere (0 : ℂ) r) := isClosed_sphere
  have hK : IsClosed (slitSegment r) := isClosed_slitSegment r
  obtain ⟨j, hj⟩ := exists_mem_of_hittingAfter_ne_top hfin.ne
  obtain ⟨u, hu, huF, humin⟩ := exists_hittingAfter_eq_coe (hS.union hK) hc hj
  rw [stoppedValue_of_eq_coe hu]
  constructor
  · rintro ⟨huS, hur⟩
    have h1 : hittingAfter Z (sphere (0 : ℂ) r) 0 ω ≤ (u : WithTop ℝ≥0) :=
      hittingAfter_le_of_mem (zero_le) huS
    refine lt_of_le_of_lt h1 ?_
    by_cases hex : ∃ k, Z k ω ∈ slitSegment r
    · obtain ⟨k, hk⟩ := hex
      obtain ⟨k', hk', hk'K, -⟩ := exists_hittingAfter_eq_coe hK hc hk
      rw [hk', WithTop.coe_lt_coe]
      refine lt_of_le_of_ne (humin k' (Or.inr hk'K)) fun h => hur ?_
      subst h
      exact mem_singleton_iff.2 (eq_of_mem_sphere_of_mem_slitSegment hr0 huS hk'K)
    · rw [hittingAfter_eq_top_iff.2 fun k _ hk => hex ⟨k, hk⟩]
      exact WithTop.coe_lt_top u
  · intro hlt
    obtain ⟨j', hj'⟩ := exists_mem_of_hittingAfter_ne_top (ne_top_of_lt hlt)
    obtain ⟨s, hs, hsS, -⟩ := exists_hittingAfter_eq_coe hS hc hj'
    have hus : u ≤ s := humin s (Or.inl hsS)
    have hnotK : Z u ω ∉ slitSegment r := fun hK' => by
      have h1 : hittingAfter Z (slitSegment r) 0 ω ≤ (u : WithTop ℝ≥0) :=
        hittingAfter_le_of_mem (zero_le) hK'
      have h2 : (u : WithTop ℝ≥0) ≤ hittingAfter Z (sphere (0 : ℂ) r) 0 ω := by
        rw [hs]
        exact WithTop.coe_le_coe.2 hus
      exact absurd hlt (not_lt.2 (h1.trans h2))
    refine ⟨huF.resolve_right hnotK, fun h => hnotK ?_⟩
    rw [mem_singleton_iff.1 h]
    exact ofReal_mem_slitSegment hr1.le

omit [MeasurableSpace Ω] in
/-- FILL (lines 2074-2077): on the paths that leave `D`, `f(Z_{τ_{∂D}})` for `f` the indicator function of
`𝔠_r ∖ {r}` is the indicator of the event `{τ_r < τ_{[r,1]}}`. -/
theorem indicator_exit_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {ω : Ω} (hc : Continuous fun t => Z t ω)
    (hfin : hittingAfter Z (frontier (slitDomain r)) 0 ω < ⊤) :
    (sphere (0 : ℂ) r \ {(r : ℂ)}).indicator (1 : ℂ → ℝ)
        (stoppedValue Z (hittingAfter Z (frontier (slitDomain r)) 0) ω) =
      {ω | hittingAfter Z (sphere (0 : ℂ) r) 0 ω < hittingAfter Z (slitSegment r) 0 ω}.indicator
        (1 : Ω → ℝ) ω := by
  have hiff := exit_mem_iff hr0 hr1 hc hfin
  by_cases h : hittingAfter Z (sphere (0 : ℂ) r) 0 ω < hittingAfter Z (slitSegment r) 0 ω
  · rw [indicator_of_mem (hiff.2 h), indicator_of_mem
      (show ω ∈ {ω | hittingAfter Z (sphere (0 : ℂ) r) 0 ω < hittingAfter Z (slitSegment r) 0 ω} from h)]
    rfl
  · rw [indicator_of_notMem (mt hiff.1 h), indicator_of_notMem
      (show ω ∉ {ω | hittingAfter Z (sphere (0 : ℂ) r) 0 ω < hittingAfter Z (slitSegment r) 0 ω} from h)]

/-! ### The probability (lines 2074-2083) -/

/-- Lemma `l.slit-escape` (lines 2018-2025), given the identity of Lemma `l.harmonic-exit` (lines 1454-1465) for the
process at hand (`hexit`): for `0 < r < 1`, `P_{-1}{τ_r < τ_{[r,1]}} = (4/π) arctan √(2r/(1 + r²))`.

Lines 2074-2079: "By Lemma `l.harmonic-exit` with `E = {r}` and `f` the indicator function of `𝔠_r ∖ {r}`, we
conclude that `P_{-1}{τ_r < τ_{[r,1]}} = h(-1) = (4/π) arctan √(2r/(1 + r²))`". The hypotheses of that lemma for
`D = {|z| > r} ∖ [r, 1]` and `h = v ∘ √M`: from every point of `D` the motion leaves `D` almost surely (lines
2028-2029, `prob_exit_slitDomain`, used at the start `-1`), `h` is a bounded harmonic function on `D` (lines
2064-2065), with boundary values `1` on `𝔠_r ∖ {r}` and `0` on `(r, 1]` (lines 2067-2074); the value
`h(-1)` is `slitH_neg_one` (lines 2078-2083). -/
theorem slit_escape_of_exit {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) [IsProbabilityMeasure P]
    (hZ : IsPlanarBrownian P Z (-1)) (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (hexit : ∀ D : Set ℂ, IsOpen D → (-1 : ℂ) ∈ D → P {ω | hittingAfter Z (frontier D) 0 ω < ⊤} = 1 →
      ∀ E : Set ℂ, E.Finite → E ⊆ frontier D → ∀ f : ℂ → ℝ, Measurable ((frontier D).restrict f) →
      (∃ C : ℝ, ∀ y ∈ frontier D, |f y| ≤ C) → ∀ h : ℂ → ℝ, IsMVHarmonicOn D h →
      (∃ C : ℝ, ∀ w ∈ D, |h w| ≤ C) → (∀ y ∈ frontier D \ E, Tendsto h (𝓝[D] y) (𝓝 (f y))) →
      h (-1) = ∫ ω in {ω | hittingAfter Z (frontier D) 0 ω < ⊤},
        f (stoppedValue Z (hittingAfter Z (frontier D) 0) ω) ∂P) :
    (P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω <
        hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc r 1) 0 ω}).toReal =
      4 / Real.pi * Real.arctan (Real.sqrt (2 * r / (1 + r ^ 2))) := by
  change (P {ω | hittingAfter Z (sphere (0 : ℂ) r) 0 ω < hittingAfter Z (slitSegment r) 0 ω}).toReal = _
  have hae := ae_exit_slitDomain_lt_top (r := r) hr0 hZ
  have hfin : P {ω | hittingAfter Z (frontier (slitDomain r)) 0 ω < ⊤} = 1 :=
    prob_exit_slitDomain hr0 (-1) (neg_one_mem_slitDomain hr0 hr1) P Z hZ hm hcont
  have hsubE : ({(r : ℂ)} : Set ℂ) ⊆ frontier (slitDomain r) := by
    rw [frontier_slitDomain hr0]
    exact singleton_subset_iff.2 (Or.inr (ofReal_mem_slitSegment hr1.le))
  have hmeas : Measurable ((frontier (slitDomain r)).restrict
      ((sphere (0 : ℂ) r \ {(r : ℂ)}).indicator (1 : ℂ → ℝ))) :=
    (measurable_one.indicator (isClosed_sphere.measurableSet.diff (measurableSet_singleton _))).comp
      measurable_subtype_coe
  have hbdd : ∃ C : ℝ, ∀ y ∈ frontier (slitDomain r),
      |(sphere (0 : ℂ) r \ {(r : ℂ)}).indicator (1 : ℂ → ℝ) y| ≤ C :=
    ⟨1, fun y _ => by
      by_cases h : y ∈ sphere (0 : ℂ) r \ {(r : ℂ)}
      · rw [indicator_of_mem h, Pi.one_apply, abs_one]
      · rw [indicator_of_notMem h, abs_zero]
        exact zero_le_one⟩
  have hlim : ∀ y ∈ frontier (slitDomain r) \ {(r : ℂ)}, Tendsto (slitH r) (𝓝[slitDomain r] y)
      (𝓝 ((sphere (0 : ℂ) r \ {(r : ℂ)}).indicator (1 : ℂ → ℝ) y)) := by
    intro y hy
    rw [frontier_slitDomain hr0] at hy
    obtain ⟨hyF, hyE⟩ := hy
    have hyr : y ≠ r := fun h => hyE (mem_singleton_iff.2 h)
    rcases hyF with hS | hK
    · rw [indicator_of_mem (show y ∈ sphere (0 : ℂ) r \ {(r : ℂ)} from ⟨hS, hyE⟩)]
      exact tendsto_slitH_circle hr0 hr1 hS hyr
    · have hnot : y ∉ sphere (0 : ℂ) r \ {(r : ℂ)} := fun h =>
        hyr (eq_of_mem_sphere_of_mem_slitSegment hr0 h.1 hK)
      rw [indicator_of_notMem hnot]
      obtain ⟨t, ht, rfl⟩ := hK
      have htr : r < t := lt_of_le_of_ne ht.1 fun h => hyr (by rw [h])
      exact tendsto_slitH_segment hr0 hr1 htr ht.2
  have key := hexit (slitDomain r) (isOpen_slitDomain r) (neg_one_mem_slitDomain hr0 hr1) hfin {(r : ℂ)}
    (finite_singleton _) hsubE ((sphere (0 : ℂ) r \ {(r : ℂ)}).indicator (1 : ℂ → ℝ)) hmeas hbdd (slitH r)
    (isMVHarmonicOn_slitH hr0 hr1) (exists_abs_slitH_le hr0 hr1) hlim
  have hAmeas : MeasurableSet
      {ω | hittingAfter Z (sphere (0 : ℂ) r) 0 ω < hittingAfter Z (slitSegment r) 0 ω} :=
    measurableSet_hittingAfter_lt_hittingAfter isClosed_sphere
      ⟨(r : ℂ), mem_sphere_zero_iff_norm.2 (by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le])⟩
      (isClosed_slitSegment r) ⟨(r : ℂ), ofReal_mem_slitSegment hr1.le⟩ hm hcont
  have h1 : ∫ ω, (sphere (0 : ℂ) r \ {(r : ℂ)}).indicator (1 : ℂ → ℝ)
        (stoppedValue Z (hittingAfter Z (frontier (slitDomain r)) 0) ω) ∂P =
      ∫ ω, {ω | hittingAfter Z (sphere (0 : ℂ) r) 0 ω < hittingAfter Z (slitSegment r) 0 ω}.indicator
        (1 : Ω → ℝ) ω ∂P :=
    integral_congr_ae (hae.mono fun ω hω => indicator_exit_eq hr0 hr1 (hcont ω) hω)
  have h2 : ∫ ω, {ω | hittingAfter Z (sphere (0 : ℂ) r) 0 ω < hittingAfter Z (slitSegment r) 0 ω}.indicator
        (1 : Ω → ℝ) ω ∂P =
      (P {ω | hittingAfter Z (sphere (0 : ℂ) r) 0 ω < hittingAfter Z (slitSegment r) 0 ω}).toReal :=
    (integral_indicator_one hAmeas).trans (measureReal_def P _)
  have h3 : slitH r (-1) =
      (P {ω | hittingAfter Z (sphere (0 : ℂ) r) 0 ω < hittingAfter Z (slitSegment r) 0 ω}).toReal := by
    refine key.trans ?_
    rw [Measure.restrict_eq_self_of_ae_mem
      (s := {ω | hittingAfter Z (frontier (slitDomain r)) 0 ω < ⊤}) hae]
    exact h1.trans h2
  rw [← h3, slitH_neg_one hr0]

end LaplacianGrowth.Continuum.Brownian
