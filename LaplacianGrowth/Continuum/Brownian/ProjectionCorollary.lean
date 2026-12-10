import LaplacianGrowth.Continuum.Brownian.HittingProbability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# The square-root estimate from the Beurling projection theorem (`c.projection-beurling`)

`chapter-continuous-potential-theory.tex` (book pin `65beea4`): Corollary `c.projection-beurling` (lines 1724-1732), its
proof (lines 2113-2143) and the bound `eq:slit-escape-bound` (lines 2097-2105).

The proof uses Theorem `t.beurling-projection` (lines 1710-1718) and Lemma `l.slit-escape` (lines 2018-2025). Their
conclusions are hypotheses here (`hproj`, `hslit`), for the fixed `r` and for every process of the class from `-1`, in
the words of the frozen statements.

* `slit_escape_bound`: `(4/π) arctan √(2r/(1+r²)) ≤ (4√2/π) √r` (lines 2097-2105).
* `projection_beurling_of`: the corollary, given `hproj` and `hslit`.

The probabilities `P_y{τ_r < τ_K}` for `y` on the unit circle are `1 - hitProb r K y`
(`measure_hittingAfter_sphere_lt`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

namespace LaplacianGrowth.Continuum.Brownian

/-! ### The bound `eq:slit-escape-bound` -/

/-- FILL for line 2097 ("Since `arctan s ≤ s` for `s ≥ 0`"): from `x ≤ tan x` on `[0, π/2)`. Belongs in Mathlib. -/
theorem arctan_le_self_of_nonneg {s : ℝ} (hs : 0 ≤ s) : Real.arctan s ≤ s := by
  have h := Real.le_tan (Real.arctan_nonneg.2 hs) (Real.arctan_lt_pi_div_two s)
  rwa [Real.tan_arctan] at h

/-- `eq:slit-escape-bound` (lines 2097-2105), the inequality between the two numbers: "Since `arctan s ≤ s` for `s ≥ 0`
and `1 + r² ≥ 1`", `(4/π) arctan √(2r/(1+r²)) ≤ (4√2/π) r^{1/2}`. The book states it for `0 < r < 1`; `r < 1` is not
used. -/
theorem slit_escape_bound {r : ℝ} (hr : 0 < r) :
    4 / Real.pi * Real.arctan (Real.sqrt (2 * r / (1 + r ^ 2))) ≤ 4 * Real.sqrt 2 / Real.pi * Real.sqrt r := by
  have h1 : 2 * r / (1 + r ^ 2) ≤ 2 * r := div_le_self (by positivity) (by nlinarith [sq_nonneg r])
  have h2 : Real.sqrt (2 * r / (1 + r ^ 2)) ≤ Real.sqrt 2 * Real.sqrt r := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt h1
  have h3 : Real.arctan (Real.sqrt (2 * r / (1 + r ^ 2))) ≤ Real.sqrt (2 * r / (1 + r ^ 2)) :=
    arctan_le_self_of_nonneg (Real.sqrt_nonneg _)
  have hπ : 0 ≤ 4 / Real.pi := by positivity
  calc 4 / Real.pi * Real.arctan (Real.sqrt (2 * r / (1 + r ^ 2)))
      ≤ 4 / Real.pi * (Real.sqrt 2 * Real.sqrt r) := mul_le_mul_of_nonneg_left (h3.trans h2) hπ
    _ = 4 * Real.sqrt 2 / Real.pi * Real.sqrt r := by ring

/-! ### Paths: crossing a circle; the circular projection of a connected set -/

/-- FILL (the motion from `a + b`): a planar Brownian motion from `z`, translated by `b`, is one from `z + b`. Belongs
in `Continuum/Basic.lean`. -/
theorem isPlanarBrownian_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) (b : ℂ) : IsPlanarBrownian P (fun t ω => Z t ω + b) (z + b) := by
  obtain ⟨B₁, B₂, h₁, h₂, hind, hZ⟩ := hZ
  refine ⟨B₁, B₂, h₁, h₂, hind, fun t ω => ?_⟩
  show Z t ω + b = z + b + (B₁ t ω : ℂ) + (B₂ t ω : ℂ) * Complex.I
  rw [hZ t ω]
  ring

/-- FILL for lines 2114-2115 ("Since `|a| ≥ 1 > r`, the path must cross `C_1` before reaching `C_r`"), intermediate
value theorem: a continuous path with `|w_0| ≥ ρ` and `|w_t| ≤ ρ` has `|w_s| = ρ` at some time `s ≤ t`. -/
theorem exists_norm_eq_of_le {w : ℝ≥0 → ℂ} (hw : Continuous w) {ρ : ℝ} {t : ℝ≥0} (h0 : ρ ≤ ‖w 0‖)
    (ht : ‖w t‖ ≤ ρ) : ∃ s ≤ t, ‖w s‖ = ρ := by
  have hf : ContinuousOn (fun s : ℝ≥0 => ‖w s‖) (Set.Icc 0 t) := hw.norm.continuousOn
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' (zero_le (a := t)) hf ⟨ht, h0⟩
  exact ⟨s, hs.2, e⟩

/-- FILL for lines 2114-2115 ("Since `|a| ≥ 1 > r`, the path must cross `C_1` before reaching `C_r`"): for a continuous
path with `|w_0| ≥ ρ ≥ r`, `τ_ρ ≤ τ_r`. -/
theorem pathHit_sphere_le_of_norm_le {w : ℝ≥0 → ℂ} (hw : Continuous w) {ρ r : ℝ} (hrρ : r ≤ ρ) (h0 : ρ ≤ ‖w 0‖) :
    pathHit (Metric.sphere (0 : ℂ) ρ) w ≤ pathHit (Metric.sphere (0 : ℂ) r) w := by
  by_cases htop : pathHit (Metric.sphere (0 : ℂ) r) w = ⊤
  · rw [htop]
    exact le_top
  · have hmem := pathHit_mem Metric.isClosed_sphere hw (lt_top_iff_ne_top.2 htop)
    rw [mem_sphere_zero_iff_norm] at hmem
    obtain ⟨s, hs, e⟩ := exists_norm_eq_of_le hw h0 (hmem.le.trans hrρ)
    calc pathHit (Metric.sphere (0 : ℂ) ρ) w ≤ (s : ℝ≥0∞) :=
          pathHit_le_of_mem Metric.isClosed_sphere hw (mem_sphere_zero_iff_norm.2 e)
      _ ≤ (((pathHit (Metric.sphere (0 : ℂ) r) w).toNNReal : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 hs
      _ = pathHit (Metric.sphere (0 : ℂ) r) w := ENNReal.coe_toNNReal htop

/-- Lines 2132-2134: "Since `K` is connected, contains `0`, and meets `{|z| ≥ 1}`, its circular projection contains
`[0,1]`, so `K_r*` contains the segment `[r,1]`", `K_r = K ∩ {|z| ≥ r}`. -/
theorem image_Icc_subset_circProj {K : Set ℂ} (hKc : IsPreconnected K) (h0 : (0 : ℂ) ∈ K)
    (h1 : (K ∩ {z | 1 ≤ ‖z‖}).Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    (fun t : ℝ => (t : ℂ)) '' Set.Icc r 1 ⊆ circProj (K ∩ {z | r ≤ ‖z‖}) := by
  rintro _ ⟨t, ⟨htr, ht1⟩, rfl⟩
  obtain ⟨z₁, hz₁K, hz₁⟩ := h1
  have hz₁' : 1 ≤ ‖z₁‖ := hz₁
  have hpre : IsPreconnected ((fun z : ℂ => ‖z‖) '' K) := hKc.image _ continuous_norm.continuousOn
  have hsub := hpre.Icc_subset ⟨0, h0, norm_zero⟩ ⟨z₁, hz₁K, rfl⟩
  obtain ⟨z, hzK, hz⟩ := hsub ⟨hr.trans htr, ht1.trans hz₁'⟩
  have hz' : ‖z‖ = t := hz
  refine ⟨z, ⟨hzK, ?_⟩, ?_⟩
  · show r ≤ ‖z‖
    rw [hz']
    exact htr
  · show ((‖z‖ : ℝ) : ℂ) = (t : ℂ)
    rw [hz']

/-- Lines 2130-2132, for one path: "Since the part of `K` inside `{|z| < r}` cannot be met before `C_r`, we have
`P_{-1}{τ_r < τ_K} = P_{-1}{τ_r < τ_{K_r}}`", `K_r = K ∩ {|z| ≥ r}`. For a continuous path with `|w_0| ≥ r` and `K`
closed, `τ_r < τ_{K_r}` if and only if `τ_r < τ_K`: a point of `K` met at a time `t ≤ τ_r` is in `K_r`, or else
`|w_t| < r` and the path is on `C_r` at a time `s ≤ t` (`exists_norm_eq_of_le`), so `s = t`. -/
theorem pathHit_sphere_lt_inter_iff {w : ℝ≥0 → ℂ} (hw : Continuous w) {K : Set ℂ} (hK : IsClosed K) {r : ℝ}
    (h0 : r ≤ ‖w 0‖) :
    pathHit (Metric.sphere (0 : ℂ) r) w < pathHit (K ∩ {z : ℂ | r ≤ ‖z‖}) w ↔
      pathHit (Metric.sphere (0 : ℂ) r) w < pathHit K w := by
  have hKr : IsClosed (K ∩ {z : ℂ | r ≤ ‖z‖}) := hK.inter (isClosed_le continuous_const continuous_norm)
  constructor
  · intro h
    by_contra hn
    have hle : pathHit K w ≤ pathHit (Metric.sphere (0 : ℂ) r) w := not_lt.1 hn
    have hKtop : pathHit K w < ⊤ := lt_of_le_of_lt hle (lt_of_lt_of_le h le_top)
    have hmem := pathHit_mem hK hw hKtop
    have ht : (((pathHit K w).toNNReal : ℝ≥0) : ℝ≥0∞) = pathHit K w := ENNReal.coe_toNNReal hKtop.ne
    by_cases hn' : r ≤ ‖w (pathHit K w).toNNReal‖
    · have h2 := pathHit_le_of_mem hKr hw (t := (pathHit K w).toNNReal) ⟨hmem, hn'⟩
      exact absurd (h2.trans (ht.le.trans hle)) (not_le.2 h)
    · obtain ⟨s, hs, e⟩ := exists_norm_eq_of_le hw h0 (not_le.1 hn').le
      have h1 : pathHit (Metric.sphere (0 : ℂ) r) w ≤ (s : ℝ≥0∞) :=
        pathHit_le_of_mem Metric.isClosed_sphere hw (mem_sphere_zero_iff_norm.2 e)
      have hst : (((pathHit K w).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ (s : ℝ≥0∞) := ht.le.trans (hle.trans h1)
      have hs' : s = (pathHit K w).toNNReal := le_antisymm hs (ENNReal.coe_le_coe.1 hst)
      rw [hs'] at e
      exact hn' e.ge
  · intro h
    exact lt_of_lt_of_le h (pathHit_anti Set.inter_subset_left w)

/-! ### The corollary -/

/-- The case `a = -1` of `c.projection-beurling` (lines 2129-2142): "Let `K_r := K ∩ {|z| ≥ r}`. Since the part of `K`
inside `{|z| < r}` cannot be met before `C_r`, we have `P_{-1}{τ_r < τ_K} = P_{-1}{τ_r < τ_{K_r}}`. ... Hence
by Theorem `t.beurling-projection`, `P_{-1}{τ_r < τ_{K_r}} ≤ P_{-1}{τ_r < τ_{K_r*}} ≤ P_{-1}{τ_r < τ_{[r,1]}}`, and by
`eq:slit-escape-bound` the last probability is at most `(4√2/π) r^{1/2}`."

The equality `P_{-1}{τ_r < τ_K} = P_{-1}{τ_r < τ_{K_r}}` is `pathHit_sphere_lt_inter_iff` on the paths with `Z_0 = -1`
(almost every path). `hproj` and `hslit` stand for `t.beurling-projection` (with `a = -1`, the point `((-1 : ℝ) : ℂ)` of
the frozen statement) and `l.slit-escape`. -/
theorem measure_sphere_lt_le_of_start_neg_one {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    (h0 : (0 : ℂ) ∈ K) (h1 : (K ∩ {z | 1 ≤ ‖z‖}).Nonempty) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ)
    (hZ : IsPlanarBrownian P Z (-1)) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hproj : ∀ K' : Set ℂ, IsCompact K' → (∀ z ∈ K', r ≤ ‖z‖) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
        IsPlanarBrownian P Z ((-1 : ℝ) : ℂ) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
          P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K' 0 ω} ≤
            P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z (circProj K') 0 ω})
    (hslit : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z (-1) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        (P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω <
            hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc r 1) 0 ω}).toReal =
          4 / Real.pi * Real.arctan (Real.sqrt (2 * r / (1 + r ^ 2)))) :
    P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K 0 ω} ≤
      ENNReal.ofReal (4 * Real.sqrt 2 / Real.pi * Real.sqrt r) := by
  have hKr : IsCompact (K ∩ {z : ℂ | r ≤ ‖z‖}) := hK.inter_right (isClosed_le continuous_const continuous_norm)
  have hcont : Continuous fun z : ℂ => ((‖z‖ : ℝ) : ℂ) := Complex.continuous_ofReal.comp continuous_norm
  have hcirc : IsClosed (circProj (K ∩ {z : ℂ | r ≤ ‖z‖})) := (hKr.image hcont).isClosed
  have hseg : IsClosed ((fun t : ℝ => (t : ℂ)) '' Set.Icc r 1) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hsub := image_Icc_subset_circProj hKc h0 h1 hr.le
  have step1 : P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K 0 ω} =
      P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z (K ∩ {z : ℂ | r ≤ ‖z‖}) 0 ω} := by
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [hZ.ae_eval_zero] with ω h0ω
    show hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K 0 ω ↔
      hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z (K ∩ {z : ℂ | r ≤ ‖z‖}) 0 ω
    rw [hittingAfter_eq_pathHit hc Metric.isClosed_sphere, hittingAfter_eq_pathHit hc hK.isClosed,
      hittingAfter_eq_pathHit hc hKr.isClosed]
    exact (pathHit_sphere_lt_inter_iff (hc ω) hK.isClosed
      (by show r ≤ ‖Z 0 ω‖; rw [h0ω, norm_neg, norm_one]; exact hr1.le)).symm
  have step2 := hproj (K ∩ {z : ℂ | r ≤ ‖z‖}) hKr (fun z hz => hz.2) P Z (by push_cast; exact hZ) hm hc
  have step3 : P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω <
        hittingAfter Z (circProj (K ∩ {z : ℂ | r ≤ ‖z‖})) 0 ω} ≤
      P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω <
        hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc r 1) 0 ω} :=
    measure_mono fun ω hω => lt_of_lt_of_le hω (hittingAfter_anti hc hcirc hseg hsub ω)
  have e := hslit P Z hZ hm hc
  have step4 : P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω <
        hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc r 1) 0 ω} ≤
      ENNReal.ofReal (4 * Real.sqrt 2 / Real.pi * Real.sqrt r) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), e]
    exact ENNReal.ofReal_le_ofReal (slit_escape_bound hr)
  exact step1.le.trans (step2.trans (step3.trans step4))

/-- DIFFERENCE OF FORM (E-062): follows from the law-level `hitProb` (E-061): the library's law-level object is
`h_y(K) = P_y{τ_K ≤ τ_r}`, and `P_y{τ_r < τ_K}` is its complement (`measure_hittingAfter_sphere_lt`); the strong
Markov property at `τ_1` is the printed one, stated for `h`.

Lines 2114-2123: "Since `|a| ≥ 1 > r`, the path must cross `C_1` before reaching `C_r`; on `{τ_r < τ_K}` it reaches
`C_1`, at time `τ_1`, before `C_r` and before `K`, so by the strong Markov property at `τ_1`,
`P_a{τ_r < τ_K} ≤ sup_{y ∈ C_1} P_y{τ_r < τ_K}`." The supremum is taken in `[0, ∞]`, with `P_y{τ_r < τ_K}` written
`1 - hitProb r K y`. The crossing is `pathHit_sphere_le_of_norm_le`, so `τ_1 ≤ τ_r` and `Z_{τ_1} ∈ C_1` almost
surely; the strong Markov property at `τ_1` is `setLIntegral_hitProb_le_hitProb` with `F = C_1`, and on that event
`1 - sup ≤ h_{Z_{τ_1}}(K)`. -/
theorem measure_sphere_lt_le_iSup_sphere_one {K : Set ℂ} (hK : IsClosed K) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {a : ℂ} (ha : 1 ≤ ‖a‖) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ≥0 → Ω → ℂ) (hZ : IsPlanarBrownian P Z a) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) :
    P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K 0 ω} ≤
      ⨆ y ∈ Metric.sphere (0 : ℂ) 1, (1 - hitProb r K y) := by
  rw [measure_hittingAfter_sphere_lt hZ hm hc hK r]
  set S := ⨆ y ∈ Metric.sphere (0 : ℂ) 1, (1 - hitProb r K y) with hSdef
  have hS := setLIntegral_hitProb_le_hitProb hZ hm hc (F := Metric.sphere (0 : ℂ) 1) Metric.isClosed_sphere hK hr
  have hae : ∀ᵐ ω ∂P,
      ω ∈ {ω | hittingAfter Z (Metric.sphere (0 : ℂ) 1) 0 ω ≤ hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω} ∧
        1 - S ≤ hitProb r K (Z (ENNReal.toNNReal (hittingAfter Z (Metric.sphere (0 : ℂ) 1) 0 ω)) ω) := by
    filter_upwards [hZ.ae_eval_zero, ae_hittingAfter_sphere_lt_top hZ hc hr] with ω h0ω hlt
    have hle : pathHit (Metric.sphere (0 : ℂ) 1) (fun t => Z t ω) ≤
        pathHit (Metric.sphere (0 : ℂ) r) (fun t => Z t ω) :=
      pathHit_sphere_le_of_norm_le (hc ω) hr1.le (by show 1 ≤ ‖Z 0 ω‖; rw [h0ω]; exact ha)
    rw [hittingAfter_eq_pathHit hc Metric.isClosed_sphere] at hlt
    have hmem := pathHit_mem Metric.isClosed_sphere (hc ω) (lt_of_le_of_lt hle hlt)
    refine ⟨?_, ?_⟩
    · show hittingAfter Z (Metric.sphere (0 : ℂ) 1) 0 ω ≤ hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω
      rw [hittingAfter_eq_pathHit hc Metric.isClosed_sphere, hittingAfter_eq_pathHit hc Metric.isClosed_sphere]
      exact hle
    · rw [hittingAfter_eq_pathHit hc Metric.isClosed_sphere]
      have hy := le_iSup₂ (f := fun y (_ : y ∈ Metric.sphere (0 : ℂ) 1) => 1 - hitProb r K y) _ hmem
      exact tsub_le_iff_right.2 (tsub_le_iff_left.1 hy)
  have h1S : 1 - S ≤ hitProb r K a := by
    calc 1 - S = ∫⁻ _, (1 - S) ∂P := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, hitProb r K (Z (ENNReal.toNNReal (hittingAfter Z (Metric.sphere (0 : ℂ) 1) 0 ω)) ω) ∂P :=
          lintegral_mono_ae (hae.mono fun ω h => h.2)
      _ = ∫⁻ ω in {ω | hittingAfter Z (Metric.sphere (0 : ℂ) 1) 0 ω ≤
            hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω},
            hitProb r K (Z (ENNReal.toNNReal (hittingAfter Z (Metric.sphere (0 : ℂ) 1) 0 ω)) ω) ∂P := by
          rw [Measure.restrict_eq_self_of_ae_mem
            (s := {ω | hittingAfter Z (Metric.sphere (0 : ℂ) 1) 0 ω ≤
              hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω}) (hae.mono fun ω h => h.1)]
      _ ≤ hitProb r K a := hS
  exact tsub_le_iff_right.2 (tsub_le_iff_left.1 h1S)

/-- DIFFERENCE OF FORM (E-063): rotation invariance is the printed step (at the law
level, `hitProb_rotate`). Theorem t.beurling-projection and l.slit-escape are stated for processes on spaces in the
universe of Ω, so applying them to "P_{−1}" needs a process from −1 on such a space; the translate of the given process
is that process (FILL), with h_{−1} identifying its probability (the law-level `hitProb`, E-061).

Lines 2124-2128: "For each `y ∈ C_1`, multiplication by `-ȳ` is a rotation that maps `y` to `-1`, so by rotational
invariance `P_y{τ_r < τ_K} = P_{-1}{τ_r < τ_{-ȳK}}`, where `-ȳK` is compact and connected, contains `0`, and meets
`{|z| ≥ 1}`. It therefore suffices to prove the estimate for `a = -1`." Here `P_y{τ_r < τ_K}` is `1 - hitProb r K y`
(`measure_hittingAfter_sphere_lt`), and `P_{-1}` is realised by the translate `Z + (-1 - a)` of the given process `Z`
from `a` (`isPlanarBrownian_add_const`), on which `hproj`, `hslit` are used. -/
theorem one_sub_hitProb_le_of_norm_eq_one {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    (h0 : (0 : ℂ) ∈ K) (h1 : (K ∩ {z | 1 ≤ ‖z‖}).Nonempty) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {a : ℂ}
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ)
    (hZ : IsPlanarBrownian P Z a) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hproj : ∀ K' : Set ℂ, IsCompact K' → (∀ z ∈ K', r ≤ ‖z‖) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
        IsPlanarBrownian P Z ((-1 : ℝ) : ℂ) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
          P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K' 0 ω} ≤
            P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z (circProj K') 0 ω})
    (hslit : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z (-1) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        (P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω <
            hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc r 1) 0 ω}).toReal =
          4 / Real.pi * Real.arctan (Real.sqrt (2 * r / (1 + r ^ 2))))
    {y : ℂ} (hy : ‖y‖ = 1) :
    1 - hitProb r K y ≤ ENNReal.ofReal (4 * Real.sqrt 2 / Real.pi * Real.sqrt r) := by
  have hW : IsPlanarBrownian P (fun t ω => Z t ω + (-1 - a)) (-1) := by
    have h := isPlanarBrownian_add_const hZ (-1 - a)
    rwa [show a + (-1 - a) = -1 by ring] at h
  have hmW : ∀ t, Measurable fun ω => Z t ω + (-1 - a) := fun t => (hm t).add_const _
  have hcW : ∀ ω, Continuous fun t => Z t ω + (-1 - a) := fun ω => (hc ω).add continuous_const
  have hcn : ‖-(starRingEnd ℂ) y‖ = 1 := by rw [norm_neg, Complex.norm_conj, hy]
  have hcy : -(starRingEnd ℂ) y * y = -1 := by
    rw [neg_mul, Complex.conj_mul', hy]
    norm_num
  have hmul : Continuous fun z : ℂ => -(starRingEnd ℂ) y * z := continuous_const.mul continuous_id
  have hK' : IsCompact ((fun z : ℂ => -(starRingEnd ℂ) y * z) '' K) := hK.image hmul
  have hKc' : IsPreconnected ((fun z : ℂ => -(starRingEnd ℂ) y * z) '' K) := hKc.image _ hmul.continuousOn
  have h0' : (0 : ℂ) ∈ (fun z : ℂ => -(starRingEnd ℂ) y * z) '' K := ⟨0, h0, mul_zero _⟩
  have h1' : (((fun z : ℂ => -(starRingEnd ℂ) y * z) '' K) ∩ {z | 1 ≤ ‖z‖}).Nonempty := by
    obtain ⟨z₁, hz₁K, hz₁⟩ := h1
    have hz₁' : 1 ≤ ‖z₁‖ := hz₁
    refine ⟨-(starRingEnd ℂ) y * z₁, ⟨z₁, hz₁K, rfl⟩, ?_⟩
    show 1 ≤ ‖-(starRingEnd ℂ) y * z₁‖
    rw [norm_mul, hcn, one_mul]
    exact hz₁'
  have hA := measure_sphere_lt_le_of_start_neg_one hK' hKc' h0' h1' hr hr1 P _ hW hmW hcW hproj hslit
  rw [measure_hittingAfter_sphere_lt hW hmW hcW hK'.isClosed r] at hA
  have hrot := hitProb_rotate hcn hK.isClosed r y
  rw [hcy] at hrot
  rw [← hrot]
  exact hA

/-- Corollary `c.projection-beurling` (lines 1724-1732), given the Beurling projection theorem and the slit computation
for the radius `r`: "Let `K ⊂ ℝ²` be compact and connected, with `0 ∈ K` and `K ∩ {|z| ≥ 1} ≠ ∅`. Then for every
`0 < r < 1` and every starting point `a` with `|a| ≥ 1`, `P_a{τ_r < τ_K} ≤ (4√2/π) r^{1/2}`."

`hproj` is the conclusion of `t.beurling-projection` (lines 1710-1718) for this `r` and `a = -1`; `hslit` is the
conclusion of `l.slit-escape` (lines 2018-2025) for this `r`.

Proof (lines 2113-2143). "If `a ∈ K` the probability is zero" (`hitProb_of_mem`). Otherwise, the path crosses `C_1`
before `C_r` and by the strong Markov property at `τ_1`, `P_a{τ_r < τ_K} ≤ sup_{y ∈ C_1} P_y{τ_r < τ_K}`
(`measure_sphere_lt_le_iSup_sphere_one`). For each `y ∈ C_1`, rotation and the case `a = -1` bound `P_y{τ_r < τ_K}`
(`one_sub_hitProb_le_of_norm_eq_one`, from `measure_sphere_lt_le_of_start_neg_one`), so the supremum is at most
`(4√2/π) r^{1/2}`. -/
theorem projection_beurling_of (K : Set ℂ) (hK : IsCompact K) (hKc : IsPreconnected K) (h0 : (0 : ℂ) ∈ K)
    (h1 : (K ∩ {z | 1 ≤ ‖z‖}).Nonempty) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (a : ℂ) (ha : 1 ≤ ‖a‖)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ)
    (hZ : IsPlanarBrownian P Z a) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hproj : ∀ K' : Set ℂ, IsCompact K' → (∀ z ∈ K', r ≤ ‖z‖) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
        IsPlanarBrownian P Z ((-1 : ℝ) : ℂ) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
          P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K' 0 ω} ≤
            P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z (circProj K') 0 ω})
    (hslit : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z (-1) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        (P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω <
            hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc r 1) 0 ω}).toReal =
          4 / Real.pi * Real.arctan (Real.sqrt (2 * r / (1 + r ^ 2)))) :
    (P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K 0 ω}).toReal ≤
      4 * Real.sqrt 2 / Real.pi * Real.sqrt r := by
  have hb : 0 ≤ 4 * Real.sqrt 2 / Real.pi * Real.sqrt r := by positivity
  refine ENNReal.toReal_le_of_le_ofReal hb ?_
  by_cases haK : a ∈ K
  · rw [measure_hittingAfter_sphere_lt hZ hm hc hK.isClosed r, hitProb_of_mem hK.isClosed r haK, tsub_self]
    exact zero_le
  · exact (measure_sphere_lt_le_iSup_sphere_one hK.isClosed hr hr1 ha P Z hZ hm hc).trans
      (iSup₂_le fun y hy => one_sub_hitProb_le_of_norm_eq_one hK hKc h0 h1 hr hr1 P Z hZ hm hc hproj hslit
        (mem_sphere_zero_iff_norm.1 hy))

end LaplacianGrowth.Continuum.Brownian
