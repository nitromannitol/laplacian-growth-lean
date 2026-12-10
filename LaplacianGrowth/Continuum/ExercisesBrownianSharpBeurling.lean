import LaplacianGrowth.Continuum.Brownian.HarmonicExit
import LaplacianGrowth.Continuum.Brownian.SlitEscape
import LaplacianGrowth.Continuum.Brownian.Reflection
import LaplacianGrowth.Continuum.Brownian.BeurlingProjection
import LaplacianGrowth.Continuum.Brownian.ProjectionCorollary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Exercise `x.sharp-continuum-beurling`: the reduction and the final bound

`chapter-continuous-potential-theory.tex` lines 2781-2793 (book pin `65beea4`); solution `chapter-solutions.tex`,
lines 1485-1611. This file holds the parts of the solution around the inversion identity
`eq:sharp-beurling-inversion` (lines 1497-1500), which is the interface `SharpBeurlingInversion` and enters the
results below as a hypothesis (`hinv`); Steps 1-4 of the solution (lines 1502-1590) prove it elsewhere.

* lines 1486-1488, `K₀ = K ∩ {r ≤ |y| ≤ R}`; removing the rest of `K` only increases the probability:
  `isClosed_annulus`, `inter_annulus_props`, `measure_lt_le_inter`;
* lines 1488-1490, strong Markov property at `τ_r`: `sphere_hit_le_of_inside` (FILL), `measure_lt_le_iSup_sphere_r`;
* lines 1490-1491, rotation, which preserves the hypothesis: `norm_rotFactor`, `rotFactor_mul`, `rot_props`;
* line 1492, the case `-r ∈ K₀`; lines 1493-1500, the inversion `I(w) = r/w` and `eq:sharp-beurling-inversion`:
  `norm_inv_map`, `inv_neg_self`, `inv_image_sphere`, `inv_image_props`, `circProj_inv_image`,
  `one_sub_hitProb_le`;
* lines 1592-1604, `t.beurling-projection` with `a = -1` and `l.slit-escape`, with `s` in place of `r`:
  `prob_neg_one_le`, `two_s_eq`, `sharp_bound`;
* lines 1604-1606, the second bound: `arctan_bound_le`;
* lines 1606-1608, the equality for `K = [r, R]`, `z = -r`: `seg_inter_annulus`, `inv_image_seg`, `sharp_equality`;
* lines 1608-1611, the ratio tends to `4√2/π`: `tendsto_ratio`, `no_smaller_constant`;
* the four conjuncts of the exercise: `sharp_beurling_of_inversion`.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

universe u

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian.ExercisesSharpBeurling

/-! ### The interface: `eq:sharp-beurling-inversion` (lines 1493-1500) -/

/-- `eq:sharp-beurling-inversion` (solution lines 1493-1500): for `0 < r < R`, a compact set
`K₀ ⊂ {r ≤ |y| ≤ R}` with `-r ∉ K₀`, `s = r/R` and `K₁ = I(K₀)`, `I(w) = r/w`,
`P_{-r}{τ_R < τ_{K₀}} = P_{-1}{τ_s < τ_{K₁}}`. Both sides are read for every planar Brownian motion from `-r`, resp.
from `-1` (on probability spaces of the universe `u`), with measurable values and continuous paths, as in the
statements of `t.beurling-projection` and `l.slit-escape`; `τ_F` is `hittingAfter Z F 0`. Steps 1-4 of the solution
(lines 1502-1590) prove it; here it is the hypothesis `hinv`. -/
def SharpBeurlingInversion : Prop :=
  ∀ r R : ℝ, 0 < r → r < R → ∀ K₀ : Set ℂ, IsCompact K₀ → (∀ y ∈ K₀, r ≤ ‖y‖ ∧ ‖y‖ ≤ R) →
    -(r : ℂ) ∉ K₀ →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z (-(r : ℂ)) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
    ∀ {Ω' : Type u} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Z' : ℝ≥0 → Ω' → ℂ),
      IsPlanarBrownian P' Z' (-1) → (∀ t, Measurable (Z' t)) → (∀ ω, Continuous fun t => Z' t ω) →
        P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K₀ 0 ω} =
          P' {ω | hittingAfter Z' (Metric.sphere 0 (r / R)) 0 ω <
            hittingAfter Z' ((fun w : ℂ => (r : ℂ) / w) '' K₀) 0 ω}

/-! ### The set `K₀` (lines 1486-1488) -/

/-- The annulus `{r ≤ |y| ≤ R}` is closed. -/
theorem isClosed_annulus (r R : ℝ) : IsClosed {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R} :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

/-- Line 1486: `K₀ = K ∩ {r ≤ |y| ≤ R}` is compact, lies in the annulus, and (FILL) its moduli still cover
`[r, R]`. -/
theorem inter_annulus_props {K : Set ℂ} (hK : IsCompact K) {r R : ℝ}
    (hKR : Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K) :
    IsCompact (K ∩ {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R}) ∧
      (∀ y ∈ K ∩ {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R}, r ≤ ‖y‖ ∧ ‖y‖ ≤ R) ∧
      Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' (K ∩ {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R}) := by
  refine ⟨hK.inter_right (isClosed_annulus r R), fun y hy => hy.2, fun t ht => ?_⟩
  obtain ⟨y, hy, hyt⟩ := hKR ht
  have hyt' : ‖y‖ = t := hyt
  refine ⟨y, ⟨hy, ?_⟩, hyt⟩
  show r ≤ ‖y‖ ∧ ‖y‖ ≤ R
  rw [hyt']
  exact ht

/-- Lines 1486-1488: "Removing the rest of `K` can only increase the probability of reaching `𝔠_R` first":
`P{τ_R < τ_K} ≤ P{τ_R < τ_{K₀}}`, since `K₀ ⊂ K` gives `τ_K ≤ τ_{K₀}`. -/
theorem measure_lt_le_inter {K : Set ℂ} (hK : IsCompact K) (r R : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : ℝ≥0 → Ω → ℂ) (hc : ∀ ω, Continuous fun t => Z t ω) :
    P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω} ≤
      P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω <
        hittingAfter Z (K ∩ {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R}) 0 ω} :=
  measure_mono fun ω hω => lt_of_lt_of_le hω
    (hittingAfter_anti hc hK.isClosed (hK.isClosed.inter (isClosed_annulus r R)) Set.inter_subset_left ω)

/-! ### The strong Markov property at `τ_r` (lines 1488-1490) -/

/-- FILL for lines 1488-1489 ("a path from `z` meets `K₀` only at or after time `τ_r`"), intermediate value theorem: a
continuous path with `|w_0| ≤ ρ` reaches the circle `𝔠_ρ` no later than any closed set `E ⊂ {|y| ≥ ρ}`. With
`E = 𝔠_R`, `ρ ≤ R`, this also gives `τ_ρ ≤ τ_R`. -/
theorem sphere_hit_le_of_inside {w : ℝ≥0 → ℂ} (hw : Continuous w) {ρ : ℝ} (h0 : ‖w 0‖ ≤ ρ) {E : Set ℂ}
    (hE : IsClosed E) (hEρ : ∀ y ∈ E, ρ ≤ ‖y‖) :
    pathHit (Metric.sphere (0 : ℂ) ρ) w ≤ pathHit E w := by
  by_cases htop : pathHit E w = ⊤
  · rw [htop]
    exact le_top
  · have hmem := pathHit_mem hE hw (lt_top_iff_ne_top.2 htop)
    have hf : ContinuousOn (fun s : ℝ≥0 => ‖w s‖) (Set.Icc 0 (pathHit E w).toNNReal) := hw.norm.continuousOn
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc (zero_le (a := (pathHit E w).toNNReal)) hf ⟨h0, hEρ _ hmem⟩
    calc pathHit (Metric.sphere (0 : ℂ) ρ) w ≤ (s : ℝ≥0∞) :=
          pathHit_le_of_mem Metric.isClosed_sphere hw (mem_sphere_zero_iff_norm.2 e)
      _ ≤ (((pathHit E w).toNNReal : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 hs.2
      _ = pathHit E w := ENNReal.coe_toNNReal htop

/-- DIFFERENCE OF FORM (E-062): the law-level object is
`h_y(K₀) = P_y{τ_{K₀} ≤ τ_R}` (`hitProb R K₀ y`) and `P_y{τ_R < τ_{K₀}}` is its complement
(`measure_hittingAfter_sphere_lt`); the strong Markov property at `τ_r` is the printed one, stated for `h`.

Lines 1488-1490: "Since a path from `z` meets `K₀` only at or after time `τ_r`, by the strong Markov property at `τ_r`
it suffices to bound this probability from starting points on `𝔠_r`":
`P_z{τ_R < τ_{K₀}} ≤ sup_{y ∈ 𝔠_r} P_y{τ_R < τ_{K₀}}`. The path from `z` meets `𝔠_r` no later than `K₀` and `𝔠_R`
(`sphere_hit_le_of_inside`), so `h_z(K₀) = E[h_{Z_{τ_r}}(K₀)]` (`hitProb_eq_setLIntegral`), with `Z_{τ_r} ∈ 𝔠_r`. -/
theorem measure_lt_le_iSup_sphere_r {K₀ : Set ℂ} (hK : IsClosed K₀) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hK₀r : ∀ y ∈ K₀, r ≤ ‖y‖) {z : ℂ} (hz : ‖z‖ ≤ r) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ) (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) :
    P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K₀ 0 ω} ≤
      ⨆ y ∈ Metric.sphere (0 : ℂ) r, (1 - hitProb R K₀ y) := by
  have hR : 0 < R := hr.trans_le hrR
  rw [measure_hittingAfter_sphere_lt hZ hm hc hK R]
  set S := ⨆ y ∈ Metric.sphere (0 : ℂ) r, (1 - hitProb R K₀ y) with hSdef
  -- "a path from `z` meets `K₀` only at or after time `τ_r`"
  have hFE : ∀ᵐ ω ∂P, hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω ≤ hittingAfter Z K₀ 0 ω := by
    filter_upwards [hZ.ae_eval_zero] with ω h0ω
    rw [hittingAfter_eq_pathHit hc Metric.isClosed_sphere, hittingAfter_eq_pathHit hc hK]
    exact sphere_hit_le_of_inside (hc ω) (by show ‖Z 0 ω‖ ≤ r; rw [h0ω]; exact hz) hK hK₀r
  -- the strong Markov property at `τ_r`
  have hS := hitProb_eq_setLIntegral hZ hm hc (F := Metric.sphere (0 : ℂ) r) Metric.isClosed_sphere hK hR hFE
  have hae : ∀ᵐ ω ∂P,
      ω ∈ {ω | hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω ≤ hittingAfter Z (Metric.sphere (0 : ℂ) R) 0 ω} ∧
        1 - S ≤ hitProb R K₀ (Z (ENNReal.toNNReal (hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω)) ω) := by
    filter_upwards [hZ.ae_eval_zero, ae_hittingAfter_sphere_lt_top hZ hc hR] with ω h0ω hlt
    have hle : pathHit (Metric.sphere (0 : ℂ) r) (fun t => Z t ω) ≤
        pathHit (Metric.sphere (0 : ℂ) R) (fun t => Z t ω) :=
      sphere_hit_le_of_inside (hc ω) (by show ‖Z 0 ω‖ ≤ r; rw [h0ω]; exact hz) Metric.isClosed_sphere
        (fun y hy => by rw [mem_sphere_zero_iff_norm.1 hy]; exact hrR)
    rw [hittingAfter_eq_pathHit hc Metric.isClosed_sphere] at hlt
    have hmem := pathHit_mem Metric.isClosed_sphere (hc ω) (lt_of_le_of_lt hle hlt)
    refine ⟨?_, ?_⟩
    · show hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω ≤ hittingAfter Z (Metric.sphere (0 : ℂ) R) 0 ω
      rw [hittingAfter_eq_pathHit hc Metric.isClosed_sphere, hittingAfter_eq_pathHit hc Metric.isClosed_sphere]
      exact hle
    · rw [hittingAfter_eq_pathHit hc Metric.isClosed_sphere]
      have hy := le_iSup₂ (f := fun y (_ : y ∈ Metric.sphere (0 : ℂ) r) => 1 - hitProb R K₀ y) _ hmem
      exact tsub_le_iff_right.2 (tsub_le_iff_left.1 hy)
  have h1S : 1 - S ≤ hitProb R K₀ z := by
    calc 1 - S = ∫⁻ _, (1 - S) ∂P := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, hitProb R K₀ (Z (ENNReal.toNNReal (hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω)) ω) ∂P :=
          lintegral_mono_ae (hae.mono fun ω h => h.2)
      _ = ∫⁻ ω in {ω | hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω ≤
            hittingAfter Z (Metric.sphere (0 : ℂ) R) 0 ω},
            hitProb R K₀ (Z (ENNReal.toNNReal (hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω)) ω) ∂P := by
          rw [Measure.restrict_eq_self_of_ae_mem
            (s := {ω | hittingAfter Z (Metric.sphere (0 : ℂ) r) 0 ω ≤
              hittingAfter Z (Metric.sphere (0 : ℂ) R) 0 ω}) (hae.mono fun ω h => h.1)]
      _ = hitProb R K₀ z := hS.symm
  exact tsub_le_iff_right.2 (tsub_le_iff_left.1 h1S)

/-! ### Rotation (lines 1490-1491) -/

/-- Line 1490-1491: for `y ∈ 𝔠_r`, multiplication by `c = -ȳ/r` is a rotation: `|c| = 1`. -/
theorem norm_rotFactor {r : ℝ} (hr : 0 < r) {y : ℂ} (hy : ‖y‖ = r) : ‖-(starRingEnd ℂ) y / (r : ℂ)‖ = 1 := by
  rw [norm_div, norm_neg, Complex.norm_conj, hy, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']

/-- Lines 1490-1491: the rotation by `c = -ȳ/r` maps `y ∈ 𝔠_r` to the starting point `-r`. -/
theorem rotFactor_mul {r : ℝ} (hr : 0 < r) {y : ℂ} (hy : ‖y‖ = r) : -(starRingEnd ℂ) y / (r : ℂ) * y = -(r : ℂ) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [div_mul_eq_mul_div, neg_mul, Complex.conj_mul', hy, neg_div, sq, mul_div_assoc, div_self hr', mul_one]

/-- Line 1491: rotation "preserves the hypothesis": for `|c| = 1`, `cK₀` is compact, lies in the annulus, and its
moduli cover `[r, R]`. -/
theorem rot_props {c : ℂ} (hc : ‖c‖ = 1) {K₀ : Set ℂ} {r R : ℝ} (hK : IsCompact K₀)
    (hann : ∀ y ∈ K₀, r ≤ ‖y‖ ∧ ‖y‖ ≤ R) (hproj : Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K₀) :
    IsCompact ((fun y => c * y) '' K₀) ∧ (∀ y ∈ (fun y => c * y) '' K₀, r ≤ ‖y‖ ∧ ‖y‖ ≤ R) ∧
      Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' ((fun y => c * y) '' K₀) := by
  refine ⟨hK.image (continuous_const.mul continuous_id), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    show r ≤ ‖c * y‖ ∧ ‖c * y‖ ≤ R
    rw [norm_mul, hc, one_mul]
    exact hann y hy
  · intro t ht
    obtain ⟨y, hy, rfl⟩ := hproj ht
    refine ⟨c * y, ⟨y, hy, rfl⟩, ?_⟩
    show ‖c * y‖ = ‖y‖
    rw [norm_mul, hc, one_mul]

/-! ### The inversion `I(w) = r/w` (lines 1493-1495) -/

/-- `|I(y)| = r/|y|`. -/
theorem norm_inv_map {r : ℝ} (hr : 0 < r) (y : ℂ) : ‖(r : ℂ) / y‖ = r / ‖y‖ := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- Line 1494: `I` maps `-r` to `-1`. -/
theorem inv_neg_self {r : ℝ} (hr : 0 < r) : (r : ℂ) / (-(r : ℂ)) = -1 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [div_neg, div_self hr']

/-- Lines 1493-1494: `I` maps `𝔠_R` onto `𝔠_s`, `s = r/R`. -/
theorem inv_image_sphere {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (fun w : ℂ => (r : ℂ) / w) '' Metric.sphere 0 R = Metric.sphere 0 (r / R) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hr0 := hr.ne'
  have hR0 := hR.ne'
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw ⊢
    rw [norm_inv_map hr, hw]
  · intro hv
    rw [mem_sphere_zero_iff_norm] at hv
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, norm_zero] at hv
      exact (div_pos hr hR).ne' hv.symm
    refine ⟨(r : ℂ) / v, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_inv_map hr, hv]
      field_simp
    · show (r : ℂ) / ((r : ℂ) / v) = v
      field_simp

/-- Lines 1494-1495: `K₁ = I(K₀)` is compact and lies in `{s ≤ |w| ≤ 1}`, `s = r/R`. -/
theorem inv_image_props {r R : ℝ} (hr : 0 < r) {K₀ : Set ℂ} (hK : IsCompact K₀)
    (hann : ∀ y ∈ K₀, r ≤ ‖y‖ ∧ ‖y‖ ≤ R) :
    IsCompact ((fun w : ℂ => (r : ℂ) / w) '' K₀) ∧
      ∀ w ∈ (fun w : ℂ => (r : ℂ) / w) '' K₀, r / R ≤ ‖w‖ ∧ ‖w‖ ≤ 1 := by
  refine ⟨hK.image_of_continuousOn (continuousOn_const.div continuousOn_id fun y hy h => ?_), ?_⟩
  · have h' : y = 0 := h
    have := (hann y hy).1
    rw [h', norm_zero] at this
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := hann y hy
    have hy0 : 0 < ‖y‖ := hr.trans_le h1
    rw [norm_inv_map hr]
    exact ⟨div_le_div_of_nonneg_left hr.le hy0 h2, (div_le_one hy0).2 h1⟩

/-- Line 1495: the circular projection of `K₁ = I(K₀)` is `[s, 1]`, `s = r/R`. -/
theorem circProj_inv_image {r R : ℝ} (hr : 0 < r) (hrR : r < R) {K₀ : Set ℂ}
    (hann : ∀ y ∈ K₀, r ≤ ‖y‖ ∧ ‖y‖ ≤ R) (hproj : Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K₀) :
    circProj ((fun w : ℂ => (r : ℂ) / w) '' K₀) = (fun t : ℝ => (t : ℂ)) '' Set.Icc (r / R) 1 := by
  have hR : 0 < R := hr.trans hrR
  unfold circProj
  ext v
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hann y hy
    have hy0 : 0 < ‖y‖ := hr.trans_le h1
    refine ⟨‖(r : ℂ) / y‖, ⟨?_, ?_⟩, rfl⟩
    · rw [norm_inv_map hr]
      exact div_le_div_of_nonneg_left hr.le hy0 h2
    · rw [norm_inv_map hr, div_le_one hy0]
      exact h1
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have ht0 : 0 < t := lt_of_lt_of_le (div_pos hr hR) ht1
    have hrt : r / t ∈ Set.Icc r R := by
      constructor
      · rw [le_div_iff₀ ht0]
        have := mul_le_mul_of_nonneg_left ht2 hr.le
        linarith
      · rw [div_le_iff₀ ht0]
        rw [div_le_iff₀ hR] at ht1
        nlinarith
    obtain ⟨y, hy, hyn⟩ := hproj hrt
    have hyn' : ‖y‖ = r / t := hyn
    refine ⟨(r : ℂ) / y, ⟨y, hy, rfl⟩, ?_⟩
    show (((‖(r : ℂ) / y‖ : ℝ)) : ℂ) = (t : ℂ)
    rw [norm_inv_map hr, hyn']
    congr 1
    have := hr.ne'
    have := ht0.ne'
    field_simp

/-! ### The final bound (lines 1592-1606) -/

/-- Line 1604: `2s/(1 + s²) = 2rR/(r² + R²)` for `s = r/R`. -/
theorem two_s_eq {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    2 * (r / R) / (1 + (r / R) ^ 2) = 2 * r * R / (r ^ 2 + R ^ 2) := by
  have := hr.ne'
  have := hR.ne'
  field_simp
  ring

/-- Lines 1592-1603: "By Theorem `t.beurling-projection` with `a = -1` and Lemma `l.slit-escape`, both with `s` in
place of `r`, `P_{-1}{τ_s < τ_{K₁}} ≤ P_{-1}{τ_s < τ_{[s,1]}} = (4/π) arctan √(2s/(1 + s²))`", for a compact
`K₁ ⊂ {|w| ≥ s}` whose circular projection is `[s, 1]`. The theorem and the lemma are used through their library
forms, as in the Book file of the section (`beurling_projection_of_reflection` with `hitProb_reflect_le`,
`slit_escape_of_exit` with `harmonic_exit`). -/
theorem prob_neg_one_le {K₁ : Set ℂ} (hK : IsCompact K₁) {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hKs : ∀ w ∈ K₁, s ≤ ‖w‖) (hproj : circProj K₁ = (fun t : ℝ => (t : ℂ)) '' Set.Icc s 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ)
    (hZ : IsPlanarBrownian P Z (-1)) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    (P {ω | hittingAfter Z (Metric.sphere 0 s) 0 ω < hittingAfter Z K₁ 0 ω}).toReal ≤
      4 / Real.pi * Real.arctan (Real.sqrt (2 * s / (1 + s ^ 2))) := by
  have hproj' := beurling_projection_of_reflection hs
    (fun K' hK' hK'r x hx => hitProb_reflect_le hs hK' hK'r hx) hK hKs (by linarith : (-1 : ℝ) < -s)
    (by push_cast; exact hZ) hm hc
  rw [hproj] at hproj'
  have e := slit_escape_of_exit hs hs1 hZ hm hc
    fun D hD hzD hfin E hE hED f hf hfb h hh hhb hlim => harmonic_exit hD hzD hZ hm hc hfin hE hED hf hfb hh hhb hlim
  rw [← e]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hproj'

/-- Lines 1604-1606: "The second bound follows from `arctan x ≤ x` for `x ≥ 0` and `r² + R² ≥ R²`":
`(4/π) arctan √(2rR/(r² + R²)) ≤ (4√2/π) √(r/R)`. -/
theorem arctan_bound_le {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2))) ≤
      4 * Real.sqrt 2 / Real.pi * Real.sqrt (r / R) := by
  have h1 : 2 * r * R / (r ^ 2 + R ^ 2) ≤ 2 * r * R / R ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg r])
  have e : 2 * r * R / R ^ 2 = 2 * (r / R) := by
    have := hR.ne'
    field_simp
  have h2 : Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2)) ≤ Real.sqrt 2 * Real.sqrt (r / R) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (h1.trans_eq e)
  have h3 := arctan_le_self_of_nonneg (Real.sqrt_nonneg (2 * r * R / (r ^ 2 + R ^ 2)))
  calc 4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2)))
      ≤ 4 / Real.pi * (Real.sqrt 2 * Real.sqrt (r / R)) :=
        mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)
    _ = 4 * Real.sqrt 2 / Real.pi * Real.sqrt (r / R) := by ring

/-- DIFFERENCE OF FORM (E-063): rotation invariance at the law level
(`hitProb_rotate`); the motions from `-r` and from `-1` to which `eq:sharp-beurling-inversion` and the final bound
are applied are the translates of the given motion (FILL, `isPlanarBrownian_add_const`), and
`measure_hittingAfter_sphere_lt` identifies `P_{-r}{τ_R < τ_{K₀}}` with `1 - h_{-r}(K₀)`.

Lines 1490-1500 and 1592-1604, for a starting point `y ∈ 𝔠_r`: "by rotation, which preserves the hypothesis, from the starting point
`-r`" (`hitProb_rotate` with `c = -ȳ/r`, `rot_props`); "If `-r ∈ K₀` the probability is zero"
(`hitProb_of_mem`); otherwise `eq:sharp-beurling-inversion` (`hinv`), the properties of `K₁ = I(K₀)`
(`inv_image_props`, `circProj_inv_image`) and the final bound (`prob_neg_one_le`, `two_s_eq`) give
`P_y{τ_R < τ_{K₀}} ≤ (4/π) arctan √(2rR/(r² + R²))`. -/
theorem one_sub_hitProb_le (hinv : SharpBeurlingInversion.{u}) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {K₀ : Set ℂ} (hK : IsCompact K₀) (hann : ∀ y ∈ K₀, r ≤ ‖y‖ ∧ ‖y‖ ≤ R)
    (hproj : Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K₀)
    {z : ℂ} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ)
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    {y : ℂ} (hy : ‖y‖ = r) :
    1 - hitProb R K₀ y ≤
      ENNReal.ofReal (4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2)))) := by
  have hR : 0 < R := hr.trans hrR
  have hcn := norm_rotFactor hr hy
  have hcy := rotFactor_mul hr hy
  obtain ⟨hK', hann', hproj'⟩ := rot_props hcn hK hann hproj
  -- rotation
  have hrot := hitProb_rotate hcn hK.isClosed R y
  rw [hcy] at hrot
  rw [← hrot]
  by_cases hmem : -(r : ℂ) ∈ (fun w => -(starRingEnd ℂ) y / (r : ℂ) * w) '' K₀
  · -- "If `-r ∈ K₀` the probability is zero"
    rw [hitProb_of_mem hK'.isClosed R hmem, tsub_self]
    exact zero_le
  · -- the motions from `-r` and from `-1`: translates of `Z`
    have hW : IsPlanarBrownian P (fun t ω => Z t ω + (-(r : ℂ) - z)) (-(r : ℂ)) := by
      have h := isPlanarBrownian_add_const hZ (-(r : ℂ) - z)
      rwa [show z + (-(r : ℂ) - z) = -(r : ℂ) by ring] at h
    have hW' : IsPlanarBrownian P (fun t ω => Z t ω + (-1 - z)) (-1) := by
      have h := isPlanarBrownian_add_const hZ (-1 - z)
      rwa [show z + (-1 - z) = -1 by ring] at h
    have hmW : ∀ t, Measurable fun ω => Z t ω + (-(r : ℂ) - z) := fun t => (hm t).add_const _
    have hcW : ∀ ω, Continuous fun t => Z t ω + (-(r : ℂ) - z) := fun ω => (hc ω).add continuous_const
    have hmW' : ∀ t, Measurable fun ω => Z t ω + (-1 - z) := fun t => (hm t).add_const _
    have hcW' : ∀ ω, Continuous fun t => Z t ω + (-1 - z) := fun ω => (hc ω).add continuous_const
    -- `eq:sharp-beurling-inversion`
    have heq := hinv r R hr hrR _ hK' hann' hmem P _ hW hmW hcW P _ hW' hmW' hcW'
    rw [measure_hittingAfter_sphere_lt hW hmW hcW hK'.isClosed R] at heq
    rw [heq]
    -- the final bound at `-1`
    obtain ⟨hK₁, hK₁n⟩ := inv_image_props hr hK' hann'
    have hb := prob_neg_one_le hK₁ (div_pos hr hR) ((div_lt_one hR).2 hrR) (fun w hw => (hK₁n w hw).1)
      (circProj_inv_image hr hrR hann' hproj') P _ hW' hmW' hcW'
    rw [two_s_eq hr hR] at hb
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hb

/-- The first bound of the exercise (solution lines 1486-1604): for `0 < r < R`, `K` compact with
`[r, R] ⊂ {|y| : y ∈ K}` and `|z| ≤ r`, `P_z{τ_R < τ_K} ≤ (4/π) arctan √(2rR/(r² + R²))`. Removing the rest of `K`
(`measure_lt_le_inter`), the strong Markov property at `τ_r` (`measure_lt_le_iSup_sphere_r`), and for each starting
point on `𝔠_r` the rotation, the inversion and the final bound (`one_sub_hitProb_le`). -/
theorem sharp_bound (hinv : SharpBeurlingInversion.{u}) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {K : Set ℂ}
    (hK : IsCompact K) (hKR : Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K) {z : ℂ} (hz : ‖z‖ ≤ r)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ)
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal ≤
      4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2))) := by
  have hb : 0 ≤ 4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2))) :=
    mul_nonneg (by positivity) (Real.arctan_nonneg.2 (Real.sqrt_nonneg _))
  refine ENNReal.toReal_le_of_le_ofReal hb ?_
  obtain ⟨hK₀, hann, hproj⟩ := inter_annulus_props hK hKR
  refine (measure_lt_le_inter hK r R P Z hc).trans ?_
  refine (measure_lt_le_iSup_sphere_r hK₀.isClosed hr hrR.le (fun y hy => (hann y hy).1) hz P Z hZ hm hc).trans ?_
  exact iSup₂_le fun y hy =>
    one_sub_hitProb_le hinv hr hrR hK₀ hann hproj P Z hZ hm hc (mem_sphere_zero_iff_norm.1 hy)

/-! ### The equality for `K = [r, R]`, `z = -r` (lines 1606-1608) -/

/-- Line 1606: for `K = [r, R]`, `K₀ = K`. -/
theorem seg_inter_annulus {r R : ℝ} (hr : 0 < r) :
    (fun t : ℝ => (t : ℂ)) '' Set.Icc r R ∩ {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R} =
      (fun t : ℝ => (t : ℂ)) '' Set.Icc r R := by
  refine Set.inter_eq_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩
  show r ≤ ‖(t : ℂ)‖ ∧ ‖(t : ℂ)‖ ≤ R
  rw [Complex.norm_real, Real.norm_of_nonneg (hr.le.trans ht.1)]
  exact ht

/-- Lines 1606-1607: for `K = [r, R]`, `K₁ = I(K₀) = [s, 1]`, `s = r/R`. -/
theorem inv_image_seg {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    (fun w : ℂ => (r : ℂ) / w) '' ((fun t : ℝ => (t : ℂ)) '' Set.Icc r R) =
      (fun t : ℝ => (t : ℂ)) '' Set.Icc (r / R) 1 := by
  have hR : 0 < R := hr.trans hrR
  ext v
  constructor
  · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
    have ht0 : 0 < t := hr.trans_le ht1
    refine ⟨r / t, ⟨div_le_div_of_nonneg_left hr.le ht0 ht2, (div_le_one ht0).2 ht1⟩, ?_⟩
    exact Complex.ofReal_div r t
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    have hu0 : 0 < u := lt_of_lt_of_le (div_pos hr hR) hu1
    refine ⟨((r / u : ℝ) : ℂ), ⟨r / u, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · rw [le_div_iff₀ hu0]
      have := mul_le_mul_of_nonneg_left hu2 hr.le
      linarith
    · rw [div_le_iff₀ hu0]
      rw [div_le_iff₀ hR] at hu1
      nlinarith
    · show (r : ℂ) / ((r / u : ℝ) : ℂ) = (u : ℂ)
      rw [← Complex.ofReal_div]
      congr 1
      have := hr.ne'
      have := hu0.ne'
      field_simp

/-- Lines 1606-1608: "When `K = [r, R]` and `z = -r` we have `K₀ = K` and `K₁ = [s, 1]`, so the comparisons leading to
the first bound are equalities": `P_{-r}{τ_R < τ_{[r,R]}} = (4/π) arctan √(2rR/(r² + R²))`. From `-r` no strong Markov
step and no rotation are needed; `K₀ = K` (`seg_inter_annulus`), `eq:sharp-beurling-inversion` (`hinv`, with the
translate of `Z` as the motion from `-1`), `K₁ = [s, 1]` (`inv_image_seg`), and `l.slit-escape`
(`slit_escape_of_exit`). -/
theorem sharp_equality (hinv : SharpBeurlingInversion.{u}) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ)
    (hZ : IsPlanarBrownian P Z (-(r : ℂ))) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω <
        hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc r R) 0 ω}).toReal =
      4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2))) := by
  have hR : 0 < R := hr.trans hrR
  have hKc : IsCompact ((fun t : ℝ => (t : ℂ)) '' Set.Icc r R) := isCompact_Icc.image Complex.continuous_ofReal
  -- `K₀ = K`
  rw [← seg_inter_annulus (R := R) hr]
  have hnot : -(r : ℂ) ∉ (fun t : ℝ => (t : ℂ)) '' Set.Icc r R ∩ {y : ℂ | r ≤ ‖y‖ ∧ ‖y‖ ≤ R} := by
    rintro ⟨⟨t, ht, he⟩, -⟩
    have he' : (t : ℂ) = -(r : ℂ) := he
    have h' : t = -r := by exact_mod_cast he'
    linarith [ht.1]
  have hW' : IsPlanarBrownian P (fun t ω => Z t ω + (-1 + (r : ℂ))) (-1) := by
    have h := isPlanarBrownian_add_const hZ (-1 + (r : ℂ))
    rwa [show -(r : ℂ) + (-1 + (r : ℂ)) = -1 by ring] at h
  have hmW' : ∀ t, Measurable fun ω => Z t ω + (-1 + (r : ℂ)) := fun t => (hm t).add_const _
  have hcW' : ∀ ω, Continuous fun t => Z t ω + (-1 + (r : ℂ)) := fun ω => (hc ω).add continuous_const
  -- `eq:sharp-beurling-inversion`
  have heq := hinv r R hr hrR _ (hKc.inter_right (isClosed_annulus r R)) (fun y hy => hy.2) hnot P Z hZ hm hc
    P _ hW' hmW' hcW'
  -- `K₁ = [s, 1]` and `l.slit-escape`
  rw [heq, seg_inter_annulus hr, inv_image_seg hr hrR,
    slit_escape_of_exit (div_pos hr hR) ((div_lt_one hR).2 hrR) hW' hmW' hcW'
      (fun D hD hzD hfin E hE hED f hf hfb h hh hhb hlim =>
        harmonic_exit hD hzD hW' hmW' hcW' hfin hE hED hf hfb hh hhb hlim),
    two_s_eq hr hR]

/-! ### The constant `4√2/π` cannot be decreased (lines 1608-1611) -/

/-- Lines 1608-1610: the ratio `(4/π) s^{-1/2} arctan √(2s/(1 + s²))` "tends to `4√2/π` as `s ↓ 0`". FILL (the
limit, not argued in the text): with `x = √(2s/(1 + s²))`, the ratio is `(4/π) (arctan x / x) √(2/(1 + s²))`;
`arctan x / x → 1` as `x ↓ 0` (the derivative of `arctan` at `0` is `1`) and `√(2/(1 + s²)) → √2`. -/
theorem tendsto_ratio :
    Tendsto (fun s : ℝ => 4 / Real.pi * (Real.sqrt s)⁻¹ * Real.arctan (Real.sqrt (2 * s / (1 + s ^ 2))))
      (𝓝[>] 0) (𝓝 (4 * Real.sqrt 2 / Real.pi)) := by
  -- `arctan x / x → 1` as `x ↓ 0`
  have hslope : Tendsto (fun x : ℝ => x⁻¹ * Real.arctan x) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_arctan 0).tendsto_slope_zero_right
    have e1 : (1 : ℝ) / (1 + 0 ^ 2) = 1 := by norm_num
    rw [e1] at h
    refine h.congr fun t => ?_
    rw [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul]
  have hd : ∀ s : ℝ, 1 + s ^ 2 ≠ 0 := fun s => by positivity
  -- `x(s) = √(2s/(1 + s²)) → 0` through positive values
  have hx0 : Tendsto (fun s : ℝ => Real.sqrt (2 * s / (1 + s ^ 2))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun s : ℝ => Real.sqrt (2 * s / (1 + s ^ 2)) :=
        ((continuous_const.mul continuous_id').div (continuous_const.add (continuous_pow 2)) hd).sqrt
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : (0 : ℝ) < s := hs
      exact Real.sqrt_pos.2 (by positivity)
  have hA : Tendsto (fun s : ℝ => (Real.sqrt (2 * s / (1 + s ^ 2)))⁻¹ *
      Real.arctan (Real.sqrt (2 * s / (1 + s ^ 2)))) (𝓝[>] 0) (𝓝 1) := hslope.comp hx0
  have hB : Tendsto (fun s : ℝ => Real.sqrt (2 / (1 + s ^ 2))) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
    have hc : Continuous fun s : ℝ => Real.sqrt (2 / (1 + s ^ 2)) :=
      (continuous_const.div (continuous_const.add (continuous_pow 2)) hd).sqrt
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  have hprod := (hA.const_mul (4 / Real.pi)).mul hB
  rw [show 4 * Real.sqrt 2 / Real.pi = 4 / Real.pi * 1 * Real.sqrt 2 by ring]
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (0 : ℝ) < s := hs
  have hsplit : Real.sqrt (2 * s / (1 + s ^ 2)) = Real.sqrt s * Real.sqrt (2 / (1 + s ^ 2)) := by
    rw [← Real.sqrt_mul hs0.le]
    congr 1
    ring
  have h2 : Real.sqrt (2 / (1 + s ^ 2)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  show 4 / Real.pi * ((Real.sqrt (2 * s / (1 + s ^ 2)))⁻¹ * Real.arctan (Real.sqrt (2 * s / (1 + s ^ 2)))) *
      Real.sqrt (2 / (1 + s ^ 2)) = 4 / Real.pi * (Real.sqrt s)⁻¹ * Real.arctan (Real.sqrt (2 * s / (1 + s ^ 2)))
  generalize Real.arctan (Real.sqrt (2 * s / (1 + s ^ 2))) = A
  rw [hsplit, mul_inv]
  calc 4 / Real.pi * ((Real.sqrt s)⁻¹ * (Real.sqrt (2 / (1 + s ^ 2)))⁻¹ * A) * Real.sqrt (2 / (1 + s ^ 2))
      = 4 / Real.pi * (Real.sqrt s)⁻¹ * A * ((Real.sqrt (2 / (1 + s ^ 2)))⁻¹ * Real.sqrt (2 / (1 + s ^ 2))) := by
        ring
    _ = 4 / Real.pi * (Real.sqrt s)⁻¹ * A := by rw [inv_mul_cancel₀ h2, mul_one]

/-- Lines 1608-1611: "the ratio of `P_z{τ_R < τ_K}` to `√(r/R)` is `(4/π) s^{-1/2} arctan √(2s/(1 + s²))`, which tends
to `4√2/π` as `s ↓ 0`. Hence no constant smaller than `4√2/π` works in Theorem `t.continuum-beurling`": for
`c < 4√2/π`, a small `s` with ratio above `c` (`tendsto_ratio`), and `r = s`, `R = 1`, `K = [s, 1]`, `z = -s`, where
the probability is the value of the equality case (`sharp_equality`). -/
theorem no_smaller_constant (hinv : SharpBeurlingInversion.{u}) (c : ℝ) (hc : c < 4 * Real.sqrt 2 / Real.pi) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ ∃ K : Set ℂ, IsCompact K ∧ Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K ∧
      ∃ z : ℂ, ‖z‖ ≤ r ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
          IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
            c * Real.sqrt (r / R) <
              (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal := by
  have hev := (tendsto_ratio.eventually (lt_mem_nhds hc)).and
    ((eventually_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioi (0 : ℝ)).and
      (nhdsWithin_le_nhds (eventually_lt_nhds one_pos) : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1))
  obtain ⟨s, hcs, hs0, hs1⟩ := hev.exists
  have hs0' : (0 : ℝ) < s := hs0
  refine ⟨s, 1, hs0', hs1, (fun t : ℝ => (t : ℂ)) '' Set.Icc s 1,
    isCompact_Icc.image Complex.continuous_ofReal, ?_, -(s : ℂ), ?_, ?_⟩
  · intro t ht
    refine ⟨(t : ℂ), ⟨t, ht, rfl⟩, ?_⟩
    show ‖(t : ℂ)‖ = t
    rw [Complex.norm_real, Real.norm_of_nonneg (hs0'.le.trans ht.1)]
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0'.le]
  · intro Ω _ P _ Z hZ hm hc'
    rw [sharp_equality hinv hs0' hs1 P Z hZ hm hc', div_one, show s ^ 2 + (1 : ℝ) ^ 2 = 1 + s ^ 2 by ring,
      mul_one]
    have hpos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0'
    calc c * Real.sqrt s
        < 4 / Real.pi * (Real.sqrt s)⁻¹ * Real.arctan (Real.sqrt (2 * s / (1 + s ^ 2))) * Real.sqrt s :=
          mul_lt_mul_of_pos_right hcs hpos
      _ = 4 / Real.pi * Real.arctan (Real.sqrt (2 * s / (1 + s ^ 2))) * ((Real.sqrt s)⁻¹ * Real.sqrt s) := by ring
      _ = 4 / Real.pi * Real.arctan (Real.sqrt (2 * s / (1 + s ^ 2))) := by
          rw [inv_mul_cancel₀ hpos.ne', mul_one]

/-! ### The exercise, given `eq:sharp-beurling-inversion` -/

/-- `x.sharp-continuum-beurling` (exercise lines 2781-2793, solution lines 1485-1611), given
`eq:sharp-beurling-inversion` (`hinv`, proved by Steps 1-4 of the solution): the four conjuncts of the Book statement
`x_sharp_continuum_beurling`, in its words. (1) `sharp_bound` and `arctan_bound_le`; (2) `sharp_equality`;
(3) "Deduce that Theorem `t.continuum-beurling` holds with `4√2/π` in place of `4`": the two bounds of (1) together;
(4) `no_smaller_constant`. -/
theorem sharp_beurling_of_inversion (hinv : SharpBeurlingInversion.{u}) :
    (∀ r R : ℝ, 0 < r → r < R → ∀ K : Set ℂ, IsCompact K → Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K →
      ∀ z : ℂ, ‖z‖ ≤ r →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
          IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
            (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal ≤
                4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2))) ∧
              4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2))) ≤
                4 * Real.sqrt 2 / Real.pi * Real.sqrt (r / R)) ∧
    (∀ r R : ℝ, 0 < r → r < R →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
          IsPlanarBrownian P Z (-(r : ℂ)) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
            (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω <
                hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc r R) 0 ω}).toReal =
              4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2)))) ∧
    (∀ r R : ℝ, 0 < r → r < R → ∀ K : Set ℂ, IsCompact K → Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K →
      ∀ z : ℂ, ‖z‖ ≤ r →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
          IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
            (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal ≤
              4 * Real.sqrt 2 / Real.pi * Real.sqrt (r / R)) ∧
    (∀ c : ℝ, c < 4 * Real.sqrt 2 / Real.pi →
      ∃ r R : ℝ, 0 < r ∧ r < R ∧ ∃ K : Set ℂ, IsCompact K ∧ Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K ∧
        ∃ z : ℂ, ‖z‖ ≤ r ∧
          ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
            IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
              c * Real.sqrt (r / R) <
                (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal) := by
  refine ⟨?_, ?_, ?_, no_smaller_constant hinv⟩
  · intro r R hr hrR K hK hKR z hz Ω _ P _ Z hZ hm hc
    exact ⟨sharp_bound hinv hr hrR hK hKR hz P Z hZ hm hc, arctan_bound_le hr (hr.trans hrR)⟩
  · intro r R hr hrR Ω _ P _ Z hZ hm hc
    exact sharp_equality hinv hr hrR P Z hZ hm hc
  · intro r R hr hrR K hK hKR z hz Ω _ P _ Z hZ hm hc
    exact (sharp_bound hinv hr hrR hK hKR hz P Z hZ hm hc).trans (arctan_bound_le hr (hr.trans hrR))

end LaplacianGrowth.Continuum.Brownian.ExercisesSharpBeurling
