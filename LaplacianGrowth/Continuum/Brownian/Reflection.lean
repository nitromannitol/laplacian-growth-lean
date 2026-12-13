import LaplacianGrowth.Continuum.Brownian.ReflectionPairs

/-!
# The reflection lemma `l.reflection`

Lemma `l.reflection` of the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex`, lines 1752-1761): "Let `r > 0`, let `K ⊂ {|z| ≥ r}` be compact, let
`K⁺ := K ∩ {Im z > 0}` and `K⁻ := K ∩ {Im z ≤ 0}`, and let `K̃ := K⁺ ∪ R K⁻` be the set obtained by reflecting `K⁻`
across the real axis. Then for every real `a` with `|a| > r`, `P_a{τ_r < τ_K} ≤ P_a{τ_r < τ_K̃}`."

The objects of the proof and its Step 1 are in `Continuum/Brownian/ReflectionPairs.lean`. This file has Step 2 (lines
1815-1848) and the lemma.

* `reflectionG_eq_integral`: "by the strong Markov property at time `T` we have `g(a) = E_a g(Z_T)`" (lines 1826-1828).
* `reflectionG_eq_zero_of_im_eq_zero`, `reflectionG_add_conj_le_zero_of_norm_eq`, `reflectionG_add_conj_le_reflectionM`:
  the values of `g` at the possible values of `Z_T` (lines 1828-1835).
* `map_firstHitPos_conj`, `measureReal_im_pos_le_half`: the law of `Z_T` is symmetric and gives probability at most
  `1/2` to the upper half-plane (lines 1835-1837).
* `reflectionG_eq_setIntegral`, `reflectionG_le_half`: the display of lines 1839-1844.
* `reflectionM_eq_zero`: `M = 0` (lines 1845-1847); `hitProb_reflect_le`: `h_a(K̃) ≤ h_a(K)` (lines 1847-1848).
* `reflection`: the lemma, in the form of the frozen statement `l_reflection` (lines 1767-1769).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

open LaplacianGrowth.Continuum.BrownianBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {r : ℝ} {K : Set ℂ} {x : ℂ}

/-! ### The time `T` and the position `Z_T` -/

/-- Lines 1816-1817 of the chapter on continuous potential theory, pin 65beea4: "let `T` be the first time at which the
path from `a` meets `K ∪ RK ∪ C_r`"; this is the position `Z_T` (at time `0` if `T = ∞`, which has probability `0`). -/
abbrev firstHitPos (r : ℝ) (K : Set ℂ) (Z : ℝ≥0 → Ω → ℂ) (ω : Ω) : ℂ :=
  Z (ENNReal.toNNReal (hittingAfter Z (K ∪ (starRingEnd ℂ) '' K ∪ Metric.sphere 0 r) 0 ω)) ω

/-- FILL: `K ∪ RK ∪ C_r` is closed for compact `K`. -/
theorem isClosed_union_conj_sphere (hK : IsCompact K) (r : ℝ) :
    IsClosed (K ∪ (starRingEnd ℂ) '' K ∪ Metric.sphere 0 r) :=
  (hK.isClosed.union (isCompact_conj_image hK).isClosed).union Metric.isClosed_sphere

/-- FILL (lines 1823-1824: "Reflection in the real axis maps `K ∪ RK` to itself"; it maps `C_r` to itself, line 1782). -/
theorem conj_image_union_conj_sphere (K : Set ℂ) (r : ℝ) :
    (starRingEnd ℂ) '' (K ∪ (starRingEnd ℂ) '' K ∪ Metric.sphere 0 r) = K ∪ (starRingEnd ℂ) '' K ∪ Metric.sphere 0 r := by
  rw [Set.image_union, conj_image_union_conj, conj_image_sphere]

/-- FILL (measurability): `Z_T` is measurable. -/
theorem measurable_firstHitPos (hK : IsCompact K) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) : Measurable (firstHitPos r K Z) :=
  measurable_stoppedAt_hitting hm hc (isClosed_union_conj_sphere hK r)

/-- FILL (line 1817, "then `T ≤ τ_r < ∞`"): almost surely `T < ∞`, so `Z_T ∈ K ∪ RK ∪ C_r`. -/
theorem ae_firstHitPos_mem (hr : 0 < r) (hK : IsCompact K) (hZ : IsPlanarBrownian P Z x)
    (hc : ∀ ω, Continuous fun t => Z t ω) :
    ∀ᵐ ω ∂P, firstHitPos r K Z ω ∈ K ∪ (starRingEnd ℂ) '' K ∪ Metric.sphere 0 r := by
  have hF := isClosed_union_conj_sphere hK r
  filter_upwards [ae_hittingAfter_sphere_lt_top hZ hc hr] with ω hω
  have hT : hittingAfter Z (K ∪ (starRingEnd ℂ) '' K ∪ Metric.sphere 0 r) 0 ω < ⊤ :=
    lt_of_le_of_lt (hittingAfter_anti hc hF Metric.isClosed_sphere Set.subset_union_right ω) hω
  unfold firstHitPos
  rw [hittingAfter_eq_pathHit hc hF] at hT ⊢
  exact pathHit_mem hF (hc ω) hT

/-! ### Step 2 -/

/-- STEP 2, "Since both `K` and `K̃` lie in `K ∪ RK`, by the strong Markov property at time `T` we have
`g(a) = E_a g(Z_T)`" (lines 1826-1828 of the chapter on continuous potential theory, pin 65beea4), for a planar
Brownian motion `Z` from `x` with measurable values and continuous paths. From `hitProb_eq_lintegral` for `K̃` and for
`K` (`K̃ ∪ C_r` and `K ∪ C_r` lie in `K ∪ RK ∪ C_r`). -/
theorem reflectionG_eq_integral [IsProbabilityMeasure P] (hr : 0 < r) (hK : IsCompact K)
    (hZ : IsPlanarBrownian P Z x) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    reflectionG r K x = ∫ ω, reflectionG r K (firstHitPos r K Z ω) ∂P := by
  have hF := isClosed_union_conj_sphere hK r
  have h1 := hitProb_eq_lintegral hZ hm hc hF (isCompact_Ktilde hK).isClosed hr
    (Set.union_subset_union_left _ (Ktilde_subset K))
  have h2 := hitProb_eq_lintegral hZ hm hc hF hK.isClosed hr
    (Set.union_subset_union_left _ Set.subset_union_left)
  have h := setIntegral_reflectionG_eq (P := P) (measurable_firstHitPos (r := r) hK hm hc) r K Set.univ
  rw [Measure.restrict_univ] at h
  unfold reflectionG
  rw [h1, h2]
  unfold reflectionG at h
  exact h.symm

/-- STEP 2, the values of `g` at the real values of `Z_T` (lines 1828-1832 of the chapter on continuous potential
theory, pin 65beea4): "At a real point `x` of `K ∪ RK`, both `h_x(K)` and `h_x(K̃)` equal `1`, since the real points of
`K ∪ RK`, of `K` and of `K̃` coincide; at a real point of `C_r`, both equal `1_K(x)`. So `g = 0` at the real values of
`Z_T`." -/
theorem reflectionG_eq_zero_of_im_eq_zero (hK : IsCompact K) {y : ℂ}
    (hy : y ∈ K ∪ (starRingEnd ℂ) '' K ∪ Metric.sphere 0 r) (him : y.im = 0) : reflectionG r K y = 0 := by
  have hKt := (isCompact_Ktilde hK).isClosed
  unfold reflectionG
  rcases hy with hy | hy
  · have hyK : y ∈ K := (mem_union_conj_iff_of_im_eq_zero him).1 hy
    rw [hitProb_of_mem hKt r ((mem_Ktilde_iff_of_im_eq_zero him).2 hyK), hitProb_of_mem hK.isClosed r hyK,
      sub_self]
  · have hn : ‖y‖ = r := mem_sphere_zero_iff_norm.1 hy
    rw [hitProb_of_norm_eq hKt hn, hitProb_of_norm_eq hK.isClosed hn]
    by_cases hyK : y ∈ K
    · rw [Set.indicator_of_mem ((mem_Ktilde_iff_of_im_eq_zero him).2 hyK), Set.indicator_of_mem hyK, sub_self]
    · rw [Set.indicator_of_notMem (fun h => hyK ((mem_Ktilde_iff_of_im_eq_zero him).1 h)),
        Set.indicator_of_notMem hyK, sub_self]

/-- STEP 2, the values of `g` at a pair of points of the circle (lines 1832-1834 of the chapter on continuous potential
theory, pin 65beea4): "For a point `w` of `C_r` with `Im w > 0`, we have `1_K̃(w) = max{1_K(w), 1_K(w̄)}` and
`1_K̃(w̄) = 0`, so `g(w) + g(w̄) ≤ 0`." From `hitProb_of_norm_eq` (`h_z(K) = 1_K(z)` on `C_r`, line 1767). -/
theorem reflectionG_add_conj_le_zero_of_norm_eq (hK : IsCompact K) {w : ℂ} (hn : ‖w‖ = r) (him : 0 < w.im) :
    reflectionG r K w + reflectionG r K ((starRingEnd ℂ) w) ≤ 0 := by
  have hKt := (isCompact_Ktilde hK).isClosed
  have hn' : ‖(starRingEnd ℂ) w‖ = r := by rw [Complex.norm_conj]; exact hn
  -- `1_K̃(w̄) = 0`
  have hw' : (starRingEnd ℂ) w ∉ Ktilde K := fun h => by
    have h' := im_nonneg_of_mem_Ktilde h
    rw [Complex.conj_im] at h'
    linarith
  -- `1_K̃(w) = max{1_K(w), 1_K(w̄)}`
  have hiff : w ∈ Ktilde K ↔ w ∈ K ∨ (starRingEnd ℂ) w ∈ K := by
    rw [mem_Ktilde_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h.1
      · exact Or.inr h.1
    · rintro (h | h)
      · exact Or.inl ⟨h, him⟩
      · exact Or.inr ⟨h, him.le⟩
  unfold reflectionG
  rw [hitProb_of_norm_eq hKt hn, hitProb_of_norm_eq hK.isClosed hn, hitProb_of_norm_eq hKt hn',
    hitProb_of_norm_eq hK.isClosed hn', Set.indicator_of_notMem hw']
  by_cases h1 : w ∈ K <;> by_cases h2 : (starRingEnd ℂ) w ∈ K <;>
    simp [hiff, h1, h2]

/-- STEP 2, "Every other value of `Z_T` lies in a pair as in Step 1" (lines 1834-1835 of the chapter on continuous
potential theory, pin 65beea4), with the pairs of points of the circle (lines 1832-1834): for `y ∈ K ∪ RK ∪ C_r` with
`Im y > 0`, `g(y) + g(ȳ) ≤ M`. On `C_r` by `reflectionG_add_conj_le_zero_of_norm_eq` and `M ≥ 0`; otherwise `y` is a
point of `K ∪ RK` with `Im y > 0` (and `|y| > r`), and Step 1 applies (`reflectionG_add_conj_le`). -/
theorem reflectionG_add_conj_le_reflectionM (hr : 0 < r) (hK : IsCompact K) (hKr : ∀ z ∈ K, r ≤ ‖z‖) {y : ℂ}
    (hy : y ∈ K ∪ (starRingEnd ℂ) '' K ∪ Metric.sphere 0 r) (him : 0 < y.im) :
    reflectionG r K y + reflectionG r K ((starRingEnd ℂ) y) ≤ reflectionM r K := by
  by_cases hs : y ∈ Metric.sphere (0 : ℂ) r
  · exact (reflectionG_add_conj_le_zero_of_norm_eq hK (mem_sphere_zero_iff_norm.1 hs) him).trans
      (reflectionM_nonneg r K)
  · rcases hy with hy | hy
    · exact reflectionG_add_conj_le hr hK hKr hy him
    · exact absurd hy hs

/-- STEP 2, "the law of `Z_T` is symmetric under reflection across the real axis" (lines 1835-1836 of the chapter on
continuous potential theory, pin 65beea4; see the caption of the figure, lines 1823-1824: "Reflection in the real axis
maps `K ∪ RK` to itself and `Z_T` to `Z̄_T`"): for a real starting point `a`, `Z_T` and `Z̄_T` have the same law. The
reflection `Z̄` is a planar Brownian motion from `ā = a` (`IsPlanarBrownian.conj`) with the same time `T`
(`hittingAfter_conj_eq`), and the law of the position at `T` depends only on the starting point
(`map_stoppedAt_hitting_eq`). -/
theorem map_firstHitPos_conj (hK : IsCompact K) {a : ℝ} (hZ : IsPlanarBrownian P Z (a : ℂ))
    (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    P.map (firstHitPos r K Z) = P.map fun ω => (starRingEnd ℂ) (firstHitPos r K Z ω) := by
  have hF := isClosed_union_conj_sphere hK r
  have hV : IsPlanarBrownian P (fun t ω => (starRingEnd ℂ) (Z t ω)) (a : ℂ) := by
    have h := hZ.conj
    rwa [Complex.conj_ofReal] at h
  have h := map_stoppedAt_hitting_eq hZ hV hm (fun t => Complex.continuous_conj.measurable.comp (hm t)) hc
    (fun ω => Complex.continuous_conj.comp (hc ω)) hF
  have e : (fun ω => (fun t ω => (starRingEnd ℂ) (Z t ω))
      (ENNReal.toNNReal (hittingAfter (fun t ω => (starRingEnd ℂ) (Z t ω))
        (K ∪ (starRingEnd ℂ) '' K ∪ Metric.sphere 0 r) 0 ω)) ω) =
      fun ω => (starRingEnd ℂ) (firstHitPos r K Z ω) := by
    funext ω
    show (starRingEnd ℂ) (Z (ENNReal.toNNReal (hittingAfter (fun t ω => (starRingEnd ℂ) (Z t ω))
      (K ∪ (starRingEnd ℂ) '' K ∪ Metric.sphere 0 r) 0 ω)) ω) = _
    rw [hittingAfter_conj_eq hc hF (conj_image_union_conj_sphere K r)]
  rw [e] at h
  exact h

/-- FILL (for "pairing each point there with its reflection", lines 1837-1838): for a real starting point and `ψ`
bounded measurable on `ℂ`, `E_a ψ(Z_T) = E_a ψ(Z̄_T)`. From `map_firstHitPos_conj`. -/
theorem integral_firstHitPos_conj (hK : IsCompact K) {a : ℝ} (hZ : IsPlanarBrownian P Z (a : ℂ))
    (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) {ψ : ℂ → ℝ} (hψ : Measurable ψ) :
    ∫ ω, ψ (firstHitPos r K Z ω) ∂P = ∫ ω, ψ ((starRingEnd ℂ) (firstHitPos r K Z ω)) ∂P := by
  have hX := measurable_firstHitPos (r := r) hK hm hc
  rw [← integral_map hX.aemeasurable hψ.aestronglyMeasurable, map_firstHitPos_conj hK hZ hm hc]
  exact integral_map (Complex.continuous_conj.measurable.comp hX).aemeasurable hψ.aestronglyMeasurable

/-- STEP 2, "it gives probability at most `1/2` to the upper half-plane" (lines 1836-1837 of the chapter on continuous
potential theory, pin 65beea4): by the symmetry, `P{Im Z_T > 0} = P{Im Z_T < 0}`, and the two events are disjoint. -/
theorem measureReal_im_pos_le_half [IsProbabilityMeasure P] (hK : IsCompact K) {a : ℝ}
    (hZ : IsPlanarBrownian P Z (a : ℂ)) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    P.real {ω | 0 < (firstHitPos r K Z ω).im} ≤ 1 / 2 := by
  have hX := measurable_firstHitPos (r := r) hK hm hc
  have hU : MeasurableSet {y : ℂ | 0 < y.im} := measurableSet_lt measurable_const Complex.measurable_im
  have hL : MeasurableSet {ω | (firstHitPos r K Z ω).im < 0} :=
    measurableSet_lt (Complex.measurable_im.comp hX) measurable_const
  have h1 : P {ω | 0 < (firstHitPos r K Z ω).im} = P {ω | (firstHitPos r K Z ω).im < 0} := by
    have h := congrArg (fun μ : Measure ℂ => μ {y : ℂ | 0 < y.im}) (map_firstHitPos_conj (r := r) hK hZ hm hc)
    have hX' : Measurable fun ω => (starRingEnd ℂ) (firstHitPos r K Z ω) :=
      Complex.continuous_conj.measurable.comp hX
    rw [Measure.map_apply hX hU, Measure.map_apply hX' hU] at h
    rw [show {ω | 0 < (firstHitPos r K Z ω).im} = firstHitPos r K Z ⁻¹' {y : ℂ | 0 < y.im} from rfl, h]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Complex.conj_im, neg_pos]
  have h2 : P {ω | 0 < (firstHitPos r K Z ω).im} + P {ω | (firstHitPos r K Z ω).im < 0} ≤ 1 := by
    have hdisj : Disjoint {ω | 0 < (firstHitPos r K Z ω).im} {ω | (firstHitPos r K Z ω).im < 0} :=
      Set.disjoint_left.2 fun ω h h' => lt_asymm (show (0 : ℝ) < (firstHitPos r K Z ω).im from h) h'
    rw [← measure_union hdisj hL]
    exact prob_le_one
  rw [← h1] at h2
  have h3 := ENNReal.toReal_mono ENNReal.one_ne_top h2
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h3
  rw [measureReal_def]
  linarith

/-- FILL (integrability): `g(Z_T)` and its variants are integrable. -/
theorem integrable_indicator_reflectionG_comp [IsProbabilityMeasure P] {X : Ω → ℂ} (hX : Measurable X)
    {S : Set ℂ} (hS : MeasurableSet S) (ψ : ℂ → ℂ) (hψ : Measurable ψ) :
    Integrable (fun ω => S.indicator (fun y => reflectionG r K (ψ y)) (X ω)) P :=
  Integrable.of_bound
    ((((measurable_reflectionG r K).comp hψ).indicator hS).comp hX).aestronglyMeasurable 1
    (ae_of_all _ fun ω => (norm_indicator_le_norm_self _ _).trans (by
      rw [Real.norm_eq_abs]
      exact abs_reflectionG_le_one r K _))

/-- STEP 2, the equality in the display of lines 1839-1844 of the chapter on continuous potential theory, pin 65beea4:
"pairing each point there with its reflection we obtain `g(a) = E_a[g(Z_T) + g(Z̄_T); Im Z_T > 0]`", for a real
starting point. The real values of `Z_T` contribute `0` (`reflectionG_eq_zero_of_im_eq_zero`, almost surely
`Z_T ∈ K ∪ RK ∪ C_r`), and the values in the lower half-plane are paired with their reflections
(`integral_firstHitPos_conj`). -/
theorem reflectionG_eq_setIntegral [IsProbabilityMeasure P] (hr : 0 < r) (hK : IsCompact K) {a : ℝ}
    (hZ : IsPlanarBrownian P Z (a : ℂ)) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    reflectionG r K a = ∫ ω in {ω | 0 < (firstHitPos r K Z ω).im},
      (reflectionG r K (firstHitPos r K Z ω) + reflectionG r K ((starRingEnd ℂ) (firstHitPos r K Z ω))) ∂P := by
  have hX := measurable_firstHitPos (r := r) hK hm hc
  have hU : MeasurableSet {y : ℂ | 0 < y.im} := measurableSet_lt measurable_const Complex.measurable_im
  have hL : MeasurableSet {y : ℂ | y.im < 0} := measurableSet_lt Complex.measurable_im measurable_const
  have hc' : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  -- `g(Z_T) = g(Z_T) 1{Im Z_T > 0} + g(Z_T) 1{Im Z_T < 0}` almost surely: `g = 0` at the real values of `Z_T`
  have hsplit : (fun ω => reflectionG r K (firstHitPos r K Z ω)) =ᵐ[P] fun ω =>
      {y : ℂ | 0 < y.im}.indicator (fun y => reflectionG r K (id y)) (firstHitPos r K Z ω) +
        {y : ℂ | y.im < 0}.indicator (fun y => reflectionG r K (id y)) (firstHitPos r K Z ω) := by
    filter_upwards [ae_firstHitPos_mem hr hK hZ hc] with ω hω
    rcases lt_trichotomy (firstHitPos r K Z ω).im 0 with h | h | h
    · simp [h, not_lt.2 h.le]
    · simp [h, reflectionG_eq_zero_of_im_eq_zero hK hω h]
    · simp [h, not_lt.2 h.le]
  -- the lower half-plane is paired with the upper one
  have hpair : ∫ ω, {y : ℂ | y.im < 0}.indicator (fun y => reflectionG r K (id y)) (firstHitPos r K Z ω) ∂P =
      ∫ ω, {y : ℂ | 0 < y.im}.indicator (fun y => reflectionG r K ((starRingEnd ℂ) y)) (firstHitPos r K Z ω) ∂P := by
    rw [integral_firstHitPos_conj (r := r) hK hZ hm hc
      (ψ := {y : ℂ | y.im < 0}.indicator (fun y => reflectionG r K (id y)))
      ((measurable_reflectionG r K).indicator hL)]
    congr 1
    funext ω
    by_cases h : 0 < (firstHitPos r K Z ω).im
    · have h' : (starRingEnd ℂ) (firstHitPos r K Z ω) ∈ {y : ℂ | y.im < 0} := by
        show ((starRingEnd ℂ) (firstHitPos r K Z ω)).im < 0
        rw [Complex.conj_im]; linarith
      rw [Set.indicator_of_mem h', Set.indicator_of_mem (show firstHitPos r K Z ω ∈ {y : ℂ | 0 < y.im} from h)]
      rfl
    · have h' : (starRingEnd ℂ) (firstHitPos r K Z ω) ∉ {y : ℂ | y.im < 0} := by
        show ¬ ((starRingEnd ℂ) (firstHitPos r K Z ω)).im < 0
        rw [Complex.conj_im]; linarith
      rw [Set.indicator_of_notMem h',
        Set.indicator_of_notMem (show firstHitPos r K Z ω ∉ {y : ℂ | 0 < y.im} from h)]
  have hS : MeasurableSet {ω | 0 < (firstHitPos r K Z ω).im} := hX hU
  rw [reflectionG_eq_integral hr hK hZ hm hc, integral_congr_ae hsplit,
    integral_add (integrable_indicator_reflectionG_comp hX hU id measurable_id)
      (integrable_indicator_reflectionG_comp hX hL id measurable_id), hpair,
    ← integral_add (integrable_indicator_reflectionG_comp hX hU id measurable_id)
      (integrable_indicator_reflectionG_comp hX hU _ hc'), ← integral_indicator hS]
  congr 1
  funext ω
  by_cases h : 0 < (firstHitPos r K Z ω).im
  · have hy : firstHitPos r K Z ω ∈ {y : ℂ | 0 < y.im} := h
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      Set.indicator_of_mem (show ω ∈ {ω | 0 < (firstHitPos r K Z ω).im} from h)]
    rfl
  · have hy : firstHitPos r K Z ω ∉ {y : ℂ | 0 < y.im} := h
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy,
      Set.indicator_of_notMem (show ω ∉ {ω | 0 < (firstHitPos r K Z ω).im} from h), add_zero]

/-- STEP 2, the bound in the display of lines 1839-1844 of the chapter on continuous potential theory, pin 65beea4:
`g(a) = E_a[g(Z_T) + g(Z̄_T); Im Z_T > 0] ≤ M/2`, from `g(y) + g(ȳ) ≤ M` at the values of `Z_T` in the upper
half-plane (lines 1832-1835) and `P{Im Z_T > 0} ≤ 1/2` (lines 1836-1837). The printed proof takes `a` real with
`|a| > r` (line 1815); this bound does not use `|a| > r`, and `reflectionM_eq_zero` applies it only there. -/
theorem reflectionG_le_half [IsProbabilityMeasure P] (hr : 0 < r) (hK : IsCompact K) (hKr : ∀ z ∈ K, r ≤ ‖z‖)
    {a : ℝ} (hZ : IsPlanarBrownian P Z (a : ℂ)) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) : reflectionG r K a ≤ reflectionM r K / 2 := by
  have hX := measurable_firstHitPos (r := r) hK hm hc
  have hS : MeasurableSet {ω | 0 < (firstHitPos r K Z ω).im} :=
    measurableSet_lt measurable_const (Complex.measurable_im.comp hX)
  have hint : Integrable (fun ω => reflectionG r K (firstHitPos r K Z ω) +
      reflectionG r K ((starRingEnd ℂ) (firstHitPos r K Z ω))) P :=
    (integrable_reflectionG_comp hX r K).add
      (integrable_reflectionG_comp (Complex.continuous_conj.measurable.comp hX) r K)
  rw [reflectionG_eq_setIntegral hr hK hZ hm hc]
  calc ∫ ω in {ω | 0 < (firstHitPos r K Z ω).im},
        (reflectionG r K (firstHitPos r K Z ω) + reflectionG r K ((starRingEnd ℂ) (firstHitPos r K Z ω))) ∂P
      ≤ ∫ ω in {ω | 0 < (firstHitPos r K Z ω).im}, reflectionM r K ∂P := by
        refine setIntegral_mono_on_ae hint.integrableOn (integrable_const _).integrableOn hS ?_
        filter_upwards [ae_firstHitPos_mem hr hK hZ hc] with ω hω h
        exact reflectionG_add_conj_le_reflectionM hr hK hKr hω h
    _ = P.real {ω | 0 < (firstHitPos r K Z ω).im} * reflectionM r K := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 / 2 * reflectionM r K :=
        mul_le_mul_of_nonneg_right (measureReal_im_pos_le_half hK hZ hm hc) (reflectionM_nonneg r K)
    _ = reflectionM r K / 2 := by ring

/-- STEP 2, conclusion (lines 1845-1847 of the chapter on continuous potential theory, pin 65beea4): "Since also `g = 0`
at the two real points of `C_r`, taking the supremum over real `a` with `|a| ≥ r` we obtain `M ≤ M/2`, so `M = 0`."
For `|a| > r` by `reflectionG_le_half` (with the motion from `a` of `exists_isPlanarBrownian`); for `|a| = r` by
`reflectionG_eq_zero_of_im_eq_zero`. -/
theorem reflectionM_eq_zero (hr : 0 < r) (hK : IsCompact K) (hKr : ∀ z ∈ K, r ≤ ‖z‖) : reflectionM r K = 0 := by
  have hle : reflectionM r K ≤ reflectionM r K / 2 := by
    have h0 : (0 : ℝ) ≤ reflectionM r K / 2 := by linarith [reflectionM_nonneg r K]
    refine max_le h0 (csSup_le ⟨_, ⟨r, le_abs_self r, rfl⟩⟩ ?_)
    rintro _ ⟨a, ha, rfl⟩
    show reflectionG r K (a : ℂ) ≤ reflectionM r K / 2
    rcases (show r ≤ |a| from ha).lt_or_eq with ha' | ha'
    · obtain ⟨Ω₀, mΩ₀, P₀, Z₀, hP₀, hZ₀, hm₀, hc₀⟩ := exists_isPlanarBrownian (a : ℂ)
      haveI := hP₀
      exact reflectionG_le_half hr hK hKr hZ₀ hm₀ hc₀
    · have hs : (a : ℂ) ∈ K ∪ (starRingEnd ℂ) '' K ∪ Metric.sphere 0 r := by
        refine Or.inr (mem_sphere_zero_iff_norm.2 ?_)
        rw [Complex.norm_real, Real.norm_eq_abs, ha']
      rw [reflectionG_eq_zero_of_im_eq_zero hK hs (Complex.ofReal_im a)]
      exact h0
  linarith [reflectionM_nonneg r K]

/-- `l.reflection`, the comparison of hitting probabilities (lines 1768-1769 and 1847-1848 of the chapter on continuous
potential theory, pin 65beea4): "we must show that `h_a(K̃) ≤ h_a(K)`" ... "Hence `h_a(K̃) ≤ h_a(K)` for every real `a`
with `|a| > r`". From `g(a) ≤ M = 0` (`reflectionG_le_reflectionM`, `reflectionM_eq_zero`). -/
theorem hitProb_reflect_le {r : ℝ} (hr : 0 < r) {K : Set ℂ} (hK : IsCompact K) (hKr : ∀ z ∈ K, r ≤ ‖z‖) {a : ℝ}
    (ha : r < |a|) : hitProb r (Ktilde K) (a : ℂ) ≤ hitProb r K (a : ℂ) := by
  have h := reflectionG_le_reflectionM (K := K) ha.le
  rw [reflectionM_eq_zero hr hK hKr] at h
  unfold reflectionG at h
  exact (ENNReal.toReal_le_toReal (hitProb_ne_top r _ _) (hitProb_ne_top r _ _)).1 (by linarith)

/-- LEMMA `l.reflection` (lines 1752-1761 of the chapter on continuous potential theory, pin 65beea4), in the form of the
frozen statement `l_reflection`: for `r > 0`, a compact `K ⊂ {|z| ≥ r}`, a real `a` with `|a| > r` and a planar Brownian
motion `Z` from `a` with measurable values and continuous paths, `P{τ_r < τ_K} ≤ P{τ_r < τ_K̃}`. Proof (lines
1767-1769): `P{τ_r < τ_E} = 1 - h_a(E)` for `E = K, K̃` (`measure_hittingAfter_sphere_lt`), so it suffices that
`h_a(K̃) ≤ h_a(K)` (`hitProb_reflect_le`). DIFFERENCE OF FORM (E-061): the proof (lines 1767-1848) is written, as
printed, with `h_x(E)` of line 1738, which here is the law-level `hitProb r E x` (one law for each starting point,
`HittingProbability.lean`); `measure_hittingAfter_sphere_lt` identifies `P{τ_r < τ_E}` with `1 - h_a(E)` for the given
motion `Z`, and no printed step of the proof changes. The book says "Since `τ_r` is finite almost surely, we must show that
`h_a(K̃) ≤ h_a(K)`"; the identity `P{τ_r < τ_E} = 1 - h_a(E)` used here holds without it (complement of
`{τ_E ≤ τ_r}`). -/
theorem reflection {r : ℝ} (hr : 0 < r) {K : Set ℂ} (hK : IsCompact K) (hKr : ∀ z ∈ K, r ≤ ‖z‖) {a : ℝ}
    (ha : r < |a|) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ≥0 → Ω → ℂ) (hZ : IsPlanarBrownian P Z (a : ℂ)) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) :
    P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K 0 ω} ≤
      P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω <
        hittingAfter Z ((K ∩ {z | 0 < z.im}) ∪ (starRingEnd ℂ) '' (K ∩ {z | z.im ≤ 0})) 0 ω} := by
  have h1 := measure_hittingAfter_sphere_lt hZ hm hc hK.isClosed r
  have h2 := measure_hittingAfter_sphere_lt hZ hm hc (isCompact_Ktilde hK).isClosed r
  unfold Ktilde at h2
  rw [h1, h2]
  exact tsub_le_tsub_left (hitProb_reflect_le hr hK hKr ha) 1

end LaplacianGrowth.Continuum.Brownian
