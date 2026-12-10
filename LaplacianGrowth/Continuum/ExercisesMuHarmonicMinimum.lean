import LaplacianGrowth.Continuum.MinimumPrinciple
import Mathlib.MeasureTheory.Measure.Support

/-!
# Averages against a compactly supported probability measure: the minimum principle of Exercise `x.muminimum`

For the exercises on `μ`-harmonic functions of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter
lines 2305-2361; solutions in `chapter-solutions.tex`, lines 441-534). This file has the integral of a function with
values in `[-∞, +∞]` (`eIntegral`, the integral of the positive part minus the integral of the negative part), the
integrability of a continuous function against a finite measure carried by a compact set, and the steps of the solution
of `x.muminimum` (solution lines 441-462).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LaplacianGrowth.Continuum.MuHarmonic

/-! ### The integral of a function with values in `[-∞, +∞]` -/

section EIntegral

variable {α : Type*} [MeasurableSpace α]

/-- The integral of a function with values in `[-∞, +∞]`: the integral of the positive part minus the integral of the
negative part (both in `[0, +∞]`). The average `Avg_r^μ u(x) = ∫ u(x + r y) dμ(y)` (65beea4 chapter lines 2308-2314) of
a lower semicontinuous `u` is `eIntegral μ (fun y => u (x + r • y))`. -/
noncomputable def eIntegral (μ : Measure α) (f : α → EReal) : EReal :=
  ((∫⁻ y, (f y).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ y, (-f y).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- For an integrable real function, `eIntegral` is the Lebesgue integral. -/
theorem eIntegral_coe {μ : Measure α} {g : α → ℝ} (hg : Integrable g μ) :
    eIntegral μ (fun y => (g y : EReal)) = ((∫ y, g y ∂μ : ℝ) : EReal) := by
  have h1 : ∀ y, ((g y : ℝ) : EReal).toENNReal = ENNReal.ofReal (g y) := fun y => by
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have h2 : ∀ y, (-((g y : ℝ) : EReal)).toENNReal = ENNReal.ofReal (-g y) := fun y => by
    rw [← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have hP : ∫⁻ y, ENNReal.ofReal (g y) ∂μ ≠ ⊤ := hg.lintegral_lt_top.ne
  have hN : ∫⁻ y, ENNReal.ofReal (-g y) ∂μ ≠ ⊤ := hg.neg.lintegral_lt_top.ne
  simp only [eIntegral, h1, h2]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg, EReal.coe_sub, EReal.coe_ennreal_toReal hP,
    EReal.coe_ennreal_toReal hN]

/-- Monotonicity: if an integrable real function `g` is below `f` almost everywhere, then `∫ g ≤ ∫ f`. -/
theorem coe_integral_le_eIntegral {μ : Measure α} {g : α → ℝ} {f : α → EReal} (hg : Integrable g μ)
    (hgf : ∀ᵐ y ∂μ, (g y : EReal) ≤ f y) : ((∫ y, g y ∂μ : ℝ) : EReal) ≤ eIntegral μ f := by
  rw [← eIntegral_coe hg]
  unfold eIntegral
  refine EReal.sub_le_sub ?_ ?_
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono_ae (hgf.mono fun y hy => EReal.toENNReal_le_toENNReal hy))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono_ae (hgf.mono fun y hy => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hy)))

/-- The strict inequality of solution lines 446-449: if `f ≥ m` almost everywhere and `f ≥ c > m` on a measurable set
`V` of positive measure, then `∫ f dμ > m` (`μ` a probability measure). The integral is bounded below by that of
`m + (c - m) 1_V`. -/
theorem lt_eIntegral_of_le_on {μ : Measure α} [IsProbabilityMeasure μ] {f : α → EReal} {m c : ℝ} (hmc : m < c)
    {V : Set α} (hV : MeasurableSet V) (hμV : 0 < μ V) (hm : ∀ᵐ y ∂μ, (m : EReal) ≤ f y)
    (hc : ∀ y ∈ V, (c : EReal) ≤ f y) : (m : EReal) < eIntegral μ f := by
  have hi : Integrable (V.indicator fun _ : α => c - m) μ := (integrable_const (c - m)).indicator hV
  have hg : Integrable (fun y => m + V.indicator (fun _ : α => c - m) y) μ := (integrable_const m).add hi
  have hgf : ∀ᵐ y ∂μ, ((m + V.indicator (fun _ : α => c - m) y : ℝ) : EReal) ≤ f y := by
    filter_upwards [hm] with y hy
    by_cases hyV : y ∈ V
    · rw [Set.indicator_of_mem hyV, add_sub_cancel]
      exact hc y hyV
    · rw [Set.indicator_of_notMem hyV, add_zero]
      exact hy
  have hint : ∫ y, (m + V.indicator (fun _ : α => c - m) y) ∂μ = m + μ.real V * (c - m) := by
    rw [integral_add (integrable_const m) hi, integral_indicator hV, setIntegral_const, integral_const,
      probReal_univ, one_smul, smul_eq_mul]
  have hpos : 0 < μ.real V := ENNReal.toReal_pos hμV.ne' (measure_ne_top μ V)
  have hlt : m < ∫ y, (m + V.indicator (fun _ : α => c - m) y) ∂μ := by
    rw [hint]
    have := mul_pos hpos (sub_pos.2 hmc)
    linarith
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hlt) (coe_integral_le_eIntegral hg hgf)

end EIntegral

/-! ### Continuous functions against a measure carried by a compact set -/

/-- A continuous real function is integrable against a finite measure carried by a compact set (it is bounded
there). Used for `y ↦ u(x + r y)` and `supp μ` (65beea4 chapter lines 2305-2314). -/
theorem integrable_of_continuousOn_of_ae_mem {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K)
    (hμK : ∀ᵐ x ∂μ, x ∈ K) {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (hμK.mono fun x hx => hC x hx)

variable {d : ℕ}

/-- A continuous real function is integrable against a finite measure on `ℝ^d` with compact support. -/
theorem integrable_of_continuous {μ : Measure (EucSpace d)} [IsFiniteMeasure μ] (hK : IsCompact μ.support)
    {f : EucSpace d → ℝ} (hf : Continuous f) : Integrable f μ :=
  integrable_of_continuousOn_of_ae_mem hK Measure.support_mem_ae hf

/-! ### `x.muminimum` -/

/-- Solution line 444 ("choose `r > 0` such that `x + r supp μ ⊂ Ω`"). FILL: `supp μ` is compact, hence inside a ball
`𝔹̄(0, R)`, and `Ω` contains a ball `𝔹(x, ε)`; take `r = ε/(|R| + 1)`. -/
theorem exists_pos_smul_support_subset {μ : Measure (EucSpace d)} (hK : IsCompact μ.support)
    {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {x : EucSpace d} (hx : x ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ μ.support, x + r • y ∈ Ω := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EucSpace d)
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hR1 : 0 < |R| + 1 := by positivity
  refine ⟨ε / (|R| + 1), div_pos hε hR1, fun y hy => hεsub ?_⟩
  have hy' : ‖y‖ ≤ |R| := (mem_closedBall_zero_iff.1 (hR hy)).trans (le_abs_self R)
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_pos hε hR1).le]
  calc ε / (|R| + 1) * ‖y‖ ≤ ε / (|R| + 1) * |R| := mul_le_mul_of_nonneg_left hy' (div_pos hε hR1).le
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hR1]
      nlinarith [abs_nonneg R]

/-- Solution lines 445-453: let `u` be lower semicontinuous in the open set `Ω`, `u ≥ m` in `Ω`, `u(x) = m`,
`x + r supp μ ⊂ Ω` and `Avg_r^μ u(x) ≤ u(x)`. Since `u ≥ m`, the mean value inequality at `x` is an equality,
`Avg_r^μ u(x) = m` (lines 445-446; `≥ m` by `coe_integral_le_eIntegral` with the constant `m`). Then `u = m` on
`x + r supp μ`: if `u(x + r y₀) > m` for some `y₀ ∈ supp μ`, then by lower semicontinuity the integrand exceeds a real
`c > m` on a neighbourhood of `y₀`, which has positive `μ`-measure, and the average exceeds `m`
(`lt_eIntegral_of_le_on`), a contradiction with the equality (lines 446-449). -/
theorem eq_on_smul_support {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] {Ω : Set (EucSpace d)}
    (hΩ : IsOpen Ω) {u : EucSpace d → EReal} (hlsc : LowerSemicontinuousOn u Ω) {x : EucSpace d} {m : ℝ}
    (hxm : u x = m) (hmin : ∀ z ∈ Ω, (m : EReal) ≤ u z) {r : ℝ} (hsub : ∀ y ∈ μ.support, x + r • y ∈ Ω)
    (hmv : eIntegral μ (fun y => u (x + r • y)) ≤ u x) : ∀ y ∈ μ.support, u (x + r • y) = m := by
  have hae : ∀ᵐ y ∂μ, (m : EReal) ≤ u (x + r • y) := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy using hmin _ (hsub y hy)
  -- lines 445-446: the mean value inequality at `x` is an equality
  have havg : eIntegral μ (fun y => u (x + r • y)) = m := by
    refine le_antisymm (hmv.trans_eq hxm) ?_
    have hlow := coe_integral_le_eIntegral (integrable_const m) hae
    rwa [integral_const, probReal_univ, one_smul] at hlow
  -- lines 446-449: a point of `x + r supp μ` where `u > m` contradicts the equality
  intro y₀ hy₀
  by_contra hne
  have hlt : (m : EReal) < u (x + r • y₀) := lt_of_le_of_ne (hmin _ (hsub y₀ hy₀)) (Ne.symm hne)
  obtain ⟨c, hmc, hcy⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hcont : Continuous (fun y : EucSpace d => x + r • y) := by fun_prop
  have hev : ∀ᶠ z in 𝓝 (x + r • y₀), (c : EReal) < u z := by
    have := hlsc _ (hsub y₀ hy₀) _ hcy
    rwa [hΩ.nhdsWithin_eq (hsub y₀ hy₀)] at this
  have hev' : ∀ᶠ y in 𝓝 y₀, (c : EReal) < u (x + r • y) := hcont.continuousAt.eventually hev
  obtain ⟨V, hVsub, hVopen, hyV⟩ := _root_.mem_nhds_iff.1 hev'
  have hpos : 0 < μ V := (Measure.mem_support_iff_forall y₀).1 hy₀ V (hVopen.mem_nhds hyV)
  have hkey := lt_eIntegral_of_le_on (EReal.coe_lt_coe_iff.1 hmc) hVopen.measurableSet hpos hae
    fun y hy => le_of_lt (hVsub hy)
  exact (ne_of_lt hkey) havg.symm

/-- Solution lines 455-456: since `supp μ` contains a neighbourhood of `0`, the set `{u = m}` is open in `Ω`, `m` being
the minimum of `u` (`eq_on_smul_support` at each of its points `z`, with the radius `r` of
`exists_pos_smul_support_subset`: the set contains `z + r 𝔹(0, ρ) = 𝔹(z, r ρ)`). -/
theorem isOpen_setOf_eq_min {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] (hK : IsCompact μ.support)
    (h0 : μ.support ∈ 𝓝 (0 : EucSpace d)) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hlsc : LowerSemicontinuousOn u Ω)
    (hmv : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y ∈ μ.support, x + r • y ∈ Ω) →
      eIntegral μ (fun y => u (x + r • y)) ≤ u x)
    {m : ℝ} (hmin : ∀ z ∈ Ω, (m : EReal) ≤ u z) : IsOpen {z | z ∈ Ω ∧ u z = m} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hzΩ, hzm⟩
  obtain ⟨r, hr, hsub⟩ := exists_pos_smul_support_subset hK hΩ hzΩ
  have heq := eq_on_smul_support hΩ hlsc hzm hmin hsub (hmv z hzΩ r hr hsub)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 h0
  refine Filter.mem_of_superset (ball_mem_nhds z (mul_pos hr hρ)) fun w hw => ?_
  have hy : r⁻¹ • (w - z) ∈ μ.support := hρsub (by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]
    rwa [mem_ball, dist_eq_norm] at hw)
  have hw' : z + r • r⁻¹ • (w - z) = w := by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have h1 := hsub _ hy
  have h2 := heq _ hy
  rw [hw'] at h1 h2
  exact ⟨h1, h2⟩

/-- Solution lines 456-458: the set `{u = m}` is open in `Ω` (`isOpen_setOf_eq_min`) and closed there by lower
semicontinuity (its complement `{u > m}` is open, `l.openhalfline`), so it contains the connected component `Y` of `Ω`
containing a minimum point `x ∈ Ω` (the minimum `m = u(x)` being finite). -/
theorem eq_min_on_component {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] (hK : IsCompact μ.support)
    (h0 : μ.support ∈ 𝓝 (0 : EucSpace d)) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hbot : ∀ x ∈ Ω, u x ≠ ⊥) (hlsc : LowerSemicontinuousOn u Ω)
    (hmv : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y ∈ μ.support, x + r • y ∈ Ω) →
      eIntegral μ (fun y => u (x + r • y)) ≤ u x)
    {x : EucSpace d} (hxΩ : x ∈ Ω) (htop : u x ≠ ⊤) (hxmin : ∀ z ∈ Ω, u x ≤ u z) :
    ∀ a ∈ connectedComponentIn Ω x, u a = u x := by
  have hYsub : connectedComponentIn Ω x ⊆ Ω := connectedComponentIn_subset Ω x
  have hm : u x = ((u x).toReal : EReal) := (EReal.coe_toReal htop (hbot x hxΩ)).symm
  have hmin : ∀ z ∈ Ω, (((u x).toReal : ℝ) : EReal) ≤ u z := fun z hz => by
    rw [← hm]
    exact hxmin z hz
  have hA : IsOpen {z | z ∈ Ω ∧ (((u x).toReal : ℝ) : EReal) < u z} :=
    (Continuum.LscExercises.openhalfline hΩ).1 hlsc _
  have hB : IsOpen {z | z ∈ Ω ∧ u z = (((u x).toReal : ℝ) : EReal)} := isOpen_setOf_eq_min hK h0 hΩ hlsc hmv hmin
  have hsub : connectedComponentIn Ω x ⊆
      {z | z ∈ Ω ∧ u z = (((u x).toReal : ℝ) : EReal)} ∪ {z | z ∈ Ω ∧ (((u x).toReal : ℝ) : EReal) < u z} := by
    intro y hy
    rcases (hmin y (hYsub hy)).lt_or_eq with h | h
    · exact Or.inr ⟨hYsub hy, h⟩
    · exact Or.inl ⟨hYsub hy, h.symm⟩
  have hdisj : Disjoint {z | z ∈ Ω ∧ u z = (((u x).toReal : ℝ) : EReal)}
      {z | z ∈ Ω ∧ (((u x).toReal : ℝ) : EReal) < u z} :=
    Set.disjoint_left.2 fun z hz1 hz2 => (ne_of_lt hz2.2) hz1.2.symm
  have hall := isPreconnected_connectedComponentIn.subset_left_of_subset_union hB hA hdisj hsub
    ⟨x, mem_connectedComponentIn hxΩ, hxΩ, hm⟩
  intro a ha
  rw [(hall ha).2, ← hm]

/-- `x.muminimum` (65beea4 chapter line 2326; solution lines 441-462): let `μ` be a probability measure on `ℝ^d`
(`d ≥ 1`) with compact support containing a neighbourhood of `0`, `Ω` a bounded open set, and `u` lower semicontinuous
on `Ω̄`, with `u ≠ -∞` in `Ω` and `Avg_r^μ u(x) ≤ u(x)` whenever `x ∈ Ω` and `x + r supp μ ⊂ Ω`. If `Ω̄` is nonempty,
the minimum of `u` over `Ω̄` is attained at a point of `∂Ω`.

The solution: the minimum `m` over the compact `Ω̄` is attained at some `x` (FILL: attainment, lower semicontinuity on a
compact set). If `m = +∞` there is nothing to prove: every point of `∂Ω` is a minimum point (FILL: `∂Ω ≠ ∅`, as `Ω` is
nonempty and bounded, hence not all of `ℝ^d`). If `x ∈ ∂Ω` there is nothing to prove. Otherwise `x ∈ Ω`, `u = m` on the
component `Y` of `Ω` containing `x` (`eq_min_on_component`), `∂Y ⊂ ∂Ω` (`l.boundaryofcomponent`), and `u = m` on `∂Y`
by lower semicontinuity. FILL: `∂Y ≠ ∅` (`Y` is nonempty and bounded). -/
theorem muMinimum (hd : 1 ≤ d) {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] (hK : IsCompact μ.support)
    (h0 : μ.support ∈ 𝓝 (0 : EucSpace d)) {Ω : Set (EucSpace d)} (hbdd : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    {u : EucSpace d → EReal} (hbot : ∀ x ∈ Ω, u x ≠ ⊥)
    (hmv : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y ∈ μ.support, x + r • y ∈ Ω) →
      eIntegral μ (fun y => u (x + r • y)) ≤ u x)
    (hlsc : LowerSemicontinuousOn u (closure Ω)) (hne : (closure Ω).Nonempty) :
    ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω, u y ≤ u x := by
  obtain ⟨x, hxcl, hxmin⟩ := hlsc.exists_isMinOn hne hbdd.isCompact_closure
  -- the case `m = +∞`: every point of `∂Ω` is a minimum point
  by_cases htop : u x = ⊤
  · have hΩne : Ω.Nonempty := closure_nonempty_iff.1 hne
    have hΩuniv : Ω ≠ univ := fun h => not_isBounded_univ hd (h ▸ hbdd)
    obtain ⟨p, hp⟩ := nonempty_frontier_iff.2 ⟨hΩne, hΩuniv⟩
    refine ⟨p, hp, fun y hy => ?_⟩
    have hy : u x ≤ u y := hxmin hy
    rw [htop, top_le_iff] at hy
    rw [hy]
    exact le_top
  by_cases hxfr : x ∈ frontier Ω
  · exact ⟨x, hxfr, fun y hy => hxmin hy⟩
  have hxΩ : x ∈ Ω := by
    have : x ∈ closure Ω \ frontier Ω := ⟨hxcl, hxfr⟩
    rwa [closure_sdiff_frontier, hΩ.interior_eq] at this
  have hXsub : connectedComponentIn Ω x ⊆ Ω := connectedComponentIn_subset Ω x
  have hconst : ∀ a ∈ connectedComponentIn Ω x, u a = u x :=
    eq_min_on_component hK h0 hΩ hbot (hlsc.mono subset_closure) hmv hxΩ htop fun z hz => hxmin (subset_closure hz)
  -- `u = m` on the closure of the component by lower semicontinuity
  have hclconst : ∀ p ∈ closure (connectedComponentIn Ω x), u p = u x := by
    intro p hp
    have hpcl : p ∈ closure Ω := closure_mono hXsub hp
    refine le_antisymm ?_ (hxmin hpcl)
    by_contra hlt
    push Not at hlt
    have h1 : ∀ᶠ z in 𝓝[closure Ω] p, u x < u z := hlsc p hpcl _ hlt
    have h2 : ∀ᶠ z in 𝓝[connectedComponentIn Ω x] p, u x < u z :=
      nhdsWithin_mono p (hXsub.trans subset_closure) h1
    haveI := mem_closure_iff_nhdsWithin_neBot.1 hp
    obtain ⟨z, hz1, hz2⟩ := (h2.and self_mem_nhdsWithin).exists
    rw [hconst z hz2] at hz1
    exact lt_irrefl _ hz1
  have hXne : connectedComponentIn Ω x ≠ univ := fun hX =>
    not_isBounded_univ hd (hX ▸ hbdd.subset hXsub)
  obtain ⟨p, hp⟩ := nonempty_frontier_iff.2 ⟨⟨x, mem_connectedComponentIn hxΩ⟩, hXne⟩
  refine ⟨p, frontier_connectedComponentIn_subset hΩ x hp, fun y hy => ?_⟩
  rw [hclconst p (frontier_subset_closure hp)]
  exact hxmin hy


/-! ### Sanity lemmas of the notions `muAvg`, `eMuAvg`, `IsMuSuperharmonicOn`, `IsMuHarmonicOn`

The notions of `Book/Statements/ContinuousPotentialExercisesMuHarmonic.lean`, unfolded: `muAvg μ u x r` is
`∫ y, u (x + r • y) ∂μ` and `eMuAvg μ u x r` is `eIntegral μ (fun y => u (x + r • y))`. The Book file
`Book/Potential/ContinuousExercisesMuHarmonic.lean` restates them for the named notions. -/

/-- Sanity (`muAvg`, `IsMuHarmonicOn`): a constant is `μ`-harmonic on every set, for a probability measure `μ`. -/
theorem isMuHarmonicOn_const (μ : Measure (EucSpace d)) [IsProbabilityMeasure μ] (Ω : Set (EucSpace d)) (c : ℝ) :
    ContinuousOn (fun _ : EucSpace d => c) Ω ∧ ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y ∈ μ.support, x + r • y ∈ Ω) →
      ∫ y, (fun _ : EucSpace d => c) (x + r • y) ∂μ = (fun _ : EucSpace d => c) x :=
  ⟨continuousOn_const, fun x _ r _ _ => by simp⟩

/-- Sanity (`eMuAvg`): for a real function `u` with `y ↦ u(x + r y)` integrable, the average `eMuAvg` of `u` is the
average `muAvg`. -/
theorem eMuAvg_coe (μ : Measure (EucSpace d)) (u : EucSpace d → ℝ) (x : EucSpace d) (r : ℝ)
    (hint : Integrable (fun y => u (x + r • y)) μ) :
    eIntegral μ (fun y => (fun y => (u y : EReal)) (x + r • y)) = ((∫ y, u (x + r • y) ∂μ : ℝ) : EReal) :=
  eIntegral_coe hint

/-- Sanity (`IsMuSuperharmonicOn`): a real constant is `μ`-superharmonic on every set, for a probability measure
`μ`. -/
theorem isMuSuperharmonicOn_const (μ : Measure (EucSpace d)) [IsProbabilityMeasure μ] (Ω : Set (EucSpace d))
    (c : ℝ) :
    (∀ x ∈ Ω, (fun _ : EucSpace d => (c : EReal)) x ≠ ⊥) ∧ LowerSemicontinuousOn (fun _ : EucSpace d => (c : EReal)) Ω ∧
      ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y ∈ μ.support, x + r • y ∈ Ω) →
        eIntegral μ (fun y => (fun _ : EucSpace d => (c : EReal)) (x + r • y)) ≤ (fun _ : EucSpace d => (c : EReal)) x := by
  refine ⟨fun _ _ => EReal.coe_ne_bot _, lowerSemicontinuousOn_const, fun x _ r _ _ => ?_⟩
  have h := eMuAvg_coe μ (fun _ => c) x r (integrable_const c)
  have h2 : (∫ y, (fun _ : EucSpace d => c) (x + r • y) ∂μ) = c := by simp
  rw [h2] at h
  exact h.le

/-- Sanity (`IsMuHarmonicOn`): a function `μ`-harmonic on `ℝ^d` is `μ`-harmonic on every set. -/
theorem isMuHarmonicOn_of_univ {μ : Measure (EucSpace d)} {u : EucSpace d → ℝ}
    (h : ContinuousOn u Set.univ ∧ ∀ x ∈ (Set.univ : Set (EucSpace d)), ∀ r : ℝ, 0 < r →
      (∀ y ∈ μ.support, x + r • y ∈ (Set.univ : Set (EucSpace d))) → ∫ y, u (x + r • y) ∂μ = u x)
    (Ω : Set (EucSpace d)) :
    ContinuousOn u Ω ∧ ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y ∈ μ.support, x + r • y ∈ Ω) → ∫ y, u (x + r • y) ∂μ = u x :=
  ⟨h.1.mono (Set.subset_univ Ω), fun x _ r hr _ => h.2 x (Set.mem_univ x) r hr fun _ _ => Set.mem_univ _⟩

end LaplacianGrowth.Continuum.MuHarmonic
