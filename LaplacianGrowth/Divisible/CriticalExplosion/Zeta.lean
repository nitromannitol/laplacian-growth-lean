/-
The masses `1 + (σ - τ)_+` are i.i.d., and their mean is above `1`.
-/
import LaplacianGrowth.Divisible.CriticalExplosion.Defs

namespace LaplacianGrowth.CriticalExplosion

open LaplacianGrowth MeasureTheory

universe u

/-- The one-site map `(a, b) ↦ 1 + (a - b)_+`. -/
theorem measurable_zetaSite : Measurable fun q : ℝ × ℝ => 1 + max (q.1 - q.2) 0 :=
  measurable_const.add ((measurable_fst.sub measurable_snd).max measurable_const)

/-- Coordinatewise application of the one-site map to two independent i.i.d. configurations. -/
theorem measurePreserving_zeta {V : Type u} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure (zetaLaw ν)] :
    MeasurePreserving (fun p : (V → ℝ) × (V → ℝ) => fun v => 1 + max (p.1 v - p.2 v) 0)
      ((iidLaw V ν).prod (iidLaw V ν)) (iidLaw V (zetaLaw ν)) := by
  have hm : Measurable fun p : (V → ℝ) × (V → ℝ) => fun v => 1 + max (p.1 v - p.2 v) 0 :=
    measurable_pi_lambda _ fun v => measurable_const.add
      ((((measurable_pi_apply v).comp measurable_fst).sub
        ((measurable_pi_apply v).comp measurable_snd)).max measurable_const)
  refine ⟨hm, ?_⟩
  unfold iidLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hres : MeasurePreserving (s.restrict (π := fun _ : V => ℝ)) (Measure.infinitePi fun _ : V => ν)
      (Measure.pi fun _ : s => ν) :=
    ⟨Finset.measurable_restrict s, Measure.infinitePi_map_restrict _⟩
  have hsplit := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ s (fun _ => ν) (fun _ => ν)).symm
  have hboth := hsplit.comp (hres.prod hres)
  have hbox : MeasurableSet (Set.univ.pi fun i : s => (fun q : ℝ × ℝ => 1 + max (q.1 - q.2) 0) ⁻¹' t i) :=
    MeasurableSet.univ_pi fun i => measurable_zetaSite (ht i)
  have hpre : (fun p : (V → ℝ) × (V → ℝ) => fun v => 1 + max (p.1 v - p.2 v) 0) ⁻¹' Set.pi (↑s) t =
      ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ s).symm ∘ Prod.map s.restrict s.restrict) ⁻¹'
        (Set.univ.pi fun i : s => (fun q : ℝ × ℝ => 1 + max (q.1 - q.2) 0) ⁻¹' t i) := by
    ext p
    constructor
    · intro h i _
      exact h i.1 i.2
    · intro h i hi
      exact h ⟨i, hi⟩ (Set.mem_univ _)
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre,
    hboth.measure_preimage hbox.nullMeasurableSet, Measure.pi_pi,
    ← Finset.prod_coe_sort s fun i => zetaLaw ν (t i)]
  exact Finset.prod_congr rfl fun i _ => (Measure.map_apply measurable_zetaSite (ht i)).symm

/-- Under the hypotheses of the theorem the one-site law of `1 + (a - b)_+` is integrable with mean above `1`. -/
theorem zetaLaw_mean (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : CriticalLaw ν) :
    Integrable (fun s : ℝ => s) (zetaLaw ν) ∧ 1 < ∫ s, s ∂(zetaLaw ν) := by
  obtain ⟨hint, -, hnc⟩ := hν
  have hpos : Integrable (fun q : ℝ × ℝ => max (q.1 - q.2) 0) (ν.prod ν) :=
    ((hint.comp_fst ν).sub (hint.comp_snd ν)).pos_part
  have hsum : Integrable (fun q : ℝ × ℝ => 1 + max (q.1 - q.2) 0) (ν.prod ν) :=
    (integrable_const 1).add hpos
  refine ⟨(integrable_map_measure aestronglyMeasurable_id measurable_zetaSite.aemeasurable).2 hsum, ?_⟩
  have hmean : ∫ s, s ∂(zetaLaw ν) = 1 + ∫ q : ℝ × ℝ, max (q.1 - q.2) 0 ∂(ν.prod ν) := by
    unfold zetaLaw
    rw [integral_map (f := fun s : ℝ => s) measurable_zetaSite.aemeasurable aestronglyMeasurable_id,
      integral_add (integrable_const 1) hpos]
    simp
  have h0 : 0 ≤ ∫ q : ℝ × ℝ, max (q.1 - q.2) 0 ∂(ν.prod ν) := integral_nonneg fun q => le_max_right _ _
  have hne : ∫ q : ℝ × ℝ, max (q.1 - q.2) 0 ∂(ν.prod ν) ≠ 0 := by
    intro hzero
    have hae := (integral_eq_zero_iff_of_nonneg (fun q : ℝ × ℝ => le_max_right _ _) hpos).1 hzero
    have hle : ∀ᵐ q ∂(ν.prod ν), q.1 ≤ q.2 := by
      filter_upwards [hae] with q hq
      have : q.1 - q.2 ≤ 0 := (le_max_left _ _).trans_eq hq
      linarith
    have hge : ∀ᵐ q ∂(ν.prod ν), q.2 ≤ q.1 :=
      (Measure.measurePreserving_swap (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hle
    have heq : ∀ᵐ q ∂(ν.prod ν), q.2 = q.1 := by
      filter_upwards [hle, hge] with q h1 h2
      exact le_antisymm h2 h1
    obtain ⟨c, hc⟩ := (Measure.ae_ae_of_ae_prod heq).exists
    exact hnc ⟨c, hc⟩
  rw [hmean]
  linarith [lt_of_le_of_ne h0 hne.symm]

/-- `ZetaLawAndMean`. -/
theorem zetaLawAndMean : ZetaLawAndMean.{u} := by
  intro V ν _
  refine ⟨Measure.isProbabilityMeasure_map measurable_zetaSite.aemeasurable, ?_⟩
  intro _
  exact ⟨measurePreserving_zeta ν, zetaLaw_mean ν⟩

end LaplacianGrowth.CriticalExplosion
