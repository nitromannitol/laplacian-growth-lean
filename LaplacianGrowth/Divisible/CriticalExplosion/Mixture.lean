/-
The configuration equal to the independent copy on a finite set
and to the first copy outside it has the law of the first copy.
-/
import LaplacianGrowth.Divisible.CriticalExplosion.Defs

namespace LaplacianGrowth.CriticalExplosion

open LaplacianGrowth MeasureTheory

universe u

/-- `MixtureLaw`: both sides give the same mass to every box. -/
theorem mixtureLaw : MixtureLaw.{u} := by
  intro V _ ν _ S
  have hm : Measurable fun p : (V → ℝ) × (V → ℝ) => S.piecewise p.2 p.1 := by
    refine measurable_pi_lambda _ fun v => ?_
    by_cases hv : v ∈ S
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hv]
      exact (measurable_pi_apply v).comp measurable_snd
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hv]
      exact (measurable_pi_apply v).comp measurable_fst
  refine ⟨hm, ?_⟩
  unfold iidLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpre : (fun p : (V → ℝ) × (V → ℝ) => S.piecewise p.2 p.1) ⁻¹' Set.pi (↑s) t =
      (Set.pi (↑(s.filter fun i => i ∈ S)) t |> fun B =>
        (Set.pi (↑(s.filter fun i => i ∉ S)) t) ×ˢ B) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_filter, Set.mem_prod, Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · simpa only [Finset.piecewise_eq_of_notMem _ _ _ hi.2] using h i hi.1
      · simpa only [Finset.piecewise_eq_of_mem _ _ _ hi.2] using h i hi.1
    · intro h i hi
      by_cases hiS : i ∈ S
      · rw [Finset.piecewise_eq_of_mem _ _ _ hiS]
        exact h.2 i ⟨hi, hiS⟩
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hiS]
        exact h.1 i ⟨hi, hiS⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i _ => ht i, Measure.infinitePi_pi _ fun i _ => ht i, mul_comm,
    Finset.prod_filter_mul_prod_filter_not]

end LaplacianGrowth.CriticalExplosion
