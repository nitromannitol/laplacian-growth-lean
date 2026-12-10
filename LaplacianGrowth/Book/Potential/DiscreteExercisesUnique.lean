import LaplacianGrowth.Potential.ExercisesUniqueGreen
import LaplacianGrowth.Potential.ExercisesUniqueHit
import LaplacianGrowth.Potential.ExercisesUniqueTransient
import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesUnique

/-!
# `chapter-discrete-potential-theory.tex`: uniqueness of the Green function, harmonic measure in the transient case

Book exercises `x.greenunique` and `x.transient-harmonic-measure` (pin `65beea4`), proved from the library on the
routes of `chapter-solutions.tex` (`LaplacianGrowth.Potential.ExercisesUniqueGreen`,
`LaplacianGrowth.Potential.ExercisesUniqueHit`, `LaplacianGrowth.Potential.ExercisesUniqueTransient`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.greenunique` (solution lines 2601-2621): (a) `ExercisesUniqueGreen.greenunique_a`; (b) the representation
`ExercisesUniqueGreen.exists_eq_sub_sum` and the limits `ExercisesUniqueGreen.tendsto_of_eq_sub_sum` (`d ≥ 3`),
`ExercisesUniqueGreen.tendsto_sub_mul_potentialKernel` (`d = 2`); (c) `ExercisesUniqueHit.greenunique_c_three`
(`d ≥ 3`) and `ExercisesUniqueHit.greenunique_c_two` (`d = 2`). -/
theorem x_greenunique : Statement.x_greenunique := by
  refine ⟨fun d hd u => ExercisesUniqueGreen.greenunique_a hd u, fun d hd K _ u hs hu => ?_,
    fun K hK u hs hu => ?_⟩
  · obtain ⟨b, hb⟩ := ExercisesUniqueGreen.exists_eq_sub_sum (by omega) K u hs hu
    have hlim := ExercisesUniqueGreen.tendsto_of_eq_sub_sum hd K u b hb
    exact ⟨b, hb, hlim, ExercisesUniqueHit.greenunique_c_three hd K u hu b hlim⟩
  · obtain ⟨b, hb⟩ := ExercisesUniqueGreen.exists_eq_sub_sum le_rfl K u hs hu
    have hlim := ExercisesUniqueGreen.tendsto_sub_mul_potentialKernel K u b hb
    exact ⟨b, hb, hlim, fun z₀ hz₀ U hU x => ExercisesUniqueHit.greenunique_c_two K hK u hu b hlim z₀ hz₀ U hU x⟩

/-- `x.transient-harmonic-measure` (solution lines 2741-2800): (a) `ExercisesUniqueTransient.tendsto_zdHitProb_zero`;
(b) `ExercisesUniqueTransient.tendsto_conditional`. -/
theorem x_transient_harmonic_measure : Statement.x_transient_harmonic_measure :=
  fun _ hd K hK => ⟨fun x _ => ExercisesUniqueTransient.tendsto_zdHitProb_zero hd _ x,
    fun _ hx => ExercisesUniqueTransient.tendsto_conditional hd K hK hx⟩

end LaplacianGrowth.Book
