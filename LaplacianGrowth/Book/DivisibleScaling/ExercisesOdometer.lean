import LaplacianGrowth.Book.Statements.DivisibleScalingExercisesOdometer
import LaplacianGrowth.Growth.DivisibleScaling.ExercisesOdometerLeast

/-!
# Three exercises of `chapter-divisible-zd-scaling.tex` on explicit odometers

Proofs of `x.interval-odometer`, `x.discreteminimumprinciple` and `x.sampled-continuum-odometer`, from the library
file `LaplacianGrowth/Growth/DivisibleScaling/ExercisesOdometerLeast.lean`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.interval-odometer` (65beea4 line 648). -/
theorem x_interval_odometer : Statement.x_interval_odometer :=
  fun n hn v hv x => ExercisesOdometer.interval_odometer n hn v hv x

/-- `x.discreteminimumprinciple` (65beea4 line 669). -/
theorem x_discreteminimumprinciple : Statement.x_discreteminimumprinciple := by
  intro d hd σ hσ _ v hv
  have h := ExercisesOdometer.zd_odometer_conditions d hd σ hσ v hv
  refine ⟨h, fun u hu hu0 hu2 hu3 => ?_⟩
  obtain ⟨-, hsupp, h0, h2, h3⟩ := h
  exact ExercisesOdometer.zd_eq_of_conditions d hd σ u _ hu hu0 hu2 hu3 hsupp h0 h2 h3

/-- `x.sampled-continuum-odometer` (65beea4 line 690). -/
theorem x_sampled_continuum_odometer : Statement.x_sampled_continuum_odometer :=
  ⟨fun n hn v hv x => ExercisesOdometer.sampled_odometer n hn v hv x,
    fun n hn a ha ha2 => ExercisesOdometer.sampled_not_odometer n hn a ha ha2⟩

end LaplacianGrowth.Book
