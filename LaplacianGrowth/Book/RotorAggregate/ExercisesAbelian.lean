import LaplacianGrowth.Growth.RotorAggregate.ExercisesAbelian
import LaplacianGrowth.Growth.RotorAggregate.ExercisesAbelianLineEast
import LaplacianGrowth.Book.Statements.RotorAggregateExercisesAbelian

/-!
# `chapter-rotor-router-single-source.tex`: the abelian property for rotor stacks; rotor aggregation on `ℤ`

Book statements `x.rotor-abelian` and `x.rotor-1d`, proved from the library
(`LaplacianGrowth.Growth.RotorAggregate.ExercisesAbelian`, `LaplacianGrowth.Growth.RotorAggregate.ExercisesAbelianLine*`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Stack

/-- `x.rotor-abelian` (RR 700-707, solution lines 3474-3489): the library `RotorAggregate.ExercisesAbelian.rotor_abelian`
for the configuration `n δ₀` of `n` particles at the origin, which is nonnegative with finite support. -/
theorem x_rotor_abelian : Statement.x_rotor_abelian := by
  intro d n _ _ ρ hρ
  refine RotorAggregate.ExercisesAbelian.rotor_abelian hρ (fun x => ?_)
    ((Set.finite_singleton 0).subset Pi.support_single_subset)
  rw [Pi.single_apply]
  split_ifs <;> omega

/-- `x.rotor-1d` (RR 733-742, solution lines 3515-3601): the library `rotor_line_west` (all rotors initially West,
solution lines 3516-3590) and `rotor_line_east` (all rotors initially East, by reflection through the origin, solution
lines 3591-3600). -/
theorem x_rotor_1d : Statement.x_rotor_1d :=
  ⟨fun _ hρ n hn => RotorAggregate.ExercisesAbelianLine.rotor_line_west hρ n hn,
    fun _ hρ n hn => RotorAggregate.ExercisesAbelianLine.rotor_line_east hρ n hn⟩

end LaplacianGrowth.Book
