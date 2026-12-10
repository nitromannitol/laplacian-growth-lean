import LaplacianGrowth.Divisible.ExercisesWalkStopping
import LaplacianGrowth.Divisible.ExercisesWalkDipoleB
import LaplacianGrowth.Book.Statements.DivisibleSandpileExercisesWalk

/-!
# Exercises on simple random walk of `chapter-divisible-sandpile.tex` (book pin `65beea4`)

Book proofs of the statements of `Book/Statements/DivisibleSandpileExercisesWalk.lean`, from the library files
`LaplacianGrowth/Divisible/ExercisesWalk*.lean`.
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.rwrep-optimalstopping` (solution `chapter-solutions.tex` lines 4883-4912): `optStopTime_optimal`. -/
theorem x_rwrep_optimalstopping : Statement.x_rwrep_optimalstopping.{u} := by
  intro V _ G _ _ hc hnt σ x n Tstar
  haveI := hnt
  exact G.optStopTime_optimal hc σ x n

/-- `x.dipole-function-bounded` (solution `chapter-solutions.tex` lines 4943-4974): `Dipole.dipole_main`. -/
theorem x_dipole_function_bounded : Statement.x_dipole_function_bounded.{u} := by
  intro V _ G hs hsym hc hnt hrec y z hyz f
  haveI := hnt
  haveI := countable_of_isStronglyConnected G hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  exact Dipole.dipole_main G hs hsym hc hrec y z hyz

end LaplacianGrowth.Book
