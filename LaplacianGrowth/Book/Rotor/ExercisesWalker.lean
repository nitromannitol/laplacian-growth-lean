import LaplacianGrowth.Book.Statements.RotorExercisesWalker
import LaplacianGrowth.Rotor.ExercisesWalker
import LaplacianGrowth.Rotor.ExercisesWalkerSchramm

/-!
# Proofs of two exercises of `chapter-rotor-basic.tex`: the Eulerian walker and the escape-rate bound along whole walks

The mathematics is in `LaplacianGrowth/Rotor/ExercisesWalker.lean` and `LaplacianGrowth/Rotor/ExercisesWalkerSchramm.lean`,
on the routes of the solutions in `chapter-solutions.tex` (book pin `65beea4`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.eulerian-walker`: solution lines 5147-5171 of `chapter-solutions.tex`. -/
theorem x_eulerian_walker : Statement.x_eulerian_walker.{u} := fun G hs hsym hc _ ρ o =>
  ExercisesWalker.eulerian_walker G hs hsym hc ρ o

/-- `x.schramm.lower.bound.chan`: solution lines 5337-5372 of `chapter-solutions.tex`. -/
theorem x_schramm_lower_bound_chan : Statement.x_schramm_lower_bound_chan.{u} := fun G hs hsym hc o ρ =>
  ExercisesWalker.schramm_lower_bound_chan G hs hsym hc o ρ (Statement.walkRotors G o ρ) rfl (fun _ => rfl)
    (Statement.ellVisits G o ρ)
    (fun n h => by unfold Statement.ellVisits; rw [if_pos h])
    (fun n h => by unfold Statement.ellVisits; rw [if_neg h])

end LaplacianGrowth.Book
