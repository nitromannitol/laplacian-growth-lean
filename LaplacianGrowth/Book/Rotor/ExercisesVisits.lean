import LaplacianGrowth.Rotor.ExercisesVisits
import LaplacianGrowth.Book.Statements.RotorExercisesVisits

/-!
# `chapter-rotor-basic.tex`: visits of rotor walks against simple random walk (exercise `x.swee.hong.lemma35`)

Book proof from the library (`LaplacianGrowth.Rotor.ExercisesVisits*`), following the solution in
`chapter-solutions.tex` (pin 65beea4), lines 5037-5099.
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph ExercisesVisits

/-- `x.swee.hong.lemma35`: solution lines 5037-5099; the library `ExercisesVisits.swee_hong_lemma35`
(`Statement.expVisitsBeforeHit` is the integral of its statement by definition). -/
theorem x_swee_hong_lemma35 : Statement.x_swee_hong_lemma35.{u} :=
  fun G => swee_hong_lemma35 G

end LaplacianGrowth.Book
