import LaplacianGrowth.Book.Statements.DivisibleSandpileExercisesTransience
import LaplacianGrowth.Divisible.ExercisesTransienceKilled

/-!
# Two exercises of `chapter-divisible-sandpile.tex` on stabilization and transience

Proofs of `x.green.stabilize` and `x.greennest`, from the library files
`LaplacianGrowth/Divisible/ExercisesTransience.lean` and `ExercisesTransienceKilled.lean`.
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.green.stabilize` (65beea4 line 1691). -/
theorem x_green_stabilize : Statement.x_green_stabilize.{u} := by
  intro V _ G hs hsym hc hnt _ σ h1 hfin hne o
  haveI := hnt
  exact ExercisesTransience.divStabilizes_iff_transient G hs hsym hc σ h1 hfin hne o

/-- `x.greennest` (65beea4 line 1721). -/
theorem x_greennest : Statement.x_greennest.{u} := by
  intro V _ G hs hsym hc hnt hinf o β hβ hσ
  haveI := hnt
  haveI := hinf
  exact ExercisesTransience.not_isRecurrentAt_of_divStabilizes_killedGreen G hs hsym hc o β hβ hσ

end LaplacianGrowth.Book
