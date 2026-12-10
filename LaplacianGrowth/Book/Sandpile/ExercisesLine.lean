import LaplacianGrowth.Sandpile.ExercisesLine
import LaplacianGrowth.Sandpile.ExercisesLineRobust
import LaplacianGrowth.Book.Statements.SandpileExercisesLine

/-!
# `chapter-sandpile.tex`: the exercises on toppling on `ℤ` and on the robust zero-one backgrounds on `ℤ`

Book statements `x.one-d-topple` and `x.sandpile.robust`, proved from the library (`LaplacianGrowth.Sandpile.ExercisesLine`,
`LaplacianGrowth.Sandpile.ExercisesLineRobust`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.one-d-topple` (lines 2502-2519, solution lines 4190-4207): (a) the library `ExercisesLine.exists_toppling`
(`g(x) = ∑_{y=p}^q (x-y)^+ f(y)`), (b) the library `ExercisesLine.toppling_nonneg` (the first differences of `g`). -/
theorem x_one_d_topple : Statement.x_one_d_topple := by
  intro p q _ f hsupp h0 h1
  exact ⟨ExercisesLine.exists_toppling p q f hsupp h0 h1,
    fun hno g hlap hg x => ExercisesLine.toppling_nonneg p q f g hlap hg hno x⟩

/-- `x.sandpile.robust` (lines 2521-2532, solution lines 4209-4235): (a) the library `ExercisesLine.stabilizesTo_interval`,
(b) the library `ExercisesLine.isRobust_iff`. -/
theorem x_sandpile_robust : Statement.x_sandpile_robust :=
  ⟨fun x y v _ hxv hvy => ExercisesLine.stabilizesTo_interval x y v hxv hvy,
    fun σ h01 => ExercisesLine.isRobust_iff σ h01⟩

end LaplacianGrowth.Book
