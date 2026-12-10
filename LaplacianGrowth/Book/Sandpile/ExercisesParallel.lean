import LaplacianGrowth.Sandpile.ExercisesParallel
import LaplacianGrowth.Sandpile.ExercisesParallelExplosive
import LaplacianGrowth.Book.Statements.SandpileExercisesParallel

/-!
# `chapter-sandpile.tex`: the exercises on parallel toppling on `ℤ^d`

Book statements `x.monotonicity.hyperplane` and `x.explosive-background`, proved from the library
(`LaplacianGrowth.Sandpile.ExercisesParallel`, `LaplacianGrowth.Sandpile.ExercisesParallelExplosive`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.monotonicity.hyperplane` (lines 2544-2554, solution lines 4252-4272): the half-space `x · 𝐞_i ≥ 1/2` is
`x_i ≥ 1` (`ExercisesParallel.halfSpace_eq`), and the library `ExercisesParallel.halfspace_decreasing` carries the
solution (symmetry by `l.symmetry_lemma`, induction on `t`, comparison of the neighbour sums). -/
theorem x_monotonicity_hyperplane : Statement.x_monotonicity_hyperplane := by
  intro d hd i σ₀ hrefl hdec t
  rw [ExercisesParallel.halfSpace_eq] at hdec ⊢
  exact ExercisesParallel.halfspace_decreasing hd i σ₀ (by rw [ExercisesParallel.halfFlip_eq]; exact hrefl) hdec t

/-- `x.explosive-background` (lines 2582-2590, solution lines 4365-4395): every site topples infinitely often (the
library `ExercisesParallel.explosive_topples_inf_often`: a self-avoiding path, `l.parallel-dominates` (a),
`l.lemma:toppling-inf-often-criteria` (b)), and the sandpile does not stabilize (the library
`ExercisesParallel.explosive_not_stabilizes`: the least action principle `l.lemma:lap`). -/
theorem x_explosive_background : Statement.x_explosive_background :=
  ⟨fun x k => ExercisesParallel.explosive_topples_inf_often x k, ExercisesParallel.explosive_not_stabilizes⟩

end LaplacianGrowth.Book
