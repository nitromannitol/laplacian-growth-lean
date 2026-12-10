import LaplacianGrowth.Book.Statements.SandpileExercisesToppling
import LaplacianGrowth.Sandpile.ExercisesTopplingParallel
import LaplacianGrowth.Sandpile.ExercisesTopplingCycleUnique

/-!
# Proofs: exercises of `chapter-sandpile.tex` on parallel toppling and on the reflection process on a cycle

Book pin `65beea4`. The statements are in `LaplacianGrowth.Book.Statements.SandpileExercisesToppling`; the proofs follow
the solutions in `chapter-solutions.tex`: `x.parallel-dominates` at lines 4237-4250 (library file
`Sandpile/ExercisesTopplingParallel.lean`) and `x.pentagon.problem` at lines 3935-3965 (library files
`Sandpile/ExercisesTopplingCycleSums.lean`, `ExercisesTopplingCyclePairs.lean`, `ExercisesTopplingCycleUnique.lean`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph CycleReflection

/-- `x.parallel-dominates` (solution: `chapter-solutions.tex`, lines 4237-4250): induction on the length of the legal
sequence (`Digraph.ParallelDominates.exists_count_le`); a vertex toppled by the sequence is toppled by parallel toppling
(`Digraph.ParallelDominates.exists_pos_of_mem`). -/
theorem x_parallel_dominates : Statement.x_parallel_dominates.{u} :=
  fun G hLF σ l hl =>
    ⟨ParallelDominates.exists_count_le G hLF σ l hl, fun v hv => ParallelDominates.exists_pos_of_mem G hLF σ l hl v hv⟩

/-- `x.pentagon.problem`: `CycleReflection.x_pentagon_problem`
(`LaplacianGrowth/Sandpile/ExercisesTopplingCycleUnique.lean`). -/
theorem x_pentagon_problem : Statement.x_pentagon_problem :=
  CycleReflection.x_pentagon_problem

end LaplacianGrowth.Book
