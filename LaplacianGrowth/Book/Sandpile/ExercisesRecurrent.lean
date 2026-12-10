import LaplacianGrowth.Sandpile.ExercisesRecurrentDivergence
import LaplacianGrowth.Sandpile.ExercisesRecurrentAbsorption
import LaplacianGrowth.Sandpile.ExercisesRecurrentInverse
import LaplacianGrowth.Book.Statements.SandpileExercisesRecurrent

/-!
# `chapter-sandpile.tex`: exercises on the discrete divergence identity and on recurrent sandpiles

Book statements `x.discrete-divergence`, `x.recurrent-absorption` and `x.recurrentsandpile`, proved from the library
(`LaplacianGrowth.Sandpile.ExercisesRecurrentDivergence`, `LaplacianGrowth.Sandpile.ExercisesRecurrentAbsorption`,
`LaplacianGrowth.Sandpile.ExercisesRecurrentInverse`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.discrete-divergence`. -/
theorem x_discrete_divergence : Statement.x_discrete_divergence.{u} :=
  fun H _ _ σ₀ l U => ExercisesRecurrent.discrete_divergence H σ₀ l U

/-- `x.recurrent-absorption`. -/
theorem x_recurrent_absorption : Statement.x_recurrent_absorption.{u} := by
  intro V _ _ G s hs δ
  exact ⟨G.exists_stabilizesTo_of_finite hs δ, fun δ' hδ =>
    ⟨fun v => ExercisesRecurrent.one_le_deg_sub_of_stabilizesTo G hδ v,
      fun σ hσ => ExercisesRecurrent.stabilizesTo_add_deg_sub_of_isRecurrent G hs hδ hσ⟩⟩

/-- `x.recurrentsandpile`. -/
theorem x_recurrentsandpile : Statement.x_recurrentsandpile.{u} :=
  fun G _ hs _ hI hI0 σ hσ ξ hξ =>
    ⟨G.exists_stabilizesTo_of_finite hs ξ, fun ξ' hξ' =>
      ⟨G.exists_stabilizesTo_of_finite hs (ξ - ξ' - σ), fun _ hτ =>
        ExercisesRecurrent.isRecurrent_and_stabilizesTo_add G hs hI hI0 hσ hξ hξ' hτ⟩⟩

end LaplacianGrowth.Book
