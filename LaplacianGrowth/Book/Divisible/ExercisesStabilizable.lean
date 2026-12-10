import LaplacianGrowth.Divisible.ExercisesStabilizableFinite
import LaplacianGrowth.Divisible.ExercisesStabilizableThreshold
import LaplacianGrowth.Divisible.ExercisesStabilizableConstantTwo
import LaplacianGrowth.Divisible.ExercisesStabilizableTree
import LaplacianGrowth.Book.Statements.DivisibleSandpileExercisesStabilizable

/-!
# `chapter-divisible-sandpile.tex`: three applications of the least action principle

The exercises `x.finite-stabilizable`, `x.divsandwithcapacity` and `x.2explodes`, proved from the library
(`LaplacianGrowth.Divisible.ExercisesStabilizable*`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.finite-stabilizable` (65beea4 chapter line 1545; solution lines 4496-4522; `divStabilizes_iff_sum_le_card`). -/
theorem x_finite_stabilizable : Statement.x_finite_stabilizable.{u} := by
  intro V _ _ G hsimple hsymm hc _ σ
  exact G.divStabilizes_iff_sum_le_card hsimple hsymm hc σ

/-- `x.divsandwithcapacity` (65beea4 chapter line 1560; solution lines 4524-4537; `thresholdStabilizes_iff`). -/
theorem x_divsandwithcapacity : Statement.x_divsandwithcapacity.{u} := by
  intro V _ G _ _ _ _ σ θ
  exact G.thresholdStabilizes_iff θ σ

/-- `x.2explodes` (65beea4 chapter line 1600; solution lines 4601-4639): (a) bounded degree
(`not_divStabilizes_two_of_deg_le`), (b) the tree with `2 + k²` children at depth `k`
(`StabilizableTree.exists_tree_divStabilizes_two`), (c) divergence of the sum of `deg⁻¹` along every infinite path
(`not_divStabilizes_two_of_tendsto`). -/
theorem x_2explodes : Statement.x_2explodes.{u} := by
  refine ⟨?_, StabilizableTree.exists_tree_divStabilizes_two, ?_⟩
  · intro V _ G hsimple _ hc _ _ hD
    obtain ⟨D, hD⟩ := hD
    exact G.not_divStabilizes_two_of_deg_le hsimple hc D hD
  · intro V _ G hsimple _ hc _ _ hpath
    exact G.not_divStabilizes_two_of_tendsto hsimple hc hpath

end LaplacianGrowth.Book
