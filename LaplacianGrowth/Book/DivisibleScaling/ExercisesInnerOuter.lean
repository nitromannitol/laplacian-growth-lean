import LaplacianGrowth.Growth.DivisibleScaling.ExercisesInnerOuterExample
import LaplacianGrowth.Book.Statements.DivisibleScalingExercisesInnerOuter
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# `chapter-divisible-zd-scaling.tex`: the exercises on inner and outer neighbourhoods

Book statements `x.innerouter-neighborhoods`, `x.innerouter` and `x.innerouter-example`, proved from the library
(`LaplacianGrowth.Growth.DivisibleScaling.ExercisesInnerOuter` and `ExercisesInnerOuterExample`) on the routes of the solutions
(`chapter-solutions.tex`, lines 3138-3227 at pin `65beea4`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.innerouter-neighborhoods` (65beea4 chapter line 847; solution lines 3138-3149; `isOpen_innerNeighborhood`,
`isOpen_outerNeighborhood`): both neighborhoods are sets of the form `{dist(·, S) > r}` or `{dist(·, S) < r}`,
open because the distance to a fixed set is continuous. -/
theorem x_innerouter_neighborhoods : Statement.x_innerouter_neighborhoods :=
  fun _ A r hr hA => ⟨isOpen_innerNeighborhood hA hr.le, isOpen_outerNeighborhood A r⟩

/-- `x.innerouter` (65beea4 chapter line 874; solution lines 3151-3213): `d_H` is a metric by
`eq:hausdorff-distance-formula`; the identity for `d_io`
(`innerOuterDist_eq_max`); `d_io` is a metric by the identity and the properties of `d_H`. -/
theorem x_innerouter : Statement.x_innerouter := by
  intro d
  refine ⟨fun K L hK cK hL cL => ⟨hausdorffDistInf_nonneg hK hL cK.isBounded cL.isBounded,
      hausdorffDistInf_comm hK hL cK.isBounded cL.isBounded, hausdorffDistInf_eq_zero_iff hK cK hL cL⟩,
    fun K L M hK cK hL cL hM cM => hausdorffDistInf_triangle hK cK hL cL hM cM,
    fun A B F hAne hAb hA hBne hBb hB hF hABF =>
      innerOuterDist_eq_max hA hAne hAb hB hBne hBb hF (Set.subset_union_left.trans hABF)
        (Set.subset_union_right.trans hABF),
    fun A B hAne hAb hA hBne hBb hB => ⟨innerOuterDist_nonneg A B, innerOuterDist_comm A B,
      innerOuterDist_eq_zero_iff hA hAne hAb hB hBne hBb⟩,
    fun A B C hAne hAb hA hBne hBb hB hCne hCb hC =>
      innerOuterDist_triangle hA hAne hAb hB hBne hBb hC hCne hCb⟩

/-- `x.innerouter-example` (65beea4 chapter line 903; solution lines 3215-3227; `exIO_example`):
`A = 𝔹(0, 1)` and `B = A ∖ {0}`. -/
theorem x_innerouter_example : Statement.x_innerouter_example := by
  intro d hd
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nontrivial (EucSpace d) := inferInstance
  obtain ⟨hBne, hB, hcl, hio⟩ := exIO_example (E := EucSpace d)
  exact ⟨Metric.ball 0 1, Metric.ball 0 1 \ {0}, ⟨0, Metric.mem_ball_self one_pos⟩, Metric.isBounded_ball,
    Metric.isOpen_ball, hBne, Metric.isBounded_ball.subset Set.sdiff_subset, hB, hcl, hio⟩

end LaplacianGrowth.Book
