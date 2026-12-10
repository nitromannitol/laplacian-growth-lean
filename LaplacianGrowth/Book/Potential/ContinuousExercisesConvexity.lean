import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesAverages
import LaplacianGrowth.Continuum.ExercisesConvexityUsc

/-!
# `chapter-continuous-potential-theory.tex`: exercise `x.convexity`

The Book statement `x.convexity` (book pin `65beea4`, chapter line 2505; solution in `chapter-solutions.tex`, lines
819-865), proved from the library (`LaplacianGrowth.Continuum.ExercisesConvexityDivergence`, `...Radius`,
`...Continuous`, `...Usc`). The library objects `ExercisesConvexity.radius`, `ExercisesConvexity.paramSet`,
`ExercisesConvexity.annulus` and `ExercisesConvexity.sphereAvgE` are, by definition, the statement's `convexityRadius`,
its interval of parameters, its annulus and `eSphereAvg`.
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.convexity` (solution lines 819-865). Part (b) is the library's `convexity_sphereAvgE`; part (a) is the case
`R₀ = 0` (lines 820-822: "a function subharmonic in `𝔹(0, R)` is subharmonic in `𝔹(0, R) ∖ {0}`"). -/
theorem x_convexity : Statement.x_convexity := by
  intro d hd
  refine ⟨fun R _ u hsub husc => ?_, fun R₀ R₁ hR₀ _ u hsub husc => ?_⟩
  · have hsub' : IsSubharmonicOn (ExercisesConvexity.annulus d 0 R) u :=
      ⟨fun x hx => hsub.1 x hx.1, fun x hx => hsub.2 x hx.1⟩
    have husc' : UpperSemicontinuousOn u (ExercisesConvexity.annulus d 0 R) := husc.mono Set.sdiff_subset
    exact ExercisesConvexity.convexity_sphereAvgE hd le_rfl hsub' husc'
  · exact ExercisesConvexity.convexity_sphereAvgE hd hR₀.le hsub husc

end LaplacianGrowth.Book
