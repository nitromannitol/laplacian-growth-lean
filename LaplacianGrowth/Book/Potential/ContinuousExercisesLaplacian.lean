import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesLaplacian
import LaplacianGrowth.Continuum.ExercisesLaplacianComparison
import LaplacianGrowth.Continuum.ExercisesLaplacianPlanar

/-!
# Four exercises of the chapter on continuous potential theory: proofs

Proofs of the statements of `LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesLaplacian`, each on the route
of its solution in `chapter-solutions.tex` (book pin `65beea4`):

* `x_pointwise_laplacian_counterexample` (solution lines 326-346): `ExercisesLaplacianTaylor`.
* `x_comparison_with_laplacian` (solution lines 348-366): `ExercisesLaplacianComparison`.
* `x_two_dimensional_maximum_principle` (solution lines 409-439): `ExercisesLaplacianPlanar`.
* `x_allsmallballs` (solution lines 807-817): `SmallBalls.allSmallBalls`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- Exercise `x.pointwise-laplacian-counterexample` (solution lines 326-346). First part (lines 327-338): the
expansion of the ball averages, `laplacian_nonpos_of_isSuperharmonicAt`. Second part (lines 339-345): the example
`u(y) = |y|⁴` on `Ω = ℝ^d` at `x = 0`, with `Δu(0) = 0` and ball averages `d/(d+4) r⁴ > 0 = u(0)`. -/
theorem x_pointwise_laplacian_counterexample : Statement.x_pointwise_laplacian_counterexample := by
  refine ⟨fun d hd Ω _ u _ x _ hu hu2 hsup =>
    ExercisesLaplacian.laplacian_nonpos_of_isSuperharmonicAt hd hu hu2 hsup, fun d hd => ?_⟩
  have hc : ContDiff ℝ 2 (fun y : EucSpace d => (‖y - 0‖ ^ 2) ^ 2) :=
    ExercisesLaplacian.contDiff_norm_sub_pow_four 0
  have h2 := ExercisesLaplacian.twice_differentiable_of_contDiffOn isOpen_univ hc.contDiffOn
    (Set.mem_univ (0 : EucSpace d))
  exact ⟨Set.univ, isOpen_univ, fun y => (‖y - 0‖ ^ 2) ^ 2,
    hc.continuous.locallyIntegrable.locallyIntegrableOn _, 0, Set.mem_univ _, h2.1, h2.2,
    (ExercisesLaplacian.euclLaplacian_norm_sub_pow_four 0).le,
    ExercisesLaplacian.not_isSuperharmonicAt_norm_sub_pow_four hd 0⟩

/-- Exercise `x.comparison-with-laplacian` (solution lines 348-366): `exists_isMinOn_frontier`. The connectedness
of `Ω` is not used. -/
theorem x_comparison_with_laplacian : Statement.x_comparison_with_laplacian :=
  fun _ hd _ hΩ _ hbdd _ hu hc hΔ hne => ExercisesLaplacian.exists_isMinOn_frontier hd hΩ hbdd hu hc hΔ hne

/-- Exercise `x.two-dimensional-maximum-principle` (solution lines 409-439): `iSup_le_iSup_frontier`. Only the upper
half of the growth condition is used; the connectedness of `Ω` and `h ≠ +∞` on `Ω̄` are not used. -/
theorem x_two_dimensional_maximum_principle : Statement.x_two_dimensional_maximum_principle :=
  fun _ hΩ _ hne _ _ hsub husc hgrow =>
    ExercisesLaplacian.iSup_le_iSup_frontier hΩ hne hsub husc
      (fun ε hε => (hgrow ε hε).imp fun _ hR x hx hRx => (hR x hx hRx).2)

/-- Exercise `x.allsmallballs` (solution lines 807-817): `SmallBalls.allSmallBalls`, the proof of `l.allsmallballs`
by the compactness of `Ω̄`. -/
theorem x_allsmallballs : Statement.x_allsmallballs :=
  fun _ _ _ _ _ hbdd _ _ _ hU hu => SmallBalls.allSmallBalls hbdd hU hu

end LaplacianGrowth.Book
