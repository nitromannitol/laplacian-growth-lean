import LaplacianGrowth.Growth.DivisibleScaling.ExercisesQuadrature
import LaplacianGrowth.Growth.DivisibleScaling.ExercisesQuadratureBoundaryPath
import LaplacianGrowth.Book.Statements.DivisibleScalingExercisesQuadrature

/-!
# Two exercises of `chapter-divisible-zd-scaling.tex` (book pin `65beea4`)

`x.divisible-quadrature` and `x.boundarypath`, proved from the library
(`LaplacianGrowth/Growth/DivisibleScaling/ExercisesQuadrature.lean` and `ExercisesQuadratureBoundaryPath.lean`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.divisible-quadrature` (book lines 656-667, solution lines 2831-2859 of `chapter-solutions.tex`): a toppling does
not increase the total weight against a discrete superharmonic `h`, the total weight of `σ_∞` is at most that of `σ`,
and the two are equal for a discrete harmonic `h`. Library: `DivisibleScaling.ExQuadrature.divisible_quadrature`. -/
theorem x_divisible_quadrature : Statement.x_divisible_quadrature :=
  fun _d hd σ hσ _ => DivisibleScaling.ExQuadrature.divisible_quadrature hd σ hσ

/-- `x.boundarypath` (book lines 777-789, solution lines 3038-3047 of `chapter-solutions.tex`): from every site of
`D_m ∖ {0}` a simple path to the origin in `D_m` along which the odometer increases by at least `1/(2d)` at each step,
and `D_m` is empty or nearest-neighbour connected. Library: `DivisibleScaling.ExBoundaryPath.boundarypath`. -/
theorem x_boundarypath : Statement.x_boundarypath :=
  fun d hd m _ _v hv =>
    ⟨(DivisibleScaling.ExBoundaryPath.boundarypath (by omega : 1 ≤ d) m hv).1,
      fun x hx _ => (DivisibleScaling.ExBoundaryPath.boundarypath (by omega : 1 ≤ d) m hv).2.1 x hx,
      (DivisibleScaling.ExBoundaryPath.boundarypath (by omega : 1 ≤ d) m hv).2.2⟩

end LaplacianGrowth.Book
