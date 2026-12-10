import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesPeriodic
import LaplacianGrowth.Potential.ExercisesPeriodicTaylor
import LaplacianGrowth.Potential.ExercisesPeriodicQuadratic
import LaplacianGrowth.Potential.ExercisesPeriodicPowers

/-!
# `chapter-discrete-potential-theory.tex`: exercises on polynomials and periodic functions

Book statements `x.degreeatmost3`, `x.periodic`, `x.quadraticplusperiodic` and `x.powersofz` (book pin `65beea4`), proved from the library
(`LaplacianGrowth.Potential.ExercisesPeriodicTaylor`, `ExercisesPeriodicFiniteGraph`, `ExercisesPeriodicTorus`, `ExercisesPeriodicQuadratic`,
`ExercisesPeriodicPowers`), on the routes of the solutions in `chapter-solutions.tex`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.degreeatmost3` (solution lines 2490-2493): for a combination of monomials with every exponent `n_i ≤ 3`, take `δ = 1` in the fourth order Taylor
expansion; the pure fourth derivatives `∂_i⁴ f` vanish for each `i`
(`ExercisesPeriodic.laplacian_eq_of_exponents_le_three`). -/
theorem x_degreeatmost3 : Statement.x_degreeatmost3 :=
  fun _ _ hf x => ExercisesPeriodic.laplacian_eq_of_exponents_le_three hf x

/-- `x.periodic` (solution lines 2557-2564): the mean-zero function on the discrete torus of period `3m` is a graph Laplacian
(`ExercisesPeriodic.exists_periodic_laplacian_eq`). -/
theorem x_periodic : Statement.x_periodic :=
  fun _ f m hm hf hsum => ExercisesPeriodic.exists_periodic_laplacian_eq f m hm hf hsum

/-- `x.quadraticplusperiodic` (solution lines 2566-2574): `x.periodic` for `f - f̄`, and `c = f̄/(2d)`
(`ExercisesPeriodic.exists_quadratic_plus_periodic`). -/
theorem x_quadraticplusperiodic : Statement.x_quadraticplusperiodic :=
  fun _ hd f hper => ExercisesPeriodic.exists_quadratic_plus_periodic hd f hper

/-- `x.powersofz` (solution lines 2546-2555): the list is linearly independent by its highest-degree terms, and spans by the dimension count of `l.dimension`
(`ExercisesPeriodic.linearIndependent_zXiFam`, `ExercisesPeriodic.mem_span_zXiFam_iff`). -/
theorem x_powersofz : Statement.x_powersofz :=
  ⟨ExercisesPeriodic.linearIndependent_zXiFam, ExercisesPeriodic.mem_span_zXiFam_iff⟩

end LaplacianGrowth.Book
