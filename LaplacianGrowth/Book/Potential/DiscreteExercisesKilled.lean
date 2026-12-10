import LaplacianGrowth.Potential.ExercisesKilledSite
import LaplacianGrowth.Potential.ExercisesKilledReturnsLaw
import LaplacianGrowth.Potential.ExercisesKilledPoisson
import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesKilled

/-!
# `chapter-discrete-potential-theory.tex`: exercises on the Green function of a finite set

Book exercises `x.returns-exit`, `x.discretepoissonproblem`, `x.extremeannular` and `x.green-one-site`
(pin `65beea4`), proved from the library on the routes of `chapter-solutions.tex`
(`LaplacianGrowth.Potential.ExercisesKilledSplit`, `LaplacianGrowth.Potential.ExercisesKilledSite`,
`LaplacianGrowth.Potential.ExercisesKilledReturns`, `LaplacianGrowth.Potential.ExercisesKilledReturnsLaw`,
`LaplacianGrowth.Potential.ExercisesKilledPoisson`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.returns-exit` (solution lines 2001-2009). -/
theorem x_returns_exit : Statement.x_returns_exit :=
  fun _ hd A hA _ hx =>
    ⟨ExercisesKilledReturnsLaw.returns_exit_law hd A hA hx,
      ExercisesKilledReturnsLaw.returns_exit_mean hd A hx,
      fun k w => ExercisesKilledReturnsLaw.returns_exit_indep hd A hA hx k w⟩

/-- `x.discretepoissonproblem` (solution lines 2011-2048). -/
theorem x_discretepoissonproblem : Statement.x_discretepoissonproblem :=
  fun _ hd A hA F b u hu hub =>
    ⟨ExercisesKilledPoisson.poisson_green hd A hA F b u hu hub,
      fun h hh hhb => ExercisesKilledPoisson.poisson_killed (by omega) A hA F b u hu hub h hh hhb,
      fun x hx => ExercisesKilledPoisson.poisson_walk hd A hA F b u hu hub x hx⟩

/-- `x.extremeannular` (solution lines 2292-2321). -/
theorem x_extremeannular : Statement.x_extremeannular :=
  ⟨fun _ hd _ hR _ hx _ => ExercisesKilledSite.extremeannular (by omega) (by linarith) hx,
    ExercisesKilledSite.extremeannular_two,
    fun _ hd => ExercisesKilledSite.extremeannular_ge_three hd⟩

/-- `x.green-one-site` (solution lines 2323-2331). The hypotheses `y ∈ A`, `y ≠ z` are not used by the solution. -/
theorem x_green_one_site : Statement.x_green_one_site :=
  fun _ hd A hA _ hz x hx y _ hxz _ =>
    ⟨ExercisesKilledSite.killedGreen_diff_toReal hd A hA hz x y,
      ExercisesKilledSite.later_visits_toReal hd A hA hz hx y,
      fun _ hb => ExercisesKilledSite.exitProb_diff_toReal hd A hA hz hb hx hxz⟩

end LaplacianGrowth.Book
