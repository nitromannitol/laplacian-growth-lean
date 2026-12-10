import LaplacianGrowth.Continuum.ExercisesHarnack
import LaplacianGrowth.Continuum.ExercisesHarnackDomains
import LaplacianGrowth.Continuum.NonnegHarmonicConstant
import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesHarnack

/-!
# Exercises around the Harnack inequality of `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

Book statements of `x.harnackpoisson` (line 2576), `x.harnackotherdomains` (line 2585) and `x.nonnegharmonic`
(line 2597), proved from the library (`LaplacianGrowth.Continuum.ExercisesHarnack`,
`LaplacianGrowth.Continuum.ExercisesHarnackDomains`, `LaplacianGrowth.Continuum.NonnegHarmonicConstant`) on the routes of
the solutions (`chapter-solutions.tex`, lines 968-984, 986-1009 and 1011-1023).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.harnackpoisson` (65beea4 line 2576; solution lines 968-984;
`LaplacianGrowth.Continuum.ExercisesHarnack.exists_harmonic_attaining_center_bounds`): the Poisson kernel at a point `y`
of the unit sphere is positive and harmonic in the unit ball with value `1` at the origin, and at the points `±ry` it
takes the values `(1 + r)/(1 - r)^{d-1}` and `(1 - r)/(1 + r)^{d-1}`, so neither bound of `eq:harnack-center-bounds` can
be improved. -/
theorem x_harnackpoisson : Statement.x_harnackpoisson :=
  fun _ hd _ hr0 hr1 => ExercisesHarnack.exists_harmonic_attaining_center_bounds hd hr0 hr1

/-- `x.nonnegharmonic` (65beea4 line 2597; solution lines 1011-1023;
`LaplacianGrowth.Continuum.NonnegHarmonicConstant.eq_of_nonneg_of_isMVHarmonicOn_univ`): for `R > |x|` the bounds
`eq:harnack-center-bounds` applied to `z ↦ h(Rz)` with `r = |x|/R`, and `R → ∞`, give `h(x) = h(0)`. -/
theorem x_nonnegharmonic : Statement.x_nonnegharmonic :=
  fun _ hd _ hh0 hh => NonnegHarmonicConstant.eq_of_nonneg_of_isMVHarmonicOn_univ hd hh0 hh

/-- `x.harnackotherdomains` (65beea4 line 2585; solution lines 986-1009;
`LaplacianGrowth.Continuum.ExercisesHarnack.harnack_domains`): a chain of balls along a path from a base point `x₀`, with
`t.harnack` at ratio `1/4` in each ball, gives near each point of `Ω̄₁` a two-sided comparison with `h(x₀)`; finitely
many of these neighbourhoods cover `Ω̄₁`, and the largest constant `C₀` gives the inequality with `C = C₀²`. -/
theorem x_harnackotherdomains : Statement.x_harnackotherdomains :=
  fun _ hd _ _ _ _ hb hΩ₂ hconn _ hcl =>
    ExercisesHarnack.harnack_domains (le_trans (by norm_num) hd) hb hΩ₂ hconn hcl

end LaplacianGrowth.Book
