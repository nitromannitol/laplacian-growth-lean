import LaplacianGrowth.Continuum.HarnackPrinciple
import LaplacianGrowth.Continuum.SmallBalls
import LaplacianGrowth.Book.Statements.ContinuousPotential

/-!
# `chapter-continuous-potential-theory.tex` (book pin `65beea4`), the rest of the section on harmonic and superharmonic
functions

`l.allsmallballs` (lines 583-586, solution lines 807-817 of `chapter-solutions.tex`), `l.averagesaresuperharmonic`
(lines 590-611) and `t.harnackprinciple` (lines 651-675), proved from the library (`LaplacianGrowth.Continuum.SmallBalls`,
`LaplacianGrowth.Continuum.HarnackPrinciple`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `l.allsmallballs` (65beea4 lines 583-586, proof as in Solution `allsmallballs`, `chapter-solutions.tex` lines 807-817;
`LaplacianGrowth.Continuum.SmallBalls.allSmallBalls`): for a bounded `Ω` and `u` superharmonic in a neighbourhood `U` of
`Ω̄` there is `δ > 0` with `Avg_r u ≤ u` on `Ω̄` for all `0 < r ≤ δ`. -/
theorem l_allsmallballs : Statement.l_allsmallballs :=
  fun _ _ _ _ _ hΩ _ _ _ hU hu => SmallBalls.allSmallBalls hΩ hU hu

/-- `l.averagesaresuperharmonic` (65beea4 lines 590-611; `LaplacianGrowth.Continuum.SmallBalls.isSuperharmonicAt_eBallAvg`
for (a) and `LaplacianGrowth.Continuum.SmallBalls.isSuperharmonicAt_sphereAvg` for (b)): for `𝔹̄(x, r) ⊂ Ω` open and `u`
superharmonic in `Ω`, `Avg_r u` is superharmonic at `x`, and `avg_r u` is superharmonic at `x` if `u` is continuous. -/
theorem l_averagesaresuperharmonic : Statement.l_averagesaresuperharmonic :=
  fun _ hd _ _ hr _ hΩ hxr =>
    ⟨fun _ hu => SmallBalls.isSuperharmonicAt_eBallAvg hd hΩ hr hxr hu,
      fun _ hu hcont => SmallBalls.isSuperharmonicAt_sphereAvg hd hΩ hr hxr hu hcont⟩

/-- `t.harnackprinciple` (65beea4 lines 651-675; `LaplacianGrowth.Continuum.HarnackPrinciple.harnackPrinciple`): uniformly
bounded harmonic functions converging pointwise in an open set `Ω ⊂ ℝ^d` converge uniformly on compact subsets of `Ω`, and
the limit is harmonic in `Ω`. -/
theorem t_harnackprinciple : Statement.t_harnackprinciple :=
  fun _ hd _ hΩ _ hu hM _ hlim => HarnackPrinciple.harnackPrinciple hd hΩ hu hM hlim

end LaplacianGrowth.Book
