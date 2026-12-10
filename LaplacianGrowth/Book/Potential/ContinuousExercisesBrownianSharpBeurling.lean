import LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurlingInversion
import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesBrownianInfinity

/-!
# The sharp continuum Beurling estimate (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statement of the exercise `x.sharp-continuum-beurling` (chapter lines 2781-2793; solution
`chapter-solutions.tex`, lines 1485-1611), proved from the library by the printed solution:
`LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurling*` and `LaplacianGrowth.Continuum.Brownian.ExercisesSharpBeurling`.
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.Continuum.Brownian

/-- `x.sharp-continuum-beurling` (65beea4 chapter lines 2781-2793; solution lines 1485-1611). The four conjuncts are
those of `ExercisesSharpBeurling.sharp_beurling_of_inversion`, which follows the solution around the inversion identity
`eq:sharp-beurling-inversion`: lines 1486-1488 (`K₀ = K ∩ {r ≤ |y| ≤ R}`), 1488-1490 (strong Markov property at
`τ_r`), 1490-1500 (rotation, the inversion `I(w) = r/w`), 1592-1606 (the final bounds), 1606-1608 (the equality for
`K = [r, R]`), 1608-1611 (the constant `4√2/π` cannot be decreased). The identity `eq:sharp-beurling-inversion` itself
(lines 1493-1500) is `ExercisesBrownianSharpBeurling.sharpBeurlingInversion`, proved by Steps 1-4 (lines 1502-1590).

Forms of the library used (as in `c.projection-beurling`): E-062, the law-level `hitProb` with
`P_y{τ_R < τ_{K₀}}` its complement (`measure_hittingAfter_sphere_lt`) and the strong Markov property at `τ_r` stated
for `h`; E-063, rotation invariance at the law level (`hitProb_rotate`) and the motions from `-r` and from `-1` as
translates of the given motion (`isPlanarBrownian_add_const`).

FILL list: `sphere_hit_le_of_inside` (line 1488); `inter_annulus_props` (line 1486, the moduli of `K₀`);
`tendsto_ratio` (line 1610, the limit); `isPlanarBrownian_add_const` (E-063); Step 1, `dist_div_le` (line 1508);
Step 2, `exitVal_eq_indicator`, `exitFun_of_mem`, `hitFirst_of_mem`, `finite_sphere_inter_sphere`,
`isMVHarmonicOn_barrier`, `isMVHarmonicAt_mul_add`, `pathHit_frontier_le`; Step 3, `pathHit_lt_iff_mem`,
`pathHit_sphere_lt_iff` and the almost sure avoidance of `exceptSet` (lines 1574-1577). -/
theorem x_sharp_continuum_beurling : Statement.x_sharp_continuum_beurling.{u} :=
  ExercisesSharpBeurling.sharp_beurling_of_inversion ExercisesBrownianSharpBeurling.sharpBeurlingInversion

end LaplacianGrowth.Book
