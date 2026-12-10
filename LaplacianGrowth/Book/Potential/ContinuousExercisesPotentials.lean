import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesPotentials
import LaplacianGrowth.Continuum.BallPotential
import LaplacianGrowth.Continuum.ExercisesPotentialsBall
import LaplacianGrowth.Continuum.ExercisesPotentialsDiscontinuous
import LaplacianGrowth.Continuum.ExercisesPotentialsQuadratic
import LaplacianGrowth.Continuum.ExercisesPotentialsPoisson

/-!
# Proofs: exercises of `chapter-continuous-potential-theory.tex` on potentials and the Green kernel

The statements are in `LaplacianGrowth/Book/Statements/ContinuousPotentialExercisesPotentials.lean`. Each proof is the
library lemma that carries the printed solution of the exercise (`chapter-solutions.tex`, book pin `65beea4`).

* `x.potentialofaballdg3` (solution lines 1152-1181): for `x ≠ 0`, `Continuum.BallPotential.contPotential_ball_of_three_le`,
  the solution's computation (Newton's shell theorem integrated over the ball in spherical shells, the cases `|x| ≥ r` and
  `0 < |x| < r`); the case `x = 0` separately, "direct integration" (line 1180):
  `Continuum.ExercisesPotentials.contPotential_ball_center_of_three_le`.
* `x.potentialofaballd2` (solution lines 1183-1210): for `x ≠ 0`, `Continuum.BallPotential.contPotential_ball_two`; the
  case `x = 0` separately (line 1209): `Continuum.ExercisesPotentials.contPotential_ball_center_two`.
* `x.discontinuous-superharmonic` (solution lines 1212-1248; Example `E.discontinuous`,
  `chapter-continuous-potential-theory.tex` lines 1284-1303):
  `Continuum.ExercisesPotentials.isSuperharmonicOn_exampleU_of_lintegral` (monotone convergence, `lintegral_tsum`).
* `x.counterexamplequadraticgrowth` (solution lines 1050-1076):
  `Continuum.ExercisesPotentials.exists_quadratic_growth_example`.
* `x.poisson-kernel-no-derivative` (solution lines 1275-1310): `Continuum.ExercisesPotentials.isHarmonicR_poissonKernel`.
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.potentialofaballdg3`: the potential of the uniform ball `𝔹(0, r)` for `d ≥ 3`. Three cases as printed: `|x| ≥ r`
and `0 < |x| < r` (solution lines 1153-1178, the library lemma for a ball about any centre `c`, here `c = 0`), and
`x = 0` by direct integration (line 1180, `contPotential_ball_center_of_three_le`); together
`ExercisesPotentials.contPotential_ball_zero_of_three_le`. -/
theorem x_potentialofaballdg3 : Statement.x_potentialofaballdg3 :=
  ExercisesPotentials.contPotential_ball_zero_of_three_le

/-- `x.potentialofaballd2`: the potential of the uniform disk `𝔹(0, r) ⊂ ℝ²`. Three cases as printed: `|x| ≥ r` and
`0 < |x| < r` (solution lines 1184-1207, the library lemma for a disk about any centre `c`, here `c = 0`), and `x = 0`,
"Direct integration gives the same formula at `x = 0`" (line 1209, `contPotential_ball_center_two`); together
`ExercisesPotentials.contPotential_ball_zero_two`. -/
theorem x_potentialofaballd2 : Statement.x_potentialofaballd2 :=
  ExercisesPotentials.contPotential_ball_zero_two

/-- `x.discontinuous-superharmonic`: the function `u = min(1, ∑ m_n 𝒢(· - y_n))` of Example `E.discontinuous`
(`chapter-continuous-potential-theory.tex` lines 1284-1303) is superharmonic on `ℝ^d`. The function of the statement is
the library's `DiscontinuousExample.exampleU`, by definition. The proof follows solution lines 1212-1239; the mean value
inequality for `v` interchanges the integral and the sum by monotone convergence, as the text cites
(`ExercisesPotentials.setAverage_seriesV_le_of_lintegral`, Mathlib's `lintegral_tsum` on the nonnegative terms). -/
theorem x_discontinuous_superharmonic : Statement.x_discontinuous_superharmonic :=
  fun _ hd _ _ hy0 hyt hm hs _ => ExercisesPotentials.isSuperharmonicOn_exampleU_of_lintegral hd hy0 hyt hm hs

/-- `x.counterexamplequadraticgrowth`: the answer is no; the example is `f(x) = |x|² + min{101, g(x)}` with
`g(x) = d ω_d (𝒢(x + 𝐞_1) - 𝒢(𝐞_1)) + x_1`, the example of the printed solution. -/
theorem x_counterexamplequadraticgrowth : Statement.x_counterexamplequadraticgrowth :=
  fun _ hd => ExercisesPotentials.exists_quadratic_growth_example hd

/-- `x.poisson-kernel-no-derivative`: for `y ∈ ∂𝔹(0, 1)`, `p(x) = P(x, y)` is harmonic in `𝔹(0, 1)`, as the locally
uniform limit of the harmonic difference quotients `h_r/(r - 1)` of the Green kernel, whose limit is the derivative of
`h_r` at `r = 1` computed with `∇𝒢(w) = -w/(d ω_d |w|^d)`, and of their negatives (`l.limitsuperharmonic`), the route of
the printed solution. -/
theorem x_poisson_kernel_no_derivative : Statement.x_poisson_kernel_no_derivative :=
  fun _ hd _ hy => ExercisesPotentials.isHarmonicR_poissonKernel hd (mem_sphere_zero_iff_norm.1 hy)

end LaplacianGrowth.Book
