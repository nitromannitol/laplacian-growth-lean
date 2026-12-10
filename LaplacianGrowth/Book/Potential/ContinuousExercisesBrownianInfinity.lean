import LaplacianGrowth.Continuum.ExercisesBrownianInfinityMain
import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesBrownianInfinity

/-!
# Harmonic measure from infinity (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statements of the exercises `x.harmonic-measure-infinity` (chapter line 2762; solution
`chapter-solutions.tex`, lines 1405-1438) and `x.segment-harmonic-measure` (chapter line 2771; solution lines
1440-1483), proved from the library (`LaplacianGrowth.Continuum.ExercisesBrownianInfinityMain`, from
`LaplacianGrowth.Continuum.ExercisesBrownianInfinity*`) by the printed solutions.
-/

open MeasureTheory Filter Topology Metric Set
open scoped NNReal ENNReal

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.Continuum.Brownian
  LaplacianGrowth.Continuum.ExercisesBrownianInfinity

/-- `x.harmonic-measure-infinity` (65beea4 chapter line 2762; solution lines 1405-1438). `h = exitFun F K` with `F` the
extension of `f` by `0` off `K` (FILL: measurable and bounded since `K` is compact; only the values on `K` enter).
`h` is harmonic off `K` (lines 1412-1416, `isMVHarmonicOn_exitFun`). `D = 𝔹̄(0, ρ)` contains `K` in its interior. For
`z ∉ D`, `h(z) = E_z[h(Z_{τ_{∂D}})] = u(ρ/z)` (lines 1417-1432, `exitFun_eq_outerPoisson`), and `u(ρ/z) → u(0)`
(lines 1432-1433, `exists_abs_exitFun_sub_lt`). By Fubini's theorem `u(0) = ∫ F dν` for `ν(A)` the average over
`w ∈ ∂D` of `P_w{Z_{τ_K} ∈ A}` (lines 1433-1437, `integral_harmonicMeasureInfty`), a probability measure on `K` since
`τ_K < ∞` almost surely (`harmonicMeasureInfty_compl`). The hypothesis `P_z{τ_K < ∞} = 1` is used for the process of
`exists_isPlanarBrownian_univ` (`ae_hit_of_prob_eq_one`). -/
theorem x_harmonic_measure_infinity : Statement.x_harmonic_measure_infinity.{u} :=
  ExercisesBrownianInfinity.exists_harmonicMeasure_infinity.{u}

/-- `x.segment-harmonic-measure` (65beea4 chapter line 2771; solution lines 1440-1483). `φ(w) = ½(w + w⁻¹)` and its
inverse `ψ` (lines 1441-1447, `ExercisesBrownianInfinityJoukowski`). Brownian motion hits `[-1, 1]` almost surely
(lines 1449-1459, `measure_hit_segment_eq_one`: `l.harmonic-exit` on `D_R` with `1 - log|ψ(z)|/log R`, and `R → ∞`).
For `f` continuous on `[-1, 1]` (bounded, `IsCompact.exists_bound_of_continuousOn`), `E_z f(Z_{τ_{[-1,1]}}) = G(ψ(z))`
with `G(w) = u(1/w)`, `u` the Poisson integral of `y ↦ f(φ(ȳ))` (lines 1461-1471, `setIntegral_segment_eq`), which
tends to `u(0)` as `|z| → ∞` (lines 1471-1474, `exists_abs_segG_sub_lt`), and `u(0) = ∫_{-1}^1 f(x)/(π√(1 - x²)) dx`
(lines 1474-1483, `circleAverage_segData_eq_density`). -/
theorem x_segment_harmonic_measure : Statement.x_segment_harmonic_measure.{u} :=
  ExercisesBrownianInfinity.segment_harmonicMeasure.{u}

end LaplacianGrowth.Book
