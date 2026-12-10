import LaplacianGrowth.Book.Statements.DefinitionsPotential
import LaplacianGrowth.Continuum.MeanValueDefinition
import LaplacianGrowth.Continuum.SphereSurfaceMeasure
import LaplacianGrowth.Potential.ExternalHarmonicMeasureLimit

/-!
# Proofs of the identification statements for definitions of the book (potential theory)

Proofs of the `Prop`s of `LaplacianGrowth/Book/Statements/DefinitionsPotential.lean` from the library only. A
definition has no printed proof: each Book theorem is one library theorem.

* `d_harmonic`, `d_superharmonic`: `LaplacianGrowth.Continuum.MeanValueDefinition.isMVHarmonicOn_iff_ball_integral`,
  `.isSuperharmonicOn_iff_ball_integral`.
* `d_spherical_averaging_operator`: `LaplacianGrowth.Continuum.SphereSurfaceMeasure.spherical_averaging_operator`.
* `d_external_harmonic_measure`: `LaplacianGrowth.ExternalHarmonicMeasure.external_harmonic_measure_norm_limit`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `d.harmonic` (`chapter-continuous-potential-theory.tex` lines 37-43 at `65beea4`):
`LaplacianGrowth.Continuum.IsMVHarmonicOn` is the book's definition
(`MeanValueDefinition.isMVHarmonicOn_iff_ball_integral`). -/
theorem d_harmonic : Statement.d_harmonic :=
  fun _ hd _ hΩ u => MeanValueDefinition.isMVHarmonicOn_iff_ball_integral hd hΩ u

/-- `d.superharmonic` (`chapter-continuous-potential-theory.tex` lines 155-163 at `65beea4`):
`LaplacianGrowth.Continuum.IsSuperharmonicOn` is the book's definition
(`MeanValueDefinition.isSuperharmonicOn_iff_ball_integral`). -/
theorem d_superharmonic : Statement.d_superharmonic :=
  fun _ hd _ hΩ u hbot => MeanValueDefinition.isSuperharmonicOn_iff_ball_integral hd hΩ u hbot

/-- `anchor:Spherical Averaging Operator` (`chapter-continuous-potential-theory.tex` lines 318-325 at `65beea4`): the
measure `SphereSurfaceMeasure.surfMeasure x r` has the printed values, every measure with these values is equal to it,
and `sphereAvg` is its normalized integral (`SphereSurfaceMeasure.spherical_averaging_operator`). -/
theorem d_spherical_averaging_operator : Statement.d_spherical_averaging_operator :=
  SphereSurfaceMeasure.spherical_averaging_operator

/-- `d.external-harmonic-measure` (`chapter-discrete-potential-theory.tex` lines 2403-2416 at `65beea4`):
`LaplacianGrowth.extHarmonicMeasure K x` is the limit of `P_y{X_{τ_K} = x}` as `|y| → ∞`
(`ExternalHarmonicMeasure.external_harmonic_measure_norm_limit`). -/
theorem d_external_harmonic_measure : Statement.d_external_harmonic_measure :=
  fun K hK x hx ε hε => ExternalHarmonicMeasure.external_harmonic_measure_norm_limit K hK x hx ε hε

end LaplacianGrowth.Book
