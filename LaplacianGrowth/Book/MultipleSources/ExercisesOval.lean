import LaplacianGrowth.MultipleSources.ExercisesOvalQuadrature
import LaplacianGrowth.Book.Statements.MultipleSourcesExercisesOval

/-!
# `chapter-multiple-sources.tex` (book pin `65beea4`), exercises on the limit shape `Ω(q)`

`x.ms-components` (lines 939-945) and `x.ms-quadrature` (lines 947-952), proved from
`LaplacianGrowth.MultipleSources.ExercisesOval` and `LaplacianGrowth.MultipleSources.ExercisesOvalQuadrature` on the
routes of the solutions (`chapter-solutions.tex`, lines 3605-3618 and 3620-3636).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.MultipleSources

/-- `x.ms-components` (65beea4 chapter line 939; solution lines 3605-3618; `ExercisesOval.source_mem_component`,
`ExercisesOval.encard_components_le_two`): every component of `Ω(q)` contains `0` or `q`, so there are at most two.
Only the conjuncts `hsign` and `hext` of `t.ms-oval` are used. -/
theorem x_ms_components : Statement.x_ms_components := fun q =>
  ⟨fun _ hx => ExercisesOval.source_mem_component ExercisesOval.hSign ExercisesOval.hExt q hx,
    ExercisesOval.encard_components_le_two ExercisesOval.hSign ExercisesOval.hExt q⟩

/-- `x.ms-quadrature` (65beea4 chapter line 947; solution lines 3620-3636; `ExercisesOval.quadrature`): for `h`
harmonic near `closure Ω(q)`, `∫_{Ω(q)} h dA = h(0) + h(q)`. -/
theorem x_ms_quadrature : Statement.x_ms_quadrature := fun q _ hV hclV _ hh =>
  ExercisesOval.quadrature ExercisesOval.hExt q hV hclV hh

end LaplacianGrowth.Book
