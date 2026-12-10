import LaplacianGrowth.Book.Statements.ContinuousPotential
import LaplacianGrowth.Continuum.NonnegTwoDim

/-!
# `l.superharmonic-nonnegative-two-dimensions` (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statement of Lemma `l.superharmonic-nonnegative-two-dimensions` (statement lines 1057-1059, proof lines 1061-1076),
proved from the library (`LaplacianGrowth.Continuum.NonnegTwoDim`) by the book's argument.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `l.superharmonic-nonnegative-two-dimensions` (65beea4 lines 1057-1076;
`LaplacianGrowth.Continuum.NonnegTwoDim.exists_ae_eq_const`): if `u ≥ 0` is superharmonic in `ℝ²`, then `u` is constant
almost everywhere, the constant being finite. By `t.lscrepresentative`(b) one may take `u` lower semicontinuous (lines
1062-1065); then `u(x) = u(y)` for all `x, y` (lines 1066-1074, by the barriers `h_R` and `l.minimumprinciple`(b)), and the
common value is finite as `u` is locally integrable (lines 1074-1075). -/
theorem l_superharmonic_nonnegative_two_dimensions : Statement.l_superharmonic_nonnegative_two_dimensions :=
  fun _ hu0 hsup => NonnegTwoDim.exists_ae_eq_const hu0 hsup

end LaplacianGrowth.Book
