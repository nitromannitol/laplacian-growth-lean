import LaplacianGrowth.Book.Statements.GuidedTourExercisesIDLA
import LaplacianGrowth.Lattice.LatticeSetLimit
import LaplacianGrowth.Growth.IDLA.Line

/-!
# Proofs: two exercises of `chapter-guided-tour.tex` on internal DLA

Book pin `65beea4`. The statements are in `LaplacianGrowth/Book/Statements/GuidedTourExercisesIDLA.lean`; the
solutions are in `chapter-solutions.tex` (lines cited in the library lemmas).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.limitdeterminesclosure`: `LatticeSetLimit.x_limitdeterminesclosure`
(`LaplacianGrowth/Lattice/LatticeSetLimit.lean`). -/
theorem x_limitdeterminesclosure : Statement.x_limitdeterminesclosure :=
  LatticeSetLimit.x_limitdeterminesclosure

/-- `x.idla-line` (65beea4, `chapter-guided-tour.tex` lines 552-566; solution `chapter-solutions.tex` lines 73-110).
Setup (the cluster is an interval, which the solution takes from the exercise; FILL): `IDLA.Line.ae_exists_interval`.
(a) Solution lines 74-85: `IDLA.Line.cond_left`. (b) Solution lines 87-109: the sum is `E[Y_n²]`
(`IDLA.Line.integral_sqOffset_eq_sum`), which is `(n + 1)/3` by the recursion `V_{n+1} = (n-1)/(n+1) V_n + 1` and
induction (`IDLA.Line.integral_sqOffset`). -/
theorem x_idla_line : Statement.x_idla_line :=
  ⟨fun n hn => IDLA.Line.ae_exists_interval n hn,
    fun _ hn _ _ hab hpos => IDLA.Line.cond_left hn hab hpos,
    fun n hn => (IDLA.Line.integral_sqOffset_eq_sum n).symm.trans (IDLA.Line.integral_sqOffset hn)⟩

end LaplacianGrowth.Book
