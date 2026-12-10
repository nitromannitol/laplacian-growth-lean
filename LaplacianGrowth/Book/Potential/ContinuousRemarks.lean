import LaplacianGrowth.Continuum.BallAverageContinuous
import LaplacianGrowth.Continuum.NonnegHarmonicConstant
import LaplacianGrowth.Continuum.PuncturedDiskDirichlet
import LaplacianGrowth.Book.Statements.ContinuousPotentialRemarks

/-!
# `chapter-continuous-potential-theory.tex` (book pin `65beea4`), unlabelled remarks and corollary

The remark after `d.ballaverage` (lines 28-34), the remark on the punctured disk (lines 442-444) and the corollary
after `t.harnack` (lines 927-929), proved from the library (`LaplacianGrowth.Continuum.BallAverageContinuous`,
`LaplacianGrowth.Continuum.PuncturedDiskDirichlet`, `LaplacianGrowth.Continuum.NonnegHarmonicConstant`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- The remark after `d.ballaverage` (65beea4 lines 28-34, the claim on line 29, the proof on lines 30-33;
`LaplacianGrowth.Continuum.BallAverageContinuous.continuousOn_setAverage_ball`): for `u` locally integrable on the open
set `Ω`, `Avg_r u` is continuous on `Ω_r = {x ∈ Ω : 𝔹̄(x, r) ⊂ Ω}`. -/
theorem rem_after_d_ballaverage : Statement.rem_after_d_ballaverage :=
  fun _ hd _ hΩ _ hu _ hr => BallAverageContinuous.continuousOn_setAverage_ball hd hΩ hu hr

/-- The corollary after `t.harnack` (65beea4 line 928, proof as in Solution `nonnegharmonic`, `chapter-solutions.tex`
lines 1011-1023; `LaplacianGrowth.Continuum.NonnegHarmonicConstant.eq_of_nonneg_of_isMVHarmonicOn_univ`): every
nonnegative harmonic function on `ℝ^d` is constant. -/
theorem cor_after_t_harnack : Statement.cor_after_t_harnack :=
  fun _ hd _ hh0 hh => NonnegHarmonicConstant.eq_of_nonneg_of_isMVHarmonicOn_univ hd hh0 hh

/-- The remark on the punctured disk (65beea4 line 443;
`LaplacianGrowth.Continuum.PuncturedDiskDirichlet.not_exists_solution`): on the punctured disk `𝔹(0, 1) ∖ {0}` in
`ℝ²`, no solution of the Dirichlet problem takes the value `0` on the unit circle and `1` at the origin. -/
theorem rem_dirichlet_punctured_disk : Statement.rem_dirichlet_punctured_disk :=
  PuncturedDiskDirichlet.not_exists_solution

end LaplacianGrowth.Book
