import LaplacianGrowth.Continuum.BrownianD.SuperharmonicSupermartingale
import LaplacianGrowth.Continuum.BrownianD.NonnegTwoDim
import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesBrownian

/-!
# Superharmonic functions along Brownian motion (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statement of the exercise `x.brownian-motion-superharmonic-nonnegative` (chapter line 2726; solution
`chapter-solutions.tex`, lines 1312-1375), proved by the printed solution from the modules
`LaplacianGrowth.Continuum.BrownianD.*`.
-/

open MeasureTheory

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.Continuum.BrownianD

/-- `x.brownian-motion-superharmonic-nonnegative` (65beea4 chapter line 2726; solution lines 1312-1375).

First assertion (lines 1312-1344): `SuperMart.supermartingale_stoppedProcess_indicator`.
* Lines 1313-1316, the mollified `f_ε = f * ρ_ε`: smooth and superharmonic near `D̄`, converging uniformly to `f`.
* Lines 1318-1334, `eq:gaussian-martingale`: `GaussianMartingale.martingale_gaussianMartingale`.
* Lines 1335-1344: the martingale is stopped at `t∧τ_{∂D}` (`martingale_stoppedProcess_hittingAfter_of_bounded`);
  the drift term is nonincreasing; `ε ↓ 0` by uniform convergence.

Second assertion (lines 1346-1375): `l.superharmonic-nonnegative-two-dimensions`, deduced by Brownian motion as
printed in `exists_ae_eq_const_by_brownian`, not by the proof in the body of the chapter.
* Lines 1346-1365: stop on the exit time of the annulus `𝔹(y,R) ∖ 𝔹̄(y,δ)`. `E τ ≤ R²/2` by
  `eq:gaussian-martingale` for `|z-y|²` (`ae_exit_ne_top`). Then bounded convergence and `u ≥ 0`
  (`hitLowerBound_of_continuous`).
* Lines 1366-1368: neighborhood recurrence, `δ ↓ 0`, symmetry (`eq_of_continuous`).
* Lines 1368-1375: the lower semicontinuous representative and `Avg_r u`
  (`exists_ae_eq_const_of_continuous_case`). -/
theorem x_brownian_motion_superharmonic_nonnegative :
    Statement.x_brownian_motion_superharmonic_nonnegative.{u} :=
  ⟨fun _d hd _D hDo hDc hDb _U hU hDU _f hf hsup _x hx _Ω _ P _ _Z hZ hm hcont =>
    SuperMart.supermartingale_stoppedProcess_indicator (P := P) hd hDo hDc hDb hU hDU hf hsup hx hZ hm hcont,
   exists_ae_eq_const_by_brownian⟩

end LaplacianGrowth.Book
