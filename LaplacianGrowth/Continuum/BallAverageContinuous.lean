import LaplacianGrowth.Continuum.LscRepresentative
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The remark after `d.ballaverage`: `Avg_r u` is continuous on `Ω_r`

`chapter-continuous-potential-theory.tex` (book pin `65beea4`), the unlabelled remark of lines 28-34 (after `d.ballaverage`):
"Write `Ω_r ≔ {x ∈ Ω : 𝔹̄(x, r) ⊂ Ω}`. Since `u` is locally integrable, `Avg_r u` is continuous on `Ω_r`" (line 29).

Book-line map:
* lines 30-33 (the bound of the difference of the averages by `(ω_d r^d)⁻¹ ∫ |u| |1_{𝔹(x_n, r)} - 1_{𝔹(x, r)}|` and the
  dominated convergence theorem): `LscRepresentative.continuousAt_setAverage_ball`, for an integrable function, called
  through `LscRepresentative.continuousAt_eBallAvg`;
* FILL (line 29, "Since `u` is locally integrable"): the integral of line 31 is over a neighbourhood of `𝔹̄(x, r)`; there
  is `R' > r` with `𝔹̄(x, R') ⊂ Ω` (`Ω` is open), `u` is integrable on this compact subset of `Ω`, and for `x_n` near `x`
  the balls `𝔹(x_n, r)` are inside `𝔹̄(x, R')`: `continuousAt_setAverage_ball_of_locallyIntegrableOn`;
* line 29, the statement on `Ω_r`: `continuousOn_setAverage_ball`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.BallAverageContinuous

variable {d : ℕ}

/-- The remark after `d.ballaverage` (`chapter-continuous-potential-theory.tex`, 65beea4 lines 29-33) at one point of
`Ω_r`: for `u` locally integrable on the open set `Ω` and `𝔹̄(x, r) ⊂ Ω`, the function `y ↦ Avg_r u(y)` is continuous at
`x`. The book's proof (lines 30-33: the bound by `(ω_d r^d)⁻¹ ∫ |u| |1_{𝔹(x_n, r)} - 1_{𝔹(x, r)}|` and dominated
convergence) is `LscRepresentative.continuousAt_eBallAvg`. FILL (line 29, "Since `u` is locally integrable"): `Ω` open
gives `R' > r` with `𝔹̄(x, R') ⊂ Ω`, and `u` is integrable on this compact subset of `Ω`. -/
theorem continuousAt_setAverage_ball_of_locallyIntegrableOn (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω)
    {u : EucSpace d → ℝ} (hu : LocallyIntegrableOn u Ω) {r : ℝ} (hr : 0 < r) {x : EucSpace d}
    (hxr : closedBall x r ⊆ Ω) : ContinuousAt (fun y => ⨍ z in ball y r, u z) x := by
  obtain ⟨R', hrR', hxR'⟩ := AllBalls.exists_lt_closedBall_subset hΩ hr.le hxr
  have hint : IntegrableOn u (closedBall x R') := hu.integrableOn_compact_subset hxR' (isCompact_closedBall x R')
  have h := LscRepresentative.continuousAt_eBallAvg hd (u := fun y => (u y : EReal)) hrR'
    (by simpa only [EReal.toReal_coe] using hint)
  simpa only [eBallAvg, EReal.toReal_coe] using h

/-- The remark after `d.ballaverage` (`chapter-continuous-potential-theory.tex`, 65beea4 line 29): for `Ω ⊂ ℝ^d` open,
`u` locally integrable on `Ω` and `r > 0`, the function `Avg_r u` is continuous on `Ω_r = {x ∈ Ω : 𝔹̄(x, r) ⊂ Ω}`
(continuity at each point of `Ω_r`, `continuousAt_setAverage_ball_of_locallyIntegrableOn`). -/
theorem continuousOn_setAverage_ball (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → ℝ}
    (hu : LocallyIntegrableOn u Ω) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun x => ⨍ y in Metric.ball x r, u y) {x | x ∈ Ω ∧ Metric.closedBall x r ⊆ Ω} :=
  fun _ hx => (continuousAt_setAverage_ball_of_locallyIntegrableOn hd hΩ hu hr hx.2).continuousWithinAt

end LaplacianGrowth.Continuum.BallAverageContinuous
