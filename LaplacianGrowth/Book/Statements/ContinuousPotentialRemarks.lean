import LaplacianGrowth.Continuum.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Statements: two remarks and a corollary of `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

The three items of the body that have no `\label`: the remark after `d.ballaverage` (line 28), the remark on the
punctured disk (line 442) and the corollary after `t.harnack` (line 927). Objects of `LaplacianGrowth/Continuum/Basic.lean`,
as in `Book/Statements/ContinuousPotential.lean`.
-/

open MeasureTheory

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- Unlabelled remark, `chapter-continuous-potential-theory.tex` line 28 (after `d.ballaverage`; 65beea4 line 29): "Write
`Ω_r ≔ {x ∈ Ω : 𝔹̄(x, r) ⊂ Ω}`. Since `u` is locally integrable, `Avg_r u` is continuous on `Ω_r`." Here `Ω ⊂ ℝ^d` is
open and `u` is locally integrable on `Ω`, the setting of `d.ballaverage` (lines 19-20).
Readings: `Avg_r u(x)` is Mathlib's average over the open ball (`d_ballaverage`), for `r > 0`; "locally integrable on
`Ω`" is Mathlib's `LocallyIntegrableOn u Ω` (integrable near each point of `Ω`, within `Ω`); "continuous on `Ω_r`" is
`ContinuousOn` (the set `Ω_r` is open, so this is continuity at each of its points). The average of a function that is
not integrable on the ball is not read: the closed ball is a compact subset of `Ω`. -/
def rem_after_d_ballaverage : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → ℝ, LocallyIntegrableOn u Ω →
    ∀ r : ℝ, 0 < r →
      ContinuousOn (fun x => ⨍ y in Metric.ball x r, u y) {x | x ∈ Ω ∧ Metric.closedBall x r ⊆ Ω}

/-- Unlabelled remark, `chapter-continuous-potential-theory.tex` line 442 (65beea4 line 443): "on the punctured disk
`𝔹(0, 1) ∖ {0}` in `ℝ²`, no solution takes the value `0` on the unit circle and `1` at the origin." A solution of the
Dirichlet problem (lines 434-439) on the bounded open set `Ω` with boundary values `F` is a function `h` continuous on
`Ω̄`, harmonic in `Ω`, with `h = F` on `∂Ω`.
Readings: `ℝ²` is `EucSpace 2`; harmonic is the mean value property `IsMVHarmonicOn` (`d.harmonic`; the same as
`Δ h = 0` by the bridge of line 375); `Ω̄` is written `closure (𝔹(0, 1) ∖ {0})` (it is the closed unit disk), and `∂Ω` is
the unit circle together with the origin, on which the two boundary conditions are written separately. -/
def rem_dirichlet_punctured_disk : Prop :=
  ¬ ∃ h : EucSpace 2 → ℝ, ContinuousOn h (closure (Metric.ball (0 : EucSpace 2) 1 \ {0})) ∧
    IsMVHarmonicOn (Metric.ball (0 : EucSpace 2) 1 \ {0}) h ∧
    (∀ x ∈ Metric.sphere (0 : EucSpace 2) 1, h x = 0) ∧ h 0 = 1

/-- Unlabelled corollary, `chapter-continuous-potential-theory.tex` line 927 (after `t.harnack`; 65beea4 line 928):
"Every nonnegative harmonic function on `ℝ^d` is constant." The book leaves the proof to exercise `x.nonnegharmonic`
(line 2597; solution in `chapter-solutions.tex`, lines 1011-1022).
Readings: `d ≥ 1` and harmonic on `ℝ^d` is `IsMVHarmonicOn Set.univ`, as in `t_harnack`; constant is `h x = h y` for
all `x`, `y`. -/
def cor_after_t_harnack : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ h : EucSpace d → ℝ, (∀ x, 0 ≤ h x) → IsMVHarmonicOn Set.univ h → ∀ x y, h x = h y

end LaplacianGrowth.Book.Statement
