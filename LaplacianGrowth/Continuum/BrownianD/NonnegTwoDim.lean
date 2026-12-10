import LaplacianGrowth.Continuum.BrownianD.NonnegTwoDimExit
import LaplacianGrowth.Continuum.BrownianD.SuperharmonicSupermartingale

/-!
# `l.superharmonic-nonnegative-two-dimensions` deduced by Brownian motion (the second part of the exercise)

Solution of `x.brownian-motion-superharmonic-nonnegative`, `chapter-solutions.tex` (pin 65beea4), lines 1346-1375,
"and deduce `l.superharmonic-nonnegative-two-dimensions` from neighborhood recurrence of planar Brownian motion".
This file puts the steps together, in the printed order:

* Lines 1346-1365, continuous `u`: `hitLowerBound_of_continuous`. Fix `x ≠ y` and `0 < δ < |x-y| < R`. The stopping time
  of lines 1348-1350 is the exit time of the annulus `A = 𝔹(y,R) ∖ 𝔹̄(y,δ)` (`NonnegTwoDimAnnulus`). The first
  assertion of the exercise (`SuperMart.supermartingale_stoppedProcess_indicator`, for `D = A`, `U = ℝ²`,
  `f = u`) makes `u(Z_{t∧τ_{∂A}})` a supermartingale. `τ` is almost surely finite (lines 1350-1355,
  `ae_exit_ne_top`, `NonnegTwoDimExit`). Bounded convergence and `u ≥ 0` (lines 1355-1365,
  `hitLowerBound_of_supermartingale`) give `u(x) ≥ min_{𝔹̄(y,δ)} u · P_x{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}`.
* Lines 1366-1368: `eq_of_continuous` (neighborhood recurrence, `δ ↓ 0`, symmetry; `NonnegTwoDimRecurrence`).
* Lines 1368-1375, general `u`: `exists_ae_eq_const_by_brownian` (the lower semicontinuous representative and its local
  averages, `exists_ae_eq_const_of_continuous_case`). Its statement is the body of the frozen
  `Statement.l_superharmonic_nonnegative_two_dimensions` (`Book/Statements/ContinuousPotential.lean` line 279).
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.BrownianD

/-- Lines 1346-1365, for continuous `u`: if `u` is continuous, nonnegative and superharmonic on `ℝ²` and `x ≠ y`,
then for `0 < δ < |x-y| < R` and every Brownian motion from `x`,
`u(x) ≥ min_{𝔹̄(y,δ)} u · P_x{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}`. (`x ≠ y` is printed at line 1347; it also follows from
`δ < |x-y|`, so the proof does not use it.) The first assertion for the annulus
`A = 𝔹(y,R) ∖ 𝔹̄(y,δ)` (a bounded domain: `isOpen_annulus`, `isConnected_annulus`, `isBounded_annulus`; `U = ℝ²`),
the finiteness of the exit time `τ` of `𝔹(y,R)` (`ae_exit_ne_top`), then `hitLowerBound_of_supermartingale`. -/
theorem hitLowerBound_of_continuous {u : EucSpace 2 → ℝ} (hu : Continuous u) (hu0 : ∀ z, 0 ≤ u z)
    (hsup : IsSuperharmonicOn (univ : Set (EucSpace 2)) (fun z => (u z : EReal))) {x y : EucSpace 2}
    (_hxy : x ≠ y) : HitLowerBound u x y := by
  intro δ R hδ hδx hxR Ω _ P _ Z hZ hm hc
  have hx : x ∈ annulus y δ R := mem_annulus.2 ⟨hδx, hxR⟩
  have hxb : x ∈ ball y R := mem_ball.2 (by rwa [dist_eq_norm])
  have hS := SuperMart.supermartingale_stoppedProcess_indicator (d := 2) (by norm_num) isOpen_annulus
    (isConnected_annulus hδ.le (hδx.trans hxR)) isBounded_annulus isOpen_univ (subset_univ _) hu.continuousOn hsup
    hx hZ hm hc
  exact hitLowerBound_of_supermartingale hu hu0 hδx hxR hZ hm hc hS (ae_exit_ne_top hZ hm hc hxb)

/-- Lines 1346-1368: a continuous, nonnegative superharmonic function on `ℝ²` is constant
(`eq_of_hitLowerBound`: neighborhood recurrence, `R → ∞`, `δ ↓ 0`, symmetry). -/
theorem eq_of_continuous {u : EucSpace 2 → ℝ} (hu : Continuous u) (hu0 : ∀ z, 0 ≤ u z)
    (hsup : IsSuperharmonicOn (univ : Set (EucSpace 2)) (fun z => (u z : EReal))) (x y : EucSpace 2) :
    u x = u y :=
  eq_of_hitLowerBound hu (fun _ _ hxy => hitLowerBound_of_continuous hu hu0 hsup hxy) x y

/-- `l.superharmonic-nonnegative-two-dimensions` deduced by Brownian motion (solution lines 1346-1375): if `u ≥ 0` is
superharmonic in `ℝ²`, then `u` is a real constant almost everywhere. This is the body of the frozen
`Statement.l_superharmonic_nonnegative_two_dimensions`. The general case (lines 1368-1375,
`exists_ae_eq_const_of_continuous_case`) applied with the continuous case (lines 1346-1368, `eq_of_continuous`). -/
theorem exists_ae_eq_const_by_brownian :
    ∀ u : EucSpace 2 → EReal, (∀ x, 0 ≤ u x) → IsSuperharmonicOn (Set.univ : Set (EucSpace 2)) u →
      ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure (EucSpace 2)), u x = c :=
  fun _ hu0 hsup => exists_ae_eq_const_of_continuous_case hu0 hsup fun _ hv hv0 hvs => eq_of_continuous hv hv0 hvs

end LaplacianGrowth.Continuum.BrownianD
