import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesPlanar
import LaplacianGrowth.Potential.ExercisesPlanarSummability
import LaplacianGrowth.Potential.ExercisesPlanarHalfplaneLimit
import LaplacianGrowth.Potential.ExercisesPlanarAvoidanceLimit

/-!
# Exercises of `chapter-discrete-potential-theory.tex`: the half-plane kernel, summability of powers of the Green function

Proofs of the statements of `LaplacianGrowth/Book/Statements/DiscretePotentialExercisesPlanar.lean` (book pin `65beea4`),
on the routes of the printed solutions (`chapter-solutions.tex`); the steps are library lemmas in
`LaplacianGrowth/Potential/ExercisesPlanar*.lean`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.harmonic.halfplane` (solution `chapter-solutions.tex` lines 2383-2441): (a) optional stopping of the bounded
function `v`, harmonic where `y ≥ 1` (`ExercisesPlanarHalfplane.exitProb_eq`); (b) `p(0, 1) = a(0, 2) = 1 - 2/π`
(`ExercisesPlanarHalfplane.exitProb_zero_one`); (c) translation invariance, (a), `t.greenasymp` and the mean value theorem
(`ExercisesPlanarHalfplane.hitProb_asymp`); (d) translation invariance, (c), a Riemann sum and the derivative of arctan
(`ExercisesPlanarHalfplane.exitInterval_tendsto`). -/
theorem x_harmonic_halfplane : Statement.x_harmonic_halfplane := by
  refine ⟨fun z hz => ?_, ExercisesPlanarHalfplane.exitProb_zero_one,
    fun K hK hK0 => ExercisesPlanarHalfplane.hitProb_asymp K hK hK0,
    fun w hw k m hkm t₁ t₂ ht => ExercisesPlanarHalfplane.exitInterval_tendsto w hw k m hkm t₁ t₂ ht⟩
  have h := ExercisesPlanarHalfplane.exitProb_eq z hz
  have hp : z + ExercisesFLattice.north = ![z 0, z 1 + 1] := by
    ext l; fin_cases l <;> simp [ExercisesFLattice.north]
  have hm : z - ExercisesFLattice.north = ![z 0, z 1 - 1] := by
    ext l; fin_cases l <;> simp [ExercisesFLattice.north]
  rw [hp, hm] at h
  exact h

/-- `x.planar-avoidance` (solution `chapter-solutions.tex` lines 2443-2457): `2a(x) = 𝒢_{ℤ²∖{0}}(x, x) > 0` and `Δa = δ_0`
give a walk on `ℤ² ∖ {0}` (`ExercisesPlanarAvoidance.sum_prob`, `prob_zero`); by `eq:h-telescoping` its expected number of
visits to `x` is `8a(x) < ∞` (`hasSum_visits`), so it is transient (`return_lt_one`); optional stopping of `a` and
`t.greenasymp` give `h_R(y)/h_R(x) → a(y)/a(x)`, and `eq:h-telescoping` with `h = h_R` gives the convergence
(`ExercisesPlanarAvoidanceLimit.cond_tendsto`). -/
theorem x_planar_avoidance : Statement.x_planar_avoidance :=
  ⟨fun x hx => ⟨fun _ => ExercisesPlanarAvoidance.prob_nonneg _ _, ExercisesPlanarAvoidance.sum_prob x hx,
      ExercisesPlanarAvoidance.prob_zero x⟩,
    ExercisesPlanarAvoidance.hasSum_visits, ExercisesPlanarAvoidance.return_lt_one,
    fun n γ h0 hadj => ExercisesPlanarAvoidanceLimit.cond_tendsto n γ h0 hadj⟩

/-- `x.alpha-green-summability` (solution `chapter-solutions.tex` lines 2460-2472): `𝒢(x) ≍ |x|^{2-d}` by `t.greenasymp`,
the dyadic annuli of the sup norm contribute `≍ 2^{k(d - α(d-2))}`, and the geometric series diverges iff
`α ≤ d/(d-2)` (`ExercisesPlanarSummability.tsum_green_rpow_eq_top_iff`); the thresholds `5/3` and `3/2` are `d/(d-2)` at
`d = 5, 6`. -/
theorem x_alpha_green_summability : Statement.x_alpha_green_summability := by
  refine ⟨fun d hd α hα => ExercisesPlanarSummability.tsum_green_rpow_eq_top_iff hd hα, fun α hα h => ?_,
    fun α hα h => ?_⟩
  · refine (ExercisesPlanarSummability.tsum_green_rpow_eq_top_iff (by norm_num) hα).2 ?_
    norm_num
    linarith
  · refine (ExercisesPlanarSummability.tsum_green_rpow_eq_top_iff (by norm_num) hα).2 ?_
    norm_num
    linarith

end LaplacianGrowth.Book
