import LaplacianGrowth.Growth.RotorAggregate.ExercisesDiscrepancy
import LaplacianGrowth.Growth.RotorAggregate.ExercisesDiscrepancyRandom
import LaplacianGrowth.Book.Statements.RotorAggregateExercisesDiscrepancy

/-!
# `chapter-rotor-router-single-source.tex`: exercises on the discrepancy of stacks

Book statements `x.sharing-discrepancy` and `x.stack-local-time` (pin `65beea4`), proved from the library
(`LaplacianGrowth.Growth.RotorAggregate.ExercisesDiscrepancy`, `…ExercisesDiscrepancyRandom`) on the routes of the
printed solutions (`chapter-solutions.tex` 3429-3471 and 3490-3512).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Stack LaplacianGrowth.RotorAggregate

/-- `x.sharing-discrepancy` (exercise RR 679-698, solution S 3430-3472): (a) `ExDisc.isGreatest_stackDisc_one`
(S 3431-3433); (b) `ExDisc.supDisc_rotor_le` (S 3435-3440: `eq:rotor-discrepancy-bound` and part (a)); (c) the two moments
`ExDiscRandom.integral_stackDisc`, `ExDiscRandom.integral_stackDisc_sq` (S 3442-3453) and the almost sure unboundedness
`ExDiscRandom.ae_not_bddAbove` (S 3453-3471, the central limit theorem). -/
theorem x_sharing_discrepancy : Statement.x_sharing_discrepancy := by
  intro d hd x
  refine ⟨fun ρ => ExDisc.isGreatest_stackDisc_one ρ x,
    fun ρ hper hinj ρ' => ExDisc.supDisc_rotor_le hd ρ x hper hinj ρ', ?_⟩
  intro Ω _ P _ ρ hmeas hind hunif y hy
  exact ⟨fun m _ => ⟨ExDiscRandom.integral_stackDisc ρ x y hmeas hunif hy m,
      ExDiscRandom.integral_stackDisc_sq ρ x y hmeas hd hind hunif hy m⟩,
    ExDiscRandom.ae_not_bddAbove ρ x y hmeas hunif hd hind hy⟩

/-- `x.stack-local-time` (exercise RR 710-730, solution S 3491-3513): `ExDisc.stack_local_time`, `p.HPgeneral` (its
library form `summationByParts_zd_finsum`) with `f = -2d 𝒢_A(·, z)`. The moves of the particles are made at sites of
`A`. -/
theorem x_stack_local_time : Statement.x_stack_local_time := by
  intro d hd A hA σ₀ hσ₀ ρ l hmoves hfin z hz
  refine ExDisc.stack_local_time hd hA σ₀ hσ₀ ρ l (fun x hx => ?_) hfin hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact (hmoves i hi).1

end LaplacianGrowth.Book
