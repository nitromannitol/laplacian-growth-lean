import LaplacianGrowth.Growth.ExternalDLA.ExercisesCapacityEnergy
import LaplacianGrowth.Book.Statements.ExternalDLAExercisesCapacity

/-!
# Exercises of `chapter-external-dla.tex` on capacity in dimension `d ≥ 3` (book pin `65beea4`)

Book statements `x.capacity-maximum` and `x.minimum-energy-capacity`, proved from the library
(`LaplacianGrowth/Growth/ExternalDLA/ExercisesCapacity.lean`, `ExercisesCapacityEnergy.lean`) on the routes of the
solutions (`chapter-solutions.tex` lines 3824-3836 and 3838-3855).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.capacity-maximum` (book lines 1364-1373, solution lines 3824-3836): `esc_K` satisfies the constraint with
equality by `eq:hd-last-exit`, and multiplying the constraint by `esc_K` and summing bounds every admissible total by
`cap(K)`. Library: `ExternalDLA.ExercisesCapacity.capacity_maximum`. -/
theorem x_capacity_maximum : Statement.x_capacity_maximum := by
  intro d hd K _
  exact ExternalDLA.ExercisesCapacity.capacity_maximum hd K

/-- `x.minimum-energy-capacity` (book lines 1375-1386, solution lines 3838-3855): `𝓘(μ) = ∑_n (μ, P^n μ)`, grouped
over the times `2j`, `2j+1` into nonnegative terms; the potential of `esc_K/cap(K)` is `1/cap(K)` on `K` (through the
library lemma `ExercisesCapacity.potential_zdEsc_eq_one` of `x.capacity-maximum`), so the cross term vanishes.
Library: `ExternalDLA.ExercisesCapacityEnergy.energy_nonneg`, `ExternalDLA.ExercisesCapacityEnergy.minimum_energy`. -/
theorem x_minimum_energy_capacity : Statement.x_minimum_energy_capacity := by
  intro d hd
  exact ⟨fun μ hμ => ExternalDLA.ExercisesCapacityEnergy.energy_nonneg hd μ hμ,
    fun K hK => ExternalDLA.ExercisesCapacityEnergy.minimum_energy hd K hK⟩

end LaplacianGrowth.Book
