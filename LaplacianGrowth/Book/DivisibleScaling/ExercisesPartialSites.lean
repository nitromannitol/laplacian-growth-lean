import LaplacianGrowth.Book.Statements.DivisibleScalingExercisesPartialSites
import LaplacianGrowth.Divisible.PartialSites.Main

/-!
# Exercise of `chapter-divisible-zd-scaling.tex`: point sources with no partially filled sites

Proposed addition of December 2026. Proofs of the statements of
`LaplacianGrowth/Book/Statements/DivisibleScalingExercisesPartialSites.lean`. Library:
`LaplacianGrowth/Divisible/PartialSites/`.
-/

namespace LaplacianGrowth.Book

/-- `x_no_partial_sites_new_a`. Library: `PartialSites.classification`. -/
theorem x_no_partial_sites_new_a : Statement.x_no_partial_sites_new_a :=
  fun _d => PartialSites.classification

/-- `x_no_partial_sites_new_a_small`. Library: `PartialSites.smallMass`. -/
theorem x_no_partial_sites_new_a_small : Statement.x_no_partial_sites_new_a_small :=
  fun _d => PartialSites.smallMass

/-- `x_no_partial_sites_new_b`. Library: `PartialSites.extremalSite`. -/
theorem x_no_partial_sites_new_b : Statement.x_no_partial_sites_new_b :=
  fun _d => PartialSites.extremalSite

/-- `x_no_partial_sites_new_b_count`. Library: `PartialSites.atLeast`. -/
theorem x_no_partial_sites_new_b_count : Statement.x_no_partial_sites_new_b_count :=
  fun _d => PartialSites.atLeast

/-- `x_no_partial_sites_new_c`. Library: `PartialSites.equalitySites`. -/
theorem x_no_partial_sites_new_c : Statement.x_no_partial_sites_new_c :=
  fun _d => PartialSites.equalitySites

/-- `x_no_partial_sites_new_c_count`. Library: `PartialSites.equality`. -/
theorem x_no_partial_sites_new_c_count : Statement.x_no_partial_sites_new_c_count :=
  fun _d => PartialSites.equality

/-- `x_no_partial_sites_new_c_odometer`. Library: `PartialSites.equalityOdometer`. -/
theorem x_no_partial_sites_new_c_odometer : Statement.x_no_partial_sites_new_c_odometer :=
  fun _d => PartialSites.equalityOdometer

/-- `x_no_partial_sites_new_sequences`. Library: `PartialSites.thoroughExists`. -/
theorem x_no_partial_sites_new_sequences : Statement.x_no_partial_sites_new_sequences :=
  fun _d => PartialSites.thoroughExists

/-- `x_no_partial_sites_new_finite`. Library: `PartialSites.stabilizes`. -/
theorem x_no_partial_sites_new_finite : Statement.x_no_partial_sites_new_finite :=
  fun _d => PartialSites.stabilizes

end LaplacianGrowth.Book
