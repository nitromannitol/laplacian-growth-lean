import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Inner and outer neighbourhoods, the Hausdorff distance and the inner-outer Hausdorff metric: definitions

`chapter-divisible-zd-scaling.tex` (book pin `65beea4`), exercises `x.innerouter-neighborhoods` (lines 846-861) and
`x.innerouter` (lines 873-900). The book works in `ℝ^d`; the definitions are written for a set of a metric space and
the statements of the exercises use them in `ℝ^d`.

* `innerNeighborhood A r` is `A_r = {x ∈ A : closedBall x r ⊆ A}`;
* `outerNeighborhood A r` is `A^r = {x : ball x r ∩ A ≠ ∅}` (Mathlib's open thickening:
  `outerNeighborhood_eq_thickening`);
* `hausdorffDistInf K L` is `d_H(K, L) = inf {r > 0 : K ⊆ L^r and L ⊆ K^r}`;
* `innerOuterDist A B` is `d_io(A, B) = inf {r > 0 : A_r ⊆ B ⊆ A^r and B_r ⊆ A ⊆ B^r}`.

The infima are infima of sets of real numbers; for nonempty bounded sets these sets are nonempty and bounded below by
`0` (see `hausdorffDistInf_eq_hausdorffSup` in `ExercisesInnerOuter.lean`, which identifies `d_H` with the maximum of
the two suprema of distances).
-/

namespace LaplacianGrowth

variable {X : Type*} [PseudoMetricSpace X]

/-- The inner `r`-neighborhood `A_r = {x ∈ A : closedBall x r ⊆ A}` (65beea4 line 855). -/
def innerNeighborhood (A : Set X) (r : ℝ) : Set X := {x | x ∈ A ∧ Metric.closedBall x r ⊆ A}

/-- The outer `r`-neighborhood `A^r = {x : ball x r ∩ A ≠ ∅}` (65beea4 line 857). -/
def outerNeighborhood (A : Set X) (r : ℝ) : Set X := {x | (Metric.ball x r ∩ A).Nonempty}

/-- Sanity (`innerNeighborhood`): `A_r ⊆ A`. -/
theorem innerNeighborhood_subset (A : Set X) (r : ℝ) : innerNeighborhood A r ⊆ A := fun _ h => h.1

/-- Sanity (`outerNeighborhood`): `A^r` is Mathlib's open thickening of `A`, the set of points at distance `< r` from
a point of `A`. -/
theorem outerNeighborhood_eq_thickening (A : Set X) (r : ℝ) : outerNeighborhood A r = Metric.thickening r A := by
  ext x
  rw [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨z, hz, hzA⟩
    exact ⟨z, hzA, by rw [dist_comm]; exact Metric.mem_ball.1 hz⟩
  · rintro ⟨z, hzA, hz⟩
    exact ⟨z, Metric.mem_ball.2 (by rw [dist_comm]; exact hz), hzA⟩

/-- Sanity (`outerNeighborhood`): `A ⊆ A^r` for `r > 0`. -/
theorem subset_outerNeighborhood (A : Set X) {r : ℝ} (hr : 0 < r) : A ⊆ outerNeighborhood A r := by
  rw [outerNeighborhood_eq_thickening]
  exact Metric.self_subset_thickening hr A

/-- The Hausdorff distance `d_H(K, L) = inf {r > 0 : K ⊆ L^r and L ⊆ K^r}` (65beea4 lines 875-880). -/
noncomputable def hausdorffDistInf (K L : Set X) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ K ⊆ outerNeighborhood L r ∧ L ⊆ outerNeighborhood K r}

/-- The inner-outer Hausdorff metric `d_io(A, B) = inf {r > 0 : A_r ⊆ B ⊆ A^r and B_r ⊆ A ⊆ B^r}` (65beea4 lines
882-888). -/
noncomputable def innerOuterDist (A B : Set X) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ (innerNeighborhood A r ⊆ B ∧ B ⊆ outerNeighborhood A r) ∧
    (innerNeighborhood B r ⊆ A ∧ A ⊆ outerNeighborhood B r)}

/-- Sanity (`hausdorffDistInf`): `d_H(K, K) = 0`. -/
theorem hausdorffDistInf_self (K : Set X) : hausdorffDistInf K K = 0 := by
  have h : {r : ℝ | 0 < r ∧ K ⊆ outerNeighborhood K r ∧ K ⊆ outerNeighborhood K r} = Set.Ioi 0 := by
    ext r
    exact ⟨fun h => h.1, fun h => ⟨h, subset_outerNeighborhood K h, subset_outerNeighborhood K h⟩⟩
  rw [hausdorffDistInf, h, csInf_Ioi]

/-- Sanity (`innerOuterDist`): `d_io(A, A) = 0`. -/
theorem innerOuterDist_self (A : Set X) : innerOuterDist A A = 0 := by
  have h : {r : ℝ | 0 < r ∧ (innerNeighborhood A r ⊆ A ∧ A ⊆ outerNeighborhood A r) ∧
      (innerNeighborhood A r ⊆ A ∧ A ⊆ outerNeighborhood A r)} = Set.Ioi 0 := by
    ext r
    exact ⟨fun h => h.1, fun h => ⟨h, ⟨innerNeighborhood_subset A r, subset_outerNeighborhood A h⟩,
      ⟨innerNeighborhood_subset A r, subset_outerNeighborhood A h⟩⟩⟩
  rw [innerOuterDist, h, csInf_Ioi]

end LaplacianGrowth
