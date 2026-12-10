import LaplacianGrowth.Growth.DivisibleScaling.ExercisesInnerOuter

/-!
# The example for the inner-outer Hausdorff metric

Exercise `x.innerouter-example` of `chapter-divisible-zd-scaling.tex`; the solution is in `chapter-solutions.tex`,
lines 3215-3227 (book pin `65beea4`): `A = 𝔹(0, 1)` and `B = A ∖ {0}` have `d_H(closure A, closure B) = 0` and
`d_io(A, B) = 1`.
-/

open Metric

namespace LaplacianGrowth

/-! ### `x.innerouter-example` -/

section Example

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- A nonzero vector of norm less than `ε` and less than `1`. -/
theorem exIO_exists_small {ε : ℝ} (hε : 0 < ε) : ∃ w : E, w ≠ 0 ∧ ‖w‖ < ε ∧ ‖w‖ < 1 := by
  have hm : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨w, hw⟩ := exists_norm_eq E (c := min ε 1 / 2) (by linarith)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hw
    linarith
  · rw [hw]
    linarith [min_le_left ε 1]
  · rw [hw]
    linarith [min_le_right ε 1]

/-- Solution line 3217: for `A = 𝔹(0, 1)` and `B = A ∖ {0}`, `closure A = closure B`. -/
theorem exIO_closure_punctured :
    closure (ball (0 : E) 1 \ {0}) = closure (ball (0 : E) 1) := by
  refine Set.Subset.antisymm (closure_mono Set.sdiff_subset) (closure_minimal ?_ isClosed_closure)
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, hw0, hwε, hw1⟩ := exIO_exists_small (E := E) hε
    refine ⟨w, ⟨mem_ball.2 ?_, hw0⟩, ?_⟩
    · rw [dist_zero_right]
      exact hw1
    · rw [dist_zero_left]
      exact hwε
  · have hxB : x ∈ ball (0 : E) 1 \ {0} := ⟨hx, hx0⟩
    exact subset_closure hxB

omit [NormedSpace ℝ E] [Nontrivial E] in
/-- Solution line 3220: with `F = closure A` the closed unit ball, `F ∖ A = ∂A` is the unit sphere. -/
theorem exIO_closedBall_diff_ball : closedBall (0 : E) 1 \ ball (0 : E) 1 = sphere (0 : E) 1 := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ‖x‖ ≤ 1 := by simpa using h1
    have h2' : ¬ ‖x‖ < 1 := fun hlt => h2 (by simpa using hlt)
    exact mem_sphere_zero_iff_norm.2 (le_antisymm h1' (not_lt.1 h2'))
  · intro hx
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    refine ⟨by simpa using hn.le, fun h => ?_⟩
    have hlt : ‖x‖ < 1 := by simpa using h
    linarith

omit [NormedSpace ℝ E] [Nontrivial E] in
/-- Solution line 3222: `F ∖ B = ∂A ∪ {0}`. -/
theorem exIO_closedBall_diff_punctured :
    closedBall (0 : E) 1 \ (ball (0 : E) 1 \ {0}) = insert 0 (sphere (0 : E) 1) := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ‖x‖ ≤ 1 := by simpa using h1
    by_cases hx : x = 0
    · exact Or.inl hx
    · have h2' : ¬ ‖x‖ < 1 := fun hlt => h2 ⟨by simpa using hlt, hx⟩
      exact Or.inr (mem_sphere_zero_iff_norm.2 (le_antisymm h1' (not_lt.1 h2')))
  · rintro (hx | hx)
    · rw [hx]
      exact ⟨by simp, fun h => h.2 (Set.mem_singleton 0)⟩
    · have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
      refine ⟨by simpa using hn.le, fun h => ?_⟩
      have hlt : ‖x‖ < 1 := by simpa using h.1
      linarith

/-- Solution lines 3224-3225: the Hausdorff distance (`eq:hausdorff-distance-formula`) between `∂A` and `∂A ∪ {0}`
is `1`: the origin is at distance `1` from the unit sphere and every other point of either set is in both. -/
theorem exIO_hausdorffSup_sphere :
    hausdorffSup (sphere (0 : E) 1) (insert 0 (sphere (0 : E) 1)) = 1 := by
  have hS : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  refine le_antisymm ?_ ?_
  · refine exIO_hausdorffSup_le zero_le_one (fun x hx => ?_) (fun x hx => ?_)
    · rw [infDist_zero_of_mem (Set.mem_insert_of_mem _ hx)]
      exact zero_le_one
    · rcases hx with hx | hx
      · obtain ⟨e, he⟩ := hS
        rw [hx]
        exact (infDist_le_dist_of_mem he).trans
          ((dist_zero_left e).le.trans (mem_sphere_zero_iff_norm.1 he).le)
      · rw [infDist_zero_of_mem hx]
        exact zero_le_one
  · have h1 : infDist (0 : E) (sphere (0 : E) 1)
        ≤ hausdorffSup (insert 0 (sphere (0 : E) 1)) (sphere (0 : E) 1) :=
      exIO_infDist_le_hausdorffSup (isBounded_sphere.insert 0) hS (Set.mem_insert _ _)
    have h2 : (1 : ℝ) ≤ infDist (0 : E) (sphere (0 : E) 1) :=
      (le_infDist hS).2 fun y hy => ((dist_zero_left y).trans (mem_sphere_zero_iff_norm.1 hy)).ge
    rw [hausdorffSup_comm]
    exact h2.trans h1

/-- `x.innerouter-example` (solution lines 3216-3226): `A = 𝔹(0, 1)` and `B = A ∖ {0}` are nonempty bounded open sets
with `closure A = closure B`, so `d_H(closure A, closure B) = 0`, and, taking `F` the closed unit ball (`closure A`)
in the formula of `x.innerouter`, `d_io(A, B) = max {0, 1} = 1`. -/
theorem exIO_example [ProperSpace E] :
    (ball (0 : E) 1 \ {0}).Nonempty ∧ IsOpen (ball (0 : E) 1 \ {0}) ∧
      hausdorffDistInf (closure (ball (0 : E) 1)) (closure (ball (0 : E) 1 \ {0})) = 0 ∧
      innerOuterDist (ball (0 : E) 1) (ball (0 : E) 1 \ {0}) = 1 := by
  obtain ⟨w, hw0, -, hw1⟩ := exIO_exists_small (E := E) one_pos
  have hBne : (ball (0 : E) 1 \ {0}).Nonempty := ⟨w, mem_ball.2 (by rw [dist_zero_right]; exact hw1), hw0⟩
  have hB : IsOpen (ball (0 : E) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hcl : hausdorffDistInf (closure (ball (0 : E) 1)) (closure (ball (0 : E) 1 \ {0})) = 0 := by
    rw [exIO_closure_punctured]
    exact hausdorffDistInf_self _
  have hS : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hform := innerOuterDist_eq_max (F := closedBall (0 : E) 1) isOpen_ball
    ⟨0, mem_ball_self one_pos⟩ isBounded_ball hB hBne (isBounded_ball.subset Set.sdiff_subset)
    (isCompact_closedBall 0 1) ball_subset_closedBall (Set.sdiff_subset.trans ball_subset_closedBall)
  rw [hcl, exIO_closedBall_diff_ball, exIO_closedBall_diff_punctured,
    hausdorffDistInf_eq_hausdorffSup hS (Set.insert_nonempty _ _) isBounded_sphere (isBounded_sphere.insert 0),
    exIO_hausdorffSup_sphere] at hform
  exact ⟨hBne, hB, hcl, hform.trans (max_eq_right zero_le_one)⟩

end Example

end LaplacianGrowth
