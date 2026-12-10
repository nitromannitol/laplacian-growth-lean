import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesExit
import LaplacianGrowth.Potential.ExercisesExitTailsUpper
import LaplacianGrowth.Potential.ExercisesExitInfinite
import LaplacianGrowth.Potential.ExercisesExitLine
import LaplacianGrowth.Potential.ExercisesExitVolumeGreen
import LaplacianGrowth.Potential.ExercisesExitTimeChangeHalfspace
import LaplacianGrowth.Potential.ExercisesExitTimeChangeSubspaces

/-!
# Exercises of the chapter on discrete potential theory on exit times and conditioning: proofs

Proofs of the statements of `LaplacianGrowth.Book.Statements.DiscretePotentialExercisesExit`, each on the route of its
solution in `chapter-solutions.tex` (book pin `65beea4`):

* `x_ball_exit_tails` (solution lines 1832-1844): `ExercisesExitTails`, `ExercisesExitTailsUpper`.
* `x_exit_time_volume` (solution lines 2474-2488): `ExercisesExitVolume`, `ExercisesExitVolumeGreen`.
* `x_infiniteexit` (solution lines 1846-1859, part (b) only; part (a) FILL): `ExercisesExitInfinite`,
  `ExercisesExitLine`.
* `x_halfspace_conditioning` (solution lines 1861-1869) and `x_coordinate_subspaces` (solution lines 1889-1894): the time
  change to the last coordinates `ExercisesExitTimeChange`, `ExercisesExitTimeChangeLaw`, `ExercisesExitTimeChangeWalk`,
  then `ExercisesExitTimeChangeHalfspace` and `ExercisesExitTimeChangeSubspaces`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- Exercise `x.ball-exit-tails` (solution lines 1832-1844): the first bound is `ExercisesExit.prob_exit_le` (lines
1833-1839), the second `ExercisesExit.prob_gt_le` (lines 1839-1843), and the exponential moment
`ExercisesExit.lintegral_exp_le` (line 1843). -/
theorem x_ball_exit_tails : Statement.x_ball_exit_tails := fun _ hd =>
  ⟨fun _ hR _ hr => ⟨ExercisesExit.prob_exit_le hd hR hr, fun _ hx => ExercisesExit.prob_gt_le hd hR hr hx⟩,
    fun _ hθ => ExercisesExit.lintegral_exp_le hd hθ⟩

/-- Exercise `x.exit-time-volume` (solution lines 2474-2488): the bound on the mean is
`ExercisesExit.expHitTime_le_volume` (`d = 2`, lines 2482-2486; `d ≥ 3`, lines 2477-2482), the tail follows from it as in
`x.ball-exit-tails` (`ExercisesExit.tail_of_exp_volume`, lines 2475-2476), and balls attain the scale by `l.ballexittime`
(`ExercisesExit.ball_expHitTime_ge`, lines 2486-2487). -/
theorem x_exit_time_volume : Statement.x_exit_time_volume := fun d hd => by
  obtain ⟨C, hC, hE⟩ := ExercisesExit.expHitTime_le_volume hd
  obtain ⟨c', hc', hball⟩ := ExercisesExit.ball_expHitTime_ge (d := d) (by omega)
  refine ⟨C, Real.log 2 / (2 * C + 1), hC, div_pos (Real.log_pos (by norm_num)) (by positivity),
    fun A hA x hx => ⟨hE A hA x hx, fun t ht => ?_⟩, c', hc', hball⟩
  exact ExercisesExit.tail_of_exp_volume (by omega) hC A hA (fun y hy => hE A hA y hy) hx ht

/-- Exercise `x.infiniteexit`. Part (a) has no printed solution and is proved by the argument of `l.exitharmonic`
(FILL, `ExercisesExit.infiniteexit_a`); part (b) follows solution lines 1846-1859 (`ExercisesExit.infiniteexit_b`:
the line `ℤ × {0} ⊂ ℤ²` with boundary values `4^{|k|}`; the exit time from the line is geometric with mean two,
`ExercisesExit.prob_line_gt`, `ExercisesExit.line_expHitTime_eq`). -/
theorem x_infiniteexit : Statement.x_infiniteexit :=
  ⟨fun _ hd A _ hfin h₀ hb => ExercisesExit.infiniteexit_a hd A hfin h₀ hb, ExercisesExit.infiniteexit_b⟩

/-- Exercise `x.halfspace-conditioning` (solution lines 1861-1869): the transition probabilities are
`TimeChange.ph_nonneg`, `TimeChange.ph_sum` and the stated values (line 1862); the conditioned walk follows a path with
the probability `TimeChange.halfspace_conditioning` (lines 1862-1868: `x.optional.stopping.simple`(a) for the last
coordinate at the times when it changes, the Markov property at time `n`, and `eq:h-telescoping`). -/
theorem x_halfspace_conditioning : Statement.x_halfspace_conditioning := fun _ hd =>
  ⟨fun x hx => ⟨fun k => TimeChange.ph_nonneg hd x hx k, TimeChange.ph_sum hd x hx,
      fun j hj => ⟨TimeChange.ph_add_single_lt hd x hx j hj, TimeChange.ph_sub_single_lt hd x hx j hj⟩,
      TimeChange.ph_add_last hd x, TimeChange.ph_sub_last hd x⟩,
    fun n γ h1 hadj => TimeChange.halfspace_conditioning hd n γ h1 hadj⟩

/-- Exercise `x.coordinate-subspaces` (solution lines 1889-1894): the last `d - k` coordinates at the times when they
change are simple random walk in `ℤ^{d-k}` (`TimeChange.map_PhiSeq`, `TimeChange.proj_walkPath`), and `l.polya` gives
`TimeChange.subspace_infinite` (`d - k ≤ 2`) and `TimeChange.subspace_finite` (`d - k ≥ 3`). -/
theorem x_coordinate_subspaces : Statement.x_coordinate_subspaces := fun _ _ hk x =>
  ⟨fun h2 => TimeChange.subspace_infinite hk h2 x, fun h3 => TimeChange.subspace_finite hk h3 x⟩

end LaplacianGrowth.Book
