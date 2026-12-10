import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesGrowth
import LaplacianGrowth.Potential.ExercisesGrowthPoly
import LaplacianGrowth.Potential.ExercisesGrowthCapacity
import LaplacianGrowth.Potential.ExercisesGrowthRecurrentSum

/-!
# `chapter-discrete-potential-theory.tex`: exercises on functions of polynomial growth, recurrent graphs and the planar capacity

Book statements `x.periodiclaplacian`, `x.Laplacianpoly`, `x.vanishing-sum-recurrent` and `x.planar-capacity-increment` (book pin `65beea4`), proved
from the library (`LaplacianGrowth.Potential.ExercisesGrowthPoly`, `ExercisesGrowthCapacity`, `ExercisesGrowthRecurrent`, `ExercisesGrowthExcursion`,
`ExercisesGrowthRecurrentSum`), on the routes of the solutions in `chapter-solutions.tex`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.periodiclaplacian` (solution lines 2577-2588): `x.quadraticplusperiodic` for `Δ^∙ u`, then `t.polynomialgrowth` for `h = u - F - c |x|²`
(`ExercisesGrowth.exists_periodic_add_poly`). -/
theorem x_periodiclaplacian : Statement.x_periodiclaplacian :=
  fun _ hd u hgrow hper => ExercisesGrowth.exists_periodic_add_poly hd u hgrow hper

/-- `x.Laplacianpoly` (solution lines 2590-2599): `t.polynomialgrowth` if `Δ^∙ f = 0`; otherwise a polynomial `F` with `Δ^∙ F = Δ^∙ f` by `l.dimension` and
rank-nullity, and `t.polynomialgrowth` for `f - F` (`ExercisesGrowth.isPoly_of_laplacian_poly`). -/
theorem x_Laplacianpoly : Statement.x_Laplacianpoly :=
  fun _ hd f hgrow hq => ExercisesGrowth.isPoly_of_laplacian_poly hd f hgrow hq

/-- `x.planar-capacity-increment` (solution lines 2726-2739): `ℋ_K` and `ℋ_L` are probability measures with constant potentials
(`l.external-harmonic-measure-exists` (a), `ExternalHarmonicMeasure.part_a`), and the identity, the sign and the case `L = K ∪ {z}` are
`ExercisesGrowth.capacity_increment`. -/
theorem x_planar_capacity_increment : Statement.x_planar_capacity_increment := by
  intro K L hK hKL z₀ hz₀ z₁ hz₁ U hU
  obtain ⟨-, hνK, -⟩ := ExternalHarmonicMeasure.part_a K hK
  obtain ⟨-, hνL, -⟩ := ExternalHarmonicMeasure.part_a L (hK.mono hKL)
  exact ExercisesGrowth.capacity_increment K L hKL hνK hνL hz₀ hz₁ hU

/-- `x.vanishing-sum-recurrent` (solution lines 2623-2680): (a) optional stopping at the hitting time of `v`
(`ExercisesGrowth.const_of_harmonic_off_vertex`); (b) the return to `K`, the reversal of excursions and the final sum
(`ExercisesGrowth.sum_laplacian_eq_zero`). -/
theorem x_vanishing_sum_recurrent : Statement.x_vanishing_sum_recurrent := by
  intro V _ G hsimp hsym hconn hrec
  refine ⟨fun v h hb hh x y => ?_, fun K hK h hb hh => ?_⟩
  · rw [ExercisesGrowth.const_of_harmonic_off_vertex G hconn hrec v h hb hh x,
      ExercisesGrowth.const_of_harmonic_off_vertex G hconn hrec v h hb hh y]
  · exact ExercisesGrowth.sum_laplacian_eq_zero G hsimp hsym hconn hrec K hK h hb hh

end LaplacianGrowth.Book
