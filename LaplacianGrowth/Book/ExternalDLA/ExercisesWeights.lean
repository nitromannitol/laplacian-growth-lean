import LaplacianGrowth.Growth.ExternalDLA.ExercisesWeightsWalk
import LaplacianGrowth.Growth.ExternalDLA.ExercisesWeightsDiagonal
import LaplacianGrowth.Book.Statements.ExternalDLAExercisesWeights

/-!
# Exercises of `chapter-external-dla.tex` on the central binomial weights

Book proofs of `x.central-binomial-weights` and `x.diagonal-weights` (book pin `65beea4`), from the library files
`Growth/ExternalDLA/ExercisesWeightsPaths.lean`, `ExercisesWeightsWalk.lean` and `ExercisesWeightsDiagonal.lean`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.central-binomial-weights` (`chapter-external-dla.tex` lines 1284-1299; solution `chapter-solutions.tex`
lines 3718-3746): (a) by the reflection principle, (b) by the Markov property at time `2j - 2`. -/
theorem x_central_binomial_weights : Statement.x_central_binomial_weights :=
  ⟨WeightsWalk.nonzero_prob, fun n hn =>
    ⟨fun j hj1 hjn => WeightsWalk.lastZero_prob n j hj1 hjn, WeightsWalk.sum_bm_mul_bm n hn⟩⟩

/-- `x.diagonal-weights` (`chapter-external-dla.tex` lines 1243-1282; solution `chapter-solutions.tex`
lines 3654-3716): (a) partial fractions, (b) the diagonal values of the potential kernel and `P(i - 1/2) = 0`,
(c) uniqueness of the harmonic measure from infinity and monotone bounds on `b_k`. -/
theorem x_diagonal_weights : Statement.x_diagonal_weights :=
  ⟨fun n hn => ⟨⟨fun s hs => WeightsDiagonal.partial_fractions n hn s hs, WeightsDiagonal.sum_Icc_weights n hn⟩,
      WeightsDiagonal.potential_const_zpt n, fun j hj => WeightsDiagonal.harmonic_measure_diag n hn j hj⟩,
    ⟨1 / 2, 1, by norm_num, by norm_num, fun n hn => WeightsDiagonal.endpoint_bounds n hn⟩⟩

end LaplacianGrowth.Book
