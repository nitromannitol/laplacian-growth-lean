import LaplacianGrowth.Book.Statements.SandpileExercisesDefinite
import LaplacianGrowth.Sandpile.ExercisesDefinite

/-!
# Book proofs: `x.reduced-laplacian-positive-definite` (`chapter-sandpile.tex`, pin `65beea4`)

The steps of the solution (`chapter-solutions.tex` lines 3987-4019) are the lemmas of
`LaplacianGrowth.Sandpile.ExercisesDefinite`; here the book's `-L'` (`-reducedLaplacian`) is rewritten as `rLap`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth ExercisesDefinite

/-- `x.reduced-laplacian-positive-definite` (a): the identity, positive definiteness of `-L'`, and `det(-L') > 0`. -/
theorem x_reduced_laplacian_positive_definite_a : Statement.x_reduced_laplacian_positive_definite_a := by
  intro V _ _ H _ hc s
  have hrl : -Statement.reducedLaplacian (H.toDigraph.deleteOut s) = (H.toDigraph.deleteOut s).rLap :=
    neg_neg _
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hneg : ∀ v w : (H.toDigraph.deleteOut s).NonSink,
        ((Statement.reducedLaplacian (H.toDigraph.deleteOut s) v w : ℤ) : ℝ) =
          -(((H.toDigraph.deleteOut s).rLap v w : ℤ) : ℝ) := fun v w => Int.cast_neg _
    simp_rw [hneg, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg]
    exact sum_nonSink_eq_sum_edges H s x hx
  · rw [hrl]
    exact posDef_rLap_deleteOut H hc s
  · rw [hrl]
    exact det_rLap_deleteOut_pos H hc s

/-- `x.reduced-laplacian-positive-definite` (b): `ExercisesDefinite.x_reduced_laplacian_positive_definite_b`
(`LaplacianGrowth/Sandpile/ExercisesDefinite.lean`). -/
theorem x_reduced_laplacian_positive_definite_b : Statement.x_reduced_laplacian_positive_definite_b :=
  ExercisesDefinite.x_reduced_laplacian_positive_definite_b

end LaplacianGrowth.Book
