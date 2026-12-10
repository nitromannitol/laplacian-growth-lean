import LaplacianGrowth.Percolation.ExercisesHarris
import LaplacianGrowth.Percolation.ExercisesAnnulus
import LaplacianGrowth.Book.Statements.RotorExercisesPercolation

/-!
# `chapter-rotor-basic.tex`: the exercise that proves Theorem t.layer

Book proof of `x.percolation-annulus-cycle` (pin `65beea4`, exercise lines 2494-2503, solution `chapter-solutions.tex` lines
5203-5276), from the library `LaplacianGrowth.Percolation.*`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth Percolation

/-- `x.percolation-annulus-cycle` (solution at `65beea4`, lines 5203-5276). (a) lines 5206-5211: `ExHarris.harris_bLaw`
(induction on the number of variables) and `ExHarris.harris_bLaw_iInter` (induction on `k`). (b) Step 1, lines 5213-5217:
`ExAnnulus.xor_hcrossing_dualVCrossing`; Step 2, lines 5219-5225: the two probabilities add up to `1` and are equal, so each is
`1/2` (`hcrossing_add_dualVCrossing_eq_one`, `dualVCrossing_prob_eq`, `hcrossing_prob_eq_half`), then `half_le_crossProb`.
(c) Step 3, lines 5227-5247, and Step 4, line 5249 (`P(X) = P(X₁)`, `percLaw_XEv_eq_XEv₁`): `ExAnnulus.crossProb_sq_div_le`;
Step 5, line 5258: `crossing_probability_lower_bound`. (d) Step 7, lines 5262-5273: `ExAnnulus.frame_cycle`; Steps 6-8,
lines 5260-5275: `layerEstimate_of_latticeLayer latticeLayer`. -/
theorem x_percolation_annulus_cycle : Statement.x_percolation_annulus_cycle :=
  ⟨fun _ _ hp => ⟨fun _ _ hA hB => ExHarris.harris_bLaw hp hA hB, ExHarris.harris_bLaw_iInter hp⟩,
    ⟨fun _ _ hm hn ω => ExAnnulus.xor_hcrossing_dualVCrossing (by omega) (by omega) ω,
      fun n hn => half_le_crossProb n hn⟩,
    ⟨fun _ _ hn hm => ExAnnulus.crossProb_sq_div_le hn hm, crossing_probability_lower_bound⟩,
    ⟨fun _ _ hℓ hN _ F hW => ExAnnulus.frame_cycle hℓ hN F hW, layerEstimate_of_latticeLayer latticeLayer⟩⟩

end LaplacianGrowth.Book
