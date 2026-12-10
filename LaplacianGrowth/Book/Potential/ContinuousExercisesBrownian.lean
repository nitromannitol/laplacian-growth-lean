import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesBrownian
import LaplacianGrowth.Continuum.ExercisesBrownianHalfdiskProb
import LaplacianGrowth.Continuum.ExercisesBrownianChordsArcs

/-!
# Exercises on Brownian motion in `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

Book proofs of the statements in `LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesBrownian`, from the library
files `LaplacianGrowth/Continuum/ExercisesBrownian*.lean`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.Continuum.ExercisesBrownian

/-- `x.halfdisk-exit` (65beea4 line 2735, solution `chapter-solutions.tex` lines 1378-1403): from `x ∈ (0, s)`, planar
Brownian motion reaches the circle `|z| = s` before the imaginary axis with probability `(4/π) arctan(x/s) ≤ 4x/(πs)`.
The reflection across the axis after its first visit, the exit law `eq:disk-exit-law` of the disk and the integral
over the half circle are `ExercisesBrownian.halfdisk_prob`; the bound is `arctan a ≤ a` (`halfdisk_bound`); the two
together are `ExercisesBrownian.halfdisk_exit`. -/
theorem x_halfdisk_exit : Statement.x_halfdisk_exit :=
  halfdisk_exit

/-- `x.disk-chords` (65beea4 line 2747; no printed solution, the hint at line 2749 is the route): the chords through `z`
from `n` equally spaced points of the unit circle end at points cutting the circle into `n` arcs of harmonic measure
`1/n` seen from `z`. The hint in its order: `ab = 1 - |z|²` is `ExercisesBrownian.norm_mul_norm_chordEnd_sub`; the
same angle at both ends is `angle_chord_radius_eq` (with its cosines `re_conj_mul_eq_neg_of_angle_eq`); the far end
moves `b/a` times as fast when the chord turns about `z` is `speed_eq_div_of_turn`, applied in
`hasDerivAt_chordAngle`; the change of variables is `integral_poissonUnit_chordAngle`, and the arcs are
`ExercisesBrownian.disk_chords`. -/
theorem x_disk_chords : Statement.x_disk_chords := by
  intro z hz n hn α q hq k β δ hβ hβδ hδ0 hδ
  exact disk_chords hz hn α q hq k β δ hβ hβδ hδ0 hδ

end LaplacianGrowth.Book
