import LaplacianGrowth.Continuum.BallPotential
import LaplacianGrowth.Book.Statements.ContinuousPotential

/-!
# `l.potentialofaball` (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statement of Lemma `l.potentialofaball` (the potential of a uniform ball, statement lines 1134-1148, printed proof
lines 1150-1153 "Exercise `x.potentialofaballdg3`" and "Exercise `x.potentialofaballd2`"), proved from the library
(`LaplacianGrowth.Continuum.BallPotential`) by the argument of the printed solutions (`chapter-solutions.tex` lines
1152-1209): Newton's shell theorem integrated over `B` in spherical shells.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `l.potentialofaball` (65beea4 lines 1134-1153; `LaplacianGrowth.Continuum.BallPotential.contPotential_ball_of_three_le`
and `LaplacianGrowth.Continuum.BallPotential.contPotential_ball_two`, the library forms for a ball about any centre, here
about `0`): for `r > 0` and `B = 𝔹(0, r)`, `𝒢1_B(x)` is `r²/(2(d-2)) - |x|²/(2d)` for `|x| < r` and
`(r²/(d(d-2))) (|x|/r)^{2-d}` for `|x| ≥ r` when `d ≥ 3` (`eq:ballpotential`), and `(r²/4)(1 - 2 log r) - |x|²/4` for
`|x| < r` and `-(r²/2) log |x|` for `|x| ≥ r` when `d = 2` (`eq:ballpotentialdim2`). -/
theorem l_potentialofaball : Statement.l_potentialofaball := fun r hr =>
  ⟨fun d hd x => by
      simpa only [sub_zero] using BallPotential.contPotential_ball_of_three_le hd hr 0 x,
    fun x => by simpa only [sub_zero] using BallPotential.contPotential_ball_two hr 0 x⟩

end LaplacianGrowth.Book
