import LaplacianGrowth.Continuum.DiscontinuousExample
import LaplacianGrowth.Continuum.NewtonShell
import LaplacianGrowth.Continuum.SuperharmonicPotential
import LaplacianGrowth.Book.Statements.ContinuousPotential

/-!
# `l.newtonshell`, `l.superharmonicpotential` and `E.discontinuous` (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statement of Lemma `l.newtonshell` (Newton's shell theorem, statement lines 992-1000, proof lines 1016-1025),
proved from the library (`LaplacianGrowth.Continuum.NewtonShell`), and of Lemma `l.superharmonicpotential`
(potentials of bounded compactly supported densities, statement lines 1092-1100, proof lines 1102-1129), proved from the
library (`LaplacianGrowth.Continuum.SuperharmonicPotential`), and of Example `E.discontinuous` (a superharmonic function
which is not continuous, lines 1284-1303; its superharmonicity is Exercise `x.discontinuous-superharmonic`, lines
2694-2697, with the printed solution `chapter-solutions.tex` lines 1212-1248), proved from the library
(`LaplacianGrowth.Continuum.DiscontinuousExample`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `l.newtonshell` (65beea4 lines 992-1025; `LaplacianGrowth.Continuum.NewtonShell.integrable_contGreen_sub_smul`,
`LaplacianGrowth.Continuum.NewtonShell.average_contGreen_sub_smul`), Newton's shell theorem: for `d ≥ 2`, `r > 0` and
every `x`, `ω ↦ 𝒢(x - rω)` is integrable on the unit sphere and its average is `𝒢(r𝐞_1)` for `|x| < r` and `𝒢(x)` for
`|x| ≥ r`. -/
theorem l_newtonshell : Statement.l_newtonshell := fun d hd r hr x =>
  ⟨NewtonShell.integrable_contGreen_sub_smul hd hr x,
    NewtonShell.average_contGreen_sub_smul hd hr x (by
      rw [norm_smul, Continuum.GaussHeat.norm_eucBasis', mul_one, Real.norm_of_nonneg hr.le])⟩

/-- `c.greensuperharmonic` (65beea4 lines 1031-1042; `LaplacianGrowth.Continuum.NewtonShell.isSuperharmonicOn_contGreen_sub`):
for `d ≥ 2` and fixed `x ∈ ℝ^d`, `y ↦ 𝒢(x - y)`, with the book's value `𝒢(0) = +∞` at `y = x`, is superharmonic in
`ℝ^d`. -/
theorem c_greensuperharmonic : Statement.c_greensuperharmonic := fun _ hd x =>
  NewtonShell.isSuperharmonicOn_contGreen_sub hd x (if_pos rfl) fun _ hy => if_neg hy

/-- `l.superharmonicpotential` (65beea4 lines 1092-1129;
`LaplacianGrowth.Continuum.SuperharmonicPotential.isSuperharmonicOn_contPotential`,
`LaplacianGrowth.Continuum.SuperharmonicPotential.isMVHarmonicOn_contPotential`): for `d ≥ 2` and `σ` bounded,
measurable, with compact support, (a) `𝒢σ` is superharmonic in every open set `Ω` on which `σ ≥ 0`, and (b) `𝒢σ` is
harmonic off the closed support of `σ`. -/
theorem l_superharmonicpotential : Statement.l_superharmonicpotential := fun _ hd _ hσ ⟨_, hM⟩ hc =>
  ⟨fun _ hΩ hσΩ => SuperharmonicPotential.isSuperharmonicOn_contPotential hd hσ hM hc hΩ hσΩ,
    SuperharmonicPotential.isMVHarmonicOn_contPotential hd hσ hM hc⟩

/-- `E.discontinuous` (65beea4 lines 1284-1303;
`LaplacianGrowth.Continuum.DiscontinuousExample.isSuperharmonicOn_and_not_continuousAt`): for `d ≥ 2`, points
`y_n ∈ ℝ^d ∖ {0}` with `y_n → 0` and weights `m_n > 0` with `∑ m_n 𝒢(y_n) < 1`, the function
`u(x) = min(1, ∑ m_n 𝒢(x - y_n))`, with the value `1` at the points `y_n` (where the book's sum is `+∞`), is
superharmonic on `ℝ^d` and discontinuous at `0`. -/
theorem E_discontinuous : Statement.E_discontinuous := fun _ hd _ _ hy0 hyt hm hs hlt =>
  DiscontinuousExample.isSuperharmonicOn_and_not_continuousAt hd hy0 hyt hm hs hlt

end LaplacianGrowth.Book
