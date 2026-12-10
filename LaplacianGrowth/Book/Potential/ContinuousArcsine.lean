import LaplacianGrowth.Continuum.ArcsinePotential
import LaplacianGrowth.Book.Potential.ContinuousShell

/-!
# `l.arcsine-potential` (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statement of Lemma `l.arcsine-potential` (statement lines 1344-1364, proof lines 1382-1425), proved from the
library (`LaplacianGrowth.Continuum.ArcsinePotential`). The circle identity of lines 1399-1402 comes from Newton's
shell theorem for the unit circle (`l_newtonshell` with `d = 2`, `r = 1`), as in the book.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `l.arcsine-potential` (65beea4 lines 1344-1425; `LaplacianGrowth.Continuum.ArcsinePotential.arcsine_potential`):
the logarithmic potential of the arcsine law `μ_{α,β}` is at least `log((β - α)/4)`, with equality on `[α, β]`, and
`∫ log(1 + q/(t - α)) μ_{α,β}(dt) ≤ 2 √(q/(β - α))` for `q ≥ 0`. The circle identity
`(2π)⁻¹ ∫_0^{2π} log|w - e^{iθ}| dθ = log|w|` for `|w| ≥ 1` (lines 1399-1402) is Newton's shell theorem for the unit
circle (`l_newtonshell`, the case `|x| ≥ r`), transferred to the angle by
`LaplacianGrowth.Continuum.ArcsinePotential.circle_identity_of_shell`. -/
theorem l_arcsine_potential : Statement.l_arcsine_potential :=
  ArcsinePotential.arcsine_potential
    (ArcsinePotential.circle_identity_of_shell fun x hx => by
      have h := (l_newtonshell 2 le_rfl 1 one_pos x).2
      rwa [if_neg (not_lt.2 hx)] at h)

end LaplacianGrowth.Book
