import LaplacianGrowth.Continuum.AtMostQuadratic
import LaplacianGrowth.Book.Statements.ContinuousPotential

/-!
# `p.continuumatmostquadratic` (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statement of Proposition `p.continuumatmostquadratic` (statement lines 936-941, proof lines 944-952), in the section on the
Harnack inequality, proved from the library (`LaplacianGrowth.Continuum.AtMostQuadratic`). It is in its own file, apart from
`LaplacianGrowth.Book.Potential.Continuous`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `p.continuumatmostquadratic` (65beea4 lines 936-952; `LaplacianGrowth.Continuum.AtMostQuadratic.atMostQuadratic`): let `f` be
nonnegative and continuous on `𝔹(0, R) ⊂ ℝ^d`, `λ > 0` and `1/2 ≤ β < 1`. If `f + λ|x|²` is subharmonic and `f - λ|x|²` is
superharmonic in `𝔹(0, R)`, then `f(x) ≤ C (f(0) + 8λ|x|²)` for `x ∈ 𝔹(0, βR)`, `C = (1 + β)/(1 - β)^{d-1}`. With `r = |x|/β`,
`h` is the harmonic function on `𝔹(0, r)` with boundary values `f` (`c.poisson-ball`), `h ≥ 0` and `|f - h| ≤ λ(r² - |z|²)` by
the minimum principle (`l.minimumprinciple` (b)), and `h(x) ≤ C h(0)` by the Harnack inequality (`eq:harnack-center-bounds`). -/
theorem p_continuumatmostquadratic : Statement.p_continuumatmostquadratic :=
  fun _ hd _ _ hf0 hfc _ _ hlam hβ1 hβ2 hsub hsup _ hx =>
    AtMostQuadratic.atMostQuadratic hd hf0 hfc hlam hβ1 hβ2 hsub hsup hx

end LaplacianGrowth.Book
