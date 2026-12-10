import LaplacianGrowth.MultipleSources.Defs
import LaplacianGrowth.Continuum.Basic

/-!
# Statements: exercises of `chapter-multiple-sources.tex` on the limit shape `Ω(q)`

One `Prop` per book `\label`: `x.ms-components` and `x.ms-quadrature` (book pin `65beea4`; docstring line numbers are
lines of `chapter-multiple-sources.tex` at that pin). Readings as in `MultipleSources.lean` (header): the plane is `ℂ`,
area is Lebesgue measure `volume` on `ℂ`, `Ω(q)` is `limitShape q`. Harmonic is `d.harmonic` of the chapter on
continuous potential theory (`IsMVHarmonicOn`), on `ℂ` with Lebesgue measure as in `l_harmonic_holomorphic_composition`.
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.MultipleSources LaplacianGrowth.Continuum

/-- `x.ms-components` (65beea4 line 939, lines 939-945): let `q ∈ ℂ`. Every connected component of `Ω(q)` contains
`0` or `q`, and `Ω(q)` has at most two components. The components of the open set `Ω(q)` are the sets
`connectedComponentIn (limitShape q) x` for `x ∈ Ω(q)` (as in `l_boundaryofcomponent`). "At most two" is `encard ≤ 2`
of the set of components (`encard` is `⊤` for an infinite set, so this also says that there are finitely many). The
exercise prescribes the route (positivity of `U_q` on `Ω(q)` and its vanishing on `∂Ω(q)`, from `t.ms-oval`, not the
explicit boundary): this constrains the proof, not the statement. -/
def x_ms_components : Prop :=
  ∀ q : ℂ,
    (∀ x ∈ limitShape q,
      (0 : ℂ) ∈ connectedComponentIn (limitShape q) x ∨ q ∈ connectedComponentIn (limitShape q) x) ∧
    {Y : Set ℂ | ∃ x ∈ limitShape q, Y = connectedComponentIn (limitShape q) x}.encard ≤ 2

/-- `x.ms-quadrature` (65beea4 line 947, lines 947-952): let `q ∈ ℂ` and let `h` be harmonic near `closure Ω(q)`, read
as harmonic (`IsMVHarmonicOn`) on an open set `V ⊇ closure Ω(q)`. Then `∫_{Ω(q)} h dA = h(0) + h(q)`, the integral
for Lebesgue measure on `ℂ`. The integrability of `h` on `Ω(q)`, which the formula presupposes (`h` is continuous on
the compact set `closure Ω(q)`), is asserted too, so that the equality is not about a default value of the
integral. -/
def x_ms_quadrature : Prop :=
  ∀ q : ℂ, ∀ V : Set ℂ, IsOpen V → closure (limitShape q) ⊆ V → ∀ h : ℂ → ℝ, IsMVHarmonicOn V h →
    IntegrableOn h (limitShape q) ∧ ∫ z in limitShape q, h z = h 0 + h q

end LaplacianGrowth.Book.Statement
