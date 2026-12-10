import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Walk.Basic
import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Growth.ExternalDLA.HighDimDefs

/-!
# Statements of exercises: `chapter-discrete-potential-theory.tex` (the Green function of a ball)

One `Prop` per book `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4` (docstring
line numbers refer to `65beea4`). The proofs are the theorems of the same names in `LaplacianGrowth.Book`
(`LaplacianGrowth/Book/Potential/DiscreteExercisesBall.lean`).

As in `LaplacianGrowth/Book/Statements/DiscretePotential.lean` (`l_ballgreens`, `t_greenasymp`): `ℤ^d` is `Fin d → ℤ`,
`|x|` is `zdNorm x`, the discrete ball `𝔹^∙(0, r) = {x ∈ ℤ^d : |x| < r}` is `zdBall d r`, `∂A` is
`(zd d).outerBoundary A`, simple random walk from `x` is `(zd d).walkPath x` under `driverLaw`, `τ_B` is
`Digraph.hitTime B` and `τ_B^+` is `Digraph.returnTime B` (both in `ℕ∞`, `⊤` if the path never enters `B`), `𝒢_B` is
`zdKilledGreen d B` (in `ℝ≥0∞`, read through `toReal`), `𝒢` is `zdGreen d`. An `O(...)` is a bound with a constant
that depends only on what the book says, uniformly in the other variables.
-/

open MeasureTheory

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.numberofreturns` (65beea4 line 2979): for simple random walk in `ℤ²`, let `τ_0^+` be the first positive hitting
time of zero. For `r ≥ 2`, as `r → ∞`,
`P_0{τ_{∂𝔹^∙(0, r)} < τ_0^+} = (π/2)/(γ_E + (3/2) log 2 + log r) + O(1/(r log² r))`, where `γ_E` is Euler's constant.
Reading choices: the `O` is a bound with one constant `C` for all real `r ≥ 2` (as in `l_ballgreens`; this contains
the statement as `r → ∞`); the probability is the `toReal` of the `driverLaw` measure of the event. -/
def x_numberofreturns : Prop :=
  ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r →
    |(driverLaw {ω | hitTime ((zd 2).outerBoundary (zdBall 2 r)) ((zd 2).walkPath 0 ω) <
          returnTime {0} ((zd 2).walkPath 0 ω)}).toReal -
        (Real.pi / 2) / (Real.eulerMascheroniConstant + 3 / 2 * Real.log 2 + Real.log r)| ≤
      C / (r * Real.log r ^ 2)

/-- `x.greenball` (65beea4 line 2995): for `d ≥ 2` and real `r ≥ 2`, with `B = 𝔹^∙(0, r)`, for `x ∈ B ∖ 𝔹^∙(0, r/2)`,
`𝒢_B(0, x) ≍ (r + 1 - |x|)/r^{d-1}`, where `≍` means that the ratio of the two sides is bounded above and below by
positive constants that depend only on `d`. Reading choices: the two constants `c, C > 0` are chosen after `d` and
before `r` and `x`; `r^{d-1}` is the real power `r ^ ((d : ℝ) - 1)`; the bounds are written as
`c (r + 1 - |x|)/r^{d-1} ≤ 𝒢_B(0, x) ≤ C (r + 1 - |x|)/r^{d-1}` (the right-hand side is positive since `|x| < r`). -/
def x_greenball : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 2 ≤ r → ∀ x ∈ zdBall d r, x ∉ zdBall d (r / 2) →
    c * ((r + 1 - zdNorm x) / r ^ ((d : ℝ) - 1)) ≤ (zdKilledGreen d (zdBall d r) 0 x).toReal ∧
      (zdKilledGreen d (zdBall d r) 0 x).toReal ≤ C * ((r + 1 - zdNorm x) / r ^ ((d : ℝ) - 1))

/-- `x.greenlevelsets` (65beea4 line 3044): for `d ≥ 3`, for every sufficiently small `ℓ > 0` there is a radius
`r > 0` such that the level set of the Green function `L_ℓ = {x ∈ ℤ^d : 𝒢(x) ≥ ℓ}` satisfies
`𝔹^∙(0, r - c/r) ⊂ L_ℓ ⊂ 𝔹̄(0, r + c/r)`, where `c` is a constant depending only on `d`. Reading choices: `c` is chosen
after `d` and before `ℓ`; "every sufficiently small `ℓ > 0`" is "every `0 < ℓ < ℓ₀`" for some `ℓ₀ > 0` (depending on
`d`); the closed ball `𝔹̄(0, s)` of `ℝ^d` contains the site `x` iff `|x| ≤ s`; the radius is taken `r ≥ 1` (the book's
"`r > 0`" read literally admits `r < √c`, for which `𝔹^∙(0, r - c/r)` is empty and `r + c/r` is as large as wanted, so
that the claim would follow from the boundedness of `L_ℓ` alone; the text at lines 803-809 and the solution's
`ℓ = a_d r^{2-d}` take `r` large). -/
def x_greenlevelsets : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ c ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ₀ → ∃ r : ℝ, 1 ≤ r ∧
    zdBall d (r - c / r) ⊆ {x | ℓ ≤ zdGreen d x} ∧ {x | ℓ ≤ zdGreen d x} ⊆ {x | zdNorm x ≤ r + c / r}

end LaplacianGrowth.Book.Statement
