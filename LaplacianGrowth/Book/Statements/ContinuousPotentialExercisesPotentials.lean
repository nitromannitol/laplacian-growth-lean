import LaplacianGrowth.Continuum.Basic

/-!
# Statements: five exercises of `chapter-continuous-potential-theory.tex` on potentials and the Green kernel

One `Prop` per exercise, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4`; docstring line
numbers are lines of `chapter-continuous-potential-theory.tex` at `65beea4`. The proofs are the theorems of the same
names in `LaplacianGrowth.Book` (`LaplacianGrowth/Book/Potential/ContinuousExercisesPotentials.lean`).

Readings common to the statements (those of `LaplacianGrowth/Book/Statements/ContinuousPotential.lean`): `ℝ^d` is
`EucSpace d`; `𝒢` is `contGreen d` (real valued, with the value `0` at the origin where the book sets `𝒢(0) = +∞`) and
`𝒢σ` is `contPotential d σ`; "superharmonic" is `IsSuperharmonicOn` for the function read in `EReal`; the Poisson
kernel of the unit ball is `poissonKernel`.
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.potentialofaballdg3` (65beea4 line 2680): prove the case `d ≥ 3` of Lemma `l.potentialofaball` (lines
1134-1148): let `r > 0` and `B = 𝔹(0, r)`; for `d ≥ 3`, `𝒢1_B(x)` equals `r²/(2(d-2)) - |x|²/(2d)` for `|x| < r` and
`(r²/(d(d-2))) (|x|/r)^{2-d}` for `|x| ≥ r` (`eq:ballpotential`).

(reading: the `d ≥ 3` conjunct of the statement `l_potentialofaball`, word for word; `1_B` is the indicator of the
open ball with the value `1`, and `(|x|/r)^{2-d}` is the real power.) -/
def x_potentialofaballdg3 : Prop :=
  ∀ r : ℝ, 0 < r → ∀ d : ℕ, 3 ≤ d → ∀ x : EucSpace d,
    contPotential d ((Metric.ball (0 : EucSpace d) r).indicator fun _ => (1 : ℝ)) x =
      if ‖x‖ < r then r ^ 2 / (2 * ((d : ℝ) - 2)) - ‖x‖ ^ 2 / (2 * (d : ℝ))
      else r ^ 2 / ((d : ℝ) * ((d : ℝ) - 2)) * (‖x‖ / r) ^ (2 - (d : ℝ))

/-- `x.potentialofaballd2` (65beea4 line 2688): prove the case `d = 2` of Lemma `l.potentialofaball` (lines
1134-1148): let `r > 0` and `B = 𝔹(0, r) ⊂ ℝ²`; `𝒢1_B(x)` equals `(r²/4)(1 - 2 log r) - |x|²/4` for `|x| < r` and
`-(r²/2) log |x|` for `|x| ≥ r` (`eq:ballpotentialdim2`).

(reading: the `d = 2` conjunct of the statement `l_potentialofaball`, word for word.) -/
def x_potentialofaballd2 : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x : EucSpace 2,
    contPotential 2 ((Metric.ball (0 : EucSpace 2) r).indicator fun _ => (1 : ℝ)) x =
      if ‖x‖ < r then r ^ 2 / 4 * (1 - 2 * Real.log r) - ‖x‖ ^ 2 / 4 else -(r ^ 2 / 2) * Real.log ‖x‖

open scoped Classical in
/-- `x.discontinuous-superharmonic` (65beea4 line 2694): verify that the discontinuous function `u(x)` of Example
`E.discontinuous` is superharmonic in `ℝ^d` for `d ≥ 2`. The example: `y_n ∈ ℝ^d ∖ {0}` with `y_n → 0`, `m_n > 0` with
`∑ m_n 𝒢(y_n) < 1`, and `u(x) = min(1, ∑ m_n 𝒢(x - y_n))`.

(reading: the hypotheses and the function are those of the statement `E_discontinuous`, word for word: the series
`∑ m_n 𝒢(y_n)` is summable with sum less than `1`; with the book's `𝒢(0) = +∞`, `u = 1` at the points `y_n`, and
elsewhere `u` is the real expression. The conclusion is the superharmonicity, the first conjunct of `E_discontinuous`;
the discontinuity at `0`, which the example asserts and the exercise does not ask for, is not part of this
statement.) -/
def x_discontinuous_superharmonic : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (y : ℕ → EucSpace d) (m : ℕ → ℝ), (∀ n, y n ≠ 0) → Tendsto y atTop (𝓝 0) →
    (∀ n, 0 < m n) → Summable (fun n => m n * contGreen d (y n)) → ∑' n, m n * contGreen d (y n) < 1 →
      IsSuperharmonicOn (Set.univ : Set (EucSpace d))
        (fun x => (((if ∃ n, x = y n then 1 else min 1 (∑' n, m n * contGreen d (x - y n))) : ℝ) : EReal))

/-- `x.counterexamplequadraticgrowth` (65beea4 line 2615): let `d ≥ 2`. True or not: if `f` is a nonnegative
continuous function on `𝔹(0, 2) ⊂ ℝ^d` with `f(0) = 0`, and `f(x) - |x|²` is superharmonic in `𝔹(0, 2)`, then
`f(x) ≤ 100|x|²` in `𝔹(0, 1)`. The answer of the book is that this does not hold.

(reading: the statement is the answer, as an existence statement: for every `d ≥ 2` there is `f : ℝ^d → ℝ`,
nonnegative and continuous on `𝔹(0, 2)`, with `f(0) = 0` and `f - |x|²` superharmonic in `𝔹(0, 2)`, and a point `x` of
`𝔹(0, 1)` with `f(x) > 100|x|²`. `f` is a function on `ℝ^d` of which only the values on `𝔹(0, 2)` enter, as in
`p_continuumatmostquadratic`; `f(x) - |x|²` is read in `EReal` as there.) -/
def x_counterexamplequadraticgrowth : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ f : EucSpace d → ℝ,
    (∀ x ∈ Metric.ball (0 : EucSpace d) 2, 0 ≤ f x) ∧ ContinuousOn f (Metric.ball (0 : EucSpace d) 2) ∧ f 0 = 0 ∧
    IsSuperharmonicOn (Metric.ball (0 : EucSpace d) 2) (fun x => ((f x - ‖x‖ ^ 2 : ℝ) : EReal)) ∧
    ∃ x ∈ Metric.ball (0 : EucSpace d) 1, 100 * ‖x‖ ^ 2 < f x

/-- `x.poisson-kernel-no-derivative` (65beea4 line 2714): let `d ≥ 2` and `B = 𝔹(0, 1) ⊂ ℝ^d`. For a fixed
`y ∈ ∂𝔹(0, 1)` let `p(x) = P(x, y)`, where `P` is the Poisson kernel for the unit ball. Show, without computing a second
derivative, that `Δp = 0` in `𝔹(0, 1)`.

(reading: `P(x, y)` is `poissonKernel x y = (1 - |x|²)/|x - y|^d`; "`Δp = 0` in `B`" is `IsHarmonicR d B p`, the
library's "twice continuously differentiable on `B` with `Δp = 0` at every point of `B`", so that the Laplacian
`euclLaplacian d p x`, defined through the second derivative, is that of a `C²` function. "Without computing a second
derivative" is an instruction for the proof, not part of the statement.) -/
def x_poisson_kernel_no_derivative : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ y ∈ Metric.sphere (0 : EucSpace d) 1,
    IsHarmonicR d (Metric.ball (0 : EucSpace d) 1) (fun x => poissonKernel x y)

end LaplacianGrowth.Book.Statement
