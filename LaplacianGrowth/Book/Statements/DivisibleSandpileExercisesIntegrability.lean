import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Order.LiminfLimsup

/-!
# Statements: exercises of `chapter-divisible-sandpile.tex` on uniform integrability and Fatou's lemma

One `Prop` per book `\label`. Book pin `65beea4`; docstring line numbers refer to `chapter-divisible-sandpile.tex` at
that pin. Both exercises are facts of measure theory on an arbitrary probability space `(Ω, P)`. Readings common to
both: a random variable is a measurable function `Ω → ℝ`; the sequence `(Z_n)_{n ≥ 1}` of the book is indexed from `0`
(`Z : ℕ → Ω → ℝ`, the book's `Z_1` is `Z 0`); expectations of nonnegative quantities are lower Lebesgue integrals
`∫⁻` in `[0, ∞]`, so that no integral takes a default value.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- `x.iid.ui` (65beea4 line 1780): let `(Z_n)` be identically distributed random variables with `E|Z_1| < ∞`. Then
(1) `(Z_n)` is uniformly integrable, read as in the solution: `sup_n E[|Z_n| 1{|Z_n| > K}] → 0` as `K → ∞` (the book
gives no other definition); and (2) for every `ε > 0` there is `δ > 0` such that `sup_n E[|Z_n| 1_A] < ε` for every
event `A` with `P(A) < δ`. Identically distributed is `IdentDistrib (Z n) (Z 0) P P` for every `n`; `E|Z_1| < ∞` is
`∫⁻ |Z_1| < ∞`; an event is a measurable set; the suprema are in `[0, ∞]`. -/
def x_iid_ui : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ),
    (∀ n, Measurable (Z n)) → (∀ n, IdentDistrib (Z n) (Z 0) P P) → ∫⁻ ω, ENNReal.ofReal |Z 0 ω| ∂P < ⊤ →
      Tendsto (fun K : ℝ => ⨆ n, ∫⁻ ω, {ω | K < |Z n ω|}.indicator (fun ω => ENNReal.ofReal |Z n ω|) ω ∂P)
          atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set Ω, MeasurableSet A → P A < ENNReal.ofReal δ →
          ⨆ n, ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal |Z n ω|) ω ∂P < ENNReal.ofReal ε

/-- `x.fatou.lowerbound` (65beea4 line 1790): let `(Z_n)` be random variables and `Y` an integrable random variable
(all measurable, as random variables are) with `Z_n ≥ Y` for every `n` (everywhere on `Ω`). Then
`E[liminf_n Z_n] ≤ liminf_n E Z_n`. Since `Z_n` need not be
integrable and `liminf_n Z_n` may be `+∞`, everything is read in `EReal = [-∞, +∞]`: `liminf_n Z_n` is the pointwise
`liminf` of `(Z_n ω : EReal)`, and the expectation of a random variable `W` with values in `EReal` is
`E W = ∫⁻ W⁺ - ∫⁻ W⁻` (positive part minus negative part, `toENNReal` of `W` and of `-W`), which is the usual
expectation in `(-∞, +∞]` here because `W ≥ Y` makes `∫⁻ W⁻ ≤ ∫⁻ Y⁻ < ∞`; for real `Z_n` this is
`∫⁻ ofReal Z_n - ∫⁻ ofReal (-Z_n)`. The `liminf` of the expectations is taken in `EReal`. -/
def x_fatou_lowerbound : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ) (Y : Ω → ℝ),
    (∀ n, Measurable (Z n)) → Measurable Y → Integrable Y P → (∀ n ω, Y ω ≤ Z n ω) →
      ((∫⁻ ω, (liminf (fun n => (Z n ω : EReal)) atTop).toENNReal ∂P : ℝ≥0∞) : EReal)
          - ((∫⁻ ω, (-liminf (fun n => (Z n ω : EReal)) atTop).toENNReal ∂P : ℝ≥0∞) : EReal)
        ≤ liminf (fun n => ((∫⁻ ω, ENNReal.ofReal (Z n ω) ∂P : ℝ≥0∞) : EReal)
          - ((∫⁻ ω, ENNReal.ofReal (-Z n ω) ∂P : ℝ≥0∞) : EReal)) atTop

end LaplacianGrowth.Book.Statement
