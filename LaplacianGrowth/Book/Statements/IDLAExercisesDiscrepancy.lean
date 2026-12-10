import LaplacianGrowth.Growth.IDLA.Defs
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Statements: exercises of `chapter-idla-single-source.tex` (the discrepancy of i.i.d. stacks, the binomial coupling)

One `Prop` per exercise, named by the label with `.`, `:` and `-` replaced by `_`: `x.iiddiscrepancy` and
`x.binomial-coupling`. Book pin `65beea4`; docstring line numbers are lines of `chapter-idla-single-source.tex` at
`65beea4`. The proofs are the theorems of the same names in `LaplacianGrowth.Book`
(`LaplacianGrowth/Book/IDLA/ExercisesDiscrepancy.lean`).

Readings, as in `LaplacianGrowth/Book/Statements/IDLA.lean`:

* `ℤ^d` is `Fin d → ℤ` with the lattice digraph `zd d`; `y ∼ x` is `(zd d).Adj x y`; the discrete ball `𝔹_R` (line 26)
  is `zdBall d R`.
* The stacks `ρ_j(x)`, `j ≥ 1`, independent and uniform on the `2d` out-edges of `x` "as for IDLA" (lines 887-889,
  129-132), are `iidStacks _ u` with `u` under `stackLaw d`; the arrow `ρ_j(x)` is `iidStacks _ u x (j - 1)`.
* The discrepancy `Disc_ρ(x, y, m)` of `eq:stack-discrepancy` (lines 140-145) is the library's `Stack.stackDisc ρ x y m`,
  equal to `#{1 ≤ j ≤ m : ρ_j(x) = (x, y)} - m/(2d)` for `y ∼ x` (`Stack.stackDisc_zd`).
* A probability `P(E)` is `(stackLaw d E).toReal`; the events are countable unions of measurable events.
* Constants come right after the data they depend on: `C = C(a, b, d)` after `a, b`, `C = C(d)` after `d`.
-/

universe u

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Stack

/-- `x.iiddiscrepancy` (65beea4 line 886, statement lines 886-909): let `d ≥ 2`, and let the stack elements `ρ_j(x)`,
`j ≥ 1`, `x ∈ ℤ^d`, be independent and uniform on the `2d` directed edges leaving `x`, as for IDLA.
(a) For all real `a, b > 0` there is a constant `C = C(a, b, d)` such that for every real `R ≥ 2`,
`P(⋃_{x ∈ 𝔹_R} ⋃_{y ∼ x} ⋃_{m=1}^{⌊R^a⌋} {|Disc_ρ(x, y, m)| ≥ C √(m log R)}) ≤ R^{-b}`.
(b) There is a constant `C = C(d)` such that, almost surely, for all sufficiently large integers `m`, every
`x ∈ 𝔹_m`, every neighbour `y ∼ x` and every integer `1 ≤ j ≤ m` satisfy `|Disc_ρ(x, y, j)| ≤ C √(m log(e + m))`.

(reading: the stacks are `iidStacks _ u` under `u ∼ stackLaw d`; `Disc_ρ` is `stackDisc`; `R^a` and `R^{-b}` are real
powers (`Real.rpow`), `⌊R^a⌋` is `Nat.floor`, `log` is `Real.log`, `e` is `Real.exp 1`; "for all sufficiently large
integers `m`" is "there is `M` such that for all natural `m ≥ M`"; "deduce from part (a)" is the order of the parts
and the route of the proof, not a hypothesis. The two parts are a conjunction.) -/
def x_iiddiscrepancy : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d,
    (∀ a b : ℝ, 0 < a → 0 < b → ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R →
      (stackLaw d {u | ∃ x ∈ zdBall d R, ∃ y, (zd d).Adj x y ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ ⌊R ^ a⌋₊ ∧
          C * Real.sqrt (m * Real.log R) ≤ |stackDisc (iidStacks (le_trans one_le_two hd) u) x y m|}).toReal
        ≤ R ^ (-b)) ∧
    (∃ C : ℝ, ∀ᵐ u ∂stackLaw d, ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ x ∈ zdBall d m, ∀ y, (zd d).Adj x y →
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        |stackDisc (iidStacks (le_trans one_le_two hd) u) x y j| ≤ C * Real.sqrt (m * Real.log (Real.exp 1 + m)))

/-- `x.binomial-coupling` (65beea4 line 959, statement lines 959-969): let `n` be a positive integer, and let
`E_1, …, E_n` be events adapted to a filtration `(𝓕_j)_{j=0}^n`. Let `p ∈ [0, 1]`, and suppose
`P(E_j | 𝓕_{j-1}) ≤ p` for `1 ≤ j ≤ n`. Then, on a possibly enlarged probability space, the indicators `1_{E_j}` can
be coupled with independent Bernoulli(`p`) random variables `Y_j` so that `Y_j ≥ 1_{E_j}` almost surely; and
`∑_{j=1}^n 1_{E_j}` is stochastically dominated by a Binom(`n`, `p`) random variable.

(reading: the probability space is `(Ω, μ)` with `μ` a probability measure; the filtration is a Mathlib `Filtration ℕ`
of which only `𝓕_0, …, 𝓕_n` enter (a filtration indexed by `0, …, n` extends to `ℕ` by `𝓕_j = 𝓕_n` for `j > n`);
"adapted" is `E_j ∈ 𝓕_j` for `1 ≤ j ≤ n`; `P(E_j | 𝓕_{j-1}) ≤ p` is the almost sure inequality for the conditional
expectation `μ[1_{E_j} | 𝓕_{j-1}]`; `p` is a point of `unitInterval`. "A possibly enlarged probability space" is a
probability space `(Ω', μ')` with a measure preserving map `π : Ω' → Ω` (the original space is a factor of it), on which
`1_{E_j}` is read as `1_{E_j} ∘ π`; the `Y_j`, `1 ≤ j ≤ n`, are measurable with values in `ℕ`, mutually independent,
each with law `Ber(1, 0, p)` (mass `p` at `1`, `1 - p` at `0`). "Stochastically dominated by a Binom(`n`, `p`) random
variable" is the tail comparison `P{∑_j 1_{E_j} ≥ k} ≤ Bin(n, p){k, k+1, …}` for every integer `k ≥ 0`, with Mathlib's
binomial law `Bin(n, p)` on `ℕ` (both sides are integer valued, so integer `k` covers every real threshold). The two
claims are a conjunction.) -/
def x_binomial_coupling : Prop :=
  ∀ {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ), 1 ≤ n →
    ∀ (𝓕 : Filtration ℕ m0) (E : ℕ → Set Ω), (∀ j, 1 ≤ j → j ≤ n → MeasurableSet[𝓕 j] (E j)) →
    ∀ p : I, (∀ j, 1 ≤ j → j ≤ n →
        μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => (p : ℝ)) →
      (∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → ℕ),
          IsProbabilityMeasure μ' ∧ MeasurePreserving π μ' μ ∧ (∀ j, Measurable (Y j)) ∧
          iIndepFun (fun j : Finset.Icc 1 n => Y j) μ' ∧
          (∀ j, 1 ≤ j → j ≤ n → μ'.map (Y j) = Ber(1, 0, p)) ∧
          (∀ j, 1 ≤ j → j ≤ n → ∀ᵐ ω' ∂μ', (E j).indicator (fun _ => (1 : ℕ)) (π ω') ≤ Y j ω')) ∧
      ∀ k : ℕ, μ {ω | k ≤ ∑ j ∈ Finset.Icc 1 n, (E j).indicator (fun _ => (1 : ℕ)) ω} ≤ Bin(n, p) (Set.Ici k)

end LaplacianGrowth.Book.Statement
