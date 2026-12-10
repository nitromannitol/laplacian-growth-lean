import LaplacianGrowth.Rotor.SquareLattice
import LaplacianGrowth.Rotor.Circuit
import LaplacianGrowth.Rotor.Range
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements of an exercise of `chapter-rotor-basic.tex`: a rotor configuration on `ℤ^2` whose circuits are diamonds

One `Prop` per exercise `\label` of `chapter-rotor-basic.tex`, named by the label with `.`, `:` and `-` replaced by `_`.
Book pin `65beea4`; docstring line numbers refer to `chapter-rotor-basic.tex` at that pin. The proofs are the theorems of
the same names in `LaplacianGrowth.Book` (`LaplacianGrowth/Book/Rotor/ExercisesRangeSharp.lean`).
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.rotor-range-sharp` (65beea4 line 2478): for the rotor walk on `ℤ^2` started at the origin with the clockwise rotor
mechanism, there is an initial rotor configuration for which, for every `n ≥ 1`, the `n`th circuit visits exactly the
diamond `B(0, n) = {x : ‖x‖₁ ≤ n}`, and, for this configuration, `T(n) = (8/3) n^3 + O(n^2)`, `#R_{T(n)} = 2 n^2 + O(n)`
and `#R_{T(n)} / T(n)^{2/3} → (9/8)^{1/3}`.

Reading choices. The walk is `squareClockwise` (the clockwise mechanism of line 76, frozen in `t_square_recurrence`)
started at `0`. "The `n`th circuit visits exactly the diamond" is: the `n`th circuit is complete (`circuitTime ρ 0 n < ⊤`)
and its circuit range `A_n` (`circuitRange`, both endpoints included) is the diamond, written with the `ℓ¹` norm
`|x 0| + |x 1| ≤ n`. `T(n)` is `circuitTime ρ 0 n` (as a natural number, since it is finite), `R_t` is `rotorRange ρ 0 t`
and `#` is `Set.ncard`. Each `O(n^k)` is `∃ C, ∀ n ≥ 1, |… | ≤ C n^k`. The three asymptotic claims are about the same
configuration as the first part: one existential over `ρ` around all four claims. The powers `2/3` and `1/3` are real
powers (`Real.rpow`) of nonnegative reals. -/
def x_rotor_range_sharp : Prop :=
  ∃ ρ : squareClockwise.RotorConfig (∅ : Set (Fin 2 → ℤ)),
    (∀ n : ℕ, 1 ≤ n → squareClockwise.circuitTime ρ 0 n < ⊤ ∧
      squareClockwise.circuitRange ρ 0 n = {x | |x 0| + |x 1| ≤ (n : ℤ)}) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |((squareClockwise.circuitTime ρ 0 n).toNat : ℝ) - 8 / 3 * (n : ℝ) ^ 3| ≤ C * (n : ℝ) ^ 2) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |((squareClockwise.rotorRange ρ 0 (squareClockwise.circuitTime ρ 0 n).toNat).ncard : ℝ) - 2 * (n : ℝ) ^ 2| ≤
        C * (n : ℝ)) ∧
    Filter.Tendsto
      (fun n : ℕ => ((squareClockwise.rotorRange ρ 0 (squareClockwise.circuitTime ρ 0 n).toNat).ncard : ℝ) /
        ((squareClockwise.circuitTime ρ 0 n).toNat : ℝ) ^ ((2 : ℝ) / 3))
      Filter.atTop (nhds ((9 / 8 : ℝ) ^ ((1 : ℝ) / 3)))

end LaplacianGrowth.Book.Statement
