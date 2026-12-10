import LaplacianGrowth.Book.Statements.Rotor
import Mathlib.Data.Real.ENatENNReal

/-!
# Statements: an exercise of `chapter-rotor-basic.tex` (uniform rotor walk on the `F`-lattice returns late)

One `Prop` per exercise (book pin `65beea4`): `x.f-lattice-no-return`. Docstring line numbers are lines of
`chapter-rotor-basic.tex` of `65beea4`. No new definition is needed.

Readings, in the objects of the frozen `t_quant_recurrence` and `t_directed_recurrent`:

* Uniform rotor walk started at `0` on the `F`-lattice: the rotor walk `DirectedLattice.fLattice.digraph.rotorWalk ρ 0`
  with `ρ` distributed according to `uniformRotorLaw`.
* The odometer `u_t(0)` of `eq:odometer-rotor-walk` (line 836) is `rotorOdometer ρ 0 t 0`, the number of times
  `0 ≤ r < t` with `X_r = 0`.
* The first return time to `0` is `min {t ≥ 1 : X_t = 0}` in `ℕ∞` (`⊤` if the walk never returns), and its expectation is
  the lower Lebesgue integral of its image in `ℝ≥0∞`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph MeasureTheory

open Classical in
/-- `x.f-lattice-no-return` (65beea4 line 2506, statement lines 2507-2514): consider uniform rotor walk started at `0` on
the `F`-lattice, with the odometer `u_t` of `eq:odometer-rotor-walk`. Then `ℙ{u_t(0) = 1} ≥ 1/(2t-1)` for every integer
`t ≥ 2`; the first return time to `0` has infinite expectation; and for every `a > 1` and `c > 0`, the inequality in
`t.quant-recurrence`, `ℙ{u_t(0) < c log t} ≤ t^{-a}`, fails for all sufficiently large `t`.

(reading: three conjuncts. (1) for every `t ≥ 2`, `ENNReal.ofReal (1 / (2t - 1)) ≤ ℙ{u_t(0) = 1}`. (2) the first
return time `T(ρ) = min {t ≥ 1 : X_t = 0}` (`⊤` if there is none) satisfies `∫⁻ T dℙ = ⊤`. (3) for all real `a > 1` and
`c > 0` there is `t₁` such that for every integer `t ≥ t₁`, `ℙ{u_t(0) < c log t} > t^{-a}`: the negation of the inequality
of `t_quant_recurrence`, with `a` and `c` in the places of its constants.) -/
def x_f_lattice_no_return : Prop :=
  (∀ t : ℕ, 2 ≤ t →
    ENNReal.ofReal (1 / (2 * (t : ℝ) - 1)) ≤
      DirectedLattice.fLattice.digraph.uniformRotorLaw
        {ρ | DirectedLattice.fLattice.digraph.rotorOdometer ρ 0 t 0 = 1}) ∧
  (∫⁻ ρ, (((if h : ∃ t : ℕ, 1 ≤ t ∧ DirectedLattice.fLattice.digraph.rotorWalk ρ 0 t = 0 then
        ((Nat.find h : ℕ) : ℕ∞) else ⊤ : ℕ∞) : ENNReal)) ∂DirectedLattice.fLattice.digraph.uniformRotorLaw) = ⊤ ∧
  ∀ a c : ℝ, 1 < a → 0 < c → ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    ENNReal.ofReal ((t : ℝ) ^ (-a)) <
      DirectedLattice.fLattice.digraph.uniformRotorLaw
        {ρ | ((DirectedLattice.fLattice.digraph.rotorOdometer ρ 0 t 0 : ℕ) : ℝ) < c * Real.log t}

end LaplacianGrowth.Book.Statement
