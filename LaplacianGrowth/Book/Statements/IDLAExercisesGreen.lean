import LaplacianGrowth.Growth.IDLA.Defs
import LaplacianGrowth.Growth.DivisibleScaling.Defs
import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Walk.Basic

/-!
# Statements: exercises `x.greensquotient` and `x.fat-event` of `chapter-idla-single-source.tex`

One `Prop` per book `\label`. Book pin `65beea4`; docstring line numbers are lines of `chapter-idla-single-source.tex`
at that pin. The readings are those of `Book/Statements/IDLA.lean`: `ℤ^d` is `Fin d → ℤ` with the lattice digraph
`zd d`; `|x|` is `zdNorm x`; `𝔹_r` is `zdBall d r`; `ω_d` is `unitBallVolume d`; `∂B` is the outer boundary
`(zd d).outerBoundary B`; the radius `r = (n/ω_d)^{1/d}` is `pointSourceRadius d n`; the cube `𝒬(x, h)` is
`zdCube d x h`; a probability `P_y{E}` for one walk from `y` is `(driverLaw {ω | E}).toReal` with the walk
`(zd d).walkPath y ω`; hitting times `τ_A` are `Digraph.hitTime A` in `ℕ∞`; `𝒢_B` is the killed Green function
`zdKilledGreen d B` (`eq:thegreenkernel`), read in `ℝ` with `.toReal`, as in `l_idla_product`. No object is new.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth

/-- `x.greensquotient` (65beea4 line 911, statement lines 913-921): let `d ≥ 1`, let `B ⊂ ℤ^d` be finite, and let
`𝒢_B` be the Green function used in Section `s.idla.point.inner`. For `y, z ∈ B`,
`P_y{τ_z < τ_{∂B}} = 𝒢_B(y, z) / 𝒢_B(z, z)`.

(reading: `B` is a `Finset`; `𝒢_B` is `zdKilledGreen d B`, the Green function of `l_idla_product` and `t_IDLAinner`,
finite because `B` is finite, read in `ℝ` with `.toReal`; `τ_z` is the hitting time of `{z}`, with time `0` allowed,
and `τ_{∂B}` the hitting time of the outer boundary of `B`, both in `ℕ∞`, and the event is the strict inequality
there; the last sentence of the exercise, on `x.extremeannular`, is a remark and is not stated.) -/
def x_greensquotient : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ B : Finset (Fin d → ℤ), ∀ y ∈ B, ∀ z ∈ B,
    (driverLaw {ω | Digraph.hitTime {z} ((zd d).walkPath y ω) <
        Digraph.hitTime ((zd d).outerBoundary ↑B) ((zd d).walkPath y ω)}).toReal =
      (zdKilledGreen d ↑B y z).toReal / (zdKilledGreen d ↑B z z).toReal

/-- `x.fat-event` (65beea4 line 971, statement lines 973-987): the geometric estimates used in the proof of
`t.idlaweak`. Let `d ≥ 2`, let `n` be a positive integer and `r = (n/ω_d)^{1/d}`. Let `η ≥ 2` be real and `ρ` a
positive integer with `η ≤ ρ ≤ r/2`. Suppose `I ⊂ 𝔹_{r-η}` contains `𝔹_{r-ρ}`. (1) `n - #I ≤ C ρ r^{d-1}` for a constant
`C = C(d) < ∞`. Let `m` be a positive integer with `m ≥ 12√d`, let `z ∈ ∂𝔹_{r+m}` and `s = ⌊(m-1)/(3√d)⌋`.
(2) `s ≥ m/(6√d)` and `𝒬(z, 3s)` is disjoint from `𝔹_{r-η} ∪ ∂𝔹_{r-η}`. (3) For every fixed `b > 0` there is a
constant `C = C(b, d)` such that `n - #I ≤ b s^d` whenever `m^d ≥ C ρ r^{d-1}`.

(reading: the statement is the conjunction of (1), (2), (3), each under all the hypotheses that precede it in the
exercise; `C = C(d)` comes right after `d` and `C = C(b, d)` right after `b`, before every other datum; `I` is a
`Finset` and `#I` its cardinality; `s` is the natural number `⌊(m-1)/(3√d)⌋₊` (the quotient is positive), so that
`𝒬(z, 3s)` is `zdCube d z (3 * s)`; `r^{d-1}`, `m^d`, `s^d` are natural powers as in `t_idlaweak`; disjointness is
stated pointwise: no site of the cube is in `𝔹_{r-η}` or in `∂𝔹_{r-η}`.) -/
def x_fat_event : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → ∀ η : ℝ, 2 ≤ η →
      ∀ ρ : ℕ, 1 ≤ ρ → η ≤ ρ → (ρ : ℝ) ≤ r / 2 →
      ∀ I : Finset (Fin d → ℤ), (↑I : Set (Fin d → ℤ)) ⊆ zdBall d (r - η) → zdBall d (r - ρ) ⊆ ↑I →
        (n : ℝ) - I.card ≤ C * ρ * r ^ (d - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → ∀ η : ℝ, 2 ≤ η →
      ∀ ρ : ℕ, 1 ≤ ρ → η ≤ ρ → (ρ : ℝ) ≤ r / 2 →
      ∀ I : Finset (Fin d → ℤ), (↑I : Set (Fin d → ℤ)) ⊆ zdBall d (r - η) → zdBall d (r - ρ) ⊆ ↑I →
      ∀ m : ℕ, 1 ≤ m → 12 * Real.sqrt d ≤ m → ∀ z ∈ (zd d).outerBoundary (zdBall d (r + m)),
      ∀ s : ℕ, s = ⌊((m : ℝ) - 1) / (3 * Real.sqrt d)⌋₊ →
        (m : ℝ) / (6 * Real.sqrt d) ≤ s ∧
        ∀ x ∈ zdCube d z (3 * s), x ∉ zdBall d (r - η) ∧ x ∉ (zd d).outerBoundary (zdBall d (r - η))) ∧
    (∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → ∀ η : ℝ, 2 ≤ η →
      ∀ ρ : ℕ, 1 ≤ ρ → η ≤ ρ → (ρ : ℝ) ≤ r / 2 →
      ∀ I : Finset (Fin d → ℤ), (↑I : Set (Fin d → ℤ)) ⊆ zdBall d (r - η) → zdBall d (r - ρ) ⊆ ↑I →
      ∀ m : ℕ, 1 ≤ m → 12 * Real.sqrt d ≤ m → ∀ z ∈ (zd d).outerBoundary (zdBall d (r + m)),
      ∀ s : ℕ, s = ⌊((m : ℝ) - 1) / (3 * Real.sqrt d)⌋₊ →
        C * ρ * r ^ (d - 1) ≤ (m : ℝ) ^ d → (n : ℝ) - I.card ≤ b * (s : ℝ) ^ d)

end LaplacianGrowth.Book.Statement
