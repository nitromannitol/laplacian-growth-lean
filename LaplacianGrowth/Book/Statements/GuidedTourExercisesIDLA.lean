import LaplacianGrowth.Growth.IDLA.Defs
import LaplacianGrowth.Potential.GreenZd
import Mathlib.Probability.ConditionalProbability

/-!
# Statements: two exercises of `chapter-guided-tour.tex` on internal DLA

One `Prop` per exercise, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4`; docstring line
numbers are lines of `chapter-guided-tour.tex` at `65beea4`. The proofs are the theorems of the same names in
`LaplacianGrowth.Book` (`LaplacianGrowth/Book/GuidedTour/ExercisesIDLA.lean`).

Readings common to both statements:

* `ℝ^d` is the library's `EucSpace d` with the Euclidean distance; the lattice `r⁻¹ℤ^d` is `latticeDelta d r⁻¹` (the
  points all of whose coordinates are integer multiples of `r⁻¹`).
* Internal DLA is the library's `idlaCluster d s ω n` under `walksLaw` (the readings of
  `LaplacianGrowth/Book/Statements/IDLA.lean`); `ℤ` is `ℤ^1 = Fin 1 → ℤ` with the lattice digraph `zd 1` (the two
  out-edges of `x` go to `x + 1` and `x - 1`), the site `k ∈ ℤ` being `fun _ => k`, and "started from the origin" is
  `s = fun _ => 0`.
-/

open MeasureTheory

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth

/-- The convergence `D_r → Ω` of `x.limitdeterminesclosure` (65beea4 lines 570-574): for all `ε > 0` and all
sufficiently large `r`, the set `D_r` contains every point `x ∈ r⁻¹ℤ^d` such that the closed ball `B(x, ε)` is
contained in `Ω`, and every point of `D_r` lies at distance less than `ε` from `Ω`.

(reading: the family is `D : ℝ → Set (EucSpace d)`, of which only the values at `r ≥ 1` enter; "all sufficiently large
`r`" is `∃ R, ∀ r ≥ R` with `r ≥ 1`; "`x` lies at distance less than `ε` from `Ω`" is `∃ y ∈ Ω, dist x y < ε`, which is
`inf_{y ∈ Ω} |x - y| < ε` for nonempty `Ω` and fails for empty `Ω`, the infimum over the empty set being `+∞`. That
`D_r ⊂ r⁻¹ℤ^d` and that `Ω` is open are hypotheses of the statement, not parts of this definition.) -/
def LatticeSetsConverge (d : ℕ) (D : ℝ → Set (EucSpace d)) (Ω : Set (EucSpace d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → 1 ≤ r →
    (∀ x ∈ latticeDelta d r⁻¹, Metric.closedBall x ε ⊆ Ω → x ∈ D r) ∧
      ∀ x ∈ D r, ∃ y ∈ Ω, dist x y < ε

/-- `x.limitdeterminesclosure` (65beea4 line 568, statement lines 569-579): let `d ≥ 1` be an integer and let
`D_r ⊂ r⁻¹ℤ^d` for each real `r ≥ 1`. (i) If `Ω₁` and `Ω₂` are open subsets of `ℝ^d` such that `D_r → Ω₁` and
`D_r → Ω₂`, then the closures of `Ω₁` and `Ω₂` are equal. (ii) The limit need not be unique: if `D_r` is the set of
points of `r⁻¹ℤ²` in the open unit disk, then `D_r` converges both to this disk and to the disk with the segment
`[0,1) × {0}` removed.

(reading: `D_r → Ω` is `LatticeSetsConverge d D Ω`; the open unit disk is `Metric.ball (0 : EucSpace 2) 1`; the two
coordinates of a point `x` of `ℝ²` are `x 0` and `x 1`, and the segment `[0,1) × {0}` is
`{x | 0 ≤ x 0 ∧ x 0 < 1 ∧ x 1 = 0}`; the statement is the conjunction of (i) and (ii). In (ii) the family is defined
for every real `r`, by the same formula. Since the book writes `D_r → Ω` only for open `Ω` and says that the limit is
not unique, (ii) has two further conjuncts after the two convergences: the disk with the segment removed is open, and
it is not equal to the disk.) -/
def x_limitdeterminesclosure : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ D : ℝ → Set (EucSpace d), (∀ r : ℝ, 1 ≤ r → D r ⊆ latticeDelta d r⁻¹) →
    ∀ Ω₁ Ω₂ : Set (EucSpace d), IsOpen Ω₁ → IsOpen Ω₂ →
      LatticeSetsConverge d D Ω₁ → LatticeSetsConverge d D Ω₂ → closure Ω₁ = closure Ω₂) ∧
  (LatticeSetsConverge 2 (fun r => latticeDelta 2 r⁻¹ ∩ Metric.ball (0 : EucSpace 2) 1)
      (Metric.ball (0 : EucSpace 2) 1) ∧
    LatticeSetsConverge 2 (fun r => latticeDelta 2 r⁻¹ ∩ Metric.ball (0 : EucSpace 2) 1)
      (Metric.ball (0 : EucSpace 2) 1 \ {x | 0 ≤ x 0 ∧ x 0 < 1 ∧ x 1 = 0}) ∧
    IsOpen (Metric.ball (0 : EucSpace 2) 1 \ {x | 0 ≤ x 0 ∧ x 0 < 1 ∧ x 1 = 0}) ∧
    Metric.ball (0 : EucSpace 2) 1 \ {x | 0 ≤ x 0 ∧ x 0 < 1 ∧ x 1 = 0} ≠ Metric.ball (0 : EucSpace 2) 1)

/-- `x.idla-line` (65beea4 line 552, statement lines 553-560): consider internal DLA on `ℤ` started from the origin.
After `n ≥ 1` particles have stopped, the cluster is an interval `A_n = {-a_n, …, b_n}`, where `a_n + b_n = n - 1`.
(a) Given `A_n`, the next particle stops at `-a_n - 1` with probability `(b_n + 1)/(n + 1)`.
(b) `E[(a_n - b_n)²] = (n + 1)/3` for every `n ≥ 2`.

(reading: `A_n` is `idlaCluster 1 (fun _ => 0) ω n` under `walksLaw`, `ℤ` being `Fin 1 → ℤ` (file header). The
interval `{-a, …, b}` with `a, b : ℕ` is the set `{x | -a ≤ x 0 ∧ x 0 ≤ b}`, and `A_n = {-a, …, b}` is equality of
the cluster, as a set, with it. The statement is the conjunction of three parts.
Setup, the sentence "the cluster is an interval": for every `n ≥ 1`, almost surely, there are `a, b : ℕ` with
`a + b = n - 1` and `A_n = {-a, …, b}` (almost surely and not surely: a walk that never leaves the cluster adds no
site, an event of probability zero).
(a) is the conditional probability given the cluster, on every cluster of positive probability: for every `n ≥ 1` and
`a, b : ℕ` with `a + b = n - 1` such that the event `{A_n = {-a, …, b}}` has positive probability, the conditional
probability `ProbabilityTheory.cond walksLaw {A_n = {-a, …, b}}` of the event that the site `-a - 1` belongs to
`A_{n+1}` is `(b + 1)/(n + 1)`; the next particle, particle `n` of the library's numbering from `0`, "stops at
`-a - 1`" exactly when `-a - 1`, a site outside `A_n`, belongs to `A_{n+1} = A_n ∪ {the site where it stops}`.
(b) is for every `n ≥ 2`, with `a_n`, `b_n` determined by `A_n = {-a_n, …, b_n}`: the expectation of the function
`(a_n - b_n)²` of the cluster is the sum over the pairs `(a, b)` with `a + b = n - 1` (`a` in `Finset.range n` and
`b = n - 1 - a`, a natural number) of `(a - b)²` times the probability of `{A_n = {-a, …, b}}`; by the setup part these
events carry all the mass.) -/
def x_idla_line : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂walksLaw, ∃ a b : ℕ, a + b = n - 1 ∧
      (↑(idlaCluster 1 (fun _ => 0) ω n) : Set (Fin 1 → ℤ)) = {x | -(a : ℤ) ≤ x 0 ∧ x 0 ≤ (b : ℤ)}) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ a b : ℕ, a + b = n - 1 →
      walksLaw {ω | (↑(idlaCluster 1 (fun _ => 0) ω n) : Set (Fin 1 → ℤ)) = {x | -(a : ℤ) ≤ x 0 ∧ x 0 ≤ (b : ℤ)}} ≠ 0 →
      (ProbabilityTheory.cond walksLaw
          {ω | (↑(idlaCluster 1 (fun _ => 0) ω n) : Set (Fin 1 → ℤ)) = {x | -(a : ℤ) ≤ x 0 ∧ x 0 ≤ (b : ℤ)}}
          {ω | (fun _ => -(a : ℤ) - 1) ∈ idlaCluster 1 (fun _ => 0) ω (n + 1)}).toReal =
        ((b : ℝ) + 1) / ((n : ℝ) + 1)) ∧
  (∀ n : ℕ, 2 ≤ n →
      ∑ a ∈ Finset.range n, ((a : ℝ) - ((n - 1 - a : ℕ) : ℝ)) ^ 2 *
          (walksLaw {ω | (↑(idlaCluster 1 (fun _ => 0) ω n) : Set (Fin 1 → ℤ)) =
            {x | -(a : ℤ) ≤ x 0 ∧ x 0 ≤ ((n - 1 - a : ℕ) : ℤ)}}).toReal =
        ((n : ℝ) + 1) / 3)

end LaplacianGrowth.Book.Statement
