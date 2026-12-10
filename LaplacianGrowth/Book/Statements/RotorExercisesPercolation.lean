import LaplacianGrowth.Percolation.AnnulusCycle
import LaplacianGrowth.Book.Statements.Rotor

/-!
# Statements: the exercise of `chapter-rotor-basic.tex` that proves Theorem t.layer

One `Prop` per book `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4` (docstring line
numbers refer to `chapter-rotor-basic.tex` at `65beea4`). The proofs are the theorems of the same names in
`LaplacianGrowth.Book`.

The objects are those of the library `LaplacianGrowth/Percolation/` (`Basic.lean`): a vertex of `ℤ²` is a pair of integers,
the dual vertex `(x + 1/2, y + 1/2)` is stored as `(x, y)`, an edge is its base vertex with a direction, a configuration
`ω : Edge → Bool` has `ω e = true` iff `e` is open, and `percLaw (1/2)` is the law of independent edges, each open with
probability `1/2`. `HCrossing ω a b c d` and `VCrossing ω a b c d` are the horizontal and vertical crossings of the
rectangle `[a, b] × [c, d]`, `DualVCrossing ω m n` the vertical crossing of the dual rectangle `R*` of `[0, m] × [0, n]`,
and `crossProb (1/2) m n` is `Π(m, n)`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth MeasureTheory Percolation

/-- `x.percolation-annulus-cycle` (65beea4 line 2495): independent bond percolation on `ℤ²` with each edge open with
probability `1/2`.
(a) For independent Bernoulli variables `β_1, …, β_N`, the Harris inequality `P(A ∩ B) ≥ P(A) P(B)` for increasing
events `A` and `B`, and `P(A_1 ∩ ⋯ ∩ A_k) ≥ P(A_1) ⋯ P(A_k)` for every `k ≥ 2` and increasing `A_1, …, A_k`.
(b) For `R = [0, m] × [0, n]` with integers `m, n ≥ 1`, exactly one of: `R` has a crossing joining its left and right
sides, `R*` has a crossing joining its bottom and top; and `Π(n, n) ≥ 1/2` for every integer `n ≥ 1`.
(c) `Π(2m - n, 2n) ≥ Π(m, 2n)² / 32` for all integers `n ≥ 1` and `m ≥ 2n`; and there is `c > 0` such that every rectangle
whose shorter side has length at least `2` and whose longer side is at most ten times its shorter side has a crossing
joining its two shorter sides with probability at least `c`.
(d) Crossings of four rectangles of the translate `Θ(ℤ²_{1/2})` of `ℤ²` that form a square annulus around the origin
contain a simple cycle surrounding the origin; and the conclusion of Theorem t.layer.

Reading choices.
(a) The variables are the coordinates of `Fin N → Bool` under the product law of `bernoulliLaw (p i)`, `p i ∈ [0, 1]`
(each `β_i` its own parameter; `true` is `1`); an event determined by them is a subset of `Fin N → Bool`, and increasing
(changing a variable from `0` to `1` cannot destroy it) is `IsUpperSet` for the pointwise order with `false < true`. The
`k` events are indexed by `Fin k`.
(b) A crossing is `HCrossing` / `DualVCrossing` of the library: a path of open (dual) edges inside the rectangle joining
the two sides and meeting them only at its endpoints. As events these are the same as "a path joining the two sides"
(the solution, line 5204: "a crossing may be assumed to meet the two sides it joins only at its endpoints"). "Exactly
one" is `Xor`, for every configuration. `Π(n, n) = crossProb (1/2) n n`.
(c) A rectangle `[a, b] × [c', d']` with integer endpoints, at any position: if `d' - c'` is the shorter side (`≥ 2`) and
`b - a ≤ 10 (d' - c')`, a horizontal crossing (joining the shorter sides); if `b - a` is the shorter side, a vertical
crossing. For a square both are claimed.
(d) The translate `Θ(ℤ²_{1/2}) = (ℤ + 1/2) × ℤ` is the lattice of `LatCycle` (`HalfDualMap.lean`): the vertex `(a, w)`
of `ℤ²` stands at `(u, v) = (a - 1/2, w)`, and a simple cycle is a `LatCycle` (at least three distinct vertices,
consecutive ones adjacent); surrounding the origin is `LatCycle.Surrounds` (the origin is off the closed polygon and in a
bounded component of its complement). The square annulus is that of the solution (Step 7): for integers `ℓ ≥ 1` and
`N ≥ ℓ + 3`, the rectangles `R₁ = [1 - N, N] × [ℓ + 2, N]`, `R₂ = [ℓ + 3, N] × [-N, N]` and their reflections `R₃`, `R₄`
in the origin, in the vertex coordinates `(a, w)`; their crossings are those of `FrameCrossings` (`R₁`, `R₃` joined
left to right, `R₂`, `R₄` bottom to top). `W₀` is any set of edges of the four rectangles that contains the four
crossings (for instance their union), and the cycle has all its edges in `W₀`. The conclusion of Theorem t.layer is the
frozen `Statement.t_layer`. -/
def x_percolation_annulus_cycle : Prop :=
  -- (a)
  (∀ (N : ℕ) (p : Fin N → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    (∀ A B : Set (Fin N → Bool), IsUpperSet A → IsUpperSet B →
      Measure.pi (fun i => bernoulliLaw (p i)) A * Measure.pi (fun i => bernoulliLaw (p i)) B ≤
        Measure.pi (fun i => bernoulliLaw (p i)) (A ∩ B)) ∧
    ∀ k : ℕ, 2 ≤ k → ∀ A : Fin k → Set (Fin N → Bool), (∀ j, IsUpperSet (A j)) →
      ∏ j, Measure.pi (fun i => bernoulliLaw (p i)) (A j) ≤ Measure.pi (fun i => bernoulliLaw (p i)) (⋂ j, A j)) ∧
  -- (b)
  ((∀ m n : ℤ, 1 ≤ m → 1 ≤ n → ∀ ω : Config, Xor (HCrossing ω 0 m 0 n) (DualVCrossing ω m n)) ∧
    ∀ n : ℤ, 1 ≤ n → 2⁻¹ ≤ crossProb (1 / 2) n n) ∧
  -- (c)
  ((∀ n m : ℤ, 1 ≤ n → 2 * n ≤ m →
      crossProb (1 / 2) m (2 * n) ^ 2 / 32 ≤ crossProb (1 / 2) (2 * m - n) (2 * n)) ∧
    ∃ c : ℝ, 0 < c ∧
      (∀ a b c' d' : ℤ, 2 ≤ d' - c' → d' - c' ≤ b - a → b - a ≤ 10 * (d' - c') →
        ENNReal.ofReal c ≤ percLaw (1 / 2) {ω | HCrossing ω a b c' d'}) ∧
      (∀ a b c' d' : ℤ, 2 ≤ b - a → b - a ≤ d' - c' → d' - c' ≤ 10 * (b - a) →
        ENNReal.ofReal c ≤ percLaw (1 / 2) {ω | VCrossing ω a b c' d'})) ∧
  -- (d)
  ((∀ N ℓ : ℤ, 1 ≤ ℓ → ℓ + 3 ≤ N → ∀ W₀ : Edge → Prop, FrameCrossings W₀ N ℓ →
      (∀ e, W₀ e → EdgeInRect (1 - N) N (ℓ + 2) N e ∨ EdgeInRect (ℓ + 3) N (-N) N e ∨
        EdgeInRect (1 - N) N (-N) (-(ℓ + 2)) e ∨ EdgeInRect (1 - N) (-(ℓ + 2)) (-N) N e) →
      ∃ Λ : LatCycle, (∀ i, W₀ (Percolation.edgeOf (Λ.vtx i) (Λ.vtx (finRotate Λ.len i)))) ∧ Λ.Surrounds) ∧
    t_layer)

end LaplacianGrowth.Book.Statement
