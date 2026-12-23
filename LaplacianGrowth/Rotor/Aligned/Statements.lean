/-
Aligned rotor aggregation in the plane: the statements. Definitions and `def ... : Prop` only, no proof.

* `ℤ²` is `Fin 2 → ℤ`; `zd 2` is the lattice digraph; its out-edges are numbered 0 east, 1 north, 2 west, 3 south.
* `zdNorm` is the Euclidean norm; `zdBall 2 s = {y | zdNorm y < s}` is the open ball, empty for `s ≤ 0`.
* `IsStackAggregate ρ σ₀ A v`: some finite sequence of legal moves (a move at a site needs at least two particles there)
  ends with at most one particle everywhere, `A` is the set of occupied sites and `v` counts the moves made at each site.
  The process that releases the particles one at a time is `released`; `alignedRelease` says that it gives such `A`, `v`.
-/
import LaplacianGrowth.Stack.Existence
import LaplacianGrowth.Potential.GreenZd

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack

/-! ### The mechanism -/

/-- At every site the departures go east, south, west, north, and again: indices 0, 3, 2, 1 of `zd 2`, period four,
the same at every site. In terms of rotors: all point north at first, and a rotor turns clockwise by one before it is used. -/
def alignedStack : Stacks (zd 2) := fun _ j =>
  (![0, 3, 2, 1] : Fin 4 → Fin 4) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩

/-- Check of the definition: the heads of the departures from `x` are east, south, west, north with period four. -/
def alignedStack_departures : Prop :=
  ∀ (x : Fin 2 → ℤ) (k : ℕ),
    (zd 2).head x (alignedStack x (4 * k)) = x + ![1, 0] ∧
    (zd 2).head x (alignedStack x (4 * k + 1)) = x + ![0, -1] ∧
    (zd 2).head x (alignedStack x (4 * k + 2)) = x + ![-1, 0] ∧
    (zd 2).head x (alignedStack x (4 * k + 3)) = x + ![0, 1]

/-- The stacks are rotor stacks in the sense of the library, so its theorems on rotor aggregation apply. -/
def alignedStack_isRotorStack : Prop := IsRotorStack alignedStack

/-! ### The process: one particle after another

A particle stops at the first unoccupied site it reaches; at an occupied site it makes the next departure. The
state is the library's `StackState`: `σ` counts the particles at each site, `used x` the departures made from `x` so far
(it is kept between particles). The walk is the library's `stackWalk` (`Stack/Existence.lean`),
the particle that follows the successive arrows of the stacks. -/

/-- The walk of a new particle from the origin on top of the state `s`: the state and its site after `t` steps. -/
def newWalk (s : StackState (Fin 2 → ℤ)) (t : ℕ) : StackState (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
  stackWalk alignedStack ⟨s.σ + Pi.single 0 1, s.used⟩ 0 t

/-- The number of steps until the new particle first stands at a site that was unoccupied before its release. `sInf` of
the empty set is `0`; `alignedRelease` asserts that the set is not empty. -/
noncomputable def stopTime (s : StackState (Fin 2 → ℤ)) : ℕ := sInf {t | s.σ (newWalk s t).2 = 0}

/-- The state after the first `n` particles have been released and have stopped. -/
noncomputable def released : ℕ → StackState (Fin 2 → ℤ)
  | 0 => StackState.init 0
  | n + 1 => (newWalk (released n) (stopTime (released n))).1

/-- Every particle stops, and after `n` particles the occupied set `A` and the departure counts `used` are those of the
library's aggregate, which is unique (`IsStackAggregate.unique`); `alignedCircularity` speaks of these. -/
def alignedRelease : Prop :=
  (∀ n : ℕ, ∃ t, (released n).σ (newWalk (released n) t).2 = 0) ∧
  ∀ n : ℕ, ∃ A : Set (Fin 2 → ℤ), (released n).σ = A.indicator 1 ∧
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A (released n).used

/-! ### The theorem -/

/-- **Main theorem.** Constant radial error. One absolute `C`; every `n ≥ 1`.

The statement also asserts that an aggregate exists, so that the inclusions are not empty of content.
`{x | 0 < v x}` is the set of sites that made a departure. `C` may be any real; a large `C` empties the inner ball only
for bounded `n`, so the statement is not true for a trivial reason. -/
def alignedCircularity : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = Real.sqrt (n / Real.pi) →
    (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v) ∧
    ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      zdBall 2 (r - C) ⊆ {x | 0 < v x} ∧ {x | 0 < v x} ⊆ A ∧ A ⊆ zdBall 2 (r + C)

/-! ### Optional: where the j-th particle settles -/

/-- The `j`-th particle adds exactly one site, and that site is within a constant of the circle of radius `√(j/π)`. -/
def alignedSettling : Prop :=
  ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
    ∀ (A A' : Set (Fin 2 → ℤ)) (v v' : (Fin 2 → ℤ) → ℕ),
      IsStackAggregate alignedStack (Pi.single 0 ((j - 1 : ℕ) : ℤ)) A v →
      IsStackAggregate alignedStack (Pi.single 0 (j : ℤ)) A' v' →
        A ⊆ A' ∧ (A' \ A).ncard = 1 ∧ ∀ x ∈ A' \ A, |zdNorm x - Real.sqrt (j / Real.pi)| ≤ C

/-! ### Initial estimates and the lattice kernel -/

/-- The occupied sites have positive density away from the source. -/
def occupiedDensity : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      ∀ x ∈ A, ∀ ρ : ℝ, 1 ≤ ρ → ρ < zdNorm x → c * ρ ^ 2 ≤ ((A ∩ zdBallAt 2 x ρ).ncard : ℝ)

/-- `U = u/4` grows at most quadratically from a site that made no departure. -/
def quadraticGrowth : Prop :=
  ∃ (C : ℝ) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      ∀ x y : Fin 2 → ℤ, v y = 0 → 3 * zdNorm (x - y) + 10 < zdNorm y →
        (v x : ℝ) / 4 ≤ C * zdNorm (x - y) ^ 2

/-- The value of the potential kernel `K₀ = potentialKernel 2` far from `0`
(`Δ a = δ₀`, `a 0 = 0`, with the unnormalized lattice Laplacian). -/
def kernelAsymptotics : Prop :=
  ∃ κ C : ℝ, ∀ x : Fin 2 → ℤ, x ≠ 0 →
    |potentialKernel 2 x - (1 / (2 * Real.pi) * Real.log (zdNorm x) + κ)| ≤ C / zdNorm x ^ 2

/-- The first difference of `f` in the direction `e`. -/
def latticeDiff (e : Fin 2 → ℤ) (f : (Fin 2 → ℤ) → ℝ) : (Fin 2 → ℤ) → ℝ := fun x => f (x + e) - f x

/-- Every product of `k` unit first differences of `K₀` decays like `(1 + |x|)^(-k)`. -/
def kernelDifferences : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ l : List (Fin 2 → ℤ), l.length = k → (∀ e ∈ l, zdNorm e = 1) →
    ∀ x : Fin 2 → ℤ, |l.foldr latticeDiff (potentialKernel 2) x| ≤ C / (1 + zdNorm x) ^ k

/-- A logarithmic shape theorem on both sides. For the outer
side the library has only `(log r)²` (`t_rotor_shape`). The inner side is about the sites that fired, not about `A`. -/
def logShape : Prop :=
  ∃ C r₀ : ℝ, ∀ n : ℕ, ∀ r : ℝ, r = Real.sqrt (n / Real.pi) → r₀ ≤ r →
    ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      zdBall 2 (r - C * Real.log r) ⊆ {x | 0 < v x} ∧ A ⊆ zdBall 2 (r + C * Real.log r)

end AlignedRotor
