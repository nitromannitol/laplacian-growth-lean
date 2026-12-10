import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Graph.Eulerian
import LaplacianGrowth.Divisible.RandomInitial
import LaplacianGrowth.Lattice.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Statements: `x.explodesbutlimitexists` of `chapter-divisible-sandpile.tex` (book pin `65beea4`)

Exercise lines 1571-1598. Standing assumptions as in `Book/Statements/DivisibleSandpile.lean`: `G` undirected (simple
and symmetric), locally finite, connected, with at least two vertices. Toppling sequences are `v : ℕ → V`, thorough
when `IsThorough v`; `σ_k` of eq. `defsigmak` is `divConfig σ v k`; stabilization is `DivStabilizes`. `ℤ` is
`Fin 1 → ℤ` with the lattice digraph `zd 1` (as in `Book/Statements/DivisibleScaling.lean`), and the configuration
`σ = 1 + δ_0` of (b) is `diracPlusOne 0 1` (`Divisible/RandomInitial.lean`). No object is new.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph Filter Topology

/-- `x.explodesbutlimitexists` (65beea4 line 1571), in the case `u_∞ ≡ ∞` of `l.dichot-odometer`.
(a) On a locally finite connected graph, if `σ` does not stabilize but its configurations `σ_k` converge pointwise
along some thorough toppling sequence, the limit is identically `1`.
(b) On `ℤ` with `σ = 1 + δ_0`, there is a toppling sequence as in (a): `σ` does not stabilize, and some thorough
toppling sequence has pointwise convergent `σ_k` (some limit at each site).
(c) For the same `σ`, some thorough toppling sequence has `max_v (σ_k(v) - 1) = O(k^{-α})` for a constant `α > 0`
("describe": an existence statement). Reading: `σ_k(v) - 1 ≤ C k^{-α}` for all sites `v` and all `k ≥ 1`, for some
constant `C` (the bound after every toppling, not only at the ends of the rounds of the solution).
(d) For the same `σ`, some thorough toppling sequence has `σ_k` not convergent. Reading, as the solution shows it:
the mass `σ_k(0)` at the origin does not converge (so `σ_k` converges neither pointwise nor in any stronger sense).
Reading of "converge pointwise": `Tendsto (fun k => σ_k(x)) atTop (𝓝 (L x))` for every `x`, with the limit
`L : V → ℝ` in (a). -/
def x_explodesbutlimitexists : Prop :=
  (∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ : V → ℝ, ¬ G.DivStabilizes σ → ∀ v : ℕ → V, IsThorough v → ∀ L : V → ℝ,
      (∀ x, Tendsto (fun k => G.divConfig σ v k x) atTop (𝓝 (L x))) → L = 1) ∧
  (¬ (zd 1).DivStabilizes (diracPlusOne 0 1) ∧
    ∃ v : ℕ → (Fin 1 → ℤ), IsThorough v ∧
      ∀ x, ∃ L : ℝ, Tendsto (fun k => (zd 1).divConfig (diracPlusOne 0 1) v k x) atTop (𝓝 L)) ∧
  (∃ v : ℕ → (Fin 1 → ℤ), IsThorough v ∧ ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ x,
    (zd 1).divConfig (diracPlusOne 0 1) v k x - 1 ≤ C * (k : ℝ) ^ (-α)) ∧
  (∃ v : ℕ → (Fin 1 → ℤ), IsThorough v ∧
    ¬ ∃ L : ℝ, Tendsto (fun k => (zd 1).divConfig (diracPlusOne 0 1) v k 0) atTop (𝓝 L))

end LaplacianGrowth.Book.Statement
