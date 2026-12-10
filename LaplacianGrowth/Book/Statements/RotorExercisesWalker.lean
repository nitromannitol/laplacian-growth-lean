import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Rotor.Experiments
import LaplacianGrowth.Walk.Basic

/-!
# Statements: exercises of `chapter-rotor-basic.tex` on the Eulerian walker and on Schramm's bound

One `Prop` per book `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4` (docstring line
numbers refer to `chapter-rotor-basic.tex` at `65beea4`). The proofs are the theorems of the same names in
`LaplacianGrowth.Book`.

As in `LaplacianGrowth.Book.Statements.Rotor`: an undirected graph with each edge replaced by its two orientations is a
`Digraph V` that is simple and symmetric (`IsSimple`, `IsSymmetric`), connected is `IsStronglyConnected`; the numbering of
the out-edges of each vertex is the rotor mechanism; a rotor configuration is a `G.RotorConfig ∅`; the rotor walk from
`o` is `G.rotorWalk ρ o`, and the directed edge it traverses at step `n` is `G.rotorEdge ρ o n`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.eulerian-walker` (65beea4 line 2469): let `G` be a finite connected undirected graph with at least one edge, each
edge replaced by its two orientations, with a rotor mechanism, an initial rotor at every vertex, and a starting vertex
`o`. Then the rotor walk is eventually periodic, and its eventual period traverses every directed edge exactly once.

Reading choices. The statement is on the sequence `e_n = G.rotorEdge ρ o n` of the directed edges traversed by the walk
(the first vertex of `e_n` is the position at time `n`, so the positions are eventually periodic too). There are a time
`s` and a length `L ≥ 1` with `e_{n + L} = e_n` for all `n ≥ s`; `L` is the eventual period: every `p ≥ 1` with
`e_{n + p} = e_n` for all large `n` is at least `L`; and every directed edge of `G` is `e_{s + i}` for exactly one
`i < L`. "At least one edge": the type of directed edges is nonempty. -/
def x_eulerian_walker : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    Nonempty ((u : V) × Fin (G.deg u)) →
    ∀ (ρ : G.RotorConfig (∅ : Set V)) (o : V), ∃ s L : ℕ, 1 ≤ L ∧
      (∀ n, s ≤ n → G.rotorEdge ρ o (n + L) = G.rotorEdge ρ o n) ∧
      (∀ p, 1 ≤ p → (∃ t, ∀ n, t ≤ n → G.rotorEdge ρ o (n + p) = G.rotorEdge ρ o n) → L ≤ p) ∧
      ∀ e : (u : V) × Fin (G.deg u), ∃! i, i < L ∧ G.rotorEdge ρ o (s + i) = e

/-- The rotors before the `k`th walk (`k = 0, 1, …`) of the experiment of `x.schramm.lower.bound.chan` (65beea4 line
2529): rotor walks are run successively from `o`, each from the pointwise limiting rotor configuration
(`Digraph.limitRotor`) left by the walk before it. -/
noncomputable def walkRotors {V : Type u} [DecidableEq V] (G : Digraph V) (o : V) (ρ : G.RotorConfig (∅ : Set V)) :
    ℕ → G.RotorConfig (∅ : Set V)
  | 0 => ρ
  | k + 1 => G.limitRotor (walkRotors G o ρ k) o

open Classical in
/-- `ℓ_n(ρ, o)` of `x.schramm.lower.bound.chan` (65beea4 line 2529): the total number of visits to `o` made by the first
`n` walks when all of them are transient, and `∞` otherwise (when one of the first `n` walks is recurrent). The visits
of each walk count its time `0`, at which it is at `o`, as the right side of the exercise counts `k = 0`. -/
noncomputable def ellVisits {V : Type u} [DecidableEq V] (G : Digraph V) (o : V) (ρ : G.RotorConfig (∅ : Set V))
    (n : ℕ) : ℕ∞ :=
  if ∃ k, k < n ∧ G.IsRecurrentWalk (walkRotors G o ρ k) o then ⊤
  else ∑ k ∈ Finset.range n, {t : ℕ | G.rotorWalk (walkRotors G o ρ k) o t = o}.encard

/-- Sanity: no walk makes no visit. -/
theorem ellVisits_zero {V : Type u} [DecidableEq V] (G : Digraph V) (o : V) (ρ : G.RotorConfig (∅ : Set V)) :
    ellVisits G o ρ 0 = 0 := by
  simp [ellVisits]

open MeasureTheory in
/-- `x.schramm.lower.bound.chan` (65beea4 line 2527): let `G` be an infinite, connected, locally finite undirected graph,
each edge replaced by its two orientations, with a rotor mechanism, a vertex `o` and an initial rotor configuration `ρ`.
Then `liminf_{n → ∞} ℓ_n(ρ, o) / n ≥ E_o ∑_{k ≥ 0} 1{X_k = o}`, where `(X_k)` is simple random walk on `G` started at `o`.

Reading choices. `ℓ_n(ρ, o)` is `ellVisits` (values in `ℕ∞`); the liminf of `ℓ_n / n` is taken in `ℝ≥0∞`. The right side
is the expected number of visits of simple random walk to `o`, in `ℝ≥0∞`: the integral under `driverLaw` of the number
(in `ℕ∞`) of the times `k ≥ 0` with `X_k = o`, for the walk `walkPath`. Local finiteness holds for every simple symmetric
`Digraph` (out-degrees are finite), as in the frozen `p_reflecting_boundary_one_step`. -/
def x_schramm_lower_bound_chan : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Infinite V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    ∀ (o : V) (ρ : G.RotorConfig (∅ : Set V)),
      ∫⁻ ω, (({k : ℕ | G.walkPath o ω k = o}.encard : ℕ∞) : ENNReal) ∂driverLaw ≤
        Filter.liminf (fun n : ℕ => ((ellVisits G o ρ n : ℕ∞) : ENNReal) / n) Filter.atTop

end LaplacianGrowth.Book.Statement
