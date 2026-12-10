import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Divisible.ExercisesStabilizableThreshold
import LaplacianGrowth.Rotor.Recurrence
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Statements: three exercises of `chapter-divisible-sandpile.tex` (book pin `65beea4`)

`x.finite-stabilizable` (line 1545), `x.divsandwithcapacity` (1556) and `x.2explodes` (1596), the three applications of
the least action principle `t.LAP`. Standing assumptions as in `Book/Statements/DivisibleFoundations.lean`: `G`
undirected (simple and symmetric), locally finite (built into `Digraph`), connected, with at least two vertices. The
Laplacian is `G.laplacian`, `Δf(v) = ∑_{w ∼ v} (f(w) - f(v))`, and "stabilizes" is `DivStabilizes`
(`d.def:stabilizable`).

The generalized divisible sandpile of `x.divsandwithcapacity` is `ThresholdStabilizes`, defined in the library file
`LaplacianGrowth/Divisible/ExercisesStabilizableThreshold.lean` by repeating `divTopple`, `divConfig`, `divOdometer`,
`divOdometerLim` and `DivStabilizes` with `θ` in place of `1`. No other object is new.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph Filter

/-- `x.finite-stabilizable` (65beea4 line 1545): on a finite connected graph with at least two vertices, `σ : V → ℝ`
is stabilizable if and only if `∑_{v ∈ V} σ(v) ≤ |V|`. Readings: "stabilizable" is "stabilizes" in the sense of
`d.def:stabilizable` (`DivStabilizes`); finite is `Fintype V`; every `σ`. -/
def x_finite_stabilizable : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    Nontrivial V → ∀ σ : V → ℝ, G.DivStabilizes σ ↔ ∑ v, σ v ≤ (Fintype.card V : ℝ)

/-- `x.divsandwithcapacity` (65beea4 line 1560): on a locally finite connected graph, for `σ, θ : V → ℝ`, `σ`
stabilizes for the generalized divisible sandpile, in which each vertex `v` has threshold `θ(v)` and distributes all
mass in excess of `θ(v)` equally among its neighbours, if and only if `σ - θ + 1` stabilizes for the usual divisible
sandpile. Readings: the generalized sandpile is `ThresholdStabilizes θ σ` (toppling `x` adds
`((σ(x) - θ(x))_+ / deg x) Δ δ_x`; "stabilizes" as in `d.def:stabilizable`, some thorough toppling sequence has a
finite odometer); "the usual divisible sandpile is the case `θ ≡ 1`" is the library fact `thresholdStabilizes_one`;
every `σ` and `θ`, no sign condition on `θ`. -/
def x_divsandwithcapacity : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ θ : V → ℝ, G.ThresholdStabilizes θ σ ↔ G.DivStabilizes (σ - θ + 1)

/-- `x.2explodes` (65beea4 line 1600), the constant configuration `2` on infinite graphs. (a) On an infinite connected
graph of bounded degree, `σ ≡ 2` does not stabilize. (b) There is an infinite locally finite tree on which `σ ≡ 2`
stabilizes. (c) On an infinite locally finite connected graph, `σ ≡ 2` does not stabilize whenever, along every
infinite path, the sum of `deg(v)⁻¹` diverges. Readings: bounded degree is `∃ D, ∀ v, deg v ≤ D`; in (b) the tree is
a graph in `Type` with the standing assumptions whose undirected simple graph `SimpleGraph.fromRel G.Adj` is a tree
(`SimpleGraph.IsTree`: connected and acyclic); in (c) an infinite path is a sequence `p : ℕ → V` of distinct
vertices (injective) with `p k ∼ p (k+1)`, and the sum diverges when its partial sums tend to `+∞`. -/
def x_2explodes : Prop :=
  (∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    Nontrivial V → Infinite V → (∃ D : ℕ, ∀ v, G.deg v ≤ D) → ¬ G.DivStabilizes (fun _ => 2)) ∧
  (∃ (V : Type) (_ : DecidableEq V) (G : Digraph V), G.IsSimple ∧ G.IsSymmetric ∧ G.IsStronglyConnected ∧
    Nontrivial V ∧ Infinite V ∧ (SimpleGraph.fromRel G.Adj).IsTree ∧ G.DivStabilizes (fun _ => 2)) ∧
  (∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    Nontrivial V → Infinite V →
      (∀ p : ℕ → V, Function.Injective p → (∀ k, G.Adj (p k) (p (k + 1))) →
        Tendsto (fun n => ∑ k ∈ Finset.range n, (G.deg (p k) : ℝ)⁻¹) atTop atTop) →
      ¬ G.DivStabilizes (fun _ => 2))

end LaplacianGrowth.Book.Statement
