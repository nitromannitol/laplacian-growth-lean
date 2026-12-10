import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Divisible.RandomInitial
import LaplacianGrowth.Walk.Green
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Graph.Eulerian

/-!
# Statements: two exercises of `chapter-divisible-sandpile.tex` on stabilization and transience (pin `65beea4`)

`x.green.stabilize` (line 1691) and `x.greennest` (line 1721). Readings as in `Book/Statements/DivisibleSandpile.lean`:
a locally finite connected graph is `G : Digraph V`, simple, symmetric, strongly connected, with at least two vertices;
"infinite" is `Infinite V`; "`σ` stabilizes" is `G.DivStabilizes σ`; `1 + β δ_o` is `diracPlusOne o β`; "simple random
walk on `G` is transient" is `¬ G.IsRecurrentAt o`, as in `p_diracplusone`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.green.stabilize` (65beea4 line 1691): let `G` be an infinite locally finite connected graph and `σ : V → ℝ` with
`σ ≥ 1` and `σ - 1` of finite nonempty support. Then `σ` stabilizes if and only if simple random walk on `G` is
transient. Reading: the exercise names no starting vertex; transience is stated from every vertex `o` (on a connected
graph it does not depend on `o`, and the statement with every `o` contains this). -/
def x_green_stabilize : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    Infinite V → ∀ σ : V → ℝ, 1 ≤ σ → (Function.support (σ - 1)).Finite → (Function.support (σ - 1)).Nonempty →
      ∀ o : V, G.DivStabilizes σ ↔ ¬ G.IsRecurrentAt o

/-- `x.greennest` (65beea4 line 1721): let `G` be an infinite locally finite connected graph, `o ∈ V`, `β > 0`, and
suppose that `σ = 1 + β δ_o` stabilizes. Then simple random walk on `G` is transient. Reading: transience at `o`, as in
`p_diracplusone`, of which this is one direction; the exercise asks for the proof by killed Green functions. -/
def x_greennest : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    Infinite V → ∀ (o : V) (β : ℝ), 0 < β → G.DivStabilizes (diracPlusOne o β) → ¬ G.IsRecurrentAt o

end LaplacianGrowth.Book.Statement
