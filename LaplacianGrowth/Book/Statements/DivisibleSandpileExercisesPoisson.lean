import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Graph.Eulerian
import LaplacianGrowth.Divisible.RandomInitial
import Mathlib.Probability.Distributions.Exponential

/-!
# Statements: exercise `x.poisson3` of `chapter-divisible-sandpile.tex` (Poisson clocks without bounded degree)

Book pin `65beea4`; docstring line numbers are lines of `chapter-divisible-sandpile.tex` at `65beea4`. The proof is
the theorem of the same name in `LaplacianGrowth.Book` (`LaplacianGrowth/Book/Divisible/ExercisesPoisson.lean`).

Readings as in `E_poisson2` (`LaplacianGrowth/Book/Statements/DivisibleSandpileExamples.lean`): the graph is
undirected (simple and symmetric), locally finite (built into `Digraph`), connected, with at least two vertices; the
clocks are the product space `ℝ^{V × ℕ}` with the product `iidLaw (V × ℕ) ν` of the exponential law `ν` of rate `1`,
the coordinate `ω (v, j)` being the increment `t_{j+1}^v - t_j^v`, so `t_k^v = T ω v k = ∑_{j < k} ω (v, j)`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `x.poisson3` (65beea4 line 1657, statement lines 1657-1672): relax the bounded-degree assumption of `E.poisson2`.
Let `G` be a locally finite connected graph, and equip every vertex with an independent rate-`1` Poisson clock.
Suppose that there are a vertex `o` and a constant `C_o < ∞` such that for every `n ≥ 1` at most `C_o^n n!` sequences
`o = v_0, v_1, …, v_n` satisfy `v_j = v_{j-1}` or `v_j ∼ v_{j-1}` for `1 ≤ j ≤ n`. Then Definition `d.toppling` (iii)
holds for toppling with these clocks.
Readings: the conclusion has the form of `E_poisson2` (2), whose content beyond the
formula is condition (iii) (the
formula of `E.poisson2`, lines 472-478, defines a toppling procedure, conditions (i)-(iii) of `d.toppling`): almost
surely there is exactly one toppling procedure `U` satisfying the formula of `E.poisson2` for every `σ`, `v` and
`t ≥ 0` (same reading of the left limit, of the sum over the rings and of `Real.toNNReal` as there). A sequence
`v_0, …, v_n` is a function `Fin (n + 1) → V`; "at most `C_o^n n!` sequences" is `ncard ≤ C_o^n n!` for the set of these
sequences (it is finite since `G` is locally finite); `C_o` is a real number. -/
def x_poisson3 : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ (o : V) (C : ℝ), (∀ n : ℕ, 1 ≤ n →
        (({w : Fin (n + 1) → V | w 0 = o ∧
            ∀ j : Fin n, w j.succ = w j.castSucc ∨ G.Adj (w j.castSucc) (w j.succ)}.ncard : ℕ) : ℝ) ≤
          C ^ n * (n.factorial : ℝ)) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν = expMeasure 1 →
        ∀ T : (V × ℕ → ℝ) → V → ℕ → ℝ, (∀ ω v k, T ω v k = ∑ j ∈ Finset.range k, ω (v, j)) →
          ∀ᵐ ω ∂iidLaw (V × ℕ) ν, ∃! U : ℝ≥0 → V → (V → ℝ) → ℝ, G.IsTopplingProcedure U ∧
            ∀ (σ : V → ℝ) (v : V) (t : ℝ≥0), U t v σ =
              (∑' k : ℕ, if T ω v (k + 1) ≤ t then
                max (σ v + G.laplacian
                  (fun x => Function.leftLim (fun s : ℝ≥0 => U s x σ) (Real.toNNReal (T ω v (k + 1)))) v - 1) 0
                else 0) / G.deg v

end LaplacianGrowth.Book.Statement
