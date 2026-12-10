import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Divisible.ExercisesDirectedDefs
import LaplacianGrowth.Rotor.Recurrence

/-!
# Statements: exercises `x.infzero` and `x.directed` of `chapter-divisible-sandpile.tex`

One `Prop` per book `\label`. Book pin `65beea4`; docstring line numbers refer to `chapter-divisible-sandpile.tex` at
that pin. Standing assumptions for `x.infzero` as in `Book/Statements/DivisibleSandpile.lean`: `G` undirected (simple
and symmetric), locally finite (built into `Digraph`), connected, with at least two vertices. For `x.directed` the
graph is any `Digraph` (a directed multigraph with finite out-degree) with the two hypotheses of the exercise.

The objects of `x.directed` (the Laplacian of the hint, and the toppling procedures, legal procedures, stabilizing
procedures, `𝓕_σ` and `u_∞^σ` for it) are defined in the library file
`LaplacianGrowth/Divisible/ExercisesDirectedDefs.lean`, which also proves that on a simple symmetric graph each of them
is the object used in `p_generalLAP`. No other object is new.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph
open scoped ENNReal

/-- `x.infzero` (65beea4 line 1616): let `G` be a locally finite connected graph. If `σ : V → ℝ` stabilizes, then
`inf_{x ∈ V} u_∞^σ(x) = 0`; and the infimum is not necessarily attained: there are such a graph and a `σ` that
stabilizes with `u_∞^σ(x) > 0` for every `x`. Reading choices: `u_∞^σ` is the odometer `inf 𝓕_σ` of the chapter
(eq. `LAP`, line 140), with values in `[0, ∞]`, and the infimum over `V` is taken there; the answer "no" to the
question is stated as the existence of a graph (on a type in the lowest universe) and a stabilizing configuration
whose odometer is positive at every vertex, which with the first part says that the infimum `0` is not a value. -/
def x_infzero : Prop :=
  (∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ : V → ℝ, G.DivStabilizes σ → (⨅ x, G.divOdometerInf σ x) = 0) ∧
  ∃ (V : Type) (_ : DecidableEq V) (G : Digraph V), G.IsSimple ∧ G.IsSymmetric ∧ G.IsStronglyConnected ∧ Nontrivial V ∧
    ∃ σ : V → ℝ, G.DivStabilizes σ ∧ ∀ x, 0 < G.divOdometerInf σ x

/-- `x.directed` (65beea4 line 1674): let `G` be a directed graph in which every vertex has finite in-degree and
finite positive out-degree `deg`. With the Laplacian of the hint, `Δf(x) = ∑_{(y,x) ∈ E} f(y) - deg(x) f(x)`
(`dirLaplacian`), the least action principle `p.generalLAP` holds: for a legal toppling procedure `L` for `σ`,
(i) `L_∞^σ ≤ f` for every `f ∈ 𝓕_σ`, and (ii) if `L` is stabilizing, then `L_∞^σ = u_∞^σ`. Reading choices: a
directed graph is a `Digraph` (multiple edges and loops allowed, out-degree finite by construction); finite in-degree
is read as finitely many vertices with an edge to `x` (each of them has finitely many edges to `x`, so this is the
same as a finite number of edges into `x`); the toppling procedures, legal procedures, stabilizing procedures, `𝓕_σ`
and `u_∞^σ` are those of `p_generalLAP` with the Laplacian of the hint and with condition (iii) of `d.toppling`
following incoming edges backward (`v_{i+1} = v_i` or `(v_{i+1}, v_i) ∈ E`), as the hint says; the conclusion is the
conclusion of `p_generalLAP`. No connectivity is assumed, as in the exercise. -/
def x_directed : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), (∀ x, {y | G.Adj y x}.Finite) → (∀ x, 0 < G.deg x) →
    ∀ (σ : V → ℝ) (L : NNReal → V → (V → ℝ) → ℝ), G.IsDirTopplingProcedure L → G.IsDirLegalProc L σ →
      (∀ f ∈ G.dirDivF σ, ∀ v, procOdometer L σ v ≤ ENNReal.ofReal (f v)) ∧
      (G.IsDirStabilizing L σ → ∀ v, procOdometer L σ v = G.dirDivOdometerInf σ v)

end LaplacianGrowth.Book.Statement
