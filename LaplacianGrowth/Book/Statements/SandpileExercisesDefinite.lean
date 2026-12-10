import LaplacianGrowth.Book.Statements.Sandpile
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Statements: exercise of `chapter-sandpile.tex` on the sign of the reduced Laplacian

One `Prop` per part of `x.reduced-laplacian-positive-definite` (book pin `65beea4`). Docstring line numbers are lines of
`chapter-sandpile.tex` of `65beea4`. No new definition is needed.

Readings, as in the frozen statements of the chapter:

* The book's reduced Laplacian `L'` (diagonal entries `-deg v`, indexed by the non-sink vertices) is
  `reducedLaplacian G = -G.rLap`, an integer matrix; its entries are read in `ℝ` where `x : V → ℝ` enters.
* A finite simple undirected graph `H` taken as a digraph (each edge in both directions) is `H.toDigraph`; deleting the
  edges out of `s` is `deleteOut s`, as in the frozen statements on the burning algorithm.
* "`-L'` is positive definite" is `Matrix.PosDef` of the real matrix `-L'`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.reduced-laplacian-positive-definite` (a) (65beea4 line 2411, statement lines 2412-2423): let `H = (V, E)` be a
finite connected simple undirected graph and `s ∈ V`, and let `G` be the digraph obtained by taking each edge in both
directions and deleting the edges out of `s`. For every `x : V → ℝ` with `x(s) = 0`,
`-∑_{v,w ∈ V∖{s}} x(v) L'_{vw} x(w) = ∑_{{v,w} ∈ E} (x(v) - x(w))²`; the symmetric matrix `-L'` is positive definite;
and `det(-L') > 0`.

(reading: the sum over `V ∖ {s}` is the sum over the non-sink vertices `G.NonSink` of `G`; these are the vertices
`v ≠ s` when `V` has at least two vertices, and there are none when `V = {s}`, where both sides vanish. The sum over
`E` takes each edge once: `H.edgeFinset`, a summand `(x(v) - x(w))²` for the edge `s(v, w)`, by `Sym2.lift`. The
determinant is that of the integer matrix `-L'`.) -/
def x_reduced_laplacian_positive_definite_a : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → ∀ s : V,
    (∀ x : V → ℝ, x s = 0 →
      -∑ v : (H.toDigraph.deleteOut s).NonSink, ∑ w : (H.toDigraph.deleteOut s).NonSink,
          x v.1 * (reducedLaplacian (H.toDigraph.deleteOut s) v w : ℝ) * x w.1 =
        ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun v w => (x v - x w) ^ 2, fun v w => by ring⟩ e) ∧
    ((-reducedLaplacian (H.toDigraph.deleteOut s)).map (Int.cast : ℤ → ℝ)).PosDef ∧
    0 < (-reducedLaplacian (H.toDigraph.deleteOut s)).det

/-- `x.reduced-laplacian-positive-definite` (b) (65beea4 line 2411, statement lines 2425-2427): there are a digraph `G`
with a global sink `s` and a function `x` vanishing at `s` for which the left side of the identity of (a),
`-∑_{v,w ≠ s} x(v) L'_{vw} x(w)`, is negative, so that `-L'` is not positive definite.

(reading: "find" is an existence statement over finite digraphs on a vertex type in `Type`; the sum over the vertices
other than the sink is the sum over `G.NonSink`, as in (a); the consequence "`-L'` is not positive definite" is stated
as a further conjunct, with `Matrix.PosDef` of the real matrix `-L'` as in (a).) -/
def x_reduced_laplacian_positive_definite_b : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (s : V), G.IsGlobalSink s ∧
    (∃ x : V → ℝ, x s = 0 ∧
      -∑ v : G.NonSink, ∑ w : G.NonSink, x v.1 * (reducedLaplacian G v w : ℝ) * x w.1 < 0) ∧
    ¬ ((-reducedLaplacian G).map (Int.cast : ℤ → ℝ)).PosDef

end LaplacianGrowth.Book.Statement
