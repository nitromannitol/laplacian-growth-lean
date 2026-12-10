import LaplacianGrowth.Sandpile.ExercisesGroupDefs
import LaplacianGrowth.Sandpile.Recurrent

/-!
# Statements of exercises of `chapter-sandpile.tex`: the sandpile group and harmonic functions modulo `1`; the cube

One `Prop` per exercise `\label` of `chapter-sandpile.tex`, named by the label with `.`, `:` and `-` replaced by `_`.
Book pin `65beea4`; docstring line numbers refer to `chapter-sandpile.tex` at that pin. The proofs are the theorems of the
same names in `LaplacianGrowth.Book` (`LaplacianGrowth/Book/Sandpile/ExercisesGroup.lean`).
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.moduloh` (65beea4 line 2431): let `G` be a finite digraph with a global sink `s`. The sandpile group of `G`
(`Digraph.SandpileGroup`, Section `s.sec:sandpile-group`) is isomorphic to the additive group of harmonic functions
modulo `1` on `G` that vanish at the sink. Reading choices: a function with values in `[0,1)`, added modulo `1`, is a
function with values in `ℝ/ℤ` (`UnitAddCircle`); harmonic modulo `1` is the book's condition
`deg(v) f(v) = ∑_w a_{vw} f(w)` in `ℝ/ℤ` at every vertex `v` (lines 642-645; at the sink both sides are `0`);
"isomorphic" is the existence of an isomorphism of additive groups. -/
def x_moduloh : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    Nonempty (G.SandpileGroup ≃+ G.harmonicModOne s)

/-- `x.sandpile.alld.recurrent` (65beea4 line 2482): for integers `d ≥ 1` and `k ≥ 2`, let `G` be the cube
`{0, …, k}^d` in `ℤ^d` with the boundary identified as the sink, keeping edge multiplicities and replacing each edge by
two oppositely directed edges, as in Section `s.sec:burning`. The sandpile `σ ≡ d` on the non-sink vertices is
recurrent. Reading choices: as in the frozen `l_burn` and `l_defi`, the digraph with sink is `H.deleteOut s`, here with
`H = wiredCube d k` (vertices: the interior points of the cube and one vertex `none` for the boundary) and `s = none`;
the edges of the cube between two boundary vertices are not in `H` (they would be loops at the sink, and all out-edges of
the sink are deleted). -/
def x_sandpile_alld_recurrent : Prop :=
  ∀ d k : ℕ, 1 ≤ d → 2 ≤ k → ((wiredCube d k).deleteOut none).IsRecurrent (fun _ => (d : ℤ))

end LaplacianGrowth.Book.Statement
