import LaplacianGrowth.Sandpile.ExercisesTopplingDefs
import LaplacianGrowth.Sandpile.Explosive
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Statements of exercises of `chapter-sandpile.tex`: the reflection process on a cycle; parallel toppling dominates

One `Prop` per exercise `\label` of `chapter-sandpile.tex`, named by the label with `.`, `:` and `-` replaced by `_`.
Book pin `65beea4`; docstring line numbers refer to `chapter-sandpile.tex` at that pin. The proofs are the theorems of the
same names in `LaplacianGrowth.Book` (`LaplacianGrowth/Book/Sandpile/ExercisesToppling.lean`).
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph CycleReflection

/-- `x.parallel-dominates` (65beea4 line 2535): generalize `l.parallel-dominates`(a) from `ℤ^d` to locally finite
digraphs. Let `σ` be a sandpile on a locally finite digraph `G`. Under the parallel toppling procedure, every unstable
non-sink vertex topples once in each round. (1) For every finite legal toppling sequence `l` from `σ` there is an integer
`t ≥ 0` such that the parallel toppling odometer `u_t` is at least the odometer of `l` (the form of
`l.parallel-dominates`(a)). (2) Every vertex toppled by `l` is eventually toppled by the parallel toppling procedure.
Reading choices: locally finite is `Digraph.IsLocallyFinite` (finitely many incoming edges at each vertex; out-degrees
are finite in every `Digraph`), with or without sinks; the parallel toppling procedure is the library's
`parallelToppleOdometer` (in each round every vertex that is not a sink and holds at least `deg` grains topples once),
started from the heights of `σ` (`toHeights`: `σ` on the non-sink vertices, `0` at the sinks, which never topple); the
exercise has both sentences, so the statement is the conjunction of (1) and (2), and (2) follows from (1). -/
def x_parallel_dominates : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsLocallyFinite → ∀ σ : G.Sandpile,
    ∀ l : List G.NonSink, G.IsLegal σ l →
      (∃ t : ℕ, ∀ v : G.NonSink, G.odometer l v ≤ G.parallelToppleOdometer (G.toHeights σ) t v.1) ∧
      (∀ v ∈ l, ∃ t : ℕ, 0 < G.parallelToppleOdometer (G.toHeights σ) t v.1)

/-- `x.pentagon.problem` (65beea4 line 2380): assign to each vertex of a cycle with `N ≥ 3` vertices a real-valued label
in such a way that the sum of all the labels is positive. A reflection replaces a triple of consecutive labels `x, y, z`
where `y < 0` by `x + y, -y, z + y` respectively. Every sequence of reflections terminates with all labels nonnegative,
and the order in which the reflections are applied does not affect the final labels.
Reading choices: the vertices of the cycle are `ZMod N` and the labels a function `a : ZMod N → ℝ`; a sequence of
reflections is a list of centers, each with a negative label when its replacement is made (`IsReflectionSeq`), and the
labels after it are `reflectList a l`. Three parts. (1) "Every sequence of reflections terminates": no infinite sequence
of centers `f` has all its initial segments sequences of reflections. (2) "With all labels nonnegative": a sequence of
reflections that cannot be continued by a further reflection ends with all labels nonnegative (this part is immediate
from the definition of a reflection). (3) "The order does not affect the final labels": two sequences of reflections
from `a` that cannot be continued end with the same labels. The instance `NeZero N` (which `3 ≤ N` implies) is only
there for the sum over `ZMod N`. -/
def x_pentagon_problem : Prop :=
  ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ a : ZMod N → ℝ, 0 < ∑ i, a i →
    (∀ f : ℕ → ZMod N, ∃ k : ℕ, ¬ IsReflectionSeq a ((List.range k).map f)) ∧
    (∀ l : List (ZMod N), IsReflectionSeq a l → (∀ i, ¬ IsReflectionSeq a (l ++ [i])) →
      ∀ i, 0 ≤ reflectList a l i) ∧
    (∀ l₁ l₂ : List (ZMod N), IsReflectionSeq a l₁ → IsReflectionSeq a l₂ →
      (∀ i, ¬ IsReflectionSeq a (l₁ ++ [i])) → (∀ i, ¬ IsReflectionSeq a (l₂ ++ [i])) →
        reflectList a l₁ = reflectList a l₂)

end LaplacianGrowth.Book.Statement
