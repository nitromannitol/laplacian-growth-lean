import LaplacianGrowth.Sandpile.GrowthInfinite

/-!
# Statements: exercises of `chapter-guided-tour.tex`

One `Prop` per exercise `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4`; docstring
line numbers are lines of `chapter-guided-tour.tex` at that pin. The proofs are the theorems of the same names in
`LaplacianGrowth.Book` (`LaplacianGrowth/Book/GuidedTour/Exercises.lean`).

Readings common to the statements:

* `ℤ^d` is `Fin d → ℤ` with the lattice digraph `zd d` (`2d` out-edges at every site, so for `d ≥ 1` every site is a
  non-sink vertex). A sandpile `σ : ℤ^d → ℕ` is a function `σ : (Fin d → ℤ) → ℤ` with `0 ≤ σ x` for all `x`, viewed as
  an element of `(zd d).Sandpile` by `zdSandpile`, as in the statements of `chapter-sandpile.tex`.
* A finite toppling sequence is a list `l` of sites, applied from the head of the list; `IsLegal` says that every
  toppling is legal (the site holds at least `2d` grains), `toppleList` is the sandpile at the end, `IsStable` says that
  every site holds at most `2d - 1` grains, and `zdCnt l x` is the number of topplings of the site `x` in `l`.
* An infinite legal toppling sequence is a function `f : ℕ → (zd d).NonSink` all of whose initial segments
  `(List.range n).map f` are legal lists, as in `c_corollary_least_action_principle` and `l_lemma_stabilize_dichot`.
* The edges of `ℤ^d` with both endpoints in a finite set `A` are the unordered pairs `s(x, y)` of sites of `A` that are
  edges of the simple graph `zdGraph d`, each counted once: `A.sym2.filter (· ∈ (zdGraph d).edgeSet)`, as in
  `l_finite_source_topplings`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.finite-toppling-support` (65beea4 line 538, statement lines 539-541): for an abelian sandpile `σ : ℤ^d → ℕ` with
finitely many grains, where `d ≥ 1`, every legal toppling sequence started from `σ` topples only finitely many sites.

Reading choices. "With finitely many grains": `0 ≤ σ` and the support of `σ` is finite. A legal toppling sequence is
finite or infinite, and the two cases are the two parts of the conjunction. Finite sequences: a finite list topples
finitely many sites for the plain reason that it is finite, so the statement for lists is the bound that does not
depend on the list: there is `K`, depending on `σ` only, such that every legal list from `σ` topples at most `K`
distinct sites (the book's proof gives `K = (N + 1) |{σ > 0}|` with `N` the number of grains). Infinite sequences: the
set of sites `(f n).1` toppled by an infinite legal sequence `f` is finite; this is a statement about the whole
sequence, not about its initial segments one at a time. -/
def x_finite_toppling_support : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ σ : (Fin d → ℤ) → ℤ, (∀ x, 0 ≤ σ x) → (Function.support σ).Finite →
    (∃ K : ℕ, ∀ l : List (zd d).NonSink, (zd d).IsLegal (zdSandpile σ) l →
      (l.map Subtype.val).toFinset.card ≤ K) ∧
    ∀ f : ℕ → (zd d).NonSink, (∀ n, (zd d).IsLegal (zdSandpile σ) ((List.range n).map f)) →
      (Set.range fun n => (f n).1).Finite

/-- `x.recurrent-edge-bound` (65beea4 line 544, statement lines 545-549): for the abelian sandpile on `ℤ^d`, where
`d ≥ 1`, let `σ : ℤ^d → ℕ` be a sandpile that stabilizes, and let `σ°` be the stable sandpile that it reaches. If
`A ⊂ ℤ^d` is a finite set of sites all of which topple, then the number of grains remaining in `A` in `σ°` is at least
the number of edges of `ℤ^d` with both endpoints in `A`.

Reading choices. `σ` is nonnegative, with no condition on its support. "`σ` stabilizes, and `σ°` is the stable sandpile
that it reaches": `l` is a legal list from `σ` whose final sandpile `toppleList (zdSandpile σ) l` is stable, and `σ°` is
this final sandpile; the claim is made for every such `l` (by `l_toppling_sequence_comparison` all of them topple each
site the same number of times and end at the same sandpile). "All of which topple": every site of `A` topples at least
once in `l`. "The number of grains remaining in `A` in `σ°`": `∑ x ∈ A, σ°(x)`. The edges are unordered and each is
counted once. -/
def x_recurrent_edge_bound : Prop :=
  ∀ d : ℕ, ∀ hd : 1 ≤ d, ∀ σ : (Fin d → ℤ) → ℤ, (∀ x, 0 ≤ σ x) →
    ∀ l : List (zd d).NonSink, (zd d).IsLegal (zdSandpile σ) l →
      (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l) →
        ∀ A : Finset (Fin d → ℤ), (∀ x ∈ A, 0 < zdCnt l x) →
          ((A.sym2.filter (· ∈ (zdGraph d).edgeSet)).card : ℤ) ≤
            ∑ x ∈ A, (zd d).toppleList (zdSandpile σ) l ⟨x, zd_deg_ne_zero hd x⟩

end LaplacianGrowth.Book.Statement
