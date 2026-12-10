import LaplacianGrowth.Sandpile.LeastAction
import LaplacianGrowth.Sandpile.ToppleBy
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: least action principle and abelian property

Book statements, proved from the library (`LaplacianGrowth.Sandpile.LeastAction`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.lemma:lap`. -/
theorem l_lemma_lap : Statement.l_lemma_lap.{u} :=
  fun G σ xs ys hst hleg => G.subperm_of_isStable_of_isLegal σ xs ys hst hleg

/-- `l.toppling-sequence-comparison`. -/
theorem l_toppling_sequence_comparison : Statement.l_toppling_sequence_comparison.{u} :=
  fun G σ xs ys hxs hys =>
    ⟨fun hst v => G.count_le_of_isStable_of_isLegal σ xs ys hst hys v,
     fun hstx hsty v => G.odometer_eq_of_isLegal_of_isStable σ xs ys hxs hys hstx hsty v⟩

/-- `c.corollary:least-action-principle`. -/
theorem c_corollary_least_action_principle : Statement.c_corollary_least_action_principle.{u} :=
  fun G σ g hg hst =>
    ⟨fun ys hys v => G.odometer_le_of_isStable_toppleBy σ g hg hst ys hys v, G.not_exists_infinite_legal σ g hg hst⟩

end LaplacianGrowth.Book
