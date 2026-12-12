import LaplacianGrowth.Sandpile.FiniteTopplingSupport
import LaplacianGrowth.Book.Statements.GuidedTourExercises

/-!
# `chapter-guided-tour.tex`: exercises on the abelian sandpile on `ℤ^d`

Book statements `x.finite-toppling-support` and `x.recurrent-edge-bound` (book pin `65beea4`), proved from the library by
the arguments of `chapter-solutions.tex`, lines 24-54 and lines 56-71.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.finite-toppling-support`, by the direct argument of `chapter-solutions.tex`, lines 27-53. Line 28: if `N = 0` then
no site topples (`FiniteTopplingSupport.not_isLegal_cons_of_zero`). Finite sequences: Steps 1 to 3 are
`FiniteTopplingSupport.reaches_support`, `FiniteTopplingSupport.card_le_of_connected` and
`FiniteTopplingSupport.card_toppled_le`, with the bound `(N + 1) |{σ > 0}|` of line 53
(`FiniteTopplingSupport.exists_card_bound`). Infinite sequences: Steps 1 to 3 on the toppled set of the whole sequence,
`FiniteTopplingSupport.reaches_support_seq`, `FiniteTopplingSupport.card_le_of_connected_seq` (a finite prefix in which
every site of `A` topples, line 37) and `FiniteTopplingSupport.component_finite_card_le`, assembled in
`FiniteTopplingSupport.finite_range_of_legal`.

Step 2 (lines 39-45) argues with heights: "The number of grains at `v_i` is nonnegative after that last toppling, so
at the end of the prefix `v_i` holds at least #{j>i : v_j ∼ v_i} grains". This is the count of grains received by `v_i`
after its last toppling (`DivisibleScaling.sum_nbrs_le_height`, through `DivisibleScaling.edge_count_le`), as in the
solution of `x.recurrent-edge-bound`. -/
theorem x_finite_toppling_support : Statement.x_finite_toppling_support :=
  fun _ hd σ hσ hfin =>
    ⟨FiniteTopplingSupport.exists_card_bound hd σ hσ hfin,
      fun f hf => FiniteTopplingSupport.finite_range_of_legal hd σ hσ hfin f hf⟩

/-- `x.recurrent-edge-bound`, by the argument of `chapter-solutions.tex`, lines 57-70: list the sites of `A` in
increasing order of their last toppling times; a neighbour with a later last toppling sends a grain that remains
(`DivisibleScaling.sum_nbrs_le_height`, lines 58-66), and each edge with both endpoints in `A` is counted once, at the
endpoint with the earlier last toppling (`DivisibleScaling.edge_count_le`, lines 67-70).

DIFFERENCE OF FORM (E-034): the book's sentence "This grain remains at `v_i`" (lines 60-61)
follows an individual grain. The library's sandpile records only heights and topplings, not individual grains, so this is
written as the count of grains received by `v_i` after its last toppling (`DivisibleScaling.sum_nbrs_le_height`). -/
theorem x_recurrent_edge_bound : Statement.x_recurrent_edge_bound :=
  fun _ hd σ hσ l hl _ A hA => DivisibleScaling.edge_count_le hd (zdSandpile σ) (fun v => hσ v.1) A l hl hA

end LaplacianGrowth.Book
