import LaplacianGrowth.Sandpile.Nonsingular
import LaplacianGrowth.Sandpile.GroupOrder
import LaplacianGrowth.Sandpile.Grain
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: the sandpile group

Book statements, proved from the library (`LaplacianGrowth.Sandpile.Nonsingular`, `LaplacianGrowth.Sandpile.GroupOrder`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.lemma:rLap-nonsingular` (`chapter-sandpile.tex` at `65beea4`, lines 622-640): the maximum principle for a real
kernel vector extended by `u(s) = 0`, along a shortest path to the sink (`Digraph.rLap_det_ne_zero`). -/
theorem l_lemma_rLap_nonsingular : Statement.l_lemma_rLap_nonsingular.{u} :=
  fun G _ hs => G.rLap_det_ne_zero hs

/-- `l.size` (`chapter-sandpile.tex` at `65beea4`, lines 669-695): the case `m = 0`, then the tiling of `ℝ^m` by the
translates of `P = [0,1)^m L'` and the count of the cosets (`Digraph.natCard_sandpileGroup`), with
`l.lemma:rLap-nonsingular` (`Digraph.rLap_det_ne_zero`). -/
theorem l_size : Statement.l_size.{u} :=
  fun G _ hs => G.natCard_sandpileGroup (G.rLap_det_ne_zero hs)

/-- `l.grain` (`chapter-sandpile.tex` at `65beea4`, lines 739-761): both stabilizations by
`l.finite-sandpile-stabilizes` (`Digraph.exists_nonneg_stable_mk_eq`). -/
theorem l_grain : Statement.l_grain.{u} :=
  fun G _ hs α => G.exists_nonneg_stable_mk_eq hs α

end LaplacianGrowth.Book
