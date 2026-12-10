import LaplacianGrowth.Sandpile.Accessible
import LaplacianGrowth.Sandpile.RecurrentNonneg
import LaplacianGrowth.Sandpile.RecurrentExists
import LaplacianGrowth.Sandpile.RecurrentUnique
import LaplacianGrowth.Sandpile.RouteGrains
import LaplacianGrowth.Sandpile.Reachable
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: recurrent sandpiles

Book statements, proved from the library (`LaplacianGrowth.Sandpile.Accessible`, `LaplacianGrowth.Sandpile.RecurrentNonneg`,
`LaplacianGrowth.Sandpile.StabilizesTo`, `LaplacianGrowth.Sandpile.RecurrentExists`, `LaplacianGrowth.Sandpile.RecurrentUnique`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.lemma:basic-rec-sandpile-equivalence`. -/
theorem l_lemma_basic_rec_sandpile_equivalence : Statement.l_lemma_basic_rec_sandpile_equivalence.{u} :=
  fun G _ hs σ ξ hσ hξ =>
    ⟨G.exists_stabilizesTo_of_finite hs (σ + ξ), fun _ hτ => G.isRecurrent_of_stabilizesTo_add hσ hξ hτ⟩

/-- `l.rec0`. -/
theorem l_rec0 : Statement.l_rec0.{u} :=
  fun G _ hs α => G.exists_isRecurrent_mk_eq hs α

/-- `l.rec1`. -/
theorem l_rec1 : Statement.l_rec1.{u} :=
  fun G _ _ _σ _ξ hσ hξ h => G.eq_of_isRecurrent_of_mk_eq hσ hξ h

/-- `c.sand`: `Digraph.c_sand` (`LaplacianGrowth/Sandpile/RecurrentUnique.lean`). -/
theorem c_sand : Statement.c_sand.{u} :=
  Digraph.c_sand

/-- `l.route-grains`. -/
theorem l_route_grains : Statement.l_route_grains.{u} :=
  fun G _ hs _σ _α hσ hα h hroute => G.isRecurrent_of_route hs hσ hα h hroute

/-- `l.eq`. The proof of `chapter-sandpile.tex` (pin `65beea4`) lines 1045-1060, as printed, is
`isRecurrent_tfae`: (1) ⇒ (2) ⇒ (3) ⇒ (4) trivially; (4) ⇒ (1) with one chosen vertex per strongly connected component
of `G ∖ s` (`sccSetoid`), `E_v(σ)` from `l.finite-sandpile-stabilizes`, and `l.route-grains`. -/
theorem l_eq : Statement.l_eq.{u} :=
  fun G _ hs σ hσ => G.isRecurrent_tfae hs σ hσ

end LaplacianGrowth.Book
