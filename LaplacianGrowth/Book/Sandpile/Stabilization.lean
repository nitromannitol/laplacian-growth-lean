import LaplacianGrowth.Sandpile.FiniteStabilization
import LaplacianGrowth.Sandpile.GrainAdditionIterate
import LaplacianGrowth.Sandpile.ResistanceBound
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: stabilization with a global sink

Book statements, proved from the library (`LaplacianGrowth.Sandpile.FiniteStabilization`,
`LaplacianGrowth.Sandpile.GrainAddition`, `LaplacianGrowth.Sandpile.GrainAdditionIterate`,
`LaplacianGrowth.Sandpile.ResistanceBound`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- Same route as printed (E-003, reworked): `l.finite-sandpile-stabilizes`, `chapter-sandpile.tex` (pin `65beea4`) lines
249-269. The book sorts the distances of the positive grains, padded with zeros, into an `N`-tuple `ℓ⃗` and uses the
lexicographic order. The Lean encodes the sorted `N`-tuple as a multiset compared by the counts of entries `≤ k`
(`paddedDist`, `CntLT`, `stabilizes_of_paddedDist`); this is the same lexicographic order on sorted tuples, not a
different argument. -/
theorem l_finite_sandpile_stabilizes : Statement.l_finite_sandpile_stabilizes.{u} :=
  fun G _ hs σ hσ hfin => G.stabilizes_of_nonneg_of_finite hs σ hσ hfin

/-- `c.signed-sandpile-stabilizes` (`chapter-sandpile.tex` at 65beea4, statement lines 276-279, proof lines 281-285;
`stabilizes_of_finite`). -/
theorem c_signed_sandpile_stabilizes : Statement.c_signed_sandpile_stabilizes.{u} :=
  fun G _ hs σ => G.stabilizes_of_finite hs σ

/-- `l.com`. -/
theorem l_com : Statement.l_com.{u} :=
  fun G _ _ σ _ _ v w τ₁ τ₂ τ₃ τ₄ h₁ h₂ h₃ h₄ => G.stabilizesTo_grainAddition_comm v w σ τ₁ τ₂ τ₃ τ₄ h₁ h₂ h₃ h₄

/-- Corollary after `l.com`. -/
theorem cor_after_l_com : Statement.cor_after_l_com.{u} :=
  fun G _ _ vs hvs σ _ _ τ h0 hτ => G.stabilizesTo_add_sum_of_chain vs hvs σ τ h0 hτ

/-- `p.resistancebound`. -/
theorem p_resistancebound : Statement.p_resistancebound.{u} :=
  fun G _ hs σ h0 hfin => G.stabilizes_and_grainMoves_le_expHitTime hs σ h0 hfin

end LaplacianGrowth.Book
