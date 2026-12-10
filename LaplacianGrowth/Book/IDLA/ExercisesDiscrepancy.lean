import LaplacianGrowth.Growth.IDLA.ExercisesDiscrepancy
import LaplacianGrowth.Growth.IDLA.ExercisesDiscrepancyBinomial
import LaplacianGrowth.Book.Statements.IDLAExercisesDiscrepancy

/-!
# Exercises of `chapter-idla-single-source.tex`: the discrepancy of i.i.d. stacks, the binomial coupling

Book statements `x.iiddiscrepancy` and `x.binomial-coupling` (pin `65beea4`), proved from the library
(`LaplacianGrowth/Growth/IDLA/ExercisesDiscrepancy.lean`, `ExercisesDiscrepancyCoupling.lean`,
`ExercisesDiscrepancyBinomial.lean`) on the routes of the solutions (`chapter-solutions.tex`, lines 3230-3278 and
3357-3395).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.iiddiscrepancy` (solution lines 3230-3278): part (a) is the exponential bound and the union bound
(`IDLA.ExercisesDiscrepancy.disc_union_bound`), part (b) is part (a) with `R = m`, `a = 1`, `b = 2` and the
Borel-Cantelli lemma (`IDLA.ExercisesDiscrepancy.disc_ae_eventually`). -/
theorem x_iiddiscrepancy : Statement.x_iiddiscrepancy := fun _ hd =>
  ⟨fun _ _ ha hb =>
    let ⟨C, _, hC⟩ := IDLA.ExercisesDiscrepancy.disc_union_bound hd ha hb
    ⟨C, hC⟩,
   IDLA.ExercisesDiscrepancy.disc_ae_eventually hd⟩

/-- `x.binomial-coupling` (solution lines 3357-3395): the coupling `Y_j = 1_{E_j} + 1_{E_j^c} 1{U_j ≤ α_j}` and the
domination by `Bin(n, p)` (`IDLA.BinomialCoupling.binomial_coupling`). -/
theorem x_binomial_coupling : Statement.x_binomial_coupling.{u} :=
  fun μ _ n _ 𝓕 E hE p hcond => IDLA.BinomialCoupling.binomial_coupling μ n 𝓕 E hE p hcond

end LaplacianGrowth.Book
