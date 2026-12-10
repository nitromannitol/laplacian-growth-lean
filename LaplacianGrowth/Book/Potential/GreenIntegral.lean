import LaplacianGrowth.Potential.GreenIntegral
import LaplacianGrowth.Book.Statements.DiscretePotential

/-!
# `l.green-integral` (`chapter-discrete-potential-theory.tex`, lines 2181-2235)

Book statement, proved from the library (`LaplacianGrowth.GreenIntegral`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `l.green-integral`: the integral formula for `𝒢` when `d ≥ 3`, and for the potential kernel `a` when `d = 2`
(book lines 2181-2235, `LaplacianGrowth.GreenIntegral.green_integral_ge_three` and `LaplacianGrowth.GreenIntegral.potential_integral`). -/
theorem l_green_integral : Statement.l_green_integral :=
  ⟨fun e he γ hγ x => GreenIntegral.green_integral_ge_three e he γ hγ x,
    fun γ hγ n m => GreenIntegral.potential_integral γ hγ n m⟩

end LaplacianGrowth.Book
