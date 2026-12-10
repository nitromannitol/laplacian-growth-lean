import LaplacianGrowth.Divisible.ExercisesIntegrability
import LaplacianGrowth.Book.Statements.DivisibleSandpileExercisesIntegrability

/-!
# `chapter-divisible-sandpile.tex` (book pin `65beea4`), exercises on uniform integrability and Fatou's lemma

`x.iid.ui` (lines 1779-1787) and `x.fatou.lowerbound` (lines 1789-1800), proved from
`LaplacianGrowth.Divisible.ExercisesIntegrability` on the routes of the solutions (`chapter-solutions.tex`, lines
4988-5007 and 5009-5018).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.iid.ui` (65beea4 lines 1780-1787; solution lines 4988-5007): identically distributed `Z_n` with `E|Z_1| < ∞`
are uniformly integrable (`exIU_uniformlyIntegrable`), and for every `ε > 0` there is `δ > 0` with
`sup_n E[|Z_n| 1_A] < ε` whenever `P(A) < δ` (`exIU_exists_delta`). -/
theorem x_iid_ui : Statement.x_iid_ui.{u} := by
  intro Ω _ P _ Z hZ hid h1
  exact ⟨exIU_uniformlyIntegrable P Z hZ hid h1, fun ε hε => exIU_exists_delta P Z hZ hid h1 hε⟩

/-- `x.fatou.lowerbound` (65beea4 lines 1790-1800; solution lines 5009-5018): if `Z_n ≥ Y` with `Y` integrable, then
`E[liminf Z_n] ≤ liminf E Z_n` (`exFL_fatou`: Fatou's lemma for `Z_n - Y`, then `E Y` added to both sides). -/
theorem x_fatou_lowerbound : Statement.x_fatou_lowerbound.{u} := by
  intro Ω _ P _ Z Y hZ hYm hY hYZ
  exact exFL_fatou Z Y hZ hYm hY hYZ

end LaplacianGrowth.Book
