import LaplacianGrowth.Sandpile.EulerianSinkGroup
import LaplacianGrowth.Sandpile.BurningAlgorithm
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: Eulerian digraphs

Book statements, proved from the library (`LaplacianGrowth.Sandpile.EulerianSinkGroup`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `p.eulerian-sink`. -/
theorem p_eulerian_sink : Statement.p_eulerian_sink.{u} :=
  fun H hE v w => H.nonempty_sandpileGroup_deleteOut_equiv hE v w

/-- `l.burn`. -/
theorem l_burn : Statement.l_burn.{u} := by
  intro V _ _ H s hE
  exact ⟨fun σ => H.isRecurrent_iff_burn hE s σ,
    fun σ hσ l hl hst v => H.count_eq_one_of_burn hE s hσ l hl hst v⟩

/-- `l.defi`. -/
theorem l_defi : Statement.l_defi.{u} :=
  fun H s hE _ hσ => H.isRecurrent_iff_not_hasForbidden hE s hσ

end LaplacianGrowth.Book
