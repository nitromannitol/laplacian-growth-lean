import LaplacianGrowth.Graph.ExercisesEulerianConnected
import LaplacianGrowth.Graph.ExercisesEulerianTour
import LaplacianGrowth.Book.Statements.SandpileExercisesEulerian

/-!
# `chapter-sandpile.tex`: exercises on Eulerian digraphs

Book statements `x.stronglyconnectedequiv` and `x.eulerian-tour`, proved from the library
(`LaplacianGrowth.Graph.ExercisesEulerianConnected`, `LaplacianGrowth.Graph.ExercisesEulerianWalk`,
`LaplacianGrowth.Graph.ExercisesEulerianTour`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.stronglyconnectedequiv`. The infinite digraph is the digraph on `ℤ` with one edge `n → n + 1` for each `n`. -/
theorem x_stronglyconnectedequiv : Statement.x_stronglyconnectedequiv.{u} :=
  ⟨fun G hbal => ⟨ExercisesEulerian.undirected_of_stronglyConnected G,
      ExercisesEulerian.stronglyConnected_of_undirected G hbal⟩,
    ℤ, inferInstance, inferInstance, ExercisesEulerian.lineDigraph, ExercisesEulerian.lineDigraph_isLocallyFinite,
    ExercisesEulerian.lineDigraph_card_in,
    fun h => ExercisesEulerian.lineDigraph_not_stronglyConnected (h.2 ExercisesEulerian.lineDigraph_undirected)⟩

/-- `x.eulerian-tour`. -/
theorem x_eulerian_tour : Statement.x_eulerian_tour.{u} :=
  fun _ hiso => ⟨fun ⟨_, h⟩ => ⟨ExercisesEulerian.stronglyConnected_of_tour hiso h.1 h.2.1 h.2.2.2,
      ExercisesEulerian.indeg_eq_deg_of_tour h.1 h.2.1 h.2.2.1 h.2.2.2⟩,
    fun h => ExercisesEulerian.exists_tour h.1 h.2⟩

end LaplacianGrowth.Book
