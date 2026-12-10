import LaplacianGrowth.Rotor.ExercisesRecurrenceReflecting
import LaplacianGrowth.Rotor.ExercisesRecurrenceMechanismMix
import LaplacianGrowth.Book.Statements.RotorExercisesRecurrence

/-!
# `chapter-rotor-basic.tex`: exercises on reflecting boundaries and recurrence on a general graph

Book statements `x.reflecting.general.graph`, `x.recurrent.rotor.general.graph` and `x.fin.rotormechanism.differ`,
proved from the library (`LaplacianGrowth.Rotor.ExercisesRecurrenceReflecting`,
`LaplacianGrowth.Rotor.ExercisesRecurrenceMechanismMix`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.reflecting.general.graph` (`chapter-rotor-basic.tex` lines 2459-2462, solution `chapter-solutions.tex` lines 5127-5133): at every
vertex the edges into `S` come first in the cyclic order and the rotor starts just before them, so `S` has a reflecting
boundary. -/
theorem x_reflecting_general_graph : Statement.x_reflecting_general_graph.{u} := by
  intro V _ H _ S _
  obtain ⟨G, hs, hadj, ρ, hρ⟩ := ExercisesRecurrence.exists_reflecting H S
  exact ⟨G, hs, hadj, ρ, fun y _ hd => hρ y hd⟩

/-- `x.recurrent.rotor.general.graph` (`chapter-rotor-basic.tex` lines 2464-2467, solution `chapter-solutions.tex` lines 5135-5145): the
balls around the start have pairwise disjoint boundaries, reflecting for one choice of mechanism and rotors, so the walk is
recurrent by `p.reflecting-boundary-one-step`. -/
theorem x_recurrent_rotor_general_graph : Statement.x_recurrent_rotor_general_graph.{u} :=
  fun H _ hc => ExercisesRecurrence.exists_recurrent H hc

/-- `x.fin.rotormechanism.differ` (`chapter-rotor-basic.tex` lines 2454-2457, solution `chapter-solutions.tex` lines
5101-5125): the finite set where the mechanisms differ is changed one vertex at a time (lines 5102-5103), and each change
keeps recurrence by comparing two experiments on the split digraphs.

DIFFERENCE OF FORM (E-009): l.abelian-rotor applied in its library form,
which needs no finite vertex set; the book's implicit restriction to a finite digraph is not made. -/
theorem x_fin_rotormechanism_differ : Statement.x_fin_rotormechanism_differ.{u} := by
  intro V _ _ G G' hs _ hc hs' hadj hfin ρ ρ' hρ x hx
  refine ExercisesRecurrence.isRecurrentWalk_of_mechAgree_finset G hs hc ρ hfin.toFinset G' ρ' hs' hadj
    (fun w hw => ?_) hρ x hx
  by_contra h
  exact hw (hfin.mem_toFinset.2 h)

end LaplacianGrowth.Book
