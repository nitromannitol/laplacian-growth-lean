import LaplacianGrowth.Rotor.FirstRepeatedEdge
import LaplacianGrowth.Rotor.ReflectingBoundary
import LaplacianGrowth.Rotor.LatticeRecurrence
import LaplacianGrowth.Rotor.StartIndependent
import LaplacianGrowth.Rotor.StartIndependentDichotomy
import LaplacianGrowth.Rotor.FiniteChange
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: recurrence of rotor walk

Book statements, proved from the library (`LaplacianGrowth.Rotor.*`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.first-repeated-edge`. -/
theorem l_first_repeated_edge : Statement.l_first_repeated_edge.{u} :=
  fun G hE ρ x m n hmn h hfirst => G.rotorEdge_fst_eq_of_first_repeat hE ρ x m n hmn h hfirst

/-- `l.reflecting-boundary-return`. -/
theorem l_reflecting_boundary_return : Statement.l_reflecting_boundary_return.{u} :=
  fun G hs hsym hc ρ S hS hR x hx hdeg => G.exists_return_of_hasReflectingBoundary hs hsym hc ρ S hS hR x hx hdeg

/-- `p.reflecting-boundary-one-step`. -/
theorem p_reflecting_boundary_one_step : Statement.p_reflecting_boundary_one_step.{u} :=
  fun G hs hsym hc ρ hR x => G.isRecurrentWalk_of_reflecting hs hsym hc ρ hR x

/-- `l.zd-recurrent-rotor`. -/
theorem l_zd_recurrent_rotor : Statement.l_zd_recurrent_rotor :=
  fun d hd G hs hadj => Digraph.exists_recurrent_lattice d hd G hs hadj

/-- DIFFERENCE OF FORM (E-009): l.abelian-rotor applied in its
library form, which needs no finite vertex set; the book's implicit restriction to the finite digraph spanned by S, its
neighbours and the two copies of x (lines 678-679, pin 65beea4) is therefore not made.

`l.rotor-recurrence-start-independent` (proof lines 658-684, pin 65beea4). -/
theorem l_rotor_recurrence_start_independent : Statement.l_rotor_recurrence_start_independent.{u} := by
  intro V _ G _ _ hc ρ
  exact G.isRecurrentWalk_forall_or_forall_not hc ρ

/-- `l.rotor-recurrence-finite-change`. -/
theorem l_rotor_recurrence_finite_change : Statement.l_rotor_recurrence_finite_change.{u} := by
  intro V _ G _ _ hc ρ ρ' hfin x
  exact G.isRecurrentWalk_iff_of_finite (fun ρ x z hx => G.isRecurrentWalk_of_isStronglyConnected hc ρ x z hx) ρ ρ' hfin x

end LaplacianGrowth.Book
