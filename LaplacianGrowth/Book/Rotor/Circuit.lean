import LaplacianGrowth.Rotor.CircuitGrowth
import LaplacianGrowth.Rotor.CircuitTime
import LaplacianGrowth.Rotor.CircuitBalls
import LaplacianGrowth.Rotor.CircuitConverse
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: circuits of rotor walk

Book statements, proved from the library (`LaplacianGrowth.Rotor.Circuit*`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.circuit-rotor-path`. -/
theorem l_circuit_rotor_path : Statement.l_circuit_rotor_path.{u} :=
  fun G hE ρ o hdeg hT x hx => G.circuitDepartures_one_eq_of_rotorPath hE ρ o hdeg hT x hx

/-- `l.circuit-visit-upper`. -/
theorem l_circuit_visit_upper : Statement.l_circuit_visit_upper.{u} :=
  fun G hE ρ o hdeg n hn x => G.circuitDepartures_le hE ρ o hdeg n hn x

/-- `l.incomplete-circuit`. -/
theorem l_incomplete_circuit : Statement.l_incomplete_circuit.{u} :=
  fun G hE ρ x hinj hdeg hchain => G.circuitTime_one_eq_top_of_chain hE ρ x hinj hdeg hchain

/-- `l.circuit-growth`. -/
theorem l_circuit_growth : Statement.l_circuit_growth.{u} :=
  fun G hE ρ o hdeg n hT => ⟨fun x => G.circuitDepartures_le hE ρ o hdeg (n + 1) (Nat.le_add_left 1 n) x,
    fun x hx => G.circuitDepartures_succ_eq_of_mem hE ρ o hdeg n hT x hx⟩

/-- `p.circuit-time`. -/
theorem p_circuit_time : Statement.p_circuit_time.{u} :=
  fun G hE ρ o hdeg hall n => G.circuitTime_succ_sub_bounds hE ρ o hdeg hall n

/-- `l.circuit-balls`. -/
theorem l_circuit_balls : Statement.l_circuit_balls.{u} :=
  fun G hE ρ o hdeg n hT => G.ballOut_subset_circuitRange hE ρ o hdeg n hT

/-- `p.rotorstabilize`. -/
theorem p_rotorstabilize : Statement.p_rotorstabilize.{u} :=
  fun G hE ρ o hdeg hall n N hnN x hx => G.rotorAt_circuitTime_eq hE ρ o hdeg hall n N hnN x hx

/-- `p.circuitconverse`. -/
theorem p_circuitconverse : Statement.p_circuitconverse.{u} := by
  intro V _ G hs hsym hc S hS hgrow o ho hdeg
  exact G.exists_mechanism_circuit_edges hs hsym hc S hS hgrow o ho hdeg

end LaplacianGrowth.Book
