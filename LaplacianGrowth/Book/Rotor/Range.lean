import LaplacianGrowth.Rotor.RangeBound
import LaplacianGrowth.Rotor.TransientRange
import LaplacianGrowth.Rotor.LivePathRecurrence
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: the range of rotor walk

Book statements, proved from the library (`LaplacianGrowth.Rotor.RangeBound`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `t.rotor-lowerbound-range`. -/
theorem t_rotor_lowerbound_range : Statement.t_rotor_lowerbound_range.{u} :=
  fun G hE _ ρ o hdeg t _ => ⟨G.rotorOdometer_le_deg_mul_ballDegAccInv hE ρ o hdeg t o,
    fun x => G.rotorOdometer_le_deg_mul_ballDegAccInv hE ρ o hdeg t x, G.div_le_ncard_rotorRange hE ρ o hdeg t⟩

/-- `t.rotor-lowerbound-range-main`. -/
theorem t_rotor_lowerbound_range_main : Statement.t_rotor_lowerbound_range_main.{u} := by
  intro c d M hc hd hM
  obtain ⟨c₁, hc₁, h⟩ := exists_rpow_le_ncard_rotorRange c d M hc hd hM
  exact ⟨c₁, hc₁, fun G hE hinf hdeg hball ρ o t ht => h G hE hinf hdeg hball ρ o t ht⟩

/-- `t.transient-range`. -/
theorem t_transient_range : Statement.t_transient_range.{u} := by
  intro V _ G hE _ ρ o hdeg
  refine ⟨fun x hinj h0 hchain => ?_, fun t _ hT => G.div_le_ncard_rotorRange_of_lt_circuitTime_one hE ρ o hdeg t hT,
    fun htr => G.exists_sub_div_le_ncard_rotorRange hE ρ o hdeg htr⟩
  subst h0
  exact G.not_isRecurrentWalk_of_circuitTime_one_eq_top hE ρ (x 0) hdeg
    (G.circuitTime_one_eq_top_of_chain hE ρ x hinj hdeg hchain)

/-- `p.live-path-recurrence`. -/
theorem p_live_path_recurrence : Statement.p_live_path_recurrence.{u} := by
  intro V _ G hs hsym hc _ ρ h o
  exact G.isRecurrentWalk_and_circuitTime_lt_top_of_no_livePath hs hsym hc ρ h o

end LaplacianGrowth.Book
