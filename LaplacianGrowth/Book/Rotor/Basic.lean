import LaplacianGrowth.Rotor.HitsAbsorbing
import LaplacianGrowth.Rotor.Abelian
import LaplacianGrowth.Rotor.Acyclic
import LaplacianGrowth.Rotor.CycleReversal
import LaplacianGrowth.Rotor.Bij
import LaplacianGrowth.Rotor.HittingComparison
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: rotor walk and the abelian property

Book statements, proved from the library (`LaplacianGrowth.Rotor.*`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.rotor-hits-absorbing-set`. -/
theorem l_rotor_hits_absorbing_set : Statement.l_rotor_hits_absorbing_set.{u} :=
  fun G Z hZ hpath ρ x => G.exists_iterate_walkStep_mem Z hZ hpath ρ x

/-- `l.abelian-rotor`. -/
theorem l_abelian_rotor : Statement.l_abelian_rotor.{u} :=
  fun G _ _ _ s xs ys hxs hys =>
    ⟨fun hst v => G.count_le_of_isLegalAct s xs ys hxs hst hys v,
     fun hstx hsty => ⟨G.actuateList_eq_of_isStable s xs ys hxs hys hstx hsty, fun v =>
       le_antisymm (G.count_le_of_isLegalAct s xs ys hxs hstx hys v)
         (G.count_le_of_isLegalAct s ys xs hys hsty hxs v)⟩⟩

/-- `l.rotor-last-departures`. -/
theorem l_rotor_last_departures : Statement.l_rotor_last_departures.{u} :=
  fun G _ hs σ ρ l hl hst u n hn hcyc => G.not_mem_of_rotorNext_cycle hs σ ρ l hl hst u n hn hcyc

/-- ROUTE DEVIATION (erratum E-007): `chapter-rotor-basic.tex` (pin 65beea4), proof lines 367-381. The book's
steps are kept, in the vocabulary of the functional graph `rotorNext`: "removing the rotor edge at `x` leaves an oriented
spanning tree rooted at `x`" (lines 369-371) is replaced by "every vertex reaches `x` along the other rotors"
(`iterate_agree_of_ne`, `reach_of_agree`), and "`x` is the vertex preceding `y` on the cycle" (lines 377-378) by "two
periodic points with the same image are equal" (`eq_of_apply_eq_periodic`). E-007, resolution `accept` (same argument,
different vocabulary).

`l.rotor-cycle-reversal`, from the library form `exists_equiv_walkStep`. -/
theorem l_rotor_cycle_reversal : Statement.l_rotor_cycle_reversal.{u} := by
  intro V _ _ G hdeg
  obtain ⟨e, he⟩ := G.exists_equiv_walkStep hdeg
  exact ⟨e, he⟩

/-- `l.bij`. -/
theorem l_bij : Statement.l_bij.{u} :=
  fun G _ hs _ hv => G.exists_equiv_routesTo_single hs hv

/-- `p.hp`. -/
theorem p_hp : Statement.p_hp.{u} := by
  intro V _ _ G Y Z hYZ _ hpath σ ρ l hl hst
  exact G.abs_hittingCount_sub_le Y Z hYZ hpath σ ρ l hl hst

end LaplacianGrowth.Book
