import LaplacianGrowth.Rotor.ActionFree
import LaplacianGrowth.Rotor.ActionEquivalence
import LaplacianGrowth.Rotor.ActionTransitive
import LaplacianGrowth.Rotor.Reachability
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: relating rotor walk and sandpiles

Book statements, proved from the library (`LaplacianGrowth.Rotor.*`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.rotor-action-free`. -/
theorem l_rotor_action_free : Statement.l_rotor_action_free.{u} := by
  intro V _ _ G s hs σ₁ σ₂ h₁ h₂ ρ _ ⟨ρ', hr₁, hr₂⟩
  exact G.eq_of_isRecurrent_of_routesTo hs h₁ h₂ ρ ρ' hr₁ hr₂

/-- `l.rotor-action-equivalence`. -/
theorem l_rotor_action_equivalence : Statement.l_rotor_action_equivalence.{u} :=
  fun G _ hs ρ hρ σ₁ σ₂ h ρ₁ ρ₂ h₁ h₂ => G.eq_of_routesTo_of_sub_mem_rowLattice hs ρ hρ σ₁ σ₂ h ρ₁ ρ₂ h₁ h₂

/-- `l.rotor-action-transitive`. -/
theorem l_rotor_action_transitive : Statement.l_rotor_action_transitive.{u} :=
  fun G _ hs _ _ hρ hρ₁ => G.exists_routesTo_of_isAcyclic hs hρ hρ₁

/-- `l.recurrent-rotors-acyclic`. -/
theorem l_recurrent_rotors_acyclic : Statement.l_recurrent_rotors_acyclic.{u} :=
  fun G _ hs ρ => G.forall_rotorReachable_iff hs ρ

/-- `p.acyclic-reachability`. -/
theorem p_acyclic_reachability : Statement.p_acyclic_reachability.{u} :=
  fun G _ hs ρ => G.isAcyclic_tfae hs ρ

end LaplacianGrowth.Book
