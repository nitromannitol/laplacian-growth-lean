import LaplacianGrowth.Rotor.Basic
import LaplacianGrowth.Sandpile.Basic

/-!
# Routing particles through rotors; acyclic configurations; oriented spanning trees

`chapter-rotor-basic.tex`, lines 290-340 and 500-620. `σ(ρ)` is the rotor configuration after routing the particles of `σ`
from `ρ` until all are absorbed; it is unique by the abelian property, and here it is a relation (`RoutesTo`).
Particle configurations are nonnegative (line 130).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

open Classical in
/-- Following the rotors: `u ↦ head u (ρ u)` outside `Z`; vertices of `Z` stay. -/
noncomputable def rotorNext {Z : Set V} (ρ : G.RotorConfig Z) (u : V) : V :=
  if hu : u ∉ Z then G.head u (ρ ⟨u, hu⟩) else u

/-- A rotor configuration is acyclic if the rotors form no directed cycle. -/
def IsAcyclic {Z : Set V} (ρ : G.RotorConfig Z) : Prop :=
  ∀ u, u ∉ Z → ∀ n, 1 ≤ n → (G.rotorNext ρ)^[n] u ≠ u

/-- Routing the particles of `σ` from the rotors `ρ` until every particle is absorbed ends with the rotors `ρ'`. -/
def RoutesTo {Z : Set V} (σ : V → ℕ) (ρ ρ' : G.RotorConfig Z) : Prop :=
  ∃ l, G.IsLegalAct ⟨σ, ρ⟩ l ∧ (G.actuateList ⟨σ, ρ⟩ l).IsStable ∧ (G.actuateList ⟨σ, ρ⟩ l).ρ = ρ'

/-- `ρ` is reachable from `ρ₀` (`d.recu`): `σ(ρ₀) = ρ` for some particle configuration `σ`. -/
def RotorReachable {Z : Set V} (ρ₀ ρ : G.RotorConfig Z) : Prop := ∃ σ : V → ℕ, G.RoutesTo σ ρ₀ ρ

/-- The oriented spanning trees of `G` rooted at `v`: a choice of out-edge at every vertex other than `v` such that following
the chosen edges from any vertex reaches `v`. (Parallel edges give different trees.) -/
def OrientedSpanningTree (v : V) : Type _ :=
  {t : G.RotorConfig {v} // ∀ u, ∃ n, (G.rotorNext t)^[n] u = v}

/-- A sandpile `σ ≥ 0` as a particle configuration (no particles at sinks). -/
def Sandpile.toParticles (σ : G.Sandpile) : V → ℕ := fun u => if h : G.deg u ≠ 0 then (σ ⟨u, h⟩).toNat else 0

end LaplacianGrowth.Digraph
