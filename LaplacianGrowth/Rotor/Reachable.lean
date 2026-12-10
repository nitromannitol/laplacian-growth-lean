import LaplacianGrowth.Rotor.RoutingAdd
import LaplacianGrowth.Graph.Distance

/-!
# Reachable rotor configurations: `σ(ρ₀)` is well defined

Moved from `LaplacianGrowth/Book/Definitions/DefinitionsSandpileRotor.lean`: the Book theorem `d_recu` is
`rotorReachable_iff`.
-/

universe u

namespace LaplacianGrowth.Rotor.Reachable

open LaplacianGrowth Digraph

/-- Particles at the sink: the stable state with no particle outside `{s}` routes to itself (the empty routing). -/
theorem routesTo_sink_particles {V : Type u} [DecidableEq V] (G : Digraph V) (s : V) (c : ℕ)
    (ρ : G.RotorConfig {s}) : G.RoutesTo (Pi.single s c) ρ ρ := by
  refine ⟨[], trivial, fun v hv => ?_, rfl⟩
  have : v ≠ s := hv
  simp [this]

/-- `d.recu` (`chapter-rotor-basic.tex` lines 486-491): `σ(ρ₀)` is well defined, since a complete routing exists
(`Digraph.exists_routesTo`, routing the particles one at a time, lines 137-139) and any two end with the same rotors
(`Digraph.routesTo_unique`, `l.abelian-rotor` (b)); particles of the library's `σ` that sit at `s` are already at the sink
and do not change `σ(ρ₀)` (`Digraph.routesTo_add`). -/
theorem rotorReachable_iff :
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ ρ₀ ρ : G.RotorConfig {s}, G.RotorReachable ρ₀ ρ ↔
      ∃ σ : V → ℕ, σ s = 0 ∧
        (∃ l : List {v : V // v ∉ ({s} : Set V)}, G.IsLegalAct ⟨σ, ρ₀⟩ l ∧ (G.actuateList ⟨σ, ρ₀⟩ l).IsStable) ∧
        ∀ l : List {v : V // v ∉ ({s} : Set V)}, G.IsLegalAct ⟨σ, ρ₀⟩ l →
          (G.actuateList ⟨σ, ρ₀⟩ l).IsStable → (G.actuateList ⟨σ, ρ₀⟩ l).ρ = ρ := by
  intro V _ _ G s hs ρ₀ ρ
  have hpath : ∀ v, v ∉ ({s} : Set V) → ∃ z ∈ ({s} : Set V), G.Reaches v z :=
    fun v _ => ⟨s, rfl, hs.2 v⟩
  constructor
  · rintro ⟨σ, hσ⟩
    let σ' : V → ℕ := Function.update σ s 0
    obtain ⟨ρ', hρ'⟩ := G.exists_routesTo {s} ⟨s, rfl⟩ hpath σ' ρ₀
    have hsplit : σ = σ' + Pi.single s (σ s) := by
      funext v
      by_cases hv : v = s
      · subst hv; simp [σ']
      · simp [σ', hv]
    have hfull : G.RoutesTo σ ρ₀ ρ' := hsplit ▸ G.routesTo_add hρ' (routesTo_sink_particles G s _ ρ')
    have hρρ' : ρ = ρ' := G.routesTo_unique hσ hfull
    obtain ⟨l₀, hl₀, hst₀, -⟩ := id hρ'
    refine ⟨σ', by simp [σ'], ⟨l₀, hl₀, hst₀⟩, fun l hl hst => ?_⟩
    rw [hρρ']
    exact G.routesTo_unique ⟨l, hl, hst, rfl⟩ hρ'
  · rintro ⟨σ, _, -, hall⟩
    obtain ⟨l, hl, hst⟩ := G.exists_isLegalAct_isStable {s} ⟨s, rfl⟩ hpath ⟨σ, ρ₀⟩
    exact ⟨σ, l, hl, hst, hall l hl hst⟩

end LaplacianGrowth.Rotor.Reachable
