import LaplacianGrowth.Rotor.RoutingExists

/-!
# Routing in two stages: `σ₂(σ₁(ρ)) = (σ₁ + σ₂)(ρ)`

`chapter-rotor-basic.tex`, lines 300-303.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V) {Z : Set V}

/-- Extra particles at the start keep a legal sequence legal and are carried along unchanged. -/
theorem actuateList_add_particles (σ τ : V → ℕ) (ρ : G.RotorConfig Z) (l : List {v : V // v ∉ Z})
    (hl : G.IsLegalAct ⟨σ, ρ⟩ l) :
    G.IsLegalAct ⟨σ + τ, ρ⟩ l ∧
      G.actuateList ⟨σ + τ, ρ⟩ l = ⟨(G.actuateList ⟨σ, ρ⟩ l).σ + τ, (G.actuateList ⟨σ, ρ⟩ l).ρ⟩ := by
  revert hl
  induction l generalizing σ ρ with
  | nil => intro _; exact ⟨trivial, rfl⟩
  | cons v l ih =>
    intro hl
    obtain ⟨h1, hl'⟩ := hl
    have h1' : 1 ≤ σ v.1 := h1
    have hle : ∀ x, (Pi.single v.1 (1 : ℕ) : V → ℕ) x ≤ σ x := by
      intro x
      by_cases hxv : x = v.1
      · subst hxv
        rw [Pi.single_eq_same]
        exact h1'
      · rw [Pi.single_eq_of_ne hxv]
        exact Nat.zero_le _
    have hσ : ∀ x, (σ + τ) x - (Pi.single v.1 (1 : ℕ) : V → ℕ) x + (Pi.single (G.head v.1 (G.advance ρ v v)) (1 : ℕ) : V → ℕ) x
        = (σ x - (Pi.single v.1 (1 : ℕ) : V → ℕ) x + (Pi.single (G.head v.1 (G.advance ρ v v)) (1 : ℕ) : V → ℕ) x) + τ x := by
      intro x
      have := hle x
      simp only [Pi.add_apply]
      omega
    have hstep : G.actuate ⟨σ + τ, ρ⟩ v = ⟨(G.actuate ⟨σ, ρ⟩ v).σ + τ, (G.actuate ⟨σ, ρ⟩ v).ρ⟩ := by
      show (⟨(σ + τ) - Pi.single v.1 (1 : ℕ) + Pi.single (G.head v.1 (G.advance ρ v v)) (1 : ℕ),
          G.advance ρ v⟩ : G.PRState Z)
        = ⟨(σ - Pi.single v.1 (1 : ℕ) + Pi.single (G.head v.1 (G.advance ρ v v)) (1 : ℕ)) + τ, G.advance ρ v⟩
      congr 1
      funext x
      exact hσ x
    have hpos : 1 ≤ (σ + τ) v.1 := by
      simp only [Pi.add_apply]
      omega
    obtain ⟨hl2, heq⟩ := ih (G.actuate ⟨σ, ρ⟩ v).σ (G.actuate ⟨σ, ρ⟩ v).ρ hl'
    refine ⟨?_, ?_⟩
    · show 1 ≤ (σ + τ) v.1 ∧ G.IsLegalAct (G.actuate ⟨σ + τ, ρ⟩ v) l
      refine ⟨hpos, ?_⟩
      rw [hstep]
      exact hl2
    · show G.actuateList (G.actuate ⟨σ + τ, ρ⟩ v) l
        = ⟨(G.actuateList (G.actuate ⟨σ, ρ⟩ v) l).σ + τ, (G.actuateList (G.actuate ⟨σ, ρ⟩ v) l).ρ⟩
      rw [hstep]
      exact heq

theorem routesTo_add {σ₁ σ₂ : V → ℕ} {ρ ρ₁ ρ₂ : G.RotorConfig Z} (h₁ : G.RoutesTo σ₁ ρ ρ₁)
    (h₂ : G.RoutesTo σ₂ ρ₁ ρ₂) : G.RoutesTo (σ₁ + σ₂) ρ ρ₂ := by
  obtain ⟨l₁, hl₁, hst₁, hρ₁⟩ := h₁
  obtain ⟨l₂, hl₂, hst₂, hρ₂⟩ := h₂
  obtain ⟨hl₁', heq₁⟩ := G.actuateList_add_particles σ₁ σ₂ ρ l₁ hl₁
  obtain ⟨hl₂', heq₂⟩ := G.actuateList_add_particles σ₂ (G.actuateList ⟨σ₁, ρ⟩ l₁).σ ρ₁ l₂ hl₂
  have hP : (⟨(G.actuateList ⟨σ₁, ρ⟩ l₁).σ + σ₂, (G.actuateList ⟨σ₁, ρ⟩ l₁).ρ⟩ : G.PRState Z)
      = ⟨σ₂ + (G.actuateList ⟨σ₁, ρ⟩ l₁).σ, ρ₁⟩ := by
    rw [hρ₁, add_comm]
  have hfin : G.actuateList ⟨σ₁ + σ₂, ρ⟩ (l₁ ++ l₂)
      = ⟨(G.actuateList ⟨σ₂, ρ₁⟩ l₂).σ + (G.actuateList ⟨σ₁, ρ⟩ l₁).σ, (G.actuateList ⟨σ₂, ρ₁⟩ l₂).ρ⟩ := by
    rw [actuateList_append, heq₁, hP, heq₂]
  unfold RoutesTo
  refine ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
  · rw [isLegalAct_append]
    refine ⟨hl₁', ?_⟩
    rw [heq₁, hP]
    exact hl₂'
  · rw [hfin]
    intro v hv
    show (G.actuateList ⟨σ₂, ρ₁⟩ l₂).σ v + (G.actuateList ⟨σ₁, ρ⟩ l₁).σ v = 0
    simp only [hst₂ v hv, hst₁ v hv, add_zero]
  · rw [hfin]
    exact hρ₂

end LaplacianGrowth.Digraph
