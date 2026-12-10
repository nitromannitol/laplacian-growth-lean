import LaplacianGrowth.Rotor.Bij
import LaplacianGrowth.Rotor.RoutingAdd

/-!
# Routing a fixed particle configuration is injective on acyclic configurations
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

omit [Fintype V] in
/-- A legal sequence for `σ + δ_s` that avoids `s` is legal for `σ`: the extra particle at `s` is never used. -/
theorem isLegalAct_of_add_single_sink {s : V} (l : List {v : V // v ∉ ({s} : Set V)}) :
    ∀ (σ : V → ℕ) (ρ : G.RotorConfig {s}),
      G.IsLegalAct ⟨σ + (Pi.single s 1 : V → ℕ), ρ⟩ l → G.IsLegalAct ⟨σ, ρ⟩ l := by
  induction l with
  | nil => intro σ ρ _; trivial
  | cons v l ih =>
    intro σ ρ hl
    obtain ⟨h1, hl'⟩ := hl
    have hvs : v.1 ≠ s := fun h => v.2 (Set.mem_singleton_iff.mpr h)
    have h1' : 1 ≤ σ v.1 := by
      change 1 ≤ (σ + (Pi.single s 1 : V → ℕ)) v.1 at h1
      rw [Pi.add_apply, Pi.single_eq_of_ne hvs, add_zero] at h1
      exact h1
    have hstep : G.actuate ⟨σ + (Pi.single s 1 : V → ℕ), ρ⟩ v =
        ⟨(G.actuate ⟨σ, ρ⟩ v).σ + (Pi.single s 1 : V → ℕ), (G.actuate ⟨σ, ρ⟩ v).ρ⟩ :=
      (G.actuateList_add_particles σ (Pi.single s 1) ρ [v] (by simp only [IsLegalAct, and_true]; exact h1')).2
    have hl'' : G.IsLegalAct ⟨(G.actuate ⟨σ, ρ⟩ v).σ + (Pi.single s 1 : V → ℕ), (G.actuate ⟨σ, ρ⟩ v).ρ⟩ l := hstep ▸ hl'
    show 1 ≤ σ v.1 ∧ G.IsLegalAct (G.actuate ⟨σ, ρ⟩ v) l
    exact ⟨h1', ih _ _ hl''⟩

omit [Fintype V] in
/-- Particles at the sink do not move: they do not change the routing. -/
theorem routesTo_add_single_sink {s : V} (σ : V → ℕ) (ρ ρ' : G.RotorConfig {s}) :
    G.RoutesTo (σ + Pi.single s 1) ρ ρ' ↔ G.RoutesTo σ ρ ρ' := by
  constructor
  · rintro ⟨l, hl, hst, hρ⟩
    have hl0 : G.IsLegalAct ⟨σ, ρ⟩ l := G.isLegalAct_of_add_single_sink l σ ρ hl
    have heq := (G.actuateList_add_particles σ (Pi.single s 1) ρ l hl0).2
    refine ⟨l, hl0, ?_, ?_⟩
    · intro x hx
      have h2 : (G.actuateList ⟨σ, ρ⟩ l).σ x + (Pi.single s 1 : V → ℕ) x = 0 := by
        have h3 := hst x hx
        rw [heq] at h3
        exact h3
      have hxs : x ≠ s := fun h => hx (Set.mem_singleton_iff.mpr h)
      rw [Pi.single_eq_of_ne hxs, add_zero] at h2
      exact h2
    · rw [heq] at hρ
      exact hρ
  · intro h
    have hzero : G.RoutesTo (Pi.single s 1 : V → ℕ) ρ' ρ' := by
      unfold RoutesTo
      refine ⟨[], trivial, ?_, rfl⟩
      intro v hv
      have hvs : v ≠ s := fun h => hv (Set.mem_singleton_iff.mpr h)
      simp only [actuateList_nil]
      exact Pi.single_eq_of_ne hvs 1
    exact G.routesTo_add h hzero

/-- Induction on the number of particles `n`: routing an acyclic configuration by `β` determines it (`l.bij` for `β`). -/
theorem eq_of_routesTo_aux {s : V} (hs : G.IsGlobalSink s) (n : ℕ) :
    ∀ β : V → ℕ, ∑ x, β x = n → ∀ ρ ρ' τ : G.RotorConfig {s}, G.IsAcyclic ρ → G.IsAcyclic ρ' →
      G.RoutesTo β ρ τ → G.RoutesTo β ρ' τ → ρ = ρ' := by
  induction n with
  | zero =>
    intro β hβ ρ ρ' τ _ _ h h'
    have hβ0 : β = 0 := by
      funext x
      exact (Finset.sum_eq_zero_iff.mp hβ) x (Finset.mem_univ x)
    subst hβ0
    have zero : ∀ ρ₀ : G.RotorConfig {s}, G.RoutesTo (0 : V → ℕ) ρ₀ ρ₀ := by
      intro ρ₀
      unfold RoutesTo
      refine ⟨[], trivial, ?_, rfl⟩
      intro v _
      rfl
    exact (G.routesTo_unique (zero ρ) h).trans (G.routesTo_unique (zero ρ') h').symm
  | succ n ih =>
    intro β hβ ρ ρ' τ hρ hρ' h h'
    obtain ⟨v, hv⟩ : ∃ v, 1 ≤ β v := by
      by_contra hcon
      have h0 : ∑ x, β x = 0 := Finset.sum_eq_zero (fun x _ => by
        have hx : ¬ 1 ≤ β x := fun hx => hcon ⟨x, hx⟩
        omega)
      omega
    obtain ⟨β', rfl⟩ : ∃ β' : V → ℕ, β = β' + (Pi.single v 1 : V → ℕ) := by
      refine ⟨β - (Pi.single v 1 : V → ℕ), ?_⟩
      funext x
      by_cases hx : x = v
      · subst hx
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [hx]
    have hsum : ∑ x, β' x = n := by
      have e1 : ∑ x, (β' + (Pi.single v 1 : V → ℕ)) x = ∑ x, β' x + 1 := by
        simp [Finset.sum_add_distrib, Pi.single_apply]
      omega
    by_cases hvs : v = s
    · rw [hvs] at h h'
      exact ih β' hsum ρ ρ' τ hρ hρ' ((G.routesTo_add_single_sink β' ρ τ).1 h)
        ((G.routesTo_add_single_sink β' ρ' τ).1 h')
    · obtain ⟨e, he⟩ := G.exists_equiv_routesTo_single hs hvs
      have hcomm : β' + (Pi.single v 1 : V → ℕ) = (Pi.single v 1 : V → ℕ) + β' := add_comm _ _
      -- routing `δ_v` first and then `β'` reaches `τ` from the image of `ρ₀` under `e`
      have key : ∀ (ρ₀ : G.RotorConfig {s}) (hρ₀ : G.IsAcyclic ρ₀), G.RoutesTo (β' + (Pi.single v 1 : V → ℕ)) ρ₀ τ →
          G.RoutesTo β' (e ⟨ρ₀, hρ₀⟩).1 τ := by
        intro ρ₀ hρ₀ hr
        obtain ⟨ρ₂, hρ₂⟩ := G.exists_routesTo ({s} : Set V) (Set.singleton_nonempty s)
          (fun w _ => ⟨s, rfl, hs.2 w⟩) β' (e ⟨ρ₀, hρ₀⟩).1
        have h2 : G.RoutesTo (β' + (Pi.single v 1 : V → ℕ)) ρ₀ ρ₂ := by
          rw [hcomm]
          exact G.routesTo_add (he ⟨ρ₀, hρ₀⟩) hρ₂
        have hτ : τ = ρ₂ := G.routesTo_unique hr h2
        rw [hτ]
        exact hρ₂
      have hE : (e ⟨ρ, hρ⟩).1 = (e ⟨ρ', hρ'⟩).1 :=
        ih β' hsum _ _ τ (e ⟨ρ, hρ⟩).2 (e ⟨ρ', hρ'⟩).2 (key ρ hρ h) (key ρ' hρ' h')
      have hA : e ⟨ρ, hρ⟩ = e ⟨ρ', hρ'⟩ := Subtype.ext hE
      exact congrArg Subtype.val (e.injective hA)

theorem eq_of_routesTo_of_isAcyclic {s : V} (hs : G.IsGlobalSink s) (β : V → ℕ) {ρ ρ' τ : G.RotorConfig {s}}
    (hρ : G.IsAcyclic ρ) (hρ' : G.IsAcyclic ρ') (h : G.RoutesTo β ρ τ) (h' : G.RoutesTo β ρ' τ) : ρ = ρ' :=
  G.eq_of_routesTo_aux hs _ β rfl ρ ρ' τ hρ hρ' h h'

end LaplacianGrowth.Digraph
