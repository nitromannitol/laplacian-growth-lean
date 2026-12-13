import LaplacianGrowth.Rotor.ActionEquivalence
import LaplacianGrowth.Sandpile.Grain

/-!
# Any acyclic configuration reaches any other (`l.rotor-action-transitive`)

`chapter-rotor-basic.tex`, lines 461-480.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

open Fin.NatCast Fin.CommRing

/-- A list with `c w` copies of each letter `w` of a finite type. (Stated for any lawful `BEq`, so that it applies to
the instance that `List.count` picks for subtypes.) -/
theorem exists_list_with_count {W : Type*} [BEq W] [LawfulBEq W] [Fintype W] (c : W → ℕ) :
    ∃ L : List W, ∀ w, L.count w = c w := by
  classical
  have key : ∀ S : Finset W, ∃ L : List W, ∀ w, L.count w = if w ∈ S then c w else 0 := by
    intro S
    refine Finset.induction_on S ⟨[], fun w => by simp⟩ ?_
    rintro a S ha ⟨L, hL⟩
    refine ⟨List.replicate (c a) a ++ L, fun w => ?_⟩
    rw [List.count_append, List.count_replicate, hL w]
    by_cases hwa : w = a
    · subst hwa
      simp [ha]
    · simp [hwa, Ne.symm hwa]
  obtain ⟨L, hL⟩ := key Finset.univ
  exact ⟨L, fun w => by rw [hL w]; simp⟩

/-- In `Fin d` (`d ≠ 0`), some number of rotations takes `r` to any `r'`. -/
theorem exists_finRotate_iterate (d : ℕ) [NeZero d] (r r' : Fin d) :
    ∃ k : ℕ, (finRotate d)^[k] r = r' :=
  ⟨(r' - r).val, by rw [finRotate_iterate_eq, Fin.cast_val_eq_self]; ring⟩

omit [Fintype V] in
/-- If each letter occurs at most as often as the particles at its vertex, the list is legal: a vertex that fires
`n` times in total holds at least `n` particles, and arrivals only add to that. -/
theorem isLegalAct_of_count_le {Z : Set V} (l : List {v : V // v ∉ Z}) :
    ∀ t : G.PRState Z, (∀ w, l.count w ≤ t.σ w.1) → G.IsLegalAct t l := by
  induction l with
  | nil => intro t _; trivial
  | cons v l ih =>
    intro t ht
    have h1 : 1 ≤ t.σ v.1 := by
      have := ht v
      rw [List.count_cons_self] at this
      omega
    show 1 ≤ t.σ v.1 ∧ G.IsLegalAct (G.actuate t v) l
    refine ⟨h1, ih _ fun w => ?_⟩
    have hw := G.sigma_actuate t v h1 w.1
    have hc := ht w
    by_cases hwv : w = v
    · subst hwv
      rw [List.count_cons_self] at hc
      rw [if_pos (rfl : w.1 = w.1)] at hw
      split_ifs at hw <;> omega
    · have hne : w.1 ≠ v.1 := fun h => hwv (Subtype.ext h)
      rw [List.count_cons_of_ne (fun h => hwv h.symm)] at hc
      rw [if_neg hne] at hw
      split_ifs at hw <;> omega

omit [Fintype V] in
/-- A legal prefix `L` from `⟨σ, ρ⟩` that ends at `⟨β, ρ₁⟩` carries any routing from `⟨β, ρ₁⟩` back to `⟨σ, ρ⟩`. -/
theorem routesTo_of_prefix {s : V} {σ β : V → ℕ} {ρ ρ₁ ρ' : G.RotorConfig {s}}
    (L : List {v : V // v ∉ ({s} : Set V)}) (hL : G.IsLegalAct (⟨σ, ρ⟩ : G.PRState {s}) L)
    (hβ : G.actuateList (⟨σ, ρ⟩ : G.PRState {s}) L = ⟨β, ρ₁⟩) (h : G.RoutesTo β ρ₁ ρ') :
    G.RoutesTo σ ρ ρ' := by
  unfold RoutesTo at h ⊢
  obtain ⟨l, hl, hst, hr⟩ := h
  refine ⟨L ++ l, ?_, ?_, ?_⟩
  · rw [isLegalAct_append]
    refine ⟨hL, ?_⟩
    rw [hβ]
    exact hl
  · rw [actuateList_append, hβ]
    exact hst
  · rw [actuateList_append, hβ]
    exact hr

/-- One step for each particle: with `α v` particles at `v`, where `α v` steps turn `ρ v` into `ρ₁ v`, firing each `v`
exactly `α v` times is legal and leaves the rotors `ρ₁` (`l.rotor-action-transitive`, lines 462-468). -/
theorem exists_one_step_routing {s : V} (hs : G.IsGlobalSink s) (ρ ρ₁ : G.RotorConfig {s}) :
    ∃ (α β : V → ℕ), ∀ ρ', G.RoutesTo α ρ ρ' ↔ G.RoutesTo β ρ₁ ρ' := by
  classical
  -- `α v` rotor steps take `ρ v` to `ρ₁ v`; at the sink there is no rotor, so any value will do
  have hex : ∀ v : V, ∃ k : ℕ, ∀ h : v ∉ ({s} : Set V), (finRotate (G.deg v))^[k] (ρ ⟨v, h⟩) = ρ₁ ⟨v, h⟩ := by
    intro v
    by_cases hv : v ∈ ({s} : Set V)
    · exact ⟨0, fun h => absurd hv h⟩
    · haveI : NeZero (G.deg v) := ⟨G.deg_ne_zero_of_ne hs (fun e => hv (Set.mem_singleton_iff.mpr e))⟩
      obtain ⟨k, hk⟩ := exists_finRotate_iterate (G.deg v) (ρ ⟨v, hv⟩) (ρ₁ ⟨v, hv⟩)
      exact ⟨k, fun _ => hk⟩
  choose α hα using hex
  -- `α v` particles at each `v ≠ s`: fire each `v` exactly `α v` times, in any order
  obtain ⟨L, hL⟩ := exists_list_with_count (fun w : {v : V // v ∉ ({s} : Set V)} => α w.1)
  have hleg : G.IsLegalAct (⟨α, ρ⟩ : G.PRState {s}) L :=
    G.isLegalAct_of_count_le L _ (fun w => (hL w).le)
  obtain ⟨β, hβ⟩ : ∃ β : V → ℕ, G.actuateList (⟨α, ρ⟩ : G.PRState {s}) L = ⟨β, ρ₁⟩ := by
    refine ⟨(G.actuateList (⟨α, ρ⟩ : G.PRState {s}) L).σ, ?_⟩
    apply PRState.ext
    · rfl
    · funext w
      rw [actuateList_ρ, hL w]
      exact hα w.1 w.2
  refine ⟨α, β, fun ρ' => ⟨fun h => ?_, G.routesTo_of_prefix L hleg hβ⟩⟩
  obtain ⟨ρ'', hρ''⟩ := G.exists_routesTo ({s} : Set V) (Set.singleton_nonempty s)
    (fun w _ => ⟨s, rfl, hs.2 w⟩) β ρ₁
  have e := G.routesTo_unique h (G.routesTo_of_prefix L hleg hβ hρ'')
  rw [e]
  exact hρ''

/-- `l.rotor-action-transitive` (`chapter-rotor-basic.tex` at 65beea4, statement lines 454-459, proof lines 461-480).
Lines 462-468: `α(v)` rotor steps turn `ρ(v)` into `ρ₁(v)`; one step per particle gives `ρ₁` and `β`, and
`α(ρ) = β(ρ₁)` by `l.abelian-rotor`(b) (`exists_one_step_routing`). Lines 470-471: `l.grain` gives a nonnegative
stable `σ` equivalent to `α - β` (`exists_nonneg_stable_mk_eq`). Lines 472-477: `β(σ(ρ)) = (σ + β)(ρ) = α(ρ) = β(ρ₁)`
by `l.abelian-rotor`(b) (`routesTo_add`) and `l.rotor-action-equivalence` (`eq_of_routesTo_of_sub_mem_rowLattice`).
Lines 478-479: by `l.bij`, `β` acts injectively on the acyclic configurations (`eq_of_routesTo_of_isAcyclic`), and
cancelling gives `σ(ρ) = ρ₁`. -/
theorem exists_routesTo_of_isAcyclic {s : V} (hs : G.IsGlobalSink s) {ρ ρ₁ : G.RotorConfig {s}}
    (hρ : G.IsAcyclic ρ) (hρ₁ : G.IsAcyclic ρ₁) : ∃ σ : V → ℕ, G.RoutesTo σ ρ ρ₁ := by
  classical
  obtain ⟨α, β, hiff⟩ := G.exists_one_step_routing hs ρ ρ₁
  -- a nonnegative stable sandpile `σ₀` in the class of `α - β`, and its particle configuration `σ`
  obtain ⟨σ₀, hσ₀, -, hmk⟩ :=
    G.exists_nonneg_stable_mk_eq hs (fun u : G.NonSink => (α u.1 : ℤ) - β u.1)
  obtain ⟨σ, hσ⟩ : ∃ σ : V → ℕ, σ = Sandpile.toParticles G σ₀ := ⟨_, rfl⟩
  have hsig : ∀ u : G.NonSink, ((σ u.1 : ℕ) : ℤ) = σ₀ u := by
    intro u
    have key : σ u.1 = (σ₀ u).toNat := by
      simp [hσ, Sandpile.toParticles, u.2]
    rw [key, Int.toNat_of_nonneg (hσ₀ u)]
  -- `σ + β` and `α` differ by an element of the row lattice
  have hmem : (fun u : G.NonSink => (((σ + β) u.1 : ℕ) : ℤ) - (α u.1 : ℤ)) ∈ G.rowLattice := by
    have h1 := QuotientAddGroup.eq.mp hmk
    have hfun : (fun u : G.NonSink => (((σ + β) u.1 : ℕ) : ℤ) - (α u.1 : ℤ)) =
        -(fun u : G.NonSink => (α u.1 : ℤ) - β u.1) + σ₀ := by
      funext u
      simp only [Pi.add_apply, Pi.neg_apply]
      push_cast
      rw [hsig u]
      ring
    rw [hfun]
    exact h1
  -- `σ` routes `ρ` to an acyclic `ρ₂`, and `β` carries `ρ₂` to some `X`
  obtain ⟨ρ₂, hσρ₂⟩ := G.exists_routesTo ({s} : Set V) (Set.singleton_nonempty s)
    (fun w _ => ⟨s, rfl, hs.2 w⟩) σ ρ
  have hac₂ : G.IsAcyclic ρ₂ := G.isAcyclic_of_routesTo hs hρ hσρ₂
  obtain ⟨X, hβX⟩ := G.exists_routesTo ({s} : Set V) (Set.singleton_nonempty s)
    (fun w _ => ⟨s, rfl, hs.2 w⟩) β ρ₂
  have hσβ : G.RoutesTo (σ + β) ρ X := G.routesTo_add hσρ₂ hβX
  -- `α` routes `ρ` to some `ρα`; equivalent particle configurations give the same result, so `X = ρα`
  obtain ⟨ρα, hαρα⟩ := G.exists_routesTo ({s} : Set V) (Set.singleton_nonempty s)
    (fun w _ => ⟨s, rfl, hs.2 w⟩) α ρ
  have hXα : X = ρα := G.eq_of_routesTo_of_sub_mem_rowLattice hs ρ hρ (σ + β) α hmem X ρα hσβ hαρα
  -- `β` carries both `ρ₁` and `ρ₂` to `ρα`, so `ρ₁ = ρ₂`
  have hβρ₁ : G.RoutesTo β ρ₁ ρα := (hiff ρα).1 hαρα
  have hβρ₂ : G.RoutesTo β ρ₂ ρα := by
    rw [← hXα]
    exact hβX
  have heq : ρ₁ = ρ₂ := G.eq_of_routesTo_of_isAcyclic hs β hρ₁ hac₂ hβρ₁ hβρ₂
  exact ⟨σ, by rw [heq]; exact hσρ₂⟩

end LaplacianGrowth.Digraph
