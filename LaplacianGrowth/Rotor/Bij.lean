import LaplacianGrowth.Rotor.SinkEdge
import LaplacianGrowth.Rotor.CycleReversal
import LaplacianGrowth.Rotor.HitsAbsorbing
import LaplacianGrowth.Order.FirstReturn

/-!
# The particle addition operator permutes acyclic configurations (`l.bij`)

`chapter-rotor-basic.tex` at 65beea4, lines 407-417: add the edge `(s, v)` and point the rotor at `s` along it (408,
`addSinkEdge`, `extRotor`); acyclic configurations are the unicycle pairs with `x = s` (408-411,
`isUnicyclePair_extRotor_iff`); `l.rotor-cycle-reversal` (411-412, `exists_equiv_walkStep`); the first return to `s`
permutes them (412-414, `exists_firstReturn_equiv`) and is `E_v` (414-416, `walkStep_addSinkEdge_iterate`).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

/-- The unicycle pairs of `Ĝ = G.addSinkEdge s v`, as a subtype. -/
abbrev UnicyclePairs (s v : V) :=
  {p : (G.addSinkEdge s v).RotorConfig (∅ : Set V) × V // (G.addSinkEdge s v).IsUnicyclePair p}

/-- Two elements of `Fin m` agree when `m = 1`. -/
theorem fin_eq_of_deg_eq_one {m : ℕ} (hm : m = 1) (a b : Fin m) : a = b := by
  subst hm
  exact Subsingleton.elim _ _

omit [Fintype V] in
/-- Off `s`, the rotor step of `Ĝ` at `ext ρ` is the rotor step of `G` at `ρ`. -/
theorem rotorNext_extRotor_of_ne {s v : V} (ρ : G.RotorConfig {s}) {w : V} (hw : w ≠ s) :
    (G.addSinkEdge s v).rotorNext (G.extRotor (v := v) ρ) w = G.rotorNext ρ w := by
  have hw1 : w ∉ (∅ : Set V) := Set.notMem_empty w
  have hw2 : w ∉ ({s} : Set V) := fun h => hw (Set.mem_singleton_iff.mp h)
  rw [(G.addSinkEdge s v).rotorNext_of_mem _ w hw1, G.rotorNext_of_ne ρ hw2,
    extRotor_apply_of_ne G ρ ⟨w, hw1⟩ hw, addSinkEdge_head_of_ne (v := v) G hw]
  rfl

omit [Fintype V] in
/-- At the sink `s`, the rotor step of `Ĝ` goes to `v`. -/
theorem rotorNext_extRotor_sink {s v : V} (ρ : G.RotorConfig {s}) :
    (G.addSinkEdge s v).rotorNext (G.extRotor (v := v) ρ) s = v := by
  rw [(G.addSinkEdge s v).rotorNext_of_mem _ s (Set.notMem_empty s)]
  exact addSinkEdge_head_self G s v _

/-- Restriction of a rotor configuration of `Ĝ` to `V ∖ {s}`: the inverse of `extRotor`. -/
def restrictRotor {s v : V} (σ : (G.addSinkEdge s v).RotorConfig (∅ : Set V)) : G.RotorConfig {s} :=
  fun w => Fin.cast (addSinkEdge_deg_of_ne (v := v) G (show w.1 ≠ s from fun h => w.2 (Set.mem_singleton_iff.mpr h)))
    (σ ⟨w.1, Set.notMem_empty _⟩)

omit [Fintype V] in
theorem restrictRotor_extRotor {s v : V} (ρ : G.RotorConfig {s}) :
    restrictRotor G (G.extRotor (v := v) ρ) = ρ := by
  funext w
  have hw : w.1 ≠ s := fun h => w.2 (Set.mem_singleton_iff.mpr h)
  unfold restrictRotor
  rw [extRotor_apply_of_ne G ρ ⟨w.1, Set.notMem_empty _⟩ hw]
  rfl

omit [Fintype V] in
theorem extRotor_restrictRotor {s v : V} (σ : (G.addSinkEdge s v).RotorConfig (∅ : Set V)) :
    G.extRotor (v := v) (restrictRotor G σ) = σ := by
  funext u
  by_cases hus : u.1 = s
  · have hdeg : (G.addSinkEdge s v).deg u.1 = 1 := by
      rw [hus]
      exact addSinkEdge_deg_self G s v
    exact fin_eq_of_deg_eq_one hdeg _ _
  · rw [extRotor_apply_of_ne G (restrictRotor G σ) u hus]
    rfl

/-- `(ext ρ, s)` is a unicycle pair of `Ĝ` iff `ρ` is acyclic. -/
theorem isUnicyclePair_extRotor_iff {s v : V} (hs : G.IsGlobalSink s) (_hv : v ≠ s) (ρ : G.RotorConfig {s}) :
    (G.addSinkEdge s v).IsUnicyclePair (G.extRotor (v := v) ρ, s) ↔ G.IsAcyclic ρ := by
  constructor
  · intro h
    obtain ⟨-, hreach⟩ := h
    dsimp only at hreach
    intro u hu n hn hcyc
    have hus : u ≠ s := fun h => hu (Set.mem_singleton_iff.mpr h)
    have havoid : ∀ k, (G.rotorNext ρ)^[k] u ≠ s :=
      iterate_ne_of_periodic (G.rotorNext_sink ρ) hus hn hcyc
    obtain ⟨k, hk⟩ := hreach u
    rw [iterate_agree_of_ne (G.rotorNext ρ) ((G.addSinkEdge s v).rotorNext (G.extRotor (v := v) ρ)) s
      (fun w hw => rotorNext_extRotor_of_ne G ρ hw) u k (fun i _ => havoid i)] at hk
    exact havoid k hk
  · intro hac
    have hcov : ∀ u, ∃ n, (G.rotorNext ρ)^[n] u = s := (G.isAcyclic_iff hs ρ).mp hac
    have hf : ∀ w, w ≠ s → (G.addSinkEdge s v).rotorNext (G.extRotor (v := v) ρ) w = G.rotorNext ρ w :=
      fun w hw => rotorNext_extRotor_of_ne G ρ hw
    unfold IsUnicyclePair
    dsimp only
    refine ⟨?_, reach_of_agree (G.rotorNext ρ) ((G.addSinkEdge s v).rotorNext (G.extRotor (v := v) ρ)) s hf hcov⟩
    obtain ⟨m, hm⟩ := reach_of_agree (G.rotorNext ρ) ((G.addSinkEdge s v).rotorNext (G.extRotor (v := v) ρ)) s hf hcov v
    exact ⟨m + 1, by omega, by rw [Function.iterate_succ_apply, rotorNext_extRotor_sink G ρ, hm]⟩

/-- `l.bij`, library form. -/
theorem exists_equiv_routesTo_single {s v : V} (hs : G.IsGlobalSink s) (hv : v ≠ s) :
    ∃ e : {ρ : G.RotorConfig {s} // G.IsAcyclic ρ} ≃ {ρ : G.RotorConfig {s} // G.IsAcyclic ρ},
      ∀ ρ, G.RoutesTo (Pi.single v 1) ρ.1 (e ρ).1 := by
  -- every vertex of `Ĝ` has an out-edge, so the rotor walk `π` on its unicycle pairs is a permutation
  have hdeg : ∀ u, (G.addSinkEdge s v).deg u ≠ 0 := by
    intro u
    by_cases hu : u = s
    · rw [hu, addSinkEdge_deg_self]
      exact one_ne_zero
    · rw [addSinkEdge_deg_of_ne G hu]
      exact deg_ne_zero_of_ne G hs hu
  obtain ⟨π, hπ⟩ := (G.addSinkEdge s v).exists_equiv_walkStep hdeg
  -- `A`: the unicycle pairs whose sink coordinate is `s`
  obtain ⟨A, hA⟩ : ∃ A : Set (UnicyclePairs G s v), ∀ p, p ∈ A ↔ p.1.2 = s :=
    ⟨{p | p.1.2 = s}, fun p => Iff.rfl⟩
  obtain ⟨eA, heA⟩ := exists_firstReturn_equiv π A
  -- `ρ ↦ (ext ρ, s)` is a bijection from the acyclic configurations onto `A`
  obtain ⟨ι, hι⟩ : ∃ ι : {ρ : G.RotorConfig {s} // G.IsAcyclic ρ} → A,
      ∀ ρ, (ι ρ).1.1 = (G.extRotor (v := v) ρ.1, s) :=
    ⟨fun ρ => ⟨⟨(G.extRotor (v := v) ρ.1, s), (isUnicyclePair_extRotor_iff G hs hv ρ.1).mpr ρ.2⟩,
      (hA _).mpr rfl⟩, fun ρ => rfl⟩
  have hιinj : Function.Injective ι := by
    intro ρ ρ' h
    have h1 : (ι ρ).1.1 = (ι ρ').1.1 := congrArg (fun a : ↥A => a.1.1) h
    rw [hι, hι] at h1
    have h2 : G.extRotor (v := v) ρ.1 = G.extRotor (v := v) ρ'.1 := congrArg Prod.fst h1
    exact Subtype.ext ((restrictRotor_extRotor G (v := v) ρ.1).symm.trans
      ((congrArg (restrictRotor G) h2).trans (restrictRotor_extRotor G (v := v) ρ'.1)))
  have hιsurj : Function.Surjective ι := by
    rintro ⟨⟨⟨σ, x⟩, hpair⟩, hmem⟩
    have hx : x = s := (hA _).mp hmem
    have hpair' : (G.addSinkEdge s v).IsUnicyclePair (σ, s) := by
      have e : (σ, s) = (σ, x) := by rw [hx]
      rw [e]
      exact hpair
    have hac : G.IsAcyclic (restrictRotor G σ) := by
      refine (isUnicyclePair_extRotor_iff G hs hv (restrictRotor G σ)).mp ?_
      rw [extRotor_restrictRotor G σ]
      exact hpair'
    refine ⟨⟨restrictRotor G σ, hac⟩, Subtype.ext (Subtype.ext ?_)⟩
    rw [hι]
    exact Prod.ext (extRotor_restrictRotor G σ) hx.symm
  have hιbij : Function.Bijective ι := ⟨hιinj, hιsurj⟩
  obtain ⟨E, hE⟩ : ∃ E : {ρ : G.RotorConfig {s} // G.IsAcyclic ρ} ≃ A, ∀ ρ, E ρ = ι ρ :=
    ⟨Equiv.ofBijective ι hιbij, fun ρ => rfl⟩
  refine ⟨E.trans (eA.trans E.symm), fun ρ => ?_⟩
  -- the first visit to `s` of one particle walking from `v` under the rotors `ρ`
  have hex : ∃ n, (G.walkStep^[n] (ρ.1, v)).2 = s := by
    obtain ⟨n, hn⟩ := G.exists_iterate_walkStep_mem ({s} : Set V) (Set.singleton_nonempty s)
      (fun w _ => ⟨s, rfl, hs.2 w⟩) ρ.1 v
    exact ⟨n, hn⟩
  obtain ⟨N, hNs, hNmin⟩ : ∃ N, (G.walkStep^[N] (ρ.1, v)).2 = s ∧ ∀ k < N, (G.walkStep^[k] (ρ.1, v)).2 ≠ s :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hrt : G.RoutesTo (Pi.single v 1) ρ.1 (G.walkStep^[N] (ρ.1, v)).1 :=
    routesTo_single_of_walk G ρ.1 N hNs hNmin hv
  have hac' : G.IsAcyclic (G.walkStep^[N] (ρ.1, v)).1 := G.isAcyclic_of_routesTo hs ρ.2 hrt
  -- iterates of `π` are iterates of the rotor walk on `Ĝ`
  have hiter : ∀ (j : ℕ) (x : UnicyclePairs G s v), (π^[j] x).1 = (G.addSinkEdge s v).walkStep^[j] x.1 := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hπ, ih]
  have hC1 : (π^[N + 1] (ι ρ).1).1 = (G.extRotor (v := v) (G.walkStep^[N] (ρ.1, v)).1, s) := by
    rw [hiter, hι, walkStep_addSinkEdge_iterate G hv ρ.1 N hNmin, hNs]
  have hC2 : ∀ j, 1 ≤ j → j < N + 1 → (π^[j] (ι ρ).1).1.2 ≠ s := by
    intro j hj1 hjN
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [hiter, hι, walkStep_addSinkEdge_iterate G hv ρ.1 m (fun k hk => hNmin k (by omega))]
    exact hNmin m (by omega)
  obtain ⟨k, hk1, hk2, hk3⟩ := heA (ι ρ)
  have hmemN : (π^[N + 1] (ι ρ).1).1.2 = s := by rw [hC1]
  have hkN : k = N + 1 := by
    rcases lt_trichotomy k (N + 1) with h | h | h
    · exact absurd (by rw [hk2]; exact (hA _).mp (eA (ι ρ)).2) (hC2 k hk1 h)
    · exact h
    · exact absurd ((hA _).mpr hmemN) (hk3 (N + 1) (by omega) h)
  have hpair : (eA (ι ρ)).1.1 = (G.extRotor (v := v) (G.walkStep^[N] (ρ.1, v)).1, s) := by
    rw [← hk2, hkN, hC1]
  have hkey : eA (ι ρ) = ι ⟨(G.walkStep^[N] (ρ.1, v)).1, hac'⟩ :=
    Subtype.ext (Subtype.ext (hpair.trans (hι ⟨(G.walkStep^[N] (ρ.1, v)).1, hac'⟩).symm))
  have hfin : E.symm (eA (E ρ)) = ⟨(G.walkStep^[N] (ρ.1, v)).1, hac'⟩ := by
    rw [hE, hkey, ← hE, Equiv.symm_apply_apply]
  show G.RoutesTo (Pi.single v 1) ρ.1 (E.symm (eA (E ρ))).1
  rw [hfin]
  exact hrt

end LaplacianGrowth.Digraph
