import LaplacianGrowth.Rotor.ActionTransitive
import LaplacianGrowth.Sandpile.Recurrent

/-!
# Reachable rotor configurations (`l.recurrent-rotors-acyclic`, `p.acyclic-reachability`)

`chapter-rotor-basic.tex` (pin 65beea4): `l.recurrent-rotors-acyclic`, lines 502-515; `p.acyclic-reachability`,
statement lines 521-536, proof lines 538-557.
-/

namespace LaplacianGrowth.Digraph

open Fin.NatCast Fin.CommRing

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

omit [Fintype V] in
/-- Routing at least one particle from every non-sink vertex makes the rotors acyclic. -/
theorem isAcyclic_of_routesTo_of_pos {s : V} (hs : G.IsGlobalSink s) (σ : V → ℕ) (hσ : ∀ v, v ≠ s → 1 ≤ σ v)
    {ρ₀ ρ₂ : G.RotorConfig {s}} (h : G.RoutesTo σ ρ₀ ρ₂) : G.IsAcyclic ρ₂ := by
  obtain ⟨l, hl, hst, rfl⟩ := h
  -- every non-sink vertex fires: a vertex that never fires keeps its particles
  have hall : ∀ v : {v : V // v ∉ ({s} : Set V)}, v ∈ l := by
    intro v
    by_contra hv
    have hq : ∀ w ∈ l, w.1 ≠ v.1 := fun w hw heq => hv ((Subtype.ext heq) ▸ hw)
    have h1 := G.sigma_le_actuateList_of_ne v.1 ⟨σ, ρ₀⟩ l hq
    change σ v.1 ≤ _ at h1
    have h2 := hst v.1 v.2
    have h3 := hσ v.1 (fun h => v.2 (Set.mem_singleton_iff.2 h))
    omega
  intro u hu n hn hcyc
  exact G.not_mem_of_rotorNext_cycle hs σ ρ₀ l hl hst u n hn hcyc ⟨u, hu⟩ (hall ⟨u, hu⟩) 0 (by omega) rfl

/-- `l.recurrent-rotors-acyclic` (`chapter-rotor-basic.tex` lines 496-515 at 65beea4). (⇒) lines 503-506: an acyclic
configuration exists (`exists_isAcyclic`, FILL (E-005)), and a configuration reachable from an acyclic one is acyclic by
`l.rotor-last-departures` (`isAcyclic_of_routesTo`, the remark of lines 348-349). (⇐) lines 508-514: routing one
particle from each non-sink vertex gives an acyclic configuration (`isAcyclic_of_routesTo_of_pos`, lines 350-351), from
which `ρ` is reachable by `l.rotor-action-transitive` (`exists_routesTo_of_isAcyclic`); compose (`routesTo_add`). -/
theorem forall_rotorReachable_iff {s : V} (hs : G.IsGlobalSink s) (ρ : G.RotorConfig {s}) :
    (∀ ρ₀, G.RotorReachable ρ₀ ρ) ↔ G.IsAcyclic ρ := by
  constructor
  · intro H
    obtain ⟨ρ₀, hρ₀⟩ := G.exists_isAcyclic hs
    obtain ⟨σ, hσ⟩ := H ρ₀
    exact G.isAcyclic_of_routesTo hs hρ₀ hσ
  · intro hac ρ₀
    obtain ⟨ρ₂, hσ₂⟩ := G.exists_routesTo ({s} : Set V) (Set.singleton_nonempty s)
      (fun w _ => ⟨s, rfl, hs.2 w⟩) (fun _ => 1) ρ₀
    have hac₂ : G.IsAcyclic ρ₂ :=
      G.isAcyclic_of_routesTo_of_pos hs (fun _ => 1) (fun _ _ => le_rfl) hσ₂
    obtain ⟨σ₂, hσ₂'⟩ := G.exists_routesTo_of_isAcyclic hs hac₂ hac
    exact ⟨_, G.routesTo_add hσ₂ hσ₂'⟩

/-- In `Fin d`, a positive number of rotations that fixes `r` is a multiple of `d`, hence at least `d`. -/
theorem deg_le_of_iterate_fixed (d : ℕ) [NeZero d] (r : Fin d) {c : ℕ} (hc : 0 < c)
    (h : (finRotate d)^[c] r = r) : d ≤ c := by
  rw [finRotate_iterate_eq] at h
  have h0 : (c : Fin d) = 0 := by simpa using h
  exact Nat.le_of_dvd hc (Fin.natCast_eq_zero.1 h0)

omit [Fintype V] in
/-- Closure step: in a routing from `ρ` back to `ρ`, a vertex `u ∉ {s}` that fires sends a particle along every
out-edge (its rotor returns, so it fires at least `deg u` times), so each out-neighbour `x ∉ {s}` fires too. -/
theorem mem_of_adj_of_mem {s : V} (σ : V → ℕ) (ρ : G.RotorConfig {s})
    (l : List {v : V // v ∉ ({s} : Set V)}) (hl : G.IsLegalAct ⟨σ, ρ⟩ l)
    (hst : (G.actuateList ⟨σ, ρ⟩ l).IsStable) (hret : (G.actuateList ⟨σ, ρ⟩ l).ρ = ρ)
    (u : {v : V // v ∉ ({s} : Set V)}) (hu : u ∈ l) {x : V} (hx : x ∉ ({s} : Set V)) (hadj : G.Adj u.1 x) :
    ∃ w ∈ l, w.1 = x := by
  classical
  obtain ⟨i, hi⟩ := hadj
  haveI : NeZero (G.deg u.1) := ⟨(Fin.pos i).ne'⟩
  -- the rotor at `u` returns, so `u` fired a multiple of `deg u` times, hence at least `deg u` times
  have hret_u : (finRotate _)^[l.count u] (ρ u) = ρ u := by
    have h1 := congrFun hret u
    rw [actuateList_ρ] at h1
    exact h1
  have hdeg : G.deg u.1 ≤ l.count u := deg_le_of_iterate_fixed _ _ (List.count_pos_iff.2 hu) hret_u
  -- the departure `j` with `finRotate^[j+1] (ρ u) = i` is `< deg u ≤ count`, and it sends a particle to `x`
  have hright : (finRotate _)^[(i - ρ u - 1).val + 1] (ρ u) = i := by
    rw [finRotate_iterate_eq]
    simp only [Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]
    ring
  have hnu : 1 ≤ G.nu u (ρ u) (l.count u) x := by
    have hj : (i - ρ u - 1).val < l.count u := lt_of_lt_of_le (Fin.isLt _) hdeg
    have hmem : (i - ρ u - 1).val ∈ (List.range (l.count u)).filter
        (fun j => G.head u.1 ((finRotate _)^[j + 1] (ρ u)) = x) :=
      List.mem_filter.2 ⟨List.mem_range.2 hj, by simp [hright, hi]⟩
    exact List.length_pos_of_mem hmem
  -- particle count at `x`: the final count is zero, so the number of particles fired at `x` is nonzero
  have hsum := G.actuateList_σ ⟨σ, ρ⟩ l hl x
  rw [dif_pos hx] at hsum
  have h0 : ((G.actuateList ⟨σ, ρ⟩ l).σ x : ℤ) = 0 := by simp [hst x hx]
  have hle : (G.nu u (ρ u) (l.count u) x : ℤ) ≤ ∑ v ∈ l.toFinset, (G.nu v (ρ v) (l.count v) x : ℤ) :=
    Finset.single_le_sum (f := fun v : {v : V // v ∉ ({s} : Set V)} => (G.nu v (ρ v) (l.count v) x : ℤ))
      (fun _ _ => Nat.cast_nonneg _) (List.mem_toFinset.2 hu)
  have hnu' : (1 : ℤ) ≤ G.nu u (ρ u) (l.count u) x := by exact_mod_cast hnu
  have hpos : 0 < l.count ⟨x, hx⟩ := by
    have hσx : (0 : ℤ) ≤ σ x := Nat.cast_nonneg _
    have hsum' : ((G.actuateList ⟨σ, ρ⟩ l).σ x : ℤ) =
        σ x - (l.count ⟨x, hx⟩ : ℤ) + ∑ v ∈ l.toFinset, (G.nu v (ρ v) (l.count v) x : ℤ) := hsum
    omega
  exact ⟨⟨x, hx⟩, List.count_pos_iff.1 hpos, rfl⟩

omit [Fintype V] in
/-- Along a path `v ⇝ u` avoiding `s`, every vertex fires once `v` fires (`mem_of_adj_of_mem` at each step). -/
theorem mem_of_reachesAvoiding {s : V} (σ : V → ℕ) (ρ : G.RotorConfig {s})
    (l : List {v : V // v ∉ ({s} : Set V)}) (hl : G.IsLegalAct ⟨σ, ρ⟩ l)
    (hst : (G.actuateList ⟨σ, ρ⟩ l).IsStable) (hret : (G.actuateList ⟨σ, ρ⟩ l).ρ = ρ)
    (v : {v : V // v ∉ ({s} : Set V)}) (hv : v ∈ l) {u : V} (h : G.ReachesAvoiding s v.1 u) :
    ∃ w ∈ l, w.1 = u := by
  unfold ReachesAvoiding at h
  induction h with
  | refl => exact ⟨v, hv, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨w, hw, hwb⟩ := ih
    obtain ⟨hadj, -, hc⟩ := hbc
    exact G.mem_of_adj_of_mem σ ρ l hl hst hret w hw (fun h => hc (Set.mem_singleton_iff.1 h))
      (by rw [hwb]; exact hadj)

omit [DecidableEq V] [Fintype V] in
/-- Following the rotors from a vertex whose orbit avoids `s` is a path in the subgraph induced by `V ∖ {s}`:
`f^[a] u` reaches `f^[a + b] u` there (`f = rotorNext ρ`). Used for lines 543-545 of `p.acyclic-reachability`. -/
theorem reachesAvoiding_iterate {s : V} (ρ : G.RotorConfig {s}) {u : V}
    (hsO : ∀ k, (G.rotorNext ρ)^[k] u ≠ s) (a b : ℕ) :
    G.ReachesAvoiding s ((G.rotorNext ρ)^[a] u) ((G.rotorNext ρ)^[a + b] u) := by
  induction b with
  | zero => exact Relation.ReflTransGen.refl
  | succ b ih =>
    refine Relation.ReflTransGen.tail ih ⟨?_, hsO _, hsO _⟩
    have hx : (G.rotorNext ρ)^[a + b] u ∉ ({s} : Set V) := fun h => hsO _ (Set.mem_singleton_iff.1 h)
    rw [show a + (b + 1) = (a + b) + 1 by omega, Function.iterate_succ_apply', G.rotorNext_of_ne ρ hx]
    exact ⟨ρ ⟨_, hx⟩, rfl⟩

omit [DecidableEq V] [Fintype V] in
/-- `p.acyclic-reachability`, (5) ⇒ (1), lines 543-545: "Its vertices are mutually reachable, so the cycle lies in one
strongly connected component of the subgraph induced by `V ∖ {s}`." For a directed cycle of `ρ` through `u ≠ s`
(it avoids `s`, which the rotors fix), every cycle vertex `f^[j] u` and `u` reach each other avoiding `s`. -/
theorem cycle_mem_component {s : V} (ρ : G.RotorConfig {s}) {u : V} (hus : u ≠ s) {n : ℕ} (hn : 1 ≤ n)
    (hcyc : (G.rotorNext ρ)^[n] u = u) (j : ℕ) :
    G.ReachesAvoiding s u ((G.rotorNext ρ)^[j] u) ∧ G.ReachesAvoiding s ((G.rotorNext ρ)^[j] u) u := by
  have hsO := iterate_ne_of_periodic (G.rotorNext_sink ρ) hus hn hcyc
  have hper : (G.rotorNext ρ)^[n * j] u = u := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hcyc j
  refine ⟨by simpa using G.reachesAvoiding_iterate ρ hsO 0 j, ?_⟩
  have h := G.reachesAvoiding_iterate ρ hsO j (n * j - j)
  rwa [Nat.add_sub_of_le (Nat.le_mul_of_pos_left j hn), hper] at h

omit [Fintype V] in
/-- `p.acyclic-reachability`, (5) ⇒ (1), lines 545-547: from `σ(𝓔_v(ρ)) = ρ`, "`(σ + 1_v)(ρ) = ρ` by
`l.abelian-rotor`(b)". Routing `σ₁` and then `σ₂` is one legal routing of `σ₂ + σ₁` (`routesTo_add`, the identity
`σ₂(σ₁(ρ)) = (σ₁ + σ₂)(ρ)` of lines 300-303); by `l.abelian-rotor`(b) (`actuateList_eq_of_isStable`) every routing of
`σ₂ + σ₁` from `ρ` ends with the same rotors. -/
theorem eq_of_routesTo_add {Z : Set V} {σ₁ σ₂ : V → ℕ} {ρ ρ₁ ρ₂ ρ₃ : G.RotorConfig Z}
    (h₁ : G.RoutesTo σ₁ ρ ρ₁) (h₂ : G.RoutesTo σ₂ ρ₁ ρ₂) (h₃ : G.RoutesTo (σ₂ + σ₁) ρ ρ₃) : ρ₃ = ρ₂ := by
  have h := G.routesTo_add h₁ h₂
  rw [add_comm] at h
  obtain ⟨l, hl, hst, hρ⟩ := h
  obtain ⟨l', hl', hst', rfl⟩ := h₃
  rw [← hρ, G.actuateList_eq_of_isStable _ l' l hl' hl hst' hst]

/-- `p.acyclic-reachability`, (5) ⇒ (1), proof lines 543-556, step by step:
- 543: suppose that `ρ` has a directed cycle (through `u ≠ s`);
- 543-545: the cycle lies in one strongly connected component of `V ∖ {s}` (`cycle_mem_component`); the frozen (5)
  names that component by its vertex `u`;
- 545-546: by (5), a vertex `v` of this component and `σ` with `σ(𝓔_v(ρ)) = ρ`. FILL: some `𝓔_v(ρ)` exists
  (`exists_routesTo`, from `l.rotor-hits-absorbing-set`), since (5) speaks of the routings `RoutesTo 1_v ρ ρ'`;
- 547-548: route `σ + 1_v` from `ρ` (`exists_routesTo`); by `l.abelian-rotor`(b) (`eq_of_routesTo_add`) the rotors end
  where they started;
- 548-550: a vertex that sends a particle sends one along each outgoing edge (`mem_of_adj_of_mem`);
- 550-551: `v` sends a particle (`exists_mem_of_stable`);
- 551-554: following a path in the component from `v`, every vertex of the component, in particular every vertex of the
  cycle, sends a particle (`mem_of_reachesAvoiding`);
- 554-556: by `l.rotor-last-departures` (`not_mem_of_rotorNext_cycle`) the cycle avoids the vertices that send
  particles: a contradiction. -/
theorem isAcyclic_of_component {s : V} (hs : G.IsGlobalSink s) (ρ : G.RotorConfig {s})
    (H5 : ∀ w, w ≠ s → ∃ v, v ≠ s ∧ G.ReachesAvoiding s v w ∧ G.ReachesAvoiding s w v ∧
      ∀ ρ', G.RoutesTo (Pi.single v 1) ρ ρ' → G.RotorReachable ρ' ρ) : G.IsAcyclic ρ := by
  intro u hu n hn hcyc
  have hus : u ≠ s := by simpa using hu
  have hcomp := G.cycle_mem_component ρ hus hn hcyc
  obtain ⟨v, hvs, hvu, -, H⟩ := H5 u hus
  obtain ⟨ρ', hρ'⟩ := G.exists_routesTo ({s} : Set V) (Set.singleton_nonempty s)
    (fun w _ => ⟨s, rfl, hs.2 w⟩) (Pi.single v 1) ρ
  obtain ⟨σ, hσ⟩ := H ρ' hρ'
  obtain ⟨ρ'', l, hl, hst, rfl⟩ := G.exists_routesTo ({s} : Set V) (Set.singleton_nonempty s)
    (fun w _ => ⟨s, rfl, hs.2 w⟩) (σ + Pi.single v 1) ρ
  have hret : (G.actuateList ⟨σ + Pi.single v 1, ρ⟩ l).ρ = ρ :=
    G.eq_of_routesTo_add hρ' hσ ⟨l, hl, hst, rfl⟩
  obtain ⟨w, hw, hwv⟩ := G.exists_mem_of_stable (⟨σ + Pi.single v 1, ρ⟩ : G.PRState {s}) l hst v
    (fun h => hvs (Set.mem_singleton_iff.1 h)) (by simp)
  have hsend : ∀ j, ∃ w' ∈ l, w'.1 = (G.rotorNext ρ)^[j] u := fun j =>
    G.mem_of_reachesAvoiding _ ρ l hl hst hret w hw
      (by rw [hwv]; exact Relation.ReflTransGen.trans hvu (hcomp j).1)
  have hcyc' : (G.rotorNext (G.actuateList ⟨σ + Pi.single v 1, ρ⟩ l).ρ)^[n] u = u := by
    rw [hret]
    exact hcyc
  obtain ⟨w', hw', hw'u⟩ := hsend 0
  exact G.not_mem_of_rotorNext_cycle hs _ ρ l hl hst u n hn hcyc' w' hw' 0 (by omega) (by rw [hret]; exact hw'u)

/-- `p.acyclic-reachability`, library form (proof lines 538-557): (1) ⇒ (2) by `l.recurrent-rotors-acyclic`
(`forall_rotorReachable_iff`), (2) ⇒ (3) ⇒ (4) ⇒ (5) trivially (lines 539-540), (5) ⇒ (1) by `isAcyclic_of_component`. -/
theorem isAcyclic_tfae {s : V} (hs : G.IsGlobalSink s) (ρ : G.RotorConfig {s}) :
    List.TFAE
      [G.IsAcyclic ρ,
       ∀ ρ₀, G.RotorReachable ρ₀ ρ,
       ∀ ρ₀, G.RotorReachable ρ ρ₀ → G.RotorReachable ρ₀ ρ,
       ∀ v, v ≠ s → ∀ ρ', G.RoutesTo (Pi.single v 1) ρ ρ' → G.RotorReachable ρ' ρ,
       ∀ w, w ≠ s → ∃ v, v ≠ s ∧ G.ReachesAvoiding s v w ∧ G.ReachesAvoiding s w v ∧
         ∀ ρ', G.RoutesTo (Pi.single v 1) ρ ρ' → G.RotorReachable ρ' ρ] := by
  tfae_have 1 → 2 := fun h => (G.forall_rotorReachable_iff hs ρ).2 h
  tfae_have 2 → 3 := fun H ρ₀ _ => H ρ₀
  tfae_have 3 → 4 := fun H v _ ρ' h => H ρ' ⟨Pi.single v 1, h⟩
  tfae_have 4 → 5 := fun H w hw =>
    ⟨w, hw, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, H w hw⟩
  tfae_have 5 → 1 := G.isAcyclic_of_component hs ρ
  tfae_finish

end LaplacianGrowth.Digraph
