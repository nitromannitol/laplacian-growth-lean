import LaplacianGrowth.Rotor.CircuitReflecting
import LaplacianGrowth.Rotor.CircuitRotorPath
import LaplacianGrowth.Rotor.CircuitRotorPaths
import LaplacianGrowth.Rotor.CircuitBasic
import LaplacianGrowth.Rotor.CircuitVisit
import LaplacianGrowth.Rotor.FirstRepeatedEdge
import LaplacianGrowth.Rotor.ReflectingBoundary

/-!
# The edges of a circuit inside a set with reflecting boundary (proof of `p.circuitconverse`, Step 2)

`chapter-rotor-basic.tex`, lines 1138-1148: "By `l.circuit-rotor-path`, it has exactly `deg(x)` departures from every vertex
`x ∈ S_n`, so it uses every edge with tail in `S_n` once. Each vertex of `∂S_n` is entered once from each of its neighbors
in `S_n` and, since `S_n` has a reflecting boundary, the walk leaves it once toward each. Hence the circuit uses exactly the
edges incident to `S_n`, once in each direction. At time `T(n)`, the rotors on `S_n` are back in their positions at time
`T(n-1)`, and the rotors on `∂S_n` point into `S_n`."
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

open Fin.NatCast Fin.CommRing

/-- Two distinct times before the end of the first circuit traverse distinct directed edges. -/
theorem circReflE_edge_inj (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (N : ℕ) (hN : G.circuitTime ρ o 1 = N) (r r' : ℕ) (hr : r < N) (hr' : r' < N)
    (h : G.rotorEdge ρ o r = G.rotorEdge ρ o r') : r = r' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact G.rotorEdge_ne_of_lt_circuitTime_one hE ρ o hdeg hlt (by rw [hN]; exact_mod_cast hr') h
  · exact G.rotorEdge_ne_of_lt_circuitTime_one hE ρ o hdeg hlt (by rw [hN]; exact_mod_cast hr) h.symm

/-- Two times before the end of the first circuit with the same walk position and the same next position coincide. -/
theorem circReflE_time_inj (hs : G.IsSimple) (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hdeg : 1 ≤ G.deg o) (N : ℕ) (hN : G.circuitTime ρ o 1 = N) (r r' : ℕ) (hr : r < N) (hr' : r' < N)
    (h1 : G.rotorWalk ρ o r = G.rotorWalk ρ o r') (h2 : G.rotorWalk ρ o (r + 1) = G.rotorWalk ρ o (r' + 1)) :
    r = r' :=
  G.circReflE_edge_inj hE ρ o hdeg N hN r r' hr hr' (G.rotorEdge_eq_of_walk hs ρ o r r' h1 h2)

/-- Before the end of the first circuit, the walk never steps from `∂S` to `V ∖ S`. -/
theorem circReflE_no_bad (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (S : Set V)
    (ρ : G.RotorConfig (∅ : Set V)) (hR : G.HasReflectingBoundary S ρ) (o : V) (ho : o ∈ S) (hdeg : 1 ≤ G.deg o)
    (N : ℕ) (hN : G.circuitTime ρ o 1 = N) (r : ℕ) (hr : r < N) :
    ¬ (G.rotorWalk ρ o r ∈ G.outerBoundary S ∧ G.rotorWalk ρ o (r + 1) ∉ S) := by
  rintro ⟨hb, hout⟩
  have h := G.circuitTime_one_le_of_bad_step hs hsym hc S ρ hR o ho hdeg r hb hout
  rw [hN] at h
  have h' : N ≤ r := by exact_mod_cast h
  omega

/-- Up to the end of the first circuit, the walk stays in `S ∪ ∂S`. -/
theorem circReflE_walk_mem (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (S : Set V)
    (hS : S.Finite) (ρ : G.RotorConfig (∅ : Set V)) (hR : G.HasReflectingBoundary S ρ) (o : V) (ho : o ∈ S)
    (hdeg : 1 ≤ G.deg o) (N : ℕ) (hN : G.circuitTime ρ o 1 = N) (r : ℕ) (hr : r ≤ N) :
    G.rotorWalk ρ o r ∈ S ∪ G.outerBoundary S :=
  (G.circuitTime_one_lt_top_of_reflecting hs hsym hc S hS ρ hR o ho hdeg).2 r (by rw [hN]; exact_mod_cast hr)

/-- Every out-edge of a vertex `x ∈ S` is traversed before the end of the first circuit: the `k`th departure from `x`
uses the out-edge with index `ρ x + (k + 1)`, and the `deg x` departures from `x` cover all of them. -/
theorem circReflE_exists_of_mem (hE : G.IsEulerianLF) (S : Set V) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hdeg : 1 ≤ G.deg o) (hpath : ∀ x ∈ S, ∃ k, (G.rotorNext ρ)^[k] x = o) (N : ℕ)
    (hN : G.circuitTime ρ o 1 = N) (x : V) (hx : x ∈ S) (j : Fin (G.deg x)) :
    ∃ r < N, G.rotorEdge ρ o r = ⟨x, j⟩ := by
  have hx' : x ∉ (∅ : Set V) := by simp
  haveI : NeZero (G.deg x) := ⟨(Fin.pos j).ne'⟩
  have hT : G.circuitTime ρ o 1 < ⊤ := by rw [hN]; exact ENat.coe_lt_top N
  have hdep := G.circuitDepartures_one_eq_of_rotorPath hE ρ o hdeg hT x (hpath x hx)
  have hodo : G.rotorOdometer ρ o N x = G.deg x := by
    have h := G.circRP_departures_one_eq ρ o N hN x
    rw [hdep] at h
    exact_mod_cast h.symm
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = (j - ρ ⟨x, hx'⟩ - 1 : Fin (G.deg x)).val := ⟨_, rfl⟩
  have hkcast : ((k : ℕ) : Fin (G.deg x)) = j - ρ ⟨x, hx'⟩ - 1 := by
    rw [hkdef, Fin.cast_val_eq_self]
  have hk : k < Nat.count (fun r => G.rotorWalk ρ o r = x) N := by
    show k < G.rotorOdometer ρ o N x
    rw [hodo, hkdef]
    exact (j - ρ ⟨x, hx'⟩ - 1 : Fin (G.deg x)).isLt
  obtain ⟨hp, hcnt⟩ := circBasic_nth_spec (fun r => G.rotorWalk ρ o r = x) k N hk
  refine ⟨Nat.nth (fun r => G.rotorWalk ρ o r = x) k, Nat.nth_lt_of_lt_count hk, ?_⟩
  have hsum : ρ ⟨x, hx'⟩ + ((j - ρ ⟨x, hx'⟩ - 1 : Fin (G.deg x)) + 1) = j := by ring
  have hval : ((G.rotorEdge ρ o (Nat.nth (fun r => G.rotorWalk ρ o r = x) k)).2 : ℕ) = (j : ℕ) := by
    rw [G.rotorEdge_snd_val ρ o (Nat.nth (fun r => G.rotorWalk ρ o r = x) k) x hp hx', hcnt,
      finRotate_iterate_eq, Nat.cast_succ, hkcast, hsum]
  exact Sigma.ext hp ((Fin.heq_ext_iff (congrArg G.deg hp)).2 hval)

/-- Before the end of the first circuit, an edge `(u, head)` is traversed only if an endpoint lies in `S`: a step from
`∂S` to `V ∖ S` would be a bad step, which is impossible before `T(1)`. -/
theorem circReflE_mem_of_edge (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (S : Set V)
    (hS : S.Finite) (ρ : G.RotorConfig (∅ : Set V)) (hR : G.HasReflectingBoundary S ρ) (o : V) (ho : o ∈ S)
    (hdeg : 1 ≤ G.deg o) (N : ℕ) (hN : G.circuitTime ρ o 1 = N) (u : V) (i : Fin (G.deg u)) (r : ℕ) (hr : r < N)
    (h : G.rotorEdge ρ o r = ⟨u, i⟩) : u ∈ S ∨ G.head u i ∈ S := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hu, hw⟩ := hcon
  have hwalk : G.rotorWalk ρ o r = u := congrArg Sigma.fst h
  have hsucc : G.rotorWalk ρ o (r + 1) = G.head u i := by
    rw [← G.head_rotorEdge ρ o r, h]
  rcases G.circReflE_walk_mem hs hsym hc S hS ρ hR o ho hdeg N hN r hr.le with hS' | hB
  · rw [hwalk] at hS'
    exact hu hS'
  · exact G.circReflE_no_bad hs hsym hc S ρ hR o ho hdeg N hN r hr ⟨hB, by rw [hsucc]; exact hw⟩

/-- If `u ∉ S` has a neighbour `head u i ∈ S`, the edge `(u, head u i)` is traversed before the end of the first circuit.

Counting: let `D` be the departure times from `u` before `N`, `E` the entry times, and `NS` the neighbours of `u` in `S`.
Each entry comes from `S` and each `w ∈ NS` is entered once (the edge `(w, u)` is used once), so `|E| = |NS|`. Also
`|D| = |E|` (`card_entries_eq_card_departures`). A departure from `u` goes to `NS` (no bad step), injectively, so it is a
bijection `D → NS`, and every edge from `u` into `S` is used. -/
theorem circReflE_exists_of_head (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (S : Set V)
    (hS : S.Finite) (ρ : G.RotorConfig (∅ : Set V)) (hR : G.HasReflectingBoundary S ρ) (o : V) (ho : o ∈ S)
    (hdeg : 1 ≤ G.deg o) (hpath : ∀ x ∈ S, ∃ k, (G.rotorNext ρ)^[k] x = o) (N : ℕ)
    (hN : G.circuitTime ρ o 1 = N) (u : V) (i : Fin (G.deg u)) (hu : u ∉ S) (hw : G.head u i ∈ S) :
    ∃ r < N, G.rotorEdge ρ o r = ⟨u, i⟩ := by
  classical
  have hE : G.IsEulerianLF := G.isEulerianLF_of_isSymmetric hs hsym hc
  have hXT : G.rotorWalk ρ o N = o := (G.isCircuitEnd_of_circuitTime_eq ρ o 1 N hN).1.1
  have huB : u ∈ G.outerBoundary S := ⟨hu, G.head u i, hw, (hsym u (G.head u i)).1 ⟨i, rfl⟩⟩
  obtain ⟨DS, hDS⟩ : ∃ D : Finset ℕ, D = (Finset.range N).filter (fun r => G.rotorWalk ρ o r = u) := ⟨_, rfl⟩
  obtain ⟨ES, hES⟩ : ∃ E : Finset ℕ, E = (Finset.range N).filter (fun r => G.rotorWalk ρ o (r + 1) = u) :=
    ⟨_, rfl⟩
  obtain ⟨NS, hNS⟩ : ∃ F : Finset V, F = hS.toFinset.filter (fun w => G.Adj u w) := ⟨_, rfl⟩
  have hmemDS : ∀ r, r ∈ DS ↔ r < N ∧ G.rotorWalk ρ o r = u := by
    intro r
    rw [hDS, Finset.mem_filter, Finset.mem_range]
  have hmemES : ∀ r, r ∈ ES ↔ r < N ∧ G.rotorWalk ρ o (r + 1) = u := by
    intro r
    rw [hES, Finset.mem_filter, Finset.mem_range]
  have hmemNS : ∀ w, w ∈ NS ↔ w ∈ S ∧ G.Adj u w := by
    intro w
    rw [hNS, Finset.mem_filter, Set.Finite.mem_toFinset]
  -- departures from `u` and entries into `u` before `N` are equally many
  have hDE : DS.card = ES.card := by
    have h1 : DS.card = Nat.count (fun r => G.rotorWalk ρ o r = u) N := by
      rw [hDS, Nat.count_eq_card_filter_range]
    have h2 : ES.card = Nat.count (fun r => G.rotorWalk ρ o (r + 1) = u) N := by
      rw [hES, Nat.count_eq_card_filter_range]
    rw [h1, h2]
    exact (G.card_entries_eq_card_departures ρ o N hXT u).symm
  -- a departure from `u` before `N` leads into `S`, to a neighbour of `u`
  have hDmaps : ∀ r ∈ DS, G.rotorWalk ρ o (r + 1) ∈ NS := by
    intro r hr
    obtain ⟨hrN, hru⟩ := (hmemDS r).1 hr
    have hadj : G.Adj u (G.rotorWalk ρ o (r + 1)) := by
      have h := G.adj_rotorWalk ρ o r
      rw [hru] at h
      exact h
    have hmemS : G.rotorWalk ρ o (r + 1) ∈ S := by
      by_contra hns
      exact G.circReflE_no_bad hs hsym hc S ρ hR o ho hdeg N hN r hrN ⟨by rw [hru]; exact huB, hns⟩
    exact (hmemNS _).2 ⟨hmemS, hadj⟩
  have hDinj : Set.InjOn (fun r => G.rotorWalk ρ o (r + 1)) (DS : Set ℕ) := by
    intro r hr r' hr' heq
    obtain ⟨hrN, hru⟩ := (hmemDS r).1 (Finset.mem_coe.1 hr)
    obtain ⟨hrN', hru'⟩ := (hmemDS r').1 (Finset.mem_coe.1 hr')
    exact G.circReflE_time_inj hs hE ρ o hdeg N hN r r' hrN hrN' (hru.trans hru'.symm) heq
  -- an entry into `u` before `N` comes from a neighbour of `u` in `S`
  have hEmaps : ∀ r ∈ ES, G.rotorWalk ρ o r ∈ NS := by
    intro r hr
    obtain ⟨hrN, hru⟩ := (hmemES r).1 hr
    have hmemS : G.rotorWalk ρ o r ∈ S := by
      rcases G.circReflE_walk_mem hs hsym hc S hS ρ hR o ho hdeg N hN r hrN.le with h | h
      · exact h
      · exact (G.circReflE_no_bad hs hsym hc S ρ hR o ho hdeg N hN r hrN ⟨h, by rw [hru]; exact hu⟩).elim
    have hadj0 : G.Adj (G.rotorWalk ρ o r) u := by
      have h := G.adj_rotorWalk ρ o r
      rw [hru] at h
      exact h
    exact (hmemNS _).2 ⟨hmemS, (hsym u (G.rotorWalk ρ o r)).2 hadj0⟩
  have hEinj : Set.InjOn (fun r => G.rotorWalk ρ o r) (ES : Set ℕ) := by
    intro r hr r' hr' heq
    obtain ⟨hrN, hru⟩ := (hmemES r).1 (Finset.mem_coe.1 hr)
    obtain ⟨hrN', hru'⟩ := (hmemES r').1 (Finset.mem_coe.1 hr')
    exact G.circReflE_time_inj hs hE ρ o hdeg N hN r r' hrN hrN' heq (hru.trans hru'.symm)
  -- every neighbour of `u` in `S` is entered (its edge into `u` is traversed before `N`)
  have hNSsub : NS ⊆ ES.image (fun r => G.rotorWalk ρ o r) := by
    intro w hw
    obtain ⟨hwS, hadj⟩ := (hmemNS w).1 hw
    obtain ⟨j, hj⟩ := (hsym u w).1 hadj
    obtain ⟨r, hrN, hre⟩ := G.circReflE_exists_of_mem hE S ρ o hdeg hpath N hN w hwS j
    have hentry : G.rotorWalk ρ o (r + 1) = u := by
      rw [← G.head_rotorEdge ρ o r, hre]
      exact hj
    exact Finset.mem_image.2 ⟨r, (hmemES r).2 ⟨hrN, hentry⟩, congrArg Sigma.fst hre⟩
  have hES_le : ES.card ≤ NS.card :=
    Finset.card_le_card_of_injOn (fun r => G.rotorWalk ρ o r)
      (fun r hr => Finset.mem_coe.2 (hEmaps r (Finset.mem_coe.1 hr))) hEinj
  have hNS_le : NS.card ≤ ES.card := (Finset.card_le_card hNSsub).trans Finset.card_image_le
  -- so the departures from `u` hit every neighbour of `u` in `S`
  have himage : DS.image (fun r => G.rotorWalk ρ o (r + 1)) = NS := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hw
      exact hDmaps r hr
    · rw [Finset.card_image_of_injOn hDinj]
      omega
  have hwNS : G.head u i ∈ NS := (hmemNS _).2 ⟨hw, ⟨i, rfl⟩⟩
  rw [← himage, Finset.mem_image] at hwNS
  obtain ⟨r, hr, hrw⟩ := hwNS
  obtain ⟨hrN, hru⟩ := (hmemDS r).1 hr
  refine ⟨r, hrN, ?_⟩
  exact G.sigma_eq_of_head hs (G.rotorEdge ρ o r) ⟨u, i⟩ hru (by rw [G.head_rotorEdge ρ o r]; exact hrw)

open Classical in
/-- The first circuit traverses each directed edge with an endpoint in `S` exactly once, and no other edge. -/
theorem encard_rotorEdge_eq_of_reflecting (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (S : Set V) (hS : S.Finite) (ρ : G.RotorConfig (∅ : Set V)) (hR : G.HasReflectingBoundary S ρ) (o : V) (ho : o ∈ S)
    (hdeg : 1 ≤ G.deg o) (hpath : ∀ x ∈ S, ∃ k, (G.rotorNext ρ)^[k] x = o) (p : (u : V) × Fin (G.deg u)) :
    {r : ℕ | (r : ℕ∞) < G.circuitTime ρ o 1 ∧ G.rotorEdge ρ o r = p}.encard =
      if p.1 ∈ S ∨ G.head p.1 p.2 ∈ S then 1 else 0 := by
  obtain ⟨u, i⟩ := p
  dsimp only
  have hE : G.IsEulerianLF := G.isEulerianLF_of_isSymmetric hs hsym hc
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp
    (G.circuitTime_one_lt_top_of_reflecting hs hsym hc S hS ρ hR o ho hdeg).1.ne
  have hN' : G.circuitTime ρ o 1 = N := hN.symm
  have hset : {r : ℕ | (r : ℕ∞) < G.circuitTime ρ o 1 ∧ G.rotorEdge ρ o r = ⟨u, i⟩} =
      {r : ℕ | r < N ∧ G.rotorEdge ρ o r = ⟨u, i⟩} := by
    ext r
    simp only [Set.mem_setOf_eq, hN', ENat.coe_lt_coe]
  rw [hset]
  by_cases hcond : u ∈ S ∨ G.head u i ∈ S
  · rw [if_pos hcond]
    obtain ⟨r0, hr0N, hr0⟩ : ∃ r0, r0 < N ∧ G.rotorEdge ρ o r0 = ⟨u, i⟩ := by
      by_cases hu : u ∈ S
      · exact G.circReflE_exists_of_mem hE S ρ o hdeg hpath N hN' u hu i
      · exact G.circReflE_exists_of_head hs hsym hc S hS ρ hR o ho hdeg hpath N hN' u i hu
          (hcond.resolve_left hu)
    rw [Set.encard_eq_one]
    refine ⟨r0, ?_⟩
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr, he⟩
      exact G.circReflE_edge_inj hE ρ o hdeg N hN' r r0 hr hr0N (he.trans hr0.symm)
    · rintro rfl
      exact ⟨hr0N, hr0⟩
  · rw [if_neg hcond, Set.encard_eq_zero]
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hr he
    exact hcond (G.circReflE_mem_of_edge hs hsym hc S hS ρ hR o ho hdeg N hN' u i r hr he)

/-- At `T(1)` the rotors on `S` are back in place, each rotor on `∂S` points into `S`, and the rotors off `S ∪ ∂S` are
unchanged. -/
theorem rotorAt_circuitTime_one_of_reflecting (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (S : Set V) (hS : S.Finite) (ρ : G.RotorConfig (∅ : Set V)) (hR : G.HasReflectingBoundary S ρ) (o : V) (ho : o ∈ S)
    (hdeg : 1 ≤ G.deg o) (hpath : ∀ x ∈ S, ∃ k, (G.rotorNext ρ)^[k] x = o) (t : ℕ) (ht : G.circuitTime ρ o 1 = t) :
    (∀ x ∈ S, G.rotorAt ρ o t ⟨x, by simp⟩ = ρ ⟨x, by simp⟩) ∧
      (∀ y ∈ G.outerBoundary S, G.rotorNext (G.rotorAt ρ o t) y ∈ S) ∧
      ∀ z, z ∉ S → z ∉ G.outerBoundary S → G.rotorAt ρ o t ⟨z, by simp⟩ = ρ ⟨z, by simp⟩ := by
  have hE : G.IsEulerianLF := G.isEulerianLF_of_isSymmetric hs hsym hc
  have hX : G.rotorWalk ρ o t = o := (G.isCircuitEnd_of_circuitTime_eq ρ o 1 t ht).1.1
  refine ⟨?_, ?_, ?_⟩
  · -- on `S`: the rotor makes a full turn, since the `deg x` departures from `x` are all before `T(1)`
    intro x hx
    have hx' : x ∉ (∅ : Set V) := by simp
    haveI : NeZero (G.deg x) := ⟨(Fin.pos (ρ ⟨x, hx'⟩)).ne'⟩
    have hT : G.circuitTime ρ o 1 < ⊤ := by rw [ht]; exact ENat.coe_lt_top t
    have hdep := G.circuitDepartures_one_eq_of_rotorPath hE ρ o hdeg hT x (hpath x hx)
    have hodo : Nat.count (fun r => G.rotorWalk ρ o r = x) t = G.deg x := by
      have h := G.circRP_departures_one_eq ρ o t ht x
      rw [hdep] at h
      exact_mod_cast h.symm
    show (G.walkStep^[t] (ρ, o)).1 ⟨x, hx'⟩ = ρ ⟨x, hx'⟩
    rw [G.rotor_formula ρ o t x hx', hodo, finRotate_iterate_eq, Fin.natCast_self, add_zero]
  · -- on `∂S`: the last departure from `y` before `T(1)` went into `S`, and the rotor points to where it went
    intro y hy
    have hy' : y ∉ S ∧ ∃ x ∈ S, G.Adj x y := hy
    obtain ⟨hyS, w, hwS, hadj⟩ := hy'
    obtain ⟨j, hj⟩ := hadj
    obtain ⟨r, hrt, hre⟩ := G.circReflE_exists_of_mem hE S ρ o hdeg hpath t ht w hwS j
    have hentry : G.rotorWalk ρ o (r + 1) = y := by
      rw [← G.head_rotorEdge ρ o r, hre]
      exact hj
    have hst : r + 1 < t := by
      by_contra hcon
      have heq : r + 1 = t := by omega
      have hyo : y = o := by rw [← hentry, heq, hX]
      exact hyS (by rw [hyo]; exact ho)
    obtain ⟨L, _, hLt, hLy, hLlast⟩ := G.circPath_last_departure ρ o t (r + 1) hst
    have hLy' : G.rotorWalk ρ o L = y := hLy.trans hentry
    have hyB : G.rotorWalk ρ o L ∈ G.outerBoundary S := by
      rw [hLy']
      exact ⟨hyS, w, hwS, ⟨j, hj⟩⟩
    have hLS : G.rotorWalk ρ o (L + 1) ∈ S := by
      by_contra hns
      exact G.circReflE_no_bad hs hsym hc S ρ hR o ho hdeg t ht L hLt ⟨hyB, hns⟩
    have hlast : ∀ r', L < r' → r' < t → G.rotorWalk ρ o r' ≠ G.rotorWalk ρ o L := by
      intro r' h1 h2
      rw [hLy', ← hentry]
      exact hLlast r' h1 h2
    have key : G.rotorNext (G.rotorAt ρ o t) (G.rotorWalk ρ o L) = G.rotorWalk ρ o (L + 1) :=
      G.rotorNext_rotorAt_of_last ρ o L t hLt hlast
    rw [hLy'] at key
    rw [key]
    exact hLS
  · -- off `S ∪ ∂S`: the walk never visits `z` before `T(1)`, so the rotor is unchanged
    intro z hzS hzB
    have hz' : z ∉ (∅ : Set V) := by simp
    have hcnt : Nat.count (fun r => G.rotorWalk ρ o r = z) t = 0 := by
      apply count_eq_zero_of_forall
      intro j hj hwalk
      have hwalk' : G.rotorWalk ρ o j = z := hwalk
      have hmem := (G.circuitTime_one_lt_top_of_reflecting hs hsym hc S hS ρ hR o ho hdeg).2 j
        (by rw [ht]; exact_mod_cast hj.le)
      rw [hwalk'] at hmem
      rcases hmem with h | h
      · exact hzS h
      · exact hzB h
    show (G.walkStep^[t] (ρ, o)).1 ⟨z, hz'⟩ = ρ ⟨z, hz'⟩
    simp only [G.rotor_formula ρ o t z hz', hcnt, Function.iterate_zero, id_eq]

end LaplacianGrowth.Digraph
