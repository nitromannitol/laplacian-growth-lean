import LaplacianGrowth.Rotor.CircuitGrowth
import LaplacianGrowth.Rotor.ReflectingBoundary
import LaplacianGrowth.Rotor.SymmetricEulerian

/-!
# A circuit inside a set with reflecting boundary (proof of `p.circuitconverse`, Step 2)

`chapter-rotor-basic.tex`, lines 1133-1137: "As in the proof of `l.reflecting-boundary-return`, a step from `∂S_n` to
`V ∖ S_n` requires an edge to be traversed twice, so by `l.first-repeated-edge` the walk returns to `o` for the `deg(o)`th
time, completing the `n`th circuit, before such a step. The circuit therefore stays in the finite set `S_n ∪ ∂S_n`, and by
`l.circuit-visit-upper` it is complete."
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

open Classical in
/-- Counting neighbours of `y` in `S` (the count of `card_nbrs_le`, without finiteness of `S`): when the `(M+1)`st
departure from `y` leaves `S`, every neighbour of `y` in `S` is one of the first `M` heads, or `deg y ≤ M`. -/
theorem circRefl_nbrs_le (S : Set V) (ρ : G.RotorConfig (∅ : Set V)) (hR : G.HasReflectingBoundary S ρ) (y : V)
    (hy : y ∈ G.outerBoundary S) (M : ℕ)
    (hout : G.head y ((finRotate (G.deg y))^[M + 1] (ρ ⟨y, by simp⟩)) ∉ S) :
    ∃ Nb : Finset V, (∀ w ∈ S, G.Adj y w → w ∈ Nb) ∧ Nb.card ≤ M := by
  by_cases hk : M + 1 ≤ G.deg y
  · refine ⟨(Finset.Icc 1 M).image (fun j => G.head y ((finRotate (G.deg y))^[j] (ρ ⟨y, by simp⟩))), ?_, ?_⟩
    · intro w hw hadj
      obtain ⟨j, hj1, hjk, hjw⟩ := hR y hy (M + 1) (by omega) hk hout w hw hadj
      exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, by omega⟩, hjw⟩
    · calc _ ≤ (Finset.Icc 1 M).card := Finset.card_image_le
        _ = M := by rw [Nat.card_Icc]; omega
  · refine ⟨Finset.univ.image (fun i : Fin (G.deg y) => G.head y i), ?_, ?_⟩
    · intro w _ hadj
      obtain ⟨i, hi⟩ := hadj
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    · calc _ ≤ (Finset.univ : Finset (Fin (G.deg y))).card := Finset.card_image_le
        _ = G.deg y := by rw [Finset.card_univ, Fintype.card_fin]
        _ ≤ M := by omega

open Classical in
/-- Before the first step from `∂S` to `V ∖ S` (at time `t`), some directed edge is traversed twice, at times `k < k' < t`.
This is the pigeonhole count in `exists_return_of_hasReflectingBoundary`. -/
theorem circRefl_repeat_of_bad (hs : G.IsSimple) (hsym : G.IsSymmetric) (S : Set V)
    (ρ : G.RotorConfig (∅ : Set V)) (hR : G.HasReflectingBoundary S ρ) (x : V) (hx : x ∈ S) (t : ℕ)
    (hyB : G.rotorWalk ρ x t ∈ G.outerBoundary S) (hzS : G.rotorWalk ρ x (t + 1) ∉ S)
    (hmin : ∀ m < t, ¬ (G.rotorWalk ρ x m ∈ G.outerBoundary S ∧ G.rotorWalk ρ x (m + 1) ∉ S)) :
    ∃ k k', k < k' ∧ k' < t ∧ G.rotorEdge ρ x k = G.rotorEdge ρ x k' := by
  have hnb := G.walk_mem_of_no_bad S x hx ρ t hmin
  set y := G.rotorWalk ρ x t with hy
  have hyS' : y ∉ S := hyB.1
  have hy0 : y ∉ (∅ : Set V) := by simp
  obtain ⟨M, hM⟩ : ∃ M, Nat.count (fun j => G.rotorWalk ρ x j = y) t = M := ⟨_, rfl⟩
  have hcount1 : Nat.count (fun j => G.rotorWalk ρ x j = y) (t + 1) = M + 1 := by
    rw [Nat.count_succ, hM]
    simp [hy]
  have hp0 : G.rotorWalk ρ x 0 ≠ y := by
    intro h0
    apply hyS'
    rw [← h0]
    exact hx
  have hsucc : Nat.count (fun k => G.rotorWalk ρ x (k + 1) = y) t = M + 1 := by
    rw [← hcount1, Nat.count_succ']
    simp [hp0]
  -- the departure at time `t` is the `(M+1)`-st departure from `y`
  have hz : G.head y ((G.walkStep^[t + 1] (ρ, x)).1 ⟨y, hy0⟩) = G.rotorWalk ρ x (t + 1) :=
    G.head_rotorEdge ρ x t
  rw [G.rotor_formula ρ x (t + 1) y hy0, hcount1] at hz
  have hout : G.head y ((finRotate (G.deg y))^[M + 1] (ρ ⟨y, hy0⟩)) ∉ S := by
    rw [hz]
    exact hzS
  obtain ⟨Nb, hNbmem, hNb_card⟩ := G.circRefl_nbrs_le S ρ hR y hyB M hout
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ,
      P = Finset.filter (fun k => G.rotorWalk ρ x (k + 1) = y) (Finset.range t) := ⟨_, rfl⟩
  have hPcard : P.card = M + 1 := by
    rw [hP]
    rw [Nat.count_eq_card_filter_range] at hsucc
    exact hsucc
  have hlt : Nb.card < P.card := by
    rw [hPcard]
    omega
  have hmaps : Set.MapsTo (fun a => G.rotorWalk ρ x a) (P : Set ℕ) (Nb : Set V) := by
    intro a ha
    simp only [Finset.mem_coe, hP, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨hat, hay⟩ := ha
    have hwS' : G.rotorWalk ρ x a ∈ S := by
      rcases hnb a hat.le with h | h
      · exact h
      · exact (hmin a hat ⟨h, by rw [hay]; exact hyS'⟩).elim
    have hadj := G.adj_rotorWalk ρ x a
    rw [hay] at hadj
    exact Finset.mem_coe.2 (hNbmem _ hwS' ((hsym _ _).1 hadj))
  obtain ⟨k, hk, k', hk', hne, hkk⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  simp only [hP, Finset.mem_filter, Finset.mem_range] at hk hk'
  obtain ⟨hkt, hk2⟩ := hk
  obtain ⟨hk't, hk2'⟩ := hk'
  have hedge := G.rotorEdge_eq_of_walk hs ρ x k k' hkk (hk2.trans hk2'.symm)
  rcases Nat.lt_or_gt_of_ne hne with hlt' | hlt'
  · exact ⟨k, k', hlt', hk't, hedge⟩
  · exact ⟨k', k, hlt', hkt, hedge.symm⟩

/-- A step from `∂S` to `V ∖ S` comes after the end of the first circuit. -/
theorem circuitTime_one_le_of_bad_step (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (S : Set V) (ρ : G.RotorConfig (∅ : Set V)) (hR : G.HasReflectingBoundary S ρ) (o : V) (ho : o ∈ S)
    (hdeg : 1 ≤ G.deg o) (t : ℕ) (ht : G.rotorWalk ρ o t ∈ G.outerBoundary S) (ht' : G.rotorWalk ρ o (t + 1) ∉ S) :
    G.circuitTime ρ o 1 ≤ t := by
  classical
  have hE : G.IsEulerianLF := G.isEulerianLF_of_isSymmetric hs hsym hc
  -- the first step from `∂S` to `V ∖ S`, at time `t₀ ≤ t`
  have hex : ∃ s, G.rotorWalk ρ o s ∈ G.outerBoundary S ∧ G.rotorWalk ρ o (s + 1) ∉ S := ⟨t, ht, ht'⟩
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ⟨ht, ht'⟩
  obtain ⟨k, k', hkk', hk't, hedge⟩ := G.circRefl_repeat_of_bad hs hsym S ρ hR o ho (Nat.find hex)
    (Nat.find_spec hex).1 (Nat.find_spec hex).2 (fun m hm => Nat.find_min hex hm)
  -- the edge repeated at `k < k'` cannot be traversed twice before the first circuit ends
  have hT : G.circuitTime ρ o 1 ≤ (k' : ℕ∞) := by
    by_contra hlt
    exact G.rotorEdge_ne_of_lt_circuitTime_one hE ρ o hdeg hkk' (not_le.mp hlt) hedge
  have hk'le : k' ≤ t := le_trans hk't.le hle
  exact hT.trans (by exact_mod_cast hk'le)

/-- The first circuit is complete and stays in `S ∪ ∂S`. -/
theorem circuitTime_one_lt_top_of_reflecting (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (S : Set V) (hS : S.Finite) (ρ : G.RotorConfig (∅ : Set V)) (hR : G.HasReflectingBoundary S ρ) (o : V) (ho : o ∈ S)
    (hdeg : 1 ≤ G.deg o) :
    G.circuitTime ρ o 1 < ⊤ ∧ ∀ r : ℕ, (r : ℕ∞) ≤ G.circuitTime ρ o 1 → G.rotorWalk ρ o r ∈ S ∪ G.outerBoundary S := by
  classical
  have hE : G.IsEulerianLF := G.isEulerianLF_of_isSymmetric hs hsym hc
  -- before the first circuit ends, no step from `∂S` to `V ∖ S`: the walk stays in `S ∪ ∂S`
  have hmem : ∀ r : ℕ, (r : ℕ∞) ≤ G.circuitTime ρ o 1 → G.rotorWalk ρ o r ∈ S ∪ G.outerBoundary S := by
    intro r hr
    have hN : ∀ m < r, ¬ (G.rotorWalk ρ o m ∈ G.outerBoundary S ∧ G.rotorWalk ρ o (m + 1) ∉ S) := by
      intro m hm hbad
      have hm' : (m : ℕ∞) < G.circuitTime ρ o 1 := lt_of_lt_of_le (by exact_mod_cast hm) hr
      exact absurd (G.circuitTime_one_le_of_bad_step hs hsym hc S ρ hR o ho hdeg m hbad.1 hbad.2) (not_le.mpr hm')
    rcases G.walk_mem_of_no_bad S o ho ρ r hN r le_rfl with h | h
    · exact Set.mem_union_left _ h
    · exact Set.mem_union_right _ h
  refine ⟨?_, hmem⟩
  by_contra htop
  have htop' : G.circuitTime ρ o 1 = ⊤ := top_le_iff.mp (not_lt.mp htop)
  -- the walk is in the finite set `W = S ∪ ∂S` at all times
  have hWfin : (S ∪ G.outerBoundary S).Finite := hS.union (G.outerBoundary_finite S hS)
  -- the departures from each `x ∈ W` in the (whole) first circuit: at most `deg x`
  have hfinA : ∀ x ∈ S ∪ G.outerBoundary S,
      {r : ℕ | G.circuitTime ρ o (1 - 1) ≤ r ∧ (r : ℕ∞) < G.circuitTime ρ o 1 ∧ G.rotorWalk ρ o r = x}.Finite := by
    intro x _
    apply Set.finite_of_encard_le_coe (k := G.deg x)
    exact G.circuitDepartures_le hE ρ o hdeg 1 le_rfl x
  -- every time `r` is a departure from `X_r ∈ W`, so `ℕ` is a finite union of finite sets
  have hcover : (Set.univ : Set ℕ) ⊆
      ⋃ x ∈ S ∪ G.outerBoundary S,
        {r : ℕ | G.circuitTime ρ o (1 - 1) ≤ r ∧ (r : ℕ∞) < G.circuitTime ρ o 1 ∧ G.rotorWalk ρ o r = x} := by
    intro r _
    refine Set.mem_biUnion (hmem r (by rw [htop']; exact le_top)) ⟨?_, ?_, rfl⟩
    · simp [circuitTime_zero]
    · rw [htop']
      exact ENat.coe_lt_top r
  exact Set.infinite_univ ((hWfin.biUnion hfinA).subset hcover)

end LaplacianGrowth.Digraph
