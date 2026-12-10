import LaplacianGrowth.Rotor.Circuit
import LaplacianGrowth.Rotor.FirstRepeatedEdge

/-!
# No edge is used twice in the first circuit (`l.circuit-visit-upper`, first circuit)

`chapter-rotor-basic.tex`, lines 872-889. By `l.first-repeated-edge` the first edge traversed twice has tail `o`; such a
traversal is at least the `(deg(o)+1)`st departure from `o`, so it comes after the circuit has ended.
-/

namespace LaplacianGrowth.Digraph

open Fin.NatCast

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Before the first circuit ends, no directed edge is traversed twice. -/
theorem rotorEdge_ne_of_lt_circuitTime_one (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (_hdeg : 1 ≤ G.deg o) {m m' : ℕ} (hmm' : m < m') (hm' : (m' : ℕ∞) < G.circuitTime ρ o 1) :
    G.rotorEdge ρ o m ≠ G.rotorEdge ρ o m' := by
  classical
  intro heq
  -- the first repeat: the least `n` with an earlier time `k < n` traversing the same edge as `n`
  have hP : ∃ n, ∃ k < n, G.rotorEdge ρ o k = G.rotorEdge ρ o n := ⟨m', m, hmm', heq⟩
  have hNle : Nat.find hP ≤ m' := Nat.find_min' hP ⟨m, hmm', heq⟩
  have hfirst : ∀ n' < Nat.find hP, ∀ k < n', G.rotorEdge ρ o k ≠ G.rotorEdge ρ o n' :=
    fun n' hn' k hk h => Nat.find_min hP hn' ⟨k, hk, h⟩
  obtain ⟨k, hk, hkeq⟩ := Nat.find_spec hP
  -- by `l.first-repeated-edge` the first repeat leaves `o`: the walk is at `o` at time `N`
  have hX : G.rotorWalk ρ o (Nat.find hP) = o :=
    G.rotorEdge_fst_eq_of_first_repeat hE ρ o k (Nat.find hP) hk hkeq hfirst
  set N := Nat.find hP with hN
  have hv' : o ∉ (∅ : Set V) := by simp
  haveI : NeZero (G.deg o) := ⟨(Fin.pos (ρ ⟨o, hv'⟩)).ne'⟩
  have hWk : G.rotorWalk ρ o k = o := (congrArg Sigma.fst hkeq).trans hX
  -- equal edges have equal out-edge indices, so `u_N(o) - u_k(o)` is a positive multiple of `deg o`
  have hidx : ((G.rotorEdge ρ o k).2 : ℕ) = ((G.rotorEdge ρ o N).2 : ℕ) :=
    congrArg (fun p : (u : V) × Fin (G.deg u) => (p.2 : ℕ)) hkeq
  rw [G.rotorEdge_snd_val ρ o k o hWk hv', G.rotorEdge_snd_val ρ o N o hX hv', finRotate_iterate_eq,
    finRotate_iterate_eq] at hidx
  have h2 : ((Nat.count (fun j => G.rotorWalk ρ o j = o) k + 1 : ℕ) : Fin (G.deg o)) =
      ((Nat.count (fun j => G.rotorWalk ρ o j = o) N + 1 : ℕ) : Fin (G.deg o)) :=
    add_left_cancel (Fin.ext hidx)
  have h3 : (Nat.count (fun j => G.rotorWalk ρ o j = o) k + 1) % G.deg o =
      (Nat.count (fun j => G.rotorWalk ρ o j = o) N + 1) % G.deg o := by
    have := congrArg Fin.val h2
    rwa [Fin.val_natCast, Fin.val_natCast] at this
  have hmod : Nat.ModEq (G.deg o) (Nat.count (fun j => G.rotorWalk ρ o j = o) k)
      (Nat.count (fun j => G.rotorWalk ρ o j = o) N) :=
    Nat.ModEq.add_right_cancel' 1 h3
  have hcs : Nat.count (fun j => G.rotorWalk ρ o j = o) (k + 1) =
      Nat.count (fun j => G.rotorWalk ρ o j = o) k + 1 := by
    rw [Nat.count_succ]
    simp [hWk]
  have hle : Nat.count (fun j => G.rotorWalk ρ o j = o) (k + 1) ≤
      Nat.count (fun j => G.rotorWalk ρ o j = o) N :=
    Nat.count_monotone (p := fun j => G.rotorWalk ρ o j = o) (by omega)
  have hdvd : G.deg o ∣ Nat.count (fun j => G.rotorWalk ρ o j = o) N -
      Nat.count (fun j => G.rotorWalk ρ o j = o) k :=
    (Nat.modEq_iff_dvd' (by omega)).1 hmod
  have hd_le : G.deg o ≤ Nat.count (fun j => G.rotorWalk ρ o j = o) N -
      Nat.count (fun j => G.rotorWalk ρ o j = o) k :=
    Nat.le_of_dvd (by omega) hdvd
  have hA : G.deg o ≤ Nat.count (fun j => G.rotorWalk ρ o j = o) N := by omega
  -- so the walk has completed a full turn at `o` by time `N`: `N` ends the first circuit
  have hcirc : G.IsCircuitEnd ρ o 1 N := by
    unfold IsCircuitEnd rotorOdometer
    exact ⟨hX, by rw [one_mul]; exact hA⟩
  have hT : G.circuitTime ρ o 1 ≤ (N : ℕ∞) := by
    have hex : ∃ t, G.IsCircuitEnd ρ o 1 t := ⟨N, hcirc⟩
    unfold circuitTime
    rw [dif_pos hex]
    exact_mod_cast Nat.find_min' hex hcirc
  have hNm : (N : ℕ∞) ≤ (m' : ℕ∞) := by exact_mod_cast hNle
  exact lt_irrefl _ (lt_of_lt_of_le hm' (hT.trans hNm))

/-- `l.circuit-visit-upper` for the first circuit: at most `deg x` departures from each `x`. -/
theorem circuitDepartures_one_le (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (x : V) : G.circuitDepartures ρ o 1 x ≤ G.deg x := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hx' : x ∉ (∅ : Set V) := by simp
  haveI : NeZero (G.deg x) := ⟨(Fin.pos (ρ ⟨x, hx'⟩)).ne'⟩
  unfold circuitDepartures at hlt
  set S : Set ℕ := {r : ℕ | G.circuitTime ρ o (1 - 1) ≤ r ∧ (r : ℕ∞) < G.circuitTime ρ o 1 ∧
    G.rotorWalk ρ o r = x} with hS
  -- more than `deg x` departures from `x` before the first circuit ends: take `deg x + 1` of them
  have hk : ((G.deg x + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_succ]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).2 hlt
  obtain ⟨t, htS, htcard⟩ := Set.exists_subset_encard_eq hk
  have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
  have hF : htfin.toFinset.card = G.deg x + 1 := by
    have h := htfin.encard_eq_coe_toFinset_card
    rw [htcard] at h
    exact_mod_cast h.symm
  -- two of these departures use the same outgoing edge of `x`: their counts agree mod `deg x`
  have hsame : ∀ a ∈ t, ∀ b ∈ t, a < b →
      ((Nat.count (fun j => G.rotorWalk ρ o j = x) a : ℕ) : Fin (G.deg x)) =
        ((Nat.count (fun j => G.rotorWalk ρ o j = x) b : ℕ) : Fin (G.deg x)) → False := by
    intro a ha b hb hab hf
    have hWa : G.rotorWalk ρ o a = x := (htS ha).2.2
    have hWb : G.rotorWalk ρ o b = x := (htS hb).2.2
    have hb2 : (b : ℕ∞) < G.circuitTime ρ o 1 := (htS hb).2.1
    have h1 : (G.rotorEdge ρ o a).1 = (G.rotorEdge ρ o b).1 := by
      show G.rotorWalk ρ o a = G.rotorWalk ρ o b
      rw [hWa, hWb]
    have hea : G.rotorEdge ρ o a = G.rotorEdge ρ o b := by
      refine Sigma.ext h1 ((Fin.heq_ext_iff (congrArg G.deg h1)).2 ?_)
      rw [G.rotorEdge_snd_val ρ o a x hWa hx', G.rotorEdge_snd_val ρ o b x hWb hx', finRotate_iterate_eq,
        finRotate_iterate_eq]
      have h2 : ((Nat.count (fun j => G.rotorWalk ρ o j = x) a + 1 : ℕ) : Fin (G.deg x)) =
          ((Nat.count (fun j => G.rotorWalk ρ o j = x) b + 1 : ℕ) : Fin (G.deg x)) := by
        rw [Nat.cast_add, Nat.cast_add, hf]
      rw [h2]
    exact G.rotorEdge_ne_of_lt_circuitTime_one hE ρ o hdeg hab hb2 hea
  have hcard : (Finset.univ : Finset (Fin (G.deg x))).card < htfin.toFinset.card := by
    rw [hF, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha, b, hb, hab, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun r : ℕ => ((Nat.count (fun j => G.rotorWalk ρ o j = x) r : ℕ) : Fin (G.deg x)))
    (fun r _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have ha' : a ∈ t := (Set.Finite.mem_toFinset htfin).1 ha
  have hb' : b ∈ t := (Set.Finite.mem_toFinset htfin).1 hb
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact hsame a ha' b hb' h hf
  · exact hsame b hb' a ha' h hf.symm

end LaplacianGrowth.Digraph
