import LaplacianGrowth.Rotor.StoppedOdometer
import LaplacianGrowth.Rotor.RangeBound

/-!
# The finite experiment returns as often as the infinite one (`l.rotor-finite-ball-limit`)

`chapter-rotor-basic.tex` at `65beea4`, lines 1786-1800. The number of particles that return to `o` is the number of departures
along the edges into `o`, which is determined by the numbers of departures from the finitely many in-neighbours of `o`
(each vertex sends particles along a fixed sequence of edges, `soCnt`); `so_local_stab` says that these numbers agree in the two
experiments for large `r`. Every particle of the finite experiment stops, at `o` or on `∂B(o, r)`, so `I_r = n - (returns)`;
a particle of the infinite experiment either returns or escapes, so `I = n - (returns)`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The arrivals at any `y`, counting the placement at `o` at time `0` (compare `so_arrivals`, where `y ≠ o`). -/
theorem fb_arrivals (ρ ρ' : G.RotorConfig (∅ : Set V)) (a : V → ℕ)
    (hρ' : ∀ v : V, ρ' ⟨v, by simp⟩ = (finRotate (G.deg v))^[a v] (ρ ⟨v, by simp⟩)) (o y : V)
    (F : Finset V) (hF : ∀ w, G.Adj w y → w ∈ F) (t : ℕ) :
    ∑ w ∈ F, G.soCnt ρ y w (a w + G.rotorOdometer ρ' o t w) + (if o = y then 1 else 0) =
      ∑ w ∈ F, G.soCnt ρ y w (a w) + G.rotorOdometer ρ' o t y +
        (if G.rotorWalk ρ' o t = y then 1 else 0) := by
  induction t with
  | zero =>
    have h0 : G.rotorWalk ρ' o 0 = o := rfl
    simp [rotorOdometer, h0]
  | succ t ih =>
    obtain ⟨x, hx⟩ : ∃ x, G.rotorWalk ρ' o t = x := ⟨_, rfl⟩
    have hstep := G.so_walk_succ ρ ρ' a hρ' o t x hx
    have hodo : ∀ w, G.rotorOdometer ρ' o (t + 1) w =
        G.rotorOdometer ρ' o t w + if x = w then 1 else 0 := by
      intro w
      unfold rotorOdometer
      rw [Nat.count_succ, hx]
    have hpt : ∀ w, G.soCnt ρ y w (a w + G.rotorOdometer ρ' o (t + 1) w) =
        G.soCnt ρ y w (a w + G.rotorOdometer ρ' o t w) +
          if (x = w ∧ G.rotorWalk ρ' o (t + 1) = y) then 1 else 0 := by
      intro w
      rw [hodo w]
      rcases eq_or_ne x w with rfl | hw
      · simp only [if_true, true_and]
        rw [← Nat.add_assoc, G.so_cnt_succ, ← hstep]
      · simp [hw]
    have hsum : ∑ w ∈ F, (if (x = w ∧ G.rotorWalk ρ' o (t + 1) = y) then 1 else 0) =
        if G.rotorWalk ρ' o (t + 1) = y then 1 else 0 := by
      by_cases hP : G.rotorWalk ρ' o (t + 1) = y
      · have hxF : x ∈ F := by
          apply hF
          rw [hstep] at hP
          exact ⟨_, hP⟩
        simp only [hP, and_true, if_true]
        rw [Finset.sum_ite_eq F x (fun _ => 1), if_pos hxF]
      · simp [hP]
    rw [hx] at ih
    rw [Finset.sum_congr rfl (fun w _ => hpt w), Finset.sum_add_distrib, hsum, hodo y]
    omega

open Classical in
/-- One particle: the arrivals at `o` along the first departures from the in-neighbours of `o` are the particle's
return to `o`, if any (at its stopping time). -/
theorem fb_particle (hc : G.IsStronglyConnected) (A : Set V) (o : V) (hoA : o ∈ A)
    (ρ ρ' : G.RotorConfig (∅ : Set V)) (a : V → ℕ)
    (hρ' : ∀ v : V, ρ' ⟨v, by simp⟩ = (finRotate (G.deg v))^[a v] (ρ ⟨v, by simp⟩))
    (F : Finset V) (hF : ∀ w, G.Adj w o → w ∈ F) :
    ∑ w ∈ F, G.soCnt ρ o w (a w + (G.soDep A ρ' o w).toNat) =
      ∑ w ∈ F, G.soCnt ρ o w (a w) +
        (if ∃ m : ℕ, G.stopTime A ρ' o = m ∧ G.rotorWalk ρ' o m = o then 1 else 0) := by
  obtain ⟨T, hTs, hT, -⟩ := G.so_exists_T hc A o hoA ρ' (↑(insert o F) : Set V) (Finset.finite_toSet _)
  have hD : ∀ w ∈ insert o F, (G.soDep A ρ' o w).toNat = G.rotorOdometer ρ' o T w := by
    intro w hw
    rw [G.so_dep_eq A ρ' o w T hTs (fun r h1 h2 h3 => hT r h1 h2 (by rw [h3]; exact hw)), ENat.toNat_coe]
  have harr := G.fb_arrivals ρ ρ' a hρ' o o F hF T
  have hD1 : G.rotorOdometer ρ' o T o = 1 := by
    have := hD o (by simp)
    rw [G.so_dep_self A o hoA ρ'] at this
    simpa using this.symm
  have hind : (∃ m : ℕ, G.stopTime A ρ' o = m ∧ G.rotorWalk ρ' o m = o) ↔ G.rotorWalk ρ' o T = o := by
    constructor
    · rintro ⟨m, hm, hXm⟩
      have hTm : T ≤ m := by rw [hm] at hTs; exact_mod_cast hTs
      by_cases hTe : T = m
      · rw [hTe]; exact hXm
      · exfalso
        have hr : T ≤ m - 1 := by omega
        have hlt : ((m - 1 : ℕ) : ℕ∞) < G.stopTime A ρ' o := by
          rw [hm]; exact_mod_cast (by omega : m - 1 < m)
        have hnot := hT (m - 1) hr hlt
        have hadj := G.adj_rotorWalk ρ' o (m - 1)
        rw [show m - 1 + 1 = m by omega, hXm] at hadj
        exact hnot (by simp [hF _ hadj])
    · intro h
      have hnlt : ¬ ((T : ℕ∞) < G.stopTime A ρ' o) := fun hlt => hT T le_rfl hlt (by rw [h]; simp)
      have hs : G.stopTime A ρ' o = T := le_antisymm (not_lt.1 hnlt) hTs
      exact ⟨T, hs, h⟩
  rw [Finset.sum_congr rfl (fun w hw => congrArg (fun m => G.soCnt ρ o w (a w + m))
    (hD w (Finset.mem_insert_of_mem hw)))]
  simp only [if_true] at harr
  by_cases h : G.rotorWalk ρ' o T = o
  · rw [if_pos (hind.2 h)]
    rw [if_pos h, hD1] at harr
    omega
  · rw [if_neg (mt hind.1 h)]
    rw [if_neg h, hD1] at harr
    omega

open Classical in
/-- The arrivals at `o` of the first `k` particles of an experiment: the particles that stop at `o`. -/
theorem fb_ret_sum (hc : G.IsStronglyConnected) (A : Set V) (o : V) (hoA : o ∈ A)
    (ρ : G.RotorConfig (∅ : Set V)) (F : Finset V) (hF : ∀ w, G.Adj w o → w ∈ F) (k : ℕ) :
    ∑ w ∈ F, G.soCnt ρ o w (G.expDepartures A o ρ k w).toNat =
      ((Finset.range k).filter fun j => ∃ m : ℕ, G.stopTime A (G.expRotors A o ρ j) o = m ∧
        G.rotorWalk (G.expRotors A o ρ j) o m = o).card := by
  induction k with
  | zero => simp [expDepartures, so_cnt_zero]
  | succ k ih =>
    simp only [G.so_toNat_succ hc A o hoA ρ k]
    rw [G.fb_particle hc A o hoA ρ (G.expRotors A o ρ k) (fun v => (G.expDepartures A o ρ k v).toNat)
      (G.so_expRotors hc A o hoA ρ k).2 F hF, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h <;> simp [h]

/-- Every particle of the finite experiment stops: a particle that does not stop stays in the finite ball `B(o, r)`, hence
visits some vertex infinitely often, hence returns to `o`. -/
theorem fb_stop_finite (hc : G.IsStronglyConnected) (o : V) (r : ℕ) (ρ' : G.RotorConfig (∅ : Set V)) :
    G.stopTime (G.finiteStopSet o r) ρ' o ≠ ⊤ := by
  intro hs
  have hno := (G.so_stopTime_eq_top_iff _ ρ' o).1 hs
  have hball : ∀ t, G.rotorWalk ρ' o t ∈ G.ballOut o r := by
    intro t
    induction t with
    | zero => exact G.rwRep_mem_ball_self o r
    | succ t ih =>
      by_contra hn
      exact hno (t + 1) (by omega) (Or.inr ⟨hn, _, ih, G.adj_rotorWalk ρ' o t⟩)
  have hfin : (Set.univ : Set ℕ).Finite := by
    have : (Set.univ : Set ℕ) = ⋃ v ∈ G.ballOut o r, {n | G.rotorWalk ρ' o n = v} := by
      ext n
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, true_iff]
      exact ⟨_, hball n, rfl⟩
    rw [this]
    exact (G.ballOut_finite o r).biUnion fun v _ =>
      G.so_visits_finite hc ρ' o (fun t ht h => hno t ht (Or.inl h)) v
  exact Set.infinite_univ hfin

open Classical in
/-- `l.rotor-finite-ball-limit`, library form. -/
theorem fb_main (hc : G.IsStronglyConnected) (hlf : G.IsLocallyFinite) (o : V) (ρ : G.RotorConfig (∅ : Set V))
    (n : ℕ) : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → G.expExits o ρ r n = G.expEscapes o ρ n := by
  obtain ⟨F, hF⟩ := G.so_inF hlf o
  obtain ⟨R, hR⟩ := G.so_local_stab hc hlf o ρ n (↑F : Set V) (Finset.finite_toSet F)
  refine ⟨R, fun r hr => ?_⟩
  have hoB : o ∈ ({o} : Set V) := rfl
  have hoA : o ∈ G.finiteStopSet o r := Set.mem_union_left _ rfl
  -- the infinite experiment
  have hB : ((Finset.range n).filter fun j => ∃ m : ℕ, G.stopTime {o} (G.expRotors {o} o ρ j) o = m ∧
        G.rotorWalk (G.expRotors {o} o ρ j) o m = o).card + G.expEscapes o ρ n = n := by
    have hcongr : (Finset.range n).filter (fun j => ∃ m : ℕ, G.stopTime {o} (G.expRotors {o} o ρ j) o = m ∧
        G.rotorWalk (G.expRotors {o} o ρ j) o m = o) =
        (Finset.range n).filter (fun j => ¬ G.stopTime {o} (G.expRotors {o} o ρ j) o = ⊤) := by
      apply Finset.filter_congr
      intro j _
      constructor
      · rintro ⟨m, hm, _⟩ h
        rw [hm] at h
        exact ENat.coe_ne_top _ h
      · intro h
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
        obtain ⟨_, h2, _⟩ := G.so_stopTime_spec {o} _ o m hm.symm
        exact ⟨m, hm.symm, h2⟩
    rw [hcongr, expEscapes, add_comm]
    have := Finset.card_filter_add_card_filter_not (s := Finset.range n)
      (fun j => G.stopTime {o} (G.expRotors {o} o ρ j) o = ⊤)
    simpa using this
  -- the finite experiment
  have hA : ((Finset.range n).filter fun j => ∃ m : ℕ, G.stopTime (G.finiteStopSet o r)
        (G.expRotors (G.finiteStopSet o r) o ρ j) o = m ∧
        G.rotorWalk (G.expRotors (G.finiteStopSet o r) o ρ j) o m = o).card + G.expExits o ρ r n = n := by
    have hcongr : (Finset.range n).filter (fun j => ∃ t : ℕ, G.stopTime (G.finiteStopSet o r)
        (G.expRotors (G.finiteStopSet o r) o ρ j) o = t ∧
        G.rotorWalk (G.expRotors (G.finiteStopSet o r) o ρ j) o t ∈ G.outerBoundary (G.ballOut o r)) =
        (Finset.range n).filter (fun j => ¬ ∃ m : ℕ, G.stopTime (G.finiteStopSet o r)
        (G.expRotors (G.finiteStopSet o r) o ρ j) o = m ∧
        G.rotorWalk (G.expRotors (G.finiteStopSet o r) o ρ j) o m = o) := by
      apply Finset.filter_congr
      intro j _
      constructor
      · rintro ⟨t, ht, hb⟩ ⟨m, hm, hXm⟩
        rw [ht] at hm
        have : t = m := by exact_mod_cast hm
        subst this
        rw [hXm] at hb
        exact hb.1 (G.rwRep_mem_ball_self o r)
      · intro h
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (G.fb_stop_finite hc o r (G.expRotors (G.finiteStopSet o r) o ρ j))
        obtain ⟨_, h2, _⟩ := G.so_stopTime_spec _ _ o m hm.symm
        rcases h2 with h2 | h2
        · exact absurd ⟨m, hm.symm, h2⟩ h
        · exact ⟨m, hm.symm, h2⟩
    rw [expExits, hcongr]
    exact Finset.card_filter_add_card_filter_not (s := Finset.range n) _ |>.trans (Finset.card_range n)
  have hret : ((Finset.range n).filter fun j => ∃ m : ℕ, G.stopTime (G.finiteStopSet o r)
        (G.expRotors (G.finiteStopSet o r) o ρ j) o = m ∧
        G.rotorWalk (G.expRotors (G.finiteStopSet o r) o ρ j) o m = o).card =
      ((Finset.range n).filter fun j => ∃ m : ℕ, G.stopTime {o} (G.expRotors {o} o ρ j) o = m ∧
        G.rotorWalk (G.expRotors {o} o ρ j) o m = o).card := by
    rw [← G.fb_ret_sum hc _ o hoA ρ F hF n, ← G.fb_ret_sum hc {o} o hoB ρ F hF n]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hR r hr w (Finset.mem_coe.2 hw)]
  omega

end LaplacianGrowth.Digraph
