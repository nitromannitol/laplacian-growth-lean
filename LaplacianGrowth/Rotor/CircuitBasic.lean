import LaplacianGrowth.Rotor.Circuit

/-!
# Circuit times and restarting the walk at the end of a circuit

`chapter-rotor-basic.tex`, lines 831-853 and 881-882: "Consider the walk from the start of a circuit, which is again a rotor
walk from `o`." At `T(n)` the walk is at `o` after exactly `n deg(o)` departures from `o`, so the `(n+1)`st circuit of the
walk from `o` is the first circuit of the walk restarted at time `T(n)`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- If `p` holds at least `k + 1` times before `t`, then the `k`th point of `p` (counting from `0`) is a point of `p`
at which `p` has been counted exactly `k` times before it. -/
theorem circBasic_nth_spec (p : ℕ → Prop) [DecidablePred p] (k t : ℕ) (hk : k < Nat.count p t) :
    p (Nat.nth p k) ∧ Nat.count p (Nat.nth p k) = k := by
  by_cases hf : (setOf p).Finite
  · have hlt : k < hf.toFinset.card := lt_of_lt_of_le hk (Nat.count_le_card hf t)
    exact ⟨Nat.nth_mem_of_lt_card hf hlt, Nat.count_nth_of_lt_card_finite hf hlt⟩
  · exact ⟨Nat.nth_mem_of_infinite hf k, Nat.count_nth_of_infinite hf k⟩

theorem circBasic_add_lt_iff (t k : ℕ) (A : ℕ∞) :
    ((t + k : ℕ) : ℕ∞) < (t : ℕ∞) + A ↔ (k : ℕ∞) < A := by
  rw [ENat.coe_add, ENat.add_lt_add_iff_left (ENat.coe_ne_top t)]

theorem circBasic_add_le_iff (t k : ℕ) (A : ℕ∞) :
    ((t + k : ℕ) : ℕ∞) ≤ (t : ℕ∞) + A ↔ (k : ℕ∞) ≤ A := by
  rw [ENat.coe_add, ENat.add_le_add_iff_left (ENat.coe_ne_top t)]

/-- If `s` ends `n` circuits and no earlier time does, then `T(n) = s`. -/
theorem circBasic_circuitTime_eq_of_min (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n s : ℕ)
    (hs : G.IsCircuitEnd ρ o n s) (hmin : ∀ s' < s, ¬ G.IsCircuitEnd ρ o n s') :
    G.circuitTime ρ o n = s := by
  classical
  have hex : ∃ t, G.IsCircuitEnd ρ o n t := ⟨s, hs⟩
  have hfind : Nat.find hex = s :=
    le_antisymm (Nat.find_min' hex hs) (not_lt.mp fun hlt => hmin _ hlt (Nat.find_spec hex))
  unfold circuitTime
  rw [dif_pos hex, hfind]

theorem rotorAt_add (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t k : ℕ) :
    G.rotorAt ρ o (t + k) = G.rotorAt (G.rotorAt ρ o t) (G.rotorWalk ρ o t) k := by
  show (G.walkStep^[t + k] (ρ, o)).1 = (G.walkStep^[k] (G.walkStep^[t] (ρ, o))).1
  rw [Nat.add_comm t k, Function.iterate_add_apply]

theorem rotorOdometer_add (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t k : ℕ) (x : V) :
    G.rotorOdometer ρ o (t + k) x =
      G.rotorOdometer ρ o t x + G.rotorOdometer (G.rotorAt ρ o t) (G.rotorWalk ρ o t) k x := by
  unfold rotorOdometer
  rw [Nat.count_add]
  congr 1
  congr 1
  funext j
  show (G.rotorWalk ρ o (t + j) = x) = (G.rotorWalk (G.rotorAt ρ o t) (G.rotorWalk ρ o t) j = x)
  rw [G.rotorWalk_add ρ o t j]
  rfl

/-- The walk restarted at a time `t` where it is at `o` is the rotor walk from `o` with the configuration at `t`. -/
theorem circBasic_walk_shift (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) (hX : G.rotorWalk ρ o t = o)
    (k : ℕ) : G.rotorWalk ρ o (t + k) = G.rotorWalk (G.rotorAt ρ o t) o k := by
  rw [G.rotorWalk_add ρ o t k, hX]
  rfl

/-- Times `t + k` that end `n + 1` circuits of the walk from `o` are exactly the `k` that end one circuit of the walk
restarted at `t`, when `t` is the end of `n` circuits (`X_t = o`, `u_t(o) = n deg(o)`). -/
theorem circBasic_end_succ_iff (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n t : ℕ)
    (hX : G.rotorWalk ρ o t = o) (hu : G.rotorOdometer ρ o t o = n * G.deg o) (k : ℕ) :
    G.IsCircuitEnd ρ o (n + 1) (t + k) ↔ G.IsCircuitEnd (G.rotorAt ρ o t) o 1 k := by
  have hod : G.rotorOdometer ρ o (t + k) o = n * G.deg o + G.rotorOdometer (G.rotorAt ρ o t) o k o := by
    rw [G.rotorOdometer_add ρ o t k o, hX, hu]
  unfold IsCircuitEnd
  rw [G.circBasic_walk_shift ρ o t hX k, hod]
  simp only [add_mul, one_mul, Nat.add_le_add_iff_left]

theorem circuitTime_zero (ρ : G.RotorConfig (∅ : Set V)) (o : V) : G.circuitTime ρ o 0 = 0 := by
  have hz : G.IsCircuitEnd ρ o 0 0 := by
    unfold IsCircuitEnd
    exact ⟨rfl, by simp⟩
  exact (G.circBasic_circuitTime_eq_of_min ρ o 0 0 hz (fun s' hs' => absurd hs' (Nat.not_lt_zero s'))).trans
    Nat.cast_zero

theorem circuitTime_le_of_isCircuitEnd (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n t : ℕ)
    (h : G.IsCircuitEnd ρ o n t) : G.circuitTime ρ o n ≤ t := by
  classical
  have hex : ∃ s, G.IsCircuitEnd ρ o n s := ⟨t, h⟩
  unfold circuitTime
  rw [dif_pos hex]
  exact_mod_cast Nat.find_min' hex h

theorem isCircuitEnd_of_circuitTime_eq (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n t : ℕ)
    (h : G.circuitTime ρ o n = t) : G.IsCircuitEnd ρ o n t ∧ ∀ t' < t, ¬ G.IsCircuitEnd ρ o n t' := by
  classical
  unfold circuitTime at h
  split_ifs at h with hex
  · have h' : Nat.find hex = t := by exact_mod_cast h
    subst h'
    exact ⟨Nat.find_spec hex, fun t' ht' => Nat.find_min hex ht'⟩
  · simp at h

theorem circuitTime_mono (ρ : G.RotorConfig (∅ : Set V)) (o : V) : Monotone (G.circuitTime ρ o) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  by_cases htop : G.circuitTime ρ o (n + 1) = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← ht]
    have hend : G.IsCircuitEnd ρ o (n + 1) t :=
      (G.isCircuitEnd_of_circuitTime_eq ρ o (n + 1) t ht.symm).1
    have hend' : G.rotorWalk ρ o t = o ∧ n * G.deg o ≤ G.rotorOdometer ρ o t o :=
      ⟨hend.1, le_trans (Nat.mul_le_mul_right _ (Nat.le_succ n)) hend.2⟩
    exact G.circuitTime_le_of_isCircuitEnd ρ o n t hend'

/-- At `T(n)` the walk has departed `o` exactly `n deg(o)` times (a later first time would follow an earlier departure
from `o` with exactly `n deg(o)` departures before it). -/
theorem rotorOdometer_circuitTime (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n t : ℕ) (h : G.circuitTime ρ o n = t) :
    G.rotorOdometer ρ o t o = n * G.deg o := by
  have hfirst := G.isCircuitEnd_of_circuitTime_eq ρ o n t h
  refine le_antisymm ?_ hfirst.1.2
  by_contra hlt
  have hk : n * G.deg o < G.rotorOdometer ρ o t o := not_le.mp hlt
  have hk' : n * G.deg o < Nat.count (fun r => G.rotorWalk ρ o r = o) t := hk
  obtain ⟨hp, hcnt⟩ := circBasic_nth_spec (fun r => G.rotorWalk ρ o r = o) (n * G.deg o) t hk'
  have hlt' : Nat.nth (fun r => G.rotorWalk ρ o r = o) (n * G.deg o) < t := Nat.nth_lt_of_lt_count hk'
  have hend : G.IsCircuitEnd ρ o n (Nat.nth (fun r => G.rotorWalk ρ o r = o) (n * G.deg o)) := by
    unfold IsCircuitEnd rotorOdometer
    exact ⟨hp, hcnt.ge⟩
  exact hfirst.2 _ hlt' hend

/-- No time `s < T(n)` ends `n + 1` circuits: the odometer at `s` is at most `n deg(o) < (n+1) deg(o)`. -/
theorem circBasic_not_end_succ_lt (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o) (n t : ℕ)
    (h : G.circuitTime ρ o n = t) (s : ℕ) (hs : s < t) : ¬ G.IsCircuitEnd ρ o (n + 1) s := by
  intro hend
  have h1 : (n + 1) * G.deg o ≤ G.rotorOdometer ρ o s o := hend.2
  have h2 : G.rotorOdometer ρ o s o ≤ G.rotorOdometer ρ o t o :=
    Nat.count_monotone (fun r => G.rotorWalk ρ o r = o) hs.le
  rw [G.rotorOdometer_circuitTime ρ o n t h] at h2
  rw [add_mul, one_mul] at h1
  omega

/-- The walk restarted at `T(n)` is a rotor walk from `o`: `T(n+1) = T(n) + T'(1)`. -/
theorem circuitTime_succ (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o) (n t : ℕ)
    (h : G.circuitTime ρ o n = t) : G.circuitTime ρ o (n + 1) = t + G.circuitTime (G.rotorAt ρ o t) o 1 := by
  classical
  have hfirst := G.isCircuitEnd_of_circuitTime_eq ρ o n t h
  have hX : G.rotorWalk ρ o t = o := hfirst.1.1
  have hu : G.rotorOdometer ρ o t o = n * G.deg o := G.rotorOdometer_circuitTime ρ o n t h
  by_cases hex : ∃ k, G.IsCircuitEnd (G.rotorAt ρ o t) o 1 k
  · have hT1 : G.circuitTime (G.rotorAt ρ o t) o 1 = (Nat.find hex : ℕ∞) := by
      unfold circuitTime
      rw [dif_pos hex]
    rw [hT1]
    have hmin : G.circuitTime ρ o (n + 1) = ((t + Nat.find hex : ℕ) : ℕ∞) := by
      refine G.circBasic_circuitTime_eq_of_min ρ o (n + 1) (t + Nat.find hex) ?_ ?_
      · exact (G.circBasic_end_succ_iff ρ o n t hX hu _).2 (Nat.find_spec hex)
      · intro s hs hend
        by_cases hst : t ≤ s
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
          have hk : k < Nat.find hex := by omega
          exact Nat.find_min hex hk ((G.circBasic_end_succ_iff ρ o n t hX hu k).1 hend)
        · exact G.circBasic_not_end_succ_lt ρ o hdeg n t h s (not_le.mp hst) hend
    rw [hmin, ENat.coe_add]
  · have hT1 : G.circuitTime (G.rotorAt ρ o t) o 1 = ⊤ := by
      unfold circuitTime
      rw [dif_neg hex]
    have hnone : ¬ ∃ s, G.IsCircuitEnd ρ o (n + 1) s := by
      rintro ⟨s, hs⟩
      by_cases hst : t ≤ s
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
        exact hex ⟨k, (G.circBasic_end_succ_iff ρ o n t hX hu k).1 hs⟩
      · exact G.circBasic_not_end_succ_lt ρ o hdeg n t h s (not_le.mp hst) hs
    rw [hT1, add_top]
    unfold circuitTime
    rw [dif_neg hnone]

theorem circuitDepartures_succ (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o) (n t : ℕ)
    (h : G.circuitTime ρ o n = t) (x : V) :
    G.circuitDepartures ρ o (n + 1) x = G.circuitDepartures (G.rotorAt ρ o t) o 1 x := by
  have hT := G.circuitTime_succ ρ o hdeg n t h
  have hX : G.rotorWalk ρ o t = o := (G.isCircuitEnd_of_circuitTime_eq ρ o n t h).1.1
  have hset : {r : ℕ | G.circuitTime ρ o n ≤ (r : ℕ∞) ∧ (r : ℕ∞) < G.circuitTime ρ o (n + 1) ∧
        G.rotorWalk ρ o r = x}
      = (fun k : ℕ => t + k) '' {k : ℕ | G.circuitTime (G.rotorAt ρ o t) o 0 ≤ (k : ℕ∞) ∧
        (k : ℕ∞) < G.circuitTime (G.rotorAt ρ o t) o 1 ∧ G.rotorWalk (G.rotorAt ρ o t) o k = x} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [h] at h1
      rw [hT] at h2
      have ht : t ≤ r := by exact_mod_cast h1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      refine ⟨k, ⟨?_, ?_, ?_⟩, rfl⟩
      · rw [circuitTime_zero]
        exact zero_le
      · exact (circBasic_add_lt_iff t k _).1 h2
      · exact (G.circBasic_walk_shift ρ o t hX k).symm.trans h3
    · rintro ⟨k, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [h]
        exact_mod_cast Nat.le_add_right t k
      · rw [hT]
        exact (circBasic_add_lt_iff t k _).2 h2
      · exact (G.circBasic_walk_shift ρ o t hX k).trans h3
  unfold circuitDepartures
  exact (congrArg Set.encard hset).trans ((add_right_injective t).encard_image _)

theorem circuitRange_succ (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o) (n t : ℕ)
    (h : G.circuitTime ρ o n = t) : G.circuitRange ρ o (n + 1) = G.circuitRange (G.rotorAt ρ o t) o 1 := by
  have hT := G.circuitTime_succ ρ o hdeg n t h
  have hX : G.rotorWalk ρ o t = o := (G.isCircuitEnd_of_circuitTime_eq ρ o n t h).1.1
  ext x
  show (∃ r : ℕ, G.circuitTime ρ o n ≤ (r : ℕ∞) ∧ (r : ℕ∞) ≤ G.circuitTime ρ o (n + 1) ∧ G.rotorWalk ρ o r = x) ↔
    ∃ k : ℕ, G.circuitTime (G.rotorAt ρ o t) o 0 ≤ (k : ℕ∞) ∧ (k : ℕ∞) ≤ G.circuitTime (G.rotorAt ρ o t) o 1 ∧
      G.rotorWalk (G.rotorAt ρ o t) o k = x
  rw [hT]
  constructor
  · rintro ⟨r, h1, h2, h3⟩
    rw [h] at h1
    have ht : t ≤ r := by exact_mod_cast h1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    refine ⟨k, ?_, ?_, ?_⟩
    · rw [circuitTime_zero]
      exact zero_le
    · exact (circBasic_add_le_iff t k _).1 h2
    · exact (G.circBasic_walk_shift ρ o t hX k).symm.trans h3
  · rintro ⟨k, h1, h2, h3⟩
    refine ⟨t + k, ?_, ?_, ?_⟩
    · rw [h]
      exact_mod_cast Nat.le_add_right t k
    · exact (circBasic_add_le_iff t k _).2 h2
    · exact (G.circBasic_walk_shift ρ o t hX k).trans h3

end LaplacianGrowth.Digraph
