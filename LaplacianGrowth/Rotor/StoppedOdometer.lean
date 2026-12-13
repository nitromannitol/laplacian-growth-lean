import LaplacianGrowth.Rotor.Experiments
import LaplacianGrowth.Rotor.StartIndependentTools

/-!
# The finite experiment departs no more than the infinite one, and agrees with it locally

`chapter-rotor-basic.tex` at `65beea4`, lines 1722-1785 (`l.rotor-stopped-odometer`, `l.rotor-local-stabilization`).

Plan. Write `a_k(v)` for the departures from `v` by the first `k` particles of an experiment. (1) The rotors before particle `k`
are `finRotate^[a_k v] (ρ v)`: "rotors are never reset", also for the limiting rotors of a particle that never stops. (2) Hence
the `j`th departure from `w` goes to `τ_w(j) = head w (finRotate^[j+1] (ρ w))`, the same sequence in every experiment, and the
arrivals at `y` are `∑_w #{j < c_w : τ_w(j) = y}` where `c_w` is the number of departures from `w` so far. (3) For `y ≠ o` the
infinite experiment departs from `y` as often as it arrives (book: "every particle that enters `x ≠ o` also leaves it"); the
finite experiment has at least as many arrivals as departures. (4) The first departure of the finite experiment that exceeds
the infinite count would, at `x ≠ o`, be preceded by more arrivals than the infinite experiment has.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-! ### The stopping time -/

theorem so_stopTime_eq_top_iff (A : Set V) (ρ : G.RotorConfig (∅ : Set V)) (o : V) :
    G.stopTime A ρ o = ⊤ ↔ ∀ t, 1 ≤ t → G.rotorWalk ρ o t ∉ A := by
  classical
  unfold stopTime
  by_cases h : ∃ t, 1 ≤ t ∧ G.rotorWalk ρ o t ∈ A
  · rw [dif_pos h]
    obtain ⟨t, h1, h2⟩ := h
    constructor
    · intro h'
      exact absurd h' (ENat.coe_ne_top _)
    · intro h'
      exact absurd h2 (h' t h1)
  · rw [dif_neg h]
    refine ⟨fun _ t ht hA => h ⟨t, ht, hA⟩, fun _ => rfl⟩

theorem so_stopTime_spec (A : Set V) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (m : ℕ)
    (h : G.stopTime A ρ o = m) :
    1 ≤ m ∧ G.rotorWalk ρ o m ∈ A ∧ ∀ s, 1 ≤ s → s < m → G.rotorWalk ρ o s ∉ A := by
  classical
  unfold stopTime at h
  by_cases hex : ∃ t, 1 ≤ t ∧ G.rotorWalk ρ o t ∈ A
  · rw [dif_pos hex] at h
    have hm : Nat.find hex = m := by exact_mod_cast h
    subst hm
    exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun s hs1 hs2 hA => Nat.find_min hex hs2 ⟨hs1, hA⟩⟩
  · rw [dif_neg hex] at h
    exact absurd h (by simp)

theorem so_lt_stopTime (A : Set V) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (T : ℕ)
    (h : ∀ t, 1 ≤ t → t ≤ T → G.rotorWalk ρ o t ∉ A) : (T : ℕ∞) < G.stopTime A ρ o := by
  by_cases ht : G.stopTime A ρ o = ⊤
  · rw [ht]; exact ENat.coe_lt_top T
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 ht
    obtain ⟨h1, h2, _⟩ := G.so_stopTime_spec A ρ o m hm.symm
    rw [← hm]
    have : T < m := by
      by_contra hle
      exact h m h1 (not_lt.1 hle) h2
    exact_mod_cast this

theorem so_stopTime_le (A : Set V) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) (h1 : 1 ≤ t)
    (hA : G.rotorWalk ρ o t ∈ A) : G.stopTime A ρ o ≤ t := by
  classical
  have hex : ∃ t, 1 ≤ t ∧ G.rotorWalk ρ o t ∈ A := ⟨t, h1, hA⟩
  unfold stopTime
  rw [dif_pos hex]
  exact_mod_cast Nat.find_min' hex ⟨h1, hA⟩

/-! ### Finitely many visits of a walk that does not return -/

theorem so_visits_finite (hc : G.IsStronglyConnected) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (h : ∀ t, 1 ≤ t → G.rotorWalk ρ o t ≠ o) (v : V) : {n | G.rotorWalk ρ o n = v}.Finite := by
  by_contra hinf
  have hrec : G.IsRecurrentWalk ρ o := ⟨v, hinf⟩
  have := G.infinite_visits_of_isRecurrentWalk hc ρ o hrec o
  obtain ⟨n, hn, hn1⟩ := this.exists_gt 0
  exact h n hn1 hn

/-- Choosing a time `T ≤` the stopping time after which the particle no longer visits the finite set `S`. -/
theorem so_exists_T (hc : G.IsStronglyConnected) (A : Set V) (o : V) (hoA : o ∈ A)
    (ρ : G.RotorConfig (∅ : Set V)) (S : Set V) (hS : S.Finite) :
    ∃ T : ℕ, (T : ℕ∞) ≤ G.stopTime A ρ o ∧
      (∀ r, T ≤ r → (r : ℕ∞) < G.stopTime A ρ o → G.rotorWalk ρ o r ∉ S) ∧
      (G.rotorWalk ρ o T ∈ S → G.rotorWalk ρ o T ∈ A) := by
  by_cases hs : G.stopTime A ρ o = ⊤
  · have hno := (G.so_stopTime_eq_top_iff A ρ o).1 hs
    have hfin : {n | G.rotorWalk ρ o n ∈ S}.Finite := by
      have : {n | G.rotorWalk ρ o n ∈ S} = ⋃ v ∈ S, {n | G.rotorWalk ρ o n = v} := by
        ext n; simp
      rw [this]
      exact hS.biUnion fun v _ => G.so_visits_finite hc ρ o (fun t ht h => hno t ht (by rw [h]; exact hoA)) v
    obtain ⟨b, hb⟩ := hfin.bddAbove
    refine ⟨b + 1, by rw [hs]; exact le_top, fun r hr _ hmem => ?_, fun hmem => ?_⟩
    · have := hb hmem
      omega
    · have := hb hmem
      omega
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hs
    obtain ⟨_, h2, _⟩ := G.so_stopTime_spec A ρ o m hm.symm
    refine ⟨m, by rw [← hm], fun r hr hlt _ => ?_, fun _ => h2⟩
    rw [← hm] at hlt
    have : r < m := by exact_mod_cast hlt
    omega

/-! ### Departures of one particle and the rotors of the experiment -/

/-- The departures of one particle from `v`: the times before its stopping time at which it is at `v`. -/
noncomputable def soDep (A : Set V) (ρ : G.RotorConfig (∅ : Set V)) (o v : V) : ℕ∞ :=
  {t : ℕ | (t : ℕ∞) < G.stopTime A ρ o ∧ G.rotorWalk ρ o t = v}.encard

theorem so_expDepartures_succ (A : Set V) (o : V) (ρ : G.RotorConfig (∅ : Set V)) (k : ℕ) (x : V) :
    G.expDepartures A o ρ (k + 1) x =
      G.expDepartures A o ρ k x + G.soDep A (G.expRotors A o ρ k) o x := by
  unfold expDepartures soDep
  rw [Finset.sum_range_succ]

theorem so_dep_eq (A : Set V) (ρ : G.RotorConfig (∅ : Set V)) (o v : V) (t : ℕ)
    (hts : (t : ℕ∞) ≤ G.stopTime A ρ o)
    (hno : ∀ r, t ≤ r → (r : ℕ∞) < G.stopTime A ρ o → G.rotorWalk ρ o r ≠ v) :
    G.soDep A ρ o v = (G.rotorOdometer ρ o t v : ℕ∞) := by
  have hset : {r : ℕ | (r : ℕ∞) < G.stopTime A ρ o ∧ G.rotorWalk ρ o r = v} =
      ↑((Finset.range t).filter (fun r => G.rotorWalk ρ o r = v)) := by
    ext r
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
    constructor
    · rintro ⟨hr, hX⟩
      refine ⟨?_, hX⟩
      by_contra hlt
      exact hno r (not_lt.1 hlt) hr hX
    · rintro ⟨hr, hX⟩
      refine ⟨lt_of_lt_of_le ?_ hts, hX⟩
      exact_mod_cast hr
  unfold soDep rotorOdometer
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Nat.count_eq_card_filter_range]

theorem so_count_const (ρ : G.RotorConfig (∅ : Set V)) (o v : V) (T t : ℕ) (hTt : T ≤ t)
    (hno : ∀ r, T ≤ r → r < t → G.rotorWalk ρ o r ≠ v) :
    G.rotorOdometer ρ o t v = G.rotorOdometer ρ o T v := by
  induction t, hTt using Nat.le_induction with
  | base => rfl
  | succ t hTt ih =>
    unfold rotorOdometer at ih ⊢
    rw [Nat.count_succ, ih (fun r h1 h2 => hno r h1 (by omega))]
    simp [hno t hTt (by omega)]

theorem so_rotorAt (ρ : G.RotorConfig (∅ : Set V)) (o v : V) (t : ℕ) :
    G.rotorAt ρ o t ⟨v, by simp⟩ =
      (finRotate (G.deg v))^[G.rotorOdometer ρ o t v] (ρ ⟨v, by simp⟩) :=
  G.rotor_formula ρ o t v (by simp)

/-- The rotor that the next particle receives is the rotor of the particle advanced once per departure. -/
theorem so_nextRotors (hc : G.IsStronglyConnected) (A : Set V) (o : V) (hoA : o ∈ A)
    (ρ : G.RotorConfig (∅ : Set V)) (v : V) :
    G.soDep A ρ o v ≠ ⊤ ∧ G.nextRotors A ρ o ⟨v, by simp⟩ =
      (finRotate (G.deg v))^[(G.soDep A ρ o v).toNat] (ρ ⟨v, by simp⟩) := by
  classical
  have hv : v ∉ (∅ : Set V) := by simp
  obtain ⟨T, hTs, hT, -⟩ := G.so_exists_T hc A o hoA ρ {v} (Set.finite_singleton v)
  have hno : ∀ r, T ≤ r → (r : ℕ∞) < G.stopTime A ρ o → G.rotorWalk ρ o r ≠ v :=
    fun r h1 h2 h3 => hT r h1 h2 (by simp [h3])
  have hdep := G.so_dep_eq A ρ o v T hTs hno
  rw [hdep, ENat.toNat_coe]
  refine ⟨ENat.coe_ne_top _, ?_⟩
  unfold nextRotors
  by_cases hs : G.stopTime A ρ o = ⊤
  · rw [if_pos hs]
    have hno' : ∀ t, T ≤ t → G.rotorAt ρ o t ⟨v, hv⟩ = G.rotorAt ρ o T ⟨v, hv⟩ := by
      intro t ht
      rw [G.so_rotorAt, G.so_rotorAt, G.so_count_const ρ o v T t ht
        (fun r h1 _ => hno r h1 (by rw [hs]; exact ENat.coe_lt_top r))]
    have hex : ∃ T', ∀ t, T' ≤ t → G.rotorAt ρ o t ⟨v, hv⟩ = G.rotorAt ρ o T' ⟨v, hv⟩ := ⟨T, hno'⟩
    simp only [limitRotor]
    rw [dif_pos hex]
    have hle : Nat.find hex ≤ T := Nat.find_min' hex hno'
    rw [← (Nat.find_spec hex) T hle, G.so_rotorAt]
  · rw [if_neg hs]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hs
    rw [← hm, ENat.toNat_coe]
    have hTm : T ≤ m := by rw [← hm] at hTs; exact_mod_cast hTs
    show G.rotorAt ρ o m ⟨v, hv⟩ = _
    rw [G.so_rotorAt, G.so_count_const ρ o v T m hTm
      (fun r h1 h2 => hno r h1 (by rw [← hm]; exact_mod_cast h2))]

/-- Rotors are never reset: before particle `k` the rotor at `v` has been advanced once per departure from `v`, and every
count is finite. -/
theorem so_expRotors (hc : G.IsStronglyConnected) (A : Set V) (o : V) (hoA : o ∈ A)
    (ρ : G.RotorConfig (∅ : Set V)) (k : ℕ) :
    (∀ v, G.expDepartures A o ρ k v ≠ ⊤) ∧
      ∀ v : V, G.expRotors A o ρ k ⟨v, by simp⟩ =
        (finRotate (G.deg v))^[(G.expDepartures A o ρ k v).toNat] (ρ ⟨v, by simp⟩) := by
  induction k with
  | zero =>
    refine ⟨fun v => ?_, fun v => ?_⟩ <;> simp [expDepartures, expRotors]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have P := fun v => G.so_nextRotors hc A o hoA (G.expRotors A o ρ k) v
    refine ⟨fun v => ?_, fun v => ?_⟩
    · obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (ih1 v)
      obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (P v).1
      rw [G.so_expDepartures_succ, ← ha, ← hb, ← Nat.cast_add]
      exact ENat.coe_ne_top _
    · obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (ih1 v)
      obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (P v).1
      show G.nextRotors A (G.expRotors A o ρ k) o ⟨v, by simp⟩ = _
      rw [(P v).2, ih2 v, G.so_expDepartures_succ, ← ha, ← hb, ← Nat.cast_add]
      simp only [ENat.toNat_coe]
      rw [Nat.add_comm a b, Function.iterate_add_apply]

/-! ### Every vertex sends particles along the same sequence of edges -/

/-- The head of the `j`th departure (counting from `0`) from `w`, when the initial rotors are `ρ`. -/
def soTau (ρ : G.RotorConfig (∅ : Set V)) (w : V) (j : ℕ) : V :=
  G.head w ((finRotate (G.deg w))^[j + 1] (ρ ⟨w, by simp⟩))

/-- The number of the first `m` departures from `w` that go to `y`. -/
def soCnt (ρ : G.RotorConfig (∅ : Set V)) (y w : V) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun j => G.soTau ρ w j = y).card

theorem so_cnt_succ (ρ : G.RotorConfig (∅ : Set V)) (y w : V) (m : ℕ) :
    G.soCnt ρ y w (m + 1) = G.soCnt ρ y w m + if G.soTau ρ w m = y then 1 else 0 := by
  unfold soCnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h <;> simp [h]

theorem so_cnt_mono (ρ : G.RotorConfig (∅ : Set V)) (y w : V) {m m' : ℕ} (h : m ≤ m') :
    G.soCnt ρ y w m ≤ G.soCnt ρ y w m' :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem so_cnt_zero (ρ : G.RotorConfig (∅ : Set V)) (y w : V) : G.soCnt ρ y w 0 = 0 := by
  simp [soCnt]

/-- The walk with rotors `ρ' = advance^{a} ρ` moves from `x` to the head of the `(a x + u_t(x))`th departure of `ρ`. -/
theorem so_walk_succ (ρ ρ' : G.RotorConfig (∅ : Set V)) (a : V → ℕ)
    (hρ' : ∀ v : V, ρ' ⟨v, by simp⟩ = (finRotate (G.deg v))^[a v] (ρ ⟨v, by simp⟩)) (o : V) (t : ℕ) (x : V)
    (hx : G.rotorWalk ρ' o t = x) :
    G.rotorWalk ρ' o (t + 1) = G.soTau ρ x (a x + G.rotorOdometer ρ' o t x) := by
  have h := G.rotorWalk_succ_of_eq ρ' o x t hx
  rw [h]
  unfold soTau
  have hc : ((Finset.range (t + 1)).filter (fun r => G.rotorWalk ρ' o r = x)).card =
      G.rotorOdometer ρ' o t x + 1 := by
    rw [← Nat.count_eq_card_filter_range]
    unfold rotorOdometer
    rw [Nat.count_succ_eq_succ_count_iff.2 hx]
  have hρx := hρ' x
  have e : G.rotorOdometer ρ' o t x + 1 + a x = a x + G.rotorOdometer ρ' o t x + 1 := by omega
  rw [hc, hρx, ← Function.iterate_add_apply, e]

/-- The arrivals at `y ≠ o`: the departures of the walk to `y` are counted by the sequences of edges. -/
theorem so_arrivals (ρ ρ' : G.RotorConfig (∅ : Set V)) (a : V → ℕ)
    (hρ' : ∀ v : V, ρ' ⟨v, by simp⟩ = (finRotate (G.deg v))^[a v] (ρ ⟨v, by simp⟩)) (o y : V) (hy : y ≠ o)
    (F : Finset V) (hF : ∀ w, G.Adj w y → w ∈ F) (t : ℕ) :
    ∑ w ∈ F, G.soCnt ρ y w (a w + G.rotorOdometer ρ' o t w) =
      ∑ w ∈ F, G.soCnt ρ y w (a w) + G.rotorOdometer ρ' o t y +
        (if G.rotorWalk ρ' o t = y then 1 else 0) := by
  induction t with
  | zero =>
    have h0 : G.rotorWalk ρ' o 0 = o := rfl
    simp [rotorOdometer, h0, hy.symm]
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
    rw [Finset.sum_congr rfl (fun w _ => hpt w), Finset.sum_add_distrib, ih, hsum, hodo y, hx]
    ring

/-! ### Arrivals and departures of the experiments -/

theorem so_toNat_succ (hc : G.IsStronglyConnected) (A : Set V) (o : V) (hoA : o ∈ A)
    (ρ : G.RotorConfig (∅ : Set V)) (k : ℕ) (w : V) :
    (G.expDepartures A o ρ (k + 1) w).toNat =
      (G.expDepartures A o ρ k w).toNat + (G.soDep A (G.expRotors A o ρ k) o w).toNat := by
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 ((G.so_expRotors hc A o hoA ρ k).1 w)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (G.so_nextRotors hc A o hoA (G.expRotors A o ρ k) w).1
  rw [G.so_expDepartures_succ, ← ha, ← hb, ← Nat.cast_add]
  simp only [ENat.toNat_coe]

/-- The departures of one particle from `w` are the odometer at a time `T` not after the stopping time. -/
theorem so_dep_exists (hc : G.IsStronglyConnected) (A : Set V) (o : V) (hoA : o ∈ A)
    (ρ : G.RotorConfig (∅ : Set V)) (w : V) :
    ∃ T : ℕ, (T : ℕ∞) ≤ G.stopTime A ρ o ∧ (G.soDep A ρ o w).toNat = G.rotorOdometer ρ o T w := by
  obtain ⟨T, hTs, hT, -⟩ := G.so_exists_T hc A o hoA ρ {w} (Set.finite_singleton w)
  refine ⟨T, hTs, ?_⟩
  rw [G.so_dep_eq A ρ o w T hTs (fun r h1 h2 h3 => hT r h1 h2 (by simp [h3])), ENat.toNat_coe]

/-- One particle: the arrivals at `y ≠ o` are the departures from `y`, plus at most one (the arrival at the stopping point,
which is in `A`). -/
theorem so_particle (hc : G.IsStronglyConnected) (A : Set V) (o : V) (hoA : o ∈ A)
    (ρ ρ' : G.RotorConfig (∅ : Set V)) (a : V → ℕ)
    (hρ' : ∀ v : V, ρ' ⟨v, by simp⟩ = (finRotate (G.deg v))^[a v] (ρ ⟨v, by simp⟩)) (y : V) (hy : y ≠ o)
    (F : Finset V) (hF : ∀ w, G.Adj w y → w ∈ F) :
    ∃ δ : ℕ, (δ ≠ 0 → y ∈ A) ∧
      ∑ w ∈ F, G.soCnt ρ y w (a w + (G.soDep A ρ' o w).toNat) =
        ∑ w ∈ F, G.soCnt ρ y w (a w) + (G.soDep A ρ' o y).toNat + δ := by
  obtain ⟨T, hTs, hT, hTA⟩ := G.so_exists_T hc A o hoA ρ' (↑(insert y F) : Set V) (Finset.finite_toSet _)
  have hD : ∀ w ∈ insert y F, (G.soDep A ρ' o w).toNat = G.rotorOdometer ρ' o T w := by
    intro w hw
    rw [G.so_dep_eq A ρ' o w T hTs (fun r h1 h2 h3 => hT r h1 h2 (by rw [h3]; exact hw)), ENat.toNat_coe]
  have harr := G.so_arrivals ρ ρ' a hρ' o y hy F hF T
  refine ⟨if G.rotorWalk ρ' o T = y then 1 else 0, ?_, ?_⟩
  · intro h
    by_cases h' : G.rotorWalk ρ' o T = y
    · rw [← h']
      exact hTA (by rw [h']; simp)
    · simp [h'] at h
  · rw [hD y (by simp),
      Finset.sum_congr rfl (fun w hw => congrArg (fun m => G.soCnt ρ y w (a w + m))
        (hD w (Finset.mem_insert_of_mem hw))), harr]

theorem so_dep_self (A : Set V) (o : V) (hoA : o ∈ A) (ρ : G.RotorConfig (∅ : Set V)) :
    G.soDep A ρ o o = 1 := by
  have hset : {t : ℕ | (t : ℕ∞) < G.stopTime A ρ o ∧ G.rotorWalk ρ o t = o} = {0} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra ht
      have := G.so_stopTime_le A ρ o t (by omega) (by rw [h2]; exact hoA)
      exact absurd h1 (not_lt.2 this)
    · rintro rfl
      refine ⟨?_, rfl⟩
      exact G.so_lt_stopTime A ρ o 0 (fun t h1 h2 => by omega)
  unfold soDep
  rw [hset, Set.encard_singleton]

theorem so_exp_self (hc : G.IsStronglyConnected) (A : Set V) (o : V) (hoA : o ∈ A)
    (ρ : G.RotorConfig (∅ : Set V)) (k : ℕ) : (G.expDepartures A o ρ k o).toNat = k := by
  induction k with
  | zero => simp [expDepartures]
  | succ k ih => rw [G.so_toNat_succ hc A o hoA ρ k o, ih, G.so_dep_self A o hoA]; simp

/-- Arrivals dominate departures at `y ≠ o`, with equality when `y ∉ A`. -/
theorem so_exp_arr (hc : G.IsStronglyConnected) (A : Set V) (o : V) (hoA : o ∈ A)
    (ρ : G.RotorConfig (∅ : Set V)) (y : V) (hy : y ≠ o) (F : Finset V) (hF : ∀ w, G.Adj w y → w ∈ F) (k : ℕ) :
    (G.expDepartures A o ρ k y).toNat ≤
        ∑ w ∈ F, G.soCnt ρ y w (G.expDepartures A o ρ k w).toNat ∧
      (y ∉ A → ∑ w ∈ F, G.soCnt ρ y w (G.expDepartures A o ρ k w).toNat =
        (G.expDepartures A o ρ k y).toNat) := by
  induction k with
  | zero => simp [expDepartures, so_cnt_zero]
  | succ k ih =>
    obtain ⟨δ, hδ, hsum⟩ := G.so_particle hc A o hoA ρ (G.expRotors A o ρ k)
      (fun v => (G.expDepartures A o ρ k v).toNat) (G.so_expRotors hc A o hoA ρ k).2 y hy F hF
    simp only [G.so_toNat_succ hc A o hoA ρ k]
    refine ⟨by omega, fun hyA => ?_⟩
    have : δ = 0 := by
      by_contra h
      exact hyA (hδ h)
    rw [hsum, this, ih.2 hyA, Nat.add_zero]

theorem so_inF (hlf : G.IsLocallyFinite) (y : V) : ∃ F : Finset V, ∀ w, G.Adj w y → w ∈ F := by
  classical
  haveI : Finite {p : (u : V) × Fin (G.deg u) // G.head p.1 p.2 = y} := hlf y
  haveI := Fintype.ofFinite {p : (u : V) × Fin (G.deg u) // G.head p.1 p.2 = y}
  refine ⟨Finset.univ.image (fun p : {p : (u : V) × Fin (G.deg u) // G.head p.1 p.2 = y} => p.1.1), ?_⟩
  rintro w ⟨i, hi⟩
  exact Finset.mem_image.2 ⟨⟨⟨w, i⟩, hi⟩, Finset.mem_univ _, rfl⟩

/-! ### `l.rotor-stopped-odometer` -/

/-- The first `k ≤ n` particles of the finite experiment depart from every vertex at most as often as the `n` particles of
the infinite experiment. `l.rotor-stopped-odometer` (65beea4 statement lines 1722-1729, proof lines 1732-1740), the
induction behind the printed proof. The book takes the first departure of the finite experiment after which the
departures from its tail `x` exceed `N_n(x)` and derives a contradiction (lines 1732-1733). Here the same step is the
inductive step over particles `k` and their steps `t`. Before the step every vertex has been left at most `N_n` times
(the induction hypothesis; lines 1734-1735). If `x = o`, each particle departs from `o` once in both experiments
(`so_exp_self`; lines 1733-1734). If `x ≠ o`, every vertex sends particles along the same sequence of edges in both
experiments (`so_arrivals`, `so_cnt_mono`), so the arrivals at `x`, the present particle included, are at most the
arrivals at `x` in the infinite experiment. Those equal `N_n(x)`, because every particle that enters `x ≠ o` also leaves
it (`so_exp_arr`; lines 1735-1739). The departure therefore keeps the count at `x` at most `N_n(x)` (lines 1739-1740). -/
theorem so_main (hc : G.IsStronglyConnected) (hlf : G.IsLocallyFinite) (o : V) (r : ℕ)
    (ρ : G.RotorConfig (∅ : Set V)) (n : ℕ) :
    ∀ k ≤ n, ∀ w, (G.expDepartures (G.finiteStopSet o r) o ρ k w).toNat ≤
      (G.expDepartures {o} o ρ n w).toNat := by
  have hoA : o ∈ G.finiteStopSet o r := Set.mem_union_left _ rfl
  have hoB : o ∈ ({o} : Set V) := rfl
  intro k
  induction k with
  | zero => intro _ w; simp [expDepartures]
  | succ k ih =>
    intro hkn
    have ih' := ih (by omega)
    have hρ' := (G.so_expRotors hc (G.finiteStopSet o r) o hoA ρ k).2
    have inner : ∀ t : ℕ, (t : ℕ∞) ≤ G.stopTime (G.finiteStopSet o r) (G.expRotors (G.finiteStopSet o r) o ρ k) o →
        ∀ w, (G.expDepartures (G.finiteStopSet o r) o ρ k w).toNat +
          G.rotorOdometer (G.expRotors (G.finiteStopSet o r) o ρ k) o t w ≤
            (G.expDepartures {o} o ρ n w).toNat := by
      intro t
      induction t with
      | zero => intro _ w; simpa [rotorOdometer] using ih' w
      | succ t ihT =>
        intro hle w
        have hlt : (t : ℕ∞) < G.stopTime (G.finiteStopSet o r) (G.expRotors (G.finiteStopSet o r) o ρ k) o :=
          lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) hle
        have ihT' := ihT hlt.le
        obtain ⟨x, hx⟩ : ∃ x, G.rotorWalk (G.expRotors (G.finiteStopSet o r) o ρ k) o t = x := ⟨_, rfl⟩
        have hodo : G.rotorOdometer (G.expRotors (G.finiteStopSet o r) o ρ k) o (t + 1) w =
            G.rotorOdometer (G.expRotors (G.finiteStopSet o r) o ρ k) o t w + if x = w then 1 else 0 := by
          unfold rotorOdometer
          rw [Nat.count_succ, hx]
        rw [hodo]
        by_cases hw : x = w
        · rw [← hw, if_pos rfl]
          by_cases hxo : x = o
          · have ht0 : t = 0 := by
              by_contra ht
              exact absurd hlt (not_lt.2 (G.so_stopTime_le _ _ o t (by omega) (by rw [hx, hxo]; exact hoA)))
            subst ht0
            have h1 : G.rotorOdometer (G.expRotors (G.finiteStopSet o r) o ρ k) o 0 x = 0 := by
              simp [rotorOdometer]
            rw [h1, hxo, G.so_exp_self hc _ o hoA ρ k, G.so_exp_self hc {o} o hoB ρ n]
            omega
          · obtain ⟨F, hF⟩ := G.so_inF hlf x
            have harr : ∑ w ∈ F, G.soCnt ρ x w ((G.expDepartures (G.finiteStopSet o r) o ρ k w).toNat +
                G.rotorOdometer (G.expRotors (G.finiteStopSet o r) o ρ k) o t w) =
                ∑ w ∈ F, G.soCnt ρ x w (G.expDepartures (G.finiteStopSet o r) o ρ k w).toNat +
                  G.rotorOdometer (G.expRotors (G.finiteStopSet o r) o ρ k) o t x +
                  (if G.rotorWalk (G.expRotors (G.finiteStopSet o r) o ρ k) o t = x then 1 else 0) :=
              G.so_arrivals ρ _ (fun v => (G.expDepartures (G.finiteStopSet o r) o ρ k v).toNat) hρ' o x hxo F hF t
            rw [hx, if_pos rfl] at harr
            have h1 := (G.so_exp_arr hc (G.finiteStopSet o r) o hoA ρ x hxo F hF k).1
            have h2 : ∑ w ∈ F, G.soCnt ρ x w ((G.expDepartures (G.finiteStopSet o r) o ρ k w).toNat +
                G.rotorOdometer (G.expRotors (G.finiteStopSet o r) o ρ k) o t w) ≤
                ∑ w ∈ F, G.soCnt ρ x w (G.expDepartures {o} o ρ n w).toNat :=
              Finset.sum_le_sum fun w _ => G.so_cnt_mono ρ x w (ihT' w)
            have h3 := (G.so_exp_arr hc {o} o hoB ρ x hxo F hF n).2 (fun h => hxo (Set.mem_singleton_iff.1 h))
            omega
        · rw [if_neg hw]
          simpa using ihT' w
    intro w
    obtain ⟨T, hTs, hT⟩ := G.so_dep_exists hc (G.finiteStopSet o r) o hoA (G.expRotors (G.finiteStopSet o r) o ρ k) w
    rw [G.so_toNat_succ hc _ o hoA ρ k w, hT]
    exact inner T hTs w

/-- `l.rotor-stopped-odometer` (65beea4 statement lines 1722-1729, proof lines 1732-1740): `N_{n,r} ≤ N_n` at every
vertex (`so_main` at `k = n`). -/
theorem expDepartures_finite_le (hc : G.IsStronglyConnected) (hlf : G.IsLocallyFinite) (o : V) (r : ℕ)
    (ρ : G.RotorConfig (∅ : Set V)) (n : ℕ) (x : V) :
    G.expDepartures (G.finiteStopSet o r) o ρ n x ≤ G.expDepartures {o} o ρ n x := by
  have hoA : o ∈ G.finiteStopSet o r := Set.mem_union_left _ rfl
  have hoB : o ∈ ({o} : Set V) := rfl
  have h := G.so_main hc hlf o r ρ n n le_rfl x
  rw [← ENat.coe_toNat ((G.so_expRotors hc _ o hoA ρ n).1 x),
    ← ENat.coe_toNat ((G.so_expRotors hc _ o hoB ρ n).1 x)]
  exact_mod_cast h

/-! ### `l.rotor-local-stabilization` -/

/-- Two rotor walks from `o` whose rotors agree on `L` follow each other as long as the first one stays in `L`. -/
theorem so_agree (ρ1 ρ2 : G.RotorConfig (∅ : Set V)) (o : V) (L : Set V)
    (hρ : ∀ v ∈ L, ρ1 ⟨v, by simp⟩ = ρ2 ⟨v, by simp⟩) (T : ℕ) (hT : ∀ t ≤ T, G.rotorWalk ρ1 o t ∈ L) :
    ∀ t ≤ T, ∀ r ≤ t, G.rotorWalk ρ1 o r = G.rotorWalk ρ2 o r := by
  intro t
  induction t with
  | zero =>
    intro _ r hr
    obtain rfl : r = 0 := by omega
    rfl
  | succ t ih =>
    intro ht r hr
    rcases Nat.lt_or_ge r (t + 1) with h | h
    · exact ih (by omega) r (by omega)
    · obtain rfl : r = t + 1 := by omega
      have ih' := ih (by omega)
      have hx1 : G.rotorWalk ρ1 o t ∈ L := hT t (by omega)
      have hx2 : G.rotorWalk ρ2 o t = G.rotorWalk ρ1 o t := (ih' t le_rfl).symm
      rw [G.rotorWalk_succ_of_eq ρ1 o _ t rfl, G.rotorWalk_succ_of_eq ρ2 o _ t hx2]
      have hf : (Finset.range (t + 1)).filter (fun r => G.rotorWalk ρ1 o r = G.rotorWalk ρ1 o t) =
          (Finset.range (t + 1)).filter (fun r => G.rotorWalk ρ2 o r = G.rotorWalk ρ1 o t) := by
        apply Finset.filter_congr
        intro r hr
        have := Finset.mem_range.1 hr
        rw [ih' r (by omega)]
      rw [hf, hρ _ hx1]

omit [DecidableEq V] in
/-- On a strongly connected digraph, every finite set lies in a ball around `o`. -/
theorem so_ball (hc : G.IsStronglyConnected) (o : V) (L : Set V) (hL : L.Finite) :
    ∃ R : ℕ, L ⊆ G.ballOut o R := by
  classical
  have h : ∀ y, ∃ k, G.ReachesIn k o y := fun y => G.reaches_iff_exists_reachesIn.1 (hc o y)
  choose f hf using h
  exact ⟨hL.toFinset.sup f, fun y hy => ⟨f y, Finset.le_sup (f := f) (hL.mem_toFinset.2 hy), hf y⟩⟩

/-- For every `n` and finite `K`, the finite experiment of large radius departs from `K` as the infinite one. -/
theorem so_local_stab (hc : G.IsStronglyConnected) (hlf : G.IsLocallyFinite) (o : V)
    (ρ : G.RotorConfig (∅ : Set V)) :
    ∀ (n : ℕ) (K : Set V), K.Finite → ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ x ∈ K,
      G.expDepartures (G.finiteStopSet o r) o ρ n x = G.expDepartures {o} o ρ n x := by
  have hoB : o ∈ ({o} : Set V) := rfl
  intro n
  induction n with
  | zero => intro K _; exact ⟨0, fun r _ x _ => by simp [expDepartures]⟩
  | succ n ih =>
    intro K hK
    obtain ⟨T, hTs, hT, -⟩ := G.so_exists_T hc {o} o hoB (G.expRotors {o} o ρ n) K hK
    have hL : (K ∪ (fun t => G.rotorWalk (G.expRotors {o} o ρ n) o t) '' Set.Iic T).Finite :=
      hK.union ((Set.finite_Iic T).image _)
    obtain ⟨R1, hR1⟩ := ih _ hL
    obtain ⟨R2, hR2⟩ := G.so_ball hc o _ hL
    refine ⟨max R1 R2, fun r hr x hxK => ?_⟩
    have hr1 : R1 ≤ r := le_trans (le_max_left _ _) hr
    have hr2 : R2 ≤ r := le_trans (le_max_right _ _) hr
    have hoA : o ∈ G.finiteStopSet o r := Set.mem_union_left _ rfl
    refine le_antisymm (G.expDepartures_finite_le hc hlf o r ρ (n + 1) x) ?_
    rw [G.so_expDepartures_succ, G.so_expDepartures_succ, hR1 r hr1 x (Or.inl hxK)]
    refine add_le_add le_rfl (Set.encard_le_encard ?_)
    have hρ : ∀ v ∈ (K ∪ (fun t => G.rotorWalk (G.expRotors {o} o ρ n) o t) '' Set.Iic T),
        G.expRotors {o} o ρ n ⟨v, by simp⟩ = G.expRotors (G.finiteStopSet o r) o ρ n ⟨v, by simp⟩ := by
      intro v hv
      rw [(G.so_expRotors hc {o} o hoB ρ n).2 v, (G.so_expRotors hc _ o hoA ρ n).2 v, hR1 r hr1 v hv]
    have hmem : ∀ t ≤ T, G.rotorWalk (G.expRotors {o} o ρ n) o t ∈
        (K ∪ (fun t => G.rotorWalk (G.expRotors {o} o ρ n) o t) '' Set.Iic T) :=
      fun t ht => Or.inr ⟨t, ht, rfl⟩
    have hag := G.so_agree _ _ o _ hρ T hmem T le_rfl
    rintro t ⟨h1, h2⟩
    have htT : t < T := by
      by_contra hge
      exact hT t (not_lt.1 hge) h1 (by rw [h2]; exact hxK)
    have hX : G.rotorWalk (G.expRotors (G.finiteStopSet o r) o ρ n) o t = x := by
      rw [← hag t htT.le]; exact h2
    refine ⟨?_, hX⟩
    refine G.so_lt_stopTime _ _ o t (fun t'' h1' h2' hA => ?_)
    have hX'' := hag t'' (by omega)
    have hL'' := hR2 (hmem t'' (by omega))
    rcases hA with hA | hA
    · rw [← hX'', Set.mem_singleton_iff] at hA
      have := G.so_stopTime_le {o} _ o t'' h1' (by rw [hA]; exact hoB)
      have h3 : ((t'' : ℕ) : ℕ∞) ≤ t := by exact_mod_cast h2'
      exact absurd h1 (not_lt.2 (le_trans this h3))
    · rw [← hX''] at hA
      obtain ⟨k, hk, hk'⟩ := hL''
      exact hA.1 ⟨k, le_trans hk hr2, hk'⟩

end LaplacianGrowth.Digraph
