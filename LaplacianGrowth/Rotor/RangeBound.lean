import LaplacianGrowth.Rotor.Range
import LaplacianGrowth.Rotor.CircuitBalls
import LaplacianGrowth.Rotor.CircuitTime
import LaplacianGrowth.Order.SumPowBound

/-!
# Lower bounds for the range of rotor walk (`t.rotor-lowerbound-range`, `t.rotor-lowerbound-range-main`)

`chapter-rotor-basic.tex`, lines 1173-1270.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- Helper: the vertices reached from `o` by paths of length exactly `k` form a finite set. -/
theorem rangeB_reachesIn_finite (o : V) (k : ℕ) : {y | G.ReachesIn k o y}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton o).subset ?_
    intro y hy
    have hy' : G.ReachesIn 0 o y := hy
    cases hy'
    exact Set.mem_singleton _
  | succ k ih =>
    refine (ih.biUnion (fun z _ => Set.finite_range (G.head z))).subset ?_
    intro y hy
    obtain ⟨z, hz, i, hi⟩ := (G.reachesIn_succ_iff k o y).1 hy
    exact Set.mem_biUnion hz ⟨i, hi⟩

omit [DecidableEq V] in
/-- Balls are finite (finite out-degrees). -/
theorem ballOut_finite (o : V) (r : ℕ) : (G.ballOut o r).Finite := by
  refine ((Set.finite_Iic r).biUnion (fun k _ => G.rangeB_reachesIn_finite o k)).subset ?_
  rintro y ⟨k, hk, hy⟩
  exact Set.mem_biUnion (Set.mem_Iic.2 hk) hy


/-- Helper: `X_s` is reached from `o` by a path of length `s`. -/
theorem rangeB_reachesIn_walk (ρ : G.RotorConfig (∅ : Set V)) (o : V) (s : ℕ) :
    G.ReachesIn s o (G.rotorWalk ρ o s) := by
  induction s with
  | zero => exact ReachesIn.refl o
  | succ s ih => exact (G.reachesIn_succ_iff s o _).2 ⟨G.rotorWalk ρ o s, ih, G.adj_rotorWalk ρ o s⟩

/-- Helper: the range `R_t` lies in the ball `B(o, t)`. -/
theorem rangeB_rotorRange_subset (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) :
    G.rotorRange ρ o t ⊆ G.ballOut o t := by
  rintro x ⟨s, hs, rfl⟩
  exact ⟨s, hs, G.rangeB_reachesIn_walk ρ o s⟩

/-- Helper: the range is finite. -/
theorem rangeB_rotorRange_finite (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) :
    (G.rotorRange ρ o t).Finite :=
  (G.ballOut_finite o t).subset (G.rangeB_rotorRange_subset ρ o t)

omit [DecidableEq V] in
/-- Helper: `w(r)` as a finite sum over the ball. -/
theorem rangeB_ballDeg_eq_sum (o : V) (r : ℕ) :
    G.ballDeg o r = ∑ x ∈ (G.ballOut_finite o r).toFinset, G.deg x := by
  unfold ballDeg
  exact finsum_mem_eq_finite_toFinset_sum _ (G.ballOut_finite o r)

omit [DecidableEq V] in
/-- Helper: `w(r) ≥ deg o ≥ 1`, since `o` lies in `B(o, r)`. -/
theorem rangeB_one_le_ballDeg (o : V) (hdeg : 1 ≤ G.deg o) (r : ℕ) : 1 ≤ G.ballDeg o r := by
  rw [G.rangeB_ballDeg_eq_sum o r]
  exact le_trans hdeg (Finset.single_le_sum (f := G.deg) (fun x _ => Nat.zero_le (G.deg x))
    ((G.ballOut_finite o r).mem_toFinset.2 (G.rwRep_mem_ball_self o r)))

/-- Helper: `#B(o, r) ≤ w(r)` when every out-degree is at least `1`. -/
theorem rangeB_ncard_le_ballDeg (hE : G.IsEulerianLF) (o : V) (hdeg : 1 ≤ G.deg o) (r : ℕ) :
    (G.ballOut o r).ncard ≤ G.ballDeg o r := by
  rw [Set.ncard_eq_toFinset_card _ (G.ballOut_finite o r), G.rangeB_ballDeg_eq_sum o r,
    Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum (fun x _ => G.one_le_deg_of_isEulerianLF hE o hdeg x)

omit [DecidableEq V] in
/-- Helper: `r ≤ W(r)`, since each `w(n) ≥ 1`. -/
theorem rangeB_le_ballDegAcc (o : V) (hdeg : 1 ≤ G.deg o) (r : ℕ) : r ≤ G.ballDegAcc o r := by
  unfold ballDegAcc
  calc r = ∑ _n ∈ Finset.range r, 1 := by simp
    _ ≤ ∑ n ∈ Finset.range r, G.ballDeg o n :=
        Finset.sum_le_sum (fun n _ => G.rangeB_one_le_ballDeg o hdeg n)

omit [DecidableEq V] in
/-- Helper: `W(r + 1) = W(r) + w(r)`. -/
theorem rangeB_ballDegAcc_succ (o : V) (r : ℕ) :
    G.ballDegAcc o (r + 1) = G.ballDegAcc o r + G.ballDeg o r := by
  unfold ballDegAcc
  rw [Finset.sum_range_succ]

omit [DecidableEq V] in
/-- Helper: `W⁻¹(t)` satisfies `t < W(W⁻¹(t))`. -/
theorem rangeB_lt_ballDegAcc_inv (o : V) (hdeg : 1 ≤ G.deg o) (t : ℕ) :
    t < G.ballDegAcc o (G.ballDegAccInv o t) := by
  have hne : ({r | t < G.ballDegAcc o r} : Set ℕ).Nonempty := by
    refine ⟨t + 1, ?_⟩
    have := G.rangeB_le_ballDegAcc o hdeg (t + 1)
    rw [Set.mem_setOf_eq]
    omega
  exact Nat.sInf_mem hne

/-- Book lines 1230-1235: if the walk completes `r` circuits, their total length is at least `W(r)`. -/
theorem ballDegAcc_le_circuitTime (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (r : ℕ) (hT : G.circuitTime ρ o r < ⊤) : (G.ballDegAcc o r : ℕ∞) ≤ G.circuitTime ρ o r := by
  induction r with
  | zero =>
    rw [G.circuitTime_zero]
    simp [ballDegAcc]
  | succ n ih =>
    have hTn : G.circuitTime ρ o n < ⊤ := lt_of_le_of_lt (G.circuitTime_mono ρ o (Nat.le_succ n)) hT
    have hfinA : (G.circuitRange ρ o (n + 1)).Finite := G.circuitRange_finite ρ o (n + 1) hT
    have hsupp : Function.support (fun x => G.circuitDepartures ρ o (n + 1) x) ⊆ ↑hfinA.toFinset :=
      fun x hx => Finset.mem_coe.2
        (hfinA.mem_toFinset.2 (G.circTime_departures_support ρ o n x (Function.mem_support.1 hx)))
    -- the `(n+1)`st circuit has `deg x` departures from each `x ∈ B(o, n) ⊆ A_n`
    have hB : ((G.ballDeg o n : ℕ) : ℕ∞) ≤ G.circuitTime ρ o (n + 1) - G.circuitTime ρ o n := by
      rw [G.circuitTime_succ_sub_eq_finsum ρ o n hT, G.rangeB_ballDeg_eq_sum o n, Nat.cast_sum]
      calc ∑ x ∈ (G.ballOut_finite o n).toFinset, ((G.deg x : ℕ) : ℕ∞)
          = ∑ x ∈ (G.ballOut_finite o n).toFinset, G.circuitDepartures ρ o (n + 1) x := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            exact (G.circuitDepartures_succ_eq_of_mem hE ρ o hdeg n hT x
              (G.ballOut_subset_circuitRange hE ρ o hdeg n hTn ((G.ballOut_finite o n).mem_toFinset.1 hx))).symm
        _ ≤ ∑ᶠ x, G.circuitDepartures ρ o (n + 1) x := circTime_sum_le_finsum _ _ hsupp _
    rw [G.rangeB_ballDegAcc_succ o n, Nat.cast_add]
    calc (G.ballDegAcc o n : ℕ∞) + (G.ballDeg o n : ℕ∞)
        ≤ G.circuitTime ρ o n + (G.circuitTime ρ o (n + 1) - G.circuitTime ρ o n) :=
          add_le_add (ih hTn) hB
      _ = G.circuitTime ρ o (n + 1) :=
          add_tsub_cancel_of_le (G.circuitTime_mono ρ o (Nat.le_succ n))

/-- Book lines 1235-1238: by time `t` the walk has completed fewer than `W⁻¹(t)` circuits. -/
theorem lt_circuitTime_ballDegAccInv (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hdeg : 1 ≤ G.deg o) (t : ℕ) : (t : ℕ∞) < G.circuitTime ρ o (G.ballDegAccInv o t) := by
  by_cases hT : G.circuitTime ρ o (G.ballDegAccInv o t) = ⊤
  · rw [hT]
    exact ENat.coe_lt_top t
  · have hle := G.ballDegAcc_le_circuitTime hE ρ o hdeg (G.ballDegAccInv o t) (lt_top_iff_ne_top.2 hT)
    have hlt : t < G.ballDegAcc o (G.ballDegAccInv o t) := G.rangeB_lt_ballDegAcc_inv o hdeg t
    calc (t : ℕ∞) < ((G.ballDegAcc o (G.ballDegAccInv o t) : ℕ) : ℕ∞) := by exact_mod_cast hlt
      _ ≤ G.circuitTime ρ o (G.ballDegAccInv o t) := hle

/-- Helper: before the walk has completed `m` circuits, the visits to `x` before time `s` (with `s ≤ T(m)`) number
at most `m deg x`: each such visit lies in some circuit `n ≤ m`, which has at most `deg x` departures from `x`. -/
theorem rangeB_visits_le (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (x : V) (m : ℕ) : ∀ s : ℕ, (s : ℕ∞) ≤ G.circuitTime ρ o m →
      {r : ℕ | r < s ∧ G.rotorWalk ρ o r = x}.encard ≤ (m : ℕ∞) * (G.deg x : ℕ∞) := by
  induction m with
  | zero =>
    intro s hs
    rw [G.circuitTime_zero] at hs
    have hs0 : (s : ℕ∞) = 0 := le_antisymm hs zero_le
    have hs0' : s = 0 := by exact_mod_cast hs0
    subst hs0'
    simp
  | succ m ih =>
    intro s hs
    by_cases hsm : (s : ℕ∞) ≤ G.circuitTime ρ o m
    · have h1 := ih s hsm
      calc _ ≤ (m : ℕ∞) * (G.deg x : ℕ∞) := h1
        _ ≤ ((m + 1 : ℕ) : ℕ∞) * (G.deg x : ℕ∞) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) zero_le
    · have hsm' : G.circuitTime ρ o m < (s : ℕ∞) := not_le.mp hsm
      have hTm : G.circuitTime ρ o m ≠ ⊤ := ne_top_of_lt hsm'
      obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hTm
      have has : a < s := by
        have h' : (a : ℕ∞) < (s : ℕ∞) := by rw [ha]; exact hsm'
        exact_mod_cast h'
      have hsub : {r : ℕ | r < s ∧ G.rotorWalk ρ o r = x} ⊆
          {r : ℕ | r < a ∧ G.rotorWalk ρ o r = x} ∪
            {r : ℕ | G.circuitTime ρ o (m + 1 - 1) ≤ r ∧ (r : ℕ∞) < G.circuitTime ρ o (m + 1) ∧
              G.rotorWalk ρ o r = x} := by
        rintro r ⟨hrs, hrx⟩
        by_cases hra : r < a
        · exact Or.inl ⟨hra, hrx⟩
        · refine Or.inr ⟨?_, ?_, hrx⟩
          · rw [Nat.add_sub_cancel, ← ha]
            exact_mod_cast (not_lt.mp hra)
          · exact lt_of_lt_of_le (by exact_mod_cast hrs) hs
      have hdep : {r : ℕ | G.circuitTime ρ o (m + 1 - 1) ≤ r ∧ (r : ℕ∞) < G.circuitTime ρ o (m + 1) ∧
          G.rotorWalk ρ o r = x}.encard ≤ (G.deg x : ℕ∞) :=
        G.circuitDepartures_le hE ρ o hdeg (m + 1) (by omega) x
      have hA : {r : ℕ | r < a ∧ G.rotorWalk ρ o r = x}.encard ≤ (m : ℕ∞) * (G.deg x : ℕ∞) :=
        ih a (le_of_eq ha)
      calc {r : ℕ | r < s ∧ G.rotorWalk ρ o r = x}.encard
          ≤ _ := Set.encard_le_encard hsub
        _ ≤ _ := Set.encard_union_le _ _
        _ ≤ (m : ℕ∞) * (G.deg x : ℕ∞) + (G.deg x : ℕ∞) := add_le_add hA hdep
        _ = ((m + 1 : ℕ) : ℕ∞) * (G.deg x : ℕ∞) := by push_cast; ring

/-- `t.rotor-lowerbound-range` (ii) (book lines 1240-1243): `u_t(x) ≤ deg(x) W⁻¹(t)`. -/
theorem rotorOdometer_le_deg_mul_ballDegAccInv (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hdeg : 1 ≤ G.deg o) (t : ℕ) (x : V) : G.rotorOdometer ρ o t x ≤ G.deg x * G.ballDegAccInv o t := by
  have hlt : (t : ℕ∞) < G.circuitTime ρ o (G.ballDegAccInv o t) :=
    G.lt_circuitTime_ballDegAccInv hE ρ o hdeg t
  have hbound := G.rangeB_visits_le hE ρ o hdeg x (G.ballDegAccInv o t) t hlt.le
  have hcount : {r : ℕ | r < t ∧ G.rotorWalk ρ o r = x}.encard = (G.rotorOdometer ρ o t x : ℕ∞) := by
    have hset : {r : ℕ | r < t ∧ G.rotorWalk ρ o r = x} =
        ↑((Finset.range t).filter (fun r => G.rotorWalk ρ o r = x)) := by
      ext r
      simp
    rw [hset, Set.encard_coe_eq_coe_finsetCard]
    unfold rotorOdometer
    rw [Nat.count_eq_card_filter_range]
  rw [hcount] at hbound
  have h2 : G.rotorOdometer ρ o t x ≤ G.ballDegAccInv o t * G.deg x := by exact_mod_cast hbound
  rw [Nat.mul_comm]
  exact h2

/-- `t.rotor-lowerbound-range` (iii) (book lines 1245-1253): `#R_t ≥ t / (W⁻¹(t) deg_max(t))`. -/
theorem div_le_ncard_rotorRange (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (t : ℕ) : (t : ℝ) / ((G.ballDegAccInv o t : ℝ) * G.ballMaxDeg o t) ≤ (G.rotorRange ρ o t).ncard := by
  have hfin : (G.rotorRange ρ o t).Finite := G.rangeB_rotorRange_finite ρ o t
  have hmaps : ∀ r ∈ Finset.range t, G.rotorWalk ρ o r ∈ hfin.toFinset := fun r hr =>
    hfin.mem_toFinset.2 ⟨r, (Finset.mem_range.1 hr).le, rfl⟩
  -- `t = ∑_{x ∈ R_t} u_t(x)`: partition the times `r < t` by the site `X_r`
  have hsum : t = ∑ x ∈ hfin.toFinset, G.rotorOdometer ρ o t x := by
    have h := Finset.card_eq_sum_card_fiberwise (f := G.rotorWalk ρ o) (s := Finset.range t)
      (t := hfin.toFinset) (fun r hr => Finset.mem_coe.2 (hmaps r (Finset.mem_coe.1 hr)))
    rw [Finset.card_range] at h
    refine h.trans (Finset.sum_congr rfl (fun x _ => ?_))
    unfold rotorOdometer
    rw [Nat.count_eq_card_filter_range]
  have hbound : ∀ x ∈ hfin.toFinset, G.rotorOdometer ρ o t x ≤ G.ballDegAccInv o t * G.ballMaxDeg o t := by
    intro x hx
    have hxB : x ∈ G.ballOut o t := G.rangeB_rotorRange_subset ρ o t (hfin.mem_toFinset.1 hx)
    have hdegx : G.deg x ≤ G.ballMaxDeg o t :=
      le_csSup ((G.ballOut_finite o t).image G.deg).bddAbove (Set.mem_image_of_mem G.deg hxB)
    calc G.rotorOdometer ρ o t x ≤ G.deg x * G.ballDegAccInv o t :=
          G.rotorOdometer_le_deg_mul_ballDegAccInv hE ρ o hdeg t x
      _ ≤ G.ballMaxDeg o t * G.ballDegAccInv o t := Nat.mul_le_mul hdegx le_rfl
      _ = G.ballDegAccInv o t * G.ballMaxDeg o t := Nat.mul_comm _ _
  have hle : ∑ x ∈ hfin.toFinset, G.rotorOdometer ρ o t x ≤
      hfin.toFinset.card * (G.ballDegAccInv o t * G.ballMaxDeg o t) := by
    calc ∑ x ∈ hfin.toFinset, G.rotorOdometer ρ o t x
        ≤ ∑ _x ∈ hfin.toFinset, G.ballDegAccInv o t * G.ballMaxDeg o t := Finset.sum_le_sum hbound
      _ = hfin.toFinset.card * (G.ballDegAccInv o t * G.ballMaxDeg o t) := by
          rw [Finset.sum_const, smul_eq_mul]
  rw [← hsum, ← Set.ncard_eq_toFinset_card _ hfin] at hle
  rcases Nat.eq_zero_or_pos (G.ballDegAccInv o t * G.ballMaxDeg o t) with h0 | hpos
  · have h0' : (G.ballDegAccInv o t : ℝ) * (G.ballMaxDeg o t : ℝ) = 0 := by exact_mod_cast h0
    rw [h0', div_zero]
    exact Nat.cast_nonneg _
  · have hpos' : (0 : ℝ) < (G.ballDegAccInv o t : ℝ) * (G.ballMaxDeg o t : ℝ) := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos']
    exact_mod_cast hle

/-- `t.rotor-lowerbound-range-main` (book lines 1173-1189, proof 1256-1270). -/
theorem exists_rpow_le_ncard_rotorRange (c d M : ℝ) (hc : 0 < c) (hd : 0 < d) (hM : 1 ≤ M) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {W : Type*} [DecidableEq W] (H : Digraph W), H.IsEulerianLF → Infinite W →
      (∀ x, (H.deg x : ℝ) ≤ M) → (∀ x (r : ℕ), 1 ≤ r → c * (r : ℝ) ^ d ≤ (H.ballOut x r).ncard) →
        ∀ (ρ : H.RotorConfig (∅ : Set W)) (o : W) (t : ℕ), 1 ≤ t →
          c₁ * (t : ℝ) ^ (d / (d + 1)) ≤ (H.rotorRange ρ o t).ncard := by
  obtain ⟨c₂, hc₂, hsum⟩ := exists_sum_ge_pow c d hc hd
  obtain ⟨C, hC, hinv⟩ := exists_inv_le_rpow c₂ d hc₂ hd
  have hM0 : (0 : ℝ) < M := by linarith
  have hd1 : (0 : ℝ) < d + 1 := by linarith
  refine ⟨1 / (C * M), one_div_pos.2 (mul_pos hC hM0), ?_⟩
  intro W _ H hE hinf hdegle hball ρ o t ht
  -- `deg o ≥ 1`: `H` is infinite and strongly connected, so the path from `o` to some `y ≠ o` leaves `o`
  have hdeg : 1 ≤ H.deg o := by
    obtain ⟨y, hy⟩ := exists_ne o
    have hr : Relation.ReflTransGen H.Adj o y := hE.1 o y
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨c', ⟨i, _⟩, _⟩
    · exact absurd h.symm hy
    · exact Fin.pos i
  -- `w(r) ≥ #B(o, r)` and the sum bound `W(r) ≥ c₂ r^{d+1}`
  have hw : ∀ r : ℕ, 1 ≤ r → c * (r : ℝ) ^ d ≤ ((H.ballDeg o r : ℕ) : ℝ) := fun r hr =>
    (hball o r hr).trans (by exact_mod_cast H.rangeB_ncard_le_ballDeg hE o hdeg r)
  have hw0 : (1 : ℝ) ≤ ((H.ballDeg o 0 : ℕ) : ℝ) := by
    exact_mod_cast H.rangeB_one_le_ballDeg o hdeg 0
  have hWr : ∀ r : ℕ, 1 ≤ r → c₂ * (r : ℝ) ^ (d + 1) ≤ ((H.ballDegAcc o r : ℕ) : ℝ) := by
    intro r hr
    have h := hsum (fun n => ((H.ballDeg o n : ℕ) : ℝ)) hw0 hw r hr
    unfold ballDegAcc
    rw [Nat.cast_sum]
    exact h
  -- `W⁻¹(t) ≤ C t^{1/(d+1)}`
  have hRC : (H.ballDegAccInv o t : ℝ) ≤ C * (t : ℝ) ^ (1 / (d + 1)) :=
    hinv (H.ballDegAcc o) hWr t ht
  -- `1 ≤ W⁻¹(t)` and `1 ≤ deg_max(t) ≤ M`
  have hR1 : 1 ≤ H.ballDegAccInv o t := by
    refine Nat.one_le_iff_ne_zero.2 ?_
    intro h0
    have hlt := H.rangeB_lt_ballDegAcc_inv o hdeg t
    rw [h0] at hlt
    simp [ballDegAcc] at hlt
  have hD1 : 1 ≤ H.ballMaxDeg o t :=
    le_trans hdeg (le_csSup ((H.ballOut_finite o t).image H.deg).bddAbove
      (Set.mem_image_of_mem H.deg (H.rwRep_mem_ball_self o t)))
  have hDM : (H.ballMaxDeg o t : ℝ) ≤ M := by
    have hmem : H.ballMaxDeg o t ∈ H.deg '' H.ballOut o t :=
      Set.Nonempty.csSup_mem ⟨H.deg o, Set.mem_image_of_mem H.deg (H.rwRep_mem_ball_self o t)⟩
        ((H.ballOut_finite o t).image H.deg)
    obtain ⟨x, _, hx⟩ := hmem
    rw [← hx]
    exact hdegle x
  have hRpos : (1 : ℝ) ≤ (H.ballDegAccInv o t : ℝ) := by exact_mod_cast hR1
  have hDpos : (1 : ℝ) ≤ (H.ballMaxDeg o t : ℝ) := by exact_mod_cast hD1
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
  have hP : (0 : ℝ) < (t : ℝ) ^ (1 / (d + 1)) := Real.rpow_pos_of_pos htpos _
  -- `t^{d/(d+1)} = t / t^{1/(d+1)}`
  have hexp : (t : ℝ) ^ (d / (d + 1)) = (t : ℝ) / (t : ℝ) ^ (1 / (d + 1)) := by
    have hd1' : d + 1 ≠ 0 := hd1.ne'
    have h1 : d / (d + 1) = 1 - 1 / (d + 1) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_self hd1']
    rw [h1, Real.rpow_sub htpos, Real.rpow_one]
  -- `W⁻¹(t) deg_max(t) ≤ C t^{1/(d+1)} M`
  have hRD : (H.ballDegAccInv o t : ℝ) * (H.ballMaxDeg o t : ℝ) ≤ C * (t : ℝ) ^ (1 / (d + 1)) * M :=
    mul_le_mul hRC hDM (Nat.cast_nonneg _) (mul_nonneg hC.le hP.le)
  have hC0 : C ≠ 0 := hC.ne'
  have hM00 : M ≠ 0 := hM0.ne'
  have hP0 : (t : ℝ) ^ (1 / (d + 1)) ≠ 0 := hP.ne'
  calc 1 / (C * M) * (t : ℝ) ^ (d / (d + 1)) = (t : ℝ) / (C * (t : ℝ) ^ (1 / (d + 1)) * M) := by
        rw [hexp]
        field_simp
    _ ≤ (t : ℝ) / ((H.ballDegAccInv o t : ℝ) * (H.ballMaxDeg o t : ℝ)) :=
        div_le_div_of_nonneg_left htpos.le (mul_pos (by linarith) (by linarith)) hRD
    _ ≤ (H.rotorRange ρ o t).ncard := H.div_le_ncard_rotorRange hE ρ o hdeg t

end LaplacianGrowth.Digraph
