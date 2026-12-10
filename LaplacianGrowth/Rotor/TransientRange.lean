import LaplacianGrowth.Rotor.RangeBound

/-!
# Transient rotor walks have linear range (`t.transient-range`)

`chapter-rotor-basic.tex`, lines 1077-1080 and 1283-1324.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Helper: if `T(n) < ∞`, then `T(n) < T(n+1)`: the `(n+1)`st circuit departs `o` at least `deg o ≥ 1` times, so it
ends strictly later (book lines 1077-1080, via `rotorOdometer_circuitTime`). -/
theorem transR_circuitTime_lt_succ (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o) (n : ℕ)
    (hfin : G.circuitTime ρ o n < ⊤) : G.circuitTime ρ o n < G.circuitTime ρ o (n + 1) := by
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  refine lt_of_le_of_ne (G.circuitTime_mono ρ o (Nat.le_succ n)) (fun heq => ?_)
  have h1 : G.circuitTime ρ o (n + 1) = t := by
    rw [← heq]
    exact ht.symm
  have h2 : (n + 1) * G.deg o ≤ G.rotorOdometer ρ o t o := (G.isCircuitEnd_of_circuitTime_eq ρ o (n + 1) t h1).1.2
  rw [G.rotorOdometer_circuitTime ρ o n t ht.symm, add_mul, one_mul] at h2
  omega

/-- Helper: if every circuit is complete, `n ≤ T(n)`. -/
theorem transR_le_circuitTime (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (hall : ∀ n, G.circuitTime ρ o n < ⊤) (n : ℕ) : (n : ℕ∞) ≤ G.circuitTime ρ o n := by
  induction n with
  | zero => exact zero_le
  | succ n ih =>
    have h := G.transR_circuitTime_lt_succ ρ o hdeg n (hall n)
    push_cast
    exact Order.add_one_le_of_lt (lt_of_le_of_lt ih h)

/-- The book's observation (lines 1076-1078): if every circuit is complete, every vertex `x` that is reachable from `o`
lies in `A_n` for all large `n` (`l.circuit-balls`), and each later circuit visits it (`l.circuit-growth` (ii): the
`(n+1)`st circuit has `deg x ≥ 1` departures from `x ∈ A_n`); so `x` is visited infinitely often. -/
theorem transR_visits_infinite_of_forall_circuitTime_lt_top (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V))
    (o : V) (hdeg : 1 ≤ G.deg o) (hall : ∀ n, G.circuitTime ρ o n < ⊤) (x : V) (hx : ∃ m, x ∈ G.ballOut o m) :
    {r : ℕ | G.rotorWalk ρ o r = x}.Infinite := by
  obtain ⟨m, hm⟩ := hx
  -- `x ∈ A_n` for all `n ≥ m`
  have hA : ∀ n, m ≤ n → x ∈ G.circuitRange ρ o n := fun n hn =>
    G.circBall_circuitRange_mono hE ρ o hdeg hall m n hn (G.ballOut_subset_circuitRange hE ρ o hdeg m (hall m) hm)
  have hdx : 1 ≤ G.deg x := G.one_le_deg_of_isEulerianLF hE o hdeg x
  refine Set.infinite_of_forall_exists_gt (fun B => ?_)
  -- the `(N+1)`st circuit, `N ≥ max m B`, visits `x` at a time `r ≥ T(N) ≥ N ≥ B`
  obtain ⟨N, hN⟩ : ∃ N, m ≤ N ∧ B < N := ⟨max m (B + 1), le_max_left _ _, by omega⟩
  have hdep := G.circuitDepartures_succ_eq_of_mem hE ρ o hdeg N (hall (N + 1)) x (hA N hN.1)
  have hpos : 0 < G.circuitDepartures ρ o (N + 1) x := by
    rw [hdep]
    exact_mod_cast hdx
  unfold circuitDepartures at hpos
  obtain ⟨r, hr1, _, hr3⟩ := Set.encard_pos.1 hpos
  rw [Nat.add_sub_cancel] at hr1
  refine ⟨r, hr3, ?_⟩
  have h1 := G.transR_le_circuitTime ρ o hdeg hall N
  have h2 : (N : ℕ∞) ≤ r := h1.trans hr1
  have : N ≤ r := by exact_mod_cast h2
  omega

omit [DecidableEq V] in
/-- Helper: `deg_max(t) ≥ deg x` for `x ∈ B(o, t)`. -/
theorem transR_deg_le_ballMaxDeg (o : V) (t : ℕ) (x : V) (hx : x ∈ G.ballOut o t) : G.deg x ≤ G.ballMaxDeg o t :=
  le_csSup ((G.ballOut_finite o t).image G.deg).bddAbove (Set.mem_image_of_mem G.deg hx)

omit [DecidableEq V] in
/-- Helper: `deg_max(t) ≥ deg o ≥ 1`, since `o` lies in `B(o, t)`. -/
theorem transR_one_le_ballMaxDeg (o : V) (hdeg : 1 ≤ G.deg o) (t : ℕ) : 1 ≤ G.ballMaxDeg o t :=
  le_trans hdeg (G.transR_deg_le_ballMaxDeg o t o (G.rwRep_mem_ball_self o t))

omit [DecidableEq V] in
/-- Helper: `deg_max` is monotone in the radius, since `B(o, s) ⊆ B(o, t)` for `s ≤ t`. -/
theorem transR_ballMaxDeg_mono (o : V) {s t : ℕ} (hst : s ≤ t) : G.ballMaxDeg o s ≤ G.ballMaxDeg o t := by
  unfold ballMaxDeg
  refine csSup_le ⟨G.deg o, Set.mem_image_of_mem G.deg (G.rwRep_mem_ball_self o s)⟩ ?_
  rintro _ ⟨x, ⟨k, hk, hx⟩, rfl⟩
  exact G.transR_deg_le_ballMaxDeg o t x ⟨k, le_trans hk hst, hx⟩

/-- Helper: `t = ∑_{x ∈ R_t} u_t(x)`: the times `r < t` are partitioned by the site `X_r`
(as in `div_le_ncard_rotorRange`). -/
theorem transR_sum_odometer (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) :
    t = ∑ x ∈ (G.rangeB_rotorRange_finite ρ o t).toFinset, G.rotorOdometer ρ o t x := by
  have hfin := G.rangeB_rotorRange_finite ρ o t
  have hmaps : ∀ r ∈ Finset.range t, G.rotorWalk ρ o r ∈ hfin.toFinset := fun r hr =>
    hfin.mem_toFinset.2 ⟨r, (Finset.mem_range.1 hr).le, rfl⟩
  have h := Finset.card_eq_sum_card_fiberwise (f := G.rotorWalk ρ o) (s := Finset.range t)
    (t := hfin.toFinset) (fun r hr => Finset.mem_coe.2 (hmaps r (Finset.mem_coe.1 hr)))
  rw [Finset.card_range] at h
  refine h.trans (Finset.sum_congr rfl (fun x _ => ?_))
  unfold rotorOdometer
  rw [Nat.count_eq_card_filter_range]

/-- Helper: the visits to `x` before time `t`, as a set of times, has `encard` equal to the odometer `u_t(x)`. -/
theorem transR_odometer_eq_encard (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) (x : V) :
    {r : ℕ | r < t ∧ G.rotorWalk ρ o r = x}.encard = (G.rotorOdometer ρ o t x : ℕ∞) := by
  have hset : {r : ℕ | r < t ∧ G.rotorWalk ρ o r = x} =
      ↑((Finset.range t).filter (fun r => G.rotorWalk ρ o r = x)) := by
    ext r
    simp
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  unfold rotorOdometer
  rw [Nat.count_eq_card_filter_range]

/-- Helper: if `t ≤ T(1)` (the first circuit is not complete before `t`), then `u_t(x) ≤ deg x` for every `x`: all
departures before `t` lie in the first circuit (book lines 1313-1317, via `l.circuit-visit-upper`). -/
theorem transR_odometer_le_deg (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (t : ℕ) (hT : (t : ℕ∞) ≤ G.circuitTime ρ o 1) (x : V) : G.rotorOdometer ρ o t x ≤ G.deg x := by
  have h := G.rangeB_visits_le hE ρ o hdeg x 1 t hT
  rw [G.transR_odometer_eq_encard ρ o t x, Nat.cast_one, one_mul] at h
  exact_mod_cast h

/-- Helper: when `T(1) = ⊤`, each vertex has finitely many visits: its departures in the (incomplete) first circuit are
at most `deg x` (book lines 1308-1311, via `circuitDepartures_le`). -/
theorem transR_visits_finite (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (hT : G.circuitTime ρ o 1 = ⊤) (x : V) : {r : ℕ | G.rotorWalk ρ o r = x}.Finite := by
  have h := G.circuitDepartures_le hE ρ o hdeg 1 le_rfl x
  have heq : G.circuitDepartures ρ o 1 x = {r : ℕ | G.rotorWalk ρ o r = x}.encard := by
    unfold circuitDepartures
    congr 1
    ext r
    simp [G.circuitTime_zero ρ o, hT]
  rw [heq] at h
  exact Set.finite_of_encard_le_coe (k := G.deg x) h

/-- If every circuit is complete, the walk is recurrent: every vertex is visited infinitely often (book lines 1076-1078;
`o` itself is such a vertex). -/
theorem isRecurrentWalk_of_forall_circuitTime_lt_top (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hdeg : 1 ≤ G.deg o) (hall : ∀ n, G.circuitTime ρ o n < ⊤) : G.IsRecurrentWalk ρ o :=
  ⟨o, G.transR_visits_infinite_of_forall_circuitTime_lt_top hE ρ o hdeg hall o ⟨0, G.rwRep_mem_ball_self o 0⟩⟩

/-- If the first circuit never completes, each vertex is visited at most `deg x` times in total, so the walk is transient
(book lines 1308-1311). -/
theorem not_isRecurrentWalk_of_circuitTime_one_eq_top (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hdeg : 1 ≤ G.deg o) (hT : G.circuitTime ρ o 1 = ⊤) : ¬ G.IsRecurrentWalk ρ o := by
  intro h
  obtain ⟨v, hv⟩ := h
  exact hv (G.transR_visits_finite hE ρ o hdeg hT v)

/-- `t.transient-range` (ii) (book lines 1313-1317). -/
theorem div_le_ncard_rotorRange_of_lt_circuitTime_one (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hdeg : 1 ≤ G.deg o) (t : ℕ) (hT : (t : ℕ∞) < G.circuitTime ρ o 1) :
    (t : ℝ) / G.ballMaxDeg o t ≤ (G.rotorRange ρ o t).ncard := by
  have hfin : (G.rotorRange ρ o t).Finite := G.rangeB_rotorRange_finite ρ o t
  have hsum := G.transR_sum_odometer ρ o t
  have hD : 1 ≤ G.ballMaxDeg o t := G.transR_one_le_ballMaxDeg o hdeg t
  -- every `x ∈ R_t` is visited at most `deg x ≤ deg_max(t)` times before `t`
  have hbound : ∀ x ∈ hfin.toFinset, G.rotorOdometer ρ o t x ≤ G.ballMaxDeg o t := by
    intro x hx
    have hxB : x ∈ G.ballOut o t := G.rangeB_rotorRange_subset ρ o t (hfin.mem_toFinset.1 hx)
    exact (G.transR_odometer_le_deg hE ρ o hdeg t hT.le x).trans (G.transR_deg_le_ballMaxDeg o t x hxB)
  -- `t ≤ #R_t · deg_max(t)`
  have hle : t ≤ hfin.toFinset.card * G.ballMaxDeg o t := by
    calc t = ∑ x ∈ hfin.toFinset, G.rotorOdometer ρ o t x := hsum
      _ ≤ ∑ _x ∈ hfin.toFinset, G.ballMaxDeg o t := Finset.sum_le_sum hbound
      _ = hfin.toFinset.card * G.ballMaxDeg o t := by rw [Finset.sum_const, smul_eq_mul]
  have hDpos : (0 : ℝ) < (G.ballMaxDeg o t : ℝ) := by exact_mod_cast hD
  rw [Set.ncard_eq_toFinset_card _ hfin, div_le_iff₀ hDpos]
  exact_mod_cast hle

/-- `t.transient-range` (iii) (book lines 1319-1324). -/
theorem exists_sub_div_le_ncard_rotorRange (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hdeg : 1 ≤ G.deg o) (htr : ¬ G.IsRecurrentWalk ρ o) :
    ∃ t₀ : ℕ, ∀ t : ℕ, 1 ≤ t → ((t : ℝ) - t₀) / G.ballMaxDeg o t ≤ (G.rotorRange ρ o t).ncard := by
  classical
  -- some `T(n)` is `⊤`, since otherwise the walk is recurrent by (i)
  have hex : ∃ n, G.circuitTime ρ o n = ⊤ := by
    by_contra h
    exact htr (G.isRecurrentWalk_of_forall_circuitTime_lt_top hE ρ o hdeg
      (fun n => lt_top_iff_ne_top.2 (not_exists.mp h n)))
  -- the least such `n` is `k + 1` (since `T(0) = 0`), so `T(k)` is finite
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have h1 := Nat.find_spec hex
    rw [h0, G.circuitTime_zero] at h1
    simp at h1
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hTk1 : G.circuitTime ρ o (k + 1) = ⊤ := by
    rw [← hk]
    exact Nat.find_spec hex
  have hTk : G.circuitTime ρ o k ≠ ⊤ := Nat.find_min hex (show k < Nat.find hex by omega)
  obtain ⟨t₀, ht₀⟩ := ENat.ne_top_iff_exists.mp hTk
  -- `t₀` is the start of the `(k+1)`st circuit: the walk restarted at `t₀` never completes its first circuit
  have hX0 : G.rotorWalk ρ o t₀ = o := (G.isCircuitEnd_of_circuitTime_eq ρ o k t₀ ht₀.symm).1.1
  have hT1 : G.circuitTime (G.rotorAt ρ o t₀) o 1 = ⊤ := by
    have h := G.circuitTime_succ ρ o hdeg k t₀ ht₀.symm
    rw [hTk1, eq_comm, ENat.add_eq_top] at h
    rcases h with h | h
    · exact absurd h (ENat.coe_ne_top t₀)
    · exact h
  refine ⟨t₀, fun t ht => ?_⟩
  by_cases htt : t ≤ t₀
  · -- for `t ≤ t₀` the left side is at most `0`
    have hle : (t : ℝ) - t₀ ≤ 0 := by
      have : (t : ℝ) ≤ t₀ := by exact_mod_cast htt
      linarith
    exact le_trans (div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · -- for `t > t₀`, apply (ii) to the restarted walk at time `t - t₀`
    have htt' : t₀ < t := not_le.mp htt
    have hcast : (t : ℝ) - t₀ = ((t - t₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub htt'.le]
    rw [hcast]
    have hT' : ((t - t₀ : ℕ) : ℕ∞) < G.circuitTime (G.rotorAt ρ o t₀) o 1 := by
      rw [hT1]
      exact ENat.coe_lt_top _
    have hsub : G.rotorRange (G.rotorAt ρ o t₀) o (t - t₀) ⊆ G.rotorRange ρ o t := by
      rintro x ⟨r, hr, rfl⟩
      refine ⟨t₀ + r, by omega, ?_⟩
      exact G.circBasic_walk_shift ρ o t₀ hX0 r
    have hD : G.ballMaxDeg o (t - t₀) ≤ G.ballMaxDeg o t := G.transR_ballMaxDeg_mono o (Nat.sub_le t t₀)
    have hD1 : 1 ≤ G.ballMaxDeg o (t - t₀) := G.transR_one_le_ballMaxDeg o hdeg (t - t₀)
    have hDpos : (0 : ℝ) < (G.ballMaxDeg o (t - t₀) : ℝ) := by
      exact_mod_cast (show 0 < G.ballMaxDeg o (t - t₀) by omega)
    have h1 := G.div_le_ncard_rotorRange_of_lt_circuitTime_one hE (G.rotorAt ρ o t₀) o hdeg (t - t₀) hT'
    have h2 : (G.rotorRange (G.rotorAt ρ o t₀) o (t - t₀)).ncard ≤ (G.rotorRange ρ o t).ncard :=
      Set.ncard_le_ncard hsub (G.rangeB_rotorRange_finite ρ o t)
    have h2' : ((G.rotorRange (G.rotorAt ρ o t₀) o (t - t₀)).ncard : ℝ) ≤ ((G.rotorRange ρ o t).ncard : ℝ) := by
      exact_mod_cast h2
    have h3 : ((t - t₀ : ℕ) : ℝ) / G.ballMaxDeg o t ≤ ((t - t₀ : ℕ) : ℝ) / G.ballMaxDeg o (t - t₀) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDpos (by exact_mod_cast hD)
    linarith

end LaplacianGrowth.Digraph
