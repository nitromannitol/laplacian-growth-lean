import LaplacianGrowth.Rotor.StoppedOdometer
import LaplacianGrowth.Rotor.ReflectingBoundary
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Walk.Markov

/-!
# The escape rate of rotor walk is at most the escape probability of random walk

Book `chapter-rotor-basic.tex` at `65beea4` (`t.schramm-rotor-bound`): statement lines 1607-1620, proof lines 1625-1682. The
experiment is `Rotor/Experiments.lean` (`expDepartures`, `expEscapes`); the counting of departures along edges is
`Rotor/StoppedOdometer.lean`.

Plan (the book's proof). `N_n(v)` are the departures from `v` by the first `n` particles, `Y_n(v)` the arrivals, with `Y_n(v) = N_n(v)`
for `v ≠ o`, `N_n(o) = n`, `Y_n(o) = n - I(ρ, n)` (lines 1626-1630). Each out-edge of `w` is used `N_n(w) / deg w` times up to
an error `< 1` (lines 1633-1635, `schr_edgeCnt_bound`; summed over the edges to `y` in `schr_soCnt_bound`), so
summing over the in-edges of `v` gives the two-sided bound
`|Y_n(v) - n p(o, v) - ∑_{w ≠ o} Y_n(w) p(w, v)| ≤ indeg(v)` (lines 1635-1640, `schr_arrival_ineq`); dividing by `n` and taking
lower limits gives `α(v) ≥ p(o, v) + ∑_{w ≠ o} α(w) p(w, v)` (lines 1641-1651). Random walk gives
`g_{m+1}(v) = p(o, v) + ∑_{w ≠ o} g_m(w) p(w, v)` (lines 1653-1666), so `α ≥ g_m` (lines 1667-1668) and at `v = o` this reads
`1 - limsup I/n ≥ P{τ_o^+ ≤ m}` (lines 1669-1679); continuity of probability ends the proof (lines 1680-1681).

FILL (steps the book leaves to the reader, each with the minimal argument): the count of the arrivals at `o` for one particle
(`schr_arrivals_o`, `schr_particle_o`, `schr_escapes_le`, `schr_escapes_succ`, behind line 1629-1630); the measurability of the
events `{X_k = v and k ≤ τ_o^+}` with respect to the first `k` steps (`schr_meas_walk`, `schr_driverSigma_mono`, `schr_measS`,
`schr_measS'`, behind the Markov property of line 1660); the identity `g_m(o) = P_o{τ_o^+ ≤ m}` printed without proof at lines
1675-1677 (`schr_G_o`).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth

namespace Digraph

open Fin.NatCast

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-! ### Each out-edge of `w` is used `N / deg w` times up to an error less than one -/

/-- Among `deg w` consecutive departures the rotor visits every out-edge once, so `adj w y` of them go to `y`. -/
theorem schr_window (w y : V) [NeZero (G.deg w)] (r0 : Fin (G.deg w)) (a : ℕ) :
    ((Finset.range (G.deg w)).filter fun j =>
      G.head w (r0 + ((a + j : ℕ) : Fin (G.deg w))) = y).card = G.adj w y := by
  rw [Finset.card_filter, Finset.sum_range (fun j => if G.head w (r0 + ((a + j : ℕ) : Fin (G.deg w))) = y then 1 else 0)]
  have h1 : ∀ j : Fin (G.deg w), (r0 + ((a + (j : ℕ) : ℕ) : Fin (G.deg w))) = (r0 + (a : Fin (G.deg w))) + j := by
    intro j
    rw [Nat.cast_add, Fin.cast_val_eq_self, add_assoc]
  simp only [h1]
  have h2 := Equiv.sum_comp (Equiv.addLeft (r0 + (a : Fin (G.deg w)))) (fun i => if G.head w i = y then 1 else 0)
  simp only [Equiv.coe_addLeft] at h2
  rw [adj, Finset.card_filter]
  convert h2 using 1
  all_goals rfl

/-- The count of the first `m` departures from `w` that go to `y`, written with the rotor at `w` (book lines 1633-1634: "rotors
are never reset", so the `j`th departure from `w` uses the rotor advanced `j` times). -/
theorem schr_soCnt_eq (ρ : G.RotorConfig (∅ : Set V)) (y w : V) [NeZero (G.deg w)] (m : ℕ) :
    G.soCnt ρ y w m = ∑ j ∈ Finset.range m,
      if G.head w (ρ ⟨w, by simp⟩ + ((j + 1 : ℕ) : Fin (G.deg w))) = y then 1 else 0 := by
  unfold soCnt soTau
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finRotate_iterate_eq]

/-- The number of the first `m` departures from a vertex whose rotor starts at `r0` that use the out-edge `i` (the `j`th
departure, `j < m`, uses the rotor advanced `j + 1` times; book lines 1633-1634, "rotors are never reset"). -/
def schrEdgeCnt {D : ℕ} [NeZero D] (r0 i : Fin D) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun j => r0 + ((j + 1 : ℕ) : Fin D) = i).card

/-- Among `D` consecutive positions the rotor takes every value once: the count of those satisfying `P` is the number of
values satisfying `P`. -/
theorem schr_window_gen {D : ℕ} [NeZero D] (P : Fin D → Prop) [DecidablePred P] (r0 : Fin D) (a : ℕ) :
    ((Finset.range D).filter fun j => P (r0 + ((a + j : ℕ) : Fin D))).card = (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Finset.sum_range (fun j => if P (r0 + ((a + j : ℕ) : Fin D)) then 1 else 0)]
  have h1 : ∀ j : Fin D, (r0 + ((a + (j : ℕ) : ℕ) : Fin D)) = (r0 + (a : Fin D)) + j := by
    intro j
    rw [Nat.cast_add, Fin.cast_val_eq_self, add_assoc]
  simp only [h1]
  have h2 := Equiv.sum_comp (Equiv.addLeft (r0 + (a : Fin D))) (fun i => if P i then 1 else 0)
  simp only [Equiv.coe_addLeft] at h2
  rw [Finset.card_filter]
  convert h2 using 1
  all_goals rfl

/-- `D` further departures use each out-edge once more. -/
theorem schr_edgeCnt_add {D : ℕ} [NeZero D] (r0 i : Fin D) (m : ℕ) :
    schrEdgeCnt r0 i (m + D) = schrEdgeCnt r0 i m + 1 := by
  have h := schr_window_gen (fun k : Fin D => k = i) r0 (m + 1)
  have h1 : (Finset.univ.filter fun k : Fin D => k = i).card = 1 := by simp [Finset.filter_eq']
  rw [h1, Finset.card_filter] at h
  unfold schrEdgeCnt
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_add]
  congr 1
  refine (Finset.sum_congr rfl fun j _ => ?_).trans h
  have : m + j + 1 = m + 1 + j := by omega
  rw [this]

/-- At most `D` departures use each out-edge at most once. -/
theorem schr_edgeCnt_le_one {D : ℕ} [NeZero D] (r0 i : Fin D) {m : ℕ} (hm : m ≤ D) : schrEdgeCnt r0 i m ≤ 1 := by
  have h := schr_edgeCnt_add r0 i 0
  have h0 : schrEdgeCnt r0 i 0 = 0 := by simp [schrEdgeCnt]
  rw [Nat.zero_add, h0] at h
  calc schrEdgeCnt r0 i m ≤ schrEdgeCnt r0 i D :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hm))
    _ = 1 := h

/-- Book `65beea4` lines 1633-1635: "Since rotors are never reset, each outgoing edge of `w` is used `N_n(w)/deg(w)` times up
to an error less than one": of the first `m` departures from a vertex of out-degree `D`, the number `e` that use a given
out-edge satisfies `|e - m/D| < 1`, written in `ℕ` as `D e < m + D` and `m < D (e + 1)`. -/
theorem schr_edgeCnt_bound {D : ℕ} [NeZero D] (r0 i : Fin D) (m : ℕ) :
    D * schrEdgeCnt r0 i m < m + D ∧ m < D * (schrEdgeCnt r0 i m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hD := NeZero.pos D
    by_cases hm : m < D
    · refine ⟨?_, by nlinarith [Nat.zero_le (D * schrEdgeCnt r0 i m)]⟩
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        have h0 : schrEdgeCnt r0 i 0 = 0 := by simp [schrEdgeCnt]
        rw [h0]
        omega
      · calc D * schrEdgeCnt r0 i m ≤ D * 1 := Nat.mul_le_mul_left _ (schr_edgeCnt_le_one r0 i hm.le)
          _ < m + D := by omega
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + D := ⟨m - D, by omega⟩
      have h1 := ih m' (by omega)
      rw [schr_edgeCnt_add]
      constructor <;> nlinarith [h1.1, h1.2]

/-- The departures from `w` to `y` are the uses of the `adj w y` out-edges of `w` with head `y`. -/
theorem schr_soCnt_eq_sum_edgeCnt (ρ : G.RotorConfig (∅ : Set V)) (y w : V) [NeZero (G.deg w)] (m : ℕ) :
    G.soCnt ρ y w m = ∑ i ∈ Finset.univ.filter (fun i : Fin (G.deg w) => G.head w i = y),
      schrEdgeCnt (ρ ⟨w, by simp⟩) i m := by
  rw [G.schr_soCnt_eq ρ y w m]
  unfold schrEdgeCnt
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_filter]

/-- `deg w` further departures from `w` use every out-edge of `w` once more (`schr_window`), so `adj w y` more of them go
to `y` (book lines 1633-1635). -/
theorem schr_soCnt_add_deg (ρ : G.RotorConfig (∅ : Set V)) (y w : V) [NeZero (G.deg w)] (m' : ℕ) :
    G.soCnt ρ y w (m' + G.deg w) = G.soCnt ρ y w m' + G.adj w y := by
  rw [G.schr_soCnt_eq ρ y w, G.schr_soCnt_eq ρ y w, Finset.sum_range_add]
  congr 1
  rw [← G.schr_window w y (ρ ⟨w, by simp⟩) (m' + 1), Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : m' + j + 1 = m' + 1 + j := by omega
  rw [this]

/-- `adj w y * m ≤ deg w * (soCnt + adj w y)`: the per-edge estimate `m < deg w (e + 1)` of `schr_edgeCnt_bound` (book
lines 1633-1635), summed over the `adj w y` edges from `w` to `y` (`schr_soCnt_eq_sum_edgeCnt`). -/
theorem schr_soCnt_lower (ρ : G.RotorConfig (∅ : Set V)) (y w : V) [NeZero (G.deg w)] (m : ℕ) :
    G.adj w y * m ≤ G.deg w * (G.soCnt ρ y w m + G.adj w y) := by
  rw [G.schr_soCnt_eq_sum_edgeCnt ρ y w m]
  set S := Finset.univ.filter (fun i : Fin (G.deg w) => G.head w i = y) with hSdef
  have hS : S.card = G.adj w y := rfl
  calc G.adj w y * m = ∑ i ∈ S, m := by rw [Finset.sum_const, smul_eq_mul, hS]
    _ ≤ ∑ i ∈ S, G.deg w * (schrEdgeCnt (ρ ⟨w, by simp⟩) i m + 1) :=
        Finset.sum_le_sum fun i _ => (schr_edgeCnt_bound _ i m).2.le
    _ = G.deg w * (∑ i ∈ S, schrEdgeCnt (ρ ⟨w, by simp⟩) i m + G.adj w y) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hS]

/-- `deg w * soCnt ≤ adj w y * m + deg w * adj w y`: the per-edge estimate `deg w · e < m + deg w` of `schr_edgeCnt_bound`
(book lines 1633-1635), summed over the `adj w y` edges from `w` to `y` (`schr_soCnt_eq_sum_edgeCnt`). -/
theorem schr_soCnt_upper (ρ : G.RotorConfig (∅ : Set V)) (y w : V) [NeZero (G.deg w)] (m : ℕ) :
    G.deg w * G.soCnt ρ y w m ≤ G.adj w y * m + G.deg w * G.adj w y := by
  rw [G.schr_soCnt_eq_sum_edgeCnt ρ y w m]
  set S := Finset.univ.filter (fun i : Fin (G.deg w) => G.head w i = y) with hSdef
  have hS : S.card = G.adj w y := rfl
  rw [Finset.mul_sum]
  calc ∑ i ∈ S, G.deg w * schrEdgeCnt (ρ ⟨w, by simp⟩) i m ≤ ∑ i ∈ S, (m + G.deg w) :=
        Finset.sum_le_sum fun i _ => (schr_edgeCnt_bound _ i m).1.le
    _ = G.adj w y * m + G.deg w * G.adj w y := by
        rw [Finset.sum_const, smul_eq_mul, hS]
        ring

/-- `p(w, v)`, the transition probability of simple random walk, in `ℝ≥0∞` (book line 1632). -/
noncomputable def pE (x y : V) : ℝ≥0∞ := (G.adj x y : ℝ≥0∞) * (G.deg x : ℝ≥0∞)⁻¹

theorem pE_ne_top {x : V} (hd : 0 < G.deg x) (y : V) : G.pE x y ≠ ⊤ := by
  unfold pE
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (by exact_mod_cast hd.ne'))

/-- The lower half of `schr_soCnt_bound`: `schr_soCnt_lower` divided by `deg w`. -/
theorem schr_soCnt_lower_ennreal (ρ : G.RotorConfig (∅ : Set V)) (y w : V) [NeZero (G.deg w)] (m : ℕ) :
    (m : ℝ≥0∞) * G.pE w y ≤ (G.soCnt ρ y w m : ℝ≥0∞) + (G.adj w y : ℝ≥0∞) := by
  have h := G.schr_soCnt_lower ρ y w m
  have hd0 : (G.deg w : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne (G.deg w))
  have hdt : (G.deg w : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h' : ((G.adj w y * m : ℕ) : ℝ≥0∞) ≤ ((G.deg w * (G.soCnt ρ y w m + G.adj w y) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast h
  push_cast at h'
  unfold pE
  calc (m : ℝ≥0∞) * ((G.adj w y : ℝ≥0∞) * (G.deg w : ℝ≥0∞)⁻¹)
      = ((G.adj w y : ℝ≥0∞) * m) * (G.deg w : ℝ≥0∞)⁻¹ := by ring
    _ ≤ ((G.deg w : ℝ≥0∞) * ((G.soCnt ρ y w m : ℝ≥0∞) + G.adj w y)) * (G.deg w : ℝ≥0∞)⁻¹ :=
        by gcongr
    _ = (G.soCnt ρ y w m : ℝ≥0∞) + G.adj w y := by
        rw [mul_comm (G.deg w : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hd0 hdt, mul_one]

/-- The upper half of `schr_soCnt_bound`: `schr_soCnt_upper` divided by `deg w`. -/
theorem schr_soCnt_upper_ennreal (ρ : G.RotorConfig (∅ : Set V)) (y w : V) [NeZero (G.deg w)] (m : ℕ) :
    (G.soCnt ρ y w m : ℝ≥0∞) ≤ (m : ℝ≥0∞) * G.pE w y + (G.adj w y : ℝ≥0∞) := by
  have h := G.schr_soCnt_upper ρ y w m
  have hd0 : (G.deg w : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne (G.deg w))
  have hdt : (G.deg w : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h' : ((G.deg w * G.soCnt ρ y w m : ℕ) : ℝ≥0∞) ≤ ((G.adj w y * m + G.deg w * G.adj w y : ℕ) : ℝ≥0∞) := by
    exact_mod_cast h
  push_cast at h'
  have hc : ∀ x : ℝ≥0∞, (G.deg w : ℝ≥0∞) * x * (G.deg w : ℝ≥0∞)⁻¹ = x := fun x => by
    rw [mul_comm (G.deg w : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hd0 hdt, mul_one]
  unfold pE
  calc (G.soCnt ρ y w m : ℝ≥0∞)
      = ((G.deg w : ℝ≥0∞) * G.soCnt ρ y w m) * (G.deg w : ℝ≥0∞)⁻¹ := (hc _).symm
    _ ≤ ((G.adj w y : ℝ≥0∞) * m + (G.deg w : ℝ≥0∞) * G.adj w y) * (G.deg w : ℝ≥0∞)⁻¹ := by gcongr
    _ = (m : ℝ≥0∞) * ((G.adj w y : ℝ≥0∞) * (G.deg w : ℝ≥0∞)⁻¹) + G.adj w y := by
        rw [add_mul, hc]; ring

/-- Book lines 1633-1635: "Since rotors are never reset, each outgoing edge of `w` is used `N_n(w)/deg(w)` times up to an error
less than one" (`schr_edgeCnt_bound`). Summed over the `adj w y` edges from `w` to `y`, with `m` departures from `w`
and `p(w, y) = adj w y / deg w`:
`|soCnt - m p(w, y)| ≤ adj w y`, written in `ℝ≥0∞` (which has no signed difference) as the two inequalities. -/
theorem schr_soCnt_bound (ρ : G.RotorConfig (∅ : Set V)) (y w : V) [NeZero (G.deg w)] (m : ℕ) :
    (m : ℝ≥0∞) * G.pE w y ≤ (G.soCnt ρ y w m : ℝ≥0∞) + (G.adj w y : ℝ≥0∞) ∧
      (G.soCnt ρ y w m : ℝ≥0∞) ≤ (m : ℝ≥0∞) * G.pE w y + (G.adj w y : ℝ≥0∞) :=
  ⟨G.schr_soCnt_lower_ennreal ρ y w m, G.schr_soCnt_upper_ennreal ρ y w m⟩

/-! ### The arrivals at `o` -/

/-- FILL (the count behind book lines 1629-1630, "The arrivals at `o` are the returns"): the arrivals at `o` up to time `t`
(the starting position at time `0` not counted), as `so_arrivals` for `y = o`. -/
theorem schr_arrivals_o (ρ ρ' : G.RotorConfig (∅ : Set V)) (a : V → ℕ)
    (hρ' : ∀ v : V, ρ' ⟨v, by simp⟩ = (finRotate (G.deg v))^[a v] (ρ ⟨v, by simp⟩)) (o : V)
    (F : Finset V) (hF : ∀ w, G.Adj w o → w ∈ F) (t : ℕ) :
    ∑ w ∈ F, G.soCnt ρ o w (a w + G.rotorOdometer ρ' o t w) + 1 =
      ∑ w ∈ F, G.soCnt ρ o w (a w) + G.rotorOdometer ρ' o t o +
        (if G.rotorWalk ρ' o t = o then 1 else 0) := by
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
    have hpt : ∀ w, G.soCnt ρ o w (a w + G.rotorOdometer ρ' o (t + 1) w) =
        G.soCnt ρ o w (a w + G.rotorOdometer ρ' o t w) +
          if (x = w ∧ G.rotorWalk ρ' o (t + 1) = o) then 1 else 0 := by
      intro w
      rw [hodo w]
      rcases eq_or_ne x w with rfl | hw
      · simp only [if_true, true_and]
        rw [← Nat.add_assoc, G.so_cnt_succ, ← hstep]
      · simp [hw]
    have hsum : ∑ w ∈ F, (if (x = w ∧ G.rotorWalk ρ' o (t + 1) = o) then 1 else 0) =
        if G.rotorWalk ρ' o (t + 1) = o then 1 else 0 := by
      by_cases hP : G.rotorWalk ρ' o (t + 1) = o
      · have hxF : x ∈ F := by
          apply hF
          rw [hstep] at hP
          exact ⟨_, hP⟩
        simp only [hP, and_true, if_true]
        rw [Finset.sum_ite_eq F x (fun _ => 1), if_pos hxF]
      · simp [hP]
    rw [hx] at ih
    rw [Finset.sum_congr rfl (fun w _ => hpt w), Finset.sum_add_distrib, hsum, hodo o]
    linarith

/-- FILL (the count behind book lines 1629-1630, "The arrivals at `o` are the returns"): for one particle of the infinite
experiment, the arrivals at `o` along the departures of the particle are one if it returns to `o`, none if it escapes. -/
theorem schr_particle_o (hc : G.IsStronglyConnected) (o : V) (ρ ρ' : G.RotorConfig (∅ : Set V)) (a : V → ℕ)
    (hρ' : ∀ v : V, ρ' ⟨v, by simp⟩ = (finRotate (G.deg v))^[a v] (ρ ⟨v, by simp⟩))
    (F : Finset V) (hF : ∀ w, G.Adj w o → w ∈ F) :
    ∑ w ∈ F, G.soCnt ρ o w (a w + (G.soDep {o} ρ' o w).toNat) =
      ∑ w ∈ F, G.soCnt ρ o w (a w) + (if G.stopTime {o} ρ' o = ⊤ then 0 else 1) := by
  have hoA : o ∈ ({o} : Set V) := rfl
  obtain ⟨T, hTs, hT, -⟩ := G.so_exists_T hc {o} o hoA ρ' (↑(insert o F) : Set V) (Finset.finite_toSet _)
  have hD : ∀ w ∈ insert o F, (G.soDep {o} ρ' o w).toNat = G.rotorOdometer ρ' o T w := by
    intro w hw
    rw [G.so_dep_eq {o} ρ' o w T hTs (fun r h1 h2 h3 => hT r h1 h2 (by rw [h3]; exact hw)), ENat.toNat_coe]
  have harr := G.schr_arrivals_o ρ ρ' a hρ' o F hF T
  rw [Finset.sum_congr rfl (fun w hw => congrArg (fun m => G.soCnt ρ o w (a w + m))
    (hD w (Finset.mem_insert_of_mem hw)))]
  have hpos : ((0 : ℕ) : ℕ∞) < G.stopTime {o} ρ' o := by
    simpa using G.so_lt_stopTime {o} ρ' o 0 (fun t h1 h2 => by omega)
  have hw0 : G.rotorWalk ρ' o 0 = o := rfl
  have hT1 : 1 ≤ T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    subst hT0
    exact hT 0 le_rfl hpos (by rw [hw0]; simp)
  have hno : ∀ r, 1 ≤ r → r < T → G.rotorWalk ρ' o r ≠ o := by
    intro r h1 h2 h3
    have := G.so_stopTime_le {o} ρ' o r h1 (by rw [h3]; exact hoA)
    have h4 : (T : ℕ∞) ≤ G.stopTime {o} ρ' o := hTs
    have h5 : ((r + 1 : ℕ) : ℕ∞) ≤ T := by exact_mod_cast h2
    have h6 : ((r + 1 : ℕ) : ℕ∞) ≤ r := le_trans h5 (le_trans h4 this)
    have : (r + 1 : ℕ) ≤ r := by exact_mod_cast h6
    omega
  have hodo : G.rotorOdometer ρ' o T o = 1 := by
    rw [G.so_count_const ρ' o o 1 T hT1 (fun r h1 h2 => hno r h1 h2)]
    simp [rotorOdometer, Nat.count_succ, hw0]
  rw [hodo] at harr
  by_cases hs : G.stopTime {o} ρ' o = ⊤
  · have hne : G.rotorWalk ρ' o T ≠ o := fun h =>
      (G.so_stopTime_eq_top_iff {o} ρ' o).1 hs T hT1 (by rw [h]; exact hoA)
    rw [if_neg hne] at harr
    rw [if_pos hs]
    omega
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hs
    obtain ⟨hm1, hmA, -⟩ := G.so_stopTime_spec {o} ρ' o m hm.symm
    have hTm : T ≤ m := by rw [← hm] at hTs; exact_mod_cast hTs
    have hTeq : T = m := by
      by_contra hne
      have hlt : T ≤ m - 1 := by omega
      have hmem := hT (m - 1) hlt (by rw [← hm]; exact_mod_cast (by omega : m - 1 < m))
      apply hmem
      have hadj := G.adj_rotorWalk ρ' o (m - 1)
      rw [show m - 1 + 1 = m by omega] at hadj
      have : G.rotorWalk ρ' o m = o := hmA
      rw [this] at hadj
      exact_mod_cast Finset.mem_insert_of_mem (hF _ hadj)
    subst hTeq
    have hwo : G.rotorWalk ρ' o T = o := hmA
    rw [if_pos hwo] at harr
    rw [if_neg hs]
    omega

/-- FILL (behind book line 1630): `I(ρ, n) ≤ n`. -/
theorem schr_escapes_le (o : V) (ρ : G.RotorConfig (∅ : Set V)) (n : ℕ) : G.expEscapes o ρ n ≤ n := by
  classical
  unfold expEscapes
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- FILL (behind book line 1630): `I(ρ, k + 1)` is `I(ρ, k)` plus one if the particle `k + 1` escapes. -/
theorem schr_escapes_succ (o : V) (ρ : G.RotorConfig (∅ : Set V)) (k : ℕ) :
    G.expEscapes o ρ (k + 1) = G.expEscapes o ρ k +
      (if G.stopTime {o} (G.expRotors {o} o ρ k) o = ⊤ then 1 else 0) := by
  classical
  unfold expEscapes
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- Book lines 1629-1630, "The arrivals at `o` are the returns, so `Y_n(o) = n - I(ρ, n)`": the arrivals at `o` of the first
`k` particles are the particles that return, `∑_w #{departures from w to o} + I = k`. -/
theorem schr_exp_o (hc : G.IsStronglyConnected) (o : V) (ρ : G.RotorConfig (∅ : Set V))
    (F : Finset V) (hF : ∀ w, G.Adj w o → w ∈ F) (k : ℕ) :
    ∑ w ∈ F, G.soCnt ρ o w (G.expDepartures {o} o ρ k w).toNat + G.expEscapes o ρ k = k := by
  have hoA : o ∈ ({o} : Set V) := rfl
  induction k with
  | zero => simp [expDepartures, so_cnt_zero, expEscapes]
  | succ k ih =>
    have hp := G.schr_particle_o hc o ρ (G.expRotors {o} o ρ k) (fun v => (G.expDepartures {o} o ρ k v).toNat)
      (G.so_expRotors hc {o} o hoA ρ k).2 F hF
    simp only [G.so_toNat_succ hc {o} o hoA ρ k]
    rw [hp, G.schr_escapes_succ]
    split_ifs <;> omega

/-! ### The arrival inequality -/

/-- `N_n(v)`: the departures from `v` by the first `n` particles of the infinite experiment (book lines 1604-1605; finite by
lines 1627-1628). -/
noncomputable def schrN (o : V) (ρ : G.RotorConfig (∅ : Set V)) (n : ℕ) (v : V) : ℕ :=
  (G.expDepartures {o} o ρ n v).toNat

/-- `Y_n(v)`: the arrivals at `v` by the first `n` particles, excluding the initial placements (book lines 1626-1627), written
by the values of lines 1628-1630: `Y_n(v) = N_n(v)` for `v ≠ o` and `Y_n(o) = n - I(ρ, n)`; `schr_Y_eq` proves that this is the
count of the arrivals. -/
noncomputable def schrY (o : V) (ρ : G.RotorConfig (∅ : Set V)) (n : ℕ) (v : V) : ℕ :=
  if v = o then n - G.expEscapes o ρ n else G.schrN o ρ n v

/-- Book lines 1628-1629: "Each particle leaves `o` once", so `N_n(o) = n`. -/
theorem schrN_o (hc : G.IsStronglyConnected) (o : V) (ρ : G.RotorConfig (∅ : Set V)) (n : ℕ) :
    G.schrN o ρ n o = n := G.so_exp_self hc {o} o rfl ρ n

/-- Book lines 1626-1630: `Y_n(v)` is the count of the arrivals at `v`, that is, of the departures along the in-edges of `v`
(for `v ≠ o` this is `N_n(v) = Y_n(v)`, lines 1628-1629; for `v = o` it is `Y_n(o) = n - I(ρ, n)`, lines 1629-1630). -/
theorem schr_Y_eq (hc : G.IsStronglyConnected) (o : V) (ρ : G.RotorConfig (∅ : Set V)) (v : V) (F : Finset V)
    (hF : ∀ w, G.Adj w v → w ∈ F) (n : ℕ) :
    G.schrY o ρ n v = ∑ w ∈ F, G.soCnt ρ v w (G.schrN o ρ n w) := by
  by_cases hv : v = o
  · subst hv
    have := G.schr_exp_o hc v ρ F hF n
    unfold schrY schrN
    rw [if_pos rfl]
    omega
  · unfold schrY
    rw [if_neg hv]
    exact ((G.so_exp_arr hc {o} o rfl ρ v hv F hF n).2 (by simpa using hv)).symm

/-- Book lines 1635-1640: "Summing over incoming edges at `v` gives
`|Y_n(v) - n p(o, v) - ∑_{w ≠ o} Y_n(w) p(w, v)| ≤ indeg(v)`." Here `n p(o, v) + ∑_{w ≠ o} Y_n(w) p(w, v)` is the one sum
`∑_w N_n(w) p(w, v)` over a finite set `F` that contains the in-neighbours `w` of `v` (`N_n(o) = n`, `N_n(w) = Y_n(w)` for
`w ≠ o`, lines 1628-1629), `indeg(v)` is `∑_{w ∈ F} adj w v`, and the bound on the absolute value is written in `ℝ≥0∞` (which
has no signed difference) as the two inequalities. Each is the sum over `w ∈ F` of the matching half of `schr_soCnt_bound`. -/
theorem schr_arrival_ineq (hc : G.IsStronglyConnected) (hdeg : ∀ x, 0 < G.deg x) (o : V)
    (ρ : G.RotorConfig (∅ : Set V)) (v : V) (F : Finset V) (hF : ∀ w, G.Adj w v → w ∈ F) (n : ℕ) :
    ∑ w ∈ F, (G.schrN o ρ n w : ℝ≥0∞) * G.pE w v ≤
        (G.schrY o ρ n v : ℝ≥0∞) + ∑ w ∈ F, (G.adj w v : ℝ≥0∞) ∧
      (G.schrY o ρ n v : ℝ≥0∞) ≤
        ∑ w ∈ F, (G.schrN o ρ n w : ℝ≥0∞) * G.pE w v + ∑ w ∈ F, (G.adj w v : ℝ≥0∞) := by
  have hb : ∀ w, (G.schrN o ρ n w : ℝ≥0∞) * G.pE w v ≤
        (G.soCnt ρ v w (G.schrN o ρ n w) : ℝ≥0∞) + (G.adj w v : ℝ≥0∞) ∧
      (G.soCnt ρ v w (G.schrN o ρ n w) : ℝ≥0∞) ≤
        (G.schrN o ρ n w : ℝ≥0∞) * G.pE w v + (G.adj w v : ℝ≥0∞) := fun w =>
    haveI : NeZero (G.deg w) := ⟨(hdeg w).ne'⟩
    G.schr_soCnt_bound ρ v w (G.schrN o ρ n w)
  rw [G.schr_Y_eq hc o ρ v F hF n]
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum fun w _ => (hb w).1, Finset.sum_le_sum fun w _ => (hb w).2⟩

/-! ### Simple random walk stopped at the first return -/

/-- `{X_k = v and k ≤ τ_o^+}` (book lines 1654-1656): the walk from `o` is at `v` at time `k` and has not returned to `o` at the times `1, …, k - 1`. -/
def schrS (o : V) (k : ℕ) (v : V) : Set (ℕ → ℝ) :=
  {ω | G.walkPath o ω k = v ∧ ∀ j, 1 ≤ j → j < k → G.walkPath o ω j ≠ o}

/-- `g_m(v) = ∑_{k=1}^m P_o{X_k = v and k ≤ τ_o^+}` (book lines 1654-1657). -/
noncomputable def schrG (o : V) (m : ℕ) (v : V) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range m, driverLaw (G.schrS o (k + 1) v)

omit [DecidableEq V] in
/-- FILL (measurability, behind the Markov property of book line 1660): the event `{X_j = c}` is measurable. -/
theorem schr_meas_walk (o c : V) (j : ℕ) : MeasurableSet {ω : ℕ → ℝ | G.walkPath o ω j = c} := by
  letI : MeasurableSpace V := ⊤
  exact (G.measurable_walkPath_apply o j) (MeasurableSpace.measurableSet_top : MeasurableSet {c})

omit [DecidableEq V] in
/-- FILL (measurability, behind the Markov property of book line 1660): the first `j` steps are among the first `k`. -/
theorem schr_driverSigma_mono {j k : ℕ} (h : j ≤ k) : driverSigma j ≤ driverSigma k := by
  refine Measurable.comap_le ?_
  refine @measurable_pi_lambda _ _ _ (driverSigma k) _ _ fun i => ?_
  have h1 : Measurable[driverSigma k] (fun ω : ℕ → ℝ => fun i : Fin k => ω i) :=
    comap_measurable (fun ω : ℕ → ℝ => fun i : Fin k => ω i)
  exact (measurable_pi_apply (⟨i, by omega⟩ : Fin k)).comp h1

omit [DecidableEq V] in
/-- FILL (measurability, behind the Markov property of book line 1660): the event `{X_k = v and k ≤ τ_o^+}` is determined by
the first `k` steps. -/
theorem schr_measS (o : V) (k : ℕ) (v : V) : MeasurableSet[driverSigma k] (G.schrS o k v) := by
  letI : MeasurableSpace V := ⊤
  have hj : ∀ j, j ≤ k → ∀ c : V, MeasurableSet[driverSigma k] {ω : ℕ → ℝ | G.walkPath o ω j = c} := by
    intro j hj c
    have := (G.measurable_walkPath_driverSigma o j).mono (schr_driverSigma_mono hj) le_rfl
    exact this (MeasurableSpace.measurableSet_top : MeasurableSet {c})
  have : G.schrS o k v = {ω | G.walkPath o ω k = v} ∩
      ⋂ j : ℕ, {ω : ℕ → ℝ | 1 ≤ j → j < k → G.walkPath o ω j ≠ o} := by
    ext ω
    simp [schrS]
  rw [this]
  refine (hj k le_rfl v).inter (@MeasurableSet.iInter _ _ (driverSigma k) _ _ fun j => ?_)
  by_cases h : 1 ≤ j ∧ j < k
  · have : {ω : ℕ → ℝ | 1 ≤ j → j < k → G.walkPath o ω j ≠ o} = {ω | G.walkPath o ω j = o}ᶜ := by
      ext ω; simp [h.1, h.2]
    rw [this]
    exact (hj j h.2.le o).compl
  · have : {ω : ℕ → ℝ | 1 ≤ j → j < k → G.walkPath o ω j ≠ o} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro h1 h2; exact absurd ⟨h1, h2⟩ h
    rw [this]
    exact @MeasurableSet.univ _ (driverSigma k)

omit [DecidableEq V] in
/-- FILL (measurability, behind the Markov property of book line 1660): the event `{X_k = v and k ≤ τ_o^+}` is measurable. -/
theorem schr_measS' (o : V) (k : ℕ) (v : V) : MeasurableSet (G.schrS o k v) :=
  walkSM_driverSigma_le k _ (schr_measS G o k v)

/-- Book line 1632, "`p(w, v)` the random-walk transition probability from `w` to `v`": one step of simple random walk from
`w` goes to `v` with probability `p(w, v) = adj(w, v) / deg(w)`. -/
theorem schr_stepTo_law (w v : V) (hd : 0 < G.deg w) :
    driverLaw {ω : ℕ → ℝ | G.stepTo w (ω 0) = v} = G.pE w v := by
  have hm : ∀ i : Fin (G.deg w), MeasurableSet {u : ℝ | G.stepIndex w hd u = i} := fun i =>
    walk1_measurable_stepIndex G w hd (measurableSet_singleton i)
  set I := Finset.univ.filter fun i : Fin (G.deg w) => G.head w i = v with hI
  have hset : {u : ℝ | G.stepTo w u = v} = ⋃ i ∈ I, {u | G.stepIndex w hd u = i} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, hI, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    rw [walk1_stepTo_eq G w hd u]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨i, hi, hu⟩ => hu ▸ hi⟩
  have hmeas : MeasurableSet {u : ℝ | G.stepTo w u = v} := by
    rw [hset]; exact Finset.measurableSet_biUnion _ fun i _ => hm i
  have hc : driverLaw.map (fun ω : ℕ → ℝ => ω 0) = stepLaw := by
    unfold driverLaw; exact Measure.infinitePi_map_eval _ 0
  have h1 : driverLaw {ω : ℕ → ℝ | G.stepTo w (ω 0) = v} = stepLaw {u : ℝ | G.stepTo w u = v} := by
    rw [← hc, Measure.map_apply (measurable_pi_apply 0) hmeas]; rfl
  rw [h1, hset, measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2 fun u h1 h2 => hij (h1.symm.trans h2))
    (fun i _ => hm i)]
  simp only [stepLaw_stepIndex_eq G w hd, Finset.sum_const, nsmul_eq_mul]
  unfold pE adj
  rfl

/-- Book line 1660, "The Markov property": the step at time `k` after an event of the first `k` steps. -/
theorem schr_markov_step (o w v : V) (k : ℕ) (hd : 0 < G.deg w) :
    driverLaw (G.schrS o k w ∩ {ω | G.walkPath o ω (k + 1) = v}) = driverLaw (G.schrS o k w) * G.pE w v := by
  have hB : MeasurableSet {ω : ℕ → ℝ | G.stepTo w (ω 0) = v} := by
    have : MeasurableSet {u : ℝ | G.stepTo w u = v} := measurableSet_stepTo_eq G w v
    exact (measurable_pi_apply (0 : ℕ) : Measurable fun ω : ℕ → ℝ => ω 0) this
  have hset : G.schrS o k w ∩ {ω | G.walkPath o ω (k + 1) = v} =
      G.schrS o k w ∩ shiftDrivers k ⁻¹' {ω : ℕ → ℝ | G.stepTo w (ω 0) = v} := by
    ext ω
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have h2' : G.walkPath o ω (k + 1) = v := h2
      have : G.walkPath o ω (k + 1) = G.stepTo (G.walkPath o ω k) (ω k) := rfl
      rw [this, h1.1] at h2'
      exact h2'
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have h2' : G.stepTo w (ω k) = v := h2
      have : G.walkPath o ω (k + 1) = G.stepTo (G.walkPath o ω k) (ω k) := rfl
      show G.walkPath o ω (k + 1) = v
      rw [this, h1.1]
      exact h2'

  rw [hset, driverLaw_inter_preimage_shiftDrivers k _ (schr_measS G o k w) _ hB, G.schr_stepTo_law w v hd]

/-- Book lines 1659-1660, "For `k ≥ 2`, an arrival at time `k ≤ τ_o^+` comes from `w ≠ o`. The Markov property therefore
gives", for the events: `P{X_{k+1} = v, k + 1 ≤ τ} = ∑_{w ≠ o} P{X_k = w, k ≤ τ} p(w, v)`, `k ≥ 1`. -/
theorem schr_recursion_step (hdeg : ∀ x, 0 < G.deg x) (o v : V) (F : Finset V) (hF : ∀ w, G.Adj w v → w ∈ F)
    (k : ℕ) (hk : 1 ≤ k) :
    driverLaw (G.schrS o (k + 1) v) = ∑ w ∈ F.erase o, driverLaw (G.schrS o k w) * G.pE w v := by
  have hset : G.schrS o (k + 1) v = ⋃ w ∈ F.erase o, (G.schrS o k w ∩ {ω | G.walkPath o ω (k + 1) = v}) := by
    ext ω
    simp only [schrS, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_erase, exists_prop]
    constructor
    · rintro ⟨hv, hj⟩
      have hwo : G.walkPath o ω k ≠ o := hj k hk (Nat.lt_succ_self k)
      have hadj : G.Adj (G.walkPath o ω k) v := by
        refine ⟨G.stepIndex _ (hdeg _) (ω k), ?_⟩
        have : G.walkPath o ω (k + 1) = G.stepTo (G.walkPath o ω k) (ω k) := rfl
        rw [← hv, this]
        exact (walk1_stepTo_eq G _ (hdeg _) (ω k)).symm
      exact ⟨_, ⟨hwo, hF _ hadj⟩, ⟨rfl, fun j h1 h2 => hj j h1 (lt_trans h2 (Nat.lt_succ_self k))⟩, hv⟩
    · rintro ⟨w, ⟨hwo, hwF⟩, ⟨hw, hj⟩, hv⟩
      refine ⟨hv, fun j h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
      · exact hj j h1 h
      · subst h; rw [hw]; exact hwo
  rw [hset, measure_biUnion_finset ?_ ?_]
  · exact Finset.sum_congr rfl fun w _ => G.schr_markov_step o w v k (hdeg w)
  · intro w1 _ w2 _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
    exact h1.1.1.symm.trans h2.1.1
  · exact fun w _ => (schr_measS' G o k w).inter (schr_meas_walk G o v (k + 1))

/-- The term `k = 1` of `g_{m+1}(v)` is `p(o, v)` (book lines 1660-1665). -/
theorem schrS_one (hdeg : ∀ x, 0 < G.deg x) (o v : V) : driverLaw (G.schrS o 1 v) = G.pE o v := by
  have : G.schrS o 1 v = {ω : ℕ → ℝ | G.stepTo o (ω 0) = v} := by
    ext ω
    simp only [schrS, Set.mem_setOf_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, fun j h1 h2 => by omega⟩⟩
  rw [this, G.schr_stepTo_law o v (hdeg o)]

/-- The recurrence `g_{m+1}(v) = p(o, v) + ∑_{w ≠ o} g_m(w) p(w, v)` (book lines 1660-1665), with the term `w = o` written as
`1 * p(o, v)`. -/
theorem schr_G_succ (hdeg : ∀ x, 0 < G.deg x) (o v : V) (F : Finset V) (hF : ∀ w, G.Adj w v → w ∈ F)
    (hoF : o ∈ F) (m : ℕ) :
    G.schrG o (m + 1) v = ∑ w ∈ F, (if w = o then 1 else G.schrG o m w) * G.pE w v := by
  rw [← Finset.add_sum_erase F _ hoF]
  have h1 : ∑ w ∈ F.erase o, (if w = o then (1 : ℝ≥0∞) else G.schrG o m w) * G.pE w v =
      ∑ w ∈ F.erase o, G.schrG o m w * G.pE w v :=
    Finset.sum_congr rfl fun w hw => by rw [if_neg (Finset.ne_of_mem_erase hw)]
  rw [h1, if_pos rfl, one_mul]
  unfold schrG
  rw [Finset.sum_range_succ', schrS_one G hdeg, add_comm]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ => G.schr_recursion_step hdeg o v F hF (k + 1) (by omega)]

/-- The event `{τ_o^+ ≤ m}` (book line 1677), with `τ_o^+ = inf{k ≥ 1 : X_k = o}` (line 1654). -/
def schrR (o : V) (m : ℕ) : Set (ℕ → ℝ) := {ω | ∃ k, 1 ≤ k ∧ k ≤ m ∧ G.walkPath o ω k = o}

omit [DecidableEq V] in
/-- FILL (book lines 1675-1677, printed without proof): `g_m(o) = P_o{τ_o^+ ≤ m}`, the events `{X_k = o and k ≤ τ_o^+}`,
`1 ≤ k ≤ m`, being disjoint with union `{τ_o^+ ≤ m}`. -/
theorem schr_G_o (o : V) (m : ℕ) : G.schrG o m o = driverLaw (G.schrR o m) := by
  induction m with
  | zero =>
    have : G.schrR o 0 = ∅ := by
      ext ω; simp only [schrR, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, h1, h2, -⟩; omega
    simp [schrG, this]
  | succ m ih =>
    have hU : G.schrR o (m + 1) = G.schrR o m ∪ G.schrS o (m + 1) o := by
      ext ω
      simp only [schrR, schrS, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro ⟨k, h1, h2, h3⟩
        by_cases hex : ∃ j, 1 ≤ j ∧ j ≤ m ∧ G.walkPath o ω j = o
        · exact Or.inl hex
        · right
          have hk : k = m + 1 := by
            by_contra hne
            exact hex ⟨k, h1, by omega, h3⟩
          subst hk
          exact ⟨h3, fun j hj1 hj2 hjo => hex ⟨j, hj1, by omega, hjo⟩⟩
      · rintro (⟨k, h1, h2, h3⟩ | ⟨h1, -⟩)
        · exact ⟨k, h1, by omega, h3⟩
        · exact ⟨m + 1, by omega, le_rfl, h1⟩
    have hD : Disjoint (G.schrR o m) (G.schrS o (m + 1) o) := by
      refine Set.disjoint_left.2 fun ω ⟨k, h1, h2, h3⟩ hS => ?_
      exact hS.2 k h1 (by omega) h3
    rw [hU, measure_union hD (schr_measS' G o (m + 1) o), ← ih]
    unfold schrG
    rw [Finset.sum_range_succ]

/-! ### Lower limits -/

open Filter in
/-- Book line 1643: the lower limit of a sum is at least the sum of the lower limits (in `ℝ≥0∞`), for two terms. -/
theorem schr_liminf_add_le (f g : ℕ → ℝ≥0∞) :
    liminf f atTop + liminf g atTop ≤ liminf (fun n => f n + g n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat]
  have hmono : ∀ u : ℕ → ℝ≥0∞, Monotone fun n => ⨅ i ≥ n, u i := fun u n m h =>
    le_iInf₂ fun i hi => iInf₂_le i (h.trans hi)
  rw [ENNReal.iSup_add_iSup_of_monotone (hmono f) (hmono g)]
  refine iSup_mono fun n => ?_
  refine le_iInf₂ fun i hi => ?_
  exact add_le_add (iInf₂_le i hi) (iInf₂_le i hi)

open Filter in
/-- Book line 1643: "the lower limit of a finite sum is at least the sum of its lower limits". -/
theorem schr_sum_liminf_le {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, liminf (f i) atTop ≤ liminf (fun n => ∑ i ∈ s, f i n) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc liminf (f a) atTop + ∑ i ∈ s, liminf (f i) atTop
        ≤ liminf (f a) atTop + liminf (fun n => ∑ i ∈ s, f i n) atTop := add_le_add le_rfl ih
      _ ≤ liminf (fun n => f a n + ∑ i ∈ s, f i n) atTop := schr_liminf_add_le _ _
      _ = liminf (fun n => ∑ i ∈ insert a s, f i n) atTop := by
        congr 1
        funext n
        simp [Finset.sum_insert ha]

open Filter in
/-- `α(v) = liminf Y_n(v) / n` (book lines 1641-1642). -/
noncomputable def schrα (o : V) (ρ : G.RotorConfig (∅ : Set V)) (v : V) : ℝ≥0∞ :=
  liminf (fun n : ℕ => (G.schrY o ρ n v : ℝ≥0∞) / n) atTop

open Filter in
/-- `liminf N_n(v) / n`: this is `α(v)` for `v ≠ o` and `1` for `v = o` (`N_n(o) = n`, `N_n(v) = Y_n(v)`, book lines
1628-1629). -/
noncomputable def schrβ (o : V) (ρ : G.RotorConfig (∅ : Set V)) (v : V) : ℝ≥0∞ :=
  liminf (fun n : ℕ => (G.schrN o ρ n v : ℝ≥0∞) / n) atTop

theorem schrβ_o (hc : G.IsStronglyConnected) (o : V) (ρ : G.RotorConfig (∅ : Set V)) : G.schrβ o ρ o = 1 := by
  unfold schrβ
  have : (fun n : ℕ => (G.schrN o ρ n o : ℝ≥0∞) / n) =ᶠ[Filter.atTop] fun _ => 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [G.schrN_o hc o ρ n]
    exact ENNReal.div_self (by exact_mod_cast (by omega : n ≠ 0)) (ENNReal.natCast_ne_top n)
  rw [Filter.liminf_congr this, Filter.liminf_const]

theorem schrβ_of_ne (o : V) (ρ : G.RotorConfig (∅ : Set V)) {v : V} (hv : v ≠ o) : G.schrβ o ρ v = G.schrα o ρ v := by
  unfold schrβ schrα schrY
  simp [hv]

/-- Book lines 1643-1651, `(eq:rotor-arrival-inequality)`: `α(v) ≥ p(o, v) + ∑_{w ≠ o} α(w) p(w, v)`, with `β(o) = 1`; from
the two-sided bound `schr_arrival_ineq` divided by `n` (the half of it that bounds `Y_n(v)` from below). -/
theorem schr_alpha_ineq (hc : G.IsStronglyConnected) (hdeg : ∀ x, 0 < G.deg x) (o : V)
    (ρ : G.RotorConfig (∅ : Set V)) (v : V) (F : Finset V) (hF : ∀ w, G.Adj w v → w ∈ F) :
    ∑ w ∈ F, G.schrβ o ρ w * G.pE w v ≤ G.schrα o ρ v := by
  set B : ℝ≥0∞ := ∑ w ∈ F, (G.adj w v : ℝ≥0∞) with hB
  have hBt : B ≠ ⊤ := ENNReal.sum_ne_top.2 fun w _ => ENNReal.natCast_ne_top _
  have step : ∀ n : ℕ, ∑ w ∈ F, ((G.schrN o ρ n w : ℝ≥0∞) / n) * G.pE w v ≤
      (G.schrY o ρ n v : ℝ≥0∞) / n + B / n := by
    intro n
    have h := (G.schr_arrival_ineq hc hdeg o ρ v F hF n).1
    have h1 : ∑ w ∈ F, ((G.schrN o ρ n w : ℝ≥0∞) / n) * G.pE w v =
        (∑ w ∈ F, (G.schrN o ρ n w : ℝ≥0∞) * G.pE w v) * (n : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [ENNReal.div_eq_inv_mul]; ring
    rw [h1, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    calc (∑ w ∈ F, (G.schrN o ρ n w : ℝ≥0∞) * G.pE w v) * (n : ℝ≥0∞)⁻¹
        ≤ ((G.schrY o ρ n v : ℝ≥0∞) + B) * (n : ℝ≥0∞)⁻¹ := by gcongr
      _ = _ := by ring
  have hlim : Filter.Tendsto (fun n : ℕ => B / n) Filter.atTop (nhds 0) := by
    have := ENNReal.Tendsto.const_mul (a := B) ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hBt)
    simpa [ENNReal.div_eq_inv_mul, mul_comm] using this
  calc ∑ w ∈ F, G.schrβ o ρ w * G.pE w v
      = ∑ w ∈ F, Filter.liminf (fun n : ℕ => ((G.schrN o ρ n w : ℝ≥0∞) / n) * G.pE w v) Filter.atTop := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [ENNReal.liminf_mul_const_of_ne_top (G.pE_ne_top (hdeg w) v), mul_comm]
        rfl
    _ ≤ Filter.liminf (fun n : ℕ => ∑ w ∈ F, ((G.schrN o ρ n w : ℝ≥0∞) / n) * G.pE w v) Filter.atTop :=
        schr_sum_liminf_le F _
    _ ≤ Filter.liminf (fun n : ℕ => (G.schrY o ρ n v : ℝ≥0∞) / n + B / n) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall step)
    _ = G.schrα o ρ v := ENNReal.liminf_add_of_right_tendsto_zero hlim (fun n : ℕ => (G.schrY o ρ n v : ℝ≥0∞) / n)

/-- `α ≥ g_m` for every `m` (book lines 1667-1668, "induction using this recurrence and
`(eq:rotor-arrival-inequality)`"). -/
theorem schr_alpha_ge_G (hc : G.IsStronglyConnected) (hlf : G.IsLocallyFinite) (hdeg : ∀ x, 0 < G.deg x) (o : V)
    (ρ : G.RotorConfig (∅ : Set V)) (m : ℕ) : ∀ v, G.schrG o m v ≤ G.schrα o ρ v := by
  induction m with
  | zero => intro v; simp [schrG]
  | succ m ih =>
    intro v
    obtain ⟨F0, hF0⟩ := G.so_inF hlf v
    have hF : ∀ w, G.Adj w v → w ∈ insert o F0 := fun w hw => Finset.mem_insert_of_mem (hF0 w hw)
    rw [G.schr_G_succ hdeg o v (insert o F0) hF (Finset.mem_insert_self _ _) m]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) (G.schr_alpha_ineq hc hdeg o ρ v (insert o F0) hF)
    gcongr
    by_cases hw : w = o
    · subst hw; simp [G.schrβ_o hc]
    · rw [if_neg hw, G.schrβ_of_ne o ρ hw]; exact ih w

/-- At `v = o`: `1 - limsup I / n = α(o) ≥ g_m(o) = P{τ_o^+ ≤ m}` (book lines 1669-1679). -/
theorem schr_limsup_le (hc : G.IsStronglyConnected) (hlf : G.IsLocallyFinite) (hdeg : ∀ x, 0 < G.deg x) (o : V)
    (ρ : G.RotorConfig (∅ : Set V)) (m : ℕ) :
    Filter.limsup (fun n : ℕ => (G.expEscapes o ρ n : ℝ≥0∞) / n) Filter.atTop ≤ 1 - driverLaw (G.schrR o m) := by
  have e : (fun n : ℕ => (G.expEscapes o ρ n : ℝ≥0∞) / n) =ᶠ[Filter.atTop]
      fun n : ℕ => 1 - (G.schrY o ρ n o : ℝ≥0∞) / n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hI := G.schr_escapes_le o ρ n
    have hY : G.schrY o ρ n o = n - G.expEscapes o ρ n := by unfold schrY; rw [if_pos rfl]
    rw [hY]
    refine ENNReal.eq_sub_of_add_eq ?_ ?_
    · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn0
    · rw [ENNReal.div_add_div_same, ← Nat.cast_add, Nat.add_sub_cancel' hI]
      exact ENNReal.div_self hn0 (ENNReal.natCast_ne_top n)
  rw [Filter.limsup_congr e, ENNReal.limsup_const_sub _ _ ENNReal.one_ne_top]
  refine tsub_le_tsub_left ?_ 1
  rw [← G.schr_G_o o m]
  exact G.schr_alpha_ge_G hc hlf hdeg o ρ m o

/-- `t.schramm-rotor-bound` (book lines 1607-1620): `limsup I(ρ, n) / n ≤ P_o{X_k ≠ o for every k ≥ 1}`; the last step is
lines 1680-1681, continuity of probability along the increasing events `{τ_o^+ ≤ m}`. -/
theorem schramm_rotor_bound (hc : G.IsStronglyConnected) [Nontrivial V] (hlf : G.IsLocallyFinite) (o : V)
    (ρ : G.RotorConfig (∅ : Set V)) :
    Filter.limsup (fun n : ℕ => (G.expEscapes o ρ n : ℝ≥0∞) / n) Filter.atTop ≤
      driverLaw {ω | ∀ k, 1 ≤ k → G.walkPath o ω k ≠ o} := by
  have hdeg : ∀ x, 0 < G.deg x := G.one_le_deg_of_isStronglyConnected hc
  have hset : {ω : ℕ → ℝ | ∀ k, 1 ≤ k → G.walkPath o ω k ≠ o} = (⋃ m, G.schrR o m)ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, schrR, not_exists, not_and]
    constructor
    · intro h m k h1 _ h3; exact h k h1 h3
    · intro h k h1 h3; exact h k k h1 le_rfl h3
  have hmeas : MeasurableSet (⋃ m, G.schrR o m) := by
    have : (⋃ m, G.schrR o m) = ⋃ k : ℕ, ⋃ (_ : 1 ≤ k), {ω : ℕ → ℝ | G.walkPath o ω k = o} := by
      ext ω
      simp only [Set.mem_iUnion, schrR, Set.mem_setOf_eq, exists_prop]
      constructor
      · rintro ⟨m, k, h1, _, h3⟩; exact ⟨k, h1, h3⟩
      · rintro ⟨k, h1, h3⟩; exact ⟨k, k, h1, le_rfl, h3⟩
    rw [this]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => schr_meas_walk G o o k
  have hmono : Monotone (G.schrR o) := by
    refine monotone_nat_of_le_succ fun m ω => ?_
    rintro ⟨k, h1, h2, h3⟩
    exact ⟨k, h1, by omega, h3⟩
  rw [hset, prob_compl_eq_one_sub hmeas, hmono.measure_iUnion, ENNReal.sub_iSup ENNReal.one_ne_top]
  exact le_iInf fun m => G.schr_limsup_le hc hlf hdeg o ρ m

end Digraph

end LaplacianGrowth
