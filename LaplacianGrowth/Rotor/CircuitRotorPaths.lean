import LaplacianGrowth.Rotor.Circuit
import LaplacianGrowth.Rotor.FirstRepeatedEdge
import LaplacianGrowth.Rotor.Routing
import LaplacianGrowth.Rotor.StartIndependentTools

/-!
# The rotors at visited vertices lead to the walker

`chapter-rotor-basic.tex`, lines 966-971 (proof of `l.circuit-growth` (ii)): at time `t`, the rotor at each vertex departed
before `t` points along the edge traversed most recently from it, and following these rotors leads to `X_t`, since the times
of the last departures from the successive vertices increase strictly until the path reaches `X_t`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- If `x` is departed at time `r < t` and not again before `t`, the rotor at `x` at time `t` points to `X_{r+1}`. -/
theorem rotorNext_rotorAt_of_last (ρ : G.RotorConfig (∅ : Set V)) (o : V) (r t : ℕ) (hrt : r < t)
    (hlast : ∀ r', r < r' → r' < t → G.rotorWalk ρ o r' ≠ G.rotorWalk ρ o r) :
    G.rotorNext (G.rotorAt ρ o t) (G.rotorWalk ρ o r) = G.rotorWalk ρ o (r + 1) := by
  have hx : G.rotorWalk ρ o r ∉ (∅ : Set V) := by simp
  -- no departure from `X_r` in `(r, t)`, so the count of departures from `X_r` stops at time `r + 1`
  have hcount : Nat.count (fun j => G.rotorWalk ρ o j = G.rotorWalk ρ o r) t =
      Nat.count (fun j => G.rotorWalk ρ o j = G.rotorWalk ρ o r) (r + 1) := by
    have h := orderA_count_const (fun j => G.rotorWalk ρ o j = G.rotorWalk ρ o r) (r + 1) (t - (r + 1))
      (fun j hj1 hj2 => hlast j (by omega) (by omega))
    rwa [show r + 1 + (t - (r + 1)) = t by omega] at h
  -- the step at time `r` leaves `X_r` along the rotor advanced once per earlier departure, counted through time `r`
  have hsucc : G.rotorWalk ρ o (r + 1) = G.head (G.rotorWalk ρ o r)
      ((finRotate (G.deg (G.rotorWalk ρ o r)))^[Nat.count (fun j => G.rotorWalk ρ o j = G.rotorWalk ρ o r) (r + 1)]
        (ρ ⟨G.rotorWalk ρ o r, by simp⟩)) := by
    rw [G.rotorWalk_succ_of_eq ρ o _ r rfl, Nat.count_eq_card_filter_range]
  unfold rotorNext
  rw [dif_pos hx]
  unfold rotorAt
  rw [hsucc, G.rotor_formula ρ o t _ hx, hcount]

/-- The last departure from a vertex departed at time `r < t`: the greatest time `L < t` at which the walk is at `X_r`. -/
theorem circPath_last_departure (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t r : ℕ) (hr : r < t) :
    ∃ L, r ≤ L ∧ L < t ∧ G.rotorWalk ρ o L = G.rotorWalk ρ o r ∧
      ∀ r', L < r' → r' < t → G.rotorWalk ρ o r' ≠ G.rotorWalk ρ o r := by
  have hle : r ≤ t - 1 := by omega
  refine ⟨Nat.findGreatest (fun j => G.rotorWalk ρ o j = G.rotorWalk ρ o r) (t - 1),
    Nat.le_findGreatest (P := fun j => G.rotorWalk ρ o j = G.rotorWalk ρ o r) hle rfl, ?_,
    Nat.findGreatest_spec (P := fun j => G.rotorWalk ρ o j = G.rotorWalk ρ o r) hle rfl, ?_⟩
  · have := Nat.findGreatest_le (P := fun j => G.rotorWalk ρ o j = G.rotorWalk ρ o r) (t - 1)
    omega
  · intro r' h1 h2 h3
    exact Nat.findGreatest_is_greatest h1 (by omega) h3

/-- Induction on `t - r`: from a departure at `r` that is the last one before `t`, following the rotors at time `t` leads to
`X_t`, since the next vertex's last departure is strictly later. -/
theorem circPath_rotorNext_key (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) :
    ∀ m r, r < t → t - r ≤ m → (∀ r', r < r' → r' < t → G.rotorWalk ρ o r' ≠ G.rotorWalk ρ o r) →
      ∃ k, (G.rotorNext (G.rotorAt ρ o t))^[k] (G.rotorWalk ρ o r) = G.rotorWalk ρ o t := by
  intro m
  induction m with
  | zero =>
    intro r hr hm _
    omega
  | succ m ih =>
    intro r hr hm hlast
    by_cases hr1 : r + 1 = t
    · refine ⟨1, ?_⟩
      rw [Function.iterate_one, G.rotorNext_rotorAt_of_last ρ o r t hr hlast, hr1]
    · obtain ⟨L, hrL, hLt, hLy, hLlast⟩ := G.circPath_last_departure ρ o t (r + 1) (by omega)
      have hL : ∀ r', L < r' → r' < t → G.rotorWalk ρ o r' ≠ G.rotorWalk ρ o L := by
        intro r' h1 h2
        rw [hLy]
        exact hLlast r' h1 h2
      obtain ⟨k, hk⟩ := ih L hLt (by omega) hL
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, G.rotorNext_rotorAt_of_last ρ o r t hr hlast, ← hLy]
      exact hk

/-- At time `t`, following the rotors from any vertex departed before `t` leads to `X_t`. -/
theorem exists_rotorNext_iterate_eq_rotorWalk (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) (x : V)
    (hx : ∃ r < t, G.rotorWalk ρ o r = x) : ∃ k, (G.rotorNext (G.rotorAt ρ o t))^[k] x = G.rotorWalk ρ o t := by
  obtain ⟨r, hr, hxr⟩ := hx
  obtain ⟨L, _, hLt, hLx, hLlast⟩ := G.circPath_last_departure ρ o t r hr
  have hL : ∀ r', L < r' → r' < t → G.rotorWalk ρ o r' ≠ G.rotorWalk ρ o L := by
    intro r' h1 h2
    rw [hLx]
    exact hLlast r' h1 h2
  obtain ⟨k, hk⟩ := G.circPath_rotorNext_key ρ o t (t - L) L hLt le_rfl hL
  refine ⟨k, ?_⟩
  subst hxr
  rw [← hLx]
  exact hk

end LaplacianGrowth.Digraph
