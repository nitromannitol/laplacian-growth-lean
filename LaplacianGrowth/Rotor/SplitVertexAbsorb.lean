import LaplacianGrowth.Rotor.SplitVertex
import LaplacianGrowth.Rotor.RowIdentity

/-!
# A full turn at a vertex, and first absorption in the split graph (proof of `l.rotor-recurrence-start-independent`)

`chapter-rotor-basic.tex`, lines 673-684. "First, let deg(x) particles take one step each. This leaves the rotor at x
unchanged, and one particle at each neighbor of x (including y)." And: when the two copies of `x` are identified, a route in
the split graph that is absorbed at the copy `none` of `x` is the walk in `G` up to its first visit to `x`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- A full turn at `v` leaves every rotor as it was. -/
theorem actuateList_replicate_deg_ρ {Z : Set V} (s : G.PRState Z) (v : {x : V // x ∉ Z}) :
    (G.actuateList s (List.replicate (G.deg v.1) v)).ρ = s.ρ := by
  funext u
  rw [actuateList_ρ]
  by_cases huv : u = v
  · rw [huv, List.count_replicate_self]
    haveI : NeZero (G.deg v.1) := ⟨(Fin.pos (s.ρ v)).ne'⟩
    rw [finRotate_iterate_eq, Fin.natCast_self, add_zero]
  · rw [List.count_eq_zero.2 (fun h => huv (List.eq_of_mem_replicate h)), Function.iterate_zero_apply]

open Classical in
/-- A full turn at `v` (legal when `v` holds at least `deg v` particles) sends one particle along each out-edge of `v`. -/
theorem actuateList_replicate_deg_σ {Z : Set V} (s : G.PRState Z) (v : {x : V // x ∉ Z}) (hv : G.deg v.1 ≤ s.σ v.1)
    (w : V) :
    ((G.actuateList s (List.replicate (G.deg v.1) v)).σ w : ℤ) =
      s.σ w - (if w = v.1 then (G.deg v.1 : ℤ) else 0) + (G.adj v.1 w : ℤ) := by
  have hleg : G.IsLegalAct s (List.replicate (G.deg v.1) v) := G.isLegalAct_replicate_of_le s v (G.deg v.1) hv
  rw [G.actuateList_replicate_σ s v (G.deg v.1) hleg w, G.nu_deg v (s.ρ v) w]

/-- In the split graph the source `some x` has an edge to `some y` for each out-neighbour `y ≠ x` of `x`. -/
theorem one_le_adj_splitAt (x y : V) (hxy : G.Adj x y) (hne : y ≠ x) : 1 ≤ (G.splitAt x).adj (some x) (some y) := by
  obtain ⟨i, hi⟩ := hxy
  have hne' : G.head x i ≠ x := by rw [hi]; exact hne
  unfold adj
  refine Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  show (if G.head x i = x then none else some (G.head x i)) = some y
  rw [if_neg hne', hi]

/-- If the split walk from `some v` (lifted rotors) first meets `Z` at time `n`, at the absorbing copy `none` of `x`, then
the walk in `G` from `v` first visits `x` after time `0` at time `n ≥ 1`, and the split walk is the lift of the walk in
`G`. -/
theorem walkStep_splitAt_first_absorb (x : V) {Z : Set (Option V)} (hZ : none ∈ Z) (ρ : G.RotorConfig (∅ : Set V))
    (v : V) (n : ℕ) (hn : ∀ k < n, ((G.splitAt x).walkStep^[k] (G.liftRotor x hZ ρ, some v)).2 ∉ Z)
    (hnone : ((G.splitAt x).walkStep^[n] (G.liftRotor x hZ ρ, some v)).2 = none) :
    1 ≤ n ∧ G.rotorWalk ρ v n = x ∧ (∀ k, 1 ≤ k → k < n → G.rotorWalk ρ v k ≠ x) ∧
      (G.splitAt x).walkStep^[n] (G.liftRotor x hZ ρ, some v) =
        (G.liftRotor x hZ (G.walkStep^[n] (ρ, v)).1, none) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Function.iterate_zero_apply] at hnone
    exact Option.some_ne_none v hnone
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- before time `m + 1` the split walk is the lift of the walk in `G`, and the walk has not reached `x`
  have key : ∀ k, k < m + 1 → (∀ j, 1 ≤ j → j ≤ k → G.rotorWalk ρ v j ≠ x) ∧
      (G.splitAt x).walkStep^[k] (G.liftRotor x hZ ρ, some v) =
        (G.liftRotor x hZ (G.walkStep^[k] (ρ, v)).1, some (G.rotorWalk ρ v k)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun j h1 h2 => absurd h2 (by omega), rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hkZ : some (G.rotorWalk ρ v k) ∉ Z := by
        have h := hn k (by omega)
        rw [ih2] at h
        exact h
      have hstep : (G.splitAt x).walkStep (G.liftRotor x hZ (G.walkStep^[k] (ρ, v)).1, some (G.rotorWalk ρ v k)) =
          (G.liftRotor x hZ (G.walkStep (G.walkStep^[k] (ρ, v))).1,
            if (G.walkStep (G.walkStep^[k] (ρ, v))).2 = x then none else some (G.walkStep (G.walkStep^[k] (ρ, v))).2) :=
        G.split_step x hZ (G.walkStep^[k] (ρ, v)) hkZ
      have hnext : (G.walkStep (G.walkStep^[k] (ρ, v))).2 = G.rotorWalk ρ v (k + 1) := by
        unfold rotorWalk
        rw [G.walkStep_iterate_succ' (ρ, v) k]
      -- the split walk at time `k + 1` is not absorbed (`hn (k+1)`), so the walk in `G` has not reached `x`
      have hax : (G.walkStep (G.walkStep^[k] (ρ, v))).2 ≠ x := by
        intro h
        apply hn (k + 1) hk
        rw [(G.splitAt x).walkStep_iterate_succ' _ k, ih2, hstep, if_pos h]
        exact hZ
      refine ⟨fun j h1 h2 => ?_, ?_⟩
      · rcases Nat.lt_or_ge j (k + 1) with hj | hj
        · exact ih1 j h1 (by omega)
        · obtain rfl : j = k + 1 := by omega
          rw [← hnext]
          exact hax
      · rw [(G.splitAt x).walkStep_iterate_succ' _ k, ih2, hstep, if_neg hax, hnext,
          G.walkStep_iterate_succ' (ρ, v) k]
  have hmZ : some (G.rotorWalk ρ v m) ∉ Z := by
    have h := hn m (by omega)
    rw [(key m (by omega)).2] at h
    exact h
  -- the last step: the split walk moves to `none` exactly when the walk in `G` reaches `x`
  have hfin : (G.splitAt x).walkStep^[m + 1] (G.liftRotor x hZ ρ, some v) =
      (G.liftRotor x hZ (G.walkStep (G.walkStep^[m] (ρ, v))).1,
        if (G.walkStep (G.walkStep^[m] (ρ, v))).2 = x then none else some (G.walkStep (G.walkStep^[m] (ρ, v))).2) := by
    rw [(G.splitAt x).walkStep_iterate_succ' _ m, (key m (by omega)).2]
    exact G.split_step x hZ (G.walkStep^[m] (ρ, v)) hmZ
  have hxm : (G.walkStep (G.walkStep^[m] (ρ, v))).2 = x := by
    by_contra hne
    rw [hfin, if_neg hne] at hnone
    exact Option.some_ne_none _ hnone
  have hxm' : G.rotorWalk ρ v (m + 1) = x := by
    unfold rotorWalk
    rw [G.walkStep_iterate_succ' (ρ, v) m]
    exact hxm
  refine ⟨by omega, hxm', fun k h1 h2 => (key k h2).1 k h1 le_rfl, ?_⟩
  rw [hfin, if_pos hxm, G.walkStep_iterate_succ' (ρ, v) m]

end LaplacianGrowth.Digraph
