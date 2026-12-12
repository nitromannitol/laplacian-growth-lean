import LaplacianGrowth.Rotor.CircuitGrowth

/-!
# The length of a circuit (`p.circuit-time`)

`chapter-rotor-basic.tex`, statement lines 1007-1021, proof lines 1023-1028: the length `T(n+1) - T(n)` of the `(n+1)`st circuit is its number of
departures; it has exactly `deg x` departures from each `x ∈ A_n`, at most `deg x` from each `x ∈ A_{n+1}`, and none from
other vertices.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- A complete circuit visits finitely many vertices. -/
theorem circuitRange_finite (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n : ℕ) (hT : G.circuitTime ρ o n < ⊤) :
    (G.circuitRange ρ o n).Finite := by
  cases n with
  | zero => exact Set.finite_singleton o
  | succ m =>
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hT.ne
    refine (Finset.finite_toSet ((Finset.range (t + 1)).image (G.rotorWalk ρ o))).subset ?_
    rintro x ⟨r, _, hrt, hx⟩
    rw [← ht] at hrt
    have hr : r ≤ t := by exact_mod_cast hrt
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨r, Finset.mem_range.2 (by omega), hx⟩)

/-- A time `r` with `T(n) ≤ r ≤ T(n+1)` puts `X_r` into the `(n+1)`st circuit range. -/
theorem circTime_walk_mem_range (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n r : ℕ)
    (h1 : G.circuitTime ρ o n ≤ r) (h2 : (r : ℕ∞) ≤ G.circuitTime ρ o (n + 1)) :
    G.rotorWalk ρ o r ∈ G.circuitRange ρ o (n + 1) := by
  have h : ∃ r' : ℕ, G.circuitTime ρ o n ≤ r' ∧ (r' : ℕ∞) ≤ G.circuitTime ρ o (n + 1) ∧
      G.rotorWalk ρ o r' = G.rotorWalk ρ o r := ⟨r, h1, h2, rfl⟩
  exact h

/-- A vertex outside the `(n+1)`st circuit range has no departures in that circuit. -/
theorem circTime_departures_eq_zero (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n : ℕ) (x : V)
    (hx : x ∉ G.circuitRange ρ o (n + 1)) : G.circuitDepartures ρ o (n + 1) x = 0 := by
  unfold circuitDepartures
  rw [Nat.add_sub_cancel, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro r ⟨h1, h2, h3⟩
  apply hx
  rw [← h3]
  exact G.circTime_walk_mem_range ρ o n r h1 h2.le

/-- A vertex with a departure in the `(n+1)`st circuit lies in its range. -/
theorem circTime_departures_support (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n : ℕ) (x : V)
    (hx : G.circuitDepartures ρ o (n + 1) x ≠ 0) : x ∈ G.circuitRange ρ o (n + 1) := by
  by_contra h
  exact hx (G.circTime_departures_eq_zero ρ o n x h)

/-- The departures of the `(n+1)`st circuit from `x` are the times `t ≤ r < s` (where `T(n) = t`, `T(n+1) = s`) with
`X_r = x`. -/
theorem circTime_departures_eq_card (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n t s : ℕ)
    (ht : G.circuitTime ρ o n = (t : ℕ∞)) (hs : G.circuitTime ρ o (n + 1) = (s : ℕ∞)) (x : V) :
    G.circuitDepartures ρ o (n + 1) x =
      (((Finset.Ico t s).filter (fun r => G.rotorWalk ρ o r = x)).card : ℕ∞) := by
  unfold circuitDepartures
  rw [Nat.add_sub_cancel, ht, hs, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext r
  simp [Finset.mem_Ico, and_assoc]

/-- A finite sum of a `ℕ∞`-valued function over a finite set containing its support is at most the finsum. -/
theorem circTime_sum_le_finsum (f : V → ℕ∞) (S : Finset V) (hS : Function.support f ⊆ ↑S) (F : Finset V) :
    ∑ x ∈ F, f x ≤ ∑ᶠ x, f x := by
  calc ∑ x ∈ F, f x ≤ ∑ x ∈ F ∪ S, f x := Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ᶠ x, f x :=
      (finsum_eq_sum_of_support_subset f (fun x hx => Finset.mem_coe.2
        (Finset.mem_union_right F (Finset.mem_coe.1 (hS hx))))).symm

/-- The length of a complete circuit is its number of departures, summed over the vertices (book line 1024). -/
theorem circuitTime_succ_sub_eq_finsum (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n : ℕ)
    (hT : G.circuitTime ρ o (n + 1) < ⊤) :
    G.circuitTime ρ o (n + 1) - G.circuitTime ρ o n = ∑ᶠ x, G.circuitDepartures ρ o (n + 1) x := by
  have hT0 : G.circuitTime ρ o n < ⊤ := lt_of_le_of_lt (G.circuitTime_mono ρ o (Nat.le_succ n)) hT
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hT0.ne
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp hT.ne
  rw [← ht, ← hs, ← ENat.coe_sub]
  have hsupp : Function.support (fun x => G.circuitDepartures ρ o (n + 1) x) ⊆
      ↑((Finset.Ico t s).image (G.rotorWalk ρ o)) := by
    intro x hx
    rw [Function.mem_support, G.circTime_departures_eq_card ρ o n t s ht.symm hs.symm x] at hx
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hx))
    rw [Finset.mem_filter] at hr
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨r, hr.1, hr.2⟩)
  rw [finsum_eq_sum_of_support_subset _ hsupp, ← Nat.card_Ico t s,
    Finset.card_eq_sum_card_fiberwise (f := G.rotorWalk ρ o) (t := (Finset.Ico t s).image (G.rotorWalk ρ o))
      (fun r hr => Finset.mem_image_of_mem _ (Finset.mem_coe.1 hr)), Nat.cast_sum]
  exact Finset.sum_congr rfl (fun x _ => (G.circTime_departures_eq_card ρ o n t s ht.symm hs.symm x).symm)

/-- `p.circuit-time` (line 1007; proof lines 1023-1028): lines 1025-1026, exactly `deg x` departures from each
`x ∈ A_n` (`l.circuit-growth`(ii), `circuitDepartures_succ_eq_of_mem`); lines 1026-1027, at most `deg x` from each
`x ∈ A_{n+1}` (`l.circuit-growth`(i), `circuitDepartures_le`) and none from other vertices
(`circTime_departures_support`). -/
theorem circuitTime_succ_sub_bounds (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (hall : ∀ n, G.circuitTime ρ o n < ⊤) (n : ℕ) :
    ((∑ᶠ x ∈ G.circuitRange ρ o n, G.deg x : ℕ) : ℕ∞) ≤ G.circuitTime ρ o (n + 1) - G.circuitTime ρ o n ∧
      G.circuitTime ρ o (n + 1) - G.circuitTime ρ o n ≤ ((∑ᶠ x ∈ G.circuitRange ρ o (n + 1), G.deg x : ℕ) : ℕ∞) := by
  have hT0 : G.circuitTime ρ o n < ⊤ := hall n
  have hT1 : G.circuitTime ρ o (n + 1) < ⊤ := hall (n + 1)
  have hfinA := G.circuitRange_finite ρ o n hT0
  have hfinB := G.circuitRange_finite ρ o (n + 1) hT1
  have hsupp : Function.support (fun x => G.circuitDepartures ρ o (n + 1) x) ⊆ ↑hfinB.toFinset := fun x hx =>
    Finset.mem_coe.2 ((hfinB.mem_toFinset).2 (G.circTime_departures_support ρ o n x (Function.mem_support.1 hx)))
  rw [G.circuitTime_succ_sub_eq_finsum ρ o n hT1]
  refine ⟨?_, ?_⟩
  · -- lower bound: exactly `deg x` departures from each `x ∈ A_n`, and the finsum dominates a finite partial sum
    rw [finsum_mem_eq_finite_toFinset_sum G.deg hfinA, Nat.cast_sum]
    calc ∑ x ∈ hfinA.toFinset, ((G.deg x : ℕ) : ℕ∞)
        = ∑ x ∈ hfinA.toFinset, G.circuitDepartures ρ o (n + 1) x :=
          Finset.sum_congr rfl (fun x hx =>
            (G.circuitDepartures_succ_eq_of_mem hE ρ o hdeg n hT1 x (hfinA.mem_toFinset.1 hx)).symm)
      _ ≤ ∑ᶠ x, G.circuitDepartures ρ o (n + 1) x :=
          circTime_sum_le_finsum _ _ hsupp _
  · -- upper bound: at most `deg x` departures from each `x`, and none outside `A_{n+1}`
    rw [finsum_mem_eq_finite_toFinset_sum G.deg hfinB, Nat.cast_sum]
    calc ∑ᶠ x, G.circuitDepartures ρ o (n + 1) x
        = ∑ x ∈ hfinB.toFinset, G.circuitDepartures ρ o (n + 1) x :=
          finsum_eq_sum_of_support_subset _ hsupp
      _ ≤ ∑ x ∈ hfinB.toFinset, ((G.deg x : ℕ) : ℕ∞) :=
          Finset.sum_le_sum (fun x _ => G.circuitDepartures_le hE ρ o hdeg (n + 1) (by omega) x)

end LaplacianGrowth.Digraph
