import LaplacianGrowth.Percolation.AnnulusCycleFrame

/-!
# Step 7 of the solution of `x.percolation-annulus-cycle`: an open cycle around the origin for `ℓ ≥ 32`

`chapter-solutions.tex` at 65beea4, lines 5262-5273 (part (d), Step 7, Figure `fig:annulus-frame`): four rectangles `R_1, ..., R_4` between the diamonds
`|u| + |v| = ℓ` and `|u| + |v| = 3ℓ`, the event `E` that each has an open crossing in its long direction, `P(E) ≥ c⁴` (parts (c) and (a)), and on `E` an open simple cycle
that surrounds the origin and satisfies `ℓ < |u| + |v| < 3ℓ` at all its points (`LatticeLayer` of `Percolation/HalfDualMap.lean`, in its coordinates).

The cycle is built as in lines 5271-5273: the squares `U` reached from the square centered at `z = (0, 1/2)` by chains of squares whose consecutive members share an edge not in the
union `W₀` of the four crossings; `U ⊆ R₀` by (P) (`no_mixed_path`); the edges `J` with exactly one adjacent square in `U` lie in `W₀` and have even degree at every vertex, so `J` is a union of edge-disjoint
simple cycles (`exists_cycle_decomposition`); the upward ray from `z` crosses `J` an odd number of times, hence some cycle of `J` an odd number of times; such a cycle surrounds `z` and the origin (`LatCycle.surrounds_of_odd`).

`latticeLayer_of_large` (Step 7 without the ray parity) is no longer used: `latticeLayer` is proved from `latticeLayer_odd_all`. It is kept.
-/

open MeasureTheory Finset

namespace LaplacianGrowth.Percolation

/-! ### The squares `U` and `U ⊆ R₀` (`chapter-solutions.tex` lines 5271-5273) -/

/-- A step of a chain of squares: consecutive squares share an edge not in `W₀`.  (The square with lower left vertex `(a, w)` is the dual vertex `(a, w)`, and the edge
shared by two adjacent squares is `dualCrossed`.) -/
def SStep (W0 : Edge → Prop) (s t : Vtx) : Prop := VAdj s t ∧ ¬ W0 (dualCrossed s t)

theorem SStep.symm {W0 : Edge → Prop} {s t : Vtx} (h : SStep W0 s t) : SStep W0 t s :=
  ⟨vadj_symm h.1, by rw [← dualCrossed_comm h.1]; exact h.2⟩

/-- The set `U` of squares reached from the square centered at `z = (0, 1/2)` (the square `(0, 0)`) by chains of squares whose consecutive members share an edge not in `W₀`. -/
def Usq (W0 : Edge → Prop) : Set Vtx := {s | Relation.ReflTransGen (SStep W0) (0, 0) s}

/-- The square `s` lies in `R₀ = [-b_u, b_u] × [-b_v, b_v]`. -/
def InSq (N : ℤ) (s : Vtx) : Prop := 1 - N ≤ s.1 ∧ s.1 ≤ N - 1 ∧ -N ≤ s.2 ∧ s.2 ≤ N - 1

/-- `W₀` contains the four long crossings of the rectangles `R₁, …, R₄` (`chapter-solutions.tex` line 5262, in the vertex coordinates `(a, w) = (u + 1/2, v)`). -/
structure FrameCrossings (W0 : Edge → Prop) (N ℓ : ℤ) : Prop where
  c1 : ∃ (k : ℕ) (ρ : ℕ → Vtx), (∀ i ≤ k, InRect (1 - N) N (ℓ + 2) N (ρ i)) ∧ (∀ i < k, VAdj (ρ i) (ρ (i + 1)) ∧ W0 (edgeOf (ρ i) (ρ (i + 1)))) ∧
    (ρ 0).1 = 1 - N ∧ (ρ k).1 = N
  c2 : ∃ (k : ℕ) (σ : ℕ → Vtx), (∀ i ≤ k, InRect (ℓ + 3) N (-N) N (σ i)) ∧ (∀ i < k, VAdj (σ i) (σ (i + 1)) ∧ W0 (edgeOf (σ i) (σ (i + 1)))) ∧
    (σ 0).2 = -N ∧ (σ k).2 = N
  c3 : ∃ (k : ℕ) (ρ : ℕ → Vtx), (∀ i ≤ k, InRect (1 - N) N (-N) (-(ℓ + 2)) (ρ i)) ∧ (∀ i < k, VAdj (ρ i) (ρ (i + 1)) ∧ W0 (edgeOf (ρ i) (ρ (i + 1)))) ∧
    (ρ 0).1 = 1 - N ∧ (ρ k).1 = N
  c4 : ∃ (k : ℕ) (σ : ℕ → Vtx), (∀ i ≤ k, InRect (1 - N) (-(ℓ + 2)) (-N) N (σ i)) ∧ (∀ i < k, VAdj (σ i) (σ (i + 1)) ∧ W0 (edgeOf (σ i) (σ (i + 1)))) ∧
    (σ 0).2 = -N ∧ (σ k).2 = N

theorem cross_of {W0 : Edge → Prop} {k m : ℕ} {π γ : ℕ → Vtx} (hπ : ∀ i < k, W0 (edgeOf (π i) (π (i + 1))))
    (hγ : ∀ i < m, SStep W0 (γ i) (γ (i + 1))) : ∀ i < m, ∀ j < k, edgeOf (π j) (π (j + 1)) ≠ dualCrossed (γ i) (γ (i + 1)) :=
  fun i hi j hj heq => (hγ i hi).2 (heq ▸ hπ j hj)

theorem rev_chain {W0 : Edge → Prop} {m : ℕ} {γ : ℕ → Vtx} (hγ : ∀ i < m, SStep W0 (γ i) (γ (i + 1))) :
    ∀ i < m, SStep W0 (γ (m - i)) (γ (m - (i + 1))) := by
  intro i hi
  have h := hγ (m - (i + 1)) (by omega)
  rw [show m - (i + 1) + 1 = m - i by omega] at h
  exact h.symm

section Exits

variable {W0 : Edge → Prop} {N ℓ : ℤ} {γ : ℕ → Vtx} {m : ℕ}

/-- The chain leaves `R₀` through the top: it then joins the bottom and the top of `R₁`, so it meets the crossing of `R₁`. -/
theorem exit_top (hN : ℓ + 3 ≤ N) (hℓ : 1 ≤ ℓ) (F : FrameCrossings W0 N ℓ) (h0 : γ 0 = (0, 0)) (hs : ∀ i < m + 1, SStep W0 (γ i) (γ (i + 1)))
    (hin : ∀ i ≤ m, InSq N (γ i)) (hrow : (γ (m + 1)).2 = N) (hcol : 1 - N ≤ (γ (m + 1)).1 ∧ (γ (m + 1)).1 ≤ N - 1) : False := by
  obtain ⟨k, ρ, hR, hρ, h1, h2⟩ := F.c1
  refine chain_H (a := 1 - N) (b := N) (c := ℓ + 2) (d := N) (by omega) hR (fun i hi => (hρ i hi).1) h1 h2 (m := m + 1) (γ := γ)
    (fun i hi => ?_) (fun i hi => (hs i hi).1) (by rw [h0]; simp only; omega) (by omega) (cross_of (fun i hi => (hρ i hi).2) hs)
  rcases Nat.lt_or_ge i (m + 1) with h | h
  · obtain ⟨a1, a2, -, -⟩ := hin i (by omega)
    omega
  · have : i = m + 1 := by omega
    subst this
    omega

theorem exit_bottom (hN : ℓ + 3 ≤ N) (hℓ : 1 ≤ ℓ) (F : FrameCrossings W0 N ℓ) (h0 : γ 0 = (0, 0)) (hs : ∀ i < m + 1, SStep W0 (γ i) (γ (i + 1)))
    (hin : ∀ i ≤ m, InSq N (γ i)) (hrow : (γ (m + 1)).2 = -N - 1) (hcol : 1 - N ≤ (γ (m + 1)).1 ∧ (γ (m + 1)).1 ≤ N - 1) : False := by
  obtain ⟨k, ρ, hR, hρ, h1, h2⟩ := F.c3
  refine chain_H (a := 1 - N) (b := N) (c := -N) (d := -(ℓ + 2)) (by omega) hR (fun i hi => (hρ i hi).1) h1 h2 (m := m + 1) (γ := fun t => γ (m + 1 - t))
    (fun i hi => ?_) (fun i hi => (rev_chain hs i hi).1) (by simp only [Nat.sub_zero]; omega) (by simp only [Nat.sub_self, h0]; omega)
    (cross_of (fun i hi => (hρ i hi).2) (fun i hi => rev_chain hs i hi))
  rcases Nat.eq_zero_or_pos (m + 1 - i) with h | h
  · rw [h, h0]; simp only; omega
  · rcases Nat.lt_or_ge (m + 1 - i) (m + 1) with h' | h'
    · obtain ⟨a1, a2, -, -⟩ := hin (m + 1 - i) (by omega)
      omega
    · have : m + 1 - i = m + 1 := by omega
      rw [this]; omega

theorem exit_right (hN : ℓ + 3 ≤ N) (hℓ : 1 ≤ ℓ) (F : FrameCrossings W0 N ℓ) (h0 : γ 0 = (0, 0)) (hs : ∀ i < m + 1, SStep W0 (γ i) (γ (i + 1)))
    (hin : ∀ i ≤ m, InSq N (γ i)) (hcol : (γ (m + 1)).1 = N) (hrow : -N ≤ (γ (m + 1)).2 ∧ (γ (m + 1)).2 ≤ N - 1) : False := by
  obtain ⟨k, σ, hR, hσ, h1, h2⟩ := F.c2
  refine chain_V (a := ℓ + 3) (b := N) (c := -N) (d := N) (by omega) hR (fun i hi => (hσ i hi).1) h1 h2 (m := m + 1) (γ := γ)
    (fun i hi => ?_) (fun i hi => (hs i hi).1) (by rw [h0]; simp only; omega) (by omega) (cross_of (fun i hi => (hσ i hi).2) hs)
  rcases Nat.lt_or_ge i (m + 1) with h | h
  · obtain ⟨-, -, a3, a4⟩ := hin i (by omega)
    omega
  · have : i = m + 1 := by omega
    subst this
    omega

theorem exit_left (hN : ℓ + 3 ≤ N) (hℓ : 1 ≤ ℓ) (F : FrameCrossings W0 N ℓ) (h0 : γ 0 = (0, 0)) (hs : ∀ i < m + 1, SStep W0 (γ i) (γ (i + 1)))
    (hin : ∀ i ≤ m, InSq N (γ i)) (hcol : (γ (m + 1)).1 = -N) (hrow : -N ≤ (γ (m + 1)).2 ∧ (γ (m + 1)).2 ≤ N - 1) : False := by
  obtain ⟨k, σ, hR, hσ, h1, h2⟩ := F.c4
  refine chain_V (a := 1 - N) (b := -(ℓ + 2)) (c := -N) (d := N) (by omega) hR (fun i hi => (hσ i hi).1) h1 h2 (m := m + 1) (γ := fun t => γ (m + 1 - t))
    (fun i hi => ?_) (fun i hi => (rev_chain hs i hi).1) (by simp only [Nat.sub_zero]; omega) (by simp only [Nat.sub_self, h0]; omega)
    (cross_of (fun i hi => (hσ i hi).2) (fun i hi => rev_chain hs i hi))
  rcases Nat.eq_zero_or_pos (m + 1 - i) with h | h
  · rw [h, h0]; simp only; omega
  · rcases Nat.lt_or_ge (m + 1 - i) (m + 1) with h' | h'
    · obtain ⟨-, -, a3, a4⟩ := hin (m + 1 - i) (by omega)
      omega
    · have : m + 1 - i = m + 1 := by omega
      rw [this]; omega

end Exits

/-- `U ⊆ R₀` (`chapter-solutions.tex` line 5271: "otherwise a chain of squares leaves `R₀`"). -/
theorem chain_in_R0 {W0 : Edge → Prop} {N ℓ : ℤ} (hℓ : 1 ≤ ℓ) (hN : ℓ + 3 ≤ N) (F : FrameCrossings W0 N ℓ) {γ : ℕ → Vtx} (h0 : γ 0 = (0, 0)) :
    ∀ m, (∀ i < m, SStep W0 (γ i) (γ (i + 1))) → ∀ i ≤ m, InSq N (γ i) := by
  intro m
  induction m with
  | zero =>
    intro _ i hi
    have : i = 0 := by omega
    subst this
    rw [h0]; simp only [InSq]; omega
  | succ m ih =>
    intro hs i hi
    have hin := ih (fun i hi => hs i (by omega))
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · exact hin i (by omega)
    · have : i = m + 1 := by omega
      subst this
      by_contra hout
      obtain ⟨b1, b2, b3, b4⟩ := hin m le_rfl
      have hadj := (hs m (by omega)).1
      simp only [VAdj] at hadj
      simp only [InSq] at hout
      have hcases : ((γ (m + 1)).1 = N ∧ -N ≤ (γ (m + 1)).2 ∧ (γ (m + 1)).2 ≤ N - 1) ∨
          ((γ (m + 1)).1 = -N ∧ -N ≤ (γ (m + 1)).2 ∧ (γ (m + 1)).2 ≤ N - 1) ∨
          ((γ (m + 1)).2 = N ∧ 1 - N ≤ (γ (m + 1)).1 ∧ (γ (m + 1)).1 ≤ N - 1) ∨
          ((γ (m + 1)).2 = -N - 1 ∧ 1 - N ≤ (γ (m + 1)).1 ∧ (γ (m + 1)).1 ≤ N - 1) := by omega
      rcases hcases with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · exact exit_right hN hℓ F h0 hs hin c1 ⟨c2, c3⟩
      · exact exit_left hN hℓ F h0 hs hin c1 ⟨c2, c3⟩
      · exact exit_top hN hℓ F h0 hs hin c1 ⟨c2, c3⟩
      · exact exit_bottom hN hℓ F h0 hs hin c1 ⟨c2, c3⟩

theorem Usq_subset {W0 : Edge → Prop} {N ℓ : ℤ} (hℓ : 1 ≤ ℓ) (hN : ℓ + 3 ≤ N) (F : FrameCrossings W0 N ℓ) {s : Vtx} (hs : s ∈ Usq W0) : InSq N s := by
  obtain ⟨k, γ, h0, hk, hstep⟩ := Sandpile.AccessibleSeq.exists_seq_of_reflTransGen hs
  have := chain_in_R0 hℓ hN F h0 k hstep k le_rfl
  rwa [hk] at this

/-! ### `J` is a union of edge-disjoint simple cycles (`chapter-solutions.tex` at 65beea4, line 5273)

"Every vertex has even degree in `J`, so `J` is a union of edge-disjoint simple cycles." The text does not prove the decomposition (FILL):
in a nonempty finite edge set with even degrees, a walk that never leaves a vertex along the edge it arrived by repeats a vertex, and the part
after the first repetition is a simple cycle (`exists_cycle_of_even`); removing its edges keeps every degree even (`degMod2_sdiff`), and
induction on the number of edges gives the decomposition (`exists_cycle_decomposition`). Degrees are counted modulo `2`. -/

/-- `v` is an endpoint of the edge `e`. -/
def Incident (v : Vtx) (e : Edge) : Prop := v = e.ends.1 ∨ v = e.ends.2

instance (v : Vtx) : DecidablePred (Incident v) := fun e => by unfold Incident; infer_instance

/-- The degree of the vertex `v` in the finite edge set `J`, modulo `2`. -/
def degMod2 (J : Finset Edge) (v : Vtx) : ZMod 2 := ∑ e ∈ J, if Incident v e then 1 else 0

theorem incident_edgeOf {u v : Vtx} (h : VAdj u v) (w : Vtx) : Incident w (edgeOf u v) ↔ w = u ∨ w = v := by
  unfold Incident
  rcases edgeOf_ends h with h' | h'
  · rw [h']
  · rw [h']
    exact or_comm

/-- The other endpoint of an edge at `v`. -/
theorem exists_other_end {v : Vtx} {e : Edge} (h : Incident v e) : ∃ w, VAdj v w ∧ edgeOf v w = e := by
  rcases h with rfl | rfl
  · exact ⟨e.ends.2, vadj_ends e, edgeOf_ends_self e⟩
  · exact ⟨e.ends.1, vadj_symm (vadj_ends e), by rw [edgeOf_comm (vadj_symm (vadj_ends e))]; exact edgeOf_ends_self e⟩

/-- At a vertex of even degree, an edge of `J` is followed by a second edge of `J`. -/
theorem exists_second_edge {J : Finset Edge} {v : Vtx} (hJ : degMod2 J v = 0) {e : Edge} (he : e ∈ J) (hv : Incident v e) :
    ∃ e' ∈ J, e' ≠ e ∧ Incident v e' := by
  by_contra hno
  push Not at hno
  have h1 : degMod2 J v = 1 := by
    unfold degMod2
    rw [Finset.sum_eq_single e (fun b hb hne => if_neg (hno b hb hne)) (fun h => absurd he h), if_pos hv]
  rw [h1] at hJ
  exact absurd hJ (by decide)

namespace LatCycle

/-- The edges of the cycle. -/
def edgeFinset (C : LatCycle) : Finset Edge := Finset.univ.image C.se

theorem rot_val {m : ℕ} (i : Fin (m + 1)) :
    ((finRotate (m + 1) i : Fin (m + 1)) : ℕ) = if (i : ℕ) = m then 0 else (i : ℕ) + 1 := by
  rw [coe_finRotate]
  by_cases h : (i : ℕ) = m
  · rw [if_pos (Fin.ext h), if_pos h]
  · rw [if_neg (fun h' => h (by rw [h']; rfl)), if_neg h]

theorem rot_rot_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finRotate n (finRotate n i) ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  have h' := congrArg Fin.val h
  rw [rot_val, rot_val] at h'
  have := i.2
  split_ifs at h' <;> omega

/-- A simple cycle of length at least `3` passes through each of its edges once. -/
theorem se_injective (C : LatCycle) : Function.Injective C.se := by
  intro i j h
  have hi := edgeOf_ends (C.adj i)
  have hj := edgeOf_ends (C.adj j)
  have h' : edgeOf (C.vtx i) (C.vtx (finRotate C.len i)) = edgeOf (C.vtx j) (C.vtx (finRotate C.len j)) := h
  rw [h'] at hi
  have hrr : ∀ a b : Fin C.len, a = finRotate C.len b → finRotate C.len a = b → False := fun a b h1 h2 =>
    rot_rot_ne C.three_le b (by rw [← h1]; exact h2)
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi] at hj <;> simp only [Prod.mk.injEq] at hj
  · exact C.injective hj.1
  · exact (hrr i j (C.injective hj.1) (C.injective hj.2)).elim
  · exact (hrr j i (C.injective hj.1).symm (C.injective hj.2).symm).elim
  · exact C.injective hj.2

theorem sum_edgeFinset (C : LatCycle) (f : Edge → ZMod 2) : ∑ e ∈ C.edgeFinset, f e = ∑ i, f (C.se i) :=
  Finset.sum_image fun _ _ _ _ h => C.se_injective h

/-- A simple cycle has even degree at every vertex. -/
theorem degMod2_edgeFinset (C : LatCycle) (v : Vtx) : degMod2 C.edgeFinset v = 0 := by
  unfold degMod2
  rw [sum_edgeFinset]
  have key : ∀ i, (if Incident v (C.se i) then (1 : ZMod 2) else 0) =
      (if v = C.vtx i then 1 else 0) + (if v = C.vtx (finRotate C.len i) then 1 else 0) := by
    intro i
    have hne : C.vtx i ≠ C.vtx (finRotate C.len i) := fun h => vadj_irrefl _ (by have := C.adj i; rwa [← h] at this)
    have hiff : Incident v (C.se i) ↔ v = C.vtx i ∨ v = C.vtx (finRotate C.len i) := incident_edgeOf (C.adj i) v
    by_cases h1 : v = C.vtx i <;> by_cases h2 : v = C.vtx (finRotate C.len i)
    · exact absurd (h1.symm.trans h2) hne
    · rw [if_pos (hiff.2 (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
    · rw [if_pos (hiff.2 (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (fun h => (hiff.1 h).elim h1 h2), if_neg h1, if_neg h2, add_zero]
  rw [Finset.sum_congr rfl fun i _ => key i]
  exact C.cyc_even (fun w => if v = w then 1 else 0)

end LatCycle

/-- Removing the edges of a cycle of `J` keeps every degree even. -/
theorem degMod2_sdiff {J E : Finset Edge} (hEJ : E ⊆ J) {v : Vtx} (hJ : degMod2 J v = 0) (hE : degMod2 E v = 0) :
    degMod2 (J \ E) v = 0 := by
  have h := Finset.sum_sdiff hEJ (f := fun e => if Incident v e then (1 : ZMod 2) else 0)
  unfold degMod2 at hJ hE ⊢
  rw [hE, add_zero, hJ] at h
  exact h

/-- FILL (line 5273): a nonempty finite edge set with even degrees contains a simple cycle. A walk in `J` that never leaves a vertex along
the edge it arrived by repeats a vertex, since `J` has finitely many endpoints; from the first repetition back to the earlier visit it is a
simple cycle, of length at least `3` (no loops, no immediate return). -/
theorem exists_cycle_of_even {J : Finset Edge} (hne : J.Nonempty) (hJ : ∀ v, degMod2 J v = 0) :
    ∃ C : LatCycle, C.edgeFinset ⊆ J := by
  classical
  have hnext : ∀ u v : Vtx, VAdj u v → edgeOf u v ∈ J → ∃ w, VAdj v w ∧ edgeOf v w ∈ J ∧ w ≠ u := by
    intro u v huv hJuv
    have hinc : Incident v (edgeOf u v) := (incident_edgeOf huv v).2 (Or.inr rfl)
    obtain ⟨e', he'J, he'ne, he'v⟩ := exists_second_edge (hJ v) hJuv hinc
    obtain ⟨w, hvw, hw⟩ := exists_other_end he'v
    refine ⟨w, hvw, by rw [hw]; exact he'J, fun hwu => he'ne ?_⟩
    rw [← hw, hwu, edgeOf_comm (vadj_symm huv)]
  choose! nx hnx using hnext
  obtain ⟨e0, he0⟩ := hne
  -- the walk, as the sequence of its steps `(x n, x (n + 1))`
  obtain ⟨p, hp0, hps⟩ : ∃ p : ℕ → Vtx × Vtx, p 0 = (e0.ends.1, e0.ends.2) ∧
      ∀ n, p (n + 1) = ((p n).2, nx (p n).1 (p n).2) :=
    ⟨fun n => (fun q : Vtx × Vtx => (q.2, nx q.1 q.2))^[n] (e0.ends.1, e0.ends.2), rfl,
      fun n => Function.iterate_succ_apply' _ n _⟩
  have hinv : ∀ n, VAdj (p n).1 (p n).2 ∧ edgeOf (p n).1 (p n).2 ∈ J := by
    intro n
    induction n with
    | zero =>
      rw [hp0]
      exact ⟨vadj_ends e0, show edgeOf e0.ends.1 e0.ends.2 ∈ J by rw [edgeOf_ends_self]; exact he0⟩
    | succ n ih =>
      rw [hps]
      exact ⟨(hnx _ _ ih.1 ih.2).1, (hnx _ _ ih.1 ih.2).2.1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → Vtx, ∀ n, x n = (p n).1 := ⟨fun n => (p n).1, fun _ => rfl⟩
  have hx2 : ∀ n, (p n).2 = x (n + 1) := fun n => by rw [hx, hps]
  have hadj : ∀ n, VAdj (x n) (x (n + 1)) ∧ edgeOf (x n) (x (n + 1)) ∈ J := fun n => by
    rw [← hx2, hx]
    exact hinv n
  have hback : ∀ n, x (n + 1 + 1) ≠ x n := fun n => by
    rw [← hx2 (n + 1), hps, hx]
    exact (hnx _ _ (hinv n).1 (hinv n).2).2.2
  -- a repeated vertex
  have hmem : ∀ n, x n ∈ J.image (fun e => e.ends.1) ∪ J.image (fun e => e.ends.2) := by
    intro n
    rcases (incident_edgeOf (hadj n).1 (x n)).2 (Or.inl rfl) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, (hadj n).2, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, (hadj n).2, h.symm⟩)
  obtain ⟨i₀, k₀, hik₀, hxe⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n => (⟨x n, hmem n⟩ : {v // v ∈ J.image (fun e => e.ends.1) ∪ J.image (fun e => e.ends.2)}))
  have hex : ∃ k, ∃ i < k, x i = x k := by
    have he : x i₀ = x k₀ := congrArg Subtype.val hxe
    rcases Nat.lt_or_gt_of_ne hik₀ with h | h
    · exact ⟨k₀, i₀, h, he⟩
    · exact ⟨i₀, k₀, h, he.symm⟩
  -- the first repetition
  obtain ⟨k, ⟨i, hik, hxik⟩, hmin⟩ : ∃ k, (∃ i < k, x i = x k) ∧ ∀ q < k, ∀ a < q, x a ≠ x q :=
    ⟨Nat.find hex, Nat.find_spec hex, fun q hq a ha h => Nat.find_min hex hq ⟨a, ha, h⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, k = i + m + 1 := ⟨k - i - 1, by omega⟩
  have hxk : x i = x (i + m + 1) := by rw [hxik, hm]
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · exfalso
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · have h1 := (hadj i).1
        rw [← show x i = x (i + 1) from hxk] at h1
        exact vadj_irrefl _ h1
      · exact hback i hxk.symm
    · exact hge
  have hrot : ∀ j : Fin (m + 1), x (i + ((finRotate (m + 1) j : Fin (m + 1)) : ℕ)) = x (i + (j : ℕ) + 1) := by
    intro j
    rw [LatCycle.rot_val]
    split_ifs with hj
    · rw [add_zero, hxk, hj]
    · exact congrArg x (by omega)
  refine ⟨⟨m + 1, fun j : Fin (m + 1) => x (i + (j : ℕ)), by omega, ?_, ?_⟩, ?_⟩
  · intro a b hab
    have hab' : x (i + (a : ℕ)) = x (i + (b : ℕ)) := hab
    have ha := a.2
    have hb := b.2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hmin (i + b) (by omega) (i + a) (by omega) hab'
    · exact hmin (i + a) (by omega) (i + b) (by omega) hab'.symm
  · intro j
    show VAdj (x (i + (j : ℕ))) (x (i + ((finRotate (m + 1) j : Fin (m + 1)) : ℕ)))
    rw [hrot]
    exact (hadj _).1
  · intro e he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
    show edgeOf (x (i + (j : ℕ))) (x (i + ((finRotate (m + 1) j : Fin (m + 1)) : ℕ))) ∈ J
    rw [hrot]
    exact (hadj _).2

theorem exists_cycle_decomposition_aux (n : ℕ) : ∀ J : Finset Edge, J.card = n → (∀ v, degMod2 J v = 0) →
    ∃ Cs : List LatCycle, Cs.Pairwise (fun C D => Disjoint C.edgeFinset D.edgeFinset) ∧
      ∀ e, e ∈ J ↔ ∃ C ∈ Cs, e ∈ C.edgeFinset := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J hn hJ
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], List.Pairwise.nil, fun e => by simp⟩
  obtain ⟨C, hCJ⟩ := exists_cycle_of_even hne hJ
  have hCne : C.edgeFinset.Nonempty :=
    ⟨C.se ⟨0, by have := C.three_le; omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hlt : (J \ C.edgeFinset).card < n := by
    rw [← hn]
    exact Finset.card_lt_card (Finset.sdiff_ssubset hCJ hCne)
  obtain ⟨Cs, hpw, hmem⟩ := ih _ hlt _ rfl fun v => degMod2_sdiff hCJ (hJ v) (C.degMod2_edgeFinset v)
  refine ⟨C :: Cs, List.pairwise_cons.2 ⟨fun D hD => ?_, hpw⟩, fun e => ⟨fun he => ?_, ?_⟩⟩
  · rw [Finset.disjoint_left]
    intro e he heD
    exact (Finset.mem_sdiff.1 ((hmem e).2 ⟨D, hD, heD⟩)).2 he
  · by_cases heC : e ∈ C.edgeFinset
    · exact ⟨C, List.mem_cons.2 (Or.inl rfl), heC⟩
    · obtain ⟨D, hD, heD⟩ := (hmem e).1 (Finset.mem_sdiff.2 ⟨he, heC⟩)
      exact ⟨D, List.mem_cons.2 (Or.inr hD), heD⟩
  · rintro ⟨D, hD, heD⟩
    rcases List.mem_cons.1 hD with rfl | hD
    · exact hCJ heD
    · exact (Finset.mem_sdiff.1 ((hmem e).2 ⟨D, hD, heD⟩)).1

/-- Line 5273: "every vertex has even degree in `J`, so `J` is a union of edge-disjoint simple cycles" (the proof is a FILL: induction on
the number of edges, removing one cycle at a time). -/
theorem exists_cycle_decomposition (J : Finset Edge) (hJ : ∀ v, degMod2 J v = 0) :
    ∃ Cs : List LatCycle, Cs.Pairwise (fun C D => Disjoint C.edgeFinset D.edgeFinset) ∧
      ∀ e, e ∈ J ↔ ∃ C ∈ Cs, e ∈ C.edgeFinset :=
  exists_cycle_decomposition_aux _ J rfl hJ

/-- Counts modulo `2` add over the parts of an edge-disjoint union of cycles. -/
theorem sum_eq_sum_cycles (f : Edge → ZMod 2) : ∀ (Cs : List LatCycle) (J : Finset Edge),
    Cs.Pairwise (fun C D => Disjoint C.edgeFinset D.edgeFinset) → (∀ e, e ∈ J ↔ ∃ C ∈ Cs, e ∈ C.edgeFinset) →
      ∑ e ∈ J, f e = (Cs.map fun C => ∑ e ∈ C.edgeFinset, f e).sum := by
  intro Cs
  induction Cs with
  | nil =>
    intro J _ hJ
    simp only [List.map_nil, List.sum_nil]
    exact Finset.sum_eq_zero fun e he => by
      obtain ⟨C, hC, -⟩ := (hJ e).1 he
      simp at hC
  | cons C Cs ih =>
    intro J hpw hJ
    rw [List.pairwise_cons] at hpw
    have hCJ : C.edgeFinset ⊆ J := fun e he => (hJ e).2 ⟨C, List.mem_cons.2 (Or.inl rfl), he⟩
    have hrest : ∀ e, e ∈ J \ C.edgeFinset ↔ ∃ D ∈ Cs, e ∈ D.edgeFinset := by
      intro e
      rw [Finset.mem_sdiff, hJ]
      constructor
      · rintro ⟨⟨D, hD, heD⟩, heC⟩
        rcases List.mem_cons.1 hD with rfl | hD
        · exact absurd heD heC
        · exact ⟨D, hD, heD⟩
      · rintro ⟨D, hD, heD⟩
        exact ⟨⟨D, List.mem_cons.2 (Or.inr hD), heD⟩, Finset.disjoint_right.1 (hpw.1 D hD) heD⟩
    rw [List.map_cons, List.sum_cons, ← ih _ hpw.2 hrest, ← Finset.sum_sdiff hCJ, add_comm]

/-- Line 5273: an odd count over `J` ("it crosses `J` ... an odd number of times") is odd on some cycle of the decomposition ("and hence a
cycle of `J`"). -/
theorem exists_odd_cycle {J : Finset Edge} (hJ : ∀ v, degMod2 J v = 0) (f : Edge → ZMod 2) (hodd : ∑ e ∈ J, f e = 1) :
    ∃ C : LatCycle, C.edgeFinset ⊆ J ∧ ∑ i, f (C.se i) = 1 := by
  obtain ⟨Cs, hpw, hmem⟩ := exists_cycle_decomposition J hJ
  rw [sum_eq_sum_cycles f Cs J hpw hmem] at hodd
  by_contra hno
  push Not at hno
  have h0 : ∀ y ∈ Cs.map (fun C => ∑ e ∈ C.edgeFinset, f e), y = 0 := by
    intro y hy
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hy
    have h1 := hno C fun e he => (hmem e).2 ⟨C, hC, he⟩
    rw [LatCycle.sum_edgeFinset]
    generalize ∑ i, f (C.se i) = z at h1 ⊢
    revert z
    decide
  rw [List.sum_eq_zero h0] at hodd
  exact absurd hodd (by decide)

/-! ### The boundary `J` of `U` (`chapter-solutions.tex` line 5273) -/

/-- The two squares adjacent to the edge `e`: the edge based at `(x, y)` is shared by the squares `(x, y - 1)` and `(x, y)` (horizontal) or `(x - 1, y)` and `(x, y)` (vertical). -/
def sq1 (e : Edge) : Vtx := if e.2 then (e.1.1, e.1.2 - 1) else (e.1.1 - 1, e.1.2)

def sq2 (e : Edge) : Vtx := e.1

theorem sq_adj (e : Edge) : VAdj (sq1 e) (sq2 e) ∧ dualCrossed (sq1 e) (sq2 e) = e := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  cases b
  · refine ⟨?_, ?_⟩
    · simp only [sq1, sq2, VAdj]; simp
    · simp only [sq1, sq2, dualCrossed]; simp
  · refine ⟨?_, ?_⟩
    · simp only [sq1, sq2, VAdj]; simp
    · simp only [sq1, sq2, dualCrossed]
      rw [if_neg (by simp), max_eq_right (by simp)]
      simp

/-- `J`: the edges with exactly one adjacent square in `U`. -/
def Jb (U : Set Vtx) : Set Edge := {e | (sq1 e ∈ U ∧ sq2 e ∉ U) ∨ (sq2 e ∈ U ∧ sq1 e ∉ U)}

/-- `J ⊂ W₀`, "since an edge not in `W₀` has both adjacent squares in `U` if it has one" (`chapter-solutions.tex` line 5273). -/
theorem Jb_subset {W0 : Edge → Prop} {e : Edge} (he : e ∈ Jb (Usq W0)) : W0 e := by
  by_contra hW
  obtain ⟨hv, hd⟩ := sq_adj e
  rcases he with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact h2 (Relation.ReflTransGen.tail h1 ⟨hv, by rw [hd]; exact hW⟩)
  · exact h1 (Relation.ReflTransGen.tail h2 (SStep.symm ⟨hv, by rw [hd]; exact hW⟩))

section Box

open Classical

/-- The indicator of a finite set of squares. -/
noncomputable def ind (S : Finset Vtx) (s : Vtx) : ZMod 2 := if s ∈ S then 1 else 0

/-- The vertex rectangle of `R₀`, `[1 - N, N] × [-N, N]`: the squares inside, `[1 - N, N - 1] × [-N, N - 1]`, have all four sides in it. -/
noncomputable def Bx (N : ℤ) : Finset Edge := boxSet (1 - N) N (-N) N

noncomputable def Rsq (N : ℤ) : Finset Vtx := (Finset.Icc (1 - N) (N - 1)) ×ˢ (Finset.Icc (-N) (N - 1))

theorem mem_Rsq {N : ℤ} {s : Vtx} : s ∈ Rsq N ↔ InSq N s := by
  simp only [Rsq, InSq, Finset.mem_product, Finset.mem_Icc]
  omega

end Box

section Ray

open Classical

theorem tele_sum (y : ℕ → ZMod 2) (n : ℕ) : ∑ i ∈ Finset.range n, (y i + y (i + 1)) = y 0 + y n := by
  induction n with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    generalize y 0 = a; generalize y n = b; generalize y (n + 1) = c
    revert a b c; decide

/-- The ray from `z` starts in `U` and ends outside `U`, so it crosses `J` an odd number of times (`chapter-solutions.tex` line 5273). -/
theorem ray_sum {N : ℤ} (hN : 1 ≤ N) {U : Finset Vtx} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ U) (hN' : ((0 : ℤ), N) ∉ U) :
    ∑ e ∈ Bx N, (ind U (sq1 e) + ind U (sq2 e)) * (if rayEdge e then 1 else 0) = 1 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ N)
  have hfil : (Bx n).filter rayEdge = (Finset.range n).image (fun i : ℕ => (((0 : ℤ), (i : ℤ) + 1), true)) := by
    ext e
    obtain ⟨⟨x, y⟩, b⟩ := e
    simp only [Finset.mem_filter, Bx, mem_boxSet, EdgeInRect, InRect, Edge.ends, rayEdge, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, hb, hx, hy⟩
      subst hb hx
      simp only [if_true] at h1
      exact ⟨(y - 1).toNat, by omega, ⟨rfl, by omega⟩, rfl⟩
    · rintro ⟨i, hi, ⟨h1, h2⟩, h3⟩
      subst h1 h2 h3
      simp only [if_true]
      simp
      omega
  have hinj : Function.Injective (fun i : ℕ => (((0 : ℤ), (i : ℤ) + 1), true)) := by
    intro i j h
    simp only [Prod.mk.injEq, and_true] at h
    omega
  calc ∑ e ∈ Bx n, (ind U (sq1 e) + ind U (sq2 e)) * (if rayEdge e then 1 else 0)
      = ∑ e ∈ (Bx n).filter rayEdge, (ind U (sq1 e) + ind U (sq2 e)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
    _ = ∑ i ∈ Finset.range n, (ind U (0, (i : ℤ)) + ind U (0, ((i + 1 : ℕ) : ℤ))) := by
        rw [hfil, Finset.sum_image (fun i _ j _ h => hinj h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sq1, sq2, if_true]
        push_cast
        rw [add_sub_cancel_right]
    _ = 1 := by
        rw [tele_sum (fun i : ℕ => ind U (0, (i : ℤ))) n]
        simp only [Nat.cast_zero]
        unfold ind
        rw [if_pos h0, if_neg hN']
        simp

end Ray

/-! ### `J` is finite, has even degrees, and is crossed an odd number of times by the ray (`chapter-solutions.tex` at 65beea4, line 5273) -/

/-- An edge with an adjacent square in `R₀` lies in the rectangle `Bx N` of `R₀`. -/
theorem mem_Bx_of_sq {N : ℤ} {e : Edge} (h : InSq N (sq1 e) ∨ InSq N (sq2 e)) : e ∈ Bx N := by
  obtain ⟨⟨a, w⟩, b⟩ := e
  cases b <;> simp only [sq1, sq2, InSq, Bool.false_eq_true, if_true, if_false] at h <;>
    simp only [Bx, mem_boxSet, EdgeInRect, InRect, Edge.ends, if_true, Bool.false_eq_true, if_false] <;> omega

/-- "Hence `U` is finite": `J` lies in the finite set `Bx N` of the edges of `R₀`. -/
theorem Jb_subset_Bx {N : ℤ} {U : Set Vtx} (hU : ∀ s ∈ U, InSq N s) {e : Edge} (he : e ∈ Jb U) : e ∈ Bx N := by
  rcases he with ⟨h1, -⟩ | ⟨h2, -⟩
  · exact mem_Bx_of_sq (Or.inl (hU _ h1))
  · exact mem_Bx_of_sq (Or.inr (hU _ h2))

open Classical in
/-- The indicator of the set of squares `U`, modulo `2`. -/
noncomputable def indU (U : Set Vtx) (s : Vtx) : ZMod 2 := if s ∈ U then 1 else 0

/-- The four edges at the vertex `(x, y)`. -/
theorem incident_ind (x y : ℤ) (e : Edge) : (if Incident (x, y) e then (1 : ZMod 2) else 0) =
    (if e = ((x, y), true) then 1 else 0) + (if e = ((x - 1, y), true) then 1 else 0) + (if e = ((x, y), false) then 1 else 0) +
      (if e = ((x, y - 1), false) then 1 else 0) := by
  obtain ⟨⟨a, w⟩, b⟩ := e
  cases b <;> simp only [Incident, Edge.ends, Prod.mk.injEq, if_true, Bool.false_eq_true, if_false, and_true, and_false,
    Bool.true_eq_false] <;> split_ifs <;> first | rfl | decide | (exfalso; omega)

/-- Line 5273: "Around each vertex the four squares change membership in `U` an even number of times, so every vertex has even degree in
`J`." The edge between two of the four squares is in `J` exactly when their memberships differ: its indicator is the sum, modulo `2`, of
their indicators, and each of the four squares is counted twice. -/
theorem degMod2_Jb {U : Set Vtx} {Jf : Finset Edge} (hJf : ∀ e, e ∈ Jf ↔ e ∈ Jb U) (v : Vtx) : degMod2 Jf v = 0 := by
  have hk : ∀ e, (if e ∈ Jf then (1 : ZMod 2) else 0) = indU U (sq1 e) + indU U (sq2 e) := by
    intro e
    unfold indU
    by_cases h1 : sq1 e ∈ U <;> by_cases h2 : sq2 e ∈ U
    · rw [if_neg (fun h => by rcases (hJf e).1 h with ⟨-, h'⟩ | ⟨-, h'⟩ <;> contradiction), if_pos h1, if_pos h2]
      decide
    · rw [if_pos ((hJf e).2 (Or.inl ⟨h1, h2⟩)), if_pos h1, if_neg h2, add_zero]
    · rw [if_pos ((hJf e).2 (Or.inr ⟨h2, h1⟩)), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (fun h => by rcases (hJf e).1 h with ⟨h', -⟩ | ⟨h', -⟩ <;> contradiction), if_neg h1, if_neg h2, add_zero]
  obtain ⟨x, y⟩ := v
  unfold degMod2
  rw [Finset.sum_congr rfl fun e _ => incident_ind x y e]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [hk, hk, hk, hk]
  simp only [sq1, sq2, if_true, Bool.false_eq_true, if_false]
  generalize indU U (x, y) = p
  generalize indU U (x - 1, y) = q
  generalize indU U (x, y - 1) = r
  generalize indU U (x - 1, y - 1) = t
  revert p q r t
  decide

/-- Line 5273: "The upward vertical ray from `z` ... starts in `U`, ends outside `U`, and changes squares only across edges, so it crosses
`J` ... an odd number of times" (the count along the ray is `ray_sum`). -/
theorem ray_crosses_J {N : ℤ} (hN : 1 ≤ N) {U : Set Vtx} (hU : ∀ s ∈ U, InSq N s) (h0 : ((0 : ℤ), (0 : ℤ)) ∈ U)
    {Jf : Finset Edge} (hJf : ∀ e, e ∈ Jf ↔ e ∈ Jb U) : ∑ e ∈ Jf, (if rayEdge e then (1 : ZMod 2) else 0) = 1 := by
  classical
  let Uf : Finset Vtx := (Rsq N).filter (· ∈ U)
  have hUf : ∀ s, s ∈ Uf ↔ s ∈ U := fun s => by
    simp only [Uf, Finset.mem_filter, mem_Rsq]
    exact ⟨fun h => h.2, fun h => ⟨hU s h, h⟩⟩
  have hray := ray_sum hN (U := Uf) ((hUf _).2 h0) (fun h => by have := hU _ ((hUf _).1 h); simp only [InSq] at this; omega)
  have hJB : Jf ⊆ Bx N := fun e he => Jb_subset_Bx hU ((hJf e).1 he)
  have hind : ∀ e, ind Uf (sq1 e) + ind Uf (sq2 e) = if e ∈ Jf then 1 else 0 := by
    intro e
    unfold ind
    by_cases h1 : sq1 e ∈ U <;> by_cases h2 : sq2 e ∈ U
    · rw [if_pos ((hUf _).2 h1), if_pos ((hUf _).2 h2),
        if_neg (fun h => by rcases (hJf e).1 h with ⟨-, h'⟩ | ⟨-, h'⟩ <;> contradiction)]
      decide
    · rw [if_pos ((hUf _).2 h1), if_neg (fun h => h2 ((hUf _).1 h)), if_pos ((hJf e).2 (Or.inl ⟨h1, h2⟩)), add_zero]
    · rw [if_neg (fun h => h1 ((hUf _).1 h)), if_pos ((hUf _).2 h2), if_pos ((hJf e).2 (Or.inr ⟨h2, h1⟩)), zero_add]
    · rw [if_neg (fun h => h1 ((hUf _).1 h)), if_neg (fun h => h2 ((hUf _).1 h)),
        if_neg (fun h => by rcases (hJf e).1 h with ⟨h', -⟩ | ⟨h', -⟩ <;> contradiction), add_zero]
  calc ∑ e ∈ Jf, (if rayEdge e then (1 : ZMod 2) else 0)
      = ∑ e ∈ Jf, (ind Uf (sq1 e) + ind Uf (sq2 e)) * (if rayEdge e then 1 else 0) :=
        Finset.sum_congr rfl fun e he => by rw [hind, if_pos he, one_mul]
    _ = ∑ e ∈ Bx N, (ind Uf (sq1 e) + ind Uf (sq2 e)) * (if rayEdge e then 1 else 0) :=
        Finset.sum_subset hJB fun e _ he => by
          show (ind Uf (sq1 e) + ind Uf (sq2 e)) * (if rayEdge e then (1 : ZMod 2) else 0) = 0
          rw [hind, if_neg he, zero_mul]
    _ = 1 := hray

/-- One simple cycle of `J = ∂U` with an odd number of crossings of the ray (`chapter-solutions.tex` at 65beea4, line 5273, in the printed
order): `J` is finite (`Jb_subset_Bx`), every vertex has even degree in `J` (`degMod2_Jb`), so `J` is a union of edge-disjoint simple cycles
(`exists_cycle_decomposition`); the ray crosses `J` an odd number of times (`ray_crosses_J`), and hence a cycle of `J`
(`exists_odd_cycle`). -/
theorem exists_boundary_cycle {N : ℤ} (hN : 1 ≤ N) {U : Set Vtx} (hU : ∀ s ∈ U, InSq N s) (h0 : ((0 : ℤ), (0 : ℤ)) ∈ U) :
    ∃ C : LatCycle, (∀ i, edgeOf (C.vtx i) (C.vtx (finRotate C.len i)) ∈ Jb U) ∧
      ∑ i : Fin C.len, rr (C.vtx i) (C.vtx (finRotate C.len i)) = 1 := by
  classical
  let Jf : Finset Edge := (Bx N).filter (· ∈ Jb U)
  have hJf : ∀ e, e ∈ Jf ↔ e ∈ Jb U := fun e => by
    simp only [Jf, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Jb_subset_Bx hU h, h⟩⟩
  obtain ⟨C, hCJ, hC⟩ := exists_odd_cycle (degMod2_Jb hJf) _ (ray_crosses_J hN hU h0 hJf)
  exact ⟨C, fun i => (hJf _).1 (hCJ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hC⟩

/-- On the event that the four rectangles have their long crossings, `W₀` contains a simple cycle that crosses the ray an odd number of times
(`chapter-solutions.tex` lines 5271-5273). -/
theorem exists_frame_cycle (ω : Config) {N ℓ : ℤ} (hℓ : 1 ≤ ℓ) (hN : ℓ + 3 ≤ N) (h1 : HCrossing ω (1 - N) N (ℓ + 2) N)
    (h2 : VCrossing ω (ℓ + 3) N (-N) N) (h3 : HCrossing ω (1 - N) N (-N) (-(ℓ + 2))) (h4 : VCrossing ω (1 - N) (-(ℓ + 2)) (-N) N) :
    ∃ C : LatCycle, (∀ i, Qfr ω N ℓ (edgeOf (C.vtx i) (C.vtx (finRotate C.len i)))) ∧
      ∑ i : Fin C.len, rr (C.vtx i) (C.vtx (finRotate C.len i)) = 1 := by
  obtain ⟨k1, ρ1, hR1, hs1, h10, h1k⟩ := hcrossing_walk h1
  obtain ⟨k2, σ2, hR2, hs2, h20, h2k⟩ := vcrossing_walk h2
  obtain ⟨k3, ρ3, hR3, hs3, h30, h3k⟩ := hcrossing_walk h3
  obtain ⟨k4, σ4, hR4, hs4, h40, h4k⟩ := vcrossing_walk h4
  -- `W₀` is the union of the four crossings
  let W0 : Edge → Prop := fun e =>
    (∃ i < k1, e = edgeOf (ρ1 i) (ρ1 (i + 1))) ∨ (∃ i < k2, e = edgeOf (σ2 i) (σ2 (i + 1))) ∨
    (∃ i < k3, e = edgeOf (ρ3 i) (ρ3 (i + 1))) ∨ (∃ i < k4, e = edgeOf (σ4 i) (σ4 (i + 1)))
  have F : FrameCrossings W0 N ℓ :=
    ⟨⟨k1, ρ1, hR1, fun i hi => ⟨(hs1 i hi).1, Or.inl ⟨i, hi, rfl⟩⟩, h10, h1k⟩,
     ⟨k2, σ2, hR2, fun i hi => ⟨(hs2 i hi).1, Or.inr (Or.inl ⟨i, hi, rfl⟩)⟩, h20, h2k⟩,
     ⟨k3, ρ3, hR3, fun i hi => ⟨(hs3 i hi).1, Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))⟩, h30, h3k⟩,
     ⟨k4, σ4, hR4, fun i hi => ⟨(hs4 i hi).1, Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))⟩, h40, h4k⟩⟩
  have hW : ∀ e, W0 e → Qfr ω N ℓ e := by
    rintro e (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨(hs1 i hi).2, Or.inl (edgeInRect_edgeOf (hs1 i hi).1 (hR1 i hi.le) (hR1 (i + 1) hi))⟩
    · exact ⟨(hs2 i hi).2, Or.inr (Or.inl (edgeInRect_edgeOf (hs2 i hi).1 (hR2 i hi.le) (hR2 (i + 1) hi)))⟩
    · exact ⟨(hs3 i hi).2, Or.inr (Or.inr (Or.inl (edgeInRect_edgeOf (hs3 i hi).1 (hR3 i hi.le) (hR3 (i + 1) hi))))⟩
    · exact ⟨(hs4 i hi).2, Or.inr (Or.inr (Or.inr (edgeInRect_edgeOf (hs4 i hi).1 (hR4 i hi.le) (hR4 (i + 1) hi))))⟩
  obtain ⟨C, hC, hodd⟩ := exists_boundary_cycle (N := N) (U := Usq W0) (by omega) (fun s hs => Usq_subset hℓ hN F hs) Relation.ReflTransGen.refl
  exact ⟨C, fun i => hW _ (Jb_subset (hC i)), hodd⟩

/-- Step 7 of `x.percolation-annulus-cycle` (`chapter-solutions.tex` lines 5262-5273): for `ℓ ≥ 32`, with probability at least `δ`, there is an open simple cycle of `ℤ²`
surrounding the origin in the shell `ℓ < |u| + |v| < 3ℓ`, in the coordinates of `HalfDualMap.lean`, and the square at the origin has the colour `1` (odd ray parity). -/
theorem latticeLayer_odd : ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ, 32 ≤ ℓ → ENNReal.ofReal δ ≤ percLaw (1 / 2)
    {ω | ∃ Λ : LatCycle, Λ.IsOpenFor ω ∧ Λ.Surrounds ∧ Λ.inn 0 0 = 1 ∧
      ∀ z ∈ Λ.curve, (ℓ : ℝ) < |z.1| + |z.2| ∧ |z.1| + |z.2| < 3 * ℓ} := by
  obtain ⟨c, hc, hp⟩ := frame_prob
  refine ⟨c ^ 4, by positivity, fun ℓ hℓ => (hp ℓ hℓ).trans (measure_mono ?_)⟩
  intro ω hω
  have hℓ' : (32 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hω
  obtain ⟨C, hQ, hodd⟩ := exists_frame_cycle ω (N := 3 * (ℓ : ℤ) / 2 - 2) (ℓ := ℓ) (by omega) (by omega) h1 h2 h3 h4
  have hshell := curve_shell C (ω := ω) (N := 3 * (ℓ : ℤ) / 2 - 2) (ℓ := ℓ) (by omega) (by omega) (by omega) hQ
  simp only [Int.cast_natCast] at hshell
  exact ⟨C, fun i => (hQ i).1, C.surrounds_of_odd (origin_not_mem (ℓ := ℓ) (by omega) fun z hz => (hshell z hz).1) hodd,
    C.inn_zero_of_odd hodd, hshell⟩

/-- Step 7 of `x.percolation-annulus-cycle` (`chapter-solutions.tex` lines 5262-5273): for `ℓ ≥ 32`, with probability at least `δ`, there is an open simple cycle of `ℤ²`
surrounding the origin in the shell `ℓ < |u| + |v| < 3ℓ`, in the coordinates of `HalfDualMap.lean`. Not used by
`latticeLayer`, which is proved from `latticeLayer_odd_all`; it is kept. -/
theorem latticeLayer_of_large : ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ, 32 ≤ ℓ → ENNReal.ofReal δ ≤ percLaw (1 / 2)
    {ω | ∃ Λ : LatCycle, Λ.IsOpenFor ω ∧ Λ.Surrounds ∧ ∀ z ∈ Λ.curve, (ℓ : ℝ) < |z.1| + |z.2| ∧ |z.1| + |z.2| < 3 * ℓ} := by
  obtain ⟨δ, hδ, h⟩ := latticeLayer_odd
  exact ⟨δ, hδ, fun ℓ hℓ => (h ℓ hℓ).trans (measure_mono fun ω ⟨Λ, h1, h2, _, h4⟩ => ⟨Λ, h1, h2, h4⟩)⟩

end LaplacianGrowth.Percolation
