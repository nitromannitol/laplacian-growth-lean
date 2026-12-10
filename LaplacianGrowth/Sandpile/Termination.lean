import LaplacianGrowth.Sandpile.MassBeyond
import LaplacianGrowth.Order.CountLexLemmas

/-!
# The termination measure for `l.finite-sandpile-stabilizes`

The book's sorted list of grain distances, padded with zeros to `N` entries, as a multiset; one legal toppling moves it
down in `CntLT`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `η x` copies of `ℓ(x)` for each `x ∈ F` (negative heights count as zero). -/
noncomputable def grainDist (s : V) (η : G.Sandpile) (F : Finset G.NonSink) : Multiset ℕ :=
  ∑ x ∈ F, Multiset.replicate (η x).toNat (G.distTo s x)

/-- The grain distances, padded with zeros to `N` entries. -/
noncomputable def paddedDist (s : V) (N : ℕ) (η : G.Sandpile) (F : Finset G.NonSink) : Multiset ℕ :=
  Multiset.replicate (N - G.massOn η F) 0 + G.grainDist s η F

omit [DecidableEq V] in
theorem card_paddedDist (s : V) (N : ℕ) (η : G.Sandpile) (F : Finset G.NonSink) (h : G.massOn η F ≤ N) :
    Multiset.card (G.paddedDist s N η F) = N := by
  unfold massOn at h
  unfold paddedDist grainDist massOn
  rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  omega

omit [DecidableEq V] in
theorem massBeyond_le_massOn (s : V) (k : ℕ) (η : G.Sandpile) (F : Finset G.NonSink) :
    G.massBeyond s k η F ≤ G.massOn η F := by
  unfold massBeyond massOn
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs <;> simp

omit [DecidableEq V] in
theorem cntLE_paddedDist (s : V) (N : ℕ) (η : G.Sandpile) (F : Finset G.NonSink) (h : G.massOn η F ≤ N) (k : ℕ) :
    cntLE (G.paddedDist s N η F) k = N - G.massBeyond s k η F := by
  have hsum : G.massBeyond s k η F + ∑ x ∈ F, (if G.distTo s x ≤ k then (η x).toNat else 0)
      = G.massOn η F := by
    unfold massBeyond massOn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> omega
  unfold paddedDist grainDist
  rw [cntLE_add, cntLE_replicate, cntLE_sum]
  simp only [cntLE_replicate, Nat.zero_le, ↓reduceIte]
  unfold massOn at h hsum ⊢
  omega

omit [DecidableEq V] in
/-- Enlarging `F` by vertices where `η` vanishes does not change the padded multiset. -/
theorem paddedDist_eq_of_subset (s : V) (N : ℕ) (η : G.Sandpile) (F F' : Finset G.NonSink) (hFF' : F ⊆ F')
    (h0 : ∀ x ∈ F', x ∉ F → η x ≤ 0) : G.paddedDist s N η F' = G.paddedDist s N η F := by
  have hm : G.massOn η F' = G.massOn η F := by
    unfold massOn
    exact (Finset.sum_subset hFF' fun x hx hxF => by simp [Int.toNat_eq_zero.2 (h0 x hx hxF)]).symm
  have hg : G.grainDist s η F' = G.grainDist s η F := by
    unfold grainDist
    exact (Finset.sum_subset hFF' fun x hx hxF => by simp [Int.toNat_eq_zero.2 (h0 x hx hxF)]).symm
  unfold paddedDist
  rw [hm, hg]

/-- One legal toppling of a sandpile moves the padded multiset of grain distances down in `CntLT`. -/
theorem cntLT_paddedDist_topple {s : V} (hs : G.IsGlobalSink s) (N : ℕ) (η : G.Sandpile)
    (v : G.NonSink) (hv : G.IsUnstable η v) (F : Finset G.NonSink) (hvF : v ∈ F) (hN : G.massOn η F ≤ N) :
    CntLT (G.paddedDist s N (G.topple η v) F) (G.paddedDist s N η F) := by
  have hvs : (v : V) ≠ s := fun h => v.2 (by rw [h]; exact hs.1)
  have hj : 0 < G.distTo s v := G.distTo_pos hs hvs
  have hj' : G.distTo s v - 1 + 1 = G.distTo s v := by omega
  have hN' : G.massOn (G.topple η v) F ≤ N := le_trans (G.massOn_topple_le η v hv F hvF) hN
  refine LaplacianGrowth.cntLT_of_le_of_lt _ _ (G.distTo s v - 1) ?_ ?_
  · intro i hi
    rw [G.cntLE_paddedDist s N η F hN i, G.cntLE_paddedDist s N (G.topple η v) F hN' i]
    have := G.massBeyond_topple_le hs η v hv F hvF i (by omega)
    omega
  · rw [G.cntLE_paddedDist s N η F hN, G.cntLE_paddedDist s N (G.topple η v) F hN']
    have h1 := G.massBeyond_topple_lt hs η v hv F hvF (G.distTo s v - 1) hj'
    have h2 := G.massBeyond_le_massOn s (G.distTo s v - 1) η F
    omega

end LaplacianGrowth.Digraph
