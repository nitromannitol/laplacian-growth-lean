import LaplacianGrowth.Sandpile.Stabilization
import LaplacianGrowth.Graph.Distance
import LaplacianGrowth.Graph.AdjSum

/-!
# Mass beyond distance `k`, under one legal toppling

For the proof of `l.finite-sandpile-stabilizes`: a legal toppling at `v` never increases the mass at distance more than `k`
from the sink when `k < ℓ(v)`, and strictly decreases it when `k = ℓ(v) - 1`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The mass of `η` on `F` (negative heights count as zero). -/
def massOn (η : G.Sandpile) (F : Finset G.NonSink) : ℕ := ∑ x ∈ F, (η x).toNat

/-- The mass of `η` on `F` at distance more than `k` from `s`. -/
noncomputable def massBeyond (s : V) (k : ℕ) (η : G.Sandpile) (F : Finset G.NonSink) : ℕ :=
  ∑ x ∈ F, if k < G.distTo s x then (η x).toNat else 0

/-- One legal toppling at `v`, in positive parts, summed over the vertices of `F` satisfying `P` (book lines 246-249:
the toppled vertex loses `deg v` from its positive part, and each grain sent raises a positive part by at most one). -/
theorem sum_toNat_topple_ite_le (η : G.Sandpile) (v : G.NonSink) (hv : G.IsUnstable η v) (F : Finset G.NonSink)
    (hvF : v ∈ F) (P : G.NonSink → Prop) [DecidablePred P] (hPv : P v) :
    ∑ x ∈ F, (if P x then ((G.topple η v x).toNat : ℤ) else 0)
      ≤ ∑ x ∈ F, (if P x then ((η x).toNat : ℤ) else 0) + ∑ x ∈ F, (if P x then (G.adj v x : ℤ) else 0)
        - (G.deg v : ℤ) := by
  have hpt : ∀ x, (if P x then ((G.topple η v x).toNat : ℤ) else 0)
      ≤ (if P x then ((η x).toNat : ℤ) else 0) + (if P x then (G.adj v x : ℤ) else 0)
        - (if x = v then (G.deg v : ℤ) else 0) := by
    intro x
    by_cases hx : x = v
    · rw [hx]
      have hη : (G.deg v : ℤ) ≤ η v := hv
      have hnn : 0 ≤ η v + (G.adj v v : ℤ) - (G.deg v : ℤ) := by omega
      have htop : G.topple η v v = η v + (G.adj v v : ℤ) - (G.deg v : ℤ) := by
        simp [topple_apply]
      have h1 : ((G.topple η v v).toNat : ℤ) = η v + (G.adj v v : ℤ) - (G.deg v : ℤ) := by
        rw [htop]
        exact Int.toNat_of_nonneg hnn
      have h2 : ((η v).toNat : ℤ) = η v := Int.toNat_of_nonneg (by omega)
      simp [hPv, h1, h2]
    · by_cases hP : P x
      · have hnn : (0 : ℤ) ≤ (G.adj v x : ℤ) := Int.natCast_nonneg _
        have htop : G.topple η v x = η x + (G.adj v x : ℤ) := by
          simp [topple_apply, hx]
        simp only [hP, hx, ↓reduceIte, htop, sub_zero]
        omega
      · simp [hP, hx]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ F) => hpt x
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' F v (fun _ => (G.deg v : ℤ)),
    if_pos hvF] at hsum
  exact hsum

/-- Summing the edge counts over the vertices of `F` satisfying `P`, in `ℤ`. -/
theorem sum_adj_le_int (v : G.NonSink) (F : Finset G.NonSink) (P : G.NonSink → Prop) [DecidablePred P] :
    ∑ x ∈ F, (if P x then (G.adj v x : ℤ) else 0) ≤ (G.deg v : ℤ) := by
  have h := sum_adj_le G Subtype.val Subtype.val_injective v.1 F P
  exact_mod_cast h

/-- Strict version of `sum_adj_le_int`, when some out-edge of `v` misses every counted vertex. -/
theorem sum_adj_lt_int (v : G.NonSink) (F : Finset G.NonSink) (P : G.NonSink → Prop) [DecidablePred P]
    (i : Fin (G.deg v.1)) (hi : ∀ w ∈ F, P w → G.head v.1 i ≠ w.1) :
    ∑ x ∈ F, (if P x then (G.adj v x : ℤ) else 0) < (G.deg v : ℤ) := by
  have h := sum_adj_lt G Subtype.val Subtype.val_injective v.1 F P i hi
  exact_mod_cast h

theorem massOn_topple_le (η : G.Sandpile) (v : G.NonSink) (hv : G.IsUnstable η v)
    (F : Finset G.NonSink) (hvF : v ∈ F) : G.massOn (G.topple η v) F ≤ G.massOn η F := by
  have hkey := sum_toNat_topple_ite_le G η v hv F hvF (fun _ => True) trivial
  have hadj := sum_adj_le_int G v F (fun _ => True)
  simp only [↓reduceIte] at hkey hadj
  have key : (G.massOn (G.topple η v) F : ℤ) ≤ (G.massOn η F : ℤ) := by
    unfold massOn
    rw [Nat.cast_sum, Nat.cast_sum]
    linarith
  exact_mod_cast key

theorem massBeyond_topple_le {s : V} (_hs : G.IsGlobalSink s) (η : G.Sandpile) (v : G.NonSink)
    (hv : G.IsUnstable η v) (F : Finset G.NonSink) (hvF : v ∈ F) (k : ℕ) (hk : k < G.distTo s v) :
    G.massBeyond s k (G.topple η v) F ≤ G.massBeyond s k η F := by
  have hkey := sum_toNat_topple_ite_le G η v hv F hvF (fun x => k < G.distTo s x.1) hk
  have hadj := sum_adj_le_int G v F (fun x => k < G.distTo s x.1)
  have key : (G.massBeyond s k (G.topple η v) F : ℤ) ≤ (G.massBeyond s k η F : ℤ) := by
    unfold massBeyond
    rw [Nat.cast_sum, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_zero]
    linarith
  exact_mod_cast key

theorem massBeyond_topple_lt {s : V} (hs : G.IsGlobalSink s) (η : G.Sandpile) (v : G.NonSink)
    (hv : G.IsUnstable η v) (F : Finset G.NonSink) (hvF : v ∈ F) (k : ℕ) (hk : k + 1 = G.distTo s v) :
    G.massBeyond s k (G.topple η v) F < G.massBeyond s k η F := by
  have hvs : (v : V) ≠ s := fun h => v.2 (by rw [h]; exact hs.1)
  obtain ⟨i, hi⟩ := G.exists_head_distTo hs hvs
  have hPv : k < G.distTo s v.1 := by omega
  have hkey := sum_toNat_topple_ite_le G η v hv F hvF (fun x => k < G.distTo s x.1) hPv
  have hlt := sum_adj_lt_int G v F (fun x => k < G.distTo s x.1) i (by
    intro w _ hw hhead
    have hw' : k < G.distTo s w.1 := hw
    have h1 : G.distTo s (G.head v.1 i) = k := by omega
    rw [hhead] at h1
    omega)
  have key : (G.massBeyond s k (G.topple η v) F : ℤ) < (G.massBeyond s k η F : ℤ) := by
    unfold massBeyond
    rw [Nat.cast_sum, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_zero]
    linarith
  exact_mod_cast key

end LaplacianGrowth.Digraph
