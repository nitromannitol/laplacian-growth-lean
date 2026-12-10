import LaplacianGrowth.Sandpile.Group
import LaplacianGrowth.Graph.Distance
import LaplacianGrowth.Graph.AdjSum
import Mathlib.Data.Real.Basic

/-!
# The reduced Laplacian is nonsingular (`l.lemma:rLap-nonsingular`)

Book `chapter-sandpile.tex` at pin `65beea4`, statement lines 622-625, proof lines 626-640: a real column vector `u` on
the non-sink vertices with `L' u = 0`, extended by `u(s) = 0`, satisfies the balance equation
`deg(v) u(v) = ∑_{w ∈ V} a_{vw} u(w)` at every non-sink vertex; if its maximum `M` on `V` were positive, a maximizer `v`
with the shortest directed path to the sink would have all its out-neighbors at the value `M`, which is impossible for
the next vertex on a shortest path from `v` to `s`. So `u ≤ 0`, and `u ≡ 0` by the same argument for `-u`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

/-- The reduced Laplacian over `ℝ`, acting on real column vectors (`chapter-sandpile.tex` at `65beea4`, line 627). -/
noncomputable def rLapR : Matrix G.NonSink G.NonSink ℝ := G.rLap.map (Int.cast : ℤ → ℝ)

theorem rLapR_mulVec_apply (u : G.NonSink → ℝ) (v : G.NonSink) :
    G.rLapR.mulVec u v = (G.deg v.1 : ℝ) * u v - ∑ w, (G.adj v.1 w.1 : ℝ) * u w := by
  simp only [Matrix.mulVec, dotProduct, rLapR, rLap, lap, Matrix.map_apply]
  push_cast
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul, Subtype.val_inj]

/-- A real vector on the non-sink vertices, extended by `0` at the sinks: "extend it by `u(s) = 0`"
(`chapter-sandpile.tex` at `65beea4`, line 628; with a global sink `s`, `s` is the only sink). -/
noncomputable def extendSink (u : G.NonSink → ℝ) (v : V) : ℝ := if h : G.deg v ≠ 0 then u ⟨v, h⟩ else 0

omit [DecidableEq V] [Fintype V] in
theorem extendSink_val (u : G.NonSink → ℝ) (v : G.NonSink) : G.extendSink u v.1 = u v :=
  dif_pos v.2

omit [DecidableEq V] [Fintype V] in
theorem extendSink_of_deg (u : G.NonSink → ℝ) {v : V} (hv : G.deg v = 0) : G.extendSink u v = 0 :=
  dif_neg (not_not.2 hv)

/-- The sum over `V` of the extended vector is the sum over the non-sink vertices: the sink terms vanish. -/
theorem sum_adj_extendSink (u : G.NonSink → ℝ) (x : V) :
    ∑ w, (G.adj x w : ℝ) * G.extendSink u w = ∑ w : G.NonSink, (G.adj x w.1 : ℝ) * u w := by
  have hF : ∀ w, G.deg w = 0 → (G.adj x w : ℝ) * G.extendSink u w = 0 := fun w hw => by
    rw [G.extendSink_of_deg u hw, mul_zero]
  calc ∑ w, (G.adj x w : ℝ) * G.extendSink u w
      = ∑ w ∈ Finset.univ.filter fun w => G.deg w ≠ 0, (G.adj x w : ℝ) * G.extendSink u w :=
        (Finset.sum_filter_of_ne (s := Finset.univ) (p := fun w => G.deg w ≠ 0)
          fun w _ hw h0 => hw (hF w h0)).symm
    _ = ∑ w : G.NonSink, (G.adj x w.1 : ℝ) * G.extendSink u w.1 :=
        Finset.sum_subtype (p := fun w => G.deg w ≠ 0) _ (fun w => by simp) _
    _ = ∑ w : G.NonSink, (G.adj x w.1 : ℝ) * u w :=
        Finset.sum_congr rfl fun w _ => by rw [G.extendSink_val u w]

/-- "Since `L' u = 0`, we have `deg(v) u(v) = ∑_{w ∈ V} a_{vw} u(w)`" (`chapter-sandpile.tex` at `65beea4`,
lines 631-635), for the vector extended by `u(s) = 0`. -/
theorem deg_mul_extendSink {u : G.NonSink → ℝ} (hu : G.rLapR.mulVec u = 0) (x : G.NonSink) :
    (G.deg x.1 : ℝ) * G.extendSink u x.1 = ∑ w, (G.adj x.1 w : ℝ) * G.extendSink u w := by
  have h0 := congrFun hu x
  rw [rLapR_mulVec_apply, Pi.zero_apply] at h0
  rw [G.extendSink_val u x, G.sum_adj_extendSink u x.1]
  linarith

/-- "So every out-neighbor of `v` has the value `M`" (`chapter-sandpile.tex` at `65beea4`, line 636): at a non-sink
vertex where the extended vector takes its maximum `M`, the balance equation forces the value `M` at the head of every
out-edge. -/
theorem extendSink_head_eq_max {u : G.NonSink → ℝ} (hu : G.rLapR.mulVec u = 0) {x : G.NonSink} {M : ℝ}
    (hM : ∀ w, G.extendSink u w ≤ M) (hx : G.extendSink u x.1 = M) (i : Fin (G.deg x.1)) :
    G.extendSink u (G.head x.1 i) = M := by
  have hbal := G.deg_mul_extendSink hu x
  rw [hx] at hbal
  have hdeg : (∑ w, (G.adj x.1 w : ℝ)) = G.deg x.1 := by exact_mod_cast G.sum_adj_univ_eq_deg x.1
  have hT0 : ∑ w, (G.adj x.1 w : ℝ) * (M - G.extendSink u w) = 0 := by
    have e : ∑ w, (G.adj x.1 w : ℝ) * (M - G.extendSink u w)
        = (∑ w, (G.adj x.1 w : ℝ)) * M - ∑ w, (G.adj x.1 w : ℝ) * G.extendSink u w := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [e, hdeg]
    linarith
  have hnn : ∀ w ∈ (Finset.univ : Finset V), 0 ≤ (G.adj x.1 w : ℝ) * (M - G.extendSink u w) :=
    fun w _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hM w))
  have hw := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hT0 (G.head x.1 i) (Finset.mem_univ _)
  have hadj : 0 < G.adj x.1 (G.head x.1 i) := by
    unfold adj
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  rcases mul_eq_zero.1 hw with h | h
  · have h2 : G.adj x.1 (G.head x.1 i) = 0 := by exact_mod_cast h
    omega
  · linarith

/-- "Thus `u ≤ 0`" (`chapter-sandpile.tex` at `65beea4`, lines 627-637): suppose the maximum `M` of the extended `u` on
`V` is positive; of the maximizers let `x` be one with the shortest directed path to the sink; every out-neighbor of `x`
has the value `M` (`extendSink_head_eq_max`), which is impossible for the next vertex on a shortest path from `x` to `s`
(`exists_head_distTo`): it would be a maximizer closer to the sink. -/
theorem le_zero_of_rLapR_mulVec {s : V} (hs : G.IsGlobalSink s) (u : G.NonSink → ℝ) (hu : G.rLapR.mulVec u = 0)
    (v : G.NonSink) : u v ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨v₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (G.extendSink u) ⟨s, Finset.mem_univ _⟩
  have hM : ∀ w, G.extendSink u w ≤ G.extendSink u v₀ := fun w => hmax w (Finset.mem_univ _)
  have hMpos : 0 < G.extendSink u v₀ :=
    lt_of_lt_of_le (by rw [G.extendSink_val u v]; exact hpos) (hM v.1)
  obtain ⟨x, hxA, hxmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun x : V => G.extendSink u x = G.extendSink u v₀) (fun x => G.distTo s x) ⟨v₀, by simp⟩
  have hux : G.extendSink u x = G.extendSink u v₀ := (Finset.mem_filter.1 hxA).2
  have hx0 : G.deg x ≠ 0 := by
    intro h
    rw [G.extendSink_of_deg u h] at hux
    linarith
  have hxs : x ≠ s := fun h => hx0 (by rw [h]; exact hs.1)
  obtain ⟨i, hi⟩ := G.exists_head_distTo hs hxs
  have hy : G.extendSink u (G.head x i) = G.extendSink u v₀ :=
    G.extendSink_head_eq_max hu (x := ⟨x, hx0⟩) hM hux i
  have hd : G.distTo s x ≤ G.distTo s (G.head x i) :=
    hxmin (G.head x i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
  omega

/-- "Applying the same argument to `-u` shows `u ≡ 0`" (`chapter-sandpile.tex` at `65beea4`, lines 638-639). -/
theorem eq_zero_of_rLapR_mulVec {s : V} (hs : G.IsGlobalSink s) (u : G.NonSink → ℝ) (hu : G.rLapR.mulVec u = 0) :
    u = 0 := by
  have hneg : G.rLapR.mulVec (-u) = 0 := by rw [Matrix.mulVec_neg, hu, neg_zero]
  funext v
  have h1 := G.le_zero_of_rLapR_mulVec hs u hu v
  have h2 := G.le_zero_of_rLapR_mulVec hs (-u) hneg v
  rw [Pi.neg_apply] at h2
  rw [Pi.zero_apply]
  exact le_antisymm h1 (by linarith)

/-- `l.lemma:rLap-nonsingular` (`chapter-sandpile.tex` at `65beea4`, lines 622-640): the reduced Laplacian is
nonsingular. FILL: "nonsingular" is read as a trivial kernel of the real matrix (a nonzero determinant gives a nonzero
real kernel vector otherwise). -/
theorem rLap_det_ne_zero {s : V} (hs : G.IsGlobalSink s) : G.rLap.det ≠ 0 := by
  intro hdet
  have hR : G.rLapR.det = 0 := by
    have h := RingHom.map_det (Int.castRingHom ℝ) G.rLap
    rw [hdet, map_zero] at h
    exact h.symm
  obtain ⟨u, hu0, hu⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := G.rLapR)).2 hR
  exact hu0 (G.eq_zero_of_rLapR_mulVec hs u hu)

end LaplacianGrowth.Digraph
