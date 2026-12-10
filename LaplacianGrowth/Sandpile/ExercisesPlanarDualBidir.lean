import LaplacianGrowth.Sandpile.ExercisesPlanarDualDefs
import LaplacianGrowth.Sandpile.ExercisesGroupDefs

/-!
# The bidirected multigraph of `x.planardualiso`: degrees, edge counts, Eulerian, harmonic functions modulo `1`

`chapter-sandpile.tex` (book pin `65beea4`), exercise `x.planardualiso` (lines 2491-2500), and its solution
(`chapter-solutions.tex`, lines 4156-4188). For the digraph `bidirected tail head` (every edge of a finite multigraph
replaced by two oppositely directed edges):

* sums over the out-edges of `v` are sums over the edges at `v` (`sum_bidirDart`, `sum_adj_smul_bidirected`,
  `deg_bidirected`);
* it is Eulerian when it is strongly connected (`isEulerian_bidirected`; the exercise's "the two digraphs are Eulerian");
* harmonicity modulo `1` at `v` is the vanishing of `∑_{e at v} (f(v) - f(u))`, written as the signed sum
  `edgeDiv tail head f v = ∑_e ([head e = v] - [tail e = v]) (f(head e) - f(tail e))` (lines 4164-4165,
  `harmonicModOne_bidirected_iff`), and this sum also vanishes at the sink because the sums over all vertices cancel
  edge by edge (lines 4166-4167, `edgeDiv_sink`).
-/

open Finset

namespace LaplacianGrowth.Digraph

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- A sum over the directed edges leaving `v` is a sum over the edges of the multigraph at `v`: an edge with `tail e = v`
gives the directed edge `(e, true)`, an edge with `head e = v` gives `(e, false)` (a loop gives both). -/
theorem sum_bidirDart {M : Type*} [AddCommMonoid M] (tail head : E → V) (v : V) (F : E × Bool → M) :
    ∑ d : BidirDart tail head v, F d.1 =
      ∑ e, ((if tail e = v then F (e, true) else 0) + (if head e = v then F (e, false) else 0)) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : E × Bool => (if p.2 then tail p.1 else head p.1) = v)
    (fun p => by simp) F, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]

/-- The out-degree of `v` in the bidirected multigraph: the number of edges with tail `v` plus the number with head `v`. -/
theorem deg_bidirected (tail head : E → V) (v : V) :
    (bidirected tail head).deg v = ∑ e, ((if tail e = v then 1 else 0) + (if head e = v then 1 else 0)) := by
  have h := sum_bidirDart tail head v (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  exact h

/-- Sums against the edge counts `a_{vw}` of the bidirected multigraph are sums over the edges at `v`, each edge giving
the value at its other end. -/
theorem sum_adj_smul_bidirected [Fintype V] {M : Type*} [AddCommMonoid M] (tail head : E → V) (v : V) (f : V → M) :
    ∑ w, (bidirected tail head).adj v w • f w =
      ∑ e, ((if tail e = v then f (head e) else 0) + (if head e = v then f (tail e) else 0)) := by
  classical
  set G := bidirected tail head
  have h1 : ∑ w, G.adj v w • f w = ∑ i : Fin (G.deg v), f (G.head v i) := by
    unfold Digraph.adj
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin (G.deg v)))) (g := G.head v)
      (f := fun i => f (G.head v i))]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const]
  rw [h1]
  have h2 : ∑ i : Fin (G.deg v), f (G.head v i) =
      ∑ d : BidirDart tail head v, f (if d.1.2 then head d.1.1 else tail d.1.1) :=
    Fintype.sum_equiv (Fintype.equivFin (BidirDart tail head v)).symm _ _ fun i => rfl
  rw [h2, sum_bidirDart tail head v (fun p => f (if p.2 then head p.1 else tail p.1))]
  simp only [if_true, Bool.false_eq_true, if_false]

/-- The in-degree of `w` equals its out-degree: each edge at `w` gives one directed edge into `w` and one out of `w`. -/
theorem indeg_bidirected [Fintype V] (tail head : E → V) (w : V) :
    (bidirected tail head).indeg w = (bidirected tail head).deg w := by
  classical
  unfold Digraph.indeg
  have h : ∀ v, (bidirected tail head).adj v w = ∑ e, ((if tail e = v ∧ head e = w then 1 else 0) +
      (if head e = v ∧ tail e = w then 1 else 0)) := by
    intro v
    have := sum_adj_smul_bidirected tail head v (fun u => if u = w then (1 : ℕ) else 0)
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [this]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : tail e = v <;> by_cases h2 : head e = v <;> simp [h1, h2]
  simp_rw [h]
  rw [Finset.sum_comm, deg_bidirected]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_boole]
  have hA : (Finset.univ.filter fun v => tail e = v ∧ head e = w).card = if head e = w then 1 else 0 := by
    by_cases h : head e = w
    · rw [if_pos h, Finset.card_eq_one]
      exact ⟨tail e, by ext v; simp [h, eq_comm]⟩
    · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hv; exact h hv.2
  have hB : (Finset.univ.filter fun v => head e = v ∧ tail e = w).card = if tail e = w then 1 else 0 := by
    by_cases h : tail e = w
    · rw [if_pos h, Finset.card_eq_one]
      exact ⟨head e, by ext v; simp [h, eq_comm]⟩
    · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hv; exact h hv.2
  simp only [Nat.cast_id] at hA hB ⊢
  rw [hA, hB, add_comm]

/-- "The two digraphs are Eulerian" (book lines 2495-2496): a strongly connected bidirected multigraph is Eulerian.
FILL: the book states this without proof; each edge at a vertex gives one edge out of it and one into it. -/
theorem isEulerian_bidirected [Fintype V] (tail head : E → V) (h : (bidirected tail head).IsStronglyConnected) :
    (bidirected tail head).IsEulerian :=
  ⟨h, indeg_bidirected tail head⟩

/-- The signed sum at `v` of the differences `f(head e) - f(tail e)` over the edges at `v`: for an edge into `v` it is
`f(v) - f(u)`, for an edge out of `v` it is `-(f(u) - f(v)) = f(v) - f(u)`, and a loop gives `0`
(`chapter-solutions.tex` lines 4164-4165: "the sum of `f(v) - f(u)` over the edges joining `v` to vertices `u`"). -/
def edgeDiv {M : Type*} [AddCommGroup M] (tail head : E → V) (f : V → M) (v : V) : M :=
  ∑ e, ((if head e = v then 1 else 0) - (if tail e = v then 1 else 0) : ℤ) • (f (head e) - f (tail e))

/-- `deg(v) f(v) - ∑_w a_{vw} f(w)` on the bidirected multigraph is `edgeDiv f v`. -/
theorem deg_smul_sub_sum_adj [Fintype V] {M : Type*} [AddCommGroup M] (tail head : E → V) (f : V → M) (v : V) :
    (bidirected tail head).deg v • f v - ∑ w, (bidirected tail head).adj v w • f w = edgeDiv tail head f v := by
  rw [deg_bidirected, sum_adj_smul_bidirected, Finset.sum_smul, ← Finset.sum_sub_distrib, edgeDiv]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : tail e = v <;> by_cases h2 : head e = v
  · simp [h1, h2, two_smul]
  · simp only [h1, h2, if_true, if_false, add_zero, one_smul, zero_sub, neg_smul, one_smul, neg_sub]
  · simp only [h1, h2, if_true, if_false, zero_add, one_smul, sub_zero]
  · simp [h1, h2]

/-- The sums `edgeDiv f v` over all vertices cancel edge by edge (`chapter-solutions.tex` lines 4166-4167). -/
theorem sum_edgeDiv [Fintype V] {M : Type*} [AddCommGroup M] (tail head : E → V) (f : V → M) :
    ∑ v, edgeDiv tail head f v = 0 := by
  unfold edgeDiv
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.sum_smul, Finset.sum_sub_distrib]
  simp

/-- Harmonic modulo `1` on the bidirected multigraph with the out-edges of `s` deleted, vanishing at `s`, is: `f(s) = 0`
and `edgeDiv f v = 0` at every `v ≠ s` (`chapter-solutions.tex` lines 4164-4165). -/
theorem mem_harmonicModOne_bidirected [Fintype V] (tail head : E → V) (s : V) (f : V → UnitAddCircle) :
    f ∈ ((bidirected tail head).deleteOut s).harmonicModOne s ↔ f s = 0 ∧ ∀ v, v ≠ s → edgeDiv tail head f v = 0 := by
  rw [mem_harmonicModOne]
  refine and_congr_right fun _ => ?_
  have hdeg : ∀ v, v ≠ s → ((bidirected tail head).deleteOut s).deg v = (bidirected tail head).deg v := fun v hv => by
    simp [deleteOut, hv]
  have hadj : ∀ v w, v ≠ s → ((bidirected tail head).deleteOut s).adj v w = (bidirected tail head).adj v w := by
    intro v w hv
    unfold Digraph.adj
    refine Finset.card_bij (fun i _ => Fin.cast (hdeg v hv) i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hi]
      rfl
    · intro i _ j _ hij
      exact Fin.ext (by simpa using congrArg Fin.val hij)
    · intro j hj
      refine ⟨Fin.cast (hdeg v hv).symm j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [← hj]
      rfl
  constructor
  · intro h v hv
    have hv' : ∀ w, ((bidirected tail head).deleteOut s).adj v w = (bidirected tail head).adj v w :=
      fun w => hadj v w hv
    have := h v
    simp only [hdeg v hv, hv'] at this
    rw [← deg_smul_sub_sum_adj, this, sub_self]
  · intro h v
    by_cases hv : v = s
    · subst hv
      have h0 : ((bidirected tail head).deleteOut v).deg v = 0 := by simp [deleteOut]
      have ha : ∀ w, ((bidirected tail head).deleteOut v).adj v w = 0 := by
        intro w
        unfold Digraph.adj
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i
        exact absurd i.2 (by have := h0; omega)
      simp [h0, ha]
    · have := h v hv
      rw [← deg_smul_sub_sum_adj, sub_eq_zero] at this
      have hv' : ∀ w, ((bidirected tail head).deleteOut s).adj v w = (bidirected tail head).adj v w :=
        fun w => hadj v w hv
      simp only [hdeg v hv, hv']
      exact this

/-- The sum `edgeDiv f s` at the sink also vanishes (`chapter-solutions.tex` lines 4166-4167): the sums over all vertices
cancel edge by edge, and they vanish at every other vertex. -/
theorem edgeDiv_sink [Fintype V] {M : Type*} [AddCommGroup M] (tail head : E → V) (f : V → M) (s : V)
    (h : ∀ v, v ≠ s → edgeDiv tail head f v = 0) : edgeDiv tail head f s = 0 := by
  have := sum_edgeDiv tail head f
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), Finset.sum_eq_zero fun v hv => h v (Finset.ne_of_mem_erase hv),
    add_zero] at this
  exact this

/-- An edge of the digraph `bidirected tail head` from `v` to `w` comes from an edge of the multigraph joining them. -/
theorem exists_edge_of_adj {tail head : E → V} {v w : V} (h : (bidirected tail head).Adj v w) :
    ∃ e, (tail e = v ∧ head e = w) ∨ (head e = v ∧ tail e = w) := by
  obtain ⟨i, hi⟩ := h
  set d := (Fintype.equivFin (BidirDart tail head v)).symm i with hd
  have hs := d.2
  refine ⟨d.1.1, ?_⟩
  have hi' : (if d.1.2 then head d.1.1 else tail d.1.1) = w := hi
  cases hb : d.1.2
  · rw [hb] at hs hi'
    simp only [Bool.false_eq_true, if_false] at hs hi'
    exact Or.inr ⟨hs, hi'⟩
  · rw [hb] at hs hi'
    simp only [if_true] at hs hi'
    exact Or.inl ⟨hs, hi'⟩

end LaplacianGrowth.Digraph
