import LaplacianGrowth.Graph.UndirectedLemmas
import LaplacianGrowth.Sandpile.Stabilization

/-!
# The gradient bound `|u(v) - u(w)| ≤ N` (`eq:gradient-bound`, proof of `l.lemma:tardos-bound`)

`chapter-sandpile.tex`, lines 519-551: summing `σ° - σ = -uΔ` over `U = {y : u y ≤ u w}` (discrete divergence theorem).
-/

open LaplacianGrowth

namespace SimpleGraph

/-- A double sum over a finset of an antisymmetric function vanishes. -/
theorem gradient_sum_antisymm {α : Type*} (s : Finset α) (f : α → α → ℤ) (hf : ∀ x y, f x y = -f y x) :
    ∑ x ∈ s, ∑ y ∈ s, f x y = 0 := by
  have h1 : ∑ x ∈ s, ∑ y ∈ s, f x y = ∑ x ∈ s, ∑ y ∈ s, -f x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hf b a
  simp only [Finset.sum_neg_distrib] at h1
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Edge multiplicities are symmetric (as integers). -/
theorem gradient_adj_comm (v w : V) : (H.toDigraph.adj v w : ℤ) = H.toDigraph.adj w v := by
  by_cases h : H.Adj v w
  · simp [H.toDigraph_adj, h, h.symm]
  · have h' : ¬ H.Adj w v := fun e => h e.symm
    simp [H.toDigraph_adj, h, h']

/-- Column sums of the adjacency multiplicities are the degrees, by `sum_topple` for the zero sandpile. -/
theorem gradient_sum_adj (hc : H.Connected) (h2 : 2 ≤ Fintype.card V) (y : H.toDigraph.NonSink) :
    ∑ x : H.toDigraph.NonSink, (H.toDigraph.adj x.1 y.1 : ℤ) = (H.toDigraph.deg y.1 : ℤ) := by
  have h0 := H.sum_topple hc h2 0 y
  unfold LaplacianGrowth.Digraph.topple at h0
  simp only [Pi.zero_apply, zero_add, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero, sub_eq_zero] at h0
  exact (Finset.sum_congr rfl fun x _ => H.gradient_adj_comm x.1 y.1).trans h0

/-- Toppling keeps the total number of grains. -/
theorem gradient_sum_toppleList (hc : H.Connected) (h2 : 2 ≤ Fintype.card V) (l : List H.toDigraph.NonSink)
    (σ : H.toDigraph.Sandpile) : ∑ w, H.toDigraph.toppleList σ l w = ∑ w, σ w := by
  induction l generalizing σ with
  | nil => rfl
  | cons v l ih => rw [LaplacianGrowth.Digraph.toppleList_cons, ih, H.sum_topple hc h2 σ v]

/-- Discrete divergence: summed over `U = {y : u y ≤ u w}`, the increments `∑ x (u x - u y) a_{xy}` keep only the
edges leaving `U`; the edges inside `U` cancel in pairs. -/
theorem gradient_divergence (u : H.toDigraph.NonSink → ℤ) (w : H.toDigraph.NonSink) :
    ∑ y ∈ Finset.univ.filter (fun y => u y ≤ u w), ∑ x : H.toDigraph.NonSink,
        (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ)
      = ∑ y ∈ Finset.univ.filter (fun y => u y ≤ u w),
          ∑ x ∈ Finset.univ.filter (fun x => ¬ u x ≤ u w), (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ) := by
  have hsplit : ∀ y : H.toDigraph.NonSink, ∑ x : H.toDigraph.NonSink, (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ)
      = ∑ x ∈ Finset.univ.filter (fun x => u x ≤ u w), (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ)
        + ∑ x ∈ Finset.univ.filter (fun x => ¬ u x ≤ u w), (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ) :=
    fun y => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hanti : ∑ y ∈ Finset.univ.filter (fun y => u y ≤ u w),
      ∑ x ∈ Finset.univ.filter (fun x => u x ≤ u w), (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ) = 0 := by
    refine gradient_sum_antisymm _ (fun a b => (u b - u a) * (H.toDigraph.adj b.1 a.1 : ℤ)) fun a b => ?_
    simp only [H.gradient_adj_comm b.1 a.1]
    ring
  calc _ = ∑ y ∈ Finset.univ.filter (fun y => u y ≤ u w),
          (∑ x ∈ Finset.univ.filter (fun x => u x ≤ u w), (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ)
            + ∑ x ∈ Finset.univ.filter (fun x => ¬ u x ≤ u w), (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ)) :=
        Finset.sum_congr rfl fun y _ => hsplit y
    _ = _ := by rw [Finset.sum_add_distrib, hanti, zero_add]

/-- The net influx into `U = {y : u y ≤ u w}` is at least the jump `u v - u w` across an edge `{v, w}` with `u w < u v`. -/
theorem gradient_influx (u : H.toDigraph.NonSink → ℤ) (v w : H.toDigraph.NonSink) (hvw : H.Adj v.1 w.1)
    (huv : u w < u v) :
    u v - u w ≤ ∑ y ∈ Finset.univ.filter (fun y => u y ≤ u w),
      ∑ x ∈ Finset.univ.filter (fun x => ¬ u x ≤ u w), (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ) := by
  have hterm : ∀ y ∈ Finset.univ.filter (fun y => u y ≤ u w),
      ∀ x ∈ Finset.univ.filter (fun x => ¬ u x ≤ u w), 0 ≤ (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ) := by
    intro y hy x hx
    have h1 : u y ≤ u w := (Finset.mem_filter.1 hy).2
    have h2 : u w < u x := not_le.1 (Finset.mem_filter.1 hx).2
    exact mul_nonneg (by linarith) (by positivity)
  have hw : w ∈ Finset.univ.filter (fun y => u y ≤ u w) := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _⟩
  have hv : v ∈ Finset.univ.filter (fun x => ¬ u x ≤ u w) := Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.2 huv⟩
  have hedge : (H.toDigraph.adj v.1 w.1 : ℤ) = 1 := by simp [H.toDigraph_adj, hvw]
  calc u v - u w = (u v - u w) * (H.toDigraph.adj v.1 w.1 : ℤ) := by rw [hedge, mul_one]
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x => ¬ u x ≤ u w), (u x - u w) * (H.toDigraph.adj x.1 w.1 : ℤ) :=
        Finset.single_le_sum (f := fun x => (u x - u w) * (H.toDigraph.adj x.1 w.1 : ℤ))
          (fun x hx => hterm w hw x hx) hv
    _ ≤ ∑ y ∈ Finset.univ.filter (fun y => u y ≤ u w),
          ∑ x ∈ Finset.univ.filter (fun x => ¬ u x ≤ u w), (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ) :=
        Finset.single_le_sum (f := fun y => ∑ x ∈ Finset.univ.filter (fun x => ¬ u x ≤ u w),
            (u x - u y) * (H.toDigraph.adj x.1 y.1 : ℤ))
          (fun y hy => Finset.sum_nonneg (hterm y hy)) hw

/-- For a legal sequence from `σ ≥ 0` ending at a stable sandpile, the odometer changes by at most the number of grains
across each edge. -/
theorem count_sub_count_le (hc : H.Connected) (h2 : 2 ≤ Fintype.card V) (σ : H.toDigraph.Sandpile) (hσ : 0 ≤ σ)
    (l : List H.toDigraph.NonSink) (hl : H.toDigraph.IsLegal σ l)
    (_hst : H.toDigraph.IsStable (H.toDigraph.toppleList σ l)) (v w : H.toDigraph.NonSink) (hvw : H.Adj v.1 w.1) :
    (l.count v : ℤ) - l.count w ≤ ∑ x, σ x := by
  have hσ' : ∀ y, (0 : ℤ) ≤ σ y := Pi.le_def.1 hσ
  have hτ : ∀ y, (0 : ℤ) ≤ H.toDigraph.toppleList σ l y :=
    Pi.le_def.1 (LaplacianGrowth.Digraph.toppleList_nonneg H.toDigraph σ l hσ hl)
  have hN : 0 ≤ ∑ x, σ x := Finset.sum_nonneg fun x _ => hσ' x
  by_cases huv : (l.count v : ℤ) ≤ l.count w
  · linarith
  push Not at huv
  -- local form of `σ° - σ = -uΔ`
  have hloc : ∀ y : H.toDigraph.NonSink, H.toDigraph.toppleList σ l y - σ y
      = ∑ x : H.toDigraph.NonSink, ((l.count x : ℤ) - l.count y) * (H.toDigraph.adj x.1 y.1 : ℤ) := by
    intro y
    rw [LaplacianGrowth.Digraph.toppleList_apply H.toDigraph σ l Finset.univ (fun x _ => Finset.mem_univ x) y,
      ← H.gradient_sum_adj hc h2 y]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hA : ∑ y ∈ Finset.univ.filter (fun y => (l.count y : ℤ) ≤ l.count w),
        (H.toDigraph.toppleList σ l y - σ y)
      = ∑ y ∈ Finset.univ.filter (fun y => (l.count y : ℤ) ≤ l.count w),
          ∑ x ∈ Finset.univ.filter (fun x => ¬ (l.count x : ℤ) ≤ l.count w),
            ((l.count x : ℤ) - l.count y) * (H.toDigraph.adj x.1 y.1 : ℤ) := by
    simp only [hloc]
    exact H.gradient_divergence (fun x => (l.count x : ℤ)) w
  have hB : (l.count v : ℤ) - l.count w ≤ ∑ y ∈ Finset.univ.filter (fun y => (l.count y : ℤ) ≤ l.count w),
        (H.toDigraph.toppleList σ l y - σ y) := by
    rw [hA]
    exact H.gradient_influx (fun x => (l.count x : ℤ)) v w hvw huv
  have hC : ∑ y ∈ Finset.univ.filter (fun y => (l.count y : ℤ) ≤ l.count w),
        (H.toDigraph.toppleList σ l y - σ y)
      ≤ ∑ y ∈ Finset.univ.filter (fun y => (l.count y : ℤ) ≤ l.count w), H.toDigraph.toppleList σ l y :=
    Finset.sum_le_sum fun y _ => by linarith [hσ' y]
  have hD : ∑ y ∈ Finset.univ.filter (fun y => (l.count y : ℤ) ≤ l.count w), H.toDigraph.toppleList σ l y
      ≤ ∑ y, H.toDigraph.toppleList σ l y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hτ y
  have hE : ∑ y, H.toDigraph.toppleList σ l y = ∑ y, σ y := H.gradient_sum_toppleList hc h2 l σ
  linarith

end SimpleGraph
