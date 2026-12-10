import LaplacianGrowth.Sandpile.ExercisesGroupDefs
import LaplacianGrowth.Sandpile.BurningAlgorithm
import LaplacianGrowth.Sandpile.EulerianSinkGroup
import LaplacianGrowth.Lattice.Properties
import LaplacianGrowth.Divisible.OdometerSupport
import LaplacianGrowth.Graph.AdjSum

/-!
# The constant sandpile `d` on the cube with wired boundary is recurrent

Exercise `x.sandpile.alld.recurrent` of `chapter-sandpile.tex` (book pin `65beea4`, lines 2481-2489), on the route of its
solution (`chapter-solutions.tex`, lines 4145-4154):

* `WiredCube.isEulerian`: "the graph in the exercise is a finite Eulerian digraph with sink" (line 4146);
* `WiredCube.not_hasForbidden`: a vertex of `Γ` that maximizes `x_1 + ⋯ + x_d` has in-degree at most `d` in `Γ`
  (lines 4147-4151);
* `WiredCube.isStable`: every non-sink vertex has out-degree `2d` and `d ≤ 2d - 1` (lines 4151-4152);
* `WiredCube.isRecurrent`: the conclusion, by `l.defi` (lines 4152-4153).
-/

namespace LaplacianGrowth.WiredCube

open Digraph

variable {d k : ℕ}

/-- The identification sends `z` to the interior vertex `y` exactly when `z = y`. -/
theorem wire_eq_some_iff {z : Fin d → ℤ} {y : cubeInterior d k} : wire d k z = some y ↔ z = y.1 := by
  unfold wire
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro e
      rw [← e]
    · intro e
      exact Subtype.ext e
  · constructor
    · intro e
      exact absurd e (by simp)
    · intro e
      exact absurd (by rw [e]; exact y.2) h

/-- The identification sends `z` to the boundary vertex exactly when `z` is not interior. -/
theorem wire_eq_none_iff {z : Fin d → ℤ} : wire d k z = none ↔ z ∉ cubeInterior d k := by
  unfold wire
  split_ifs with h <;> simp [h]

/-- Between interior vertices the edges of `wiredCube` are the lattice edges. -/
theorem adj_some_some (x y : cubeInterior d k) :
    (wiredCube d k).adj (some x) (some y) = (zd d).adj x.1 y.1 := by
  show (Finset.univ.filter fun i : Fin (2 * d) => wire d k ((zd d).head x.1 i) = some y).card
    = (Finset.univ.filter fun i : Fin (2 * d) => (zd d).head x.1 i = y.1).card
  congr 1
  exact Finset.filter_congr fun i _ => wire_eq_some_iff

/-- The edges from an interior vertex `y` to the boundary vertex: the lattice directions that leave the interior. -/
theorem adj_some_none (y : cubeInterior d k) :
    (wiredCube d k).adj (some y) none
      = (Finset.univ.filter fun i : Fin (2 * d) => (zd d).head y.1 i ∉ cubeInterior d k).card := by
  show (Finset.univ.filter fun i : Fin (2 * d) => wire d k ((zd d).head y.1 i) = none).card = _
  congr 1
  exact Finset.filter_congr fun i _ => wire_eq_none_iff

/-- The edges from the boundary vertex to an interior vertex `y`: one for each lattice direction at `y` that leaves the
interior ("keeping edge multiplicities"). -/
theorem adj_none_some (y : cubeInterior d k) :
    (wiredCube d k).adj none (some y)
      = (Finset.univ.filter fun i : Fin (2 * d) => (zd d).head y.1 i ∉ cubeInterior d k).card := by
  have h1 : (wiredCube d k).adj none (some y)
      = (Finset.univ.filter fun p : WiredCubeSinkEdge d k => p.1.1 = y).card := by
    show (Finset.univ.filter fun i : Fin (Fintype.card (WiredCubeSinkEdge d k)) =>
      some ((Fintype.equivFin (WiredCubeSinkEdge d k)).symm i).1.1 = some y).card = _
    refine Finset.card_equiv (Fintype.equivFin (WiredCubeSinkEdge d k)).symm fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq]
  rw [h1]
  refine Finset.card_bij (fun p _ => p.1.2) ?_ ?_ ?_
  · intro p hp
    have hp' : p.1.1 = y := (Finset.mem_filter.1 hp).2
    have h2 := p.2
    rw [hp'] at h2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
  · intro p hp q hq hpq
    have hp' : p.1.1 = y := (Finset.mem_filter.1 hp).2
    have hq' : q.1.1 = y := (Finset.mem_filter.1 hq).2
    exact Subtype.ext (Prod.ext (hp'.trans hq'.symm) hpq)
  · intro j hj
    exact ⟨⟨(y, j), (Finset.mem_filter.1 hj).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- Each edge of the cube was replaced by two oppositely directed edges: the edge counts of `wiredCube` are symmetric. -/
theorem adj_comm (v w : Option (cubeInterior d k)) : (wiredCube d k).adj v w = (wiredCube d k).adj w v := by
  rcases v with _ | x <;> rcases w with _ | y
  · rfl
  · rw [adj_none_some, adj_some_none]
  · rw [adj_none_some, adj_some_none]
  · rw [adj_some_some, adj_some_some]
    exact divSupp_adj_symm (zd d) (zd_isSimple d) (zd_isSymmetric d) x.1 y.1

/-- Adjacency in `wiredCube` is symmetric. -/
theorem adj_symm {v w : Option (cubeInterior d k)} (h : (wiredCube d k).Adj v w) : (wiredCube d k).Adj w v := by
  obtain ⟨i, hi⟩ := h
  have hpos : 0 < (wiredCube d k).adj w v := by
    rw [adj_comm]
    exact adj_pos_of_head (wiredCube d k) i hi
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
  exact ⟨j, (Finset.mem_filter.1 hj).2⟩

/-- From every interior vertex the boundary vertex is reached: walk in the first coordinate direction. -/
theorem reaches_none (hd : 1 ≤ d) :
    ∀ (n : ℕ) (x : cubeInterior d k), ((k : ℤ) - x.1 ⟨0, hd⟩).toNat ≤ n → (wiredCube d k).Reaches (some x) none := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have := (mem_cubeInterior.1 x.2 ⟨0, hd⟩).2
    omega
  | succ n ih =>
    intro x hx
    have hadj : (wiredCube d k).Adj (some x) (wire d k (x.1 + Pi.single ⟨0, hd⟩ 1)) :=
      ⟨⟨0, by show 0 < 2 * d; omega⟩, congrArg (wire d k) (zdAux_head_lt x.1 0 (by omega) hd)⟩
    by_cases hy : x.1 + Pi.single ⟨0, hd⟩ 1 ∈ cubeInterior d k
    · have hw : wire d k (x.1 + Pi.single ⟨0, hd⟩ 1) = some ⟨_, hy⟩ := wire_eq_some_iff.2 rfl
      rw [hw] at hadj
      refine Relation.ReflTransGen.head hadj (ih ⟨_, hy⟩ ?_)
      have h1 : (x.1 + Pi.single (⟨0, hd⟩ : Fin d) (1 : ℤ) : Fin d → ℤ) ⟨0, hd⟩ = x.1 ⟨0, hd⟩ + 1 := by simp
      show ((k : ℤ) - (x.1 + Pi.single (⟨0, hd⟩ : Fin d) (1 : ℤ) : Fin d → ℤ) ⟨0, hd⟩).toNat ≤ n
      rw [h1]
      omega
    · rw [wire_eq_none_iff.2 hy] at hadj
      exact Relation.ReflTransGen.single hadj

/-- The solution's first sentence (`chapter-solutions.tex`, line 4146): the cube with its boundary identified, each edge
replaced by two oppositely directed edges, is a finite Eulerian digraph. FILL (the solution states it): the edge counts
are symmetric, so in-degrees equal out-degrees, and every vertex is joined to the boundary vertex. -/
theorem isEulerian (hd : 1 ≤ d) : (wiredCube d k).IsEulerian := by
  have hto : ∀ v : Option (cubeInterior d k), (wiredCube d k).Reaches v none := by
    rintro (_ | x)
    · exact Relation.ReflTransGen.refl
    · exact reaches_none hd _ x le_rfl
  have hrev : ∀ a b : Option (cubeInterior d k), Relation.ReflTransGen (wiredCube d k).Adj a b →
      Relation.ReflTransGen (wiredCube d k).Adj b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm hbc) ih
  have hfrom : ∀ v : Option (cubeInterior d k), (wiredCube d k).Reaches none v := fun v => hrev _ _ (hto v)
  refine ⟨fun v w => (hto v).trans (hfrom w), fun v => ?_⟩
  show ∑ u, (wiredCube d k).adj u v = (wiredCube d k).deg v
  rw [← sum_adj_eq_deg (wiredCube d k) v]
  exact Finset.sum_congr rfl fun u _ => adj_comm u v

/-- The sum of the coordinates of an interior vertex (`0` at the boundary vertex). -/
def coordSum : Option (cubeInterior d k) → ℤ
  | none => 0
  | some y => ∑ i, y.1 i

/-- If no vertex `y + e_i` belongs to `S`, at most `d` of the `2d` out-edges of the interior vertex `y` lead into `S`
(`chapter-solutions.tex`, lines 4148-4149). -/
theorem card_head_mem_le (y : cubeInterior d k) (S : Set (Option (cubeInterior d k))) [DecidablePred (· ∈ S)]
    (hS : ∀ i : Fin d, wire d k (y.1 + Pi.single i 1) ∉ S) :
    (Finset.univ.filter fun i : Fin ((wiredCube d k).deg (some y)) => (wiredCube d k).head (some y) i ∈ S).card
      ≤ d := by
  have hle : (Finset.univ.filter fun i : Fin (2 * d) => wire d k ((zd d).head y.1 i) ∈ S).card
      ≤ (Finset.Ico d (2 * d)).card := by
    refine Finset.card_le_card_of_injOn (fun i => i.val) ?_ (Fin.val_injective.injOn)
    intro i hi
    have hi' : wire d k ((zd d).head y.1 i) ∈ S := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    refine Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨?_, i.isLt⟩)
    show d ≤ i.val
    by_contra hlt
    have hlt' : i.val < d := by omega
    have hh : (zd d).head y.1 i = y.1 + Pi.single ⟨i.val, hlt'⟩ 1 := zdAux_head_lt y.1 i.val i.isLt hlt'
    rw [hh] at hi'
    exact hS _ hi'
  rw [Nat.card_Ico] at hle
  have h2 : 2 * d - d = d := by omega
  rw [h2] at hle
  exact hle

/-- The coordinate sum of `y + e_i` exceeds that of `y` by one. -/
theorem coordSum_wire_add_single (y : cubeInterior d k) (i : Fin d) {w : Option (cubeInterior d k)}
    (hw : wire d k (y.1 + Pi.single i 1) = w) (hne : w ≠ none) : coordSum w = coordSum (some y) + 1 := by
  rcases w with _ | z
  · exact absurd rfl hne
  · have hz : y.1 + Pi.single i 1 = z.1 := wire_eq_some_iff.1 hw
    show ∑ j, z.1 j = ∑ j, y.1 j + 1
    rw [← hz]
    simp [Finset.sum_add_distrib]

/-- The boundary vertex is the sink of `(wiredCube d k).deleteOut none`. -/
theorem val_ne_none (v : ((wiredCube d k).deleteOut none).NonSink) : v.1 ≠ none := by
  intro h
  apply v.2
  rw [h]
  show (if (none : Option (cubeInterior d k)) = none then 0 else (wiredCube d k).deg none) = 0
  exact if_pos rfl

/-- The second step of the solution (`chapter-solutions.tex`, lines 4147-4151): if `Γ` is a nonempty set of non-sink
vertices and `x ∈ Γ` maximizes `x_1 + ⋯ + x_d`, then no `x + e_i` belongs to `Γ`, so `x` has in-degree at most `d` in
`Γ`, while `σ(x) = d`; hence `σ ≡ d` has no forbidden subconfiguration. -/
theorem not_hasForbidden : ¬ ((wiredCube d k).deleteOut none).HasForbidden (fun _ => (d : ℤ)) := by
  classical
  rintro ⟨A, hA, hforb⟩
  obtain ⟨x, hxA, hmax⟩ := Finset.exists_max_image A (fun u => coordSum u.1) hA
  have hlt : (d : ℤ) < ∑ u ∈ A, (((wiredCube d k).deleteOut none).adj u.1 x.1 : ℤ) := hforb x hxA
  have hsum : ∑ u ∈ A, (((wiredCube d k).deleteOut none).adj u.1 x.1 : ℤ)
      = ((∑ u ∈ A, (wiredCube d k).adj x.1 u.1 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [deleteOut_adj_of_ne (wiredCube d k) (val_ne_none u), adj_comm]
  have hcard := sum_adj_eq_card (wiredCube d k) (Subtype.val : ((wiredCube d k).deleteOut none).NonSink → _)
    Subtype.val_injective x.1 A (fun _ => True)
  simp only [if_true, true_and] at hcard
  have hle : (∑ u ∈ A, (wiredCube d k).adj x.1 u.1) ≤ d := by
    rw [hcard]
    obtain ⟨xv, hxv⟩ := x
    rcases xv with _ | y
    · exact absurd rfl (val_ne_none ⟨none, hxv⟩)
    · refine le_trans (Finset.card_le_card ?_) (card_head_mem_le y {v | ∃ w ∈ A, v = w.1} fun i hi => ?_)
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, hi.2⟩
      · obtain ⟨w, hwA, hw⟩ := hi
        have h1 := coordSum_wire_add_single y i hw (val_ne_none w)
        have h2 : coordSum w.1 ≤ coordSum (some y) := hmax w hwA
        omega
  rw [hsum] at hlt
  have hle' : ((∑ u ∈ A, (wiredCube d k).adj x.1 u.1 : ℕ) : ℤ) ≤ d := by exact_mod_cast hle
  omega

/-- The third step of the solution (`chapter-solutions.tex`, lines 4151-4152): every non-sink vertex has out-degree
`2d` and `d ≤ 2d - 1`, so `σ ≡ d` is stable. -/
theorem isStable (hd : 1 ≤ d) : ((wiredCube d k).deleteOut none).IsStable (fun _ => (d : ℤ)) := by
  rintro ⟨v, hv⟩
  rcases v with _ | y
  · exact absurd rfl (val_ne_none ⟨none, hv⟩)
  · have hdeg : ((wiredCube d k).deleteOut none).deg (some y) = 2 * d := by
      rw [deleteOut_deg_of_ne (wiredCube d k) (by simp), wiredCube_deg_some]
    show (d : ℤ) < (((wiredCube d k).deleteOut none).deg (some y) : ℤ)
    rw [hdeg]
    push_cast
    omega

/-- Exercise `x.sandpile.alld.recurrent` (`chapter-solutions.tex`, lines 4145-4154): the sandpile `σ ≡ d` on the cube
`{0, …, k}^d` with wired boundary is stable and has no forbidden subconfiguration, so by `l.defi`
(`Digraph.isRecurrent_iff_not_hasForbidden`) it is recurrent. -/
theorem isRecurrent (hd : 1 ≤ d) : ((wiredCube d k).deleteOut none).IsRecurrent (fun _ => (d : ℤ)) :=
  (isRecurrent_iff_not_hasForbidden (wiredCube d k) (isEulerian hd) none (isStable hd)).2 not_hasForbidden

end LaplacianGrowth.WiredCube
