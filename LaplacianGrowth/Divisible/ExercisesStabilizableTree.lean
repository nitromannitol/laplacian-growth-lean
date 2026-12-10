import LaplacianGrowth.Divisible.LeastAction
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# An infinite tree on which the constant configuration `2` stabilizes

`chapter-divisible-sandpile.tex`, lines 1600-1614 (exercise `x.2explodes`, part (b)), solution in
`chapter-solutions.tex`, lines 4614-4630: the rooted tree in which each vertex at depth `k` has `q_k = 2 + k²`
children. With `a_0 = 1/2` and `a_k = (1 + a_{k-1}) / (2 + k²)`, the function `f(v) = ∑_{j ≥ k} a_j` for `v` of depth
`k` is nonnegative and has `Δf = -1`, so it belongs to `𝓕_σ` for `σ ≡ 2`, which therefore stabilizes.

A vertex of depth `k` is the list `[c_{k-1}, …, c_0]` of the choices of children on the way from the root, the most
recent first, with `c_i < 2 + i²`; the root is the empty list and the parent of a nonempty list is its tail.
-/

namespace LaplacianGrowth.StabilizableTree

/-! ### The tree -/

/-- The lists that are vertices: the choice made at depth `i` is one of the `2 + i²` children. -/
def Valid : List ℕ → Prop
  | [] => True
  | c :: l => c < 2 + l.length ^ 2 ∧ Valid l

theorem valid_nil : Valid [] := show True from trivial

theorem valid_cons {c : ℕ} {l : List ℕ} (hc : c < 2 + l.length ^ 2) (h : Valid l) : Valid (c :: l) :=
  show c < 2 + l.length ^ 2 ∧ Valid l from ⟨hc, h⟩

theorem Valid.tail {c : ℕ} {l : List ℕ} (h : Valid (c :: l)) : Valid l :=
  (show c < 2 + l.length ^ 2 ∧ Valid l from h).2

theorem Valid.head_lt {c : ℕ} {l : List ℕ} (h : Valid (c :: l)) : c < 2 + l.length ^ 2 :=
  (show c < 2 + l.length ^ 2 ∧ Valid l from h).1

/-- The vertices of the tree; the depth of a vertex is the length of its list. -/
abbrev Vertex : Type := {l : List ℕ // Valid l}

/-- The degree: the root has `q_0 = 2` children, a vertex of depth `k ≥ 1` has `q_k = 2 + k²` children and a
parent. -/
def degL : List ℕ → ℕ
  | [] => 2
  | _ :: l => 2 + (l.length + 1) ^ 2 + 1

/-- The neighbours: the children first, then (except at the root) the parent. -/
def headL : (l : List ℕ) → Valid l → Fin (degL l) → Vertex
  | [], _, i => ⟨[i.1], valid_cons (Nat.lt_of_lt_of_le i.2 (by simp [degL])) valid_nil⟩
  | c :: l, h, i =>
    if hi : i.1 < 2 + (l.length + 1) ^ 2 then ⟨i.1 :: c :: l, valid_cons hi h⟩ else ⟨l, h.tail⟩

/-- The rooted tree in which each vertex at depth `k` has `q_k = 2 + k²` children (solution line 4614), with each
edge in both orientations. -/
def tree : Digraph Vertex where
  deg v := degL v.1
  head v i := headL v.1 v.2 i

theorem val_head_of_lt (c : ℕ) (l : List ℕ) (h : Valid (c :: l)) (i : Fin (tree.deg ⟨c :: l, h⟩))
    (hi : i.1 < 2 + (l.length + 1) ^ 2) : (tree.head ⟨c :: l, h⟩ i).1 = i.1 :: c :: l := by
  have h1 : tree.head ⟨c :: l, h⟩ i = ⟨i.1 :: c :: l, valid_cons hi h⟩ := dif_pos hi
  exact congrArg Subtype.val h1

theorem val_head_of_not_lt (c : ℕ) (l : List ℕ) (h : Valid (c :: l)) (i : Fin (tree.deg ⟨c :: l, h⟩))
    (hi : ¬ i.1 < 2 + (l.length + 1) ^ 2) : (tree.head ⟨c :: l, h⟩ i).1 = l := by
  have h1 : tree.head ⟨c :: l, h⟩ i = ⟨l, h.tail⟩ := dif_neg hi
  exact congrArg Subtype.val h1

theorem head_ne (v : Vertex) (i : Fin (tree.deg v)) : tree.head v i ≠ v := by
  obtain ⟨l, h⟩ := v
  intro heq
  have hval : (tree.head ⟨l, h⟩ i).1 = l := congrArg Subtype.val heq
  cases l with
  | nil => exact List.cons_ne_nil i.1 [] hval
  | cons c l =>
    by_cases hi : i.1 < 2 + (l.length + 1) ^ 2
    · rw [val_head_of_lt c l h i hi] at hval
      have := congrArg List.length hval
      simp only [List.length_cons] at this
      omega
    · rw [val_head_of_not_lt c l h i hi] at hval
      have := congrArg List.length hval
      simp only [List.length_cons] at this
      omega

theorem head_injective (v : Vertex) : Function.Injective (tree.head v) := by
  obtain ⟨l, h⟩ := v
  intro i j hij
  have hval : (tree.head ⟨l, h⟩ i).1 = (tree.head ⟨l, h⟩ j).1 := congrArg Subtype.val hij
  cases l with
  | nil =>
    have hval' : ([i.1] : List ℕ) = [j.1] := hval
    exact Fin.ext (List.cons.inj hval').1
  | cons c l =>
    have hi2 : i.1 < 2 + (l.length + 1) ^ 2 + 1 := i.2
    have hj2 : j.1 < 2 + (l.length + 1) ^ 2 + 1 := j.2
    by_cases hi : i.1 < 2 + (l.length + 1) ^ 2 <;> by_cases hj : j.1 < 2 + (l.length + 1) ^ 2
    · rw [val_head_of_lt c l h i hi, val_head_of_lt c l h j hj] at hval
      exact Fin.ext (List.cons.inj hval).1
    · rw [val_head_of_lt c l h i hi, val_head_of_not_lt c l h j hj] at hval
      have := congrArg List.length hval
      simp only [List.length_cons] at this
      omega
    · rw [val_head_of_not_lt c l h i hi, val_head_of_lt c l h j hj] at hval
      have := congrArg List.length hval
      simp only [List.length_cons] at this
      omega
    · exact Fin.ext ((Nat.le_antisymm (Nat.le_of_lt_succ hi2) (Nat.le_of_not_lt hi)).trans
        (Nat.le_antisymm (Nat.le_of_lt_succ hj2) (Nat.le_of_not_lt hj)).symm)

/-- The tree is a simple graph: no loops, no multiple edges. -/
theorem isSimple : tree.IsSimple :=
  show (∀ v i, tree.head v i ≠ v) ∧ ∀ v, Function.Injective (tree.head v) from ⟨head_ne, head_injective⟩

/-- A vertex is adjacent to each of its children. -/
theorem adj_cons (c : ℕ) (l : List ℕ) (h : Valid (c :: l)) : tree.Adj ⟨l, h.tail⟩ ⟨c :: l, h⟩ := by
  cases l with
  | nil =>
    have hc : c < 2 := by simpa using h.head_lt
    exact ⟨⟨c, hc⟩, Subtype.ext rfl⟩
  | cons d m =>
    have hc : c < 2 + (m.length + 1) ^ 2 := h.head_lt
    refine ⟨⟨c, Nat.lt_succ_of_lt hc⟩, Subtype.ext ?_⟩
    exact val_head_of_lt d m h.tail ⟨c, Nat.lt_succ_of_lt hc⟩ hc

/-- A vertex other than the root is adjacent to its parent. -/
theorem adj_tail (c : ℕ) (l : List ℕ) (h : Valid (c :: l)) : tree.Adj ⟨c :: l, h⟩ ⟨l, h.tail⟩ :=
  ⟨⟨2 + (l.length + 1) ^ 2, Nat.lt_succ_self _⟩,
    Subtype.ext (val_head_of_not_lt c l h ⟨2 + (l.length + 1) ^ 2, Nat.lt_succ_self _⟩ (lt_irrefl _))⟩

/-- Two vertices are adjacent exactly when one is the parent of the other. -/
theorem adj_iff (v w : Vertex) :
    tree.Adj v w ↔ (v.1 ≠ [] ∧ w.1 = v.1.tail) ∨ (w.1 ≠ [] ∧ v.1 = w.1.tail) := by
  constructor
  · obtain ⟨l, h⟩ := v
    cases l with
    | nil =>
      rintro ⟨i, rfl⟩
      exact Or.inr ⟨List.cons_ne_nil i.1 [], rfl⟩
    | cons c l =>
      rintro ⟨i, rfl⟩
      by_cases hi : i.1 < 2 + (l.length + 1) ^ 2
      · have hv := val_head_of_lt c l h i hi
        exact Or.inr ⟨by rw [hv]; exact List.cons_ne_nil _ _, (congrArg List.tail hv).symm⟩
      · have hv := val_head_of_not_lt c l h i hi
        exact Or.inl ⟨List.cons_ne_nil c l, hv⟩
  · rintro (⟨hv, hw⟩ | ⟨hw, hv⟩)
    · obtain ⟨l, h⟩ := v
      cases l with
      | nil => exact absurd rfl hv
      | cons c l =>
        have hwv : w = ⟨l, h.tail⟩ := Subtype.ext hw
        rw [hwv]
        exact adj_tail c l h
    · obtain ⟨m, hm⟩ := w
      cases m with
      | nil => exact absurd rfl hw
      | cons d m =>
        have hvw : v = ⟨m, hm.tail⟩ := Subtype.ext hv
        rw [hvw]
        exact adj_cons d m hm

/-- The tree is undirected. -/
theorem isSymmetric : tree.IsSymmetric := fun v w => by
  rw [adj_iff, adj_iff]
  exact Or.comm

theorem reaches_root : ∀ (l : List ℕ) (h : Valid l),
    tree.Reaches ⟨[], valid_nil⟩ ⟨l, h⟩ ∧ tree.Reaches ⟨l, h⟩ ⟨[], valid_nil⟩
  | [], _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | c :: l, h =>
    ⟨Relation.ReflTransGen.tail (reaches_root l h.tail).1 (adj_cons c l h),
      Relation.ReflTransGen.head (adj_tail c l h) (reaches_root l h.tail).2⟩

/-- The tree is connected: every vertex is joined to the root. -/
theorem isStronglyConnected : tree.IsStronglyConnected := fun v w =>
  Relation.ReflTransGen.trans (reaches_root v.1 v.2).2 (reaches_root w.1 w.2).1

theorem valid_replicate (n : ℕ) : Valid (List.replicate n 0) := by
  induction n with
  | zero => exact valid_nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact valid_cons (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_add_right 2 _)) ih

/-- The tree is infinite: it has a vertex at every depth. -/
instance : Infinite Vertex :=
  Infinite.of_injective (fun n : ℕ => (⟨List.replicate n 0, valid_replicate n⟩ : Vertex)) fun m n hmn => by
    have := congrArg (fun v : Vertex => v.1.length) hmn
    simpa using this

/-! ### The function `f` of the solution -/

/-- Solution lines 4615-4618: `a_0 = 1/2` and `a_k = (1 + a_{k-1}) / (2 + k²)` for `k ≥ 1`. -/
noncomputable def aSeq : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => (1 + aSeq k) / (2 + ((k : ℝ) + 1) ^ 2)

theorem aSeq_zero : aSeq 0 = 1 / 2 := by rw [aSeq]

theorem aSeq_succ (k : ℕ) : aSeq (k + 1) = (1 + aSeq k) / (2 + ((k : ℝ) + 1) ^ 2) := by rw [aSeq]

/-- Solution lines 4620-4622: by induction `0 < a_k ≤ 1`. -/
theorem aSeq_pos_le_one (k : ℕ) : 0 < aSeq k ∧ aSeq k ≤ 1 := by
  induction k with
  | zero =>
    rw [aSeq_zero]
    norm_num
  | succ k ih =>
    have hden : (0 : ℝ) < 2 + ((k : ℝ) + 1) ^ 2 := by positivity
    rw [aSeq_succ]
    refine ⟨div_pos (by linarith [ih.1]) hden, ?_⟩
    rw [div_le_one hden]
    linarith [ih.2, sq_nonneg ((k : ℝ) + 1)]

/-- Solution lines 4620-4622: `a_k ≤ 2 / (2 + k²)` for `k ≥ 1`. -/
theorem aSeq_succ_le (k : ℕ) : aSeq (k + 1) ≤ 2 / (2 + ((k : ℝ) + 1) ^ 2) := by
  rw [aSeq_succ]
  gcongr
  linarith [(aSeq_pos_le_one k).2]

/-- Solution lines 4620-4622: hence `∑_j a_j < ∞`. -/
theorem summable_aSeq : Summable aSeq := by
  rw [← summable_nat_add_iff 1]
  have hs : Summable fun k : ℕ => 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k => (aSeq_pos_le_one (k + 1)).1.le) (fun k => ?_) hs
  calc aSeq (k + 1) ≤ 2 / (2 + ((k : ℝ) + 1) ^ 2) := aSeq_succ_le k
    _ ≤ 2 / ((k : ℝ) + 1) ^ 2 := by
      gcongr
      linarith
    _ = 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      push_cast
      ring

/-- Solution line 4622: `∑_{j ≥ k} a_j`, the value of `f` at depth `k`. -/
noncomputable def tailSum (k : ℕ) : ℝ := ∑' j, aSeq (j + k)

theorem tailSum_nonneg (k : ℕ) : 0 ≤ tailSum k := tsum_nonneg fun j => (aSeq_pos_le_one (j + k)).1.le

theorem tailSum_eq (k : ℕ) : tailSum k = aSeq k + tailSum (k + 1) := by
  have hs : Summable fun j => aSeq (j + k) := (summable_nat_add_iff k).2 summable_aSeq
  have h := hs.tsum_eq_zero_add
  simp only [zero_add] at h
  unfold tailSum
  rw [h]
  exact congrArg (aSeq k + ·) (tsum_congr fun b => by rw [add_assoc, add_comm 1 k])

/-- Solution line 4622: `f(v) = ∑_{j ≥ k} a_j` when `v` has depth `k`. -/
noncomputable def potential (v : Vertex) : ℝ := tailSum v.1.length

/-- Solution line 4629: `Δf = -2a_0 = -1` at the root. -/
theorem laplacian_potential_nil (h : Valid []) : tree.laplacian potential ⟨[], h⟩ = -1 := by
  have hterm : ∀ i : Fin (tree.deg ⟨[], h⟩),
      potential (tree.head ⟨[], h⟩ i) - potential ⟨[], h⟩ = tailSum 1 - tailSum 0 := fun i => rfl
  have hsum : tree.laplacian potential ⟨[], h⟩ = ∑ _i : Fin 2, (tailSum 1 - tailSum 0) :=
    Finset.sum_congr rfl fun i _ => hterm i
  have e : tailSum 0 = aSeq 0 + tailSum 1 := tailSum_eq 0
  have e0 := aSeq_zero
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

/-- Solution lines 4623-4627: `Δf(v) = a_{k-1} - q_k a_k = -1` at a vertex `v` of depth `k ≥ 1`. -/
theorem laplacian_potential_cons (c : ℕ) (l : List ℕ) (h : Valid (c :: l)) :
    tree.laplacian potential ⟨c :: l, h⟩ = -1 := by
  have hq : ((2 + (l.length + 1) ^ 2 : ℕ) : ℝ) = 2 + ((l.length : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have h1 : ∀ j : Fin (2 + (l.length + 1) ^ 2),
      potential (tree.head ⟨c :: l, h⟩ (Fin.castSucc j)) - tailSum (l.length + 1)
        = tailSum (l.length + 2) - tailSum (l.length + 1) := fun j =>
    congrArg (fun m : List ℕ => tailSum m.length - tailSum (l.length + 1))
      (val_head_of_lt c l h (Fin.castSucc j) (by simp))
  have h2 : potential (tree.head ⟨c :: l, h⟩ (Fin.last (2 + (l.length + 1) ^ 2))) - tailSum (l.length + 1)
      = tailSum l.length - tailSum (l.length + 1) :=
    congrArg (fun m : List ℕ => tailSum m.length - tailSum (l.length + 1))
      (val_head_of_not_lt c l h (Fin.last (2 + (l.length + 1) ^ 2)) (by simp))
  have hsum : tree.laplacian potential ⟨c :: l, h⟩ = ∑ i : Fin (2 + (l.length + 1) ^ 2 + 1),
      (potential (tree.head ⟨c :: l, h⟩ i) - tailSum (l.length + 1)) := rfl
  have e1 : tailSum l.length = aSeq l.length + tailSum (l.length + 1) := tailSum_eq l.length
  have e2 : tailSum (l.length + 1) = aSeq (l.length + 1) + tailSum (l.length + 2) := tailSum_eq (l.length + 1)
  have hpos : (0 : ℝ) < 2 + ((l.length : ℝ) + 1) ^ 2 := by positivity
  have e4 : (2 + ((l.length : ℝ) + 1) ^ 2) * aSeq (l.length + 1) = 1 + aSeq l.length := by
    have hne : (2 : ℝ) + ((l.length : ℝ) + 1) ^ 2 ≠ 0 := hpos.ne'
    rw [aSeq_succ]
    field_simp
  rw [hsum, Fin.sum_univ_castSucc]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hq]
  linear_combination (-(2 + ((l.length : ℝ) + 1) ^ 2)) * e2 - e4 + e1

/-- Solution lines 4623-4628: `Δf = -1` at every vertex. -/
theorem laplacian_potential (v : Vertex) : tree.laplacian potential v = -1 := by
  obtain ⟨l, h⟩ := v
  cases l with
  | nil => exact laplacian_potential_nil h
  | cons c l => exact laplacian_potential_cons c l h

/-- Exercise `x.2explodes` (b), solution lines 4628-4630: `f ≥ 0` belongs to the family `𝓕_σ` for `σ ≡ 2`, so
`σ ≡ 2` stabilizes on the tree, by the least action principle. -/
theorem divStabilizes_two : tree.DivStabilizes (fun _ => 2) := by
  rw [Digraph.divStabilizes_iff_nonempty tree isSimple isStronglyConnected]
  refine ⟨potential, fun v => tailSum_nonneg _, fun v => ?_⟩
  show (2 : ℝ) + tree.laplacian potential v ≤ 1
  rw [laplacian_potential]
  norm_num

/-! ### The graph is a tree -/

theorem ne_of_adj {v w : Vertex} (h : tree.Adj v w) : v ≠ w := by
  obtain ⟨i, hi⟩ := h
  exact fun hvw => head_ne v i (hi.trans hvw.symm)

/-- The undirected graph of the tree is connected. -/
theorem connected : (SimpleGraph.fromRel tree.Adj).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y => ?_, ⟨⟨[], valid_nil⟩⟩⟩
  have h := isStronglyConnected x y
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hbc ih =>
    exact ih.trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨ne_of_adj hbc, Or.inl hbc⟩))

theorem suffix_tail_iff (a b : List ℕ) (hb : b ≠ []) (hab : a ≠ b) : a <:+ b ↔ a <:+ b.tail := by
  cases b with
  | nil => exact absurd rfl hb
  | cons d t =>
    rw [List.suffix_cons_iff, List.tail_cons]
    exact or_iff_right hab

/-- After the edge between `c` and its parent `p` is deleted, an edge joins two descendants of `c` or two vertices
that are not descendants of `c` (`x` is a descendant of `c` when the list of `c` is a suffix of the list of `x`). -/
theorem suffix_iff_of_adj (c p : Vertex) (hp : p.1 = c.1.tail) (x y : Vertex)
    (hxy : ((SimpleGraph.fromRel tree.Adj).deleteEdges {s(c, p)}).Adj x y) : c.1 <:+ x.1 ↔ c.1 <:+ y.1 := by
  rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromRel_adj] at hxy
  obtain ⟨⟨-, hadj⟩, hnot⟩ := hxy
  have hadj' : tree.Adj x y := hadj.elim id (isSymmetric y x).1
  rw [adj_iff] at hadj'
  rcases hadj' with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · have hne : c.1 ≠ x.1 := by
      intro hcx
      apply hnot
      have hxc : x = c := Subtype.ext hcx.symm
      have hyp : y = p := Subtype.ext (by rw [hy, hp, hcx])
      rw [hxc, hyp]
      exact Set.mem_singleton _
    rw [hy]
    exact suffix_tail_iff c.1 x.1 hx hne
  · have hne : c.1 ≠ y.1 := by
      intro hcy
      apply hnot
      have hyc : y = c := Subtype.ext hcy.symm
      have hxp : x = p := Subtype.ext (by rw [hx, hp, hcy])
      rw [hyc, hxp]
      exact Set.mem_singleton_iff.2 Sym2.eq_swap
    rw [hx]
    exact (suffix_tail_iff c.1 y.1 hy hne).symm

/-- The edge between a vertex `c` and its parent `p` is a bridge: once it is deleted, the vertices reachable from `c`
are descendants of `c`, and `p` is not one. -/
theorem not_reachable_parent (c p : Vertex) (hc : c.1 ≠ []) (hp : p.1 = c.1.tail) :
    ¬ ((SimpleGraph.fromRel tree.Adj).deleteEdges {s(c, p)}).Reachable c p := by
  intro hreach
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  have hall : ∀ y, Relation.ReflTransGen ((SimpleGraph.fromRel tree.Adj).deleteEdges {s(c, p)}).Adj c y →
      c.1 <:+ y.1 := by
    intro y hy
    induction hy with
    | refl => exact List.suffix_refl _
    | tail _ hbc ih => exact (suffix_iff_of_adj c p hp _ _ hbc).1 ih
  have hlen := (hall p hreach).length_le
  rw [hp, List.length_tail] at hlen
  have hpos := List.length_pos_iff.2 hc
  omega

/-- The undirected graph of the tree is acyclic: every edge is a bridge. -/
theorem isAcyclic : (SimpleGraph.fromRel tree.Adj).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  rw [SimpleGraph.fromRel_adj] at hvw
  have hadj : tree.Adj v w := hvw.2.elim id (isSymmetric w v).1
  rw [adj_iff] at hadj
  rw [SimpleGraph.isBridge_iff]
  rcases hadj with ⟨hv, hw⟩ | ⟨hw, hv⟩
  · exact not_reachable_parent v w hv hw
  · rw [Sym2.eq_swap]
    exact fun h => not_reachable_parent w v hw hv h.symm

/-- The undirected graph of the tree is a tree. -/
theorem isTree : (SimpleGraph.fromRel tree.Adj).IsTree := ⟨connected, isAcyclic⟩

/-- Exercise `x.2explodes` (b): an infinite locally finite tree on which `σ ≡ 2` stabilizes. -/
theorem exists_tree_divStabilizes_two :
    ∃ (V : Type) (_ : DecidableEq V) (G : Digraph V), G.IsSimple ∧ G.IsSymmetric ∧ G.IsStronglyConnected ∧
      Nontrivial V ∧ Infinite V ∧ (SimpleGraph.fromRel G.Adj).IsTree ∧ G.DivStabilizes (fun _ => 2) :=
  ⟨Vertex, inferInstance, tree, isSimple, isSymmetric, isStronglyConnected, inferInstance, inferInstance, isTree,
    divStabilizes_two⟩

end LaplacianGrowth.StabilizableTree
