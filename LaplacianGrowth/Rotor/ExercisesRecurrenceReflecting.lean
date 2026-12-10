import LaplacianGrowth.Rotor.CircuitConverseSetup
import LaplacianGrowth.Graph.UndirectedLemmas
import LaplacianGrowth.Sandpile.InfiniteGraph

/-!
# Reflecting boundaries and a recurrent rotor configuration on a general graph

`chapter-rotor-basic.tex`, exercises `x.reflecting.general.graph` and `x.recurrent.rotor.general.graph`; their solutions
are `chapter-solutions.tex`, lines 5127-5133 and 5135-5145. At each vertex `y` the edges from `y` to a chosen set are
listed consecutively at the start of the cyclic order, and the initial rotor is placed immediately before the first of
them (at the last edge of the order).

A rotor mechanism on a locally finite simple graph `H` is a simple digraph with the adjacency of `H`; its cyclic order at
`v` is the numbering of the out-edges of `v`.
-/

namespace LaplacianGrowth.ExercisesRecurrence

open Digraph

variable {V : Type*}

/-- A locally finite simple graph, with each edge replaced by its two orientations, is a simple digraph. -/
theorem toDigraph_isSimple (H : SimpleGraph V) [H.LocallyFinite] : H.toDigraph.IsSimple := by
  refine ⟨fun v i h => ?_, fun v => H.toDigraph_head_injective v⟩
  have hadj := H.toDigraph_head_adj v i
  rw [h] at hadj
  exact H.irrefl hadj

/-- Solution lines 5128-5129: at each vertex `v`, list all edges from `v` to the set `P v` consecutively at the start
of the cyclic order at `v`. The out-edges of every vertex are renumbered so that those with head in `P v` are the first
`K v` ones. -/
theorem exists_perm_first (G : Digraph V) (P : V → Set V) :
    ∃ π : (v : V) → Equiv.Perm (Fin (G.deg v)), ∃ K : V → ℕ,
      ∀ v (i : Fin (G.deg v)), G.head v (π v i) ∈ P v ↔ (i : ℕ) < K v := by
  classical
  have h : ∀ v : V, ∃ π : Equiv.Perm (Fin (G.deg v)), ∃ K : ℕ,
      ∀ i : Fin (G.deg v), G.head v (π i) ∈ P v ↔ (i : ℕ) < K := by
    intro v
    obtain ⟨π, hπ⟩ := exists_perm_fin_prop_first (G.deg v) (fun j => G.head v j ∈ P v)
    exact ⟨π, _, hπ⟩
  choose π K hπ using h
  exact ⟨π, K, fun v i => hπ v i⟩

/-- Solution lines 5128-5129, on a locally finite simple graph `H`: a rotor mechanism on `H` (a simple digraph `G` with
the adjacency of `H`) in which, at each vertex `v`, the edges from `v` to `P v` are the first `K v` edges of the cyclic
order. -/
theorem exists_mechanism_first (H : SimpleGraph V) [H.LocallyFinite] (P : V → Set V) :
    ∃ G : Digraph V, G.IsSimple ∧ (∀ x y, G.Adj x y ↔ H.Adj x y) ∧ ∃ K : V → ℕ,
      ∀ v (i : Fin (G.deg v)), G.head v i ∈ P v ↔ (i : ℕ) < K v := by
  obtain ⟨π, K, hK⟩ := exists_perm_first H.toDigraph P
  exact ⟨cvSetup_reindex H.toDigraph π, cvSetup_reindex_isSimple H.toDigraph (toDigraph_isSimple H) π,
    fun x y => (cvSetup_reindex_adj H.toDigraph π x y).trans (H.toDigraph_Adj_iff x y), K, fun v i => hK v i⟩

/-- Solution lines 5129-5131: place the initial rotor `r` immediately before the first edge to `S` (at the last edge
of the cyclic order at `y`, whose first `K` edges are the edges to `S`). Successive departures from `y` then use every
edge to `S` before an edge to `V ∖ S`: if the `k`-th advance of the rotor points outside `S`, every neighbour `w ∈ S` of
`y` was pointed at by an earlier advance. -/
theorem exists_lt_iterate_head_eq (H : Digraph V) (y : V) (S : Set V) (K : ℕ)
    (key : ∀ i : Fin (H.deg y), H.head y i ∈ S ↔ (i : ℕ) < K) (r : Fin (H.deg y)) (hr : (r : ℕ) + 1 = H.deg y)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ H.deg y) (hout : H.head y ((finRotate (H.deg y))^[k] r) ∉ S) (w : V)
    (hw : w ∈ S) (hadj : H.Adj y w) : ∃ j, 1 ≤ j ∧ j < k ∧ H.head y ((finRotate (H.deg y))^[j] r) = w := by
  have hdy : 0 < H.deg y := by omega
  have hiv : ∀ j, 1 ≤ j → j ≤ H.deg y → (((finRotate (H.deg y))^[j] r : Fin (H.deg y)) : ℕ) = j - 1 :=
    fun j h1 h2 => cvSetup_iter_last (H.deg y) hdy r hr j h1 h2
  have hki : k - 1 < H.deg y := by omega
  have hk_eq : (finRotate (H.deg y))^[k] r = ⟨k - 1, hki⟩ := Fin.ext (hiv k hk1 hkd)
  have hK : K ≤ k - 1 := by
    by_contra hlt
    apply hout
    rw [hk_eq]
    exact (key ⟨k - 1, hki⟩).2 (not_le.1 hlt)
  obtain ⟨i, hi⟩ := hadj
  have hiK : (i : ℕ) < K := (key i).1 (by rw [hi]; exact hw)
  have hiH : (i : ℕ) < H.deg y := i.isLt
  refine ⟨(i : ℕ) + 1, by omega, by omega, ?_⟩
  have hj : (finRotate (H.deg y))^[(i : ℕ) + 1] r = i :=
    Fin.ext (by rw [hiv ((i : ℕ) + 1) (by omega) (by omega)]; omega)
  rw [hj]
  exact hi

/-- `x.reflecting.general.graph` (solution lines 5127-5133): on a locally finite simple graph `H`, for a set `S` of
vertices there are a rotor mechanism (a simple digraph `G` with the adjacency of `H`) and a rotor configuration (a rotor
at each vertex of positive out-degree) such that at every vertex `y` with a rotor, the rotor at `y` is sent to every
neighbour of `y` in `S` before it is first sent to a neighbour outside `S`; in particular `S` has a reflecting boundary.
The choice of the solution is made at every vertex, not only on `∂S` ("elsewhere, choose the mechanism and rotors
arbitrarily"). -/
theorem exists_reflecting (H : SimpleGraph V) [H.LocallyFinite] (S : Set V) :
    ∃ G : Digraph V, G.IsSimple ∧ (∀ x y, G.Adj x y ↔ H.Adj x y) ∧
      ∃ ρ : G.RotorConfig {v | G.deg v = 0}, ∀ y, ∀ hd : y ∉ {v | G.deg v = 0}, ∀ k, 1 ≤ k → k ≤ G.deg y →
        G.head y ((finRotate _)^[k] (ρ ⟨y, hd⟩)) ∉ S →
          ∀ w ∈ S, G.Adj y w → ∃ j, 1 ≤ j ∧ j < k ∧ G.head y ((finRotate _)^[j] (ρ ⟨y, hd⟩)) = w := by
  obtain ⟨G, hs, hadj, K, hK⟩ := exists_mechanism_first H (fun _ => S)
  have hpos : ∀ v : {v : V // v ∉ {v | G.deg v = 0}}, G.deg v.1 - 1 < G.deg v.1 := fun v => by
    have h : G.deg v.1 ≠ 0 := v.2
    omega
  refine ⟨G, hs, hadj, fun v => ⟨G.deg v.1 - 1, hpos v⟩, fun y hd k hk1 hkd hout w hw hyw => ?_⟩
  have hr : ((⟨G.deg y - 1, hpos ⟨y, hd⟩⟩ : Fin (G.deg y)) : ℕ) + 1 = G.deg y := by
    have h : G.deg y ≠ 0 := hd
    show G.deg y - 1 + 1 = G.deg y
    omega
  exact exists_lt_iterate_head_eq G y S (K y) (hK y) ⟨G.deg y - 1, hpos ⟨y, hd⟩⟩ hr k hk1 hkd hout w hw hyw

/-! ### `x.recurrent.rotor.general.graph`: the sets `S_n` (solution lines 5136-5140)

FILL: the solution asserts that "by local finiteness there is an increasing sequence `o ∈ S_1 ⊂ S_2 ⊂ ⋯` of finite
connected sets whose union is `V` and which satisfy `S_{n+1} ⊇ S_n ∪ ∂S_n`, and the boundaries `∂S_n` are pairwise
disjoint". The sets are taken to be the balls `S_n = {x : dist(o, x) ≤ n}`; the next lemmas give these properties. -/

/-- The ball `S_n = {x : dist(o, x) ≤ n}` is finite (FILL for solution line 5137, by local finiteness). -/
theorem ball_finite (H : SimpleGraph V) [H.LocallyFinite] (hc : H.Connected) (o : V) (n : ℕ) :
    {x | H.dist o x ≤ n}.Finite := by
  refine (InfiniteGraph.finite_distBall H hc (Set.finite_singleton o) (n : ℤ)).subset ?_
  intro x hx
  have hx' : H.dist o x ≤ n := hx
  exact ⟨o, rfl, by exact_mod_cast hx'⟩

/-- `S_{n+1} ⊇ S_n ∪ ∂S_n` for the balls `S_n = {x : dist(o, x) ≤ n}` (FILL for solution lines 5138-5139), for a
digraph `G` with the adjacency of `H`. -/
theorem ball_union_outerBoundary_subset (H : SimpleGraph V) (hc : H.Connected) (G : Digraph V)
    (hadj : ∀ x y, G.Adj x y ↔ H.Adj x y) (o : V) (n : ℕ) :
    {x | H.dist o x ≤ n} ∪ G.outerBoundary {x | H.dist o x ≤ n} ⊆ {x | H.dist o x ≤ n + 1} := by
  rintro y (hy | ⟨-, x, hx, hxy⟩)
  · have h : H.dist o y ≤ n := hy
    show H.dist o y ≤ n + 1
    omega
  · have hx' : H.dist o x ≤ n := hx
    have h1 : H.dist o y ≤ H.dist o x + H.dist x y := hc.dist_triangle
    have h2 : H.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 ((hadj x y).1 hxy)
    show H.dist o y ≤ n + 1
    omega

/-- A walk of `H` all of whose vertices lie in `S` is a path inside `S` in a digraph `G` with the adjacency of `H`. -/
theorem reflTransGen_of_walk (H : SimpleGraph V) (G : Digraph V) (hadj : ∀ x y, G.Adj x y ↔ H.Adj x y) (S : Set V) :
    ∀ {a b : V} (p : H.Walk a b), (∀ x ∈ p.support, x ∈ S) →
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) a b := by
  intro a b p
  induction p with
  | nil => intro _; exact Relation.ReflTransGen.refl
  | @cons a c b h q ih =>
    intro hS
    have ha : a ∈ S := hS a (SimpleGraph.Walk.start_mem_support _)
    have hsub : ∀ x ∈ q.support, x ∈ S := fun x hx =>
      hS x (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hx)
    have hcS : c ∈ S := hsub c (SimpleGraph.Walk.start_mem_support q)
    exact Relation.ReflTransGen.head ⟨ha, hcS, (hadj a c).2 h⟩ (ih hsub)

/-- The balls `S_n = {x : dist(o, x) ≤ n}` are connected sets (FILL for solution line 5137): every vertex of a
shortest walk from `o` to a vertex of `S_n` lies in `S_n`. -/
theorem ball_isConnectedSet (H : SimpleGraph V) (hc : H.Connected) (G : Digraph V)
    (hadj : ∀ x y, G.Adj x y ↔ H.Adj x y) (o : V) (n : ℕ) : G.IsConnectedSet {x | H.dist o x ≤ n} := by
  classical
  have hmem : ∀ u : V, H.dist o u ≤ n → ∀ (p : H.Walk o u), p.length = H.dist o u →
      ∀ x ∈ p.support, x ∈ {x | H.dist o x ≤ n} := by
    intro u hu p hp x hx
    have h1 : H.dist o x ≤ (p.takeUntil x hx).length := SimpleGraph.dist_le _
    have h2 := p.length_takeUntil_le_length hx
    show H.dist o x ≤ n
    omega
  intro u hu w hw
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist o u
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist o w
  refine reflTransGen_of_walk H G hadj _ (p.reverse.append q) fun x hx => ?_
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
  rcases hx with hx | hx
  · exact hmem u hu p hp x hx
  · exact hmem w hw q hq x hx

/-- Solution lines 5140-5142: making the cyclic-order and initial-rotor choices of `x.reflecting.general.graph` at
every vertex of `⋃_n ∂S_n` gives each `S_n` a reflecting boundary. Since `S_{n+1} ⊇ S_n ∪ ∂S_n`, the boundaries `∂S_n`
are pairwise disjoint (`Digraph.outerBoundary_disjoint`), so each `y ∈ ∂S_n` belongs to one `n`, and the edges from `y`
to `S_n` are listed first at `y`, with the initial rotor immediately before them. -/
theorem exists_reflecting_layers (G : Digraph V) (hs : G.IsSimple) (hpos : ∀ v, 0 < G.deg v) (S : ℕ → Set V)
    (hgrow : ∀ n, 1 ≤ n → S n ∪ G.outerBoundary (S n) ⊆ S (n + 1)) :
    ∃ G' : Digraph V, G'.IsSimple ∧ (∀ v w, G'.Adj v w ↔ G.Adj v w) ∧
      ∃ ρ : G'.RotorConfig (∅ : Set V), ∀ n, 1 ≤ n → G'.HasReflectingBoundary (S n) ρ := by
  classical
  -- the set whose edges are listed first at `y`: `S n` for the one `n` with `y ∈ ∂S n`
  obtain ⟨P, hP⟩ : ∃ P : V → Set V, ∀ n, 1 ≤ n → ∀ y ∈ G.outerBoundary (S n), P y = S n := by
    refine ⟨fun v => if hb : ∃ n, 1 ≤ n ∧ v ∈ G.outerBoundary (S n) then S (Classical.choose hb) else ∅, ?_⟩
    intro n hn y hy
    have hb : ∃ n, 1 ≤ n ∧ y ∈ G.outerBoundary (S n) := ⟨n, hn, hy⟩
    have hch : Classical.choose hb = n := by
      obtain ⟨hm1, hym⟩ := Classical.choose_spec hb
      rcases lt_trichotomy (Classical.choose hb) n with h | h | h
      · exact absurd hy (Set.disjoint_left.1 (G.outerBoundary_disjoint S hgrow hm1 h) hym)
      · exact h
      · exact absurd hym (Set.disjoint_left.1 (G.outerBoundary_disjoint S hgrow hn h) hy)
    try dsimp only
    rw [dif_pos hb, hch]
  obtain ⟨π, K, hK⟩ := exists_perm_first G P
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (cvSetup_reindex G π).RotorConfig (∅ : Set V), ∀ v (hv : v ∉ (∅ : Set V)),
      ((ρ ⟨v, hv⟩ : Fin ((cvSetup_reindex G π).deg v)) : ℕ) + 1 = (cvSetup_reindex G π).deg v := by
    refine ⟨fun v => ⟨G.deg v.1 - 1, ?_⟩, fun v _ => ?_⟩
    · show G.deg v.1 - 1 < G.deg v.1
      have := hpos v.1
      omega
    · show G.deg v - 1 + 1 = G.deg v
      have := hpos v
      omega
  refine ⟨cvSetup_reindex G π, cvSetup_reindex_isSimple G hs π, cvSetup_reindex_adj G π, ρ, ?_⟩
  intro n hn y hy k hk1 hkd hout w hw hyw
  rw [cvSetup_reindex_outerBoundary] at hy
  have key : ∀ i : Fin ((cvSetup_reindex G π).deg y), (cvSetup_reindex G π).head y i ∈ S n ↔ (i : ℕ) < K y := by
    intro i
    have h := hK y i
    rw [hP n hn y hy] at h
    exact h
  exact exists_lt_iterate_head_eq (cvSetup_reindex G π) y (S n) (K y) key (ρ ⟨y, by simp⟩) (hρ y (by simp)) k hk1
    hkd hout w hw hyw

/-- `x.recurrent.rotor.general.graph` (solution lines 5135-5145): on an infinite, connected, locally finite simple graph
`H` there are a rotor mechanism and a rotor configuration for which the rotor walk is recurrent. Let `o` be a vertex
and `S_n = {x : dist(o, x) ≤ n}` (lines 5136-5140, see the lemmas above); the choices of `x.reflecting.general.graph`
at every vertex of `⋃ ∂S_n` give each `S_n` a reflecting boundary (lines 5140-5142, `exists_reflecting_layers`); every
finite set lies in some `S_n` (the sets increase to `V`), so by `p.reflecting-boundary-one-step` the walk is recurrent
(lines 5143-5144; from `o`, and from every vertex, as that proposition gives). -/
theorem exists_recurrent [DecidableEq V] [Infinite V] (H : SimpleGraph V) [H.LocallyFinite] (hc : H.Connected) :
    ∃ G : Digraph V, G.IsSimple ∧ (∀ x y, G.Adj x y ↔ H.Adj x y) ∧
      ∃ ρ : G.RotorConfig (∅ : Set V), ∀ x, G.IsRecurrentWalk ρ x := by
  obtain ⟨o⟩ : Nonempty V := inferInstance
  have hsc₀ : H.toDigraph.IsStronglyConnected := fun v w => (H.toDigraph_reaches_iff v w).2 (hc.preconnected v w)
  have hpos : ∀ v, 0 < H.toDigraph.deg v := by
    intro v
    obtain ⟨w, hw⟩ := exists_ne v
    rcases Relation.ReflTransGen.cases_head (hsc₀ v w) with h | ⟨c, ⟨i, _⟩, _⟩
    · exact absurd h.symm hw
    · exact i.pos
  have hgrow : ∀ n, 1 ≤ n → {x | H.dist o x ≤ n} ∪ H.toDigraph.outerBoundary {x | H.dist o x ≤ n} ⊆
      {x | H.dist o x ≤ n + 1} :=
    fun n _ => ball_union_outerBoundary_subset H hc H.toDigraph H.toDigraph_Adj_iff o n
  obtain ⟨G, hs, hadj₀, ρ, hR⟩ :=
    exists_reflecting_layers H.toDigraph (toDigraph_isSimple H) hpos (fun n => {x | H.dist o x ≤ n}) hgrow
  have hadj : ∀ x y, G.Adj x y ↔ H.Adj x y := fun x y => (hadj₀ x y).trans (H.toDigraph_Adj_iff x y)
  have hsym : G.IsSymmetric := fun v w => by
    rw [hadj, hadj]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hsc : G.IsStronglyConnected := by
    intro v w
    have h : Relation.ReflTransGen H.toDigraph.Adj v w := hsc₀ v w
    show Relation.ReflTransGen G.Adj v w
    exact Relation.ReflTransGen.mono (fun (a b : V) (hab : H.toDigraph.Adj a b) => (hadj₀ a b).2 hab) v w h
  refine ⟨G, hs, hadj, ρ, fun x => G.isRecurrentWalk_of_reflecting hs hsym hsc ρ ?_ x⟩
  intro F hF
  obtain ⟨n, hn⟩ := (hF.image (H.dist o)).bddAbove
  refine ⟨{x | H.dist o x ≤ n + 1}, fun z hz => ?_, ball_finite H hc o (n + 1), hR (n + 1) (by omega)⟩
  have hz' : H.dist o z ≤ n := hn ⟨z, hz, rfl⟩
  show H.dist o z ≤ n + 1
  omega

end LaplacianGrowth.ExercisesRecurrence
