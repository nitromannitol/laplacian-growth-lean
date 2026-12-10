import LaplacianGrowth.Sandpile.InfiniteGraphMultigraph

/-!
# `l.lemma:stabilize-on-infinite-graph`

`chapter-sandpile.tex` (book pin `65beea4`), lines 553-591. `G` is a connected locally finite simple graph `H`, `σ₀ ≥ 0`
has `N` grains, and `B` is the set of vertices within distance `N` of `supp σ₀`, assumed not to be everything.

(A) `B` is finite.
(B) The finite multigraph on `B ∪ {s}`: vertex type `Option B` with `none = s` (the vertices of `H` outside `B` are
    collapsed to `s`), edge type the `H`-edges with at least one endpoint in `B` (a subtype of `Sym2 V`), the endpoint
    outside `B` replaced by `s`; `s` is made a sink. A finite vertex type is needed for `stabilizes_of_nonneg_of_finite`
    and for the finite-graph results; `V` itself with the outside collapsed would leave the other outside vertices
    isolated, so `s` would not be a global sink.
(C) No grain reaches `s` (`l.toppled-edges` and the first-toppling path).
(D) Transfer of legal lists between the multigraph and `H`.
(E) Hitting times agree.
-/

open LaplacianGrowth

namespace LaplacianGrowth.InfiniteGraph

/-! ### (C) No grain reaches `s`, (D) transfer -/

section Main

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] [H.LocallyFinite] {B : Set V} [Finite B]

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem finsum_nonneg_of_nonneg (σ₀ : H.toDigraph.Sandpile) (h0 : 0 ≤ σ₀) : 0 ≤ ∑ᶠ z, σ₀ z :=
  finsum_nonneg fun z => by simpa using h0 z

omit [DecidableEq V] [DecidableRel H.Adj] [Finite B] in
theorem support_mem (σ₀ : H.toDigraph.Sandpile) (h0 : 0 ≤ σ₀)
    (hB : B = {y | ∃ x : H.toDigraph.NonSink, σ₀ x ≠ 0 ∧ (H.dist x.1 y : ℤ) ≤ ∑ᶠ z, σ₀ z})
    (x : H.toDigraph.NonSink) (hx : σ₀ x ≠ 0) : x.1 ∈ B := by
  rw [hB]
  exact ⟨x, hx, by simpa using finsum_nonneg_of_nonneg H σ₀ h0⟩

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem rel_pull (σ₀ : H.toDigraph.Sandpile) (h0 : 0 ≤ σ₀)
    (hB : B = {y | ∃ x : H.toDigraph.NonSink, σ₀ x ≠ 0 ∧ (H.dist x.1 y : ℤ) ≤ ∑ᶠ z, σ₀ z}) :
    Rel H σ₀ (pull H B σ₀) :=
  ⟨fun _ => rfl, fun x hx => by_contra fun h => hx (support_mem H σ₀ h0 hB x h)⟩

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem pull_nonneg (σ₀ : H.toDigraph.Sandpile) (h0 : 0 ≤ σ₀) : 0 ≤ pull H B σ₀ :=
  fun w => h0 (jmap H w)

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem finite_support_pull (σ₀ : H.toDigraph.Sandpile) (hfin : (Function.support σ₀).Finite) :
    (Function.support (pull H B σ₀)).Finite :=
  hfin.preimage (jmap_injective H).injOn |>.subset fun _ hw => hw

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem finsum_pull (σ₀ : H.toDigraph.Sandpile) (h0 : 0 ≤ σ₀)
    (hB : B = {y | ∃ x : H.toDigraph.NonSink, σ₀ x ≠ 0 ∧ (H.dist x.1 y : ℤ) ≤ ∑ᶠ z, σ₀ z}) :
    ∑ᶠ w, pull H B σ₀ w = ∑ᶠ z, σ₀ z := by
  have hinj := jmap_injective H (B := B)
  have hsub : Function.support σ₀ ⊆ Set.range (jmap H : (Gm H B).NonSink → H.toDigraph.NonSink) := by
    intro x hx
    exact ⟨toNS H x (support_mem H σ₀ h0 hB x hx), jmap_toNS _ _ _⟩
  calc ∑ᶠ w, pull H B σ₀ w = ∑ᶠ i ∈ Set.range (jmap H : (Gm H B).NonSink → H.toDigraph.NonSink), σ₀ i :=
        (finsum_mem_range (f := σ₀) hinj).symm
    _ = ∑ᶠ i ∈ Set.range (jmap H : (Gm H B).NonSink → H.toDigraph.NonSink) ∩ Function.support σ₀, σ₀ i :=
        (finsum_mem_inter_support _ _).symm
    _ = ∑ᶠ i ∈ (Set.univ : Set H.toDigraph.NonSink) ∩ Function.support σ₀, σ₀ i := by
        rw [Set.inter_eq_right.2 hsub, Set.univ_inter]
    _ = ∑ᶠ i, σ₀ i := by rw [finsum_mem_inter_support, finsum_mem_univ]

theorem odometer_eq_zero_of_not_mem {W : Type*} [DecidableEq W] (G : LaplacianGrowth.Digraph W)
    {l : List G.NonSink} {a : G.NonSink} (h : a ∉ l) : G.odometer l a = 0 :=
  List.count_eq_zero.2 h

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem vtx_injective : Function.Injective (vtx H : (Gm H B).NonSink → B) := fun a a' h =>
  Subtype.ext ((some_vtx H a).symm.trans ((congrArg some h).trans (some_vtx H a')))

/-- Book lines 578-582, the backward chain. A vertex outside `supp σ₀` first topples only after receiving a grain from a
neighbour that toppled earlier (the vertex `x` below, in `l₀`); following such neighbours backward, the first-toppling times
strictly decrease, so every vertex that topples in a legal list is the end of a *path* `x_0, …, x_k` of distinct vertices of `H`
that all topple in the list, with `x_0 ∈ supp σ₀`. Distinctness: the new vertex `a` has not toppled in `l₀`, which contains
every vertex of the earlier path. -/
theorem walk_claim (σ₀ : H.toDigraph.Sandpile) :
    ∀ l : List (Gm H B).NonSink, (Gm H B).IsLegal (pull H B σ₀) l → ∀ a ∈ l,
      ∃ x₀ : H.toDigraph.NonSink, σ₀ x₀ ≠ 0 ∧ ∃ p : H.Walk x₀.1 (vtx H a).1, p.IsPath ∧
        ∀ u ∈ p.support, ∃ a' ∈ l, (vtx H a').1 = u := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _ a ha; simp at ha
  | append_singleton l₀ a ih =>
    intro hl v hv
    rw [LaplacianGrowth.Digraph.isLegal_append] at hl
    obtain ⟨hl0, hl1⟩ := hl
    have hu := (((Gm H B).isLegal_cons _ a []).1 hl1).1
    by_cases hvl : v ∈ l₀
    · obtain ⟨x₀, hx₀, p, hpp, hp⟩ := ih hl0 v hvl
      exact ⟨x₀, hx₀, p, hpp, fun u hu => let ⟨a', ha', e⟩ := hp u hu; ⟨a', List.mem_append_left _ ha', e⟩⟩
    · have hva : v = a := by simpa [hvl] using hv
      have hal : a ∉ l₀ := hva ▸ hvl
      have key : ∃ x₀ : H.toDigraph.NonSink, σ₀ x₀ ≠ 0 ∧ ∃ p : H.Walk x₀.1 (vtx H a).1, p.IsPath ∧
          ∀ u ∈ p.support, ∃ a' ∈ l₀ ++ [a], (vtx H a').1 = u := by
        by_cases hσa : σ₀ (jmap H a) = 0
        · have hdeg : 0 < (Gm H B).deg a.1 := Nat.pos_of_ne_zero a.2
          have happ := (Gm H B).toppleList_apply (pull H B σ₀) l₀ l₀.toFinset
            (fun x hx => List.mem_toFinset.2 hx) a
          have hu' : ((Gm H B).deg a.1 : ℤ) ≤
              ∑ x ∈ l₀.toFinset, ((Gm H B).odometer l₀ x : ℤ) * ((Gm H B).adj x.1 a.1 : ℤ) := by
            have h1 : ((Gm H B).deg a.1 : ℤ) ≤ (Gm H B).toppleList (pull H B σ₀) l₀ a := hu
            have hc0 := odometer_eq_zero_of_not_mem (Gm H B) hal
            unfold LaplacianGrowth.Digraph.odometer at hc0
            rw [happ, hc0, show pull H B σ₀ a = 0 from hσa] at h1
            simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero] at h1
            exact h1
          obtain ⟨x, hxS, hx⟩ : ∃ x ∈ l₀.toFinset, 0 < ((Gm H B).odometer l₀ x : ℤ) * ((Gm H B).adj x.1 a.1 : ℤ) := by
            by_contra hcon
            push Not at hcon
            have := Finset.sum_nonpos hcon
            have hd : (0 : ℤ) < ((Gm H B).deg a.1 : ℤ) := by exact_mod_cast hdeg
            omega
          have hxm : x ∈ l₀ := List.mem_toFinset.1 hxS
          have hadj : 0 < (Gm H B).adj x.1 a.1 := by
            by_contra h
            have h' : (Gm H B).adj x.1 a.1 = 0 := by omega
            rw [h'] at hx
            simp at hx
          have hadjx : H.Adj (vtx H x).1 (vtx H a).1 := by
            rw [adj_jmap H x a, H.toDigraph_adj] at hadj
            split_ifs at hadj with h
            · exact h
            · exact absurd hadj (lt_irrefl 0)
          obtain ⟨x₀, hx₀, p, hpp, hp⟩ := ih hl0 x hxm
          have hnot : (vtx H a).1 ∉ p.support := by
            intro hmem
            obtain ⟨a', ha', e⟩ := hp _ hmem
            exact hal (vtx_injective H (Subtype.ext e.symm) ▸ ha')
          refine ⟨x₀, hx₀, p.concat hadjx, hpp.concat hnot hadjx, fun u hu => ?_⟩
          rw [SimpleGraph.Walk.support_concat] at hu
          rcases List.mem_append.1 hu with h | h
          · obtain ⟨a', ha', e⟩ := hp u h
            exact ⟨a', List.mem_append_left _ ha', e⟩
          · exact ⟨a, by simp, (List.mem_singleton.1 h).symm⟩
        · exact ⟨jmap H a, hσa, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun u hu => ⟨a, by simp, by
          exact (List.mem_singleton.1 (show u ∈ [(vtx H a).1] from hu)).symm⟩⟩
      rw [hva]
      exact key

/-- (C), book lines 575-587, after the choice of `T`: a toppling at a vertex `a` of a legal list `l` (the prefix of the book's
list up to time `T`) that sends a grain to `s`, that is, an `H`-neighbour `y ∉ B` of `a`, is impossible. The chain of
`walk_claim` ends at `x = a`; its `k` edges and the edge `{a, y}` form a path in `H` from `x_0 ∈ supp σ₀` to `y ∉ B`, whose
`k+1` distinct edges all have an endpoint that topples by time `T`; so `k + 1 ≥ N + 1`, against `l.toppled-edges`. -/
theorem no_grain_to_sink_aux (σ₀ : H.toDigraph.Sandpile) (h0 : 0 ≤ σ₀) (hfin : (Function.support σ₀).Finite)
    (hB : B = {y | ∃ x : H.toDigraph.NonSink, σ₀ x ≠ 0 ∧ (H.dist x.1 y : ℤ) ≤ ∑ᶠ z, σ₀ z})
    (l : List (Gm H B).NonSink) (hl : (Gm H B).IsLegal (pull H B σ₀) l) (v : (Gm H B).NonSink) (hv : v ∈ l)
    (y : V) (hy : H.Adj (vtx H v).1 y) (hyB : y ∉ B) : False := by
  obtain ⟨x₀, hx₀, p, hpp, hp⟩ := walk_claim H σ₀ l hl v hv
  -- the path `x_0, …, x_k = x, y` (`y ∉ B` does not topple, so it is new)
  have hyp : y ∉ p.support := fun h => by
    obtain ⟨a, _, e⟩ := hp y h
    exact hyB (e ▸ (vtx H a).2)
  obtain ⟨q, hq, hsupp⟩ : ∃ q : H.Walk x₀.1 y, q.IsPath ∧ ∀ u ∈ q.support, (∃ a ∈ l, (vtx H a).1 = u) ∨ u = y := by
    refine ⟨p.concat hy, hpp.concat hyp hy, fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_concat] at hu
    rcases List.mem_append.1 hu with h | h
    · exact Or.inl (hp u h)
    · exact Or.inr (List.mem_singleton.1 h)
  have hN := finsum_nonneg_of_nonneg H σ₀ h0
  have hdist : (∑ᶠ z, σ₀ z) < H.dist x₀.1 y := by
    by_contra h
    push Not at h
    exact hyB (by rw [hB]; exact ⟨x₀, hx₀, h⟩)
  -- every edge of the path is an edge of the multigraph with an endpoint that topples
  have hcl : ∀ e₀ ∈ q.edges, ∃ ε : Edges H B, ε.1 = e₀ ∧ ∃ a ∈ l, a.1 ∈ (mg H B).ends ε := by
    intro e₀ he₀
    induction e₀ using Sym2.ind with
    | h u u' =>
      have hu : u ∈ q.support := q.fst_mem_support_of_mem_edges he₀
      have hu' : u' ∈ q.support := q.snd_mem_support_of_mem_edges he₀
      have hadj : H.Adj u u' := H.mem_edgeSet.1 (q.edges_subset_edgeSet he₀)
      have hcol : ∀ a : (Gm H B).NonSink, collapse B (vtx H a).1 = a.1 := fun a => by
        rw [collapse_of_mem (vtx H a).2, ← some_vtx H a]
      rcases hsupp u hu with ⟨a, ha, hau⟩ | hu_y
      · refine ⟨⟨s(u, u'), H.mem_edgeSet.2 hadj, u, Sym2.mem_mk_left _ _, hau ▸ (vtx H a).2⟩, rfl, a, ha, ?_⟩
        show a.1 ∈ Sym2.map (collapse B) s(u, u')
        rw [Sym2.map_mk, ← hau, ← hcol a]
        exact Sym2.mem_mk_left _ _
      · rcases hsupp u' hu' with ⟨a, ha, hau⟩ | hu'_y
        · refine ⟨⟨s(u, u'), H.mem_edgeSet.2 hadj, u', Sym2.mem_mk_right _ _, hau ▸ (vtx H a).2⟩, rfl, a, ha, ?_⟩
          show a.1 ∈ Sym2.map (collapse B) s(u, u')
          rw [Sym2.map_mk, ← hau, ← hcol a]
          exact Sym2.mem_mk_right _ _
        · exact absurd (hu_y.trans hu'_y.symm) hadj.ne
  have hX := (mg H B).encard_edges_toppled_le {none} (pull H B σ₀) (pull_nonneg H σ₀ h0)
    (finite_support_pull H σ₀ hfin) l hl
  rw [finsum_pull H σ₀ h0 hB] at hX
  have hY : (q.length : ℕ∞) ≤ {e : Edges H B | ∃ v ∈ l, v.1 ∈ (mg H B).ends e}.encard := by
    classical
    have hT : (q.edges.toFinset : Finset (Sym2 V)).card = q.length := by
      rw [List.toFinset_card_of_nodup hq.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
    have hYX : {ε : Edges H B | ε.1 ∈ q.edges} ⊆ {e : Edges H B | ∃ v ∈ l, v.1 ∈ (mg H B).ends e} := by
      intro ε hε
      obtain ⟨ε', h1, h2⟩ := hcl ε.1 hε
      have : ε' = ε := Subtype.ext h1
      subst this
      exact h2
    have himg : Subtype.val '' {ε : Edges H B | ε.1 ∈ q.edges} = ((q.edges.toFinset : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext e
      constructor
      · rintro ⟨ε, hε, rfl⟩
        exact Finset.mem_coe.2 (List.mem_toFinset.2 hε)
      · intro he
        have he' : e ∈ q.edges := by simpa using he
        obtain ⟨ε, h1, _⟩ := hcl e he'
        exact ⟨ε, by show ε.1 ∈ q.edges; rw [h1]; exact he', h1⟩
    calc (q.length : ℕ∞) = ((q.edges.toFinset : Finset (Sym2 V)) : Set (Sym2 V)).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard, hT]
      _ = (Subtype.val '' {ε : Edges H B | ε.1 ∈ q.edges}).encard := by rw [himg]
      _ = {ε : Edges H B | ε.1 ∈ q.edges}.encard := Subtype.val_injective.encard_image _
      _ ≤ _ := Set.encard_le_encard hYX
  have h5 : q.length ≤ (∑ᶠ z, σ₀ z).toNat := by exact_mod_cast hY.trans hX
  have h6 : H.dist x₀.1 y ≤ q.length := SimpleGraph.dist_le q
  omega

/-- (C) No grain reaches `s`: in a legal list on the multigraph from `σ₀`, every vertex that topples has all its
`H`-neighbours in `B`. Book lines 575-587: otherwise let `T` be the time of the first toppling that sends a grain to `s`, that
is, the first toppling vertex `x` with an `H`-neighbour outside `B`; the prefix `l₁` of the list up to time `T` is legal and
`no_grain_to_sink_aux` applies to it. -/
theorem no_grain_to_sink (σ₀ : H.toDigraph.Sandpile) (h0 : 0 ≤ σ₀) (hfin : (Function.support σ₀).Finite)
    (hB : B = {y | ∃ x : H.toDigraph.NonSink, σ₀ x ≠ 0 ∧ (H.dist x.1 y : ℤ) ≤ ∑ᶠ z, σ₀ z})
    (l : List (Gm H B).NonSink) (hl : (Gm H B).IsLegal (pull H B σ₀) l) (v : (Gm H B).NonSink) (hv : v ∈ l)
    (y : V) (hy : H.Adj (vtx H v).1 y) : y ∈ B := by
  by_contra hyB
  -- the first toppling with an edge to `s`
  have hfirst : ∀ l' : List (Gm H B).NonSink, (∃ v ∈ l', ∃ y, H.Adj (vtx H v).1 y ∧ y ∉ B) →
      ∃ l₀ a l₂, l' = l₀ ++ a :: l₂ ∧ (∃ y, H.Adj (vtx H a).1 y ∧ y ∉ B) ∧
        ∀ a' ∈ l₀, ¬ ∃ y, H.Adj (vtx H a').1 y ∧ y ∉ B := by
    intro l'
    induction l' with
    | nil => rintro ⟨v, hv, _⟩; simp at hv
    | cons b t ih =>
      rintro ⟨v, hv, hP⟩
      by_cases hb : ∃ y, H.Adj (vtx H b).1 y ∧ y ∉ B
      · exact ⟨[], b, t, rfl, hb, by simp⟩
      · have hvt : v ∈ t := by
          rcases List.mem_cons.1 hv with rfl | h
          · exact absurd hP hb
          · exact h
        obtain ⟨l₀, a, l₂, hl', hPa, hmin⟩ := ih ⟨v, hvt, hP⟩
        refine ⟨b :: l₀, a, l₂, by rw [hl']; rfl, hPa, fun a' ha' => ?_⟩
        rcases List.mem_cons.1 ha' with rfl | h
        · exact hb
        · exact hmin a' h
  obtain ⟨l₀, a, l₂, hl', ⟨y', hy', hy'B⟩, -⟩ := hfirst l ⟨v, hv, y, hy, hyB⟩
  have hl₁ : (Gm H B).IsLegal (pull H B σ₀) (l₀ ++ [a]) := by
    have : l = (l₀ ++ [a]) ++ l₂ := by rw [hl']; simp
    rw [this, LaplacianGrowth.Digraph.isLegal_append] at hl
    exact hl.1
  exact no_grain_to_sink_aux H σ₀ h0 hfin hB (l₀ ++ [a]) hl₁ a (by simp) y' hy' hy'B

/-- (D) Every legal list on `H` from `σ₀` comes from a legal list on the multigraph. -/
theorem exists_lift (σ₀ : H.toDigraph.Sandpile) (h0 : 0 ≤ σ₀) (hfin : (Function.support σ₀).Finite)
    (hB : B = {y | ∃ x : H.toDigraph.NonSink, σ₀ x ≠ 0 ∧ (H.dist x.1 y : ℤ) ≤ ∑ᶠ z, σ₀ z}) :
    ∀ l, H.toDigraph.IsLegal σ₀ l → ∃ l' : List (Gm H B).NonSink,
      (Gm H B).IsLegal (pull H B σ₀) l' ∧ l'.map (jmap H) = l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; exact ⟨[], trivial, rfl⟩
  | append_singleton l₀ a ih =>
    intro hl
    rw [LaplacianGrowth.Digraph.isLegal_append] at hl
    obtain ⟨hl0, hl1⟩ := hl
    obtain ⟨l₀', hl₀', rfl⟩ := ih hl0
    obtain ⟨hleg, hR⟩ := legal_transfer H l₀' σ₀ (pull H B σ₀) (rel_pull H σ₀ h0 hB)
      (fun v hv y hy => no_grain_to_sink H σ₀ h0 hfin hB l₀' hl₀' v hv y hy) hl₀'
    have hu := (((H.toDigraph).isLegal_cons _ a []).1 hl1).1
    have haB : a.1 ∈ B := by
      by_contra h
      have h1 := hR.2 a h
      have h2 : (H.toDigraph.deg a.1 : ℤ) ≤ H.toDigraph.toppleList σ₀ (l₀'.map (jmap H)) a := hu
      rw [h1] at h2
      have : 0 < H.toDigraph.deg a.1 := Nat.pos_of_ne_zero a.2
      omega
    refine ⟨l₀' ++ [toNS H a haB], ?_, by simp [jmap_toNS]⟩
    rw [LaplacianGrowth.Digraph.isLegal_append]
    refine ⟨hl₀', ?_⟩
    rw [LaplacianGrowth.Digraph.isLegal_cons]
    refine ⟨?_, trivial⟩
    have h3 := (unstable_iff H hR (toNS H a haB)).1
    rw [jmap_toNS] at h3
    exact h3 hu

/-! ### (E) Hitting times, and the assembled statement -/

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem collapse_vtx (w : (Gm H B).NonSink) : collapse B (vtx H w).1 = w.1 := by
  rw [collapse_of_mem (vtx H w).2, ← some_vtx H w]

omit [DecidableRel H.Adj] in
/-- (E) The expected hitting time of `B^c` on `H` is the expected hitting time of `s` on the multigraph. -/
theorem expHitTime_eq (hpos : ∀ v ∈ B, H.degree v ≠ 0) (x : V) :
    H.toDigraph.expHitTime Bᶜ x = (Gm H B).expHitTime {none} (collapse B x) := by
  haveI := Fintype.ofFinite B
  refine LaplacianGrowth.Digraph.expHitTime_map H.toDigraph (Gm H B) Bᶜ {none} (collapse B) ?_ ?_ ?_ x
  · intro y
    simp [collapse_eq_none]
  · intro y hy
    have : y ∈ B := by simpa using hy
    exact Nat.pos_of_ne_zero (hpos y this)
  · intro y hy c hc g
    have hyB : y ∈ B := by simpa using hy
    rw [collapse_of_mem hyB] at hc
    subst hc
    have hb : (Gm H B).deg (some ⟨y, hyB⟩) ≠ 0 := by rw [deg_some]; exact hpos y hyB
    have h1 := LaplacianGrowth.Digraph.sum_comp_head H.toDigraph y (collapse B) g
    have h2 := LaplacianGrowth.Digraph.sum_comp_head (Gm H B) (some ⟨y, hyB⟩) id g
    simp only [id_eq] at h2
    rw [h1, h2]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcard : (Finset.univ.filter fun i : Fin (H.toDigraph.deg y) =>
        collapse B (H.toDigraph.head y i) = u).card = (Gm H B).adj (some ⟨y, hyB⟩) u := by
      rw [adj_some H ⟨y, hyB⟩ hb u]
      refine Finset.card_bij (fun i _ => H.toDigraph.head y i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨(H.mem_neighborFinset _ _).2 (H.toDigraph_head_adj y i), hi⟩
      · intro i _ j _ h
        exact H.toDigraph_head_injective y h
      · intro z hz
        simp only [Finset.mem_filter] at hz
        obtain ⟨i, hi⟩ := H.toDigraph_exists_head y z ((H.mem_neighborFinset _ _).1 hz.1)
        exact ⟨i, by simp [hi, hz.2], hi⟩
    rw [hcard]
    rfl

omit [DecidableRel H.Adj] in
theorem tsum_transfer (σ₀ : H.toDigraph.Sandpile) (hpos : ∀ v ∈ B, H.degree v ≠ 0) :
    ∑' x : {x : H.toDigraph.NonSink // x.1 ∈ B},
        ((σ₀ x.1).toNat : ENNReal) * H.toDigraph.expHitTime Bᶜ x.1.1 =
      ∑' w : (Gm H B).NonSink, ((pull H B σ₀ w).toNat : ENNReal) * (Gm H B).expHitTime {none} w.1 := by
  rw [← (nsEquiv H B).tsum_eq]
  refine tsum_congr fun w => ?_
  have h : H.toDigraph.expHitTime Bᶜ (vtx H w).1 = (Gm H B).expHitTime {none} w.1 := by
    rw [expHitTime_eq H hpos, collapse_vtx]
  exact congrArg (fun t => ((pull H B σ₀ w).toNat : ENNReal) * t) h

/-- The three conclusions of `l.lemma:stabilize-on-infinite-graph`, once `B` is known to be finite. -/
theorem main_of_finite (hc : H.Connected) (σ₀ : H.toDigraph.Sandpile) (h0 : 0 ≤ σ₀)
    (hfin : (Function.support σ₀).Finite)
    (hB : B = {y | ∃ x : H.toDigraph.NonSink, σ₀ x ≠ 0 ∧ (H.dist x.1 y : ℤ) ≤ ∑ᶠ z, σ₀ z})
    (hBne : B ≠ Set.univ) :
    (∀ l, H.toDigraph.IsLegal σ₀ l → ∀ x : H.toDigraph.NonSink, x.1 ∉ B →
      H.toDigraph.toppleList σ₀ l x = 0) ∧
    H.toDigraph.Stabilizes σ₀ ∧
    ∀ l, H.toDigraph.IsLegal σ₀ l → H.toDigraph.IsStable (H.toDigraph.toppleList σ₀ l) →
      ((l.map fun v => H.toDigraph.deg v.1).sum : ENNReal) ≤
        ∑' x : {x : H.toDigraph.NonSink // x.1 ∈ B},
          ((σ₀ x.1).toNat : ENNReal) * H.toDigraph.expHitTime Bᶜ x.1.1 := by
  have hpos : ∀ v ∈ B, H.degree v ≠ 0 := fun v hv => degree_ne_zero_of_mem H hc hBne hv
  have hno : ∀ l' : List (Gm H B).NonSink, (Gm H B).IsLegal (pull H B σ₀) l' →
      ∀ v ∈ l', ∀ y, H.Adj (jmap H v).1 y → y ∈ B :=
    fun l' hl' v hv y hy => no_grain_to_sink H σ₀ h0 hfin hB l' hl' v hv y hy
  have hs := isGlobalSink H hc hBne
  refine ⟨?_, ?_, ?_⟩
  · intro l hl x hx
    obtain ⟨l', hl', rfl⟩ := exists_lift H σ₀ h0 hfin hB l hl
    exact (legal_transfer H l' σ₀ (pull H B σ₀) (rel_pull H σ₀ h0 hB) (hno l' hl') hl').2.2 x hx
  · obtain ⟨l', hl', hst⟩ := (Gm H B).stabilizes_of_nonneg_of_finite hs (pull H B σ₀) (pull_nonneg H σ₀ h0)
      (finite_support_pull H σ₀ hfin)
    obtain ⟨hleg, hR⟩ := legal_transfer H l' σ₀ (pull H B σ₀) (rel_pull H σ₀ h0 hB) (hno l' hl') hl'
    exact ⟨l'.map (jmap H), hleg, (isStable_iff H hR).2 hst⟩
  · intro l hl hst
    obtain ⟨l', hl', rfl⟩ := exists_lift H σ₀ h0 hfin hB l hl
    obtain ⟨hleg, hR⟩ := legal_transfer H l' σ₀ (pull H B σ₀) (rel_pull H σ₀ h0 hB) (hno l' hl') hl'
    have hst' := (isStable_iff H hR).1 hst
    rw [tsum_transfer H σ₀ hpos]
    have hsum : (((l'.map (jmap H)).map fun v => H.toDigraph.deg v.1).sum : ENNReal) =
        ((l'.map fun v => (Gm H B).deg v.1).sum : ENNReal) := by
      simp only [List.map_map, Function.comp_def, deg_jmap]
    rw [hsum]
    by_cases htop : ∑' w : (Gm H B).NonSink,
        ((pull H B σ₀ w).toNat : ENNReal) * (Gm H B).expHitTime {none} w.1 < ⊤
    · exact ((Gm H B).stabilizes_and_grainMoves_le_expHitTime hs (pull H B σ₀) (pull_nonneg H σ₀ h0) htop).2
        l' hl' hst'
    · rw [not_lt_top_iff.1 htop]
      exact le_top

end Main

/-! ### The statement -/

section Statement

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] [H.LocallyFinite]

omit [DecidableEq V] [DecidableRel H.Adj] in
/-- (A) `B` is finite. -/
theorem finite_B (hc : H.Connected) (σ₀ : H.toDigraph.Sandpile) (hfin : (Function.support σ₀).Finite) (N : ℤ) :
    {y | ∃ x : H.toDigraph.NonSink, σ₀ x ≠ 0 ∧ (H.dist x.1 y : ℤ) ≤ N}.Finite := by
  refine (finite_distBall H hc (hfin.image Subtype.val) N).subset ?_
  rintro y ⟨x, hx, hxy⟩
  exact ⟨x.1, ⟨x, hx, rfl⟩, hxy⟩

/-- `l.lemma:stabilize-on-infinite-graph` (`chapter-sandpile.tex`, lines 553-591), in the form of the frozen statement:
no grain leaves `B`, `σ₀` stabilizes, and the number of grain moves is at most `∑_{x ∈ B} σ₀(x) E_x τ_{B^c}`. -/
theorem stabilize_on_infinite_graph (hc : H.Connected) (σ₀ : H.toDigraph.Sandpile) (h0 : 0 ≤ σ₀)
    (hfin : (Function.support σ₀).Finite) (B : Set V)
    (hB : B = {y | ∃ x : H.toDigraph.NonSink, σ₀ x ≠ 0 ∧ (H.dist x.1 y : ℤ) ≤ ∑ᶠ z, σ₀ z})
    (hBne : B ≠ Set.univ) :
    (∀ l, H.toDigraph.IsLegal σ₀ l → ∀ x : H.toDigraph.NonSink, x.1 ∉ B →
      H.toDigraph.toppleList σ₀ l x = 0) ∧
    H.toDigraph.Stabilizes σ₀ ∧
    ∀ l, H.toDigraph.IsLegal σ₀ l → H.toDigraph.IsStable (H.toDigraph.toppleList σ₀ l) →
      ((l.map fun v => H.toDigraph.deg v.1).sum : ENNReal) ≤
        ∑' x : {x : H.toDigraph.NonSink // x.1 ∈ B},
          ((σ₀ x.1).toNat : ENNReal) * H.toDigraph.expHitTime Bᶜ x.1.1 := by
  have hBfin : B.Finite := by
    rw [hB]
    exact finite_B H hc σ₀ hfin _
  haveI : Finite B := hBfin.to_subtype
  exact main_of_finite H hc σ₀ h0 hfin hB hBne

end Statement

end LaplacianGrowth.InfiniteGraph
