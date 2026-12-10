import LaplacianGrowth.Graph.UndirectedLemmas
import LaplacianGrowth.Graph.Multigraph
import LaplacianGrowth.Sandpile.FiniteStabilization
import LaplacianGrowth.Sandpile.ToppledEdgesMulti
import LaplacianGrowth.Sandpile.InfiniteGraphHit
import LaplacianGrowth.Sandpile.ResistanceBound

/-!
# Finiteness, the finite multigraph and the transport of vertices

Moved unchanged from `LaplacianGrowth.Sandpile.InfiniteGraph`, which imports this file. Sections: (A) Finiteness; (B)
The finite multigraph; Adjacency in the multigraph and transport of vertices.
-/

open LaplacianGrowth

namespace LaplacianGrowth.InfiniteGraph

/-! ### (A) Finiteness -/

section Finiteness

variable {V : Type*} (H : SimpleGraph V) [H.LocallyFinite]

/-- In a locally finite graph the vertices reachable by a walk of length at most `n` are finitely many. -/
theorem finite_walkBall (v : V) (n : ℕ) : {w | ∃ p : H.Walk v w, p.length ≤ n}.Finite := by
  induction n generalizing v with
  | zero =>
    refine (Set.finite_singleton v).subset ?_
    rintro w ⟨p, hp⟩
    exact (p.eq_of_length_eq_zero (by omega)).symm
  | succ n ih =>
    refine ((Set.finite_singleton v).union ((H.neighborSet v).toFinite.biUnion fun u _ => ih u)).subset ?_
    rintro w ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons h q =>
      exact Or.inr (Set.mem_biUnion h ⟨q, by simpa using hp⟩)

/-- The set of vertices within graph distance `N` of a finite set is finite (`H` connected, locally finite). -/
theorem finite_distBall (hc : H.Connected) {S : Set V} (hS : S.Finite) (N : ℤ) :
    {y | ∃ x ∈ S, (H.dist x y : ℤ) ≤ N}.Finite := by
  refine (hS.biUnion fun x _ => finite_walkBall H x N.toNat).subset ?_
  rintro y ⟨x, hx, hxy⟩
  refine Set.mem_biUnion hx ?_
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  exact ⟨p, by omega⟩

end Finiteness

/-! ### (B) The finite multigraph -/

section Construction

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] [H.LocallyFinite] (B : Set V)

open scoped Classical in
/-- Collapse `V` onto `Option B`: the vertices outside `B` all go to `none`, which plays the book's `s`. -/
noncomputable def collapse (v : V) : Option B := if h : v ∈ B then some ⟨v, h⟩ else none

variable {B}

omit [DecidableEq V] in
theorem collapse_of_mem {v : V} (h : v ∈ B) : collapse B v = some ⟨v, h⟩ := by
  simp [collapse, h]

omit [DecidableEq V] in
theorem collapse_of_not_mem {v : V} (h : v ∉ B) : collapse B v = none := by
  simp [collapse, h]

omit [DecidableEq V] in
theorem collapse_eq_some {v : V} {b : B} : collapse B v = some b ↔ v = b.1 := by
  by_cases h : v ∈ B
  · rw [collapse_of_mem h, Option.some.injEq, Subtype.ext_iff]
  · rw [collapse_of_not_mem h]
    simp only [reduceCtorEq, false_iff]
    rintro rfl
    exact h b.2

omit [DecidableEq V] in
theorem collapse_eq_none {v : V} : collapse B v = none ↔ v ∉ B := by
  by_cases h : v ∈ B
  · simp [collapse_of_mem h, h]
  · simp [collapse_of_not_mem h, h]

variable (B)

/-- The edges of the multigraph: the edges of `H` with at least one endpoint in `B`. -/
def Edges : Type _ := {e : Sym2 V // e ∈ H.edgeSet ∧ ∃ v ∈ e, v ∈ B}

variable {B}

instance finite_edges [Finite B] : Finite (Edges H B) := by
  have : {e : Sym2 V | e ∈ H.edgeSet ∧ ∃ v ∈ e, v ∈ B}.Finite := by
    refine ((Set.toFinite B).biUnion fun b _ => ((H.neighborSet b).toFinite.image fun y => s(b, y))).subset ?_
    rintro e ⟨he, v, hv, hvB⟩
    induction e using Sym2.ind with
    | h a c =>
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Set.mem_biUnion hvB ⟨c, H.mem_edgeSet.1 he, rfl⟩
      · exact Set.mem_biUnion hvB ⟨a, (H.mem_edgeSet.1 he).symm, Sym2.eq_swap⟩
  exact this.to_subtype

omit [DecidableEq V] [DecidableRel H.Adj] [H.LocallyFinite] in
theorem not_isDiag_map (e : Edges H B) : ¬ (Sym2.map (collapse B) e.1).IsDiag := by
  obtain ⟨e, he, v, hv, hvB⟩ := e
  induction e using Sym2.ind with
  | h a c =>
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
    intro h
    have hac : a ≠ c := (H.mem_edgeSet.1 he).ne
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · by_cases hc : c ∈ B
      · rw [collapse_of_mem hvB, collapse_of_mem hc] at h
        have h2 := congrArg Subtype.val (Option.some.inj h)
        exact hac h2
      · rw [collapse_of_mem hvB, collapse_of_not_mem hc] at h
        exact absurd h (by simp)
    · by_cases hc : a ∈ B
      · rw [collapse_of_mem hvB, collapse_of_mem hc] at h
        have h2 := congrArg Subtype.val (Option.some.inj h)
        exact hac h2
      · rw [collapse_of_mem hvB, collapse_of_not_mem hc] at h
        exact absurd h (by simp)

variable (B)

/-- The finite multigraph on `B ∪ {s}` (`s = none`): each edge of `H` with an endpoint in `B` is an edge, an endpoint
outside `B` being replaced by `s`. -/
noncomputable def mg [Finite B] : Multigraph (Option B) (Edges H B) where
  ends e := Sym2.map (collapse B) e.1
  not_isDiag := not_isDiag_map H
  finite_incident _ := Set.toFinite _

/-- The multigraph as a digraph with the sink `s = none`. -/
noncomputable abbrev Gm [Finite B] : LaplacianGrowth.Digraph (Option B) := (mg H B).toDigraph {none}

variable {B}

/-- The edge of the multigraph underlying an edge `b y` of `H`, `b ∈ B`. -/
def edgeOf (b : B) (y : V) (h : H.Adj b.1 y) : Edges H B :=
  ⟨s(b.1, y), H.mem_edgeSet.2 h, b.1, Sym2.mem_mk_left _ _, b.2⟩

variable [Finite B]

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem ends_edgeOf (b : B) (y : V) (h : H.Adj b.1 y) :
    (mg H B).ends (edgeOf H b y h) = s(some b, collapse B y) := by
  simp [mg, edgeOf, Sym2.map_mk, collapse_of_mem b.2]

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem mem_ends_some (e : Edges H B) (b : B) :
    some b ∈ (mg H B).ends e ↔ ∃ y, H.Adj b.1 y ∧ e.1 = s(b.1, y) := by
  constructor
  · intro h
    obtain ⟨a, ha, hab⟩ := Sym2.mem_map.1 h
    have hab' : a = b.1 := collapse_eq_some.1 hab
    subst hab'
    refine ⟨Sym2.Mem.other ha, ?_, (Sym2.other_spec ha).symm⟩
    have := e.2.1
    rw [← Sym2.other_spec ha] at this
    exact H.mem_edgeSet.1 this
  · rintro ⟨y, hy, he⟩
    exact Sym2.mem_map.2 ⟨b.1, by rw [he]; exact Sym2.mem_mk_left _ _, collapse_of_mem b.2⟩

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem sum_incident_some {M : Type*} [AddCommMonoid M] (b : B) (g : Edges H B → M) (f : V → M)
    (hf : ∀ y (h : H.Adj b.1 y), g (edgeOf H b y h) = f y) :
    ∑ e ∈ (mg H B).incident (some b), g e = ∑ y ∈ H.neighborFinset b.1, f y := by
  symm
  refine Finset.sum_bij (fun y hy => edgeOf H b y ((H.mem_neighborFinset _ _).1 hy)) ?_ ?_ ?_ ?_
  · intro y hy
    exact (mg H B).mem_incident.2 ((mem_ends_some H _ b).2 ⟨y, (H.mem_neighborFinset _ _).1 hy, rfl⟩)
  · intro y hy y' hy' h
    have := congrArg Subtype.val h
    exact Sym2.congr_right.1 this
  · intro e he
    obtain ⟨y, hy, hey⟩ := (mem_ends_some H e b).1 ((mg H B).mem_incident.1 he)
    exact ⟨y, (H.mem_neighborFinset _ _).2 hy, Subtype.ext hey.symm⟩
  · intro y hy
    exact (hf y _).symm

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem degree_some (b : B) : (mg H B).degree (some b) = H.degree b.1 := by
  have := sum_incident_some H b (fun _ => (1 : ℕ)) (fun _ => 1) (fun _ _ => rfl)
  simpa [Multigraph.degree] using this

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem deg_none : (Gm H B).deg none = 0 := (mg H B).toDigraph_deg_of_mem (Set.mem_singleton _)

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem deg_some (b : B) : (Gm H B).deg (some b) = H.degree b.1 := by
  rw [(mg H B).toDigraph_deg_of_not_mem (by simp), degree_some]

/-- The out-edges of `x` in the digraph of a multigraph number the edges at `x`. -/
theorem adj_toDigraph {W E : Type*} [DecidableEq W] (M : Multigraph W E) {S : Set W} (x : (M.toDigraph S).NonSink)
    (w : W) :
    (M.toDigraph S).adj x.1 w = ((M.incident x.1).filter fun e => M.ends e = s(x.1, w)).card := by
  classical
  unfold Digraph.adj
  refine Finset.card_bij (fun i _ => M.toppledEdges_edge x i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h := M.toppledEdges_ends_edge x i
    refine ⟨M.mem_incident.2 ?_, ?_⟩
    · rw [h]; exact Sym2.mem_mk_left _ _
    · rw [h, hi]
  · intro i _ j _ h
    have h' : (M.incident x.1).equivFin.symm (Fin.cast (M.toppledEdges_deg_eq x) i) =
        (M.incident x.1).equivFin.symm (Fin.cast (M.toppledEdges_deg_eq x) j) := Subtype.ext h
    have h3 := (M.incident x.1).equivFin.symm.injective h'
    have h4 := congrArg Fin.val h3
    exact Fin.ext (by simpa using h4)
  · intro e he
    simp only [Finset.mem_filter] at he
    obtain ⟨i, hi⟩ := M.toppledEdges_exists_index x (M.mem_incident.1 he.1)
    refine ⟨i, ?_, hi⟩
    have h := M.toppledEdges_ends_edge x i
    rw [hi, he.2] at h
    simpa using (Sym2.congr_right.1 h).symm

omit [DecidableRel H.Adj] in
theorem adj_some (b : B) (hb : (Gm H B).deg (some b) ≠ 0) (w : Option B) :
    (Gm H B).adj (some b) w = ((H.neighborFinset b.1).filter fun y => collapse B y = w).card := by
  classical
  have h1 := adj_toDigraph (mg H B) (S := {none}) ⟨some b, hb⟩ w
  refine h1.trans ?_
  simp only
  rw [Finset.card_filter, Finset.card_filter]
  refine sum_incident_some H b _ _ fun y h => ?_
  rw [ends_edgeOf H b y h]
  simp only [Sym2.congr_right]

end Construction

/-! ### Adjacency in the multigraph and transport of vertices -/

section Transport

variable {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] [H.LocallyFinite] {B : Set V} [Finite B]

theorem adj_pos_iff {W : Type*} [DecidableEq W] (G : LaplacianGrowth.Digraph W) (v w : W) :
    0 < G.adj v w ↔ G.Adj v w := by
  unfold LaplacianGrowth.Digraph.adj LaplacianGrowth.Digraph.Adj
  rw [Finset.card_pos, Finset.filter_nonempty_iff]
  simp

omit [DecidableRel H.Adj] in
theorem Adj_some_iff (b : B) (hb : (Gm H B).deg (some b) ≠ 0) (w : Option B) :
    (Gm H B).Adj (some b) w ↔ ∃ y, H.Adj b.1 y ∧ collapse B y = w := by
  rw [← adj_pos_iff, adj_some H b hb, Finset.card_pos, Finset.filter_nonempty_iff]
  simp

theorem adj_some_some (b c : B) (hb : (Gm H B).deg (some b) ≠ 0) :
    (Gm H B).adj (some b) (some c) = H.toDigraph.adj b.1 c.1 := by
  rw [adj_some H b hb, H.toDigraph_adj]
  have : ((H.neighborFinset b.1).filter fun y => collapse B y = some c) =
      (H.neighborFinset b.1).filter fun y => y = c.1 := Finset.filter_congr fun y _ => collapse_eq_some
  rw [this, Finset.filter_eq']
  by_cases h : H.Adj b.1 c.1 <;> simp [h]

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem ne_none_of_nonSink (w : (Gm H B).NonSink) : w.1 ≠ none := fun h => w.2 (by rw [h]; exact deg_none H)

/-- The vertex of `B` underlying a non-sink of the multigraph. -/
noncomputable def vtx (w : (Gm H B).NonSink) : B :=
  Option.get w.1 (Option.ne_none_iff_isSome.1 (ne_none_of_nonSink H w))

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem some_vtx (w : (Gm H B).NonSink) : some (vtx H w) = w.1 := Option.some_get _

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem degree_vtx_ne_zero (w : (Gm H B).NonSink) : H.degree (vtx H w).1 ≠ 0 := by
  have h := w.2
  rw [← some_vtx H w, deg_some] at h
  exact h

/-- The non-sink of `H.toDigraph` underlying a non-sink of the multigraph. -/
noncomputable def jmap (w : (Gm H B).NonSink) : H.toDigraph.NonSink := ⟨(vtx H w).1, degree_vtx_ne_zero H w⟩

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem jmap_mem (w : (Gm H B).NonSink) : (jmap H w).1 ∈ B := (vtx H w).2

/-- The non-sink of the multigraph underlying a non-sink of `H.toDigraph` in `B`. -/
def toNS (a : H.toDigraph.NonSink) (h : a.1 ∈ B) : (Gm H B).NonSink :=
  ⟨some ⟨a.1, h⟩, by rw [deg_some]; exact a.2⟩

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem vtx_toNS (a : H.toDigraph.NonSink) (h : a.1 ∈ B) : vtx H (toNS H a h) = ⟨a.1, h⟩ := by
  simp [vtx, toNS]

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem jmap_toNS (a : H.toDigraph.NonSink) (h : a.1 ∈ B) : jmap H (toNS H a h) = a :=
  Subtype.ext (by simp [jmap, vtx_toNS])

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem toNS_jmap (w : (Gm H B).NonSink) : toNS H (jmap H w) (jmap_mem H w) = w :=
  Subtype.ext (by simp [toNS, jmap, some_vtx])

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem jmap_injective : Function.Injective (jmap H : (Gm H B).NonSink → H.toDigraph.NonSink) := by
  intro w w' h
  have h1 := congrArg Subtype.val h
  have h2 : vtx H w = vtx H w' := Subtype.ext h1
  exact Subtype.ext (by rw [← some_vtx H w, ← some_vtx H w', h2])

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem deg_jmap (w : (Gm H B).NonSink) : H.toDigraph.deg (jmap H w).1 = (Gm H B).deg w.1 := by
  have h := deg_some H (vtx H w)
  rw [some_vtx] at h
  exact h.symm

theorem adj_jmap (w w' : (Gm H B).NonSink) :
    (Gm H B).adj w.1 w'.1 = H.toDigraph.adj (jmap H w).1 (jmap H w').1 := by
  have h := adj_some_some H (vtx H w) (vtx H w') (by rw [some_vtx]; exact w.2)
  rw [some_vtx, some_vtx] at h
  exact h

variable (B) in
/-- The equivalence between the non-sinks of the multigraph and the non-sinks of `H.toDigraph` lying in `B`. -/
noncomputable def nsEquiv : (Gm H B).NonSink ≃ {a : H.toDigraph.NonSink // a.1 ∈ B} where
  toFun w := ⟨jmap H w, jmap_mem H w⟩
  invFun a := toNS H a.1 a.2
  left_inv w := toNS_jmap H w
  right_inv a := Subtype.ext (jmap_toNS H a.1 a.2)

/-- The sandpile `σ₀` of `H`, seen on the multigraph. -/
noncomputable def pull (B : Set V) [Finite B] (σ₀ : H.toDigraph.Sandpile) : (Gm H B).Sandpile := fun w => σ₀ (jmap H w)

/-- A sandpile on `H` and a sandpile on the multigraph correspond: same heights on `B`, zero outside `B`. -/
def Rel (σ : H.toDigraph.Sandpile) (σ' : (Gm H B).Sandpile) : Prop :=
  (∀ w, σ' w = σ (jmap H w)) ∧ ∀ x : H.toDigraph.NonSink, x.1 ∉ B → σ x = 0

theorem Rel.topple {σ : H.toDigraph.Sandpile} {σ' : (Gm H B).Sandpile} (hR : Rel H σ σ')
    (v : (Gm H B).NonSink) (hv : ∀ y, H.Adj (jmap H v).1 y → y ∈ B) :
    Rel H (H.toDigraph.topple σ (jmap H v)) ((Gm H B).topple σ' v) := by
  constructor
  · intro w
    rw [LaplacianGrowth.Digraph.topple_apply, LaplacianGrowth.Digraph.topple_apply, hR.1 w, adj_jmap H v w]
    by_cases hwv : w = v
    · subst hwv
      simp [deg_jmap]
    · have : jmap H w ≠ jmap H v := fun h => hwv (jmap_injective H h)
      simp [hwv, this]
  · intro x hx
    have h1 : x ≠ jmap H v := fun h => hx (h ▸ jmap_mem H v)
    have h2 : ¬ H.Adj (jmap H v).1 x.1 := fun h => hx (hv _ h)
    rw [LaplacianGrowth.Digraph.topple_apply, hR.2 x hx, H.toDigraph_adj, if_neg h2, if_neg h1]
    simp

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem unstable_iff {σ : H.toDigraph.Sandpile} {σ' : (Gm H B).Sandpile} (hR : Rel H σ σ')
    (w : (Gm H B).NonSink) :
    H.toDigraph.IsUnstable σ (jmap H w) ↔ (Gm H B).IsUnstable σ' w := by
  unfold LaplacianGrowth.Digraph.IsUnstable
  rw [deg_jmap, hR.1 w]

/-- Legal lists on the multigraph that send no grain to `s` are legal lists on `H`, with corresponding heights. -/
theorem legal_transfer (l : List (Gm H B).NonSink) :
    ∀ (σ : H.toDigraph.Sandpile) (σ' : (Gm H B).Sandpile), Rel H σ σ' →
      (∀ v ∈ l, ∀ y, H.Adj (jmap H v).1 y → y ∈ B) → (Gm H B).IsLegal σ' l →
      H.toDigraph.IsLegal σ (l.map (jmap H)) ∧
        Rel H (H.toDigraph.toppleList σ (l.map (jmap H))) ((Gm H B).toppleList σ' l) := by
  induction l with
  | nil =>
    intro σ σ' hR _ _
    exact ⟨trivial, hR⟩
  | cons v l ih =>
    intro σ σ' hR hno hl
    obtain ⟨hu, hl'⟩ := ((Gm H B).isLegal_cons σ' v l).1 hl
    have hR' := hR.topple H v (hno v (List.mem_cons_self))
    obtain ⟨h1, h2⟩ := ih _ _ hR' (fun w hw => hno w (List.mem_cons_of_mem _ hw)) hl'
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, LaplacianGrowth.Digraph.isLegal_cons]
      exact ⟨(unstable_iff H hR v).2 hu, h1⟩
    · rw [List.map_cons, LaplacianGrowth.Digraph.toppleList_cons, LaplacianGrowth.Digraph.toppleList_cons]
      exact h2

omit [DecidableRel H.Adj] [DecidableEq V] in
theorem isStable_iff {σ : H.toDigraph.Sandpile} {σ' : (Gm H B).Sandpile} (hR : Rel H σ σ') :
    H.toDigraph.IsStable σ ↔ (Gm H B).IsStable σ' := by
  constructor
  · intro h w
    have := h (jmap H w)
    rw [hR.1 w, ← deg_jmap]
    exact this
  · intro h x
    by_cases hx : x.1 ∈ B
    · have := h (toNS H x hx)
      rw [hR.1, jmap_toNS] at this
      have h3 : (Gm H B).deg (toNS H x hx).1 = H.toDigraph.deg x.1 := by
        have := deg_jmap H (toNS H x hx)
        rw [jmap_toNS] at this
        exact this.symm
      rw [h3] at this
      exact this
    · rw [hR.2 x hx]
      exact_mod_cast Nat.pos_of_ne_zero x.2

omit [DecidableEq V] [DecidableRel H.Adj] [Finite B] in
theorem degree_ne_zero_of_mem (hc : H.Connected) (hBne : B ≠ Set.univ) {v : V} (hv : v ∈ B) :
    H.degree v ≠ 0 := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ B := by
    by_contra h
    push Not at h
    exact hBne (Set.eq_univ_of_forall h)
  have hvy : v ≠ y := fun h => hy (h ▸ hv)
  obtain ⟨p⟩ := hc.preconnected v y
  have hpos : 0 < H.degree v := by
    rw [SimpleGraph.degree_pos_iff_exists_adj]
    cases p with
    | nil => exact absurd rfl hvy
    | cons h _ => exact ⟨_, h⟩
  exact hpos.ne'

omit [DecidableRel H.Adj] in
theorem reaches_none (hpos : ∀ v ∈ B, H.degree v ≠ 0) {u v : V} (p : H.Walk u v) (hv : v ∉ B) (hu : u ∈ B) :
    (Gm H B).Reaches (some ⟨u, hu⟩) none := by
  induction p with
  | nil => exact absurd hu hv
  | @cons u c y' hadj q ih =>
    have hb : (Gm H B).deg (some ⟨u, hu⟩) ≠ 0 := by rw [deg_some]; exact hpos u hu
    by_cases hc : c ∈ B
    · exact Relation.ReflTransGen.head ((Adj_some_iff H ⟨u, hu⟩ hb _).2 ⟨c, hadj, collapse_of_mem hc⟩) (ih hv hc)
    · exact Relation.ReflTransGen.single ((Adj_some_iff H ⟨u, hu⟩ hb _).2 ⟨c, hadj, collapse_of_not_mem hc⟩)

omit [DecidableRel H.Adj] in
/-- `s` is a global sink of the multigraph (`H` connected, `B` not everything). -/
theorem isGlobalSink (hc : H.Connected) (hBne : B ≠ Set.univ) : (Gm H B).IsGlobalSink none := by
  refine ⟨deg_none H, ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y ∉ B := by
    by_contra h
    push Not at h
    exact hBne (Set.eq_univ_of_forall h)
  intro w
  cases w with
  | none => exact Relation.ReflTransGen.refl
  | some b =>
    obtain ⟨p⟩ := hc.preconnected b.1 y
    exact reaches_none H (fun v hv => degree_ne_zero_of_mem H hc hBne hv) p hy b.2

end Transport

end LaplacianGrowth.InfiniteGraph
