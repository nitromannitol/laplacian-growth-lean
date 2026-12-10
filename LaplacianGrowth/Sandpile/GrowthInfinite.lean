import LaplacianGrowth.Sandpile.InfiniteGraph
import LaplacianGrowth.Sandpile.GrowthEdges

/-!
# `l.lemma:stabilize-on-infinite-graph` on `ℤ^d`

The stabilization lemma of `chapter-sandpile.tex` (lines 553-591) is proved for `H.toDigraph` with `H` a connected locally
finite simple graph (`Sandpile/InfiniteGraph.lean`). Here it is transferred to `zd d`: `ℤ^d` is the simple graph
`zdGraph d`, whose digraph has the same out-degrees and the same adjacency counts as `zd d` (the numbering of the
out-edges is irrelevant for toppling), so legal sequences, stability and final sandpiles correspond.

Result: `zd_stabilize`. A finitely supported sandpile `σ ≥ 0` on `ℤ^d`, `d ≥ 1`, stabilizes, and a site at graph
distance more than `N` (the number of grains) from the support never topples in a legal sequence.
-/

namespace LaplacianGrowth

section Transfer

variable {V : Type*} [DecidableEq V] {G G' : Digraph V}

/-- Identification of the non-sink vertices of two digraphs with the same out-degrees. -/
def nsMap (hdeg : ∀ v, G.deg v = G'.deg v) (v : G.NonSink) : G'.NonSink :=
  ⟨v.1, by rw [← hdeg]; exact v.2⟩

omit [DecidableEq V] in
@[simp] theorem nsMap_val (hdeg : ∀ v, G.deg v = G'.deg v) (v : G.NonSink) : (nsMap hdeg v).1 = v.1 := rfl

omit [DecidableEq V] in
theorem nsMap_injective (hdeg : ∀ v, G.deg v = G'.deg v) : Function.Injective (nsMap hdeg) :=
  fun _ _ h => Subtype.ext (congrArg (fun w : G'.NonSink => w.1) h)

theorem topple_comp (hdeg : ∀ v, G.deg v = G'.deg v) (hadj : ∀ v w, G.adj v w = G'.adj v w) (σ' : G'.Sandpile)
    (v : G.NonSink) :
    G.topple (σ' ∘ nsMap hdeg) v = G'.topple σ' (nsMap hdeg v) ∘ nsMap hdeg := by
  funext w
  simp only [Digraph.topple_apply, Function.comp, nsMap_val]
  rw [hadj]
  by_cases hwv : w = v
  · subst hwv
    simp [hdeg]
  · have h2 : ¬ nsMap hdeg w = nsMap hdeg v := fun h => hwv (nsMap_injective hdeg h)
    rw [if_neg hwv, if_neg h2]

theorem toppleList_comp (hdeg : ∀ v, G.deg v = G'.deg v) (hadj : ∀ v w, G.adj v w = G'.adj v w)
    (l : List G.NonSink) : ∀ σ' : G'.Sandpile,
    G.toppleList (σ' ∘ nsMap hdeg) l = G'.toppleList σ' (l.map (nsMap hdeg)) ∘ nsMap hdeg := by
  induction l with
  | nil => intro σ'; rfl
  | cons v l ih =>
    intro σ'
    rw [Digraph.toppleList_cons, topple_comp hdeg hadj, ih, List.map_cons, Digraph.toppleList_cons]

theorem isLegal_comp (hdeg : ∀ v, G.deg v = G'.deg v) (hadj : ∀ v w, G.adj v w = G'.adj v w)
    (l : List G.NonSink) : ∀ σ' : G'.Sandpile,
    G.IsLegal (σ' ∘ nsMap hdeg) l ↔ G'.IsLegal σ' (l.map (nsMap hdeg)) := by
  induction l with
  | nil => intro σ'; simp
  | cons v l ih =>
    intro σ'
    have hu : G.IsUnstable (σ' ∘ nsMap hdeg) v ↔ G'.IsUnstable σ' (nsMap hdeg v) := by
      unfold Digraph.IsUnstable
      simp [hdeg]
    rw [Digraph.isLegal_cons, topple_comp hdeg hadj, ih, List.map_cons, Digraph.isLegal_cons, hu]

omit [DecidableEq V] in
theorem isStable_comp (hdeg : ∀ v, G.deg v = G'.deg v) (τ' : G'.Sandpile) :
    G.IsStable (τ' ∘ nsMap hdeg) ↔ G'.IsStable τ' := by
  constructor
  · intro h w
    have hw : G.deg w.1 ≠ 0 := by rw [hdeg]; exact w.2
    have e : nsMap hdeg (⟨w.1, hw⟩ : G.NonSink) = w := Subtype.ext rfl
    have := h ⟨w.1, hw⟩
    rw [Function.comp_apply, e] at this
    have h2 : ((G.deg w.1 : ℕ) : ℤ) = (G'.deg w.1 : ℕ) := by rw [hdeg]
    show τ' w < (G'.deg w.1 : ℤ)
    have h3 : τ' w < ((G.deg w.1 : ℕ) : ℤ) := this
    omega
  · intro h v
    have := h (nsMap hdeg v)
    have h2 : ((G.deg v.1 : ℕ) : ℤ) = (G'.deg v.1 : ℕ) := by rw [hdeg]
    show τ' (nsMap hdeg v) < (G.deg v.1 : ℤ)
    have h3 : τ' (nsMap hdeg v) < ((G'.deg v.1 : ℕ) : ℤ) := this
    omega

theorem stabilizes_comp (hdeg : ∀ v, G.deg v = G'.deg v) (hadj : ∀ v w, G.adj v w = G'.adj v w)
    (σ' : G'.Sandpile) (h : G'.Stabilizes σ') : G.Stabilizes (σ' ∘ nsMap hdeg) := by
  obtain ⟨l', hl, hst⟩ := h
  let f : G'.NonSink → G.NonSink := fun w => ⟨w.1, by rw [hdeg]; exact w.2⟩
  have hf : ∀ w, nsMap hdeg (f w) = w := fun w => Subtype.ext rfl
  have hmap : (l'.map f).map (nsMap hdeg) = l' := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l']
    exact List.map_congr_left fun w _ => hf w
  refine ⟨l'.map f, ?_, ?_⟩
  · rw [isLegal_comp hdeg hadj, hmap]
    exact hl
  · rw [toppleList_comp hdeg hadj, hmap, isStable_comp hdeg]
    exact hst

/-- If the final sandpile of every legal sequence vanishes at the non-sink `x`, then `x` never topples. -/
theorem count_eq_zero_of_final (σ : G.Sandpile) (x : G.NonSink)
    (h : ∀ l, G.IsLegal σ l → G.toppleList σ l x = 0) : ∀ l, G.IsLegal σ l → l.count x = 0 := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton l v ih =>
    intro hl
    rw [Digraph.isLegal_append] at hl
    have hl1 := ih hl.1
    by_cases hv : v = x
    · exfalso
      have h0 := h l hl.1
      rw [← hv] at h0
      have hu : (G.deg v.1 : ℤ) ≤ G.toppleList σ l v := hl.2.1
      rw [h0] at hu
      have := v.2
      omega
    · rw [List.count_eq_zero] at hl1 ⊢
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hl1, fun h' => hv h'.symm⟩

end Transfer

section Zd

variable {d : ℕ}

/-- `ℤ^d` as a simple graph. -/
def zdGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := (zd d).Adj x y
  symm := ⟨fun x y h => (zd_isSymmetric d x y).1 h⟩
  loopless := ⟨fun x h => by obtain ⟨i, hi⟩ := h; exact (zd_isSimple d).1 x i hi⟩

noncomputable instance zdGraph_decRel (d : ℕ) : DecidableRel (zdGraph d).Adj := Classical.decRel _

noncomputable instance zdGraph_locallyFinite (d : ℕ) : (zdGraph d).LocallyFinite := fun v =>
  Fintype.ofFinset (zdNbrs d v) (fun y => by rw [SimpleGraph.mem_neighborSet]; exact mem_zdNbrs)

theorem zdGraph_degree (v : Fin d → ℤ) : (zdGraph d).degree v = 2 * d := by
  have : (zdGraph d).neighborFinset v = zdNbrs d v := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    exact mem_zdNbrs.symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this, zd_card_nbrs]

theorem zdGraph_connected : (zdGraph d).Connected := by
  have hr : ∀ x y, (zd d).Reaches x y → (zdGraph d).Reachable x y := by
    intro x y h
    unfold Digraph.Reaches at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hadj ih => exact ih.trans (SimpleGraph.Adj.reachable hadj)
  haveI : Nonempty (Fin d → ℤ) := ⟨0⟩
  exact (SimpleGraph.connected_iff _).2 ⟨fun x y => hr x y (zd_isStronglyConnected d x y), ⟨0⟩⟩

theorem l1_le_walk {x y : Fin d → ℤ} (p : (zdGraph d).Walk y x) : (∑ i, |y i - x i|) ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have h1 : ∑ i, |a i - b i| = 1 := (zd_adj_iff d a b).1 h
    have h2 : ∑ i, |a i - c i| ≤ ∑ i, (|a i - b i| + |b i - c i|) :=
      Finset.sum_le_sum fun i _ => abs_sub_le (a i) (b i) (c i)
    rw [Finset.sum_add_distrib, h1] at h2
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

/-- `l.lemma:stabilize-on-infinite-graph` on `ℤ^d`: a nonnegative finitely supported sandpile with `N` grains stabilizes,
and a site at `ℓ¹`-distance more than `N` from every site of the support never topples. -/
theorem zd_stabilize (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (h0 : ∀ x, 0 ≤ σ x) (S : Finset (Fin d → ℤ))
    (hS : ∀ x, x ∉ S → σ x = 0) (N : ℤ) (hN : ∑ x ∈ S, σ x = N) :
    (zd d).Stabilizes (zdSandpile σ) ∧
      ∀ l, (zd d).IsLegal (zdSandpile σ) l → ∀ x : Fin d → ℤ,
        (∀ y ∈ S, σ y ≠ 0 → N < ∑ i, |y i - x i|) → zdCnt l x = 0 := by
  classical
  have hdegH : ∀ v, (zdGraph d).degree v ≠ 0 := fun v => by rw [zdGraph_degree]; omega
  have hdeg : ∀ v, (zd d).deg v = (zdGraph d).toDigraph.deg v := fun v => by
    rw [zd_deg, SimpleGraph.toDigraph_deg, zdGraph_degree]
  have hadj : ∀ v w, (zd d).adj v w = (zdGraph d).toDigraph.adj v w := by
    intro v w
    rw [Digraph.adj_eq_ite_of_simple _ (zd_isSimple d), SimpleGraph.toDigraph_adj]
    by_cases h : (zd d).Adj v w
    · rw [if_pos h, if_pos (show (zdGraph d).Adj v w from h)]
    · rw [if_neg h, if_neg (show ¬ (zdGraph d).Adj v w from h)]
  let σ' : (zdGraph d).toDigraph.Sandpile := fun v => σ v.1
  have hσ' : σ' ∘ nsMap hdeg = zdSandpile σ := rfl
  have hc := zdGraph_connected (d := d)
  have h0' : 0 ≤ σ' := fun v => h0 v.1
  have hfin : (Function.support σ').Finite := by
    refine ((S.finite_toSet).preimage Subtype.val_injective.injOn).subset ?_
    intro v hv
    rw [Function.mem_support] at hv
    exact Finset.mem_coe.2 (by by_contra h; exact hv (hS _ h))
  let e0 : (zdGraph d).toDigraph.NonSink ≃ (Fin d → ℤ) := Equiv.subtypeUnivEquiv (fun v => hdegH v)
  have hfs : ∑ᶠ z, σ' z = N := by
    have h1 : ∑ᶠ z, σ' z = ∑ᶠ y, σ y := finsum_comp_equiv e0 (f := σ)
    rw [h1, finsum_eq_sum_of_support_subset σ (s := S), hN]
    intro y hy
    exact Finset.mem_coe.2 (by by_contra h; exact hy (hS y h))
  obtain ⟨B, hB⟩ : ∃ B : Set (Fin d → ℤ), B = {y | ∃ x : (zdGraph d).toDigraph.NonSink, σ' x ≠ 0 ∧
      ((zdGraph d).dist x.1 y : ℤ) ≤ ∑ᶠ z, σ' z} := ⟨_, rfl⟩
  have hBfin : B.Finite := by
    rw [hB]
    exact InfiniteGraph.finite_B (zdGraph d) hc σ' hfin _
  haveI : Infinite (Fin d → ℤ) :=
    Infinite.of_injective (fun t : ℤ => fun _ : Fin d => t) (fun a b h => congrFun h ⟨0, hd⟩)
  have hBne : B ≠ Set.univ := fun h => Set.infinite_univ (h ▸ hBfin)
  obtain ⟨hno, hstab, -⟩ :=
    InfiniteGraph.stabilize_on_infinite_graph (zdGraph d) hc σ' h0' hfin B hB hBne
  refine ⟨stabilizes_comp hdeg hadj σ' hstab, ?_⟩
  intro l hl x hx
  have hxns : (zd d).deg x ≠ 0 := by rw [zd_deg]; omega
  have hxB : x ∉ B := by
    rw [hB]
    rintro ⟨y', hy'ne, hdist⟩
    have hyS : y'.1 ∈ S := by
      by_contra h
      exact hy'ne (hS _ h)
    have hl1 := hx y'.1 hyS hy'ne
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist y'.1 x
    have h3 := l1_le_walk p
    rw [hp] at h3
    rw [hfs] at hdist
    omega
  have hfinal : ∀ l, (zd d).IsLegal (zdSandpile σ) l → (zd d).toppleList (zdSandpile σ) l ⟨x, hxns⟩ = 0 := by
    intro l hl
    rw [← hσ'] at hl ⊢
    rw [toppleList_comp hdeg hadj, Function.comp_apply]
    rw [isLegal_comp hdeg hadj] at hl
    exact hno _ hl (nsMap hdeg ⟨x, hxns⟩) hxB
  have := count_eq_zero_of_final (zdSandpile σ) ⟨x, hxns⟩ hfinal l hl
  rw [zdCnt_eq_count l ⟨x, hxns⟩]
  exact this

theorem zd_stabilize_delta (hd : 1 ≤ d) (n : ℕ) : (zd d).Stabilizes (zdSandpile (Pi.single 0 (n : ℤ))) := by
  classical
  refine (zd_stabilize hd (Pi.single 0 (n : ℤ)) (fun x => ?_) {0} (fun x hx => ?_) n (by simp)).1
  · simp only [Pi.single_apply]
    split_ifs <;> simp
  · simp only [Finset.mem_singleton] at hx
    simp [hx]

theorem zd_stable_apply (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (l : List (zd d).NonSink)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l)) (x : Fin d → ℤ) :
    σ x + (zd d).laplacianZ (fun y => (zdCnt l y : ℤ)) x < 2 * d := by
  have h := hst ⟨x, zd_deg_ne_zero hd x⟩
  rw [zd_toppleList_apply] at h
  have h2 : (((zd d).deg x : ℕ) : ℤ) = 2 * d := by
    rw [zd_deg]
    push_cast
    ring
  have h3 : σ x + (zd d).laplacianZ (fun y => (zdCnt l y : ℤ)) x < (((zd d).deg x : ℕ) : ℤ) := h
  rw [h2] at h3
  exact h3

end Zd

end LaplacianGrowth

/-! Moved from `Growth/ExternalDLA/HighDimCapacity.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExternalDLA.HighDimCapacity

noncomputable section

open Filter Topology
open LaplacianGrowth
variable {d : ℕ}

/-- The coordinates of two neighbours of `ℤ^d` differ by at most one (line 834: "the first coordinate changes by at
most one along a path"). -/
theorem abs_coord_sub_le_one_of_adj {x y : Fin d → ℤ} (h : (zd d).Adj x y) (k : Fin d) : |x k - y k| ≤ 1 := by
  rw [zd_adj_iff] at h
  rw [← h]
  exact Finset.single_le_sum (f := fun i => |x i - y i|) (fun i _ => abs_nonneg _) (Finset.mem_univ k)

end

end LaplacianGrowth.ExternalDLA.HighDimCapacity
