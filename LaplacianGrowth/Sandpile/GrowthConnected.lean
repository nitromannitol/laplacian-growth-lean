import LaplacianGrowth.Sandpile.GrowthInfinite
import LaplacianGrowth.Sandpile.ToppledEdgesMulti

/-!
# The toppled set of `n δ_0` on `ℤ^d` is connected, and the cube count `(m + 1)^d ≤ n + 1`

`chapter-sandpile.tex`, lines 1686-1698. The set `U` of sites that topple in a legal sequence from `n δ_0` contains the
origin and is connected: a site other than the origin topples for the first time only after receiving a grain from a
neighbour that toppled earlier (`zd_support_walk`). By `l.toppled-edges` (`Multigraph.encard_edges_toppled_le`, applied
to the multigraph of `ℤ^d` with no sinks, `zdMulti`) at most `n` edges have an endpoint in `U`; a connected graph on `U`
has at least `|U| - 1` edges, all of them with both endpoints in `U`; so `|U| ≤ n + 1`. If `U` contains the cube
`{0, …, m}^d`, then `(m + 1)^d ≤ n + 1` (`zd_cube_le`).
-/

namespace LaplacianGrowth

section GrowthConnected

variable {d : ℕ}

/-! ### Connectedness of the toppled set -/

/-- A site `v ≠ 0` that topples for the first time, from a sandpile supported at `0`, has a neighbour that toppled
earlier. -/
theorem zd_first_topple_nbr (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, x ≠ 0 → σ x = 0) (l : List (zd d).NonSink)
    (v : (zd d).NonSink) (hv : ((zd d).deg v.1 : ℤ) ≤ (zd d).toppleList (zdSandpile σ) l v)
    (hnot : v.1 ∉ l.map Subtype.val) (hv0 : v.1 ≠ 0) :
    ∃ w ∈ l.map Subtype.val, (zdGraph d).Adj w v.1 := by
  by_contra hcon
  push Not at hcon
  rw [zd_toppleList_apply, zd_laplacianZ_nbrs] at hv
  have hcnt : ∀ y, y ∉ l.map Subtype.val → zdCnt l y = 0 := fun y hy => List.count_eq_zero.2 hy
  have h1 : ∑ y ∈ zdNbrs d v.1, ((zdCnt l y : ℕ) : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    have : y ∉ l.map Subtype.val := fun hyl =>
      hcon y hyl (show (zdGraph d).Adj v.1 y from mem_zdNbrs.1 hy).symm
    simp [hcnt y this]
  rw [h1, hcnt _ hnot] at hv
  have h2 : zdSandpile σ v = 0 := hσ _ hv0
  rw [h2] at hv
  have := v.2
  simp at hv
  omega

/-- Every site that topples in a legal sequence from a sandpile supported at `0` is joined to `0` by a walk through sites
that topple. -/
theorem zd_support_walk (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, x ≠ 0 → σ x = 0) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile σ) l) :
    ∀ x ∈ l.map Subtype.val, ∃ p : (zdGraph d).Walk 0 x, ∀ u ∈ p.support, u ∈ l.map Subtype.val := by
  induction l using List.reverseRecOn with
  | nil => intro x hx; simp at hx
  | append_singleton l v ih =>
    rw [Digraph.isLegal_append] at hl
    have ih' := ih hl.1
    intro x hx
    rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · obtain ⟨p, hp⟩ := ih' x hx
      exact ⟨p, fun u hu => by
        rw [List.map_append]
        exact List.mem_append_left _ (hp u hu)⟩
    · subst hx
      by_cases hvl : v.1 ∈ l.map Subtype.val
      · obtain ⟨p, hp⟩ := ih' v.1 hvl
        exact ⟨p, fun u hu => by
          rw [List.map_append]
          exact List.mem_append_left _ (hp u hu)⟩
      · by_cases hv0 : v.1 = 0
        · refine ⟨(SimpleGraph.Walk.nil : (zdGraph d).Walk 0 0).copy rfl hv0.symm, fun u hu => ?_⟩
          simp [SimpleGraph.Walk.support_copy] at hu
          simp [hu, hv0]
        · obtain ⟨w, hw, hadj⟩ := zd_first_topple_nbr σ hσ l v hl.2.1 hvl hv0
          obtain ⟨p, hp⟩ := ih' w hw
          refine ⟨p.concat hadj, fun u hu => ?_⟩
          rw [SimpleGraph.Walk.support_concat, List.mem_append,
            List.mem_singleton] at hu
          rw [List.map_append]
          rcases hu with hu | hu
          · exact List.mem_append_left _ (hp u hu)
          · simp [hu]

/-! ### `ℤ^d` as a multigraph without sinks -/

/-- `ℤ^d` as a multigraph: the edges are those of the simple graph `zdGraph d`. -/
def zdMulti (d : ℕ) : Multigraph (Fin d → ℤ) (zdGraph d).edgeSet where
  ends e := e.1
  not_isDiag e := (zdGraph d).not_isDiag_of_mem_edgeSet e.2
  finite_incident v := by
    refine (Set.finite_range (fun w : (zdGraph d).neighborSet v =>
      (⟨s(v, w.1), (zdGraph d).mem_edgeSet.2 w.2⟩ : (zdGraph d).edgeSet))).subset ?_
    intro e he
    obtain ⟨e, hee⟩ := e
    have hv : v ∈ e := he
    induction e using Sym2.ind with
    | h a b =>
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact ⟨⟨b, (zdGraph d).mem_edgeSet.1 hee⟩, rfl⟩
      · exact ⟨⟨a, ((zdGraph d).mem_edgeSet.1 hee).symm⟩, Subtype.ext Sym2.eq_swap⟩

theorem zdMulti_degree (v : Fin d → ℤ) : (zdMulti d).degree v = 2 * d := by
  classical
  rw [← zdGraph_degree, ← (zdGraph d).card_incidenceFinset_eq_degree]
  unfold Multigraph.degree
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨e.2, (zdMulti d).mem_incident.1 he⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    exact ⟨⟨e, he.1⟩, (zdMulti d).mem_incident.2 he.2, rfl⟩

theorem zdMulti_deg (v : Fin d → ℤ) : (zd d).deg v = ((zdMulti d).toDigraph ∅).deg v := by
  rw [(zdMulti d).toDigraph_deg_of_not_mem (Set.notMem_empty v), zdMulti_degree, zd_deg]

theorem zdMulti_adj (hd : 1 ≤ d) (v w : Fin d → ℤ) :
    (zd d).adj v w = ((zdMulti d).toDigraph ∅).adj v w := by
  classical
  have hns : ((zdMulti d).toDigraph ∅).deg v ≠ 0 := by
    rw [← zdMulti_deg]; exact zd_deg_ne_zero hd v
  rw [InfiniteGraph.adj_toDigraph (zdMulti d) (S := ∅) ⟨v, hns⟩ w, Digraph.adj_eq_ite_of_simple _ (zd_isSimple d)]
  by_cases h : (zd d).Adj v w
  · rw [if_pos h]
    symm
    rw [Finset.card_eq_one]
    refine ⟨⟨s(v, w), (zdGraph d).mem_edgeSet.2 h⟩, ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, he⟩
      exact Subtype.ext he
    · rintro rfl
      exact ⟨(zdMulti d).mem_incident.2 (Sym2.mem_mk_left _ _), rfl⟩
  · rw [if_neg h]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ he
    apply h
    have := e.2
    have he' : e.1 = s(v, w) := he
    rw [he'] at this
    exact (zdGraph d).mem_edgeSet.1 this

/-! ### The cube count -/

/-- The toppled-edges count for a cube (`chapter-sandpile.tex`, lines 1686-1698): if every site of the cube `{0, …, m}^d`
topples in a legal sequence from `n δ_0`, then `(m + 1)^d ≤ n + 1`. -/
theorem zd_cube_le (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (m : ℕ)
    (hQ : ∀ q : Fin d → ℤ, (∀ i, 0 ≤ q i ∧ q i ≤ m) → 0 < zdCnt l q) : (m + 1) ^ d ≤ n + 1 := by
  classical
  have hdeg := zdMulti_deg (d := d)
  have hadj := zdMulti_adj hd
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : (Fin d → ℤ) → ℤ, σ0 = Pi.single 0 (n : ℤ) := ⟨_, rfl⟩
  have hσ : ∀ x, x ≠ 0 → σ0 x = 0 := fun x hx => by rw [hσ0]; simp [hx]
  rw [← hσ0] at hl
  let σ' : ((zdMulti d).toDigraph ∅).Sandpile := fun v => σ0 v.1
  have hl' : ((zdMulti d).toDigraph ∅).IsLegal σ' (l.map (nsMap hdeg)) := (isLegal_comp hdeg hadj l σ').1 hl
  have h0' : 0 ≤ σ' := fun v => by
    show 0 ≤ σ0 v.1
    rw [hσ0]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have hfin : (Function.support σ').Finite := by
    refine ((Set.finite_singleton (0 : Fin d → ℤ)).preimage Subtype.val_injective.injOn).subset ?_
    intro v hv
    rw [Function.mem_support] at hv
    exact Set.mem_singleton_iff.2 (by by_contra h; exact hv (hσ _ h))
  have hdegH : ∀ v, ((zdMulti d).toDigraph ∅).deg v ≠ 0 := fun v => by rw [← hdeg]; exact zd_deg_ne_zero hd v
  have hfs : ∑ᶠ z, σ' z = n := by
    let e0 : ((zdMulti d).toDigraph ∅).NonSink ≃ (Fin d → ℤ) := Equiv.subtypeUnivEquiv hdegH
    have h1 : ∑ᶠ z, σ' z = ∑ᶠ y, σ0 y := finsum_comp_equiv e0 (f := σ0)
    rw [h1, finsum_eq_single σ0 0 hσ, hσ0]
    simp
  have hT := (zdMulti d).encard_edges_toppled_le ∅ σ' h0' hfin _ hl'
  rw [hfs, Int.toNat_natCast] at hT
  -- the toppled set `U`
  let U : Finset (Fin d → ℤ) := (l.map Subtype.val).toFinset
  have hmemU : ∀ x, x ∈ (U : Set (Fin d → ℤ)) ↔ x ∈ l.map Subtype.val := fun x => by
    simp [U]
  -- the cube
  let Q : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) m
  have hmemQ : ∀ q, q ∈ Q ↔ ∀ i, 0 ≤ q i ∧ q i ≤ m := by
    intro q
    simp [Q, Fintype.mem_piFinset]
  have hQcard : Q.card = (m + 1) ^ d := by
    simp [Q, Fintype.card_piFinset]
  have hQU : Q ⊆ U := by
    intro q hq
    exact List.mem_toFinset.2 (List.count_pos_iff.1 (hQ q ((hmemQ q).1 hq)))
  have h0U : (0 : Fin d → ℤ) ∈ U := hQU ((hmemQ 0).2 fun i => ⟨le_refl _, by simp⟩)
  -- `U` is connected
  have hconn : ((zdGraph d).induce (U : Set (Fin d → ℤ))).Connected := by
    have hwalk : ∀ x : (U : Set (Fin d → ℤ)), ((zdGraph d).induce (U : Set (Fin d → ℤ))).Reachable
        ⟨0, h0U⟩ x := by
      intro x
      obtain ⟨p, hp⟩ := zd_support_walk σ0 hσ l hl x.1 ((hmemU x.1).1 x.2)
      exact ⟨p.induce _ fun u hu => (hmemU u).2 (hp u hu)⟩
    haveI : Nonempty (U : Set (Fin d → ℤ)) := ⟨⟨0, h0U⟩⟩
    exact (SimpleGraph.connected_iff _).2 ⟨fun x y => (hwalk x).symm.trans (hwalk y), inferInstance⟩
  have hvert := hconn.card_vert_le_card_edgeSet_add_one
  -- at most `n` edges have both endpoints in `U`
  have hedges : Nat.card ((zdGraph d).induce (U : Set (Fin d → ℤ))).edgeSet ≤ n := by
    let g : ((zdGraph d).induce (U : Set (Fin d → ℤ))).edgeSet → (zdGraph d).edgeSet :=
      (SimpleGraph.Embedding.induce (G := zdGraph d) (U : Set (Fin d → ℤ))).toHom.mapEdgeSet
    have hginj : Function.Injective g :=
      SimpleGraph.Hom.mapEdgeSet.injective _ (SimpleGraph.Embedding.induce (G := zdGraph d) _).injective
    have hmaps : Set.MapsTo g Set.univ
        {e : (zdGraph d).edgeSet | ∃ v ∈ l.map (nsMap hdeg), v.1 ∈ (zdMulti d).ends e} := by
      intro e _
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨w, hw, hwa⟩ := List.mem_map.1 ((hmemU a.1).1 a.2)
        refine ⟨nsMap hdeg w, List.mem_map_of_mem hw, ?_⟩
        show w.1 ∈ s(a.1, b.1)
        rw [hwa]
        exact Sym2.mem_mk_left _ _
    have h1 := Set.encard_le_encard_of_injOn hmaps hginj.injOn
    have h2 := h1.trans hT
    haveI : Finite ((zdGraph d).induce (U : Set (Fin d → ℤ))).edgeSet := inferInstance
    rw [Set.encard_univ, ENat.card_eq_coe_natCard] at h2
    exact_mod_cast h2
  have hUcard : U.card ≤ n + 1 := by
    have : Nat.card (U : Set (Fin d → ℤ)) = U.card := Nat.card_eq_finsetCard U
    omega
  rw [← hQcard]
  exact (Finset.card_le_card hQU).trans hUcard

end GrowthConnected

end LaplacianGrowth
