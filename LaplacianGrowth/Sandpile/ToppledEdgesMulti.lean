import LaplacianGrowth.Graph.Multigraph
import LaplacianGrowth.Sandpile.Basic
import LaplacianGrowth.Sandpile.Toppling
import LaplacianGrowth.Sandpile.Stabilization

/-!
# Toppled edges on multigraphs with sinks (`l.toppled-edges`)

`chapter-sandpile.tex` (book pin `65beea4`), lines 424-469: the edges with an endpoint that topples by time `t` number at
most the grains. Each such edge is counted at its endpoint whose last toppling is earlier (or that never topples): that
endpoint holds a grain for it at time `t`, or, if it is a sink, has absorbed one.

Route: (a) mass balance, with the grains sent into sinks (`toppledEdges_sum_toppleList`); (b) a non-sink `v` holds at least
as many grains as there are edges at `v` whose other endpoint toppled later than `v` (`toppledEdges_card_B_le`); (c) the
sinks absorb one grain per edge from a vertex of `l` (`toppledEdges_card_C_le`); (d) the counting.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The number of out-edges of `x` that lead to a sink: the grains lost by one toppling at `x`. -/
def toppledEdges_sinkOut (x : V) : ℕ :=
  (Finset.univ.filter fun i : Fin (G.deg x) => G.deg (G.head x i) = 0).card

/-- A finset of non-sinks containing the non-sink heads of the out-edges of the vertices of `l`. -/
theorem toppledEdges_exists_closed (l : List G.NonSink) :
    ∃ H : Finset G.NonSink, ∀ x ∈ l, ∀ (i : Fin (G.deg x.1)) (h : G.deg (G.head x.1 i) ≠ 0),
      (⟨G.head x.1 i, h⟩ : G.NonSink) ∈ H := by
  refine ⟨l.toFinset.biUnion fun x =>
    (Finset.univ.filter fun i : Fin (G.deg x.1) => G.deg (G.head x.1 i) ≠ 0).image
      fun i => if h : G.deg (G.head x.1 i) ≠ 0 then ⟨G.head x.1 i, h⟩ else x, ?_⟩
  intro x hx i h
  simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx, i, h, by simp [h]⟩

/-- Toppling at `x` sends `deg x - sinkOut x` grains to the non-sinks of a finset closed under non-sink heads. -/
theorem toppledEdges_sum_adj (Z : Finset G.NonSink) (x : G.NonSink)
    (hZ : ∀ (i : Fin (G.deg x.1)) (h : G.deg (G.head x.1 i) ≠ 0), (⟨G.head x.1 i, h⟩ : G.NonSink) ∈ Z) :
    ∑ w ∈ Z, (G.adj x.1 w.1 : ℤ) = (G.deg x.1 : ℤ) - G.toppledEdges_sinkOut x.1 := by
  have h1 : ∀ w : G.NonSink, (G.adj x.1 w.1 : ℤ) =
      ∑ i : Fin (G.deg x.1), if G.head x.1 i = w.1 then (1 : ℤ) else 0 := by
    intro w
    simp only [Digraph.adj, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i : Fin (G.deg x.1), ∑ w ∈ Z, (if G.head x.1 i = w.1 then (1 : ℤ) else 0) =
      if G.deg (G.head x.1 i) ≠ 0 then 1 else 0 := by
    intro i
    have h3 : ∑ w ∈ Z, (if G.head x.1 i = w.1 then (1 : ℤ) else 0) =
        ∑ w ∈ Z.map ⟨Subtype.val, Subtype.val_injective⟩, (if G.head x.1 i = w then (1 : ℤ) else 0) := by
      rw [Finset.sum_map]; rfl
    rw [h3, Finset.sum_ite_eq]
    by_cases h : G.deg (G.head x.1 i) ≠ 0
    · rw [if_pos h, if_pos]
      exact Finset.mem_map.2 ⟨⟨G.head x.1 i, h⟩, hZ i h, rfl⟩
    · rw [if_neg h, if_neg]
      intro hm
      obtain ⟨a, _, ha⟩ := Finset.mem_map.1 hm
      exact h (by rw [← ha]; exact a.2)
  simp_rw [h2]
  rw [Finset.sum_boole]
  have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (G.deg x.1))))
    (fun i => G.deg (G.head x.1 i) ≠ 0)
  simp only [Finset.card_univ, Fintype.card_fin, not_not] at h4
  unfold toppledEdges_sinkOut
  omega

/-- Mass balance with sinks: over a finset `Z` containing `l` and the non-sink heads of the vertices of `l`, the heights
after toppling `l` plus the grains sent into sinks add up to the heights before. -/
theorem toppledEdges_sum_toppleList (σ : G.Sandpile) (l : List G.NonSink) (Z : Finset G.NonSink)
    (hl : ∀ x ∈ l, x ∈ Z)
    (hZ : ∀ x ∈ l, ∀ (i : Fin (G.deg x.1)) (h : G.deg (G.head x.1 i) ≠ 0), (⟨G.head x.1 i, h⟩ : G.NonSink) ∈ Z) :
    ∑ w ∈ Z, G.toppleList σ l w + ∑ x ∈ Z, (l.count x : ℤ) * G.toppledEdges_sinkOut x.1 = ∑ w ∈ Z, σ w := by
  have hpt : ∀ w, G.toppleList σ l w =
      σ w + ∑ x ∈ Z, (l.count x : ℤ) * G.adj x.1 w.1 - (l.count w : ℤ) * G.deg w.1 :=
    fun w => G.toppleList_apply σ l Z hl w
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have h5 : ∀ x ∈ Z, ∑ w ∈ Z, (l.count x : ℤ) * (G.adj x.1 w.1 : ℤ) =
      (l.count x : ℤ) * ((G.deg x.1 : ℤ) - G.toppledEdges_sinkOut x.1) := by
    intro x _
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ l
    · rw [toppledEdges_sum_adj G Z x (hZ x hx)]
    · rw [List.count_eq_zero_of_not_mem hx]; simp
  rw [Finset.sum_congr rfl h5]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end LaplacianGrowth.Digraph

namespace LaplacianGrowth.Multigraph

/-- `0` if `v ∉ m`, else one more than the position of the last occurrence of `v` in `m` (the time of the last toppling,
`0` if `v` does not topple). -/
def toppledEdges_lastIdx {V : Type*} [DecidableEq V] : List V → V → ℕ
  | [], _ => 0
  | x :: l, v => if v ∈ l then toppledEdges_lastIdx l v + 1 else if x = v then 1 else 0

variable {V : Type*} [DecidableEq V]

theorem toppledEdges_lastIdx_pos_iff (m : List V) (v : V) : 0 < toppledEdges_lastIdx m v ↔ v ∈ m := by
  cases m with
  | nil => simp [toppledEdges_lastIdx]
  | cons x l =>
    by_cases hv : v ∈ l
    · simp [toppledEdges_lastIdx, hv]
    · by_cases hx : x = v
      · simp [toppledEdges_lastIdx, hv, hx]
      · simp [toppledEdges_lastIdx, hv, hx, Ne.symm hx]

theorem toppledEdges_lastIdx_eq_zero (m : List V) (v : V) (hv : v ∉ m) : toppledEdges_lastIdx m v = 0 := by
  by_contra h
  exact hv ((toppledEdges_lastIdx_pos_iff m v).1 (Nat.pos_of_ne_zero h))

theorem toppledEdges_lastIdx_cons_of_mem (x : V) (m : List V) (v : V) (hv : v ∈ m) :
    toppledEdges_lastIdx (x :: m) v = toppledEdges_lastIdx m v + 1 := by
  simp [toppledEdges_lastIdx, hv]

theorem toppledEdges_lastIdx_cons_le_one (x : V) (m : List V) (v : V) (hv : v ∉ m) :
    toppledEdges_lastIdx (x :: m) v ≤ 1 := by
  simp only [toppledEdges_lastIdx, hv, if_false]
  split_ifs <;> omega

theorem toppledEdges_lastIdx_cons_self (x : V) (m : List V) (hx : x ∉ m) :
    toppledEdges_lastIdx (x :: m) x = 1 := by
  simp [toppledEdges_lastIdx, hx]

/-- Distinct vertices of `m` have distinct last-toppling times ("distinct topplings occur at distinct times"). -/
theorem toppledEdges_lastIdx_inj (m : List V) {v w : V} (hv : v ∈ m)
    (h : toppledEdges_lastIdx m v = toppledEdges_lastIdx m w) : v = w := by
  induction m with
  | nil => simp at hv
  | cons x m ih =>
    by_cases hvm : v ∈ m
    · by_cases hwm : w ∈ m
      · rw [toppledEdges_lastIdx_cons_of_mem _ _ _ hvm, toppledEdges_lastIdx_cons_of_mem _ _ _ hwm] at h
        exact ih hvm (by omega)
      · have h1 := toppledEdges_lastIdx_cons_le_one x m w hwm
        have h2 := (toppledEdges_lastIdx_pos_iff m v).2 hvm
        rw [toppledEdges_lastIdx_cons_of_mem _ _ _ hvm] at h
        omega
    · have hvx : v = x := by simpa [hvm] using hv
      subst hvx
      by_cases hwm : w ∈ m
      · have h2 := (toppledEdges_lastIdx_pos_iff m w).2 hwm
        rw [toppledEdges_lastIdx_cons_of_mem _ _ _ hwm, toppledEdges_lastIdx_cons_self _ _ hvm] at h
        omega
      · by_contra hne
        have h3 : toppledEdges_lastIdx (v :: m) w = 0 := by simp [toppledEdges_lastIdx, hwm, hne]
        rw [toppledEdges_lastIdx_cons_self _ _ hvm] at h
        omega

end LaplacianGrowth.Multigraph

namespace LaplacianGrowth.Multigraph

variable {V : Type*} {E : Type*} [DecidableEq V] (M : Multigraph V E)

omit [DecidableEq V] in
theorem toppledEdges_not_mem {S : Set V} (x : (M.toDigraph S).NonSink) : x.1 ∉ S :=
  fun h => x.2 (M.toDigraph_deg_of_mem h)

omit [DecidableEq V] in
theorem toppledEdges_deg_eq {S : Set V} (x : (M.toDigraph S).NonSink) :
    (M.toDigraph S).deg x.1 = M.degree x.1 :=
  M.toDigraph_deg_of_not_mem (M.toppledEdges_not_mem x)

/-- The edge of `M` underlying the `i`-th out-edge of the non-sink `x`. -/
noncomputable def toppledEdges_edge {S : Set V} (x : (M.toDigraph S).NonSink) (i : Fin ((M.toDigraph S).deg x.1)) : E :=
  M.incidentEdge x.1 (Fin.cast (M.toppledEdges_deg_eq x) i)

theorem toppledEdges_ends_edge {S : Set V} (x : (M.toDigraph S).NonSink) (i : Fin ((M.toDigraph S).deg x.1)) :
    M.ends (M.toppledEdges_edge x i) = s(x.1, (M.toDigraph S).head x.1 i) := by
  have hx := M.toppledEdges_not_mem x
  have h : (M.toDigraph S).head x.1 i =
      Sym2.Mem.other (M.mem_ends_incidentEdge x.1 (Fin.cast (M.toppledEdges_deg_eq x) i)) := by
    simp [Multigraph.toDigraph, hx]
  rw [h]
  exact (Sym2.other_spec _).symm

omit [DecidableEq V] in
theorem toppledEdges_exists_index {S : Set V} (x : (M.toDigraph S).NonSink) {e : E} (he : x.1 ∈ M.ends e) :
    ∃ i, M.toppledEdges_edge x i = e := by
  have hmem : e ∈ M.incident x.1 := M.mem_incident.2 he
  refine ⟨Fin.cast (M.toppledEdges_deg_eq x).symm ((M.incident x.1).equivFin ⟨e, hmem⟩), ?_⟩
  simp [toppledEdges_edge, incidentEdge]

theorem toppledEdges_exists_head {S : Set V} (x : (M.toDigraph S).NonSink) {e : E} {v : V} (he : x.1 ∈ M.ends e)
    (hv : v ∈ M.ends e) (hne : v ≠ x.1) :
    ∃ i, (M.toDigraph S).head x.1 i = v ∧ M.toppledEdges_edge x i = e := by
  obtain ⟨i, hi⟩ := M.toppledEdges_exists_index x he
  refine ⟨i, ?_, hi⟩
  have h := M.toppledEdges_ends_edge x i
  rw [hi] at h
  rw [h] at hv
  rcases Sym2.mem_iff.1 hv with h' | h'
  · exact absurd h' hne
  · exact h'.symm

open scoped Classical in
/-- The edges at `v` with an endpoint in `m`. -/
noncomputable def toppledEdges_C (m : List V) (v : V) : Finset E :=
  (M.incident v).filter fun e => ∃ w ∈ M.ends e, w ∈ m

/-- Sinks (or any vertices outside `l`) absorb a grain for each edge to a vertex of `l`: the edges at the vertices of `Vs`
with an endpoint in `l` number at most the out-edges of the vertices of `l` that lead into `Vs`. -/
theorem toppledEdges_card_C_le (S : Set V) (l : List (M.toDigraph S).NonSink) (Vs : Finset V)
    (hVs : ∀ v ∈ Vs, ∀ x ∈ l, v ≠ x.1) :
    ∑ v ∈ Vs, (M.toppledEdges_C (l.map Subtype.val) v).card ≤
      ∑ x ∈ l.toFinset,
        (Finset.univ.filter fun i : Fin ((M.toDigraph S).deg x.1) => (M.toDigraph S).head x.1 i ∈ Vs).card := by
  classical
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_le_card_of_surjOn
    (fun p : (Σ x : (M.toDigraph S).NonSink, Fin ((M.toDigraph S).deg x.1)) =>
      (⟨(M.toDigraph S).head p.1.1 p.2, M.toppledEdges_edge p.1 p.2⟩ : Σ _ : V, E)) ?_
  rintro ⟨v, e⟩ hve
  simp only [Finset.mem_coe, Finset.mem_sigma, toppledEdges_C, Finset.mem_filter, mem_incident,
    List.mem_map] at hve
  obtain ⟨hv, hev, w, hw, y, hy, rfl⟩ := hve
  have hne : v ≠ y.1 := hVs v hv y hy
  obtain ⟨i, hi1, hi2⟩ := M.toppledEdges_exists_head y hw hev hne
  refine ⟨⟨y, i⟩, ?_, ?_⟩
  · simp [hi1, hv, hy]
  · simp [hi1, hi2]

end LaplacianGrowth.Multigraph

namespace LaplacianGrowth.Multigraph

variable {V : Type*} {E : Type*} [DecidableEq V] (M : Multigraph V E)

open scoped Classical

/-- The edges at `v` whose other endpoint has a later last toppling (in `m`) than `v`. -/
noncomputable def toppledEdges_B (m : List V) (v : V) : Finset E :=
  (M.incident v).filter fun e => ∃ w ∈ M.ends e, toppledEdges_lastIdx m v < toppledEdges_lastIdx m w

theorem toppledEdges_B_eq_C (m : List V) (v : V) (hv : v ∉ m) :
    M.toppledEdges_B m v = M.toppledEdges_C m v := by
  unfold toppledEdges_B toppledEdges_C
  apply Finset.filter_congr
  intro e _
  rw [toppledEdges_lastIdx_eq_zero m v hv]
  simp only [toppledEdges_lastIdx_pos_iff]

/-- A non-sink outside `l` holds at least one grain for each edge at it with an endpoint in `l`. -/
theorem toppledEdges_card_C_le_toppleList (S : Set V) (σ : (M.toDigraph S).Sandpile) (hσ : 0 ≤ σ)
    (l : List (M.toDigraph S).NonSink) (v : (M.toDigraph S).NonSink) (hv : v ∉ l) :
    ((M.toppledEdges_C (l.map Subtype.val) v.1).card : ℤ) ≤ (M.toDigraph S).toppleList σ l v := by
  have h1 := M.toppledEdges_card_C_le S l {v.1} (by
    intro u hu x hx
    rw [Finset.mem_singleton] at hu
    subst hu
    intro h
    exact hv (by rw [Subtype.ext h]; exact hx))
  rw [Finset.sum_singleton] at h1
  rw [(M.toDigraph S).toppleList_apply σ l l.toFinset (fun x hx => List.mem_toFinset.2 hx) v,
    List.count_eq_zero_of_not_mem hv]
  have h2 : ∀ x ∈ l.toFinset,
      ((Finset.univ.filter fun i : Fin ((M.toDigraph S).deg x.1) =>
        (M.toDigraph S).head x.1 i ∈ ({v.1} : Finset V)).card : ℤ) ≤
      (l.count x : ℤ) * ((M.toDigraph S).adj x.1 v.1 : ℤ) := by
    intro x hx
    have hc : 1 ≤ l.count x := List.count_pos_iff.2 (List.mem_toFinset.1 hx)
    have hadj : (M.toDigraph S).adj x.1 v.1 =
        (Finset.univ.filter fun i : Fin ((M.toDigraph S).deg x.1) =>
          (M.toDigraph S).head x.1 i ∈ ({v.1} : Finset V)).card := by
      simp [Digraph.adj]
    rw [hadj]
    have : (1 : ℤ) ≤ l.count x := by exact_mod_cast hc
    have h0 : (0 : ℤ) ≤ (Finset.univ.filter fun i : Fin ((M.toDigraph S).deg x.1) =>
        (M.toDigraph S).head x.1 i ∈ ({v.1} : Finset V)).card := by positivity
    nlinarith
  have h3 := Finset.sum_le_sum h2
  have h4 : (0 : ℤ) ≤ σ v := Pi.le_def.1 hσ v
  have h5 : ((M.toppledEdges_C (l.map Subtype.val) v.1).card : ℤ) ≤ ∑ x ∈ l.toFinset,
      ((Finset.univ.filter fun i : Fin ((M.toDigraph S).deg x.1) =>
        (M.toDigraph S).head x.1 i ∈ ({v.1} : Finset V)).card : ℤ) := by exact_mod_cast h1
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  linarith

/-- Step (b): after a legal toppling list, a non-sink `v` holds at least one grain for each edge at `v` whose other endpoint
has a later last toppling than `v`. -/
theorem toppledEdges_card_B_le (S : Set V) (l : List (M.toDigraph S).NonSink) :
    ∀ σ₀ : (M.toDigraph S).Sandpile, 0 ≤ σ₀ → (M.toDigraph S).IsLegal σ₀ l → ∀ v : (M.toDigraph S).NonSink,
      ((M.toppledEdges_B (l.map Subtype.val) v.1).card : ℤ) ≤ (M.toDigraph S).toppleList σ₀ l v := by
  induction l with
  | nil =>
    intro σ₀ h0 _ v
    have h : M.toppledEdges_B (([] : List (M.toDigraph S).NonSink).map Subtype.val) v.1 = ∅ := by
      simp [toppledEdges_B, toppledEdges_lastIdx]
    rw [h]
    simpa using Pi.le_def.1 h0 v
  | cons x l ih =>
    intro σ₀ h0 hl v
    obtain ⟨hv, hl'⟩ := ((M.toDigraph S).isLegal_cons σ₀ x l).1 hl
    have hη : 0 ≤ (M.toDigraph S).topple σ₀ x :=
      (M.toDigraph S).toppleList_nonneg σ₀ [x] h0
        (((M.toDigraph S).isLegal_cons σ₀ x []).2 ⟨hv, (M.toDigraph S).isLegal_nil _⟩)
    have hmap : ((x :: l).map Subtype.val) = x.1 :: l.map Subtype.val := rfl
    by_cases hvl : v.1 ∈ l.map Subtype.val
    · have hEq : M.toppledEdges_B (x.1 :: l.map Subtype.val) v.1 = M.toppledEdges_B (l.map Subtype.val) v.1 := by
        unfold toppledEdges_B
        apply Finset.filter_congr
        intro e _
        have hv1 := (toppledEdges_lastIdx_pos_iff _ v.1).2 hvl
        rw [toppledEdges_lastIdx_cons_of_mem _ _ _ hvl]
        constructor <;> rintro ⟨w, hw, hlt⟩ <;> refine ⟨w, hw, ?_⟩
        · by_cases hwm : w ∈ l.map Subtype.val
          · rw [toppledEdges_lastIdx_cons_of_mem _ _ _ hwm] at hlt; omega
          · have := toppledEdges_lastIdx_cons_le_one x.1 _ w hwm; omega
        · have hwm : w ∈ l.map Subtype.val := (toppledEdges_lastIdx_pos_iff _ w).1 (by omega)
          rw [toppledEdges_lastIdx_cons_of_mem _ _ _ hwm]; omega
      rw [hmap, hEq, (M.toDigraph S).toppleList_cons]
      exact ih _ hη hl' v
    · have hvl' : v ∉ l := fun h => hvl (List.mem_map.2 ⟨v, h, rfl⟩)
      by_cases hxv : x.1 = v.1
      · have hxm : x.1 ∉ l.map Subtype.val := by rw [hxv]; exact hvl
        have hEq : M.toppledEdges_B (x.1 :: l.map Subtype.val) v.1 = M.toppledEdges_C (l.map Subtype.val) v.1 := by
          unfold toppledEdges_B toppledEdges_C
          apply Finset.filter_congr
          intro e _
          have h1 : toppledEdges_lastIdx (x.1 :: l.map Subtype.val) v.1 = 1 := by
            rw [← hxv]; exact toppledEdges_lastIdx_cons_self _ _ hxm
          rw [h1]
          constructor
          · rintro ⟨w, hw, hlt⟩
            refine ⟨w, hw, ?_⟩
            by_contra hwm
            have := toppledEdges_lastIdx_cons_le_one x.1 _ w hwm
            omega
          · rintro ⟨w, hw, hwm⟩
            refine ⟨w, hw, ?_⟩
            have := (toppledEdges_lastIdx_pos_iff _ w).2 hwm
            rw [toppledEdges_lastIdx_cons_of_mem _ _ _ hwm]
            omega
        rw [hmap, hEq, (M.toDigraph S).toppleList_cons]
        exact M.toppledEdges_card_C_le_toppleList S _ hη l v hvl'
      · have hvm : v.1 ∉ x.1 :: l.map Subtype.val := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => hxv h.symm, hvl⟩
        have hvl'' : v ∉ x :: l := by
          intro h
          exact hvm (by rw [← hmap]; exact List.mem_map.2 ⟨v, h, rfl⟩)
        rw [hmap, M.toppledEdges_B_eq_C _ _ hvm, ← hmap]
        exact M.toppledEdges_card_C_le_toppleList S σ₀ h0 (x :: l) v hvl''

end LaplacianGrowth.Multigraph

namespace LaplacianGrowth.Multigraph

variable {V : Type*} {E : Type*} [DecidableEq V] (M : Multigraph V E)

/-- Proof of `l.toppled-edges`, `chapter-sandpile.tex` lines 439-443 and 453-454 at `65beea4` ("Distinct topplings
occur at distinct times, so $t_v\neq t_w$; say $t_v<t_w$"; "Each edge with an endpoint in $W$ is counted at [...] the one
whose last toppling is earlier"): an edge at a toppled vertex `x` is in `toppledEdges_B` of one of its endpoints. -/
theorem toppledEdges_mem_B_of_incident (S : Set V) (l : List (M.toDigraph S).NonSink) (e : E)
    (x : (M.toDigraph S).NonSink) (hx : x ∈ l) (hex : e ∈ M.incident x.1) :
    ∃ v ∈ M.ends e, e ∈ M.toppledEdges_B (l.map Subtype.val) v := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : List V, m = l.map Subtype.val := ⟨_, rfl⟩
  rw [← hm]
  have hxe : x.1 ∈ M.ends e := M.mem_incident.1 hex
  have hxm : x.1 ∈ m := by rw [hm]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  have hvmem : Sym2.Mem.other hxe ∈ M.ends e := Sym2.other_mem hxe
  have hvx : Sym2.Mem.other hxe ≠ x.1 := by
    intro h
    apply M.not_isDiag e
    rw [← Sym2.other_spec hxe, h]
    exact Sym2.mk_isDiag_iff.2 rfl
  rcases lt_trichotomy (toppledEdges_lastIdx m (Sym2.Mem.other hxe)) (toppledEdges_lastIdx m x.1) with hlt | heq | hgt
  · refine ⟨Sym2.Mem.other hxe, hvmem, ?_⟩
    unfold toppledEdges_B
    rw [Finset.mem_filter]
    exact ⟨M.mem_incident.2 hvmem, x.1, hxe, hlt⟩
  · exact absurd (toppledEdges_lastIdx_inj m hxm heq.symm) (Ne.symm hvx)
  · refine ⟨x.1, hxe, ?_⟩
    unfold toppledEdges_B
    rw [Finset.mem_filter]
    exact ⟨hex, _, hvmem, hgt⟩

/-- Proof of `l.toppled-edges`, `chapter-sandpile.tex` lines 444-445 and 452 at `65beea4` ("If $v\in S$, this grain has
disappeared into $v$"; "every $v\in S$ has absorbed at least that many grains"): the edges counted at the sinks of `F`
are at most the grains sent into sinks by the topplings of `l`. -/
theorem toppledEdges_sum_B_sinks_le (S : Set V) (l : List (M.toDigraph S).NonSink) (F : Finset V)
    (Z : Finset (M.toDigraph S).NonSink) (hZl : ∀ x ∈ l, x ∈ Z) :
    (∑ v ∈ F with ¬ (M.toDigraph S).deg v ≠ 0, ((M.toppledEdges_B (l.map Subtype.val) v).card : ℤ)) ≤
      ∑ x ∈ Z, (l.count x : ℤ) * (M.toDigraph S).toppledEdges_sinkOut x.1 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : List V, m = l.map Subtype.val := ⟨_, rfl⟩
  rw [← hm]
  have hnm : ∀ v ∈ F.filter (fun v => ¬ (M.toDigraph S).deg v ≠ 0), v ∉ m := by
    intro v hv hvm
    rw [Finset.mem_filter] at hv
    rw [hm] at hvm
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hvm
    exact hv.2 y.2
  have e2 : ∑ v ∈ F with ¬ (M.toDigraph S).deg v ≠ 0, (M.toppledEdges_B m v).card =
      ∑ v ∈ F with ¬ (M.toDigraph S).deg v ≠ 0, (M.toppledEdges_C m v).card :=
    Finset.sum_congr rfl fun v hv => by rw [M.toppledEdges_B_eq_C m v (hnm v hv)]
  have h6 := M.toppledEdges_card_C_le S l (F.filter fun v => ¬ (M.toDigraph S).deg v ≠ 0) (by
    intro v hv x hx hvx
    rw [Finset.mem_filter] at hv
    exact hv.2 (by rw [hvx]; exact x.2))
  rw [← hm] at h6
  have h7 : ∑ x ∈ l.toFinset, (Finset.univ.filter fun i : Fin ((M.toDigraph S).deg x.1) =>
      (M.toDigraph S).head x.1 i ∈ (F.filter fun v => ¬ (M.toDigraph S).deg v ≠ 0)).card ≤
      ∑ x ∈ l.toFinset, (M.toDigraph S).toppledEdges_sinkOut x.1 := by
    apply Finset.sum_le_sum
    intro x _
    unfold Digraph.toppledEdges_sinkOut
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi ⊢
    exact hi.2
  have h8 : ∑ x ∈ l.toFinset, ((M.toDigraph S).toppledEdges_sinkOut x.1 : ℤ) ≤
      ∑ x ∈ Z, (l.count x : ℤ) * (M.toDigraph S).toppledEdges_sinkOut x.1 := by
    calc ∑ x ∈ l.toFinset, ((M.toDigraph S).toppledEdges_sinkOut x.1 : ℤ)
        ≤ ∑ x ∈ l.toFinset, (l.count x : ℤ) * (M.toDigraph S).toppledEdges_sinkOut x.1 := by
          apply Finset.sum_le_sum
          intro x hx
          have hc : 1 ≤ l.count x := List.count_pos_iff.2 (List.mem_toFinset.1 hx)
          have : (1 : ℤ) ≤ l.count x := by exact_mod_cast hc
          have h0' : (0 : ℤ) ≤ (M.toDigraph S).toppledEdges_sinkOut x.1 := by positivity
          nlinarith
      _ ≤ ∑ x ∈ Z, (l.count x : ℤ) * (M.toDigraph S).toppledEdges_sinkOut x.1 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx; exact hZl x (List.mem_toFinset.1 hx)
          · intro x _ _; positivity
  have h9 : (∑ v ∈ F with ¬ (M.toDigraph S).deg v ≠ 0, (M.toppledEdges_B m v).card : ℕ) ≤
      ∑ x ∈ l.toFinset, (M.toDigraph S).toppledEdges_sinkOut x.1 := by
    rw [e2]; exact h6.trans h7
  have h10 : (∑ v ∈ F with ¬ (M.toDigraph S).deg v ≠ 0, ((M.toppledEdges_B m v).card : ℤ)) ≤
      ∑ x ∈ l.toFinset, ((M.toDigraph S).toppledEdges_sinkOut x.1 : ℤ) := by exact_mod_cast h9
  exact h10.trans h8

/-- `l.toppled-edges`: at most `N` edges have an endpoint that topples in a legal toppling list from `σ₀ ≥ 0` with `N`
grains, on the multigraph `M` with the vertices of `S` made sinks (`chapter-sandpile.tex` lines 438-457 at `65beea4`).
Each edge is counted at its endpoint with the earlier last toppling (`toppledEdges_mem_B_of_incident`); the counts at
non-sinks are at most the heights (`toppledEdges_card_B_le`, lines 445-451), those at sinks at most the absorbed grains
(`toppledEdges_sum_B_sinks_le`), and heights and absorbed grains total `N` (`toppledEdges_sum_toppleList`, lines
455-456). -/
theorem encard_edges_toppled_le (S : Set V) (σ₀ : (M.toDigraph S).Sandpile) (h0 : 0 ≤ σ₀)
    (hfin : (Function.support σ₀).Finite) (l : List (M.toDigraph S).NonSink) (hl : (M.toDigraph S).IsLegal σ₀ l) :
    {e : E | ∃ v ∈ l, v.1 ∈ M.ends e}.encard ≤ ((∑ᶠ x, σ₀ x).toNat : ℕ∞) := by
  classical
  -- the finset of edges with an endpoint in `l`
  obtain ⟨T, hT⟩ : ∃ T : Finset E, T = l.toFinset.biUnion (fun x => M.incident x.1) := ⟨_, rfl⟩
  have hset : {e : E | ∃ v ∈ l, v.1 ∈ M.ends e} = ↑T := by
    ext e
    simp [hT, mem_incident]
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  obtain ⟨m, hm⟩ : ∃ m : List V, m = l.map Subtype.val := ⟨_, rfl⟩
  -- the vertices met by the edges of `T`
  obtain ⟨F, hF⟩ : ∃ F : Finset V, F = T.biUnion (fun e => (M.ends e).toFinset) := ⟨_, rfl⟩
  have hFmem : ∀ e ∈ T, ∀ v ∈ M.ends e, v ∈ F := by
    intro e he v hv
    rw [hF, Finset.mem_biUnion]
    exact ⟨e, he, Sym2.mem_toFinset.2 hv⟩
  -- every edge of `T` is counted at its endpoint with the earlier last toppling
  have hTsub : T ⊆ F.biUnion (fun v => M.toppledEdges_B m v) := by
    intro e he
    obtain ⟨x, hx, hex⟩ : ∃ x ∈ l, e ∈ M.incident x.1 := by simpa [hT] using he
    obtain ⟨v, hv, hBv⟩ := M.toppledEdges_mem_B_of_incident S l e x hx hex
    rw [← hm] at hBv
    exact Finset.mem_biUnion.2 ⟨v, hFmem e he v hv, hBv⟩
  have hcard : T.card ≤ ∑ v ∈ F, (M.toppledEdges_B m v).card :=
    (Finset.card_le_card hTsub).trans Finset.card_biUnion_le
  -- split `F` into non-sinks and sinks
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun v => (M.toDigraph S).deg v ≠ 0)
    (fun v => (M.toppledEdges_B m v).card)
  -- a finset `Z` of non-sinks for the mass balance
  obtain ⟨H, hH⟩ := (M.toDigraph S).toppledEdges_exists_closed l
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (M.toDigraph S).NonSink,
      Z = hfin.toFinset ∪ F.subtype (fun v => (M.toDigraph S).deg v ≠ 0) ∪ l.toFinset ∪ H := ⟨_, rfl⟩
  have hZl : ∀ x ∈ l, x ∈ Z := by
    intro x hx; rw [hZ]; simp [hx]
  have hZH : ∀ x ∈ l, ∀ (i : Fin ((M.toDigraph S).deg x.1)) (h : (M.toDigraph S).deg ((M.toDigraph S).head x.1 i) ≠ 0),
      (⟨(M.toDigraph S).head x.1 i, h⟩ : (M.toDigraph S).NonSink) ∈ Z := by
    intro x hx i h; rw [hZ]; simp [hH x hx i h]
  have hbal := (M.toDigraph S).toppledEdges_sum_toppleList σ₀ l Z hZl hZH
  have hfs : ∑ᶠ x, σ₀ x = ∑ w ∈ Z, σ₀ w := by
    apply finsum_eq_sum_of_support_subset
    intro w hw
    have hwZ : w ∈ Z := by
      rw [hZ]
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (hfin.mem_toFinset.2 hw)))
    exact hwZ
  have hnn : 0 ≤ (M.toDigraph S).toppleList σ₀ l :=
    (M.toDigraph S).toppleList_nonneg σ₀ l h0 hl
  -- non-sinks of `F`
  have hn : (∑ v ∈ F with (M.toDigraph S).deg v ≠ 0, ((M.toppledEdges_B m v).card : ℤ)) ≤
      ∑ w ∈ Z, (M.toDigraph S).toppleList σ₀ l w := by
    have e1 : ∑ v ∈ F with (M.toDigraph S).deg v ≠ 0, ((M.toppledEdges_B m v).card : ℤ) =
        ∑ u ∈ F.subtype (fun v => (M.toDigraph S).deg v ≠ 0), ((M.toppledEdges_B m u.1).card : ℤ) :=
      (Finset.sum_subtype_eq_sum_filter (fun v => ((M.toppledEdges_B m v).card : ℤ))).symm
    rw [e1]
    calc ∑ u ∈ F.subtype (fun v => (M.toDigraph S).deg v ≠ 0), ((M.toppledEdges_B m u.1).card : ℤ)
        ≤ ∑ u ∈ F.subtype (fun v => (M.toDigraph S).deg v ≠ 0), (M.toDigraph S).toppleList σ₀ l u :=
          Finset.sum_le_sum fun u _ => by rw [hm]; exact M.toppledEdges_card_B_le S l σ₀ h0 hl u
      _ ≤ ∑ w ∈ Z, (M.toDigraph S).toppleList σ₀ l w := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro u hu; rw [hZ]; simp [hu]
          · intro u _ _; exact Pi.le_def.1 hnn u
  -- sinks of `F`
  have hs : (∑ v ∈ F with ¬ (M.toDigraph S).deg v ≠ 0, ((M.toppledEdges_B m v).card : ℤ)) ≤
      ∑ x ∈ Z, (l.count x : ℤ) * (M.toDigraph S).toppledEdges_sinkOut x.1 := by
    rw [hm]
    exact M.toppledEdges_sum_B_sinks_le S l F Z hZl
  have hcardZ : (T.card : ℤ) ≤ ∑ᶠ x, σ₀ x := by
    have h11 : (T.card : ℤ) ≤ ∑ v ∈ F, ((M.toppledEdges_B m v).card : ℤ) := by exact_mod_cast hcard
    have h12 : ∑ v ∈ F, ((M.toppledEdges_B m v).card : ℤ) =
        ∑ v ∈ F with (M.toDigraph S).deg v ≠ 0, ((M.toppledEdges_B m v).card : ℤ) +
        ∑ v ∈ F with ¬ (M.toDigraph S).deg v ≠ 0, ((M.toppledEdges_B m v).card : ℤ) := by
      exact_mod_cast hsplit.symm
    rw [hfs]
    linarith
  have : T.card ≤ (∑ᶠ x, σ₀ x).toNat := (Int.le_toNat ((Int.natCast_nonneg _).trans hcardZ)).2 hcardZ
  exact_mod_cast this

end LaplacianGrowth.Multigraph
