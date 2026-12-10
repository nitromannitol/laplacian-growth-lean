import LaplacianGrowth.Rotor.AdaptiveSampling
import LaplacianGrowth.Rotor.LivePath

/-!
# The exploration queue of `c.degree-three-recurrence`

`chapter-rotor-basic.tex` at `65beea4`, lines 1916-1924 and Step 1 (1926-1948), Step 2 (1950-1954).
-/

open scoped Classical

namespace LaplacianGrowth
namespace Digraph

variable {V : Type*} [DecidableEq V]

/-- The graph of the corollary as a digraph: simple, undirected (each edge with both orientations), degrees in `[1, 3]`. -/
structure Ok (G : Digraph V) : Prop where
  simple : G.IsSimple
  symm : G.IsSymmetric
  deg1 : ∀ v, 1 ≤ G.deg v
  deg3 : ∀ v, G.deg v ≤ 3

namespace Expl

variable (G : Digraph V)

/-- The number of explored edges at `v`. -/
def dE (E : Finset (Sym2 V)) (v : V) : ℕ := ((nbrs G v).filter fun w => s(v, w) ∈ E).card

/-- The position `r_v` of the out-edge `i` of `v` for the rotor `r` at `v` (as `Digraph.rotorPos`). -/
def posOf (v : V) (r i : Fin (G.deg v)) : ℕ := (i.val + G.deg v - r.val - 1) % G.deg v + 1

omit [DecidableEq V] in
theorem rotorPos_eq (ρ : G.RotorConfig (∅ : Set V)) (v : V) (i : Fin (G.deg v)) :
    G.rotorPos ρ v i = posOf G v (rt G ρ v) i := rfl

/-- The edges newly explored when `v` is processed with rotor `r`: the unexplored `{v, w}` with `r_v(w) < r_v(u)` for an explored `{v, u}`. -/
def newN (E : Finset (Sym2 V)) (v : V) (r : Fin (G.deg v)) : Finset V :=
  (nbrs G v).filter fun w => s(v, w) ∉ E ∧
    ∃ i j : Fin (G.deg v), G.head v i = w ∧ s(v, G.head v j) ∈ E ∧ posOf G v r i < posOf G v r j

/-- The state of the exploration: the explored edges, the queue (first entry first), the vertices processed so far (with multiplicity) and
the rotors examined (the value at an unexamined vertex is irrelevant). -/
structure St where
  E : Finset (Sym2 V)
  q : List V
  procs : Multiset V
  rot : (v : V) → Fin (G.deg v)

/-- Processing `v` with rotor `r`: remove all its entries, explore the edges `newN`, queue their other endpoints. -/
noncomputable def procStep (s : St G) (v : V) (r : Fin (G.deg v)) : St G where
  E := s.E ∪ (newN G s.E v r).image fun w => s(v, w)
  q := s.q.filter (· ≠ v) ++ (newN G s.E v r).toList
  procs := v ::ₘ s.procs
  rot := Function.update s.rot v r

variable {G}

theorem card_nbrs_le (v : V) : (nbrs G v).card ≤ G.deg v := by
  calc (nbrs G v).card ≤ (Finset.univ : Finset (Fin (G.deg v))).card := Finset.card_image_le
    _ = G.deg v := by simp

theorem dE_le_card (E : Finset (Sym2 V)) (v : V) : dE G E v ≤ (nbrs G v).card := Finset.card_filter_le _ _

theorem newN_sub (E : Finset (Sym2 V)) (v : V) (r : Fin (G.deg v)) : newN G E v r ⊆ nbrs G v := Finset.filter_subset _ _

theorem not_mem_of_mem_newN {E : Finset (Sym2 V)} {v w : V} {r : Fin (G.deg v)} (h : w ∈ newN G E v r) : s(v, w) ∉ E :=
  (Finset.mem_filter.1 h).2.1

theorem card_newN_add_dE (E : Finset (Sym2 V)) (v : V) (r : Fin (G.deg v)) :
    (newN G E v r).card + dE G E v ≤ (nbrs G v).card := by
  unfold dE
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (newN_sub E v r) (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro w hw hw'
    exact not_mem_of_mem_newN hw (Finset.mem_filter.1 hw').2

variable (hG : Ok G)
include hG

theorem v_not_mem_newN (E : Finset (Sym2 V)) (v : V) (r : Fin (G.deg v)) : v ∉ newN G E v r := by
  intro h
  obtain ⟨i, hi⟩ := mem_nbrs.1 (newN_sub E v r h) |> fun x => x
  exact hG.simple.1 v i hi

omit hG in
theorem dE_self (E : Finset (Sym2 V)) (v : V) (r : Fin (G.deg v)) :
    dE G (E ∪ (newN G E v r).image fun w => s(v, w)) v = dE G E v + (newN G E v r).card := by
  unfold dE
  have : (nbrs G v).filter (fun w => s(v, w) ∈ E ∪ (newN G E v r).image fun w => s(v, w)) =
      (nbrs G v).filter (fun w => s(v, w) ∈ E) ∪ newN G E v r := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hw, h | ⟨w', hw', he⟩⟩
      · exact Or.inl ⟨hw, h⟩
      · have : w' = w := Sym2.congr_right.1 he
        subst this
        exact Or.inr hw'
    · rintro (⟨hw, h⟩ | h)
      · exact ⟨hw, Or.inl h⟩
      · exact ⟨newN_sub E v r h, Or.inr ⟨w, h, rfl⟩⟩
  rw [this, Finset.card_union_of_disjoint, add_comm]
  rw [Finset.disjoint_left]
  intro w hw hw'
  exact not_mem_of_mem_newN hw' (Finset.mem_filter.1 hw).2

theorem dE_other (E : Finset (Sym2 V)) (v : V) (r : Fin (G.deg v)) {u : V} (hu : u ≠ v) :
    dE G (E ∪ (newN G E v r).image fun w => s(v, w)) u = dE G E u + (if u ∈ newN G E v r then 1 else 0) := by
  unfold dE
  by_cases huN : u ∈ newN G E v r
  · have hvu : v ∈ nbrs G u := mem_nbrs.2 ((hG.symm v u).1 (mem_nbrs.1 (newN_sub E v r huN)))
    have : (nbrs G u).filter (fun w => s(u, w) ∈ E ∪ (newN G E v r).image fun w => s(v, w)) =
        insert v ((nbrs G u).filter (fun w => s(u, w) ∈ E)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_insert]
      constructor
      · rintro ⟨hw, h | ⟨w', hw', he⟩⟩
        · exact Or.inr ⟨hw, h⟩
        · rcases Sym2.eq_iff.1 he.symm with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 hu
          · exact Or.inl h2
      · rintro (rfl | ⟨hw, h⟩)
        · exact ⟨hvu, Or.inr ⟨u, huN, Sym2.eq_swap⟩⟩
        · exact ⟨hw, Or.inl h⟩
    rw [this, Finset.card_insert_of_notMem, if_pos huN]
    intro h
    exact not_mem_of_mem_newN huN (by rw [Sym2.eq_swap]; exact (Finset.mem_filter.1 h).2)
  · rw [if_neg huN, add_zero]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hw, h | ⟨w', hw', he⟩⟩
      · exact ⟨hw, h⟩
      · rcases Sym2.eq_iff.1 he.symm with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hu
        · exact absurd (by rw [h1]; exact hw') huN
    · rintro ⟨hw, h⟩
      exact ⟨hw, Or.inl h⟩

omit hG in
theorem procStep_E (s : St G) (v : V) (r : Fin (G.deg v)) :
    (procStep G s v r).E = s.E ∪ (newN G s.E v r).image fun w => s(v, w) := rfl

omit hG in
theorem count_filter_ne (q : List V) (u v : V) : (q.filter (· ≠ v)).count u = if u = v then 0 else q.count u := by
  by_cases h : u = v
  · subst h; rw [if_pos rfl, List.count_eq_zero]; simp
  · rw [if_neg h, List.count_filter]; simp [h]

omit hG in
theorem count_q (s : St G) (v : V) (r : Fin (G.deg v)) (u : V) :
    (procStep G s v r).q.count u = (if u = v then 0 else s.q.count u) + (if u ∈ newN G s.E v r then 1 else 0) := by
  simp only [procStep]
  rw [List.count_append, count_filter_ne, (Finset.nodup_toList _).count]
  simp

omit hG in
theorem count_procs (s : St G) (v : V) (r : Fin (G.deg v)) (u : V) :
    (procStep G s v r).procs.count u = s.procs.count u + (if u = v then 1 else 0) := by
  simp [procStep, Multiset.count_cons]

omit hG in
theorem mem_E_of_ne (E : Finset (Sym2 V)) (v : V) (r : Fin (G.deg v)) {u w : V} (hu : u ≠ v) (huN : u ∉ newN G E v r)
    (h : s(u, w) ∈ E ∪ (newN G E v r).image fun w => s(v, w)) : s(u, w) ∈ E := by
  rcases Finset.mem_union.1 h with h | h
  · exact h
  · obtain ⟨w', hw', he⟩ := Finset.mem_image.1 h
    rcases Sym2.eq_iff.1 he.symm with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hu
    · exact absurd (by rw [h1]; exact hw') huN

/-- The invariants of the exploration: `cnt_le`, `cnt_new` are the book's count of entries ("one entry is queued for each endpoint of each explored
edge, except the vertex processed when the edge was explored": an unprocessed `v` has as many entries as explored edges, and processed
`v` has `procs.count v` processings and its entries correspond to edges explored since); `seg`: a processed vertex with no entry has its explored
edges forming an initial segment in the order `r_v`. -/
structure Inv (s : St G) : Prop where
  cnt_le : ∀ v, s.procs.count v + s.q.count v ≤ dE G s.E v
  cnt_new : ∀ v, s.procs.count v = 0 → dE G s.E v ≤ s.q.count v
  seg : ∀ v, 0 < s.procs.count v → s.q.count v = 0 → ∀ i j : Fin (G.deg v), s(v, G.head v j) ∈ s.E →
    posOf G v (s.rot v) i < posOf G v (s.rot v) j → s(v, G.head v i) ∈ s.E

theorem inv_procStep (s : St G) (hs : Inv s) (v : V) (hv : v ∈ s.q) (r : Fin (G.deg v)) : Inv (procStep G s v r) := by
  have hvq : 0 < s.q.count v := List.count_pos_iff.2 hv
  have hvN := v_not_mem_newN hG s.E v r
  refine ⟨fun u => ?_, fun u => ?_, fun u hp hq i j hj hij => ?_⟩
  · rw [count_procs, count_q]
    by_cases hu : u = v
    · subst hu
      have := hs.cnt_le u
      rw [procStep_E, dE_self, if_pos rfl, if_pos rfl, if_neg hvN]
      omega
    · have := hs.cnt_le u
      rw [procStep_E, dE_other hG _ _ _ hu, if_neg hu, if_neg hu]
      omega
  · rw [count_procs, count_q]
    intro h0
    by_cases hu : u = v
    · subst hu; simp at h0
    · have := hs.cnt_new u (by rw [if_neg hu] at h0; omega)
      rw [procStep_E, dE_other hG _ _ _ hu, if_neg hu]
      omega
  · by_cases hu : u = v
    · subst hu
      simp only [procStep, Function.update_self] at hij
      have hmem : ∀ k : Fin (G.deg u), s(u, G.head u k) ∈ (procStep G s u r).E ↔
          (s(u, G.head u k) ∈ s.E ∨ G.head u k ∈ newN G s.E u r) := by
        intro k
        simp only [procStep, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (h | ⟨w', hw', he⟩)
          · exact Or.inl h
          · exact Or.inr (Sym2.congr_right.1 he ▸ hw')
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨_, h, rfl⟩
      rw [hmem] at hj ⊢
      simp only [procStep] at *
      by_cases hi : s(u, G.head u i) ∈ s.E
      · exact Or.inl hi
      · right
        refine Finset.mem_filter.2 ⟨mem_nbrs.2 ⟨i, rfl⟩, hi, i, ?_⟩
        rcases hj with hj | hj
        · exact ⟨j, rfl, hj, hij⟩
        · obtain ⟨-, -, i1, j1, h1, h2, h3⟩ := Finset.mem_filter.1 hj
          have : i1 = j := hG.simple.2 u h1
          subst this
          exact ⟨j1, rfl, h2, lt_trans hij h3⟩
    · have hq' := hq
      rw [count_q] at hq'
      have hq0 : s.q.count u = 0 := by rw [if_neg hu] at hq'; omega
      have huN : u ∉ newN G s.E v r := by
        intro h; rw [if_pos h, if_neg hu] at hq'; omega
      have hp0 : 0 < s.procs.count u := by rw [count_procs, if_neg hu] at hp; omega
      simp only [procStep, Function.update_of_ne hu] at hij hj ⊢
      have hj' := mem_E_of_ne s.E v r hu huN hj
      exact Finset.mem_union_left _ (hs.seg u hp0 hq0 i j hj' hij)

/-! ### Positions and the bijection `perm` -/

omit hG [DecidableEq V] in
theorem posOf_pos (v : V) (r i : Fin (G.deg v)) : 1 ≤ posOf G v r i := by unfold posOf; omega

omit hG [DecidableEq V] in
theorem posOf_le (v : V) (r i : Fin (G.deg v)) : posOf G v r i ≤ G.deg v := by
  have : (i.val + G.deg v - r.val - 1) % G.deg v < G.deg v := Nat.mod_lt _ (by have := i.2; omega)
  unfold posOf; omega

omit hG [DecidableEq V] in
theorem posOf_inj_i (v : V) (r : Fin (G.deg v)) {i i' : Fin (G.deg v)} (h : posOf G v r i = posOf G v r i') : i = i' := by
  unfold posOf at h
  have h1 : (i.val + G.deg v - r.val - 1) % G.deg v = (i'.val + G.deg v - r.val - 1) % G.deg v := by omega
  have hr := r.2
  have e1 : i.val + G.deg v - r.val - 1 = i.val + (G.deg v - r.val - 1) := by omega
  have e2 : i'.val + G.deg v - r.val - 1 = i'.val + (G.deg v - r.val - 1) := by omega
  rw [e1, e2] at h1
  have h2 : i.val ≡ i'.val [MOD G.deg v] := Nat.ModEq.add_right_cancel' _ h1
  apply Fin.ext
  have := Nat.mod_eq_of_lt i.2
  have := Nat.mod_eq_of_lt i'.2
  unfold Nat.ModEq at h2
  omega

omit hG [DecidableEq V] in
theorem posOf_inj_r (v : V) (i0 : Fin (G.deg v)) {r r' : Fin (G.deg v)} (h : posOf G v r i0 = posOf G v r' i0) : r = r' := by
  unfold posOf at h
  have h1 : (i0.val + G.deg v - r.val - 1) % G.deg v = (i0.val + G.deg v - r'.val - 1) % G.deg v := by omega
  have hr := r.2
  have hr' := r'.2
  have h2 : (i0.val + G.deg v - r.val - 1) + r.val = (i0.val + G.deg v - r'.val - 1) + r'.val := by omega
  have h3 : r.val ≡ r'.val [MOD G.deg v] := Nat.ModEq.add_left_cancel h1 (by rw [h2])
  apply Fin.ext
  have := Nat.mod_eq_of_lt r.2
  have := Nat.mod_eq_of_lt r'.2
  unfold Nat.ModEq at h3
  omega

/-- The position (minus one) of the out-edge `i0` as a function of the rotor. -/
def posRot (v : V) (i0 : Fin (G.deg v)) (r : Fin (G.deg v)) : Fin (G.deg v) := ⟨posOf G v r i0 - 1, by
  have := posOf_le v r i0; have := posOf_pos v r i0; omega⟩

omit hG [DecidableEq V] in
theorem posRot_injective (v : V) (i0 : Fin (G.deg v)) : Function.Injective (posRot v i0) := by
  intro r r' h
  have h1 := congrArg Fin.val h
  simp only [posRot] at h1
  have := posOf_pos v r i0
  have := posOf_pos v r' i0
  exact posOf_inj_r v i0 (by omega)

/-- The rotor as a function of the position `⌊deg(v) U⌋` of the explored edge `i0` (book: "the position `r_v(u)` is uniform, so we may sample
it as `⌊deg(v) U_i⌋ + 1`"). -/
noncomputable def rotEquiv (v : V) (i0 : Fin (G.deg v)) : Equiv.Perm (Fin (G.deg v)) :=
  (Equiv.ofBijective (posRot v i0) (Finite.injective_iff_bijective.1 (posRot_injective v i0))).symm

omit hG [DecidableEq V] in
theorem posOf_rotEquiv (v : V) (i0 j : Fin (G.deg v)) : posOf G v (rotEquiv v i0 j) i0 = j.val + 1 := by
  have h : posRot v i0 (rotEquiv v i0 j) = j :=
    Equiv.ofBijective_apply_symm_apply (posRot v i0) (Finite.injective_iff_bijective.1 (posRot_injective v i0)) j
  have h1 := congrArg Fin.val h
  simp only [posRot] at h1
  have := posOf_pos v (rotEquiv v i0 j) i0
  omega

/-! ### Counting at a processing -/

omit hG in
theorem length_filter_ne (q : List V) (v : V) : (q.filter (· ≠ v)).length + q.count v = q.length := by
  induction q with
  | nil => simp
  | cons x q ih =>
    by_cases h : x = v
    · subst h; simp at ih ⊢; omega
    · simp [h] at ih ⊢; omega

omit hG in
theorem length_procStep (s : St G) (v : V) (r : Fin (G.deg v)) :
    (procStep G s v r).q.length + s.q.count v = s.q.length + (newN G s.E v r).card := by
  have := length_filter_ne s.q v
  simp only [procStep, List.length_append, Finset.length_toList]
  omega

theorem count_procs_le (s : St G) (hs : Inv s) (v : V) : s.procs.count v + s.q.count v ≤ 3 :=
  (hs.cnt_le v).trans ((dE_le_card _ v).trans ((card_nbrs_le v).trans (hG.deg3 v)))

theorem newN_card_le (s : St G) (v : V) (r : Fin (G.deg v)) : (newN G s.E v r).card + dE G s.E v ≤ 3 :=
  (card_newN_add_dE s.E v r).trans ((card_nbrs_le v).trans (hG.deg3 v))

/-- A later processing does not increase the queue length ("at most one entry is added, at least one is removed"). -/
theorem length_procStep_old (s : St G) (hs : Inv s) (v : V) (hv : v ∈ s.q) (hp : 0 < s.procs.count v) (r : Fin (G.deg v)) :
    (procStep G s v r).q.length ≤ s.q.length := by
  have h1 := length_procStep s v r
  have h2 := newN_card_le hG s v r
  have h3 := hs.cnt_le v
  have h4 : 0 < s.q.count v := List.count_pos_iff.2 hv
  omega

omit hG in
/-- A first processing with `k` entries adds at most `3 - k` entries. -/
theorem length_procStep_new (s : St G) (hs : Inv s) (v : V) (_hv : v ∈ s.q) (hp : s.procs.count v = 0) (r : Fin (G.deg v)) :
    (procStep G s v r).q.length + s.q.count v = s.q.length + (newN G s.E v r).card ∧ s.q.count v = dE G s.E v := by
  refine ⟨length_procStep s v r, ?_⟩
  have := hs.cnt_le v
  have := hs.cnt_new v hp
  omega

/-- The case `k = 1`: if `{v, u}` is the only explored edge at `v`, and its position is `j + 1`, then `j` edges at most are newly explored. -/
theorem card_newN_le (s : St G) (v : V) (r : Fin (G.deg v)) (i0 : Fin (G.deg v)) (hd : dE G s.E v = 1)
    (h0 : s(v, G.head v i0) ∈ s.E) (j : ℕ) (hr : posOf G v r i0 = j + 1) : (newN G s.E v r).card ≤ j := by
  have hone : ∀ j', s(v, G.head v j') ∈ s.E → j' = i0 := by
    intro j' hj'
    have hc : ((nbrs G v).filter fun w => s(v, w) ∈ s.E).card ≤ 1 := hd.le
    have := Finset.card_le_one.1 hc (G.head v j') (Finset.mem_filter.2 ⟨mem_nbrs.2 ⟨j', rfl⟩, hj'⟩)
      (G.head v i0) (Finset.mem_filter.2 ⟨mem_nbrs.2 ⟨i0, rfl⟩, h0⟩)
    exact hG.simple.2 v this
  have hsub : newN G s.E v r ⊆ ((Finset.univ : Finset (Fin (G.deg v))).filter fun i => posOf G v r i < j + 1).image (G.head v) := by
    intro w hw
    obtain ⟨-, -, i, j', h1, h2, h3⟩ := Finset.mem_filter.1 hw
    have := hone j' h2
    subst this
    exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, h1⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have : ((Finset.univ : Finset (Fin (G.deg v))).filter fun i => posOf G v r i < j + 1).card ≤ (Finset.Icc 1 j).card := by
    refine Finset.card_le_card_of_injOn (posOf G v r) (fun i hi => ?_) (fun i _ i' _ h => posOf_inj_i v r h)
    have := (Finset.mem_filter.1 hi).2
    have := posOf_pos v r i
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  simpa using this

/-! ### Later processings, the settled states -/

/-- The state is settled: the vertex at the head of the queue has not been processed. -/
def Settled (s : St G) : Prop := ∀ v, s.q.head? = some v → s.procs.count v = 0

/-- FILL (not printed; the book uses "each vertex is processed finitely often", lines 1945-1946): later processings (a processed
vertex at the head of the queue), a bounded number of times. -/
noncomputable def settleF : ℕ → St G → St G
  | 0, s => s
  | n + 1, s =>
    match s.q with
    | [] => s
    | v :: _ => if 0 < s.procs.count v then settleF n (procStep G s v (s.rot v)) else s

/-- The potential: it decreases at every later processing. -/
def psi (s : St G) : ℕ := 3 * s.procs.toFinset.card - s.procs.card

/-- Monotonicity of the exploration: explored edges, processed vertices and their rotors are kept. -/
structure Mono (s s' : St G) : Prop where
  E : s.E ⊆ s'.E
  procs : ∀ x, x ∈ s.procs → x ∈ s'.procs
  rot : ∀ x ∈ s.procs, s'.rot x = s.rot x

omit hG [DecidableEq V] in
theorem Mono.refl (s : St G) : Mono s s := ⟨subset_rfl, fun _ h => h, fun _ _ => rfl⟩

omit hG [DecidableEq V] in
theorem Mono.trans {s s' s'' : St G} (h : Mono s s') (h' : Mono s' s'') : Mono s s'' :=
  ⟨h.E.trans h'.E, fun x hx => h'.procs x (h.procs x hx), fun x hx => by rw [h'.rot x (h.procs x hx), h.rot x hx]⟩

omit hG in
theorem mono_procStep (s : St G) (v : V) (r : Fin (G.deg v)) (hr : v ∈ s.procs → r = s.rot v) : Mono s (procStep G s v r) := by
  refine ⟨Finset.subset_union_left, fun x hx => Multiset.mem_cons_of_mem hx, fun x hx => ?_⟩
  by_cases hxv : x = v
  · subst hxv; simp [procStep, hr hx]
  · simp [procStep, Function.update_of_ne hxv]

theorem count_le_three (s : St G) (hs : Inv s) (u : V) : s.procs.count u ≤ 3 :=
  le_trans (Nat.le_add_right _ _) (count_procs_le hG s hs u)

theorem psi_step (s : St G) (hs : Inv s) (v : V) (hv : v ∈ s.q) (hp : 0 < s.procs.count v) :
    psi (procStep G s v (s.rot v)) < psi s := by
  have hvT : v ∈ s.procs.toFinset := Multiset.mem_toFinset.2 (Multiset.count_pos.1 hp)
  have hq : 0 < s.q.count v := List.count_pos_iff.2 hv
  have h2 := count_procs_le hG s hs v
  have hlt : s.procs.card < 3 * s.procs.toFinset.card := by
    rw [← Multiset.toFinset_sum_count_eq]
    calc ∑ u ∈ s.procs.toFinset, s.procs.count u < ∑ u ∈ s.procs.toFinset, 3 :=
          Finset.sum_lt_sum (fun u _ => count_le_three hG s hs u) ⟨v, hvT, by omega⟩
      _ = 3 * s.procs.toFinset.card := by simp [mul_comm]
  have e1 : (procStep G s v (s.rot v)).procs.toFinset = s.procs.toFinset := by
    simp [procStep, Multiset.toFinset_cons, Finset.insert_eq_of_mem hvT]
  have e2 : (procStep G s v (s.rot v)).procs.card = s.procs.card + 1 := by simp [procStep]
  unfold psi
  rw [e1, e2]
  omega

theorem inv_settleF : ∀ (n : ℕ) (s : St G), Inv s → Inv (settleF n s) := by
  intro n
  induction n with
  | zero => intro s hs; exact hs
  | succ n ih =>
    intro s hs
    rcases hq : s.q with _ | ⟨v, l⟩
    · simp [settleF, hq]; exact hs
    · simp only [settleF, hq]
      split_ifs with hp
      · exact ih _ (inv_procStep hG s hs v (by rw [hq]; simp) _)
      · exact hs

omit hG in
theorem mono_settleF : ∀ (n : ℕ) (s : St G), Mono s (settleF n s) := by
  intro n
  induction n with
  | zero => intro s; exact Mono.refl s
  | succ n ih =>
    intro s
    rcases hq : s.q with _ | ⟨v, l⟩
    · simp [settleF, hq]; exact Mono.refl s
    · simp only [settleF, hq]
      split_ifs with hp
      · exact (mono_procStep s v _ (fun _ => rfl)).trans (ih _)
      · exact Mono.refl s

theorem length_settleF : ∀ (n : ℕ) (s : St G), Inv s → (settleF n s).q.length ≤ s.q.length := by
  intro n
  induction n with
  | zero => intro s _; exact le_rfl
  | succ n ih =>
    intro s hs
    rcases hq : s.q with _ | ⟨v, l⟩
    · simp [settleF, hq]
    · simp only [settleF, hq]
      split_ifs with hp
      · have hv : v ∈ s.q := by rw [hq]; simp
        rw [← hq]
        exact (ih _ (inv_procStep hG s hs v hv _)).trans (length_procStep_old hG s hs v hv hp _)
      · rw [← hq]

theorem settled_settleF : ∀ (n : ℕ) (s : St G), Inv s → psi s ≤ n → Settled (settleF n s) := by
  intro n
  induction n with
  | zero =>
    intro s hs h v hv
    change s.q.head? = some v at hv
    by_contra hne
    have hv' : v ∈ s.q := by
      rcases hq : s.q with _ | ⟨x, l⟩
      · rw [hq] at hv; simp at hv
      · rw [hq] at hv; simp at hv; subst hv; simp
    have := psi_step hG s hs v hv' (Nat.pos_of_ne_zero hne)
    omega
  | succ n ih =>
    intro s hs h
    rcases hq : s.q with _ | ⟨v, l⟩
    · intro w hw; simp [settleF, hq] at hw
    · simp only [settleF, hq]
      split_ifs with hp
      · have hv : v ∈ s.q := by rw [hq]; simp
        have := psi_step hG s hs v hv hp
        exact ih _ (inv_procStep hG s hs v hv _) (by omega)
      · intro w hw
        rw [hq] at hw
        simp only [List.head?_cons, Option.some.injEq] at hw
        subst hw
        simpa using hp

/-! ### The initial state and the reveal system -/

/-- The initial state: the fixed edge `{a, b}` is explored and both endpoints are queued (book line 1917). -/
noncomputable def init (hG : Ok G) (a b : V) : St G := ⟨{s(a, b)}, [a, b], 0, fun v => ⟨0, hG.deg1 v⟩⟩

theorem dE_init (a b : V) (hab : G.Adj a b) (v : V) : dE G {s(a, b)} v = [a, b].count v := by
  have hne : a ≠ b := by
    obtain ⟨i, hi⟩ := hab
    exact fun h => hG.simple.1 a i (hi.trans h.symm)
  have hba : G.Adj b a := (hG.symm a b).1 hab
  unfold dE
  by_cases hva : v = a
  · subst hva
    have : (nbrs G v).filter (fun w => s(v, w) ∈ ({s(v, b)} : Finset (Sym2 V))) = {b} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton, Sym2.congr_right]
      exact ⟨fun h => h.2, fun h => ⟨mem_nbrs.2 (h ▸ hab), h⟩⟩
    rw [this]
    simp [hne]
  · by_cases hvb : v = b
    · subst hvb
      have : (nbrs G v).filter (fun w => s(v, w) ∈ ({s(a, v)} : Finset (Sym2 V))) = {a} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨-, h | h⟩
          · exact absurd h.1 hne.symm
          · exact h.2
        · rintro rfl
          refine ⟨mem_nbrs.2 hba, ?_⟩
          simp
      rw [this]
      simp [hne]
    · have : (nbrs G v).filter (fun w => s(v, w) ∈ ({s(a, b)} : Finset (Sym2 V))) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_singleton, Sym2.eq_iff, Finset.notMem_empty, iff_false, not_and]
        rintro - (h | h)
        · exact hva h.1
        · exact hvb h.1
      rw [this]
      simp [Ne.symm hva, Ne.symm hvb]

theorem inv_init (a b : V) (hab : G.Adj a b) : Inv (init hG a b) := by
  refine ⟨fun v => ?_, fun v _ => ?_, fun v hp => ?_⟩
  · simp [init, dE_init hG a b hab]
  · simp [init, dE_init hG a b hab]
  · simp [init] at hp

theorem settled_init (a b : V) : Settled (init hG a b) := by
  intro v _
  simp [init]

/-- The vertex processed next for the first time (the head of the queue; `a` when the queue is empty). -/
def nxtV (a : V) (s : St G) : V := s.q.headD a

/-- An explored out-edge at `v`, if there is one. -/
noncomputable def i0 (hG : Ok G) (s : St G) (v : V) : Fin (G.deg v) :=
  if h : ∃ i, s(v, G.head v i) ∈ s.E then h.choose else ⟨0, hG.deg1 v⟩

/-- One first processing, with the rotor `r` at the head `v` of the queue, followed by the later processings until the head of the
queue has not been processed (or the queue is empty). -/
noncomputable def updSt (a : V) (s : St G) (r : Fin (G.deg (nxtV a s))) : St G :=
  if s.q = [] then s else settleF (psi (procStep G s (nxtV a s) r)) (procStep G s (nxtV a s) r)

omit hG [DecidableEq V] in
theorem nxtV_mem (a : V) (s : St G) (hq : s.q ≠ []) : nxtV a s ∈ s.q := by
  obtain ⟨x, l, h⟩ := List.exists_cons_of_ne_nil hq
  simp [nxtV, h]

omit hG in
theorem settled_nxt (a : V) (s : St G) (hs : Settled s) (hq : s.q ≠ []) : s.procs.count (nxtV a s) = 0 := by
  obtain ⟨x, l, h⟩ := List.exists_cons_of_ne_nil hq
  have : nxtV a s = x := by simp [nxtV, h]
  rw [this]
  exact hs x (by simp [h])

omit hG in
theorem updSt_of_ne (a : V) (s : St G) (r : Fin (G.deg (nxtV a s))) (hq : s.q ≠ []) :
    updSt a s r = settleF (psi (procStep G s (nxtV a s) r)) (procStep G s (nxtV a s) r) := if_neg hq

omit hG in
theorem updSt_of_eq (a : V) (s : St G) (r : Fin (G.deg (nxtV a s))) (hq : s.q = []) : updSt a s r = s := if_pos hq

theorem inv_updSt (a : V) (s : St G) (hs : Inv s) (r : Fin (G.deg (nxtV a s))) : Inv (updSt a s r) := by
  by_cases hq : s.q = []
  · rw [updSt_of_eq a s r hq]; exact hs
  · rw [updSt_of_ne a s r hq]
    exact inv_settleF hG _ _ (inv_procStep hG s hs _ (nxtV_mem a s hq) r)

theorem settled_updSt (a : V) (s : St G) (hs : Inv s) (hset : Settled s) (r : Fin (G.deg (nxtV a s))) : Settled (updSt a s r) := by
  by_cases hq : s.q = []
  · rw [updSt_of_eq a s r hq]; exact hset
  · rw [updSt_of_ne a s r hq]
    exact settled_settleF hG _ _ (inv_procStep hG s hs _ (nxtV_mem a s hq) r) le_rfl

omit hG in
theorem mono_updSt (a : V) (s : St G) (hset : Settled s) (r : Fin (G.deg (nxtV a s))) : Mono s (updSt a s r) := by
  by_cases hq : s.q = []
  · rw [updSt_of_eq a s r hq]; exact Mono.refl s
  · rw [updSt_of_ne a s r hq]
    refine (mono_procStep s _ r fun hv => ?_).trans (mono_settleF _ _)
    have := settled_nxt a s hset hq
    exact absurd (Multiset.count_pos.2 hv) (by omega)

/-- The book's change of the queue length at a first processing: at most `⌊deg(v) U⌋ - 1` (case `k = 1`, where the position of the explored
edge is `⌊deg(v) U⌋ + 1`), and at most `-1` when `k ≥ 2` entries are removed (`deg(v) - k` edges at most are newly explored and `deg(v) ≤ 3`);
the later processings do not increase the queue length. -/
theorem length_updSt (a : V) (s : St G) (hs : Inv s) (hset : Settled s) (hpos : 0 < s.q.length) (j : Fin (G.deg (nxtV a s))) :
    (updSt a s (rotEquiv (nxtV a s) (i0 hG s (nxtV a s)) j)).q.length + 1 ≤ s.q.length + j.val := by
  have hq : s.q ≠ [] := List.length_pos_iff.1 hpos
  have hvq : nxtV a s ∈ s.q := nxtV_mem a s hq
  have hp := settled_nxt a s hset hq
  rw [updSt_of_ne a s _ hq]
  have h1 := length_settleF hG (psi (procStep G s (nxtV a s) (rotEquiv (nxtV a s) (i0 hG s (nxtV a s)) j))) _
    (inv_procStep hG s hs _ hvq (rotEquiv (nxtV a s) (i0 hG s (nxtV a s)) j))
  obtain ⟨h2, h3⟩ := length_procStep_new s hs _ hvq hp (rotEquiv (nxtV a s) (i0 hG s (nxtV a s)) j)
  have h4 := newN_card_le hG s (nxtV a s) (rotEquiv (nxtV a s) (i0 hG s (nxtV a s)) j)
  have h5 : 0 < s.q.count (nxtV a s) := List.count_pos_iff.2 hvq
  by_cases hk : dE G s.E (nxtV a s) = 1
  · have hex : ∃ i, s(nxtV a s, G.head (nxtV a s) i) ∈ s.E := by
      have : 0 < ((nbrs G (nxtV a s)).filter fun w => s(nxtV a s, w) ∈ s.E).card := by
        have := hk; unfold dE at this; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.1 this
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
      obtain ⟨i, hi⟩ := mem_nbrs.1 hw1
      exact ⟨i, hi ▸ hw2⟩
    have h0 : s(nxtV a s, G.head (nxtV a s) (i0 hG s (nxtV a s))) ∈ s.E := by
      unfold i0
      rw [dif_pos hex]
      exact hex.choose_spec
    have := card_newN_le hG s (nxtV a s) _ (i0 hG s (nxtV a s)) hk h0 j.val (posOf_rotEquiv (nxtV a s) _ j)
    omega
  · omega

omit hG in
theorem mem_procs_settleF : ∀ (n : ℕ) (s : St G) (x : V), x ∈ (settleF n s).procs → x ∈ s.procs := by
  intro n
  induction n with
  | zero => intro s x h; exact h
  | succ n ih =>
    intro s x h
    rcases hq : s.q with _ | ⟨v, l⟩
    · simpa [settleF, hq] using h
    · simp only [settleF, hq] at h
      split_ifs at h with hp
      · have := ih _ x h
        simp only [procStep, Multiset.mem_cons] at this
        rcases this with rfl | h'
        · exact Multiset.count_pos.1 hp
        · exact h'
      · exact h

omit hG in
theorem rot_updSt (a : V) (s : St G) (hq : s.q ≠ []) (r : Fin (G.deg (nxtV a s))) :
    (updSt a s r).rot (nxtV a s) = r := by
  rw [updSt_of_ne a s r hq]
  have h1 : (procStep G s (nxtV a s) r).rot (nxtV a s) = r := by simp [procStep]
  have hmem : nxtV a s ∈ (procStep G s (nxtV a s) r).procs := Multiset.mem_cons_self _ _
  exact (mono_settleF (psi (procStep G s (nxtV a s) r)) (procStep G s (nxtV a s) r)).rot _ hmem |>.trans h1

omit hG in
theorem mem_procs_updSt (a : V) (s : St G) (r : Fin (G.deg (nxtV a s))) (x : V) (hx : x ∈ (updSt a s r).procs) :
    x ∈ s.procs ∨ x = nxtV a s := by
  by_cases hq : s.q = []
  · rw [updSt_of_eq a s r hq] at hx; exact Or.inl hx
  · rw [updSt_of_ne a s r hq] at hx
    have := mem_procs_settleF _ _ x hx
    simp only [procStep, Multiset.mem_cons] at this
    rcases this with h | h
    · exact Or.inr h
    · exact Or.inl h

/-- The vertices whose rotors have been examined (the empty queue is marked by the vertex `a`, so that `nxt s` is always in `rev`). -/
noncomputable def revF (a : V) (s : St G) : Finset V := s.procs.toFinset ∪ (if s.q = [] then {a} else ∅)

omit hG in
theorem revF_sub (a : V) (s : St G) (hset : Settled s) (r : Fin (G.deg (nxtV a s))) : revF a s ⊆ revF a (updSt a s r) := by
  by_cases hq : s.q = []
  · rw [updSt_of_eq a s r hq]
  · intro x hx
    unfold revF at hx ⊢
    rw [if_neg hq] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mono_updSt a s hset r).procs x (Multiset.mem_toFinset.1 hx)))
    · simp at hx

omit hG in
theorem revF_mem (a : V) (s : St G) (r : Fin (G.deg (nxtV a s))) : nxtV a s ∈ revF a (updSt a s r) := by
  by_cases hq : s.q = []
  · rw [updSt_of_eq a s r hq]
    have : nxtV a s = a := by simp [nxtV, hq]
    unfold revF
    rw [if_pos hq, this]
    simp
  · unfold revF
    refine Finset.mem_union_left _ (Multiset.mem_toFinset.2 ?_)
    rw [updSt_of_ne a s r hq]
    exact (mono_settleF _ _).procs _ (Multiset.mem_cons_self _ _)

omit hG in
theorem revF_new (a : V) (s : St G) (hset : Settled s) (hq : s.q ≠ []) : nxtV a s ∉ revF a s := by
  unfold revF
  rw [if_neg hq]
  have := settled_nxt a s hset hq
  simp only [Finset.union_empty, Multiset.mem_toFinset]
  intro h
  have := Multiset.count_pos.2 h
  omega

/-- **The exploration as a reveal system** (`Rotor/AdaptiveSampling.lean`): the states are the settled states of the exploration (the
fixed edge `{a, b}` explored first), `nxt` is the vertex at the head of the queue, `upd` is one first processing followed by the later
processings, `perm` gives the rotor from the position `⌊deg(v) U⌋` of the single explored edge (`k = 1`), and `pos` is the queue length. -/
noncomputable def system (hG : Ok G) (a : V) : Digraph.RevealSystem G {s : St G // Inv s ∧ Settled s} where
  nxt s := nxtV a s.1
  upd s r := ⟨updSt a s.1 r, inv_updSt hG a s.1 s.2.1 r, settled_updSt hG a s.1 s.2.1 s.2.2 r⟩
  perm s := rotEquiv (nxtV a s.1) (i0 hG s.1 (nxtV a s.1))
  pos s := (s.1.q.length : ℤ)
  hdeg := hG.deg1
  hdeg3 := hG.deg3
  hchg := by
    intro s hs j
    have := length_updSt hG a s.1 s.2.1 s.2.2 (by exact_mod_cast hs) j
    show ((updSt a s.1 (rotEquiv (nxtV a s.1) (i0 hG s.1 (nxtV a s.1)) j)).q.length : ℤ) ≤ (s.1.q.length : ℤ) + (j.val : ℤ) - 1
    omega
  rev s := revF a s.1
  hnew := fun s hs => revF_new a s.1 s.2.2 (List.length_pos_iff.1 (by exact_mod_cast hs))
  hsub := fun s r => revF_sub a s.1 s.2.2 r
  hmem := fun s r => revF_mem a s.1 r

/-- The initial state as a state of the reveal system; its queue has length `2` (book: "queue its two endpoints"; "a random walk on `ℤ`
started at `2`"). -/
noncomputable def initS (hG : Ok G) (a b : V) (hab : G.Adj a b) : {s : St G // Inv s ∧ Settled s} :=
  ⟨init hG a b, inv_init hG a b hab, settled_init hG a b⟩

/-- The exploration only grows: explored edges and the rotors of the processed vertices are kept along `st`. -/
theorem mono_st (a : V) (θ : ℕ ⊕ V → ℝ) : ∀ (j i : ℕ) (s : {s : St G // Inv s ∧ Settled s}),
    Mono s.1 ((system hG a).st j i s θ).1 := by
  intro j
  induction j with
  | zero => intro i s; exact Mono.refl _
  | succ j ih =>
    intro i s
    show Mono s.1 ((system hG a).st j (i + 1) ((system hG a).upd s ((system hG a).xval i s θ)) θ).1
    exact (mono_updSt a s.1 s.2.2 ((system hG a).xval i s θ)).trans (ih (i + 1) ((system hG a).upd s ((system hG a).xval i s θ)))

omit hG in
/-- **Step 2, first half** (book lines 1950-1954): when the queue is empty, every vertex with an explored edge `{v, u}` has been processed
and the explored edges at `v` contain every `{v, w}` with `r_v(w) < r_v(u)`, where `r_v` is the order of the rotor `rot v` recorded in the
state: the explored edges at `v` form an initial segment in the order of `r_v`. -/
theorem final_seg (s : St G) (hs : Inv s) (hq : s.q = []) (v : V) (j : Fin (G.deg v)) (hj : s(v, G.head v j) ∈ s.E) :
    0 < s.procs.count v ∧ ∀ i : Fin (G.deg v), posOf G v (s.rot v) i < posOf G v (s.rot v) j → s(v, G.head v i) ∈ s.E := by
  have hp : 0 < s.procs.count v := by
    by_contra h
    have h0 := hs.cnt_new v (by omega)
    rw [hq] at h0
    have : 0 < dE G s.E v := Finset.card_pos.2 ⟨G.head v j, Finset.mem_filter.2 ⟨mem_nbrs.2 ⟨j, rfl⟩, hj⟩⟩
    simp at h0
    omega
  exact ⟨hp, fun i hij => hs.seg v hp (by rw [hq]; simp) i j hj hij⟩

end Expl
end Digraph
end LaplacianGrowth
