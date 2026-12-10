import LaplacianGrowth.Graph.ExercisesEulerianWalk

/-!
# A strongly connected finite digraph with `indeg = deg` has an Eulerian tour

The second half of the solution of `x.eulerian-tour` (`chapter-solutions.tex` at `65beea4`, lines 4127-4142).

* Lines 4128-4133 (`exists_closed_walk`): in a set `A` of edges with as many edges of `A` out of each vertex as into it,
  following unused edges of `A` from a vertex until none remains gives a closed walk that uses no edge twice.
* Lines 4135-4142 (`exists_longer`, `exists_closed_walk_all`, `exists_tour`): while an edge is unused, some unused edge
  leaves a vertex of the closed walk; the unused edges still have the degree balance, so a second closed walk through
  that vertex exists in them, and it is inserted into the first one. After finitely many repetitions every edge is used.
-/

namespace LaplacianGrowth.Digraph.ExercisesEulerian

variable {V : Type*}

/-- A list of edges of `A` without repeated entries has at most `#A` entries. -/
theorem length_le_card_of_nodup [DecidableEq V] {G : Digraph V} {A : Finset (Edge G)} {c : List (Edge G)}
    (hc : c.Nodup) (hcA : ∀ e ∈ c, e ∈ A) : c.length ≤ A.card := by
  rw [← List.toFinset_card_of_nodup hc]
  exact Finset.card_le_card fun e he => hcA e (List.mem_toFinset.1 he)

/-- `chapter-solutions.tex` lines 4129-4132: whenever the walk is at a vertex `b` other than its initial vertex `a`, it
has used one more edge into `b` than out of `b`; since `A` has as many edges out of `b` as into `b`, an edge of `A` out
of `b` is still unused. -/
theorem exists_unused_edge [DecidableEq V] {G : Digraph V} {A : Finset (Edge G)}
    (hA : ∀ v, (A.filter fun e => e.1 = v).card = (A.filter fun e => G.head e.1 e.2 = v).card)
    {a b : V} {c : List (Edge G)} (hc : c.Nodup) (hcA : ∀ e ∈ c, e ∈ A) (hw : IsWalk G a c b) (hab : a ≠ b) :
    ∃ e ∈ A, e ∉ c ∧ e.1 = b := by
  have hcount := hw.count_fst_add b
  rw [if_pos (rfl : b = b), if_neg hab] at hcount
  have h1 : (c.map fun e => e.1).count b = (c.toFinset.filter fun e => e.1 = b).card :=
    count_map_eq_card _ b hc
  have h2 : (c.map fun e => G.head e.1 e.2).count b = (c.toFinset.filter fun e => G.head e.1 e.2 = b).card :=
    count_map_eq_card _ b hc
  have hsub : c.toFinset ⊆ A := fun e he => hcA e (List.mem_toFinset.1 he)
  have hle : (c.toFinset.filter fun e => G.head e.1 e.2 = b).card ≤ (A.filter fun e => G.head e.1 e.2 = b).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have hlt : (c.toFinset.filter fun e => e.1 = b).card < (A.filter fun e => e.1 = b).card := by
    have hAb := hA b
    omega
  obtain ⟨e, heA, hec⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_filter] at heA
  exact ⟨e, heA.1, fun h => hec (Finset.mem_filter.2 ⟨List.mem_toFinset.2 h, heA.2⟩), heA.2⟩

/-- `chapter-solutions.tex` lines 4128-4132: a walk in `A` that uses no edge twice and is not back at its initial vertex
can be continued by an unused edge of `A`. -/
theorem exists_extend [DecidableEq V] {G : Digraph V} {A : Finset (Edge G)}
    (hA : ∀ v, (A.filter fun e => e.1 = v).card = (A.filter fun e => G.head e.1 e.2 = v).card)
    {a b : V} {c : List (Edge G)} (hc : c.Nodup) (hcA : ∀ e ∈ c, e ∈ A) (hw : IsWalk G a c b) (hab : a ≠ b) :
    ∃ e : Edge G, (c ++ [e]).Nodup ∧ (∀ e' ∈ c ++ [e], e' ∈ A) ∧ IsWalk G a (c ++ [e]) (G.head e.1 e.2) := by
  obtain ⟨e, heA, hec, heb⟩ := exists_unused_edge hA hc hcA hw hab
  have hnd : (c ++ [e]).Nodup := by
    rw [List.nodup_append_comm, List.singleton_append]
    exact List.nodup_cons.2 ⟨hec, hc⟩
  refine ⟨e, hnd, ?_, isWalk_append.2 ⟨b, hw, isWalk_singleton.2 ⟨heb, rfl⟩⟩⟩
  intro e' he'
  rcases List.mem_append.1 he' with h | h
  · exact hcA e' h
  · rw [List.mem_singleton.1 h]
    exact heA

/-- `chapter-solutions.tex` lines 4128-4133: following unused edges of `A` from `a` until no such edge remains, the walk
ends at its initial vertex. Here `n` bounds the number of edges of `A` that the walk `c` has not used.

FILL (the solution does not say why the walk stops): each step uses a new edge of the finite set `A`
(`length_le_card_of_nodup`), so the walk stops after at most `#A` steps; induction on the number of unused edges. -/
theorem exists_closed_of_walk [DecidableEq V] {G : Digraph V} {A : Finset (Edge G)}
    (hA : ∀ v, (A.filter fun e => e.1 = v).card = (A.filter fun e => G.head e.1 e.2 = v).card) (a : V) :
    ∀ (n : ℕ) (c : List (Edge G)) (b : V), c.Nodup → (∀ e ∈ c, e ∈ A) → IsWalk G a c b → A.card ≤ c.length + n →
      ∃ c' : List (Edge G), c.length ≤ c'.length ∧ c'.Nodup ∧ (∀ e ∈ c', e ∈ A) ∧ IsWalk G a c' a := by
  intro n
  induction n with
  | zero =>
    intro c b hc hcA hw hn
    by_cases hab : a = b
    · subst hab
      exact ⟨c, le_rfl, hc, hcA, hw⟩
    · obtain ⟨e, hnd, hmem, -⟩ := exists_extend hA hc hcA hw hab
      have hlen := length_le_card_of_nodup hnd hmem
      rw [List.length_append, List.length_singleton] at hlen
      omega
  | succ n ih =>
    intro c b hc hcA hw hn
    by_cases hab : a = b
    · subst hab
      exact ⟨c, le_rfl, hc, hcA, hw⟩
    · obtain ⟨e, hnd, hmem, hw'⟩ := exists_extend hA hc hcA hw hab
      have hn' : A.card ≤ (c ++ [e]).length + n := by
        rw [List.length_append, List.length_singleton]
        omega
      obtain ⟨c', hlen, h'⟩ := ih (c ++ [e]) _ hnd hmem hw' hn'
      rw [List.length_append, List.length_singleton] at hlen
      exact ⟨c', by omega, h'⟩

/-- `chapter-solutions.tex` lines 4128-4133: if `A` has as many edges out of each vertex as into it and `g ∈ A`, then
starting with `g` and following unused edges of `A` gives a nonempty closed walk through the first vertex of `g` that
uses edges of `A` only and no edge twice. -/
theorem exists_closed_walk [DecidableEq V] {G : Digraph V} {A : Finset (Edge G)}
    (hA : ∀ v, (A.filter fun e => e.1 = v).card = (A.filter fun e => G.head e.1 e.2 = v).card)
    (g : Edge G) (hg : g ∈ A) :
    ∃ c : List (Edge G), c ≠ [] ∧ c.Nodup ∧ (∀ e ∈ c, e ∈ A) ∧ IsWalk G g.1 c g.1 := by
  have hmem : ∀ e ∈ [g], e ∈ A := by
    intro e he
    rw [List.mem_singleton.1 he]
    exact hg
  obtain ⟨c, hlen, hc⟩ := exists_closed_of_walk hA g.1 A.card [g] (G.head g.1 g.2) (List.nodup_singleton g) hmem
    (isWalk_singleton.2 ⟨rfl, rfl⟩) (Nat.le_add_left _ _)
  rw [List.length_singleton] at hlen
  exact ⟨c, List.ne_nil_of_length_pos (by omega), hc⟩

/-- Among the edges with `f e = v`, those not in `l` and those in `l` (a list without repeated entries). -/
theorem card_filter_notMem_add [DecidableEq V] [Fintype V] {G : Digraph V} {l : List (Edge G)} (hl : l.Nodup)
    (f : Edge G → V) (v : V) :
    ((Finset.univ.filter fun e : Edge G => e ∉ l).filter fun e => f e = v).card + (l.map f).count v
      = (Finset.univ.filter fun e : Edge G => f e = v).card := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun e : Edge G => f e = v)
    (fun e : Edge G => e ∈ l)
  have e1 : ((Finset.univ.filter fun e : Edge G => f e = v).filter fun e => e ∈ l)
      = l.toFinset.filter fun e => f e = v := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact and_comm
  have e2 : ((Finset.univ.filter fun e : Edge G => f e = v).filter fun e => e ∉ l)
      = (Finset.univ.filter fun e : Edge G => e ∉ l).filter fun e => f e = v := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [e1, e2] at h
  rw [count_map_eq_card f v hl]
  omega

/-- `chapter-solutions.tex` lines 4139-4140: removing the edges of a closed walk preserves equality of in-degree and
out-degree at every vertex. -/
theorem balanced_filter_notMem [DecidableEq V] [Fintype V] {G : Digraph V} (hbal : ∀ v, G.indeg v = G.deg v) {a : V}
    {l : List (Edge G)} (hl : l.Nodup) (hw : IsWalk G a l a) (v : V) :
    ((Finset.univ.filter fun e : Edge G => e ∉ l).filter fun e => e.1 = v).card
      = ((Finset.univ.filter fun e : Edge G => e ∉ l).filter fun e => G.head e.1 e.2 = v).card := by
  have h1 := card_filter_notMem_add hl (fun e => e.1) v
  have h2 := card_filter_notMem_add hl (fun e => G.head e.1 e.2) v
  have h3 := Nat.add_right_cancel (hw.count_fst_add v)
  have h4 := card_filter_fst G v
  have h5 := card_filter_head G v
  have h6 := hbal v
  omega

/-- `chapter-solutions.tex` lines 4135-4138: if an edge `f` is not in the closed walk `l`, follow a directed path from a
vertex of the closed walk to the first vertex of `f`, and then `f`; the first edge of this walk that is not in `l`
leaves a vertex of the closed walk. -/
theorem exists_unused_leaving {G : Digraph V} (hsc : G.IsStronglyConnected) {a : V} {l : List (Edge G)}
    (hw : IsWalk G a l a) (hne : l ≠ []) {f : Edge G} (hf : f ∉ l) :
    ∃ g : Edge G, g ∉ l ∧ ∃ e ∈ l, e.1 = g.1 := by
  have key : ∀ y, Relation.ReflTransGen G.Adj a y →
      (∃ e ∈ l, e.1 = y) ∨ ∃ g : Edge G, g ∉ l ∧ ∃ e ∈ l, e.1 = g.1 := by
    intro y hy
    induction hy with
    | refl => exact Or.inl (hw.exists_fst_eq hne)
    | @tail y z _ hyz ih =>
      rcases ih with ⟨e, he, hey⟩ | h
      · obtain ⟨i, hi⟩ := hyz
        by_cases hm : (⟨y, i⟩ : Edge G) ∈ l
        · obtain ⟨e', he', h'⟩ := hw.exists_fst_eq_head hm
          exact Or.inl ⟨e', he', h'.trans hi⟩
        · exact Or.inr ⟨⟨y, i⟩, hm, e, he, hey⟩
      · exact Or.inr h
  rcases key f.1 (hsc a f.1) with ⟨e, he, hef⟩ | h
  · exact ⟨f, hf, e, he, hef⟩
  · exact h

/-- `chapter-solutions.tex` line 4141: a closed walk `c` through the first vertex of an edge `e` of the closed walk `l`
is inserted into `l` there. -/
theorem exists_insert {G : Digraph V} {a : V} {l c : List (Edge G)} (hw : IsWalk G a l a) {e : Edge G} (he : e ∈ l)
    (hc : IsWalk G e.1 c e.1) : ∃ l' : List (Edge G), l'.Perm (c ++ l) ∧ IsWalk G a l' a := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem he
  obtain ⟨x, h1, h2⟩ := isWalk_append.1 hw
  have hx : e.1 = x := (isWalk_cons.1 h2).1
  rw [hx] at hc
  have hp : (s ++ c ++ e :: t).Perm (c ++ (s ++ e :: t)) := by
    rw [← List.append_assoc c s (e :: t)]
    exact List.perm_append_comm.append_right _
  exact ⟨s ++ c ++ e :: t, hp, isWalk_append.2 ⟨x, isWalk_append.2 ⟨x, h1, hc⟩, h2⟩⟩

/-- `chapter-solutions.tex` lines 4135-4141: a nonempty closed walk that uses no edge twice and misses an edge can be
made longer: an unused edge `g` leaves a vertex of the walk (`exists_unused_leaving`), the unused edges have the degree
balance (`balanced_filter_notMem`), so they contain a closed walk through that vertex (`exists_closed_walk`), which is
inserted into the first one (`exists_insert`). -/
theorem exists_longer [DecidableEq V] [Fintype V] {G : Digraph V} (hsc : G.IsStronglyConnected)
    (hbal : ∀ v, G.indeg v = G.deg v) {a : V} {l : List (Edge G)} (hl : l.Nodup) (hne : l ≠ [])
    (hw : IsWalk G a l a) {f : Edge G} (hf : f ∉ l) :
    ∃ l' : List (Edge G), l'.Nodup ∧ IsWalk G a l' a ∧ l.length < l'.length := by
  obtain ⟨g, hg, e, he, heg⟩ := exists_unused_leaving hsc hw hne hf
  obtain ⟨c, hcne, hcnd, hcA, hcw⟩ := exists_closed_walk (A := Finset.univ.filter fun e : Edge G => e ∉ l)
    (balanced_filter_notMem hbal hl hw) g (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)
  rw [← heg] at hcw
  obtain ⟨l', hperm, hw'⟩ := exists_insert hw he hcw
  have hdisj : List.Disjoint c l := fun x hxc hxl => (Finset.mem_filter.1 (hcA x hxc)).2 hxl
  refine ⟨l', hperm.nodup_iff.2 (List.nodup_append'.2 ⟨hcnd, hl, hdisj⟩), hw', ?_⟩
  rw [hperm.length_eq, List.length_append]
  have hpos := List.length_pos_iff.2 hcne
  omega

/-- `chapter-solutions.tex` line 4142 ("since the graph is finite, after finitely many repetitions we obtain an Eulerian
tour"): a nonempty closed walk that uses no edge twice can be made into one that uses every edge. Here `n` bounds the
number of edges that the walk `l` has not used. -/
theorem exists_closed_walk_all [DecidableEq V] [Fintype V] {G : Digraph V} (hsc : G.IsStronglyConnected)
    (hbal : ∀ v, G.indeg v = G.deg v) (a : V) :
    ∀ (n : ℕ) (l : List (Edge G)), l.Nodup → l ≠ [] → IsWalk G a l a → Fintype.card (Edge G) ≤ l.length + n →
      ∃ l' : List (Edge G), l'.Nodup ∧ IsWalk G a l' a ∧ ∀ e, e ∈ l' := by
  intro n
  induction n with
  | zero =>
    intro l hl hne hw hn
    by_cases hall : ∀ e, e ∈ l
    · exact ⟨l, hl, hw, hall⟩
    · simp only [not_forall] at hall
      obtain ⟨f, hf⟩ := hall
      obtain ⟨l', hl', -, hlt⟩ := exists_longer hsc hbal hl hne hw hf
      have hcard := hl'.length_le_card
      omega
  | succ n ih =>
    intro l hl hne hw hn
    by_cases hall : ∀ e, e ∈ l
    · exact ⟨l, hl, hw, hall⟩
    · simp only [not_forall] at hall
      obtain ⟨f, hf⟩ := hall
      obtain ⟨l', hl', hw', hlt⟩ := exists_longer hsc hbal hl hne hw hf
      exact ih l' hl' (List.ne_nil_of_length_pos (by omega)) hw' (by omega)

/-- In a walk each edge ends where the next one starts. -/
theorem IsWalk.isChain {G : Digraph V} {a b : V} {l : List (Edge G)} (h : IsWalk G a l b) :
    l.IsChain (fun e f => G.head e.1 e.2 = f.1) := by
  induction l generalizing a with
  | nil => exact List.isChain_nil
  | cons e l ih =>
    have h2 := (isWalk_cons.1 h).2
    rw [List.isChain_cons]
    refine ⟨fun y hy => ?_, ih h2⟩
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 (Option.mem_def.1 hy)
    rw [ht] at h2
    exact (isWalk_cons.1 h2).1.symm

/-- In a closed walk the last edge ends where the first one starts. -/
theorem IsWalk.closes {G : Digraph V} {a : V} {l : List (Edge G)} (h : IsWalk G a l a) :
    ∀ e ∈ l.getLast?, ∀ f ∈ l.head?, G.head e.1 e.2 = f.1 := by
  intro e he f hf
  obtain ⟨s, hs⟩ := List.getLast?_eq_some_iff.1 (Option.mem_def.1 he)
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 (Option.mem_def.1 hf)
  have h' := h
  rw [hs] at h'
  obtain ⟨c, -, h2⟩ := isWalk_append.1 h'
  have h3 : G.head e.1 e.2 = a := (isWalk_singleton.1 h2).2
  rw [ht] at h
  rw [h3]
  exact (isWalk_cons.1 h).1.symm

/-- `chapter-solutions.tex` lines 4127-4142: a finite digraph that is strongly connected and has `indeg = deg` at every
vertex has an Eulerian tour: a list of edges in which each edge ends where the next one starts, the last edge ends where
the first one starts, and every edge of the digraph occurs exactly once.

FILL (not discussed by the solution): a digraph without edges has the empty list as its tour. -/
theorem exists_tour [DecidableEq V] [Fintype V] {G : Digraph V} (hsc : G.IsStronglyConnected)
    (hbal : ∀ v, G.indeg v = G.deg v) :
    ∃ l : List (Edge G), l.IsChain (fun e f => G.head e.1 e.2 = f.1) ∧
      (∀ e ∈ l.getLast?, ∀ f ∈ l.head?, G.head e.1 e.2 = f.1) ∧ l.Nodup ∧ ∀ e, e ∈ l := by
  by_cases hE : IsEmpty (Edge G)
  · exact ⟨[], List.isChain_nil, fun e he => by simp at he, List.nodup_nil, fun e => hE.elim e⟩
  · rw [not_isEmpty_iff] at hE
    obtain ⟨g⟩ := hE
    have hA : ∀ v, ((Finset.univ : Finset (Edge G)).filter fun e => e.1 = v).card
        = ((Finset.univ : Finset (Edge G)).filter fun e => G.head e.1 e.2 = v).card := fun v => by
      rw [card_filter_fst G v, card_filter_head G v, hbal v]
    obtain ⟨c, hcne, hcnd, -, hcw⟩ := exists_closed_walk hA g (Finset.mem_univ g)
    obtain ⟨l, hl, hw, hall⟩ := exists_closed_walk_all hsc hbal g.1 (Fintype.card (Edge G)) c hcnd hcne hcw
      (Nat.le_add_left _ _)
    exact ⟨l, hw.isChain, hw.closes, hl, hall⟩

end LaplacianGrowth.Digraph.ExercisesEulerian
