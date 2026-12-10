import LaplacianGrowth.Graph.ExercisesEulerianCount

/-!
# Directed walks as lists of edges, and digraphs with an Eulerian tour

A directed walk of `G : Digraph V` from `a` to `b` is a list of edges each of which ends where the next one starts
(`IsWalk G a l b`). An Eulerian tour (`chapter-sandpile.tex` at `65beea4`, lines 1071-1072) is a closed directed walk that
uses each edge exactly once.

This file proves the first half of the solution of `x.eulerian-tour` (`chapter-solutions.tex` at `65beea4`, lines
4119-4125): a finite digraph without isolated vertices that has an Eulerian tour is strongly connected and has
`indeg = deg` at every vertex.
-/

namespace LaplacianGrowth.Digraph.ExercisesEulerian

variable {V : Type*}

/-- `IsWalk G a l b`: the list `l` of edges is a directed walk from `a` to `b`. -/
def IsWalk (G : Digraph V) : V → List (Edge G) → V → Prop
  | a, [], b => a = b
  | a, e :: l, b => e.1 = a ∧ IsWalk G (G.head e.1 e.2) l b

theorem isWalk_nil {G : Digraph V} {a b : V} : IsWalk G a [] b ↔ a = b := by
  simp only [IsWalk]

theorem isWalk_cons {G : Digraph V} {a b : V} {e : Edge G} {l : List (Edge G)} :
    IsWalk G a (e :: l) b ↔ e.1 = a ∧ IsWalk G (G.head e.1 e.2) l b := by
  simp only [IsWalk]

theorem isWalk_singleton {G : Digraph V} {a b : V} {e : Edge G} :
    IsWalk G a [e] b ↔ e.1 = a ∧ G.head e.1 e.2 = b := by
  simp only [IsWalk]

/-- A walk along `l₁ ++ l₂` is a walk along `l₁` followed by a walk along `l₂`. -/
theorem isWalk_append {G : Digraph V} {a b : V} {l₁ l₂ : List (Edge G)} :
    IsWalk G a (l₁ ++ l₂) b ↔ ∃ c, IsWalk G a l₁ c ∧ IsWalk G c l₂ b := by
  induction l₁ generalizing a with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro h
      exact ⟨a, isWalk_nil.2 rfl, h⟩
    · rintro ⟨c, h1, h2⟩
      rw [isWalk_nil.1 h1]
      exact h2
  | cons e l₁ ih =>
    rw [List.cons_append, isWalk_cons, ih]
    constructor
    · rintro ⟨h, c, h1, h2⟩
      exact ⟨c, isWalk_cons.2 ⟨h, h1⟩, h2⟩
    · rintro ⟨c, h1, h2⟩
      exact ⟨(isWalk_cons.1 h1).1, c, (isWalk_cons.1 h1).2, h2⟩

/-- A nonempty walk from `a` has an edge that starts at `a`. -/
theorem IsWalk.exists_fst_eq {G : Digraph V} {a b : V} {l : List (Edge G)} (h : IsWalk G a l b) (hne : l ≠ []) :
    ∃ e ∈ l, e.1 = a := by
  cases l with
  | nil => exact absurd rfl hne
  | cons e t => exact ⟨e, List.mem_cons_self, (isWalk_cons.1 h).1⟩

/-- A walk from `a` to `b` shows that `b` can be reached from `a`. -/
theorem IsWalk.reaches {G : Digraph V} {a b : V} {l : List (Edge G)} (h : IsWalk G a l b) : G.Reaches a b := by
  induction l generalizing a with
  | nil =>
    have hab := isWalk_nil.1 h
    subst hab
    exact Relation.ReflTransGen.refl
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := isWalk_cons.1 h
    have hadj : G.Adj a (G.head e.1 e.2) := by
      rw [← h1]
      exact ⟨e.2, rfl⟩
    exact Relation.ReflTransGen.head hadj (ih h2)

/-- In a closed walk, the last vertex of each edge is the first vertex of an edge of the walk. -/
theorem IsWalk.exists_fst_eq_head {G : Digraph V} {a : V} {l : List (Edge G)} (h : IsWalk G a l a) {e : Edge G}
    (he : e ∈ l) : ∃ e' ∈ l, e'.1 = G.head e.1 e.2 := by
  have hne : l ≠ [] := List.ne_nil_of_mem he
  obtain ⟨s, t, rfl⟩ := List.append_of_mem he
  obtain ⟨c, -, h2⟩ := isWalk_append.1 h
  have h3 : IsWalk G (G.head e.1 e.2) t a := (isWalk_cons.1 h2).2
  by_cases ht : t = []
  · subst ht
    rw [isWalk_nil.1 h3]
    exact h.exists_fst_eq hne
  · obtain ⟨e', he', h'⟩ := h3.exists_fst_eq ht
    exact ⟨e', List.mem_append_right s (List.mem_cons_of_mem e he'), h'⟩

/-- `chapter-solutions.tex` line 4119 ("the tour enters and leaves each vertex equally often"), for a walk from `a` to
`b`: at each vertex `x`, the number of edges of the walk that start at `x`, plus one if `x = b`, equals the number of
edges of the walk that end at `x`, plus one if `x = a`. -/
theorem IsWalk.count_fst_add [DecidableEq V] {G : Digraph V} {a b : V} {l : List (Edge G)} (h : IsWalk G a l b)
    (x : V) :
    (l.map fun e => e.1).count x + (if b = x then 1 else 0)
      = (l.map fun e => G.head e.1 e.2).count x + (if a = x then 1 else 0) := by
  induction l generalizing a with
  | nil =>
    have hab := isWalk_nil.1 h
    subst hab
    simp
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := isWalk_cons.1 h
    have h3 := ih h2
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    rw [← h1]
    split_ifs at h3 ⊢ <;> omega

/-- For a list `l` without repeated entries, the number of entries with value `x` under `f`, as a cardinality. -/
theorem count_map_eq_card {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (x : β) {l : List α}
    (hl : l.Nodup) : (l.map f).count x = (l.toFinset.filter fun e => f e = x).card := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.count_cons, beq_iff_eq, List.toFinset_cons, Finset.filter_insert, ih hl.2]
    have hnot : e ∉ l.toFinset.filter (fun e => f e = x) := fun he =>
      hl.1 (List.mem_toFinset.1 (Finset.mem_filter.1 he).1)
    by_cases h : f e = x
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem hnot]
    · rw [if_neg h, if_neg h, Nat.add_zero]

/-- The closed directed walk underlying an Eulerian tour given as in the book's definition (each edge ends where the
next one starts, the last edge ends where the first one starts): a nonempty such list is a closed walk from the first
vertex of its first edge. -/
theorem isWalk_of_isChain {G : Digraph V} (e : Edge G) (t : List (Edge G))
    (hchain : (e :: t).IsChain (fun e f => G.head e.1 e.2 = f.1)) :
    ∃ x ∈ (e :: t).getLast?, IsWalk G e.1 (e :: t) (G.head x.1 x.2) := by
  induction t generalizing e with
  | nil => exact ⟨e, rfl, isWalk_singleton.2 ⟨rfl, rfl⟩⟩
  | cons e' t ih =>
    rw [List.isChain_cons_cons] at hchain
    obtain ⟨x, hx, hw⟩ := ih e' hchain.2
    have hc : G.head e.1 e.2 = e'.1 := hchain.1
    refine ⟨x, ?_, isWalk_cons.2 ⟨rfl, ?_⟩⟩
    · rw [List.getLast?_cons_cons]
      exact hx
    · rw [hc]
      exact hw

/-- A list of edges that is an Eulerian tour in the book's sense is a closed walk (from the vertex `v` if it is
empty). -/
theorem exists_isWalk_of_tour {G : Digraph V} (v : V) {l : List (Edge G)}
    (hchain : l.IsChain (fun e f => G.head e.1 e.2 = f.1))
    (hclose : ∀ e ∈ l.getLast?, ∀ f ∈ l.head?, G.head e.1 e.2 = f.1) : ∃ a, IsWalk G a l a := by
  cases l with
  | nil => exact ⟨v, isWalk_nil.2 rfl⟩
  | cons e t =>
    obtain ⟨x, hx, hw⟩ := isWalk_of_isChain e t hchain
    rw [hclose x hx e rfl] at hw
    exact ⟨e.1, hw⟩

/-- `chapter-solutions.tex` lines 4119-4120: if `G` has an Eulerian tour, then every vertex has equal in-degree and
out-degree, since the tour enters and leaves each vertex equally often. -/
theorem indeg_eq_deg_of_tour [DecidableEq V] [Fintype V] {G : Digraph V} {l : List (Edge G)}
    (hchain : l.IsChain (fun e f => G.head e.1 e.2 = f.1))
    (hclose : ∀ e ∈ l.getLast?, ∀ f ∈ l.head?, G.head e.1 e.2 = f.1) (hnd : l.Nodup) (hall : ∀ e, e ∈ l) (v : V) :
    G.indeg v = G.deg v := by
  obtain ⟨a, hw⟩ := exists_isWalk_of_tour v hchain hclose
  have hcount := Nat.add_right_cancel (hw.count_fst_add v)
  have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun e => List.mem_toFinset.2 (hall e)
  have h1 : (l.map fun e => e.1).count v = G.deg v := by
    rw [count_map_eq_card _ v hnd, huniv]
    exact card_filter_fst G v
  have h2 : (l.map fun e => G.head e.1 e.2).count v = G.indeg v := by
    rw [count_map_eq_card _ v hnd, huniv]
    exact card_filter_head G v
  omega

/-- A walk through the edge `e` is a walk to the first vertex of `e` followed by a walk from it. -/
theorem IsWalk.exists_walk_of_mem {G : Digraph V} {a b : V} {l : List (Edge G)} (h : IsWalk G a l b) {e : Edge G}
    (he : e ∈ l) : ∃ p q : List (Edge G), IsWalk G a p e.1 ∧ IsWalk G e.1 q b := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem he
  obtain ⟨c, h1, h2⟩ := isWalk_append.1 h
  have hc : e.1 = c := (isWalk_cons.1 h2).1
  rw [← hc] at h1 h2
  exact ⟨s, e :: t, h1, h2⟩

/-- `chapter-solutions.tex` lines 4123-4124: erasing closed subwalks from a directed walk gives a directed path, that
is, a walk that leaves no vertex twice. -/
theorem IsWalk.exists_path {G : Digraph V} {a b : V} {l : List (Edge G)} (h : IsWalk G a l b) :
    ∃ p : List (Edge G), IsWalk G a p b ∧ (p.map fun e => e.1).Nodup := by
  induction l generalizing a with
  | nil => exact ⟨[], h, List.nodup_nil⟩
  | cons e l ih =>
    obtain ⟨he, h2⟩ := isWalk_cons.1 h
    obtain ⟨p, hp, hnd⟩ := ih h2
    by_cases hmem : a ∈ p.map fun e => e.1
    · -- the path returns to `a`: erase the closed subwalk from `a` to `a`
      obtain ⟨e', he', hea⟩ := List.mem_map.1 hmem
      obtain ⟨s, t, rfl⟩ := List.append_of_mem he'
      obtain ⟨c, -, h3⟩ := isWalk_append.1 hp
      have hc : e'.1 = c := (isWalk_cons.1 h3).1
      have h4 : IsWalk G a (e' :: t) b := by
        rw [← hea, hc]
        exact h3
      rw [List.map_append] at hnd
      exact ⟨e' :: t, h4, hnd.of_append_right⟩
    · refine ⟨e :: p, isWalk_cons.2 ⟨he, hp⟩, ?_⟩
      rw [List.map_cons, List.nodup_cons, he]
      exact ⟨hmem, hnd⟩

/-- `chapter-solutions.tex` lines 4121-4125: if `G` has no isolated vertices and has an Eulerian tour, then the tour
visits every vertex, so following the tour in its directed order gives a directed walk between every ordered pair of
vertices, and erasing closed subwalks gives a directed path (`IsWalk.exists_path`); thus `G` is strongly connected. -/
theorem stronglyConnected_of_tour {G : Digraph V} (hiso : ∀ v, 0 < G.deg v ∨ ∃ w, G.Adj w v) {l : List (Edge G)}
    (hchain : l.IsChain (fun e f => G.head e.1 e.2 = f.1))
    (hclose : ∀ e ∈ l.getLast?, ∀ f ∈ l.head?, G.head e.1 e.2 = f.1) (hall : ∀ e, e ∈ l) :
    G.IsStronglyConnected := by
  intro x y
  obtain ⟨a, hw⟩ := exists_isWalk_of_tour x hchain hclose
  have hvisit : ∀ v, ∃ e ∈ l, e.1 = v := by
    intro v
    rcases hiso v with hv | ⟨w, i, hi⟩
    · exact ⟨⟨v, ⟨0, hv⟩⟩, hall _, rfl⟩
    · obtain ⟨e', he', h'⟩ := hw.exists_fst_eq_head (hall ⟨w, i⟩)
      exact ⟨e', he', h'.trans hi⟩
  obtain ⟨e, he, rfl⟩ := hvisit x
  obtain ⟨f, hf, rfl⟩ := hvisit y
  obtain ⟨-, q, -, hq⟩ := hw.exists_walk_of_mem he
  obtain ⟨p, -, hp, -⟩ := hw.exists_walk_of_mem hf
  obtain ⟨r, hr, -⟩ := (isWalk_append.2 ⟨a, hq, hp⟩).exists_path
  exact hr.reaches

end LaplacianGrowth.Digraph.ExercisesEulerian
