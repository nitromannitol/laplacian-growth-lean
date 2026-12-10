import LaplacianGrowth.Graph.ExercisesEulerianCount
import LaplacianGrowth.Sandpile.Explosive

/-!
# Strong connectivity of finite digraphs with `indeg = deg`

The solution of `x.stronglyconnectedequiv` (`chapter-solutions.tex` at `65beea4`, lines 4097-4116): a finite digraph with
`indeg = deg` at every vertex is strongly connected as soon as its underlying undirected graph is connected, and the
digraph on `ℤ` with one edge `n → n + 1` for each `n` shows that finiteness is needed.

The underlying undirected graph is connected when any two vertices are related by the reflexive transitive closure of
`G.Adj a b ∨ G.Adj b a`.
-/

namespace LaplacianGrowth.Digraph.ExercisesEulerian

variable {V : Type*}

/-- `chapter-solutions.tex` line 4098: strong connectivity implies connectivity of the underlying undirected graph. -/
theorem undirected_of_stronglyConnected (G : Digraph V) (h : G.IsStronglyConnected) (v w : V) :
    Relation.ReflTransGen (fun a b => G.Adj a b ∨ G.Adj b a) v w := by
  have h' : Relation.ReflTransGen G.Adj v w := h v w
  induction h' with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (Or.inl hbc)

/-- `chapter-solutions.tex` line 4100: two vertices are in the same strongly connected component when each can be
reached from the other. -/
def sccSetoid (G : Digraph V) : Setoid V where
  r a b := G.Reaches a b ∧ G.Reaches b a
  iseqv := ⟨fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, fun h => ⟨h.2, h.1⟩,
    fun h1 h2 => ⟨Relation.ReflTransGen.trans h1.1 h2.1, Relation.ReflTransGen.trans h2.2 h1.2⟩⟩

/-- `chapter-solutions.tex` lines 4099-4100: the edges of the quotient obtained by contracting each strongly connected
component to a vertex: an edge from the component `C` to another component `D` for an edge of `G` from a vertex of `C` to
a vertex of `D`. -/
def QuotAdj (G : Digraph V) (C D : Quotient (sccSetoid G)) : Prop :=
  C ≠ D ∧ ∃ a b, Quotient.mk (sccSetoid G) a = C ∧ Quotient.mk (sccSetoid G) b = D ∧ G.Adj a b

/-- A directed path of the quotient from the component of `a` to the component of `b` gives a directed path of `G` from
`a` to `b`. -/
theorem reaches_of_quotAdj (G : Digraph V) {C D : Quotient (sccSetoid G)}
    (h : Relation.TransGen (QuotAdj G) C D) (a : V) (ha : Quotient.mk (sccSetoid G) a = C) :
    ∀ b, Quotient.mk (sccSetoid G) b = D → G.Reaches a b := by
  induction h with
  | single h =>
    intro b hb
    obtain ⟨-, a', b', ha', hb', hadj⟩ := h
    have h1 : G.Reaches a a' ∧ G.Reaches a' a := Quotient.exact (ha.trans ha'.symm)
    have h2 : G.Reaches b' b ∧ G.Reaches b b' := Quotient.exact (hb'.trans hb.symm)
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.tail h1.1 hadj) h2.1
  | tail _ h ih =>
    intro b hb
    obtain ⟨-, a', b', ha', hb', hadj⟩ := h
    have h2 : G.Reaches b' b ∧ G.Reaches b b' := Quotient.exact (hb'.trans hb.symm)
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.tail (ih a' ha') hadj) h2.1

/-- `chapter-solutions.tex` line 4100: the quotient by the strongly connected components is acyclic.

FILL: a directed cycle of the quotient through `C` would start with an edge to another component `D` and come back, so
the vertices of `C` and `D` could be reached from each other, and `C = D`. -/
theorem quotAdj_acyclic (G : Digraph V) (C : Quotient (sccSetoid G)) : ¬ Relation.TransGen (QuotAdj G) C C := by
  intro h
  obtain ⟨D, hCD, hDC⟩ := Relation.TransGen.head'_iff.1 h
  obtain ⟨hne, a, b, ha, hb, hadj⟩ := hCD
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hDC with heq | hD
  · exact hne heq
  · have hba : G.Reaches b a := reaches_of_quotAdj G hD b hb a ha
    have hab : G.Reaches a b := Relation.ReflTransGen.single hadj
    have hq : Quotient.mk (sccSetoid G) a = Quotient.mk (sccSetoid G) b :=
      Quotient.sound (show (sccSetoid G).r a b from ⟨hab, hba⟩)
    exact hne (by rw [← ha, ← hb]; exact hq)

/-- `chapter-solutions.tex` lines 4099-4102: if `G` is finite and not strongly connected, contracting each strongly
connected component to a vertex gives a finite acyclic quotient, which has a vertex with no incoming edge, representing a
strongly connected component `W ≠ V` (the component of `v`): no edge of `G` enters `W` from outside.

FILL: a finite acyclic digraph has a vertex with no incoming edge, since the relation "there is a directed path of
positive length from `C` to `D`" is transitive and irreflexive on a finite set, hence well founded, and a least element
has no incoming edge. -/
theorem exists_source_component [Fintype V] (G : Digraph V) (h : ¬ G.IsStronglyConnected) :
    ∃ (v : V) (W : Finset V), (∀ u, u ∈ W ↔ G.Reaches u v ∧ G.Reaches v u) ∧
      (∀ e : Edge G, G.head e.1 e.2 ∈ W → e.1 ∈ W) ∧ ∃ a, a ∉ W := by
  classical
  haveI : Std.Irrefl (Relation.TransGen (QuotAdj G)) := ⟨quotAdj_acyclic G⟩
  have hwf := Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen (QuotAdj G))
  obtain ⟨a₀⟩ : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact h fun x => hV.elim x
  obtain ⟨C, -, hC⟩ := hwf.has_min Set.univ ⟨Quotient.mk (sccSetoid G) a₀, trivial⟩
  obtain ⟨v, rfl⟩ := Quotient.exists_rep C
  refine ⟨v, Finset.univ.filter fun u => G.Reaches u v ∧ G.Reaches v u, fun u => by simp, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hne
    refine hC (Quotient.mk (sccSetoid G) e.1) trivial
      (Relation.TransGen.single ⟨?_, e.1, G.head e.1 e.2, rfl, ?_, ⟨e.2, rfl⟩⟩)
    · intro heq
      exact hne (Quotient.exact heq)
    · exact Quotient.sound (show (sccSetoid G).r (G.head e.1 e.2) v from he.2)
  · by_contra hall
    simp only [not_exists, not_not, Finset.mem_filter, Finset.mem_univ, true_and] at hall
    exact h fun x y => Relation.ReflTransGen.trans (hall x).1 (hall y).2

/-- `chapter-solutions.tex` lines 4099-4110: a finite digraph with `indeg = deg` at every vertex whose underlying
undirected graph is connected is strongly connected. Otherwise take the component `W` of `exists_source_component`: no
edge goes from `V ∖ W` to `W`, so by `card_out_eq_card_in` no edge goes from `W` to `V ∖ W`, and no step of the
underlying undirected graph leaves `W`. -/
theorem stronglyConnected_of_undirected [DecidableEq V] [Fintype V] (G : Digraph V)
    (hbal : ∀ v, G.indeg v = G.deg v)
    (hconn : ∀ v w, Relation.ReflTransGen (fun a b => G.Adj a b ∨ G.Adj b a) v w) : G.IsStronglyConnected := by
  by_contra hsc
  obtain ⟨v, W, hW, hin, a, ha⟩ := exists_source_component G hsc
  have hcard := card_out_eq_card_in G hbal W
  have hout : ∀ e : Edge G, e.1 ∈ W → G.head e.1 e.2 ∈ W := by
    intro e he
    by_contra hne
    have hpos : 0 < (Finset.univ.filter fun e : Edge G => e.1 ∈ W ∧ G.head e.1 e.2 ∉ W).card :=
      Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he, hne⟩⟩
    rw [hcard] at hpos
    obtain ⟨e', he'⟩ := Finset.card_pos.1 hpos
    have h' := (Finset.mem_filter.1 he').2
    exact h'.2 (hin e' h'.1)
  have hclosed : ∀ x y, Relation.ReflTransGen (fun a b => G.Adj a b ∨ G.Adj b a) x y → x ∈ W → y ∈ W := by
    intro x y hxy
    induction hxy with
    | refl => exact id
    | @tail y z _ hyz ih =>
      intro hx
      rcases hyz with ⟨i, hi⟩ | ⟨i, hi⟩
      · have h2 : G.head y i ∈ W := hout ⟨y, i⟩ (ih hx)
        rw [← hi]
        exact h2
      · have h2 : G.head z i ∈ W := by
          rw [hi]
          exact ih hx
        exact hin ⟨z, i⟩ h2
  exact ha (hclosed v a (hconn v a) ((hW v).2 ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩))

/-- The digraph on `ℤ` with one edge `n → n + 1` for each integer `n` (`chapter-solutions.tex` lines 4113-4114). -/
def lineDigraph : Digraph ℤ where
  deg _ := 1
  head n _ := n + 1

/-- In `lineDigraph`, a directed path only goes up (`chapter-solutions.tex` line 4115: it is not strongly connected). -/
theorem lineDigraph_le_of_reaches {a b : ℤ} (h : Relation.ReflTransGen lineDigraph.Adj a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | @tail y z _ hyz ih =>
    obtain ⟨i, hi⟩ := hyz
    have hi' : y + 1 = z := hi
    omega

/-- `chapter-solutions.tex` line 4115: `lineDigraph` is not strongly connected. -/
theorem lineDigraph_not_stronglyConnected : ¬ lineDigraph.IsStronglyConnected := fun h => by
  have := lineDigraph_le_of_reaches (h 1 0)
  omega

/-- `chapter-solutions.tex` line 4114: the underlying undirected graph of `lineDigraph` is connected. -/
theorem lineDigraph_undirected (v w : ℤ) :
    Relation.ReflTransGen (fun a b => lineDigraph.Adj a b ∨ lineDigraph.Adj b a) v w := by
  have hadj : ∀ y : ℤ, lineDigraph.Adj (y - 1) y := fun y =>
    ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (by show y - 1 + 1 = y; omega)⟩
  have hup : ∀ (k : ℕ) (x y : ℤ), y = x + k →
      Relation.ReflTransGen (fun a b => lineDigraph.Adj a b ∨ lineDigraph.Adj b a) x y := by
    intro k
    induction k with
    | zero =>
      intro x y hy
      have hxy : y = x := by omega
      subst hxy
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro x y hy
      exact Relation.ReflTransGen.tail (ih x (y - 1) (by omega)) (Or.inl (hadj y))
  have hdown : ∀ (k : ℕ) (x y : ℤ), y = x + k →
      Relation.ReflTransGen (fun a b => lineDigraph.Adj a b ∨ lineDigraph.Adj b a) y x := by
    intro k
    induction k with
    | zero =>
      intro x y hy
      have hxy : y = x := by omega
      subst hxy
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro x y hy
      exact Relation.ReflTransGen.head (Or.inr (hadj y)) (ih x (y - 1) (by omega))
  rcases le_total v w with hvw | hwv
  · exact hup (w - v).toNat v w (by omega)
  · exact hdown (v - w).toNat w v (by omega)

/-- `chapter-solutions.tex` lines 4114-4115: every vertex of `lineDigraph` has exactly one incoming edge, as many as its
outgoing edges. -/
theorem lineDigraph_card_in (v : ℤ) :
    Nat.card {p : (u : ℤ) × Fin (lineDigraph.deg u) // lineDigraph.head p.1 p.2 = v} = lineDigraph.deg v := by
  show Nat.card _ = 1
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun p q => ?_⟩, ⟨⟨⟨v - 1, (⟨0, Nat.one_pos⟩ : Fin 1)⟩, ?_⟩⟩⟩
  · obtain ⟨⟨u, i⟩, hu⟩ := p
    obtain ⟨⟨u', i'⟩, hu'⟩ := q
    have hu1 : u + 1 = v := hu
    have hu2 : u' + 1 = v := hu'
    have huu : u = u' := by omega
    subst huu
    have hi : (i : ℕ) < 1 := i.2
    have hi' : (i' : ℕ) < 1 := i'.2
    have hii : i = i' := Fin.ext (by omega)
    subst hii
    rfl
  · show v - 1 + 1 = v
    omega

/-- `lineDigraph` is locally finite. -/
theorem lineDigraph_isLocallyFinite : lineDigraph.IsLocallyFinite := fun v =>
  Nat.finite_of_card_ne_zero (by rw [lineDigraph_card_in v]; exact Nat.one_ne_zero)

end LaplacianGrowth.Digraph.ExercisesEulerian
