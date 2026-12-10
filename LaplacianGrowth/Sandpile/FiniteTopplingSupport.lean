import LaplacianGrowth.Growth.DivisibleScaling.FiniteSourceTopplings
import LaplacianGrowth.Rotor.Circuit
import Mathlib.Data.Set.Finite.Basic

/-!
# A legal toppling sequence from finitely many grains topples finitely many sites

The direct argument of the book for Exercise `x.finite-toppling-support` of `chapter-guided-tour.tex`
(`chapter-solutions.tex`, book pin `65beea4`, lines 24-54), on the lattice `ℤ^d`, `d ≥ 1`.

A sandpile `σ : ℤ^d → ℕ` with finitely many grains is a function `σ : (Fin d → ℤ) → ℤ` with `0 ≤ σ` that vanishes off a
finite set `S`; `N = ∑ x ∈ S, σ x` is the total number of grains (line 28). A finite legal toppling sequence is a legal
list `l` of sites; the set of toppled sites is `(l.map Subtype.val).toFinset`. A finite set `A` of sites is connected
if `(zd d).IsConnectedSet A` (`Rotor/Circuit.lean`): any two of its sites are joined by a path in `A`.

Route, in the book's order:
* Step 1 (lines 30-34): a toppled site outside the initial support has a neighbour with an earlier first toppling
  (`exists_earlier_toppled_nbr`); repeating the argument, every toppled site is joined to a toppled site of the initial
  support by a path of toppled sites (`reaches_support`).
* Step 2 (lines 36-48): a finite connected set `A` of toppled sites has at most `N + 1` sites (`card_le_of_connected`).
  The count of lines 38-47 is the library's `DivisibleScaling.edge_count_le` (the count of Exercise
  `x.recurrent-edge-bound`), a connected set `A` has at least `|A| - 1` edges
  (`card_le_card_edges_add_one_of_connected`), and the sites of `A` hold at most `N` grains
  (`sum_final_eq_sum_initial`).
* Step 3 (lines 50-53): every component of the toppled set has at most `N + 1` sites and meets the initial support, so
  at most `(N + 1) |S|` sites topple (`card_toppled_le`, `exists_card_bound`).
* Line 28, the case `N = 0`: no site topples (`not_isLegal_cons_of_zero`).
* An infinite legal sequence (`finite_range_of_legal`): Steps 1-3 on the toppled set `T` of the whole sequence. Step 1
  (`reaches_support_seq`); Step 2 for a finite connected `A ⊆ T`, in a finite prefix in which every site of `A` topples
  (`exists_prefix`, `card_le_of_connected_seq`); Step 3, components of `T` (`componentSeq`, `component_finite_card_le`).

FILLs (steps the book leaves out): a connected graph on `|A|` vertices has at least `|A| - 1` edges (Mathlib's
`SimpleGraph.Connected.card_vert_le_card_edgeSet_add_one`, line 48); "the sites of `A` hold at most `N` grains" is
conservation of grains over a finite set containing the toppled sites and their neighbours together with nonnegativity
(`zd_sum_laplacianZ`, `Digraph.toppleList_nonneg`, lines 46-48); the component of a site in a finite set is connected
(`component_connected`, line 51); every finite subset of a component of `T` lies in a finite connected subset of it
(`exists_connected_superset`, line 51).
-/

namespace LaplacianGrowth.FiniteTopplingSupport

open LaplacianGrowth Digraph

variable {d : ℕ}

/-! ### Step 1 (lines 30-34) -/

/-- Step 1, lines 31-33: before a site `x` outside the initial support (`σ x = 0`) topples for the first time, it must
receive a grain from a neighbour `y` with an earlier first toppling time. -/
theorem exists_earlier_toppled_nbr (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile σ) l) (x : Fin d → ℤ) (hx : x ∈ l.map Subtype.val) (hx0 : σ x = 0) :
    ∃ y ∈ l.map Subtype.val, (zd d).Adj x y ∧
      DivisibleScaling.firstTopple (l.map Subtype.val) y < DivisibleScaling.firstTopple (l.map Subtype.val) x := by
  set L := l.map Subtype.val with hL
  set k := DivisibleScaling.firstTopple L x with hk
  have hkx : L[k]? = some x := DivisibleScaling.getElem?_firstTopple hx
  have hkl : k < l.length := by
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hkx
    simpa [hL] using h
  have hlk : (l[k]).1 = x := by
    have h : L[k]? = some (l[k]).1 := by simp [hL, hkl]
    rw [hkx] at h
    exact (Option.some_inj.1 h).symm
  have hl2 := hl
  rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hkl] at hl2
  have hun := ((Digraph.isLegal_cons _ _ _ _).1 ((Digraph.isLegal_append _ _ _ _).1 hl2).2).1
  unfold Digraph.IsUnstable at hun
  rw [DivisibleScaling.height_formula] at hun
  have hc0 : zdCnt (l.take k) x = 0 := by
    rw [DivisibleScaling.zdCnt_eq_zero_iff, List.map_take]
    exact DivisibleScaling.not_mem_take_firstTopple L x
  have hσ0 : zdSandpile σ l[k] = 0 := by
    show σ (l[k]).1 = 0
    rw [hlk]
    exact hx0
  rw [hσ0, hlk, hc0, zd_deg] at hun
  push_cast at hun
  have hpos : ∃ y ∈ zdNbrs d x, 0 < zdCnt (l.take k) y := by
    by_contra hcon
    have : ∑ y ∈ zdNbrs d x, (zdCnt (l.take k) y : ℤ) ≤ 0 :=
      Finset.sum_nonpos fun y hy => by
        have : ¬ 0 < zdCnt (l.take k) y := fun h => hcon ⟨y, hy, h⟩
        omega
    nlinarith [show (1 : ℤ) ≤ d from by exact_mod_cast hd]
  obtain ⟨y, hy, hy0⟩ := hpos
  rw [DivisibleScaling.zdCnt_pos_iff, List.map_take] at hy0
  exact ⟨y, List.mem_of_mem_take hy0, mem_zdNbrs.1 hy, DivisibleScaling.firstTopple_lt_of_mem_take hy0⟩

/-- Two sites of `W` that are neighbours in `ℤ^d`: the relation whose paths are the paths in `W` of
`Digraph.IsConnectedSet`. -/
abbrev nbrIn (W : Set (Fin d → ℤ)) : (Fin d → ℤ) → (Fin d → ℤ) → Prop :=
  fun a b => a ∈ W ∧ b ∈ W ∧ (zd d).Adj a b

/-- A path in `W` can be walked backwards. -/
theorem reflTransGen_nbrIn_symm (W : Set (Fin d → ℤ)) {a b : Fin d → ℤ}
    (h : Relation.ReflTransGen (nbrIn W) a b) : Relation.ReflTransGen (nbrIn W) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, (zd_isSymmetric d _ _).1 hbc.2.2⟩ ih

/-- Step 1 (lines 30-34): every toppled site `x` is joined, by a path of toppled sites, to a toppled site `s` of the
initial support. Repeating `exists_earlier_toppled_nbr` we reach the initial support, since the first toppling times
strictly decrease. -/
theorem reaches_support (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile σ) l) (x : Fin d → ℤ) (hx : x ∈ (l.map Subtype.val).toFinset) :
    ∃ s ∈ (l.map Subtype.val).toFinset, σ s ≠ 0 ∧
      Relation.ReflTransGen (nbrIn ((l.map Subtype.val).toFinset : Set (Fin d → ℤ))) x s := by
  suffices h : ∀ k, ∀ x ∈ (l.map Subtype.val).toFinset, DivisibleScaling.firstTopple (l.map Subtype.val) x = k →
      ∃ s ∈ (l.map Subtype.val).toFinset, σ s ≠ 0 ∧
        Relation.ReflTransGen (nbrIn ((l.map Subtype.val).toFinset : Set (Fin d → ℤ))) x s from
    h _ x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx hk
    by_cases hx0 : σ x = 0
    · obtain ⟨y, hyL, hadj, hlt⟩ := exists_earlier_toppled_nbr hd σ l hl x (List.mem_toFinset.1 hx) hx0
      have hyW : y ∈ (l.map Subtype.val).toFinset := List.mem_toFinset.2 hyL
      obtain ⟨s, hs, hs0, hr⟩ := ih _ (hk ▸ hlt) y hyW rfl
      exact ⟨s, hs, hs0, Relation.ReflTransGen.head ⟨Finset.mem_coe.2 hx, Finset.mem_coe.2 hyW, hadj⟩ hr⟩
    · exact ⟨x, hx, hx0, Relation.ReflTransGen.refl⟩

/-! ### Step 2 (lines 36-48) -/

/-- Step 2, lines 47-48: since `A` is connected there are at least `|A| - 1` lattice edges with both endpoints in `A`
(FILL: a connected graph on `|A|` vertices has at least `|A| - 1` edges, Mathlib's
`SimpleGraph.Connected.card_vert_le_card_edgeSet_add_one`, applied to the graph induced on `A`). -/
theorem card_le_card_edges_add_one_of_connected (A : Finset (Fin d → ℤ))
    (hA : (zd d).IsConnectedSet (A : Set (Fin d → ℤ))) :
    A.card ≤ (A.sym2.filter (· ∈ (zdGraph d).edgeSet)).card + 1 := by
  rcases A.eq_empty_or_nonempty with hempty | ⟨a, ha⟩
  · rw [hempty]
    simp
  have hreach : ∀ x y, Relation.ReflTransGen (nbrIn (A : Set (Fin d → ℤ))) x y → ∀ (hx : x ∈ A) (hy : y ∈ A),
      ((zdGraph d).induce (A : Set (Fin d → ℤ))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y h
    induction h with
    | refl => intro hx hy; exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      intro hx hy
      have hb := Finset.mem_coe.1 hbc.1
      have h1 : ((zdGraph d).induce (A : Set (Fin d → ℤ))).Adj ⟨_, hb⟩ ⟨_, hy⟩ := hbc.2.2
      exact (ih hx hb).trans h1.reachable
  have hconn : ((zdGraph d).induce (A : Set (Fin d → ℤ))).Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable _).2
      ⟨⟨a, ha⟩, fun w => hreach a w.1 (hA a (Finset.mem_coe.2 ha) w.1 w.2) ha (Finset.mem_coe.1 w.2)⟩
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card ((zdGraph d).induce (A : Set (Fin d → ℤ))).edgeSet ≤
      Nat.card (A.sym2.filter (· ∈ (zdGraph d).edgeSet)) := by
    refine Nat.card_le_card_of_injective (fun e => ⟨Sym2.map Subtype.val e.1, ?_⟩) ?_
    · obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk, Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]
        exact ⟨⟨a.2, b.2⟩, (SimpleGraph.mem_edgeSet _).1 he⟩
    · intro e e' h
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  rw [Nat.card_eq_finsetCard] at h2
  have h3 : Nat.card (A : Set (Fin d → ℤ)) = A.card := Nat.card_eq_finsetCard A
  omega

/-- Conservation of grains (used at lines 46-48): the numbers of grains at the end of the topplings `l` sum to the
initial number over every finite set `Z` that contains the toppled sites and their neighbours. -/
theorem sum_final_eq_sum_initial (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (l : List (zd d).NonSink)
    (Z : Finset (Fin d → ℤ)) (hZ : ∀ y ∈ l.map Subtype.val, y ∈ Z ∧ ∀ z, (zd d).Adj y z → z ∈ Z) :
    ∑ x ∈ Z, (zd d).toppleList (zdSandpile σ) l ⟨x, zd_deg_ne_zero hd x⟩ = ∑ x ∈ Z, σ x := by
  have h : ∀ x ∈ Z, (zd d).toppleList (zdSandpile σ) l ⟨x, zd_deg_ne_zero hd x⟩ =
      σ x + (zd d).laplacianZ (fun y => (zdCnt l y : ℤ)) x := by
    intro x _
    rw [zd_toppleList_apply]
    rfl
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, zd_sum_laplacianZ _ Z, add_zero]
  intro y hy
  have hyL : y ∈ l.map Subtype.val := by
    by_contra hn
    exact hy (by rw [(DivisibleScaling.zdCnt_eq_zero_iff l y).2 hn]; rfl)
  exact hZ y hyL

/-- Step 2 (lines 36-48): a finite connected set `A` of sites that topple in the legal sequence `l` has at most `N + 1`
sites, where `N = ∑ x ∈ S, σ x` is the total number of grains. At the end of `l` the sites of `A` hold at least as many
grains as there are lattice edges with both endpoints in `A` (`DivisibleScaling.edge_count_le`, each edge counted at
the endpoint whose last toppling comes first, lines 38-47), there are at least `|A| - 1` such edges, and the sites of
`A` hold at most `N` grains. Hence `|A| - 1 ≤ N`. -/
theorem card_le_of_connected (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, 0 ≤ σ x) (S : Finset (Fin d → ℤ))
    (hS : ∀ x, x ∉ S → σ x = 0) (l : List (zd d).NonSink) (hl : (zd d).IsLegal (zdSandpile σ) l)
    (A : Finset (Fin d → ℤ)) (hAl : ∀ x ∈ A, x ∈ l.map Subtype.val)
    (hA : (zd d).IsConnectedSet (A : Set (Fin d → ℤ))) :
    (A.card : ℤ) ≤ ∑ x ∈ S, σ x + 1 := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : Finset (Fin d → ℤ),
      Z = A ∪ (l.map Subtype.val).toFinset ∪ (l.map Subtype.val).toFinset.biUnion (zdNbrs d) ∪ S := ⟨_, rfl⟩
  have hAZ : A ⊆ Z := fun y hy => by
    rw [hZdef]
    exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hy)))))
  have hSZ : S ⊆ Z := fun y hy => by
    rw [hZdef]
    exact Finset.mem_union.2 (Or.inr hy)
  have hZ : ∀ y ∈ l.map Subtype.val, y ∈ Z ∧ ∀ z, (zd d).Adj y z → z ∈ Z := by
    intro y hy
    have hyW : y ∈ (l.map Subtype.val).toFinset := List.mem_toFinset.2 hy
    rw [hZdef]
    exact ⟨Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hyW))))),
      fun z hz => Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
        (Finset.mem_biUnion.2 ⟨y, hyW, mem_zdNbrs.2 hz⟩))))⟩
  have hnn : ∀ x : Fin d → ℤ, 0 ≤ (zd d).toppleList (zdSandpile σ) l ⟨x, zd_deg_ne_zero hd x⟩ := fun x =>
    Pi.le_def.1 ((zd d).toppleList_nonneg (zdSandpile σ) l (fun v => hσ v.1) hl) ⟨x, zd_deg_ne_zero hd x⟩
  have h1 := card_le_card_edges_add_one_of_connected A hA
  have h2 := DivisibleScaling.edge_count_le hd (zdSandpile σ) (fun v => hσ v.1) A l hl
    (fun x hx => (DivisibleScaling.zdCnt_pos_iff l x).2 (hAl x hx))
  have h3 : ∑ x ∈ A, (zd d).toppleList (zdSandpile σ) l ⟨x, zd_deg_ne_zero hd x⟩ ≤
      ∑ x ∈ Z, (zd d).toppleList (zdSandpile σ) l ⟨x, zd_deg_ne_zero hd x⟩ :=
    Finset.sum_le_sum_of_subset_of_nonneg hAZ (fun x _ _ => hnn x)
  have h4 := sum_final_eq_sum_initial hd σ l Z hZ
  have h5 : ∑ x ∈ S, σ x = ∑ x ∈ Z, σ x := Finset.sum_subset hSZ (fun x _ hx => hS x hx)
  have h6 : (A.card : ℤ) ≤ ((A.sym2.filter (· ∈ (zdGraph d).edgeSet)).card : ℤ) + 1 := by exact_mod_cast h1
  linarith

/-! ### Step 3 (lines 50-53) -/

open Classical in
/-- The component of the site `s` in the finite set `W`: the sites of `W` joined to `s` by a path in `W`. -/
noncomputable def component (W : Finset (Fin d → ℤ)) (s : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  W.filter fun x => Relation.ReflTransGen (nbrIn (W : Set (Fin d → ℤ))) x s

open Classical in
theorem mem_component {W : Finset (Fin d → ℤ)} {s x : Fin d → ℤ} :
    x ∈ component W s ↔ x ∈ W ∧ Relation.ReflTransGen (nbrIn (W : Set (Fin d → ℤ))) x s := by
  unfold component
  exact Finset.mem_filter

/-- A component is a connected set (FILL at line 51: the path in `W` from a site of the component to `s` stays in the
component). -/
theorem component_connected (W : Finset (Fin d → ℤ)) (s : Fin d → ℤ) :
    (zd d).IsConnectedSet (component W s : Set (Fin d → ℤ)) := by
  have key : ∀ x, Relation.ReflTransGen (nbrIn (W : Set (Fin d → ℤ))) x s → x ∈ W →
      Relation.ReflTransGen (nbrIn (component W s : Set (Fin d → ℤ))) x s := by
    intro x h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | head h' h ih =>
      intro hx
      have hc := Finset.mem_coe.1 h'.2.1
      exact Relation.ReflTransGen.head
        ⟨Finset.mem_coe.2 (mem_component.2 ⟨hx, h.head h'⟩), Finset.mem_coe.2 (mem_component.2 ⟨hc, h⟩), h'.2.2⟩
        (ih hc)
  intro x hx y hy
  obtain ⟨hxW, hxs⟩ := mem_component.1 (Finset.mem_coe.1 hx)
  obtain ⟨hyW, hys⟩ := mem_component.1 (Finset.mem_coe.1 hy)
  exact (key x hxs hxW).trans (reflTransGen_nbrIn_symm _ (key y hys hyW))

/-- Step 3 (lines 50-53): every component of the set of toppled sites has at most `N + 1` sites (Step 2) and meets the
initial support (Step 1), so at most `(N + 1) |S|` sites topple in a legal sequence `l`; here `σ` vanishes off the
finite set `S` and `N = ∑ x ∈ S, σ x`. -/
theorem card_toppled_le (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, 0 ≤ σ x) (S : Finset (Fin d → ℤ))
    (hS : ∀ x, x ∉ S → σ x = 0) (l : List (zd d).NonSink) (hl : (zd d).IsLegal (zdSandpile σ) l) :
    ((l.map Subtype.val).toFinset.card : ℤ) ≤ S.card * (∑ x ∈ S, σ x + 1) := by
  have hcover : (l.map Subtype.val).toFinset ⊆ S.biUnion (component (l.map Subtype.val).toFinset) := by
    intro x hx
    obtain ⟨s, -, hs0, hr⟩ := reaches_support hd σ l hl x hx
    have hsS : s ∈ S := by
      by_contra h
      exact hs0 (hS s h)
    exact Finset.mem_biUnion.2 ⟨s, hsS, mem_component.2 ⟨hx, hr⟩⟩
  have hcomp : ∀ s ∈ S, ((component (l.map Subtype.val).toFinset s).card : ℤ) ≤ ∑ x ∈ S, σ x + 1 := fun s _ =>
    card_le_of_connected hd σ hσ S hS l hl _ (fun x hx => List.mem_toFinset.1 (mem_component.1 hx).1)
      (component_connected _ s)
  have h5 : ((l.map Subtype.val).toFinset.card : ℤ) ≤
      ∑ s ∈ S, ((component (l.map Subtype.val).toFinset s).card : ℤ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc ((l.map Subtype.val).toFinset.card : ℤ)
      ≤ ∑ s ∈ S, ((component (l.map Subtype.val).toFinset s).card : ℤ) := h5
    _ ≤ ∑ _s ∈ S, (∑ x ∈ S, σ x + 1) := Finset.sum_le_sum hcomp
    _ = S.card * (∑ x ∈ S, σ x + 1) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### The case `N = 0` (line 28) -/

/-- Line 28, "(if `N = 0` then no site topples)": a sandpile with no grains admits no legal toppling, since a legal
toppling needs `2d ≥ 2` grains at its site. -/
theorem not_isLegal_cons_of_zero (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (h0 : ∀ x, σ x = 0) (v : (zd d).NonSink)
    (l : List (zd d).NonSink) : ¬ (zd d).IsLegal (zdSandpile σ) (v :: l) := by
  intro h
  have hu := ((Digraph.isLegal_cons _ _ _ _).1 h).1
  unfold Digraph.IsUnstable at hu
  have hv : zdSandpile σ v = 0 := h0 v.1
  rw [hv, zd_deg] at hu
  have : (1 : ℤ) ≤ d := by exact_mod_cast hd
  omega

/-- `N = ∑_{x ∈ S} σ x = 0` with `σ ≥ 0` means that there are no grains at all. -/
theorem eq_zero_of_sum_eq_zero (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, 0 ≤ σ x) (S : Finset (Fin d → ℤ))
    (hS : ∀ x, x ∉ S → σ x = 0) (hN : ∑ x ∈ S, σ x = 0) (x : Fin d → ℤ) : σ x = 0 := by
  by_cases hx : x ∈ S
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hσ y)).1 hN x hx
  · exact hS x hx

/-- Lines 27-28 and 50-53 for finite sequences: there is a number `K`, depending on `σ` only, such that every finite
legal toppling sequence from `σ` topples at most `K` sites. Line 28: if `N = 0` then no site topples (`K = 0`,
`not_isLegal_cons_of_zero`); otherwise Steps 1-3 give `K = (N + 1) |{σ > 0}|` (`card_toppled_le`). -/
theorem exists_card_bound (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, 0 ≤ σ x)
    (hfin : (Function.support σ).Finite) :
    ∃ K : ℕ, ∀ l : List (zd d).NonSink, (zd d).IsLegal (zdSandpile σ) l →
      (l.map Subtype.val).toFinset.card ≤ K := by
  have hS : ∀ x, x ∉ hfin.toFinset → σ x = 0 := fun x hx => by
    by_contra h0
    exact hx (hfin.mem_toFinset.2 (Function.mem_support.2 h0))
  by_cases hN : ∑ x ∈ hfin.toFinset, σ x = 0
  · refine ⟨0, fun l hl => ?_⟩
    cases l with
    | nil => simp
    | cons v l => exact absurd hl (not_isLegal_cons_of_zero hd σ (eq_zero_of_sum_eq_zero σ hσ _ hS hN) v l)
  refine ⟨((hfin.toFinset.card : ℤ) * (∑ x ∈ hfin.toFinset, σ x + 1)).toNat, fun l hl => ?_⟩
  have h := card_toppled_le hd σ hσ hfin.toFinset hS l hl
  exact (Int.le_toNat ((Int.natCast_nonneg _).trans h)).2 h

/-! ### Infinite sequences: Steps 1-3 on the toppled set of the whole sequence -/

/-- The set `T` of sites toppled by a sequence `f`. -/
def toppledSet (f : ℕ → (zd d).NonSink) : Set (Fin d → ℤ) := Set.range fun n => (f n).1

theorem mem_prefix (f : ℕ → (zd d).NonSink) (n : ℕ) (x : Fin d → ℤ) :
    x ∈ ((List.range n).map f).map Subtype.val ↔ ∃ i, i < n ∧ (f i).1 = x := by
  simp only [List.map_map, List.mem_map, List.mem_range, Function.comp]

theorem prefix_subset (f : ℕ → (zd d).NonSink) (n : ℕ) :
    ((((List.range n).map f).map Subtype.val).toFinset : Set (Fin d → ℤ)) ⊆ toppledSet f := by
  intro x hx
  obtain ⟨i, -, hi⟩ := (mem_prefix f n x).1 (List.mem_toFinset.1 (Finset.mem_coe.1 hx))
  exact ⟨i, hi⟩

/-- Line 37: for a finite set `A` of toppled sites there is a finite prefix of the sequence in which every site of `A`
topples. -/
theorem exists_prefix (f : ℕ → (zd d).NonSink) (A : Finset (Fin d → ℤ)) (hA : ↑A ⊆ toppledSet f) :
    ∃ n, ∀ x ∈ A, x ∈ ((List.range n).map f).map Subtype.val := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a A _ ih =>
    obtain ⟨n, hn⟩ := ih (fun x hx => hA (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx)))
    obtain ⟨i, hi⟩ := hA (Finset.mem_coe.2 (Finset.mem_insert_self a A))
    refine ⟨max n (i + 1), fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (mem_prefix f _ x).2 ⟨i, by omega, hi⟩
    · obtain ⟨j, hj, hjx⟩ := (mem_prefix f n x).1 (hn x hx)
      exact (mem_prefix f _ x).2 ⟨j, by omega, hjx⟩

theorem nbrIn_mono {W W' : Set (Fin d → ℤ)} (h : W ⊆ W') {a b : Fin d → ℤ}
    (hab : Relation.ReflTransGen (nbrIn W) a b) : Relation.ReflTransGen (nbrIn W') a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨h hbc.1, h hbc.2.1, hbc.2.2⟩

/-- DIFFERENCE OF FORM (E-057): Step 1 for an infinite sequence: the first
toppling times are those of the prefix up to a toppling of x, which agree with the first toppling times in the whole
sequence for every site of the descending chain (firstTopple is defined for lists).

Step 1 (lines 30-34) for the toppled set `T` of the whole sequence: every component of `T` meets the initial
support, that is, every `x ∈ T` is joined in `T` to a site `s` with `σ s ≠ 0`. The first toppling times are read in the
prefix that ends with a toppling of `x` (`reaches_support`; a path in the prefix's toppled set is a path in `T`). -/
theorem reaches_support_seq (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (f : ℕ → (zd d).NonSink)
    (hf : ∀ n, (zd d).IsLegal (zdSandpile σ) ((List.range n).map f)) (x : Fin d → ℤ) (hx : x ∈ toppledSet f) :
    ∃ s, σ s ≠ 0 ∧ Relation.ReflTransGen (nbrIn (toppledSet f)) x s := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨s, -, hs0, hr⟩ := reaches_support hd σ _ (hf (i + 1)) (f i).1
    (List.mem_toFinset.2 ((mem_prefix f _ _).2 ⟨i, by omega, rfl⟩))
  exact ⟨s, hs0, nbrIn_mono (prefix_subset f (i + 1)) hr⟩

/-- Step 2 (lines 36-48) for the toppled set `T` of the whole sequence: every finite connected set `A` of toppled sites
has at most `N + 1` sites. Choose a finite prefix of the toppling sequence in which every site of `A` topples
(`exists_prefix`, line 37), and apply the count of lines 38-48 to that prefix (`card_le_of_connected`). -/
theorem card_le_of_connected_seq (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, 0 ≤ σ x) (S : Finset (Fin d → ℤ))
    (hS : ∀ x, x ∉ S → σ x = 0) (f : ℕ → (zd d).NonSink)
    (hf : ∀ n, (zd d).IsLegal (zdSandpile σ) ((List.range n).map f)) (A : Finset (Fin d → ℤ))
    (hAT : ↑A ⊆ toppledSet f) (hA : (zd d).IsConnectedSet (A : Set (Fin d → ℤ))) :
    (A.card : ℤ) ≤ ∑ x ∈ S, σ x + 1 := by
  obtain ⟨n, hn⟩ := exists_prefix f A hAT
  exact card_le_of_connected hd σ hσ S hS _ (hf n) A hn hA

/-- The component of the site `s` in the toppled set `T`: the sites of `T` joined to `s` by a path in `T`. -/
def componentSeq (T : Set (Fin d → ℤ)) (s : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {x | x ∈ T ∧ Relation.ReflTransGen (nbrIn T) x s}

theorem end_mem_of_path {T : Set (Fin d → ℤ)} {x s : Fin d → ℤ} (h : Relation.ReflTransGen (nbrIn T) x s)
    (hx : x ∈ T) : s ∈ T := by
  induction h with
  | refl => exact hx
  | tail _ hbc _ => exact hbc.2.1

/-- A path in `T` from `x` to `s` lies in a finite set `P ⊆ T` all of whose sites are joined to `s` in `P`. -/
theorem exists_finite_path (T : Set (Fin d → ℤ)) (s : Fin d → ℤ) (hs : s ∈ T) {x : Fin d → ℤ}
    (h : Relation.ReflTransGen (nbrIn T) x s) :
    ∃ P : Finset (Fin d → ℤ), x ∈ P ∧ s ∈ P ∧ ↑P ⊆ T ∧ ∀ y ∈ P, Relation.ReflTransGen (nbrIn (P : Set (Fin d → ℤ))) y s := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨{s}, Finset.mem_singleton_self s, Finset.mem_singleton_self s, ?_, fun y hy => ?_⟩
    · intro y hy
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
      rw [hy]; exact hs
    · rw [Finset.mem_singleton.1 hy]
  | @head a c hxy _ ih =>
    obtain ⟨P, hyP, hsP, hPT, hP⟩ := ih
    refine ⟨insert a P, Finset.mem_insert_self _ P, Finset.mem_insert_of_mem hsP, ?_, fun z hz => ?_⟩
    · intro z hz
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
      · exact hxy.1
      · exact hPT (Finset.mem_coe.2 hz)
    · have hsub : (P : Set (Fin d → ℤ)) ⊆ ↑(insert a P) := by
        intro w hw; exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hw))
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Relation.ReflTransGen.head
          ⟨Finset.mem_coe.2 (Finset.mem_insert_self _ P), hsub (Finset.mem_coe.2 hyP), hxy.2.2⟩
          (nbrIn_mono hsub (hP _ hyP))
      · exact nbrIn_mono hsub (hP z hz)

/-- A finite set `F` of sites of the component of `s` in `T` lies in a finite connected subset `B` of `T` (FILL at
line 51: `B` is the union of paths in `T` from the sites of `F` to `s`). -/
theorem exists_connected_superset (T : Set (Fin d → ℤ)) (s : Fin d → ℤ) (hs : s ∈ T) (F : Finset (Fin d → ℤ))
    (hF : ↑F ⊆ componentSeq T s) :
    ∃ B : Finset (Fin d → ℤ), F ⊆ B ∧ ↑B ⊆ T ∧ (zd d).IsConnectedSet (B : Set (Fin d → ℤ)) := by
  classical
  have key : ∃ B : Finset (Fin d → ℤ), F ⊆ B ∧ s ∈ B ∧ ↑B ⊆ T ∧
      ∀ y ∈ B, Relation.ReflTransGen (nbrIn (B : Set (Fin d → ℤ))) y s := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨P, -, hsP, hPT, hP⟩ := exists_finite_path T s hs (Relation.ReflTransGen.refl : Relation.ReflTransGen (nbrIn T) s s)
      exact ⟨P, Finset.empty_subset P, hsP, hPT, hP⟩
    | insert a F _ ih =>
      obtain ⟨B, hFB, hsB, hBT, hB⟩ := ih (fun x hx => hF (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx)))
      have ha := hF (Finset.mem_coe.2 (Finset.mem_insert_self a F))
      obtain ⟨P, haP, -, hPT, hP⟩ := exists_finite_path T s hs ha.2
      have h1 : (P : Set (Fin d → ℤ)) ⊆ ↑(P ∪ B) := by
        intro w hw; exact Finset.mem_coe.2 (Finset.mem_union_left B (Finset.mem_coe.1 hw))
      have h2 : (B : Set (Fin d → ℤ)) ⊆ ↑(P ∪ B) := by
        intro w hw; exact Finset.mem_coe.2 (Finset.mem_union_right P (Finset.mem_coe.1 hw))
      refine ⟨P ∪ B, ?_, Finset.mem_union_right P hsB, ?_, fun y hy => ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_union_left B haP
        · exact Finset.mem_union_right P (hFB hx)
      · intro w hw
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hw) with hw | hw
        · exact hPT (Finset.mem_coe.2 hw)
        · exact hBT (Finset.mem_coe.2 hw)
      · rcases Finset.mem_union.1 hy with hy | hy
        · exact nbrIn_mono h1 (hP y hy)
        · exact nbrIn_mono h2 (hB y hy)
  obtain ⟨B, hFB, -, hBT, hB⟩ := key
  exact ⟨B, hFB, hBT, fun u hu w hw =>
    (hB u (Finset.mem_coe.1 hu)).trans (reflTransGen_nbrIn_symm _ (hB w (Finset.mem_coe.1 hw)))⟩

/-- Step 3, line 51: by Step 2, every finite connected subset of a component of the toppled set has at most `N + 1`
sites, so every component has at most `N + 1` sites (FILL: every finite subset of the component lies in a finite
connected subset of it, `exists_connected_superset`; so the component is finite, with at most `N + 1` sites). -/
theorem component_finite_card_le (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, 0 ≤ σ x) (S : Finset (Fin d → ℤ))
    (hS : ∀ x, x ∉ S → σ x = 0) (f : ℕ → (zd d).NonSink)
    (hf : ∀ n, (zd d).IsLegal (zdSandpile σ) ((List.range n).map f)) (s : Fin d → ℤ) :
    ∃ hC : (componentSeq (toppledSet f) s).Finite, (hC.toFinset.card : ℤ) ≤ ∑ x ∈ S, σ x + 1 := by
  have hN : 0 ≤ ∑ x ∈ S, σ x := Finset.sum_nonneg fun x _ => hσ x
  have hsub : ∀ F : Finset (Fin d → ℤ), ↑F ⊆ componentSeq (toppledSet f) s → (F.card : ℤ) ≤ ∑ x ∈ S, σ x + 1 := by
    intro F hF
    by_cases hs : s ∈ toppledSet f
    · obtain ⟨B, hFB, hBT, hB⟩ := exists_connected_superset (toppledSet f) s hs F hF
      have h := card_le_of_connected_seq hd σ hσ S hS f hf B hBT hB
      have h' : (F.card : ℤ) ≤ B.card := by exact_mod_cast Finset.card_le_card hFB
      linarith
    · have hF0 : F = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
        hs (end_mem_of_path (hF (Finset.mem_coe.2 hx)).2 (hF (Finset.mem_coe.2 hx)).1)
      rw [hF0, Finset.card_empty, Nat.cast_zero]
      linarith
  have hC : (componentSeq (toppledSet f) s).Finite := by
    by_contra hinf
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((∑ x ∈ S, σ x).toNat + 2)
    have h := hsub F hF
    rw [hcard] at h
    push_cast at h
    have := Int.self_le_toNat (∑ x ∈ S, σ x)
    linarith
  exact ⟨hC, hsub _ (by rw [Set.Finite.coe_toFinset])⟩

/-- `x.finite-toppling-support` for an infinite legal sequence `f`, along the solution (lines 27-53) on the toppled set
`T` of the whole sequence. Line 28: if `N = 0` then no site topples (`not_isLegal_cons_of_zero`). Otherwise, Step 1
(`reaches_support_seq`): every site of `T` lies in the component of a site of the initial support `S`; Step 3
(`component_finite_card_le`, from Step 2 `card_le_of_connected_seq`): every component has at most `N + 1` sites, so it is
finite. Hence `T`, which lies in the union of the components of the finitely many sites of `S`, is finite. -/
theorem finite_range_of_legal (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, 0 ≤ σ x)
    (hfin : (Function.support σ).Finite) (f : ℕ → (zd d).NonSink)
    (hf : ∀ n, (zd d).IsLegal (zdSandpile σ) ((List.range n).map f)) :
    (Set.range fun n => (f n).1).Finite := by
  classical
  have hS : ∀ x, x ∉ hfin.toFinset → σ x = 0 := fun x hx => by
    by_contra h0
    exact hx (hfin.mem_toFinset.2 (Function.mem_support.2 h0))
  by_cases hN : ∑ x ∈ hfin.toFinset, σ x = 0
  · exact absurd (hf 1) (not_isLegal_cons_of_zero hd σ (eq_zero_of_sum_eq_zero σ hσ _ hS hN) (f 0) [])
  have hC : ∀ s, (componentSeq (toppledSet f) s).Finite := fun s =>
    (component_finite_card_le hd σ hσ hfin.toFinset hS f hf s).1
  have hcover : toppledSet f ⊆ ↑(hfin.toFinset.biUnion fun s => (hC s).toFinset) := by
    intro x hx
    obtain ⟨s, hs0, hr⟩ := reaches_support_seq hd σ f hf x hx
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨s, hfin.mem_toFinset.2 (Function.mem_support.2 hs0),
      (hC s).mem_toFinset.2 ⟨hx, hr⟩⟩)
  have hTfin : (toppledSet f).Finite := (Finset.finite_toSet _).subset hcover
  exact hTfin

end LaplacianGrowth.FiniteTopplingSupport
