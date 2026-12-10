import LaplacianGrowth.Sandpile.GrowthInfinite
import LaplacianGrowth.Sandpile.Stabilization
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# `l.finite-source-topplings`: topplings of the abelian sandpile from a finite source

`chapter-divisible-zd-scaling.tex`, Section `s.abelian-ball-bounds`: the lemma `l.finite-source-topplings` (statement
lines 425-438; proof lines 440-483 of the book `65beea4`), by the chapter's own proof: (i) the edge count (lines
441-448), (ii) the second moment, (iii) the comparison (lines 469-482).

Book pins: the line numbers in this file are lines of the chapter file at `65beea4`, except those cited for part (ii).
The preliminaries (lines 412-420), the statement (lines 425-438) and the proof of (i) (lines 441-448) are at the same
lines at `2b6269b`; of these only line 435, the statement of (ii), changed. The proof of (ii) was rewritten at `65beea4`
(lines 459-466 there, with the bound `n^3/(2d)`); the Lean proof of (ii) below is the proof printed at `2b6269b` (lines
459-481 of that commit, with the bound `n(n+1)²/(2d)`), and every line number cited for (ii) (in the route below, in
the list of FILLs, and in the section of (ii)) is a line of the chapter file at `2b6269b`. The successor is
`finite_source_topplings_v2` (the Book statement `l_finite_source_topplings_v2`, book `65beea4` line 435): its (ii) has
the bound `n^3/(2d)` as first conjunct and the earlier (ii) as second conjunct. Its proof of (ii) is the last section of
this file, `FiniteSourceTopplings`, where every line number is a line of the chapter file at `65beea4` (lines 459-466),
with the last printed step corrected (erratum E-075).

The abelian sandpile from `n δ₀` on `ℤ^d` is `zdSandpile (Pi.single 0 (n : ℤ))` on the lattice digraph `zd d`; a finite
sequence of topplings is a list `l` of sites (non-sink vertices; every site is one for `d ≥ 1`), applied from the head
of the list; the toppling at position `i` of `l` is the `(i+1)`-th toppling. `IsLegal` says that every toppling is legal
(at least `2d` grains, lines 419-420), `IsStable` that every site holds at most `2d - 1` grains (line 419), the odometer
is `zdCnt l` (lines 412-413), and the sandpile at the end is `toppleList`. The mass balance `eq:abelian-mass-balance`
(lines 415-418) is `zd_toppleList_apply` (`Sandpile/ParallelLemmas.lean`), used here in the form `height_formula`.

The edges of `ℤ^d` with both endpoints in a finite set `A` are the unordered pairs `s(x, y)` of sites of `A` that are
edges of the simple graph `zdGraph d` (`A.sym2.filter (· ∈ (zdGraph d).edgeSet)`). `|x|²` is the integer
`sqNorm x = ∑ᵢ xᵢ²`.

Main results: `edge_count_le` (i), `two_mul_length_le` (the bound `t ≤ n(n+1)²/(2d)` of line 481 of `2b6269b`) and
`legal_topplings_finite` (ii), `zdCnt_le_of_isStable` (the induction of (iii)) and `zdCnt_eq_of_isStable` (iii), and
`finite_source_topplings`, the three statements together in the form printed at `2b6269b`;
`FiniteSourceTopplings.two_mul_length_le_cube` (the bound `2dt ≤ n³` of line 466 of `65beea4`) and
`finite_source_topplings_v2`, the three statements in the form printed at `65beea4`.

Route, in the book's order:
* (i): the book (lines 441-448) follows individual grains: each edge within `A` goes to the last grain that crosses it,
  and this map is injective. The sandpile here is a height function, and the file proves the same count read on the
  heights: the time of the last toppling `lastTopple`; a grain received after the last toppling stays
  (`sum_nbrs_le_height`, lines 443-446); each edge is counted at the endpoint whose last toppling comes first
  (`edge_count_le`, lines 441-442 and 446-448).
* (ii), as printed at `2b6269b` (line numbers of that commit): a neighbour that toppled earlier (`exists_earlier_nbr`, lines 460-462); the chain stops at `0`
  and only at `0`, so `0 ∈ W` (`chain_stops_at_zero`, lines 459-464), and every site of `W` is joined to `0`
  (`reachable_zero`, lines 462-465); at least `|W| - 1` edges in `W`
  (`card_le_card_edges_add_one`, lines 465-466); `|W| ≤ n + 1` by (i), `|x| ≤ n` on `W` by a shortest path, every grain
  within distance `n + 1`, the second moment equal to `2dt` (`sum_sqNorm_topple`, `sum_sqNorm_toppleList`) and at most
  `n(n+1)²`, hence `t ≤ n(n+1)²/(2d)` (`two_mul_length_le`, lines 466-481).
* (iii): `g_t ≤ f` by induction on `t` (`zdCnt_le_of_isStable`, lines 469-482), and symmetry (`zdCnt_eq_of_isStable`,
  line 482).

FILLs (steps the book leaves out): no site ever holds a negative number of grains (the library's
`Digraph.toppleList_nonneg`, `Sandpile/Stabilization.lean`: a legal toppling leaves at least `0` grains at its site and
only adds grains elsewhere; FILL of lines 444-446, and of lines 466 and 478, where the book counts grains); two
topplings never occur at the same time, so distinct sites have distinct last topplings (`eq_of_lastTopple_eq`, FILL of
lines 442-443); the case of no toppling at all in `two_mul_length_le` (FILL of lines 459-470); a connected graph on
`|W|` vertices has at least `|W| - 1` edges (Mathlib's `SimpleGraph.Connected.card_vert_le_card_edgeSet_add_one`, lines
465-466); distances from `0` are bounded through the `ℓ¹` norm, `|x|² ≤ (∑ᵢ |xᵢ|)²` and `∑ᵢ |xᵢ| ≤` the number of steps
of a path (`l1_le_walk`, lines 467-470); "of the `n` grains" is conservation of grains over a finite set containing the
sites that topple and their neighbours (`zd_sum_laplacianZ`, line 466); the sum over `ℤ^d` of line 478 is taken over
such a finite set. (In this list the lines 459-481 are lines of `2b6269b`, part (ii).)
-/

namespace LaplacianGrowth.DivisibleScaling

open LaplacianGrowth Digraph

/-! ### Toppling times -/

section Times

variable {α : Type*} [DecidableEq α]

/-- The times at which `x` topples in the sequence `L`: the positions `i` with `L[i] = x`. -/
def toppleTimes (L : List α) (x : α) : Finset ℕ :=
  (Finset.range L.length).filter fun i => L[i]? = some x

theorem mem_toppleTimes {L : List α} {x : α} {i : ℕ} : i ∈ toppleTimes L x ↔ L[i]? = some x := by
  unfold toppleTimes
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 h
  exact hi

theorem toppleTimes_nonempty {L : List α} {x : α} (hx : x ∈ L) : (toppleTimes L x).Nonempty := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
  exact ⟨i, mem_toppleTimes.2 hi⟩

/-- The time of the last toppling of `x` in `L` (`0` if `x` does not topple). -/
def lastTopple (L : List α) (x : α) : ℕ := (toppleTimes L x).sup id

/-- The time of the first toppling of `x` in `L` (`0` if `x` does not topple). -/
noncomputable def firstTopple (L : List α) (x : α) : ℕ := sInf (toppleTimes L x : Set ℕ)

theorem getElem?_lastTopple {L : List α} {x : α} (hx : x ∈ L) : L[lastTopple L x]? = some x := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup (toppleTimes L x) (toppleTimes_nonempty hx) id
  unfold lastTopple
  rw [he]
  exact mem_toppleTimes.1 hi

theorem le_lastTopple {L : List α} {x : α} {i : ℕ} (h : L[i]? = some x) : i ≤ lastTopple L x :=
  Finset.le_sup (f := id) (mem_toppleTimes.2 h)

theorem getElem?_firstTopple {L : List α} {x : α} (hx : x ∈ L) : L[firstTopple L x]? = some x := by
  have h := Nat.sInf_mem (Finset.coe_nonempty.2 (toppleTimes_nonempty hx))
  exact mem_toppleTimes.1 (Finset.mem_coe.1 h)

theorem firstTopple_le {L : List α} {x : α} {i : ℕ} (h : L[i]? = some x) : firstTopple L x ≤ i :=
  Nat.sInf_le (Finset.mem_coe.2 (mem_toppleTimes.2 h))

/-- `x` does not topple after its last toppling. -/
theorem not_mem_drop_lastTopple (L : List α) (x : α) : x ∉ L.drop (lastTopple L x + 1) := by
  intro h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_drop] at hj
  have := le_lastTopple hj
  omega

/-- If the last toppling of `x` comes before the last toppling of `y`, then `y` topples after the last toppling of
`x`. -/
theorem mem_drop_lastTopple {L : List α} {x y : α} (hy : y ∈ L) (h : lastTopple L x < lastTopple L y) :
    y ∈ L.drop (lastTopple L x + 1) := by
  have hy' := getElem?_lastTopple hy
  obtain ⟨j, hj⟩ : ∃ j, lastTopple L y = lastTopple L x + 1 + j :=
    ⟨lastTopple L y - (lastTopple L x + 1), by omega⟩
  refine List.mem_iff_getElem?.2 ⟨j, ?_⟩
  rw [List.getElem?_drop, ← hj]
  exact hy'

/-- Two topplings never occur at the same time: distinct sites have distinct last topplings (FILL of lines 442-443: of
two neighbours, the last toppling of one comes before the last toppling of the other). -/
theorem eq_of_lastTopple_eq {L : List α} {x y : α} (hx : x ∈ L) (hy : y ∈ L)
    (h : lastTopple L x = lastTopple L y) : x = y := by
  have h1 := getElem?_lastTopple hx
  rw [h, getElem?_lastTopple hy] at h1
  exact (Option.some_inj.1 h1).symm

/-- A site that topples before time `k` first toppled before time `k`. -/
theorem firstTopple_lt_of_mem_take {L : List α} {y : α} {k : ℕ} (h : y ∈ L.take k) : firstTopple L y < k := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_take] at hj
  by_cases hjk : j < k
  · rw [if_pos hjk] at hj
    have := firstTopple_le hj
    omega
  · rw [if_neg hjk] at hj
    cases hj

/-- `x` does not topple before its first toppling. -/
theorem not_mem_take_firstTopple (L : List α) (x : α) : x ∉ L.take (firstTopple L x) :=
  fun h => lt_irrefl _ (firstTopple_lt_of_mem_take h)

end Times

/-! ### The mass balance at a site -/

section Zd

variable {d : ℕ}

/-- The mass balance `eq:abelian-mass-balance` (lines 415-418) at the site `w`: the number of grains at `w` after the
topplings `l` from `τ` is `τ(w) + ∑_{y∼w} u(y) - 2d u(w)` with `u = zdCnt l` the odometer (the form of the display of lines
476-477). -/
theorem height_formula (τ : (zd d).Sandpile) (l : List (zd d).NonSink) (w : (zd d).NonSink) :
    (zd d).toppleList τ l w = τ w + ∑ y ∈ zdNbrs d w.1, (zdCnt l y : ℤ) - 2 * d * zdCnt l w.1 := by
  rw [zd_toppleList_apply, zd_laplacianZ_nbrs]
  ring

theorem zdCnt_pos_iff (l : List (zd d).NonSink) (x : Fin d → ℤ) : 0 < zdCnt l x ↔ x ∈ l.map Subtype.val :=
  List.count_pos_iff

theorem zdCnt_eq_zero_iff (l : List (zd d).NonSink) (x : Fin d → ℤ) : zdCnt l x = 0 ↔ x ∉ l.map Subtype.val :=
  List.count_eq_zero

/-! ### (i): the edge count (lines 441-448) -/

/-- DIFFERENCE OF FORM (E-033): the printed proof (lines 441-448) follows individual
grains ('the last grain that crosses the edge'); the library's sandpile has no individual grains, so that grain is
formalized as the bound on the final height below. (i), lines 442-446: a neighbour `y` that topples after the last
toppling of `x` sends `x` a grain which never moves again, so at the end `x` holds at least as many grains as its
neighbours topple after its last toppling (just after that toppling `x` holds at least `0` grains, FILL of lines
444-446). Book sentence formalized: "if the edge joins `x` and `y`, and the last toppling of `x` comes before the last
toppling of `y`, then this grain is sent from `y` to `x` at the last toppling of `y`, and it never moves again, because
`x` does not topple afterwards" (lines 442-446), with its consequence "so the grain ends in `A`" (line 446). The book
(lines 441-448) follows individual grains; this is the same count read on the height function, the book's route in the
library's model. -/
theorem sum_nbrs_le_height (hd : 1 ≤ d) (σ : (zd d).Sandpile) (hσ : 0 ≤ σ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal σ l) (x : Fin d → ℤ) :
    ∑ y ∈ zdNbrs d x, (zdCnt (l.drop (lastTopple (l.map Subtype.val) x + 1)) y : ℤ) ≤
      (zd d).toppleList σ l ⟨x, zd_deg_ne_zero hd x⟩ := by
  set k := lastTopple (l.map Subtype.val) x + 1 with hk
  have hleg : (zd d).IsLegal σ (l.take k) :=
    ((Digraph.isLegal_append _ _ _ _).1 (by rwa [List.take_append_drop])).1
  -- no site ever holds a negative number of grains (FILL of lines 444-446)
  have hnn := Digraph.toppleList_nonneg (zd d) σ (l.take k) hσ hleg ⟨x, zd_deg_ne_zero hd x⟩
  rw [Pi.zero_apply] at hnn
  have hx0 : zdCnt (l.drop k) x = 0 := by
    rw [zdCnt_eq_zero_iff, List.map_drop]
    exact not_mem_drop_lastTopple _ x
  have hfin : (zd d).toppleList σ l = (zd d).toppleList ((zd d).toppleList σ (l.take k)) (l.drop k) := by
    rw [← Digraph.toppleList_append, List.take_append_drop]
  rw [hfin, height_formula]
  simp only [hx0, Nat.cast_zero, mul_zero, sub_zero]
  linarith

/-- DIFFERENCE OF FORM (E-033): the printed proof (lines 441-448) follows individual
grains ('the last grain that crosses the edge'); the library's sandpile has no individual grains, so that grain is
formalized as the bound on the final height below. `l.finite-source-topplings` (i) (statement lines 431-434, proof lines
441-448), for any nonnegative initial sandpile: if a legal sequence `l` topples every site of the finite set `A` at
least once, then at the end the sites of `A` hold in total at least as many grains as there are edges of `ℤ^d` with both
endpoints in `A`. Each such edge is counted at the endpoint whose last toppling comes first. Book sentences formalized:
"the map that takes each edge within `A` to the last grain that crosses it is injective" (lines 441-442), "its final
move crosses the edge, which therefore determines the edge" (lines 446-447) and "this proves (i)" (line 448). The book
(lines 441-448) follows individual grains; here distinct edges at `x` are distinct neighbours of `x` whose last toppling
is later, each adding a grain at `x` (`sum_nbrs_le_height`): the same count read on the height function, the book's
route in the library's model. -/
theorem edge_count_le (hd : 1 ≤ d) (σ : (zd d).Sandpile) (hσ : 0 ≤ σ) (A : Finset (Fin d → ℤ))
    (l : List (zd d).NonSink) (hl : (zd d).IsLegal σ l) (hA : ∀ x ∈ A, 0 < zdCnt l x) :
    ((A.sym2.filter (· ∈ (zdGraph d).edgeSet)).card : ℤ) ≤
      ∑ x ∈ A, (zd d).toppleList σ l ⟨x, zd_deg_ne_zero hd x⟩ := by
  set L := l.map Subtype.val with hL
  have hAL : ∀ x ∈ A, x ∈ L := fun x hx => (zdCnt_pos_iff l x).1 (hA x hx)
  -- the neighbours of `x` in `A` whose last toppling is later than that of `x`
  let B : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun x =>
    A.filter fun y => (zdGraph d).Adj x y ∧ lastTopple L x < lastTopple L y
  have hB : ∀ x ∈ A, ((B x).card : ℤ) ≤ (zd d).toppleList σ l ⟨x, zd_deg_ne_zero hd x⟩ := by
    intro x hx
    refine le_trans ?_ (sum_nbrs_le_height hd σ hσ l hl x)
    have h1 : B x ⊆ zdNbrs d x := fun y hy => mem_zdNbrs.2 (Finset.mem_filter.1 hy).2.1
    have h2 : ∀ y ∈ B x, (1 : ℤ) ≤ zdCnt (l.drop (lastTopple L x + 1)) y := by
      intro y hy
      obtain ⟨hyA, -, hlt⟩ := Finset.mem_filter.1 hy
      have hmem := mem_drop_lastTopple (hAL y hyA) hlt
      have : 0 < zdCnt (l.drop (lastTopple L x + 1)) y := by
        rw [zdCnt_pos_iff, List.map_drop]
        exact hmem
      exact_mod_cast this
    calc ((B x).card : ℤ) = ∑ _y ∈ B x, (1 : ℤ) := by simp
      _ ≤ ∑ y ∈ B x, (zdCnt (l.drop (lastTopple L x + 1)) y : ℤ) := Finset.sum_le_sum h2
      _ ≤ ∑ y ∈ zdNbrs d x, (zdCnt (l.drop (lastTopple L x + 1)) y : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg h1 (fun _ _ _ => Int.natCast_nonneg _)
  -- each edge with both endpoints in `A` is counted at exactly one endpoint
  let P : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
    (A ×ˢ A).filter fun p => (zdGraph d).Adj p.1 p.2 ∧ lastTopple L p.1 < lastTopple L p.2
  have hP : P.card = ∑ x ∈ A, (B x).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hbij : P.card = (A.sym2.filter (· ∈ (zdGraph d).edgeSet)).card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      obtain ⟨hxy, hadj, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxy
      rw [Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]
      exact ⟨⟨hx, hy⟩, hadj⟩
    · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' h
      obtain ⟨-, -, hlt⟩ := Finset.mem_filter.1 hp
      obtain ⟨-, -, hlt'⟩ := Finset.mem_filter.1 hp'
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2
        rw [h1, h2]
      · simp only at h1 h2 hlt hlt'
        rw [h1, h2] at hlt
        omega
    · intro e he
      induction e using Sym2.ind with
      | h x y =>
        rw [Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet] at he
        obtain ⟨⟨hx, hy⟩, hadj⟩ := he
        have hne : lastTopple L x ≠ lastTopple L y :=
          fun h => hadj.ne (eq_of_lastTopple_eq (hAL x hx) (hAL y hy) h)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · refine ⟨(x, y), ?_, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hadj, hlt⟩
        · refine ⟨(y, x), ?_, Sym2.eq_swap⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hy, hx⟩, hadj.symm, hlt⟩
  calc ((A.sym2.filter (· ∈ (zdGraph d).edgeSet)).card : ℤ) = ∑ x ∈ A, ((B x).card : ℤ) := by
        rw [← hbij, hP]
        push_cast
        rfl
    _ ≤ ∑ x ∈ A, (zd d).toppleList σ l ⟨x, zd_deg_ne_zero hd x⟩ := Finset.sum_le_sum hB

/-! ### (iii): the comparison (lines 469-482) -/

/-- (iii), lines 469-482 (book `65beea4`): let `f = zdCnt l` be the odometer of a finite sequence `l` that ends in a
stable sandpile, and let `g_t` be the odometer of the first `t` topplings of a legal sequence `l'` (lines 469-471);
then `g_t ≤ f`, by induction on `t` (lines 471-472; the case `t = 0` is clear, line 472). For the inductive step
suppose that `g_{t-1} ≤ f` (lines 472-473). "If `g_{t-1}(x) = f(x)`, then the number of grains at `x` just before this
toppling is `nδ_0(x) + ∑_{y∼x} g_{t-1}(y) - 2d g_{t-1}(x) ≤ nδ_0(x) + ∑_{y∼x} f(y) - 2d f(x) ≤ 2d - 1`, by stability of
the sandpile at the end of the first sequence" (lines 473-482). "Thus the second legal sequence cannot topple `x` at
time `t`, and the site `z` that it topples must satisfy `g_{t-1}(z) < f(z)`, so `g_t ≤ f` for every `t`" (line 482):
in the proof below `hlt` is `g_{t-1}(z) < f(z)` for the site `z = v` of the `t`-th toppling. (The proof uses
only the stability of the sandpile at the end of `l` and the mass balance, not the legality of `l`; the book starts
from `σ = n δ₀` and takes both sequences legal and ending in stable sandpiles.) -/
theorem zdCnt_le_of_isStable (σ : (Fin d → ℤ) → ℤ) (l : List (zd d).NonSink)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l)) (l' : List (zd d).NonSink)
    (hl' : (zd d).IsLegal (zdSandpile σ) l') : ∀ x, zdCnt l' x ≤ zdCnt l x := by
  induction l' using List.reverseRecOn with
  | nil => intro x; simp [zdCnt]
  | append_singleton p v ih =>
    obtain ⟨hp, hv⟩ := (Digraph.isLegal_append _ _ _ _).1 hl'
    have hun : (zd d).IsUnstable ((zd d).toppleList (zdSandpile σ) p) v := ((Digraph.isLegal_cons _ _ _ _).1 hv).1
    have hle := ih hp
    have hdeg : (((zd d).deg v.1 : ℕ) : ℤ) = 2 * d := by rw [zd_deg]; push_cast; ring
    have hlt : zdCnt p v.1 < zdCnt l v.1 := by
      by_contra hcon
      have heq : zdCnt p v.1 = zdCnt l v.1 := le_antisymm (hle v.1) (not_lt.1 hcon)
      -- the number of grains at `v` just before the toppling (lines 473-476)
      have h1 : (2 * d : ℤ) ≤ σ v.1 + ∑ y ∈ zdNbrs d v.1, (zdCnt p y : ℤ) - 2 * d * zdCnt p v.1 := by
        have h := hun
        unfold Digraph.IsUnstable at h
        rw [height_formula, hdeg] at h
        exact h
      -- the number of grains at `v` at the end of the first sequence is at most `2d - 1` (lines 477-478, 481-482)
      have h2 : σ v.1 + ∑ y ∈ zdNbrs d v.1, (zdCnt l y : ℤ) - 2 * d * zdCnt l v.1 < 2 * d := by
        have h := hst v
        rw [height_formula, hdeg] at h
        exact h
      have h3 : ∑ y ∈ zdNbrs d v.1, (zdCnt p y : ℤ) ≤ ∑ y ∈ zdNbrs d v.1, (zdCnt l y : ℤ) :=
        Finset.sum_le_sum fun y _ => by exact_mod_cast hle y
      rw [heq] at h1
      linarith
    intro x
    rw [zdCnt_append, zdCnt_single]
    by_cases hx : x = v.1
    · rw [if_pos hx, hx]
      omega
    · rw [if_neg hx]
      simpa using hle x

/-- `l.finite-source-topplings` (iii) (statement line 436, proof line 482: "Therefore `g ≤ f` and by symmetry, `f ≤ g`"): two
finite legal sequences that both end in stable sandpiles topple each site the same number of times. -/
theorem zdCnt_eq_of_isStable (σ : (Fin d → ℤ) → ℤ) (l l' : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile σ) l) (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l))
    (hl' : (zd d).IsLegal (zdSandpile σ) l') (hst' : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l')) :
    ∀ x, zdCnt l x = zdCnt l' x :=
  fun x => le_antisymm (zdCnt_le_of_isStable σ l' hst' l hl x) (zdCnt_le_of_isStable σ l hst l' hl' x)

/-! ### (ii): the second moment (lines 459-481 of `2b6269b`; rewritten at `65beea4`, whose (ii) (line 435) is the
successor `finite_source_topplings_v2`; the old (ii) is the second conjunct of its (ii)) -/

/-- The squared Euclidean norm `|x|² = ∑ᵢ xᵢ²` of a site of `ℤ^d`, an integer. -/
def sqNorm (x : Fin d → ℤ) : ℤ := ∑ i, x i ^ 2

theorem sqNorm_zero : sqNorm (0 : Fin d → ℤ) = 0 := by simp [sqNorm]

/-- Lines 473-474: `|x + e_i|² + |x - e_i|² - 2|x|² = 2`. -/
theorem sqNorm_add_sub (x : Fin d → ℤ) (i : Fin d) :
    sqNorm (x + Pi.single i 1) + sqNorm (x - Pi.single i 1) = 2 * sqNorm x + 2 := by
  unfold sqNorm
  rw [← Finset.sum_add_distrib]
  have h : ∀ j, (x + Pi.single i 1 : Fin d → ℤ) j ^ 2 + (x - Pi.single i 1 : Fin d → ℤ) j ^ 2 =
      2 * x j ^ 2 + 2 * (Pi.single i (1 : ℤ) : Fin d → ℤ) j := by
    intro j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_pi_single']
  simp

/-- `|x|² ≤ (∑ᵢ |xᵢ|)²`: a site reached from `0` by `k` steps has `|x|² ≤ k²`. -/
theorem sqNorm_le_sq_l1 (x : Fin d → ℤ) : sqNorm x ≤ (∑ i, |x i|) ^ 2 := by
  unfold sqNorm
  have h : ∀ i, x i ^ 2 ≤ |x i| * ∑ j, |x j| := by
    intro i
    rw [← sq_abs]
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
  calc ∑ i, x i ^ 2 ≤ ∑ i, |x i| * ∑ j, |x j| := Finset.sum_le_sum fun i _ => h i
    _ = (∑ i, |x i|) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- Lines 473-475: a toppling at `v` increases the second moment `∑_x |x|² σ(x)` by `2d` (the sum is over a finite set
`Z` of sites containing `v` and its neighbours). -/
theorem sum_sqNorm_topple (hd : 1 ≤ d) (τ : (zd d).Sandpile) (v : (zd d).NonSink) (Z : Finset (Fin d → ℤ))
    (hv : v.1 ∈ Z) (hnb : zdNbrs d v.1 ⊆ Z) :
    ∑ w ∈ Z, sqNorm w * (zd d).topple τ v ⟨w, zd_deg_ne_zero hd w⟩ =
      ∑ w ∈ Z, sqNorm w * τ ⟨w, zd_deg_ne_zero hd w⟩ + 2 * d := by
  classical
  have hsplit : ∀ w ∈ Z, sqNorm w * (zd d).topple τ v ⟨w, zd_deg_ne_zero hd w⟩ =
      sqNorm w * τ ⟨w, zd_deg_ne_zero hd w⟩ + (if w ∈ zdNbrs d v.1 then sqNorm w else 0) -
        (if w = v.1 then 2 * d * sqNorm w else 0) := by
    intro w _
    rw [topple_apply]
    have hadj : ((zd d).adj v.1 w : ℤ) = if w ∈ zdNbrs d v.1 then 1 else 0 := by
      rw [Digraph.adj_eq_ite_of_simple _ (zd_isSimple d)]
      by_cases h : (zd d).Adj v.1 w
      · rw [if_pos h, if_pos (mem_zdNbrs.2 h)]
        simp
      · rw [if_neg h, if_neg (fun h' => h (mem_zdNbrs.1 h'))]
        simp
    have hv' : ((⟨w, zd_deg_ne_zero hd w⟩ : (zd d).NonSink) = v) ↔ w = v.1 :=
      ⟨fun h => by rw [← h], fun h => Subtype.ext h⟩
    rw [hadj]
    by_cases hw : w = v.1
    · rw [if_pos (hv'.2 hw), if_pos hw, zd_deg]
      split_ifs <;> push_cast <;> ring
    · rw [if_neg (fun h => hw (hv'.1 h)), if_neg hw]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Z v.1,
    if_pos hv, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hnb]
  have hsum : ∑ w ∈ zdNbrs d v.1, sqNorm w = 2 * d * sqNorm v.1 + 2 * d := by
    rw [← zd_sum_head_nbrs, zd_sum_head]
    rw [Finset.sum_congr rfl fun i _ => sqNorm_add_sub v.1 i, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
    ring
  rw [hsum]
  ring

/-- Lines 474-478: after the topplings `p`, each at a site of `Z` whose neighbours lie in `Z`, the second moment has
grown by `2d` per toppling. -/
theorem sum_sqNorm_toppleList (hd : 1 ≤ d) (σ : (zd d).Sandpile) (Z : Finset (Fin d → ℤ)) (p : List (zd d).NonSink)
    (hp : ∀ v ∈ p, v.1 ∈ Z ∧ zdNbrs d v.1 ⊆ Z) :
    ∑ w ∈ Z, sqNorm w * (zd d).toppleList σ p ⟨w, zd_deg_ne_zero hd w⟩ =
      ∑ w ∈ Z, sqNorm w * σ ⟨w, zd_deg_ne_zero hd w⟩ + 2 * d * p.length := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton p v ih =>
    have hp' : ∀ u ∈ p, u.1 ∈ Z ∧ zdNbrs d u.1 ⊆ Z := fun u hu => hp u (List.mem_append_left _ hu)
    have hv := hp v (List.mem_append_right _ (List.mem_singleton_self v))
    rw [Digraph.toppleList_append, Digraph.toppleList_cons, Digraph.toppleList_nil,
      sum_sqNorm_topple hd _ v Z hv.1 hv.2, ih hp', List.length_append, List.length_singleton]
    push_cast
    ring

/-- The sandpile `n δ₀` is nonnegative. -/
theorem zdSandpile_single_nonneg (n : ℕ) : 0 ≤ zdSandpile (Pi.single (0 : Fin d → ℤ) (n : ℤ)) := by
  intro w
  simp only [Pi.zero_apply, zdSandpile, Pi.single_apply]
  split_ifs <;> omega

/-- Lines 460-462: every site `x ≠ 0` that topples holds no grains at the start and at least `2d` grains at its first
toppling, so it has received a grain from a neighbour `y` that toppled earlier: `y` first toppled before `x`. -/
theorem exists_earlier_nbr (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (x : Fin d → ℤ) (hx : x ∈ l.map Subtype.val)
    (hx0 : x ≠ 0) :
    ∃ y ∈ l.map Subtype.val, (zdGraph d).Adj x y ∧
      firstTopple (l.map Subtype.val) y < firstTopple (l.map Subtype.val) x := by
  set L := l.map Subtype.val with hL
  set k := firstTopple L x with hk
  have hkx : L[k]? = some x := getElem?_firstTopple hx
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
  rw [height_formula] at hun
  have hc0 : zdCnt (l.take k) x = 0 := by
    rw [zdCnt_eq_zero_iff, List.map_take]
    exact not_mem_take_firstTopple L x
  have hσ0 : zdSandpile (Pi.single (0 : Fin d → ℤ) (n : ℤ)) l[k] = 0 := by
    simp only [zdSandpile, Pi.single_apply, hlk, if_neg hx0]
  rw [hσ0, hlk, hc0, zd_deg] at hun
  push_cast at hun
  have hpos : ∃ y ∈ zdNbrs d x, 0 < zdCnt (l.take k) y := by
    by_contra hcon
    have : ∑ y ∈ zdNbrs d x, (zdCnt (l.take k) y : ℤ) ≤ 0 :=
      Finset.sum_nonpos fun y hy => by
        have : ¬ 0 < zdCnt (l.take k) y := fun h => hcon ⟨y, hy, h⟩
        omega
    nlinarith
  obtain ⟨y, hy, hy0⟩ := hpos
  rw [zdCnt_pos_iff, List.map_take] at hy0
  exact ⟨y, List.mem_of_mem_take hy0, mem_zdNbrs.1 hy, firstTopple_lt_of_mem_take hy0⟩

/-- Lines 459-464, the chain: "A site of `W` other than `0` starts with no grains, so before its first toppling it
receives a grain from a neighbor that has already toppled. Following such neighbors back, each step goes to a site that
first toppled strictly earlier, so the chain stops, and it can stop only at `0`." Hence, if a site `x` belongs to `W`
(the set of sites that topple), then `0` belongs to `W`: by strong induction on the first toppling time of `x`; a site
of `W` other than `0` has a neighbour in `W` that first toppled strictly earlier (`exists_earlier_nbr`, lines 460-462),
so the chain stops, and only at `0` (lines 462-464). -/
theorem chain_stops_at_zero (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (x : Fin d → ℤ) (hx : x ∈ l.map Subtype.val) :
    (0 : Fin d → ℤ) ∈ l.map Subtype.val := by
  suffices h : ∀ k, ∀ x ∈ l.map Subtype.val, firstTopple (l.map Subtype.val) x = k →
      (0 : Fin d → ℤ) ∈ l.map Subtype.val from h _ x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx hk
    by_cases hx0 : x = 0
    · subst hx0
      exact hx
    · obtain ⟨y, hyL, -, hlt⟩ := exists_earlier_nbr hd n l hl x hx hx0
      exact ih _ (hk ▸ hlt) y hyL rfl

/-- Lines 462-465: along a chain of such neighbours each site first toppled strictly earlier than the site before it,
so the chain ends at `0`, and every site of `W` (the set of sites that topple) is joined to `0` by a path in `W`. -/
theorem reachable_zero (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l)
    (h0 : (0 : Fin d → ℤ) ∈ (l.map Subtype.val).toFinset) (x : Fin d → ℤ)
    (hx : x ∈ (l.map Subtype.val).toFinset) :
    ((zdGraph d).induce ((l.map Subtype.val).toFinset : Set (Fin d → ℤ))).Reachable ⟨x, hx⟩ ⟨0, h0⟩ := by
  suffices h : ∀ k, ∀ x (hx : x ∈ (l.map Subtype.val).toFinset), firstTopple (l.map Subtype.val) x = k →
      ((zdGraph d).induce ((l.map Subtype.val).toFinset : Set (Fin d → ℤ))).Reachable ⟨x, hx⟩ ⟨0, h0⟩ from
    h _ x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx hk
    by_cases hx0 : x = 0
    · subst hx0
      exact SimpleGraph.Reachable.refl _
    · obtain ⟨y, hyL, hadj, hlt⟩ := exists_earlier_nbr hd n l hl x (List.mem_toFinset.1 hx) hx0
      have hyW : y ∈ (l.map Subtype.val).toFinset := List.mem_toFinset.2 hyL
      have h1 : ((zdGraph d).induce ((l.map Subtype.val).toFinset : Set (Fin d → ℤ))).Adj ⟨x, hx⟩ ⟨y, hyW⟩ :=
        hadj
      exact h1.reachable.trans (ih _ (hk ▸ hlt) y hyW rfl)

/-- Lines 465-466: every site of `W` is joined to `0` by a path in `W`, and in particular at least `|W| - 1` edges have
both endpoints in `W` (FILL: a connected graph on `|W|` vertices has at least `|W| - 1` edges, Mathlib's
`SimpleGraph.Connected.card_vert_le_card_edgeSet_add_one`, applied to the graph induced on `W`). -/
theorem card_le_card_edges_add_one (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l)
    (h0 : (0 : Fin d → ℤ) ∈ (l.map Subtype.val).toFinset) :
    (l.map Subtype.val).toFinset.card ≤
      ((l.map Subtype.val).toFinset.sym2.filter (· ∈ (zdGraph d).edgeSet)).card + 1 := by
  set W := (l.map Subtype.val).toFinset with hW
  have hconn : ((zdGraph d).induce (W : Set (Fin d → ℤ))).Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable _).2
      ⟨⟨0, h0⟩, fun w => (reachable_zero hd n l hl h0 w.1 w.2).symm⟩
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card ((zdGraph d).induce (W : Set (Fin d → ℤ))).edgeSet ≤
      Nat.card (W.sym2.filter (· ∈ (zdGraph d).edgeSet)) := by
    refine Nat.card_le_card_of_injective (fun e => ⟨Sym2.map Subtype.val e.1, ?_⟩) ?_
    · obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk, Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]
        exact ⟨⟨a.2, b.2⟩, (SimpleGraph.mem_edgeSet _).1 he⟩
    · intro e e' h
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  rw [Nat.card_eq_finsetCard] at h2
  have h3 : Nat.card (W : Set (Fin d → ℤ)) = W.card := Nat.card_eq_finsetCard W
  omega

/-- Line 466, "of the `n` grains" (FILL): the heights at the end of a legal sequence sum to `n` over every finite set
`Z` containing `0`, the sites that topple and their neighbours (conservation of grains, `zd_sum_laplacianZ`). -/
theorem sum_height_eq (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink) (Z : Finset (Fin d → ℤ))
    (hZ0 : (0 : Fin d → ℤ) ∈ Z) (hZ : ∀ y ∈ l.map Subtype.val, y ∈ Z ∧ ∀ z, (zd d).Adj y z → z ∈ Z) :
    ∑ x ∈ Z, (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩ = n := by
  have h : ∀ x ∈ Z, (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩ =
      (Pi.single (0 : Fin d → ℤ) (n : ℤ) : (Fin d → ℤ) → ℤ) x + (zd d).laplacianZ (fun y => (zdCnt l y : ℤ)) x := by
    intro x _
    rw [zd_toppleList_apply]
    rfl
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_pi_single', if_pos hZ0,
    zd_sum_laplacianZ _ Z, add_zero]
  intro y hy
  have hyL : y ∈ l.map Subtype.val := by
    by_contra hn
    exact hy (by rw [(zdCnt_eq_zero_iff l y).2 hn]; rfl)
  exact hZ y hyL

/-- Lines 467-469 (of `2b6269b`): every site `x` of `W` has `|x| ≤ n`, since a shortest path in `W` from `x` to `0` has at most
`|W| - 1 ≤ n` steps (FILL: `∑ᵢ |xᵢ|` is at most the number of steps of a path from `0` to `x`, `l1_le_walk`). -/
theorem l1_le_of_card_toppled_le (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l)
    (h0 : (0 : Fin d → ℤ) ∈ (l.map Subtype.val).toFinset)
    (hWcard : (((l.map Subtype.val).toFinset).card : ℤ) ≤ n + 1)
    (x : Fin d → ℤ) (hx : x ∈ (l.map Subtype.val).toFinset) : ∑ i, |x i| ≤ (n : ℤ) := by
  set W := (l.map Subtype.val).toFinset with hW
  obtain ⟨p, hp⟩ := (reachable_zero hd n l hl h0 x hx).exists_walk_length_eq_dist
  have hpath := (p.isPath_of_length_eq_dist hp).length_lt
  have hcard : Fintype.card (W : Set (Fin d → ℤ)) = W.card := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_eq_finsetCard W
  rw [hcard] at hpath
  have h := l1_le_walk (p.map (SimpleGraph.Embedding.induce (W : Set (Fin d → ℤ))).toHom)
  rw [SimpleGraph.Walk.length_map] at h
  have h' : ∑ i, |x i - (0 : Fin d → ℤ) i| ≤ (p.length : ℤ) := h
  simp only [Pi.zero_apply, sub_zero] at h'
  have : (p.length : ℤ) + 1 ≤ W.card := by exact_mod_cast hpath
  linarith

/-- Lines 469-470 (of `2b6269b`): every grain ends within distance `n + 1` of `0`: a site `z` holding grains at the end is in `W`
or is a neighbour of a site of `W` (`height_formula`), and `|y| ≤ n` on `W` (`hrad`). -/
theorem l1_le_of_toppleList_ne_zero (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hrad : ∀ x ∈ (l.map Subtype.val).toFinset, ∑ i, |x i| ≤ (n : ℤ)) (z : Fin d → ℤ)
    (hz : (zd d).toppleList (zdSandpile (Pi.single (0 : Fin d → ℤ) (n : ℤ))) l ⟨z, zd_deg_ne_zero hd z⟩ ≠ 0) :
    ∑ i, |z i| ≤ (n : ℤ) + 1 := by
  classical
  set σ₀ := zdSandpile (Pi.single (0 : Fin d → ℤ) (n : ℤ)) with hσ₀
  set W := (l.map Subtype.val).toFinset with hW
  by_cases hzW : z ∈ W
  · have := hrad z hzW
    linarith
  by_cases hz0 : z = 0
  · subst hz0
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero]
    positivity
  have hc : zdCnt l z = 0 := (zdCnt_eq_zero_iff l z).2 (fun h => hzW (List.mem_toFinset.2 h))
  rw [height_formula] at hz
  have hσz : σ₀ ⟨z, zd_deg_ne_zero hd z⟩ = 0 := by
    simp only [hσ₀, zdSandpile, Pi.single_apply, if_neg hz0]
  simp only [hσz, hc, Nat.cast_zero, mul_zero, sub_zero, zero_add] at hz
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hyW : y ∈ W := by
    refine List.mem_toFinset.2 ((zdCnt_pos_iff l y).1 ?_)
    have : (zdCnt l y : ℤ) ≠ 0 := hy0
    omega
  have hadj : ∑ i, |z i - y i| = 1 := (zd_adj_iff d z y).1 (mem_zdNbrs.1 hy)
  have htri : ∑ i, |z i| ≤ ∑ i, (|z i - y i| + |y i|) :=
    Finset.sum_le_sum fun i _ => by have := abs_sub_abs_le_abs_sub (z i) (y i); linarith
  rw [Finset.sum_add_distrib, hadj] at htri
  have := hrad y hyW
  linarith

/-- `t ≤ n(n+1)²/(2d)` (line 481), in the form `2d · t ≤ n(n+1)²`: every finite legal sequence from `n δ₀` has at most
`n(n+1)²/(2d)` topplings. Lines 459-481: with `W` the set of sites that topple, `|W| ≤ n + 1` by (i) and the path
argument, every site of `W` has `|x| ≤ n`, every grain ends within distance `n + 1` of `0`, so the second moment is at
most `n(n+1)²`, while it equals `2dt`. (FILL: distances are bounded by the `ℓ¹` norm, `|x|² ≤ (∑ᵢ |xᵢ|)²`, and
`∑ᵢ |xᵢ|` is at most the number of steps of a path from `0` to `x`, `l1_le_walk`.) -/
theorem two_mul_length_le (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) : 2 * d * l.length ≤ n * (n + 1) ^ 2 := by
  classical
  -- if `W` is empty, then no grain moves (FILL of lines 459-470)
  rcases eq_or_ne l [] with hnil | hne
  · simp [hnil]
  set σ₀ := zdSandpile (Pi.single (0 : Fin d → ℤ) (n : ℤ)) with hσ₀
  set W := (l.map Subtype.val).toFinset with hW
  -- `0 ∈ W`: the chain from a site of `W` (here the site of the first toppling) stops only at `0` (lines 459-464)
  have h0 : (0 : Fin d → ℤ) ∈ W :=
    List.mem_toFinset.2 (chain_stops_at_zero hd n l hl _ (List.mem_map_of_mem (List.head_mem hne)))
  let Z : Finset (Fin d → ℤ) := W ∪ W.biUnion (zdNbrs d) ∪ {0}
  have hWZ : ∀ y ∈ W, y ∈ Z ∧ zdNbrs d y ⊆ Z := by
    intro y hy
    refine ⟨by simp [Z, hy], fun z hz => ?_⟩
    simp only [Z, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inr ⟨y, hy, hz⟩)
  have hZ : ∀ y ∈ l.map Subtype.val, y ∈ Z ∧ ∀ z, (zd d).Adj y z → z ∈ Z := by
    intro y hy
    have h := hWZ y (List.mem_toFinset.2 hy)
    exact ⟨h.1, fun z hz => h.2 (mem_zdNbrs.2 hz)⟩
  have hZ0 : (0 : Fin d → ℤ) ∈ Z := by simp [Z]
  have hnn := Digraph.toppleList_nonneg (zd d) σ₀ l (zdSandpile_single_nonneg n) hl
  have hnn' : ∀ x : Fin d → ℤ, 0 ≤ (zd d).toppleList σ₀ l ⟨x, zd_deg_ne_zero hd x⟩ := fun x => hnn _
  have hsum := sum_height_eq hd n l Z hZ0 hZ
  -- `|W| ≤ n + 1` (lines 466-467)
  have hWcard : (W.card : ℤ) ≤ n + 1 := by
    have h1 := card_le_card_edges_add_one hd n l hl h0
    have h2 := edge_count_le hd σ₀ (zdSandpile_single_nonneg n) W l hl
      (fun x hx => (zdCnt_pos_iff l x).2 (List.mem_toFinset.1 hx))
    have h3 : ∑ x ∈ W, (zd d).toppleList σ₀ l ⟨x, zd_deg_ne_zero hd x⟩ ≤
        ∑ x ∈ Z, (zd d).toppleList σ₀ l ⟨x, zd_deg_ne_zero hd x⟩ :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => (hWZ y hy).1) (fun x _ _ => hnn' x)
    have h4 : (W.card : ℤ) ≤ ((W.sym2.filter (· ∈ (zdGraph d).edgeSet)).card : ℤ) + 1 := by exact_mod_cast h1
    linarith
  -- `|x| ≤ n` for `x ∈ W` (lines 467-469)
  have hrad : ∀ x ∈ W, ∑ i, |x i| ≤ (n : ℤ) := l1_le_of_card_toppled_le hd n l hl h0 hWcard
  -- every grain ends within distance `n + 1` of `0` (lines 469-470)
  have hfar : ∀ z : Fin d → ℤ, (zd d).toppleList σ₀ l ⟨z, zd_deg_ne_zero hd z⟩ ≠ 0 →
      ∑ i, |z i| ≤ (n : ℤ) + 1 := l1_le_of_toppleList_ne_zero hd n l hrad
  -- the second moment at the end is at most `n(n+1)²` (lines 475-478)
  have hupper : ∑ w ∈ Z, sqNorm w * (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩ ≤ n * ((n : ℤ) + 1) ^ 2 := by
    have hterm : ∀ w ∈ Z, sqNorm w * (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩ ≤
        ((n : ℤ) + 1) ^ 2 * (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩ := by
      intro w _
      by_cases hw : (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩ = 0
      · rw [hw]
        simp
      · have h1 := hfar w hw
        have h2 : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        have h3 : sqNorm w ≤ ((n : ℤ) + 1) ^ 2 :=
          (sqNorm_le_sq_l1 w).trans (pow_le_pow_left₀ h2 h1 2)
        exact mul_le_mul_of_nonneg_right h3 (hnn' w)
    calc ∑ w ∈ Z, sqNorm w * (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩
        ≤ ∑ w ∈ Z, ((n : ℤ) + 1) ^ 2 * (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩ :=
          Finset.sum_le_sum hterm
      _ = n * ((n : ℤ) + 1) ^ 2 := by rw [← Finset.mul_sum, hsum]; ring
  -- the second moment equals `2dt` (lines 473-478)
  have hmoment := sum_sqNorm_toppleList hd σ₀ Z l (fun v hv => hWZ v.1 (List.mem_toFinset.2 (List.mem_map_of_mem hv)))
  have hstart : ∑ w ∈ Z, sqNorm w * σ₀ ⟨w, zd_deg_ne_zero hd w⟩ = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : w = 0
    · rw [hw, sqNorm_zero, zero_mul]
    · simp only [hσ₀, zdSandpile, Pi.single_apply, if_neg hw, mul_zero]
  rw [hstart, zero_add] at hmoment
  have : ((2 * d * l.length : ℕ) : ℤ) ≤ ((n * (n + 1) ^ 2 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- `l.finite-source-topplings` (ii) as printed at `2b6269b` (statement line 435, proof lines 459-481 of that commit; at
`65beea4` line 435 bounds the length by `n^3/(2d)`: the successor is `finite_source_topplings_v2`, Book
`l_finite_source_topplings_v2`, and this statement is the second conjunct of its (ii)): every sequence of legal
topplings from `n δ₀` is finite: there is no infinite sequence of sites all of whose initial segments are legal. -/
theorem legal_topplings_finite (hd : 1 ≤ d) (n : ℕ) :
    ¬ ∃ s : ℕ → (zd d).NonSink, ∀ t, (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) ((List.range t).map s) := by
  rintro ⟨s, hs⟩
  have h := two_mul_length_le hd n _ (hs (n * (n + 1) ^ 2 + 1))
  rw [List.length_map, List.length_range] at h
  have h2 : 1 ≤ 2 * d := by omega
  have h3 : n * (n + 1) ^ 2 + 1 ≤ 2 * d * (n * (n + 1) ^ 2 + 1) := Nat.le_mul_of_pos_left _ h2
  omega

/-- `l.finite-source-topplings` (label line 426, statement lines 425-438, proof lines 440-483 at `65beea4`; part (ii) is here
in the form printed at `2b6269b`, "is finite"; the successor `finite_source_topplings_v2` (Book
`l_finite_source_topplings_v2`, book `65beea4` line 435) has it as the second conjunct of its (ii)): let `d ≥ 1` and
`n ≥ 1` and start the abelian sandpile on `ℤ^d` with `n` grains at `0` and no grains elsewhere. (i) If a finite legal
sequence topples every site of a finite set `A` at least once, then at its end the sites of `A` hold in total at least
as many grains as there are edges of `ℤ^d` with both endpoints in `A`. (ii) Every sequence of legal topplings is finite.
(iii) Two finite legal sequences that both end in stable sandpiles topple each site the same number of times. -/
theorem finite_source_topplings (hd : 1 ≤ d) (n : ℕ) (_hn : 1 ≤ n) :
    (∀ (A : Finset (Fin d → ℤ)) (l : List (zd d).NonSink),
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l → (∀ x ∈ A, 0 < zdCnt l x) →
        ((A.sym2.filter (· ∈ (zdGraph d).edgeSet)).card : ℤ) ≤
          ∑ x ∈ A, (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩) ∧
    (¬ ∃ s : ℕ → (zd d).NonSink, ∀ t, (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) ((List.range t).map s)) ∧
    ∀ l l' : List (zd d).NonSink,
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l →
      (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l) →
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l' →
      (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l') →
        ∀ x : Fin d → ℤ, zdCnt l x = zdCnt l' x :=
  ⟨fun A l hl hA => edge_count_le hd _ (zdSandpile_single_nonneg n) A l hl hA,
    legal_topplings_finite hd n,
    fun l l' hl hst hl' hst' => zdCnt_eq_of_isStable _ l l' hl hst hl' hst'⟩

/-! ### `l.finite-source-topplings` (ii) at book pin `65beea4`: length at most `n³/(2d)` (proof lines 459-466) -/

namespace FiniteSourceTopplings

/-- FILL (line 460, "of the `n` grains", and line 466, where the book counts the grains): at the end of a legal sequence
from `n δ₀` the sites of a finite set `S` hold in total at most `n` grains. The grains are conserved over a finite set
that contains `S`, `0`, the sites that topple and their neighbours (`sum_height_eq`), and no site holds a negative
number of grains (`Digraph.toppleList_nonneg`). -/
theorem sum_grains_le (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (S : Finset (Fin d → ℤ)) :
    ∑ x ∈ S, (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩ ≤ n := by
  classical
  set W := (l.map Subtype.val).toFinset with hW
  let Z : Finset (Fin d → ℤ) := S ∪ (W ∪ W.biUnion (zdNbrs d) ∪ {0})
  have hZ0 : (0 : Fin d → ℤ) ∈ Z := by simp [Z]
  have hZ : ∀ y ∈ l.map Subtype.val, y ∈ Z ∧ ∀ z, (zd d).Adj y z → z ∈ Z := by
    intro y hy
    have hyW : y ∈ W := List.mem_toFinset.2 hy
    refine ⟨by simp [Z, hyW], fun z hz => ?_⟩
    have hzn : z ∈ W.biUnion (zdNbrs d) := Finset.mem_biUnion.2 ⟨y, hyW, mem_zdNbrs.2 hz⟩
    simp [Z, hzn]
  have hnn := Digraph.toppleList_nonneg (zd d) _ l (zdSandpile_single_nonneg n) hl
  have hnn' : ∀ x : Fin d → ℤ, 0 ≤ (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩ :=
    fun x => hnn _
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => hnn' x)).trans_eq
    (sum_height_eq hd n l Z hZ0 hZ)

/-- Line 460, "Then `W` contains `0`", for `W` the set of sites that topple in a finite nonempty sequence of legal
topplings (lines 459-460). FILL (the book gives no reason at `65beea4`): a site of `W` other than `0` starts with no
grains, so a neighbour toppled before it; such a chain stops only at `0` (`chain_stops_at_zero`). -/
theorem zero_mem_toppled (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (hne : l ≠ []) :
    (0 : Fin d → ℤ) ∈ (l.map Subtype.val).toFinset :=
  List.mem_toFinset.2 (chain_stops_at_zero hd n l hl _ (List.mem_map_of_mem (List.head_mem hne)))

/-- Lines 460-461: "`W` contains `0` and is connected, so there are at least `|W| - 1` edges between nodes in `W`. By
(i), at least `|W| - 1` of the `n` grains end in `W`": the sites of `W` hold at the end at least `|W| - 1` grains. `W`
is connected by `reachable_zero` (FILL: the book gives no reason at `65beea4`; the chain of earlier neighbours), a
connected graph on `|W|` vertices has at least `|W| - 1` edges (`card_le_card_edges_add_one`), and (i) is
`edge_count_le` with `A = W`. -/
theorem card_toppled_le_sum_add_one (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (hne : l ≠ []) :
    (((l.map Subtype.val).toFinset.card : ℕ) : ℤ) ≤
      ∑ x ∈ (l.map Subtype.val).toFinset,
        (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩ + 1 := by
  have h0 := zero_mem_toppled hd n l hl hne
  have h1 := card_le_card_edges_add_one hd n l hl h0
  have h2 := edge_count_le hd _ (zdSandpile_single_nonneg n) (l.map Subtype.val).toFinset l hl
    (fun x hx => (zdCnt_pos_iff l x).2 (List.mem_toFinset.1 hx))
  have h3 : (((l.map Subtype.val).toFinset.card : ℕ) : ℤ) ≤
      (((l.map Subtype.val).toFinset.sym2.filter (· ∈ (zdGraph d).edgeSet)).card : ℤ) + 1 := by exact_mod_cast h1
  linarith

/-- Line 461: "Thus `|W| ≤ n + 1`": at least `|W| - 1` of the `n` grains end in `W` (`card_toppled_le_sum_add_one`), and
`W` holds at most `n` grains (`sum_grains_le`). -/
theorem toppled_card_le (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (hne : l ≠ []) :
    (l.map Subtype.val).toFinset.card ≤ n + 1 := by
  have h1 := card_toppled_le_sum_add_one hd n l hl hne
  have h2 := sum_grains_le hd n l hl (l.map Subtype.val).toFinset
  have h3 : (((l.map Subtype.val).toFinset.card : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h3

/-- Lines 461-462, the step from `|W|` to distances ("so every site of `W` is within distance `n` of `0`"): a site `x`
of `W` is joined to `0` inside the connected set `W`, and a shortest path in `W` from `x` to `0` has at most `|W| - 1`
steps, so `x` is within distance `|W| - 1` of `0`. FILL: the distance is bounded through the `ℓ¹` norm, `∑ᵢ |xᵢ|` being
at most the number of steps of a path from `x` to `0` (`l1_le_walk`). -/
theorem l1_add_one_le_card_toppled (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (hne : l ≠ [])
    (x : Fin d → ℤ) (hx : x ∈ (l.map Subtype.val).toFinset) :
    ∑ i, |x i| + 1 ≤ (((l.map Subtype.val).toFinset.card : ℕ) : ℤ) := by
  classical
  have h0 := zero_mem_toppled hd n l hl hne
  set W := (l.map Subtype.val).toFinset with hW
  obtain ⟨p, hp⟩ := (reachable_zero hd n l hl h0 x hx).exists_walk_length_eq_dist
  have hpath := (p.isPath_of_length_eq_dist hp).length_lt
  have hcard : Fintype.card (W : Set (Fin d → ℤ)) = W.card := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_eq_finsetCard W
  rw [hcard] at hpath
  have h := l1_le_walk (p.map (SimpleGraph.Embedding.induce (W : Set (Fin d → ℤ))).toHom)
  rw [SimpleGraph.Walk.length_map] at h
  have h' : ∑ i, |x i - (0 : Fin d → ℤ) i| ≤ (p.length : ℤ) := h
  simp only [Pi.zero_apply, sub_zero] at h'
  have h2 : (p.length : ℤ) + 1 ≤ W.card := by exact_mod_cast hpath
  linarith

/-- Lines 461-462: "Thus `|W| ≤ n + 1`, so every site of `W` is within distance `n` of `0`" (`toppled_card_le` and
`l1_add_one_le_card_toppled`). -/
theorem l1_le_of_mem_toppled (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (hne : l ≠ [])
    (x : Fin d → ℤ) (hx : x ∈ (l.map Subtype.val).toFinset) : ∑ i, |x i| ≤ (n : ℤ) := by
  have h1 := l1_add_one_le_card_toppled hd n l hl hne x hx
  have h2 : (((l.map Subtype.val).toFinset.card : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by
    exact_mod_cast toppled_card_le hd n l hl hne
  push_cast at h2
  linarith

/-- ROUTE DEVIATION (erratum E-075): first sentence of the correction of the printed step of line 466 (see
`two_mul_length_le_cube`), "Every grain lies in `W` or at a neighbour of `W`": a site `z` that holds a grain at the end
is in `W` or has a neighbour in `W`. The `n` grains start at `0 ∈ W`, and by the mass balance `eq:abelian-mass-balance`
(lines 415-418, `height_formula`) a site outside `W` other than `0` holds exactly the grains its neighbours sent, one
per toppling of a neighbour. -/
theorem grain_mem_or_nbr (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (hne : l ≠ []) (z : Fin d → ℤ)
    (hz : (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨z, zd_deg_ne_zero hd z⟩ ≠ 0) :
    z ∈ (l.map Subtype.val).toFinset ∨ ∃ y ∈ (l.map Subtype.val).toFinset, y ∈ zdNbrs d z := by
  have h0 := zero_mem_toppled hd n l hl hne
  by_cases hzW : z ∈ (l.map Subtype.val).toFinset
  · exact Or.inl hzW
  refine Or.inr ?_
  have hz0 : z ≠ 0 := fun h => hzW (h ▸ h0)
  have hc : zdCnt l z = 0 := (zdCnt_eq_zero_iff l z).2 (fun h => hzW (List.mem_toFinset.2 h))
  rw [height_formula] at hz
  have hσz : zdSandpile (Pi.single (0 : Fin d → ℤ) (n : ℤ)) ⟨z, zd_deg_ne_zero hd z⟩ = 0 := by
    simp only [zdSandpile, Pi.single_apply, if_neg hz0]
  simp only [hσz, hc, Nat.cast_zero, mul_zero, sub_zero, zero_add] at hz
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  refine ⟨y, List.mem_toFinset.2 ((zdCnt_pos_iff l y).1 ?_), hy⟩
  have hy1 : (zdCnt l y : ℤ) ≠ 0 := hy0
  omega

/-- ROUTE DEVIATION (erratum E-075): the correction of the printed step of line 466, continued, "hence within distance
`|W|` of `0`": a site of `W` is within distance `|W| - 1` of `0` (`l1_add_one_le_card_toppled`), and a neighbour of a
site of `W` is one step further. -/
theorem grain_l1_le_card (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (hne : l ≠ []) (z : Fin d → ℤ)
    (hz : (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨z, zd_deg_ne_zero hd z⟩ ≠ 0) :
    ∑ i, |z i| ≤ (((l.map Subtype.val).toFinset.card : ℕ) : ℤ) := by
  rcases grain_mem_or_nbr hd n l hl hne z hz with hzW | ⟨y, hyW, hy⟩
  · have h1 := l1_add_one_le_card_toppled hd n l hl hne z hzW
    linarith
  · have hadj : ∑ i, |z i - y i| = 1 := (zd_adj_iff d z y).1 (mem_zdNbrs.1 hy)
    have htri : ∑ i, |z i| ≤ ∑ i, (|z i - y i| + |y i|) :=
      Finset.sum_le_sum fun i _ => by have := abs_sub_abs_le_abs_sub (z i) (y i); linarith
    rw [Finset.sum_add_distrib, hadj] at htri
    have h1 := l1_add_one_le_card_toppled hd n l hl hne y hyW
    linarith

/-- ROUTE DEVIATION (erratum E-075): the correction of the printed step of line 466, the two cases, "If `|W| ≤ n` this
is at most `n`; if `|W| = n + 1`, then by (i) all `n` grains end in `W`, within distance `n`": every grain ends within
distance `n` of `0`. In the second case at least `|W| - 1 = n` grains end in `W` (`card_toppled_le_sum_add_one`, from
(i)), and a site outside `W` holding a grain would make more than `n` grains (`sum_grains_le`); the sites of `W` are
within distance `n` by lines 461-462 (`l1_le_of_mem_toppled`). -/
theorem grain_l1_le (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (hne : l ≠ []) (z : Fin d → ℤ)
    (hz : (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨z, zd_deg_ne_zero hd z⟩ ≠ 0) :
    ∑ i, |z i| ≤ (n : ℤ) := by
  classical
  have hcard := toppled_card_le hd n l hl hne
  rcases Nat.lt_or_ge (l.map Subtype.val).toFinset.card (n + 1) with hlt | hge
  · -- `|W| ≤ n`
    have h1 := grain_l1_le_card hd n l hl hne z hz
    have h2 : (((l.map Subtype.val).toFinset.card : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.1 hlt
    linarith
  · -- `|W| = n + 1`: by (i) all `n` grains end in `W`
    have hWn : (((l.map Subtype.val).toFinset.card : ℕ) : ℤ) = (n : ℤ) + 1 := by
      exact_mod_cast le_antisymm hcard hge
    have hzW : z ∈ (l.map Subtype.val).toFinset := by
      by_contra hzW
      have h1 := card_toppled_le_sum_add_one hd n l hl hne
      have h2 := sum_grains_le hd n l hl (insert z (l.map Subtype.val).toFinset)
      rw [Finset.sum_insert hzW] at h2
      have hnn := Digraph.toppleList_nonneg (zd d) _ l (zdSandpile_single_nonneg n) hl ⟨z, zd_deg_ne_zero hd z⟩
      rw [Pi.zero_apply] at hnn
      have h3 : (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨z, zd_deg_ne_zero hd z⟩ ≤ 0 := by linarith
      exact hz (le_antisymm h3 hnn)
    exact l1_le_of_mem_toppled hd n l hl hne z hzW

/-- ROUTE DEVIATION (erratum E-075): `chapter-divisible-zd-scaling.tex` at `65beea4`, line 466. Printed:
"Thus, `2dt = M_t = M_t - M_0 ≤ ∑_{w ∈ W} σ_t(w)|w|² ≤ n³`". The middle inequality does not hold:
`M_t = ∑_y |y|² σ_t(y)` also counts the grains at the neighbours of `W` that have not toppled. For `d = 1`, `n = 2`
and the one legal toppling at `0`: `σ_1 = δ_{-1} + δ_1`, `W = {0}`, `M_1 = 2 = 2dt` and `∑_{w ∈ W} σ_1(w)|w|² = 0`
(`second_moment_not_le_sum_toppled`). Replacement: "Every grain lies in `W` or at a neighbour of
`W`, hence within distance `|W|` of `0`. If `|W| ≤ n` this is at most `n`; if `|W| = n + 1`, then by (i) all `n` grains
end in `W`, within distance `n`. Thus `2dt = M_t - M_0 = M_t ≤ n · n² = n³`" (`grain_mem_or_nbr`, `grain_l1_le_card`,
`grain_l1_le`, and the last sentence here).

`l.finite-source-topplings` (ii) (statement line 435, proof lines 459-466) for a finite sequence, in the form
`2d · t ≤ n³`. Lines 464-466 as printed: `σ_t` is the sandpile after the `t` topplings `l`; since
`|x + e_i|² + |x - e_i|² - 2|x|² = 2` (`sqNorm_add_sub`), the second moments satisfy `M_s = M_{s-1} + 2d`
(`sum_sqNorm_topple`), so `M_t = M_0 + 2dt` (`sum_sqNorm_toppleList`), and `M_0 = 0`. Then the replacement: every grain
is within distance `n` of `0` (`grain_l1_le`) and there are `n` grains (`sum_grains_le`), so `M_t ≤ n · n²`. FILLs: the
sum over `ℤ^d` is taken over the finite set of the sites of `W` and their neighbours; `|y|² ≤ (∑ᵢ |yᵢ|)²`
(`sqNorm_le_sq_l1`); the empty sequence (`t = 0`; the book's `W` is for a nonempty sequence, line 460). -/
theorem two_mul_length_le_cube (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) : 2 * d * l.length ≤ n ^ 3 := by
  classical
  -- the empty sequence (FILL)
  rcases eq_or_ne l [] with hnil | hne
  · simp [hnil]
  set σ₀ := zdSandpile (Pi.single (0 : Fin d → ℤ) (n : ℤ)) with hσ₀
  set W := (l.map Subtype.val).toFinset with hW
  let Z : Finset (Fin d → ℤ) := W ∪ W.biUnion (zdNbrs d)
  have hWZ : ∀ v ∈ l, v.1 ∈ Z ∧ zdNbrs d v.1 ⊆ Z := by
    intro v hv
    have hvW : v.1 ∈ W := List.mem_toFinset.2 (List.mem_map_of_mem hv)
    exact ⟨Finset.mem_union_left _ hvW,
      fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v.1, hvW, hz⟩)⟩
  have hnn := Digraph.toppleList_nonneg (zd d) σ₀ l (zdSandpile_single_nonneg n) hl
  have hnn' : ∀ x : Fin d → ℤ, 0 ≤ (zd d).toppleList σ₀ l ⟨x, zd_deg_ne_zero hd x⟩ := fun x => hnn _
  -- `M_s = M_{s-1} + 2d` for every `s ∈ [1, t]`, so `M_t = M_0 + 2dt` (lines 465-466)
  have hmoment := sum_sqNorm_toppleList hd σ₀ Z l hWZ
  -- `M_0 = 0`: the `n` grains start at `0` (line 466, `M_t = M_t - M_0`)
  have hstart : ∑ w ∈ Z, sqNorm w * σ₀ ⟨w, zd_deg_ne_zero hd w⟩ = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : w = 0
    · rw [hw, sqNorm_zero, zero_mul]
    · simp only [hσ₀, zdSandpile, Pi.single_apply, if_neg hw, mul_zero]
  -- `M_t ≤ n · n² = n³`: each of the `n` grains is within distance `n` of `0` (the replacement of E-075)
  have hupper : ∑ w ∈ Z, sqNorm w * (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩ ≤ (n : ℤ) ^ 3 := by
    have hterm : ∀ w ∈ Z, sqNorm w * (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩ ≤
        (n : ℤ) ^ 2 * (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩ := by
      intro w _
      by_cases hw : (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩ = 0
      · rw [hw]
        simp
      · have h1 := grain_l1_le hd n l hl hne w hw
        have h2 : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        exact mul_le_mul_of_nonneg_right ((sqNorm_le_sq_l1 w).trans (pow_le_pow_left₀ h2 h1 2)) (hnn' w)
    calc ∑ w ∈ Z, sqNorm w * (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩
        ≤ ∑ w ∈ Z, (n : ℤ) ^ 2 * (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩ := Finset.sum_le_sum hterm
      _ = (n : ℤ) ^ 2 * ∑ w ∈ Z, (zd d).toppleList σ₀ l ⟨w, zd_deg_ne_zero hd w⟩ := by rw [Finset.mul_sum]
      _ ≤ (n : ℤ) ^ 2 * n := mul_le_mul_of_nonneg_left (sum_grains_le hd n l hl Z) (by positivity)
      _ = (n : ℤ) ^ 3 := by ring
  rw [hstart, zero_add] at hmoment
  have hfin : ((2 * d * l.length : ℕ) : ℤ) ≤ ((n ^ 3 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hfin

/-- The printed inequality of line 466, `M_t ≤ ∑_{w ∈ W} σ_t(w)|w|²`, does not hold (erratum E-075): start from
`n = 2d` grains at `0` and topple `0` once, a legal toppling. Then `W = {0}`, so `∑_{w ∈ W} σ_1(w)|w|² = 0` because
`|0|² = 0`, while `M_1 = M_0 + 2d = 2d > 0`. For `d = 1` this is the example `n = 2`, `σ_1 = δ_{-1} + δ_1`, of the
docstring of `two_mul_length_le_cube`. The second moment is the sum over any finite set `Z` containing `0` and its
neighbours. -/
theorem second_moment_not_le_sum_toppled (hd : 1 ≤ d) :
    ∃ l : List (zd d).NonSink, (zd d).IsLegal (zdSandpile (Pi.single 0 ((2 * d : ℕ) : ℤ))) l ∧
      ∀ Z : Finset (Fin d → ℤ), (∀ v ∈ l, v.1 ∈ Z ∧ zdNbrs d v.1 ⊆ Z) →
        ¬ (∑ w ∈ Z, sqNorm w *
              (zd d).toppleList (zdSandpile (Pi.single 0 ((2 * d : ℕ) : ℤ))) l ⟨w, zd_deg_ne_zero hd w⟩ ≤
            ∑ w ∈ (l.map Subtype.val).toFinset, sqNorm w *
              (zd d).toppleList (zdSandpile (Pi.single 0 ((2 * d : ℕ) : ℤ))) l ⟨w, zd_deg_ne_zero hd w⟩) := by
  classical
  refine ⟨[⟨0, zd_deg_ne_zero hd 0⟩], (Digraph.isLegal_cons _ _ _ _).2 ⟨?_, trivial⟩, fun Z hZ hle => ?_⟩
  · -- the toppling at `0` is legal: `0` holds `2d` grains
    unfold Digraph.IsUnstable
    simp only [zdSandpile, zd_deg, Pi.single_eq_same]
    exact le_rfl
  · have hmoment := sum_sqNorm_toppleList hd (zdSandpile (Pi.single 0 ((2 * d : ℕ) : ℤ))) Z _ hZ
    have hstart : ∑ w ∈ Z, sqNorm w *
        zdSandpile (Pi.single (0 : Fin d → ℤ) ((2 * d : ℕ) : ℤ)) ⟨w, zd_deg_ne_zero hd w⟩ = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : w = 0
      · rw [hw, sqNorm_zero, zero_mul]
      · simp only [zdSandpile, Pi.single_apply, if_neg hw, mul_zero]
    rw [hstart, zero_add] at hmoment
    rw [hmoment] at hle
    simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.sum_singleton, sqNorm_zero, zero_mul, List.length_singleton, Nat.cast_one, mul_one] at hle
    have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
    linarith

/-- `l.finite-source-topplings` (ii) (line 435, "Every sequence of legal topplings has length at most `n³/(2d)`") for an
infinite sequence: there is none. An infinite sequence all of whose initial segments are legal would have a legal
initial segment of length `n³ + 1`, longer than `n³/(2d)` (`two_mul_length_le_cube`). The book does not print this
step. -/
theorem no_infinite_legal_sequence (hd : 1 ≤ d) (n : ℕ) :
    ¬ ∃ s : ℕ → (zd d).NonSink, ∀ t, (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) ((List.range t).map s) := by
  rintro ⟨s, hs⟩
  have h := two_mul_length_le_cube hd n _ (hs (n ^ 3 + 1))
  rw [List.length_map, List.length_range] at h
  have h2 : 1 ≤ 2 * d := by omega
  have h3 : n ^ 3 + 1 ≤ 2 * d * (n ^ 3 + 1) := Nat.le_mul_of_pos_left _ h2
  omega

end FiniteSourceTopplings

/-- `l.finite-source-topplings` at book pin `65beea4` (label line 426, statement lines 425-438, proof lines 440-483):
let `d ≥ 1` and `n ≥ 1` and start the abelian sandpile on `ℤ^d` with `n` grains at `0` and no grains elsewhere. (i) If a
finite legal sequence topples every site of a finite set `A` at least once, then at its end the sites of `A` hold in
total at least as many grains as there are edges of `ℤ^d` with both endpoints in `A` (proof lines 441-448). (ii) Every
sequence of legal topplings has length at most `n³/(2d)` (line 435, proof lines 459-466): for a finite sequence
`FiniteSourceTopplings.two_mul_length_le_cube`, by the printed proof with the last step corrected (ROUTE DEVIATION (erratum E-075),
marked at the declarations of that step), and for an infinite sequence
`FiniteSourceTopplings.no_infinite_legal_sequence`. (iii) Two finite legal sequences that both end in stable sandpiles
topple each site the same number of times (line 436, proof lines 469-482). (i) and (iii) are unchanged from `2b6269b`:
the first and third parts of `finite_source_topplings`. -/
theorem finite_source_topplings_v2 (hd : 1 ≤ d) (n : ℕ) (hn : 1 ≤ n) :
    (∀ (A : Finset (Fin d → ℤ)) (l : List (zd d).NonSink),
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l → (∀ x ∈ A, 0 < zdCnt l x) →
        ((A.sym2.filter (· ∈ (zdGraph d).edgeSet)).card : ℤ) ≤
          ∑ x ∈ A, (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩) ∧
    ((∀ l : List (zd d).NonSink, (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l → 2 * d * l.length ≤ n ^ 3) ∧
      ¬ ∃ s : ℕ → (zd d).NonSink, ∀ t, (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) ((List.range t).map s)) ∧
    ∀ l l' : List (zd d).NonSink,
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l →
      (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l) →
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l' →
      (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l') →
        ∀ x : Fin d → ℤ, zdCnt l x = zdCnt l' x :=
  ⟨(finite_source_topplings hd n hn).1,
    ⟨fun l hl => FiniteSourceTopplings.two_mul_length_le_cube hd n l hl,
      FiniteSourceTopplings.no_infinite_legal_sequence hd n⟩,
    (finite_source_topplings hd n hn).2.2⟩

end Zd

end LaplacianGrowth.DivisibleScaling
