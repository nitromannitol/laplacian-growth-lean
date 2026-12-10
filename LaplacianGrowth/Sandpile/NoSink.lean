import LaplacianGrowth.Sandpile.NoSinkInfinite
import LaplacianGrowth.Sandpile.SimpleToMultigraph

/-!
# Fewer than `|E|` grains stabilize (`l.lemma:stabilize-finite-graph-no-sink` (a))
-/

open LaplacianGrowth

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- A sandpile that does not stabilize has an infinite legal toppling sequence (choose an unstable vertex at each step). -/
theorem exists_infinite_isLegal [Nonempty G.NonSink] (σ : G.Sandpile) (h : ¬ G.Stabilizes σ) :
    ∃ f : ℕ → G.NonSink, ∀ n, G.IsLegal σ ((List.range n).map f) := by
  classical
  -- a choice of an unstable vertex whenever one exists
  obtain ⟨g, hg⟩ : ∃ g : List G.NonSink → G.NonSink, ∀ ls : List G.NonSink,
      (∃ v, G.IsUnstable (G.toppleList σ ls) v) → G.IsUnstable (G.toppleList σ ls) (g ls) := by
    refine ⟨fun ls => if hex : ∃ v, G.IsUnstable (G.toppleList σ ls) v then hex.choose
      else Classical.arbitrary _, ?_⟩
    intro ls hls
    dsimp only
    rw [dif_pos hls]
    exact hls.choose_spec
  -- the greedy toppling sequence `L n`, with `L (n+1) = L n ++ [g (L n)]`
  obtain ⟨L, hL0, hLs⟩ : ∃ L : ℕ → List G.NonSink, L 0 = [] ∧ ∀ n, L (n + 1) = L n ++ [g (L n)] :=
    ⟨fun n => Nat.rec (motive := fun _ => List G.NonSink) [] (fun _ ls => ls ++ [g ls]) n, rfl, fun n => rfl⟩
  have hL : ∀ n, G.IsLegal σ (L n) := by
    intro n
    induction n with
    | zero => rw [hL0]; exact isLegal_nil G σ
    | succ n ih =>
      rw [hLs, isLegal_append]
      refine ⟨ih, ?_⟩
      -- `toppleList σ (L n)` is not stable, else `σ` would stabilize
      have hex : ∃ v, G.IsUnstable (G.toppleList σ (L n)) v := by
        by_contra hcon
        exact h ⟨L n, ih, fun v => not_le.1 (fun hv => hcon ⟨v, hv⟩)⟩
      exact (isLegal_cons G _ _ []).2 ⟨hg (L n) hex, isLegal_nil G _⟩
  have hmap : ∀ n, (List.range n).map (fun k => g (L k)) = L n := by
    intro n
    induction n with
    | zero => simp [hL0]
    | succ n ih => rw [List.range_succ, List.map_append, ih, hLs]; simp
  refine ⟨fun n => g (L n), fun n => ?_⟩
  rw [hmap n]
  exact hL n

end LaplacianGrowth.Digraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- `l.lemma:stabilize-finite-graph-no-sink` (a), book (pin `65beea4`) lines 485-490, as printed: "We prove the
contrapositive. Suppose `σ₀` does not stabilize, and fix a maximal toppling sequence [`exists_infinite_isLegal`], so by
Lemma `l.lemma:stabilize-dichot` every vertex topples [`infinite_setOf_eq_of_isLegal`]. Consider the first time that each
vertex has toppled at least once [a prefix in which every vertex occurs]. Every edge has an endpoint that has toppled by
then, so by Lemma `l.toppled-edges` with `S = ∅` [`encard_edges_toppled_le_toMultigraph`, which applies the library
`Multigraph.encard_edges_toppled_le` to `H` as a multigraph with no sink], we have `|E| ≤ N`." -/
theorem stabilizes_of_sum_lt (hc : H.Connected) (h2 : 2 ≤ Fintype.card V) (σ₀ : H.toDigraph.Sandpile) (hσ₀ : 0 ≤ σ₀)
    (h : ∑ v, σ₀ v < H.edgeFinset.card) : H.toDigraph.Stabilizes σ₀ := by
  -- the contrapositive: `σ₀` does not stabilize
  by_contra hns
  obtain ⟨v0⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card V)
  haveI : Nonempty H.toDigraph.NonSink := ⟨⟨v0, H.toDigraph_deg_ne_zero hc h2 v0⟩⟩
  -- a maximal (here infinite) legal toppling sequence
  obtain ⟨f, hf⟩ := LaplacianGrowth.Digraph.exists_infinite_isLegal H.toDigraph σ₀ hns
  -- by `l.lemma:stabilize-dichot`, every vertex topples
  have hocc : ∀ v : H.toDigraph.NonSink, ∃ k, f k = v := fun v =>
    (infinite_setOf_eq_of_isLegal H hc h2 σ₀ hσ₀ f hf v).nonempty
  choose k hk using hocc
  -- a time by which each vertex has toppled at least once
  have hcov : ∀ v : H.toDigraph.NonSink, v ∈ (List.range (Finset.univ.sup k + 1)).map f := fun v =>
    List.mem_map.2 ⟨k v, List.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := k) (Finset.mem_univ v))), hk v⟩
  have hl := hf (Finset.univ.sup k + 1)
  -- every edge has an endpoint that has toppled by then
  have hall : {e : H.edgeSet | ∃ v ∈ (List.range (Finset.univ.sup k + 1)).map f, v.1 ∈ e.1} = Set.univ := by
    refine Set.eq_univ_of_forall fun e => ?_
    obtain ⟨e, he⟩ := e
    induction e with
    | h a b => exact ⟨⟨a, H.toDigraph_deg_ne_zero hc h2 a⟩, hcov _, Sym2.mem_mk_left a b⟩
  -- `l.toppled-edges` with `S = ∅`
  have key := H.encard_edges_toppled_le_toMultigraph σ₀ hσ₀ _ hl
  rw [hall, Set.encard_univ, ENat.card_eq_coe_fintype_card, ← H.edgeFinset_card] at key
  have hle : H.edgeFinset.card ≤ (∑ v, σ₀ v).toNat := by exact_mod_cast key
  have hN : 0 ≤ ∑ v, σ₀ v := Finset.sum_nonneg fun v _ => hσ₀ v
  omega

end SimpleGraph
