import LaplacianGrowth.Graph.UndirectedLemmas
import LaplacianGrowth.Sandpile.Stabilization

/-!
# In an infinite legal sequence every vertex topples infinitely often (`l.lemma:stabilize-dichot` (b))
-/

open LaplacianGrowth

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- If every occurrence of `v` in `f` is at a position `< B`, then `v` occurs at most `B` times in each prefix.
(Stated with `BEq`, not `DecidableEq`, so that its `List.count` is the one used in the main theorem.) -/
theorem count_map_range_le {α : Type*} [BEq α] [LawfulBEq α] (f : ℕ → α) (v : α) (B : ℕ)
    (hB : ∀ k, f k = v → k < B) (n : ℕ) : ((List.range n).map f).count v ≤ B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append]
    by_cases hv : f n = v
    · have hnB := hB n hv
      have hle : ((List.range n).map f).count v ≤ n := by
        simpa using List.count_le_length (a := v) (l := (List.range n).map f)
      simp [hv]
      omega
    · simp [hv]
      exact ih

/-- The counts of the entries of a prefix add up to its length. -/
theorem sum_count_map_range {α : Type*} [Fintype α] [BEq α] [LawfulBEq α] (f : ℕ → α) (n : ℕ) :
    ∑ u, ((List.range n).map f).count u = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hone : ∑ u, ([f n] : List α).count u = 1 := by
      rw [Finset.sum_eq_single (f n)]
      · exact List.count_singleton_self
      · intro b _ hb
        rw [List.count_singleton, if_neg (fun h => hb (beq_iff_eq.1 h).symm)]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.count_append,
      Finset.sum_add_distrib, ih, hone]

/-- `chapter-sandpile.tex` (book `65beea4`) lines 417-419, proof of `l.lemma:stabilize-dichot` (b): "since the number
of grains is conserved and legal topplings keep every height nonnegative, `w` topples infinitely often". Here: legal
topplings from `σ₀ ≥ 0` keep every height nonnegative (`toppleList_nonneg`) and conserve the total (`sum_topple`), so
every height is at most the total number of grains. -/
theorem infinite_setOf_eq_of_isLegal (hc : H.Connected) (h2 : 2 ≤ Fintype.card V) (σ₀ : H.toDigraph.Sandpile)
    (hσ₀ : 0 ≤ σ₀) (f : ℕ → H.toDigraph.NonSink) (hf : ∀ n, H.toDigraph.IsLegal σ₀ ((List.range n).map f))
    (v : H.toDigraph.NonSink) : {n | f n = v}.Infinite := by
  have hne : ∀ a : V, H.toDigraph.deg a ≠ 0 := fun a => H.toDigraph_deg_ne_zero hc h2 a
  -- total mass `N`
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ∑ w, σ₀ w := ⟨_, rfl⟩
  -- sum of heights is conserved along any list
  have hsum_list : ∀ (l : List H.toDigraph.NonSink) (σ : H.toDigraph.Sandpile),
      ∑ w, H.toDigraph.toppleList σ l w = ∑ w, σ w := by
    intro l
    induction l with
    | nil => intro σ; simp
    | cons x l ih =>
      intro σ
      rw [LaplacianGrowth.Digraph.toppleList_cons, ih, H.sum_topple hc h2 σ x]
  -- heights stay nonnegative and are at most `N`
  have hnn : ∀ (n : ℕ) (w : H.toDigraph.NonSink), 0 ≤ H.toDigraph.toppleList σ₀ ((List.range n).map f) w :=
    fun n w => Pi.le_def.1 (H.toDigraph.toppleList_nonneg σ₀ _ hσ₀ (hf n)) w
  have hle : ∀ (n : ℕ) (w : H.toDigraph.NonSink), H.toDigraph.toppleList σ₀ ((List.range n).map f) w ≤ N := by
    intro n w
    have hsumn := hsum_list ((List.range n).map f) σ₀
    rw [← hN] at hsumn
    calc H.toDigraph.toppleList σ₀ ((List.range n).map f) w
        ≤ ∑ x, H.toDigraph.toppleList σ₀ ((List.range n).map f) x :=
          Finset.single_le_sum (f := fun x => H.toDigraph.toppleList σ₀ ((List.range n).map f) x)
            (fun x _ => hnn n x) (Finset.mem_univ w)
      _ = N := hsumn
  -- one step of the height formula: an edge `u ~ w` gives `c_u ≤ N + deg w * c_w`
  have hstep : ∀ (n : ℕ) (u w : H.toDigraph.NonSink), H.Adj u.1 w.1 →
      (((List.range n).map f).count u : ℤ) ≤ N + (H.toDigraph.deg w.1 : ℤ) * (((List.range n).map f).count w : ℤ) := by
    intro n u w huw
    have hw := H.toDigraph.toppleList_apply σ₀ ((List.range n).map f) Finset.univ
      (fun x _ => Finset.mem_univ x) w
    have hadj1 : (H.toDigraph.adj u.1 w.1 : ℤ) = 1 := by simp [H.toDigraph_adj, huw]
    have hS : (((List.range n).map f).count u : ℤ) * (H.toDigraph.adj u.1 w.1 : ℤ) ≤
        ∑ x ∈ Finset.univ, (((List.range n).map f).count x : ℤ) * (H.toDigraph.adj x.1 w.1 : ℤ) :=
      Finset.single_le_sum
        (f := fun x : H.toDigraph.NonSink => (((List.range n).map f).count x : ℤ) * (H.toDigraph.adj x.1 w.1 : ℤ))
        (fun x _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ u)
    rw [hadj1, mul_one] at hS
    have hσw : 0 ≤ σ₀ w := Pi.le_def.1 hσ₀ w
    have hbd := hle n w
    linarith
  -- some vertex is unbounded: otherwise the counts sum to a bounded number
  have hex : ∃ u : H.toDigraph.NonSink, ∀ M : ℕ, ∃ n, M ≤ ((List.range n).map f).count u := by
    by_contra hcon
    push Not at hcon
    choose M hM using hcon
    have hlt : ∑ u, ((List.range (∑ u, M u)).map f).count u < ∑ u, M u :=
      Finset.sum_lt_sum_of_nonempty ⟨f 0, Finset.mem_univ _⟩ (fun u _ => hM u (∑ u, M u))
    rw [sum_count_map_range f (∑ u, M u)] at hlt
    exact lt_irrefl _ hlt
  -- unboundedness passes along an edge
  have hstepU : ∀ (a a' : V), H.Adj a a' →
      (∀ M : ℕ, ∃ n, M ≤ ((List.range n).map f).count ⟨a, hne a⟩) →
      ∀ M : ℕ, ∃ n, M ≤ ((List.range n).map f).count ⟨a', hne a'⟩ := by
    intro a a' had U M
    have hdeg : (0 : ℤ) < (H.toDigraph.deg a' : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (hne a')
    obtain ⟨n, hn⟩ := U (N + (H.toDigraph.deg a' : ℤ) * M).toNat
    refine ⟨n, ?_⟩
    have h1 : ((N + (H.toDigraph.deg a' : ℤ) * M).toNat : ℤ) ≤ (((List.range n).map f).count ⟨a, hne a⟩ : ℤ) := by
      exact_mod_cast hn
    have h2' := Int.self_le_toNat (N + (H.toDigraph.deg a' : ℤ) * M)
    have h3 : (((List.range n).map f).count ⟨a, hne a⟩ : ℤ) ≤
        N + (H.toDigraph.deg a' : ℤ) * (((List.range n).map f).count ⟨a', hne a'⟩ : ℤ) :=
      hstep n ⟨a, hne a⟩ ⟨a', hne a'⟩ had
    have h4 : (H.toDigraph.deg a' : ℤ) * M ≤
        (H.toDigraph.deg a' : ℤ) * (((List.range n).map f).count ⟨a', hne a'⟩ : ℤ) := by
      linarith
    have h5 : (M : ℤ) ≤ (((List.range n).map f).count ⟨a', hne a'⟩ : ℤ) :=
      le_of_mul_le_mul_left h4 hdeg
    exact_mod_cast h5
  -- ... and therefore along any walk, hence to every vertex (the graph is connected)
  have hwalk : ∀ (a b : V) (p : H.Walk a b),
      (∀ M : ℕ, ∃ n, M ≤ ((List.range n).map f).count ⟨a, hne a⟩) →
      ∀ M : ℕ, ∃ n, M ≤ ((List.range n).map f).count ⟨b, hne b⟩ := by
    intro a b p
    induction p with
    | nil => exact fun U => U
    | cons had p ih => exact fun U => ih (hstepU _ _ had U)
  obtain ⟨u₀, hu₀⟩ := hex
  have hall : ∀ M : ℕ, ∃ n, M ≤ ((List.range n).map f).count v := by
    obtain ⟨p⟩ := hc.preconnected u₀.1 v.1
    exact hwalk u₀.1 v.1 p hu₀
  -- a bounded set of times would bound the count of `v` in every prefix
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hbd : ∀ k, f k = v → k < B + 1 := fun k hk =>
    Nat.lt_succ_of_le (hB (show k ∈ {n : ℕ | f n = v} from hk))
  obtain ⟨n, hn⟩ := hall (B + 2)
  have := count_map_range_le f v (B + 1) hbd n
  omega

end SimpleGraph
