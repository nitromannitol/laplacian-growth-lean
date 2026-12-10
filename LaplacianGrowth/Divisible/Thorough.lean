import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Graph.Distance
import LaplacianGrowth.Graph.Eulerian

/-!
# Thorough toppling sequences exist

`divisible-foundations.tex` (book pin `65beea4`), lines 81-82: "Thorough toppling sequences exist, since `V` is countable
(it is connected and locally finite)."
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- The vertices reached from `u` by a directed path of length exactly `n` form a finite set (induction on `n`, with
the start vertex generalized: a first step goes to one of the `deg u` heads of `u`). -/
theorem divThor_finite_reachesIn (n : ℕ) : ∀ u : V, {y | G.ReachesIn n u y}.Finite := by
  induction n with
  | zero =>
    intro u
    refine (Set.finite_singleton u).subset ?_
    intro y hy
    have hy' : G.ReachesIn 0 u y := hy
    cases hy'
    exact Set.mem_singleton _
  | succ n ih =>
    intro u
    refine (Set.finite_iUnion (fun i : Fin (G.deg u) => ih (G.head u i))).subset ?_
    intro y hy
    have hy' : G.ReachesIn (n + 1) u y := hy
    cases hy' with
    | step h hrest =>
      obtain ⟨i, rfl⟩ := h
      exact Set.mem_iUnion.2 ⟨i, hrest⟩

omit [DecidableEq V] in
/-- A strongly connected digraph (finite out-degrees) has countably many vertices: those reachable from one vertex in `n`
steps form a finite set for each `n`. -/
theorem countable_of_isStronglyConnected (hc : G.IsStronglyConnected) : Countable V := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · infer_instance
  · have hcov : (Set.univ : Set V) ⊆ ⋃ n, {y | G.ReachesIn n o y} := by
      intro y _
      obtain ⟨n, hn⟩ := (G.reaches_iff_exists_reachesIn).1 (hc o y)
      exact Set.mem_iUnion.2 ⟨n, hn⟩
    exact Set.countable_univ_iff.1
      (Set.Countable.mono hcov
        (Set.countable_iUnion fun n => (divThor_finite_reachesIn G n o).countable))

omit [DecidableEq V] in
/-- Every vertex of a countable nonempty type occurs infinitely often in some sequence. -/
theorem exists_isThorough [Countable V] [Nonempty V] : ∃ v : ℕ → V, IsThorough v := by
  obtain ⟨e, he⟩ := exists_surjective_nat V
  refine ⟨fun k => e (Nat.unpair k).1, ?_⟩
  intro x
  obtain ⟨n, hn⟩ := he x
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => Nat.pair n k) ?_ ?_
  · intro a b hab
    have h' : Nat.pair n a = Nat.pair n b := hab
    exact (Nat.pair_eq_pair.1 h').2
  · intro k
    show e (Nat.unpair (Nat.pair n k)).1 = x
    rw [Nat.unpair_pair]
    exact hn

end LaplacianGrowth.Digraph
