import LaplacianGrowth.Sandpile.Group

/-!
# `chapter-sandpile.tex`: the example `E.hu`

`completeDigraph3Sink` has the body of the Book-level `Statement.completeDigraph3Sink` (a library file cannot import a
Book file; the two are identified by unfolding). In `E_hu_v2` the book's `L'` (`Statement.reducedLaplacian`, the
abbreviation `-rLap`) is written out.
-/

namespace LaplacianGrowth.SandpileExamples

open LaplacianGrowth Digraph

/-- The complete digraph on three vertices with vertex `0` made into a sink by deleting its two out-edges (the body of
`Statement.completeDigraph3Sink`). -/
def completeDigraph3Sink : Digraph (Fin 3) where
  deg v := if v = 0 then 0 else 2
  head v i := v.succAbove ⟨i.1, lt_of_lt_of_le i.2 (by split_ifs <;> omega)⟩

/-- Step 2: the reduced Laplacian is `2` on the diagonal and `-1` off it. -/
theorem hu_rLap : ∀ v w : completeDigraph3Sink.NonSink,
    completeDigraph3Sink.rLap v w = if v = w then 2 else -1 := by
  decide

/-- Step 3: the zero sandpile is stable. -/
theorem hu_stable0 : completeDigraph3Sink.IsStable 0 := by
  unfold Digraph.IsStable
  decide

/-- Step 3: the sandpile with one grain at each vertex is stable. -/
theorem hu_stable1 : completeDigraph3Sink.IsStable (fun _ => 1) := by
  unfold Digraph.IsStable
  decide

/-- Step 4: the sandpiles `0` and `1` are distinct. -/
theorem hu_ne : (0 : completeDigraph3Sink.Sandpile) ≠ (fun _ => 1) := by
  decide

/-- Step 5: the column sums of the reduced Laplacian are all `2 - 1 = 1`. -/
theorem hu_colsum : (fun w => ∑ v, completeDigraph3Sink.rLap v w) = (fun _ => (1 : ℤ)) := by
  decide

/-- Step 6: `0` and `1` lie in the same class, since their difference is the sum of the rows of `Δ'`, which lies in
`ℤ^{n-1} Δ'` (the image of the all-ones vector). -/
theorem hu_class :
    (QuotientAddGroup.mk 0 : completeDigraph3Sink.SandpileGroup) = QuotientAddGroup.mk (fun _ => 1) := by
  rw [QuotientAddGroup.eq, neg_zero, zero_add]
  simp only [Digraph.rowLattice, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
  refine ⟨fun _ => 1, ?_⟩
  funext w
  have hw : ∑ v, completeDigraph3Sink.rLap v w = 1 := congrFun hu_colsum w
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, one_mul]
  exact hw

/-- `E.hu`. -/
theorem E_hu :
    (∀ v w : completeDigraph3Sink.NonSink, completeDigraph3Sink.rLap v w = if v = w then 2 else -1) ∧
    completeDigraph3Sink.IsStable 0 ∧ completeDigraph3Sink.IsStable (fun _ => 1) ∧
    (0 : completeDigraph3Sink.Sandpile) ≠ (fun _ => 1) ∧
    (fun w => ∑ v, completeDigraph3Sink.rLap v w) = (fun _ => (1 : ℤ)) ∧
    (QuotientAddGroup.mk 0 : completeDigraph3Sink.SandpileGroup) = QuotientAddGroup.mk (fun _ => 1) :=
  ⟨hu_rLap, hu_stable0, hu_stable1, hu_ne, hu_colsum, hu_class⟩

/-- `E.hu` at book pin `65beea4`, in the book's sign: `L' = -rLap`. -/
theorem E_hu_v2 :
    (∀ v w : completeDigraph3Sink.NonSink, (-completeDigraph3Sink.rLap) v w = if v = w then -2 else 1) ∧
    completeDigraph3Sink.IsStable 0 ∧ completeDigraph3Sink.IsStable (fun _ => 1) ∧
    (0 : completeDigraph3Sink.Sandpile) ≠ (fun _ => 1) ∧
    (fun w => (0 : completeDigraph3Sink.Sandpile) w - ∑ v, (-completeDigraph3Sink.rLap) v w) = (fun _ => (1 : ℤ)) ∧
    (QuotientAddGroup.mk 0 : completeDigraph3Sink.SandpileGroup) = QuotientAddGroup.mk (fun _ => 1) := by
  refine ⟨fun v w => ?_, hu_stable0, hu_stable1, hu_ne, ?_, hu_class⟩
  · rw [Matrix.neg_apply, hu_rLap v w]
    split_ifs <;> rfl
  · funext w
    have h := congrFun hu_colsum w
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib, Pi.zero_apply, zero_sub, neg_neg]
    exact h

end LaplacianGrowth.SandpileExamples
