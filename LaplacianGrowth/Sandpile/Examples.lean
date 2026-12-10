import LaplacianGrowth.Sandpile.Group

/-!
# `chapter-sandpile.tex`: the example `E.complete-graph`

The complete digraph on three vertices: three grains at a vertex stabilize in one toppling, four grains never stabilize.
`completeDigraph3` and `grainsAt` have the bodies of the Book-level `Statement.completeDigraph3` and
`Statement.grainsAt` (a library file cannot import a Book file; the two are identified by unfolding).
-/

namespace LaplacianGrowth.SandpileExamples

open LaplacianGrowth Digraph

/-- The complete digraph on three vertices without self-loops: the two out-edges of `v` go to the other two vertices
(the body of `Statement.completeDigraph3`). -/
def completeDigraph3 : Digraph (Fin 3) where
  deg _ := 2
  head v i := v.succAbove i

/-- The sandpile on `completeDigraph3` with `k` grains at `v` and none elsewhere (the body of `Statement.grainsAt`). -/
def grainsAt (v : Fin 3) (k : ℤ) : completeDigraph3.Sandpile := fun w => if w.1 = v then k else 0

/-- Step 1: the adjacency numbers of the complete digraph on three vertices. -/
theorem adj3 (i j : Fin 3) : completeDigraph3.adj i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Step 1: every vertex has out-degree two. -/
theorem deg3 (i : Fin 3) : completeDigraph3.deg i = 2 := rfl

/-- The non-sink vertices of `completeDigraph3`, as elements of the subtype. -/
def ns3 (i : Fin 3) : completeDigraph3.NonSink := ⟨i, by simp [deg3]⟩

/-- The total number of grains on the three vertices. -/
def total3 (σ : completeDigraph3.Sandpile) : ℤ := σ (ns3 0) + σ (ns3 1) + σ (ns3 2)

/-- Step 2: three grains at `v` stabilize in one toppling at `v`. -/
theorem three_grains_stabilize (v : Fin 3) :
    ∃ x : completeDigraph3.NonSink, completeDigraph3.IsLegal (grainsAt v 3) [x] ∧
      completeDigraph3.IsStable (completeDigraph3.toppleList (grainsAt v 3) [x]) := by
  refine ⟨ns3 v, ?_, ?_⟩
  · simp only [Digraph.IsLegal, and_true]
    simp [Digraph.IsUnstable, grainsAt, ns3, deg3]
  · simp only [Digraph.IsStable]
    fin_cases v <;> decide

/-- Equality of the non-sink vertices is equality of their indices. -/
theorem ns3_inj (i j : Fin 3) : ns3 i = ns3 j ↔ i = j :=
  ⟨fun h => congrArg Subtype.val h, fun h => h ▸ rfl⟩

/-- The underlying vertex of `ns3 i` is `i`. -/
theorem ns3_val (i : Fin 3) : (ns3 i).1 = i := rfl

/-- Step 3: the effect of toppling `ns3 i` at `ns3 j`. -/
theorem topple_ns (σ : completeDigraph3.Sandpile) (i j : Fin 3) :
    completeDigraph3.topple σ (ns3 i) (ns3 j) =
      σ (ns3 j) + (if i = j then 0 else 1) - (if j = i then 2 else 0) := by
  simp [Digraph.topple, adj3, deg3, ns3_inj, ns3_val]

/-- Step 3: toppling keeps the total number of grains, since there are no sinks. -/
theorem total3_topple_fin (σ : completeDigraph3.Sandpile) (i : Fin 3) :
    total3 (completeDigraph3.topple σ (ns3 i)) = total3 σ := by
  simp only [total3, topple_ns]
  fin_cases i <;> simp <;> ring

/-- Step 3: toppling keeps the total number of grains, since there are no sinks. -/
theorem total3_topple (σ : completeDigraph3.Sandpile) (x : completeDigraph3.NonSink) :
    total3 (completeDigraph3.topple σ x) = total3 σ :=
  total3_topple_fin σ x.1

/-- Step 3: a legal toppling keeps the sandpile nonnegative. -/
theorem topple3_nonneg (σ : completeDigraph3.Sandpile) (x : completeDigraph3.NonSink)
    (hσ : ∀ w, 0 ≤ σ w) (hx : completeDigraph3.IsUnstable σ x) (w : completeDigraph3.NonSink) :
    0 ≤ completeDigraph3.topple σ x w := by
  have h2 : (2 : ℤ) ≤ σ x := by simpa [Digraph.IsUnstable, deg3] using hx
  have h0 := hσ w
  by_cases hwx : w = x
  · subst hwx
    simp [Digraph.topple, adj3, deg3]
    omega
  · have hne : (x : Fin 3) ≠ w := fun h => hwx (Subtype.ext h.symm)
    simp [Digraph.topple, adj3, deg3, hwx, hne]
    omega

/-- Step 3: along any legal toppling sequence the total is preserved and the sandpile stays nonnegative. -/
theorem toppleList3_inv (l : List completeDigraph3.NonSink) :
    ∀ σ : completeDigraph3.Sandpile, completeDigraph3.IsLegal σ l → total3 σ = 4 → (∀ w, 0 ≤ σ w) →
      total3 (completeDigraph3.toppleList σ l) = 4 ∧ ∀ w, 0 ≤ completeDigraph3.toppleList σ l w := by
  induction l with
  | nil => intro σ _ h4 hσ; exact ⟨h4, hσ⟩
  | cons x l ih =>
    intro σ hleg h4 hσ
    obtain ⟨hx, hl⟩ := hleg
    have hT := ih (completeDigraph3.topple σ x) hl (by rw [total3_topple]; exact h4)
      (topple3_nonneg σ x hσ hx)
    exact hT

/-- Step 3: four grains at `v` never stabilize. -/
theorem grainsAt4_not_stabilizes (v : Fin 3) : ¬ completeDigraph3.Stabilizes (grainsAt v 4) := by
  rintro ⟨l, hl, hs⟩
  have h4 : total3 (grainsAt v 4) = 4 := by
    fin_cases v <;> decide
  have hnn : ∀ w, 0 ≤ grainsAt v 4 w := by
    intro w
    unfold grainsAt
    split_ifs <;> norm_num
  obtain ⟨hT, hN⟩ := toppleList3_inv l (grainsAt v 4) hl h4 hnn
  have b0 : completeDigraph3.toppleList (grainsAt v 4) l (ns3 0) < 2 := hs (ns3 0)
  have b1 : completeDigraph3.toppleList (grainsAt v 4) l (ns3 1) < 2 := hs (ns3 1)
  have b2 : completeDigraph3.toppleList (grainsAt v 4) l (ns3 2) < 2 := hs (ns3 2)
  have n0 := hN (ns3 0)
  have n1 := hN (ns3 1)
  have n2 := hN (ns3 2)
  unfold total3 at hT
  omega

/-- `E.complete-graph`. -/
theorem E_complete_graph :
    ∀ v : Fin 3,
      (∃ x, completeDigraph3.IsLegal (grainsAt v 3) [x] ∧
        completeDigraph3.IsStable (completeDigraph3.toppleList (grainsAt v 3) [x])) ∧
      ¬ completeDigraph3.Stabilizes (grainsAt v 4) := by
  intro v
  exact ⟨three_grains_stabilize v, grainsAt4_not_stabilizes v⟩

end LaplacianGrowth.SandpileExamples
