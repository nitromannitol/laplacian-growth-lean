import LaplacianGrowth.Sandpile.TopplingInfOften
import LaplacianGrowth.Sandpile.Explosive
import LaplacianGrowth.Sandpile.Toppling

/-!
# Parallel toppling dominates every finite legal toppling sequence, on a locally finite digraph

Exercise `x.parallel-dominates` of `chapter-sandpile.tex` (book pin `65beea4`, lines 2534-2542), on the route of its
solution (`chapter-solutions.tex`, lines 4237-4250): induction on the length of the legal sequence.

* `ParallelDominates.toppleList_le_parallelSandpile` (lines 4244-4248): if the parallel toppling odometer dominates and
  the two odometers agree at `v`, the height at `v` under parallel toppling is at least the height at `v` in the legal
  sequence.
* `ParallelDominates.exists_count_le` (lines 4238-4249): the induction.
* `ParallelDominates.exists_pos_of_mem`: every vertex toppled by the sequence is eventually toppled.
-/

namespace LaplacianGrowth.Digraph.ParallelDominates

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The comparison of heights (`chapter-solutions.tex`, lines 4244-4248): if the parallel toppling odometer at time `t`
dominates the odometer of the legal sequence `l` and the two agree at `v`, then, since it dominates at every in-neighbor
of `v`, with the edge multiplicities included, the height at `v` under parallel toppling is at least the height at `v`
after `l`. Local finiteness makes the sum over the in-neighbors finite. -/
theorem toppleList_le_parallelSandpile (hLF : G.IsLocallyFinite) (σ : G.Sandpile) (l : List G.NonSink) (t : ℕ)
    (hdom : ∀ w : G.NonSink, l.count w ≤ G.parallelToppleOdometer (G.toHeights σ) t w.1) (v : G.NonSink)
    (hv : l.count v = G.parallelToppleOdometer (G.toHeights σ) t v.1) :
    G.toppleList σ l v ≤ G.parallelSandpile (G.toHeights σ) t v.1 := by
  classical
  let F : Finset V := (finite_support_adj G (hLF v.1)).toFinset ∪ l.toFinset.image Subtype.val
  have hF : ∀ w, G.adj w v.1 ≠ 0 → w ∈ F := fun w hw =>
    Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hw)
  have hS : ∀ x ∈ l, x ∈ F.subtype (fun w => G.deg w ≠ 0) := fun x hx =>
    Finset.mem_subtype.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hx)))
  have h0 : G.toHeights σ v.1 = σ v := dif_pos v.2
  have hsum : ∑ x ∈ F.subtype (fun w => G.deg w ≠ 0), (l.count x : ℤ) * (G.adj x.1 v.1 : ℤ)
      ≤ ∑ w ∈ F, (G.parallelToppleOdometer (G.toHeights σ) t w : ℤ) * (G.adj w v.1 : ℤ) := by
    calc ∑ x ∈ F.subtype (fun w => G.deg w ≠ 0), (l.count x : ℤ) * (G.adj x.1 v.1 : ℤ)
        ≤ ∑ x ∈ F.subtype (fun w => G.deg w ≠ 0),
            (G.parallelToppleOdometer (G.toHeights σ) t x.1 : ℤ) * (G.adj x.1 v.1 : ℤ) :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast hdom x) (Nat.cast_nonneg _)
      _ = ∑ w ∈ F.filter (fun w => G.deg w ≠ 0),
            (G.parallelToppleOdometer (G.toHeights σ) t w : ℤ) * (G.adj w v.1 : ℤ) :=
          Finset.sum_subtype_eq_sum_filter
            (fun w => (G.parallelToppleOdometer (G.toHeights σ) t w : ℤ) * (G.adj w v.1 : ℤ))
      _ ≤ ∑ w ∈ F, (G.parallelToppleOdometer (G.toHeights σ) t w : ℤ) * (G.adj w v.1 : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hc : (l.count v : ℤ) = (G.parallelToppleOdometer (G.toHeights σ) t v.1 : ℤ) := by exact_mod_cast hv
  have e1 := toppleList_apply G σ l (F.subtype (fun w => G.deg w ≠ 0)) hS v
  have e2 := parallelSandpile_eq G (G.toHeights σ) v.1 F hF t
  rw [e1, e2, h0, hc]
  linarith

/-- The solution's induction on the length of the legal sequence (`chapter-solutions.tex`, lines 4238-4249): for every
finite legal toppling sequence from `σ`, some parallel toppling odometer `u_t` is at least its odometer. -/
theorem exists_count_le (hLF : G.IsLocallyFinite) (σ : G.Sandpile) :
    ∀ l : List G.NonSink, G.IsLegal σ l →
      ∃ t : ℕ, ∀ w : G.NonSink, l.count w ≤ G.parallelToppleOdometer (G.toHeights σ) t w.1 := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    exact ⟨0, fun w => by simp⟩
  | append_singleton l v ih =>
    intro hl
    obtain ⟨hl1, hl2⟩ := (isLegal_append G σ l [v]).1 hl
    obtain ⟨hunst, -⟩ := (isLegal_cons G _ v []).1 hl2
    have hunst' : (G.deg v.1 : ℤ) ≤ G.toppleList σ l v := hunst
    obtain ⟨t, ht⟩ := ih hl1
    have hone : List.count v [v] = 1 := by simp
    have hzero : ∀ w : G.NonSink, w ≠ v → List.count w [v] = 0 := fun w hw =>
      List.count_eq_zero.2 (by simp [hw])
    by_cases hlt : l.count v < G.parallelToppleOdometer (G.toHeights σ) t v.1
    · refine ⟨t, fun w => ?_⟩
      rw [List.count_append]
      by_cases hw : w = v
      · rw [hw, hone]
        omega
      · rw [hzero w hw]
        have := ht w
        omega
    · have heq : l.count v = G.parallelToppleOdometer (G.toHeights σ) t v.1 :=
        le_antisymm (ht v) (not_lt.1 hlt)
      have hh := toppleList_le_parallelSandpile G hLF σ l t ht v heq
      have hp : G.pInd (G.toHeights σ) t v.1 = 1 :=
        (unstableInd_eq_one_iff G _ _).2 ⟨Nat.pos_of_ne_zero v.2, le_trans hunst' hh⟩
      refine ⟨t + 1, fun w => ?_⟩
      rw [List.count_append, odometer_succ]
      by_cases hw : w = v
      · rw [hw, hone, hp]
        omega
      · rw [hzero w hw]
        have := ht w
        omega

/-- Every vertex toppled by a finite legal toppling sequence from `σ` is eventually toppled by the parallel toppling
procedure (`chapter-sandpile.tex`, lines 2540-2541). FILL: the solution does not treat this sentence apart; it
follows from `exists_count_le`, since a vertex of `l` has odometer at least `1`. -/
theorem exists_pos_of_mem (hLF : G.IsLocallyFinite) (σ : G.Sandpile) (l : List G.NonSink) (hl : G.IsLegal σ l)
    (v : G.NonSink) (hv : v ∈ l) : ∃ t : ℕ, 0 < G.parallelToppleOdometer (G.toHeights σ) t v.1 := by
  obtain ⟨t, ht⟩ := exists_count_le G hLF σ l hl
  exact ⟨t, lt_of_lt_of_le (List.count_pos_iff.2 hv) (ht v)⟩

end LaplacianGrowth.Digraph.ParallelDominates
