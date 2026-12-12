import LaplacianGrowth.Sandpile.LeastAction

/-!
# Toppling by a finitely supported odometer, and the least action corollary

Library form of `c.corollary:least-action-principle` (`chapter-sandpile.tex`, line 1268).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- A finitely supported `g` is the odometer of a list. -/
theorem exists_list_count (g : G.NonSink → ℕ) (hg : (Function.support g).Finite) :
    ∃ l : List G.NonSink, ∀ v, l.count v = g v := by
  have key : ∀ S : Finset G.NonSink, ∃ l : List G.NonSink,
      ∀ v, l.count v = if v ∈ S then g v else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨[], fun v => by simp⟩
    | insert a S ha ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨List.replicate (g a) a ++ l, fun v => ?_⟩
      rw [List.count_append, hl v, List.count_replicate]
      by_cases hv : v = a
      · subst hv
        simp [ha]
      · have hva : (a : V) ≠ (v : V) := fun h => hv (Subtype.ext h).symm
        simp [hva, hv]
  obtain ⟨l, hl⟩ := key hg.toFinset
  refine ⟨l, fun v => ?_⟩
  rw [hl v]
  by_cases h : v ∈ hg.toFinset
  · simp [h]
  · have h0 : g v = 0 := by
      by_contra hne
      exact h (hg.mem_toFinset.2 (Function.mem_support.2 hne))
    simp [h, h0]

/-- Toppling by the odometer of `l` is toppling the list `l`. -/
theorem toppleBy_count (σ : G.Sandpile) (l : List G.NonSink) :
    G.toppleBy σ (fun v => l.count v) = G.toppleList σ l := by
  funext w
  have hsub : Function.support (fun v : G.NonSink => ((l.count v : ℕ) : ℤ) * G.adj v w) ⊆ ↑l.toFinset := by
    intro v hv
    rw [Finset.mem_coe, List.mem_toFinset]
    rw [Function.mem_support] at hv
    by_contra hvl
    apply hv
    simp [List.count_eq_zero.2 hvl]
  rw [toppleList_apply G σ l l.toFinset (fun x hx => List.mem_toFinset.2 hx) w]
  simp only [toppleBy]
  rw [finsum_eq_sum_of_support_subset _ hsub]

/-- If `σ + gL` is stable (`toppleBy σ g`), every legal toppling sequence from `σ` has odometer at most `g`. -/
theorem odometer_le_of_isStable_toppleBy (σ : G.Sandpile) (g : G.NonSink → ℕ) (hg : (Function.support g).Finite)
    (hst : G.IsStable (G.toppleBy σ g)) (ys : List G.NonSink) (hys : G.IsLegal σ ys) (v : G.NonSink) :
    G.odometer ys v ≤ g v := by
  obtain ⟨l, hl⟩ := G.exists_list_count g hg
  have hgl : G.toppleBy σ g = G.toppleList σ l := by
    have hfun : g = fun v => l.count v := funext fun v => (hl v).symm
    rw [hfun]
    exact G.toppleBy_count σ l
  have hst' : G.IsStable (G.toppleList σ l) := by
    rw [← hgl]
    exact hst
  have hle := G.count_le_of_isStable_of_isLegal σ l ys hst' hys v
  show ys.count v ≤ g v
  rw [← hl v]
  exact hle

/-- If `σ + gL` is stable (`toppleBy σ g`), there is no infinite legal toppling sequence from `σ`. -/
theorem not_exists_infinite_legal (σ : G.Sandpile) (g : G.NonSink → ℕ) (hg : (Function.support g).Finite)
    (hst : G.IsStable (G.toppleBy σ g)) :
    ¬ ∃ f : ℕ → G.NonSink, ∀ n, G.IsLegal σ ((List.range n).map f) := by
  rintro ⟨f, hf⟩
  set S := ∑ v ∈ hg.toFinset, g v with hS
  set L := (List.range (S + 1)).map f with hLdef
  have hleg : G.IsLegal σ L := hf (S + 1)
  have hlen : L.length = S + 1 := by simp [hLdef]
  have hcnt : ∀ v, L.count v ≤ g v := fun v => G.odometer_le_of_isStable_toppleBy σ g hg hst L hleg v
  have hsub : L.toFinset ⊆ hg.toFinset := by
    intro v hv
    rw [List.mem_toFinset] at hv
    rw [Set.Finite.mem_toFinset]
    by_contra hvg
    have h0 : g v = 0 := by simpa [Function.mem_support] using hvg
    have hpos : 0 < L.count v := List.count_pos_iff.2 hv
    have := hcnt v
    omega
  -- `l.count` in the statements uses the BEq of `Subtype`; the Mathlib length lemma uses `instBEqOfDecidableEq`.
  have count_bridge : ∀ (a : G.NonSink) (M : List G.NonSink),
      M.count a = @List.count G.NonSink instBEqOfDecidableEq a M := by
    intro a M
    have hb : ∀ x : G.NonSink, (x == a) = decide (x = a) := by
      intro x
      rw [Bool.eq_iff_iff]
      simp [Subtype.ext_iff]
    unfold List.count
    congr 1
    funext x
    exact hb x
  have hsum0 : L.length = ∑ v ∈ L.toFinset, L.count v := by
    have h1 : ∑ v ∈ L.toFinset, L.count v = ∑ v ∈ L.toFinset, @List.count G.NonSink instBEqOfDecidableEq v L :=
      Finset.sum_congr rfl (fun v _ => count_bridge v L)
    rw [h1]
    exact (List.sum_toFinset_count_eq_length L).symm
  have hsum : L.length ≤ S := by
    calc L.length = ∑ v ∈ L.toFinset, L.count v := hsum0
      _ ≤ ∑ v ∈ L.toFinset, g v := Finset.sum_le_sum fun v _ => hcnt v
      _ ≤ ∑ v ∈ hg.toFinset, g v := Finset.sum_le_sum_of_subset hsub
      _ = S := hS.symm
  omega

end LaplacianGrowth.Digraph
