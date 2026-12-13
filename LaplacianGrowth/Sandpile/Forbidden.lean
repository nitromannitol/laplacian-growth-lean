import LaplacianGrowth.Sandpile.Accessible
import LaplacianGrowth.Sandpile.Burning

/-!
# Recurrent sandpiles have no forbidden subconfiguration

The first step of the proof of `l.burn` (`chapter-sandpile.tex`, lines 1105-1117 at 65beea4); it uses only a global sink.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Toppling a last vertex `x` raises the height of every `v ≠ x` by `adj x v`. -/
theorem toppleList_append_single_apply_ne (η : G.Sandpile) (pre : List G.NonSink) (x v : G.NonSink) (h : v ≠ x) :
    G.toppleList η (pre ++ [x]) v = G.toppleList η pre v + (G.adj x v : ℤ) := by
  rw [toppleList_append, toppleList_cons, toppleList_nil, topple_apply, if_neg h, sub_zero]

/-- Toppling a last vertex `x` leaves `x` with `adj x x - deg x` more grains. -/
theorem toppleList_append_single_apply_self (η : G.Sandpile) (pre : List G.NonSink) (x : G.NonSink) :
    G.toppleList η (pre ++ [x]) x = G.toppleList η pre x + (G.adj x x : ℤ) - (G.deg x : ℤ) := by
  rw [toppleList_append, toppleList_cons, toppleList_nil, topple_apply, if_pos rfl]

/-- If every vertex of `A` occurs in the legal list `l` from `η`, some `v ∈ A` ends with at least `∑ u ∈ A, adj u v`
grains: the vertex of `A` whose last toppling comes first. -/
theorem exists_mem_le_toppleList (η : G.Sandpile) (l : List G.NonSink) (hl : G.IsLegal η l) (A : Finset G.NonSink)
    (hA : A.Nonempty) (hAl : ∀ v ∈ A, v ∈ l) :
    ∃ v ∈ A, ∑ u ∈ A, (G.adj u v : ℤ) ≤ G.toppleList η l v := by
  induction l using List.reverseRecOn generalizing A with
  | nil =>
    obtain ⟨v, hv⟩ := hA
    exact absurd (hAl v hv) (by simp)
  | append_singleton pre x ih =>
    obtain ⟨hpre, hx⟩ := (isLegal_append G η pre [x]).1 hl
    obtain ⟨hunst, -⟩ := (isLegal_cons G _ x []).1 hx
    have hunst' : (G.deg x : ℤ) ≤ G.toppleList η pre x := hunst
    -- every vertex of `A.erase x` occurs in `pre`
    have hB : ∀ v ∈ A.erase x, v ∈ pre := by
      intro v hv
      obtain ⟨hvx, hvA⟩ := Finset.mem_erase.1 hv
      rcases List.mem_append.1 (hAl v hvA) with h | h
      · exact h
      · exact absurd (List.mem_singleton.1 h) hvx
    by_cases hB' : (A.erase x).Nonempty
    · obtain ⟨v, hvB, hle⟩ := ih hpre (A.erase x) hB' hB
      have hvx : v ≠ x := (Finset.mem_erase.1 hvB).1
      refine ⟨v, Finset.mem_of_mem_erase hvB, ?_⟩
      rw [toppleList_append_single_apply_ne G η pre x v hvx]
      by_cases hxA : x ∈ A
      · have hsplit : (G.adj x v : ℤ) + ∑ u ∈ A.erase x, (G.adj u v : ℤ) = ∑ u ∈ A, (G.adj u v : ℤ) :=
          Finset.add_sum_erase A (fun u => (G.adj u v : ℤ)) hxA
        linarith
      · rw [Finset.erase_eq_of_notMem hxA] at hle
        have : (0 : ℤ) ≤ G.adj x v := Nat.cast_nonneg _
        linarith
    · have hBe : A.erase x = ∅ := Finset.not_nonempty_iff_eq_empty.1 hB'
      have hxA : x ∈ A := by
        obtain ⟨v, hv⟩ := hA
        by_contra hxA
        exact hB' ⟨v, Finset.mem_erase.2 ⟨fun h => hxA (h ▸ hv), hv⟩⟩
      refine ⟨x, hxA, ?_⟩
      have hsum : ∑ u ∈ A, (G.adj u x : ℤ) = (G.adj x x : ℤ) := by
        have hsplit : (G.adj x x : ℤ) + ∑ u ∈ A.erase x, (G.adj u x : ℤ) = ∑ u ∈ A, (G.adj u x : ℤ) :=
          Finset.add_sum_erase A (fun u => (G.adj u x : ℤ)) hxA
        rw [hBe, Finset.sum_empty, add_zero] at hsplit
        exact hsplit.symm
      rw [hsum, toppleList_append_single_apply_self G η pre x]
      linarith

theorem not_hasForbidden_of_isRecurrent [Fintype G.NonSink] {σ : G.Sandpile} (hσ : G.IsRecurrent σ) :
    ¬ G.HasForbidden σ := by
  rintro ⟨A, hA, hlt⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : G.Sandpile, δ = fun v : G.NonSink => (G.deg v : ℤ) := ⟨_, rfl⟩
  have hδv : ∀ v : G.NonSink, δ v = (G.deg v : ℤ) := fun v => by rw [hδdef]
  -- `σ` is accessible, so `σ` is reached from `δ` by adding `β ≥ 0` and then a legal toppling sequence `l`
  obtain ⟨β, hβ, l, hl, heq⟩ := exists_of_reflTransGen G (hσ.2 δ)
  -- every non-sink vertex topples: otherwise its height never drops below `deg v`, contradicting stability
  have hall : ∀ v : G.NonSink, v ∈ l := by
    intro v
    by_contra hv
    have hcount : l.count v = 0 := List.count_eq_zero.2 hv
    have h := toppleList_apply G (δ + β) l Finset.univ (fun x _ => Finset.mem_univ x) v
    rw [heq, hcount] at h
    simp only [Nat.cast_zero, zero_mul, sub_zero, Pi.add_apply] at h
    have hnonneg : (0 : ℤ) ≤ ∑ x ∈ Finset.univ, (l.count x : ℤ) * (G.adj x v : ℤ) :=
      Finset.sum_nonneg (fun x _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hβv : (0 : ℤ) ≤ β v := Pi.le_def.1 hβ v
    have hstab : σ v < (G.deg v : ℤ) := hσ.1 v
    linarith [hδv v]
  obtain ⟨v, hvA, hle⟩ := exists_mem_le_toppleList G (δ + β) l hl A hA (fun v _ => hall v)
  rw [heq] at hle
  exact absurd (hlt v hvA) (not_lt.2 hle)

end LaplacianGrowth.Digraph
