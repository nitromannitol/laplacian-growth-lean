import LaplacianGrowth.Sandpile.Burning
import LaplacianGrowth.Sandpile.Toppling

/-!
# The height formula of the burning algorithm (`eq:burn-height`)

`chapter-sandpile.tex`, lines 1126-1150: starting from `σ + β` with `σ` stable, no vertex topples twice, and after toppling
a set `T` once each, the height at `v` is `σ v + deg v · 1_U(v) - indeg_U(v)` where `U` is the complement of `T`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

omit [Fintype V] in
/-- A vertex of out-degree zero has no out-edges. -/
theorem adj_eq_zero_of_deg_eq_zero {u : V} (h : G.deg u = 0) (v : V) : G.adj u v = 0 := by
  unfold Digraph.adj
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ _
  have := i.isLt
  omega

/-- Sinks have no out-edges, so the in-degree is a sum over the non-sink vertices. -/
theorem indeg_eq_sum_nonSink (v : V) : (G.indeg v : ℤ) = ∑ u : G.NonSink, (G.adj u v : ℤ) := by
  unfold Digraph.indeg
  push_cast
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u => G.deg u ≠ 0)]
  have hz : ∑ i : {x // ¬ (G.deg x ≠ 0)}, (G.adj i v : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [adj_eq_zero_of_deg_eq_zero G (not_not.mp i.2)]
    simp
  rw [hz, add_zero]

/-- `eq:burn-height`, for a list without repetition. -/
theorem toppleList_burnVec_apply (σ : G.Sandpile) (l : List G.NonSink) (hl : l.Nodup) (v : G.NonSink) :
    G.toppleList (σ + G.burnVec) l v =
      σ v + (if v ∈ l then 0 else (G.deg v : ℤ)) - ∑ u ∈ Finset.univ.filter (· ∉ l), (G.adj u v : ℤ) := by
  rw [toppleList_apply G (σ + G.burnVec) l Finset.univ (fun x _ => Finset.mem_univ x) v]
  have hc : ∀ x : G.NonSink, (l.count x : ℤ) = if x ∈ l then 1 else 0 := by
    intro x
    split_ifs with hx
    · exact_mod_cast List.count_eq_one_of_mem hl hx
    · exact_mod_cast List.count_eq_zero_of_not_mem hx
  have hI := indeg_eq_sum_nonSink G v
  have hburn : (σ + G.burnVec) v = σ v + (G.deg v : ℤ) - ∑ x : G.NonSink, (G.adj x v : ℤ) := by
    show σ v + ((G.deg v : ℤ) - G.indeg v) = _
    rw [hI]
    ring
  have hA : ∑ x ∈ Finset.univ, (l.count x : ℤ) * (G.adj x v : ℤ) =
      ∑ x ∈ Finset.univ.filter (· ∈ l), (G.adj x v : ℤ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    rw [hc x]
    split_ifs <;> simp
  have hB : (l.count v : ℤ) * (G.deg v : ℤ) = if v ∈ l then (G.deg v : ℤ) else 0 := by
    rw [hc v]
    split_ifs <;> simp
  have hsplit : ∑ x ∈ Finset.univ.filter (· ∈ l), (G.adj x v : ℤ) +
      ∑ x ∈ Finset.univ.filter (· ∉ l), (G.adj x v : ℤ) = ∑ x : G.NonSink, (G.adj x v : ℤ) :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [hburn, hA, hB]
  split_ifs with hv <;> linarith

/-- From `σ + β` with `σ` stable, a legal toppling sequence never repeats a vertex. -/
theorem nodup_of_isLegal_burnVec {σ : G.Sandpile} (hσ : G.IsStable σ) (l : List G.NonSink)
    (hl : G.IsLegal (σ + G.burnVec) l) : l.Nodup := by
  revert hl
  induction l using List.reverseRecOn with
  | nil => intro _; exact List.nodup_nil
  | append_singleton pre x ih =>
    intro hl
    rw [isLegal_append] at hl
    obtain ⟨hpre, hx⟩ := hl
    have hpreN : pre.Nodup := ih hpre
    have hxU : G.IsUnstable (G.toppleList (σ + G.burnVec) pre) x :=
      ((isLegal_cons _ _ _ _).mp hx).1
    have hxU' : (G.deg x : ℤ) ≤ G.toppleList (σ + G.burnVec) pre x := hxU
    have hxpre : x ∉ pre := by
      intro hmem
      have hh := toppleList_burnVec_apply G σ pre hpreN x
      rw [if_pos hmem] at hh
      have hsum : 0 ≤ ∑ u ∈ Finset.univ.filter (· ∉ pre), (G.adj u x : ℤ) :=
        Finset.sum_nonneg (fun u _ => by positivity)
      have hs : σ x < G.deg x := hσ x
      linarith
    refine List.nodup_append.mpr ⟨hpreN, List.nodup_singleton x, ?_⟩
    intro a ha b hb heq
    rw [List.mem_singleton] at hb
    subst hb
    subst heq
    exact hxpre ha

end LaplacianGrowth.Digraph
