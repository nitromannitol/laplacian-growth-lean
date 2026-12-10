import LaplacianGrowth.Sandpile.Toppling

/-!
# The least action principle for sandpiles

Library form of `l.lemma:lap` and `l.toppling-sequence-comparison` (`chapter-sandpile.tex`): a legal toppling sequence
topples each vertex at most as often as any toppling sequence (legal or not) that ends stable.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The count form of the least action principle: if `xs` ends at a stable sandpile and `ys` is legal, both from `σ`,
then each vertex occurs in `ys` at most as often as in `xs`. -/
theorem count_le_of_isStable_of_isLegal (σ : G.Sandpile)
    (xs ys : List G.NonSink) (hst : G.IsStable (G.toppleList σ xs)) (hleg : G.IsLegal σ ys) :
    ∀ v, ys.count v ≤ xs.count v := by
  revert hleg
  induction ys using List.reverseRecOn with
  | nil => intro _ v; simp
  | append_singleton pre y ih =>
    intro hleg
    obtain ⟨hpre_leg, hy_leg⟩ := (isLegal_append G σ pre [y]).1 hleg
    have hpre : ∀ v, pre.count v ≤ xs.count v := ih hpre_leg
    have hun : G.IsUnstable (G.toppleList σ pre) y := ((isLegal_cons G _ y []).1 hy_leg).1
    have hlt : pre.count y < xs.count y := by
      by_contra hcon
      have hge : xs.count y ≤ pre.count y := by omega
      have heq : pre.count y = xs.count y := le_antisymm (hpre y) hge
      have hSpre : ∀ x ∈ pre, x ∈ (xs ++ pre).toFinset := fun x hx => by simp [hx]
      have hSxs : ∀ x ∈ xs, x ∈ (xs ++ pre).toFinset := fun x hx => by simp [hx]
      have h1 := toppleList_apply G σ pre _ hSpre y
      have h2 := toppleList_apply G σ xs _ hSxs y
      have hsum : ∑ x ∈ (xs ++ pre).toFinset, (pre.count x : ℤ) * G.adj x y
          ≤ ∑ x ∈ (xs ++ pre).toFinset, (xs.count x : ℤ) * G.adj x y := by
        apply Finset.sum_le_sum
        intro x _
        have hx : (pre.count x : ℤ) ≤ xs.count x := by exact_mod_cast hpre x
        have hadj : (0 : ℤ) ≤ G.adj x y := by positivity
        exact mul_le_mul_of_nonneg_right hx hadj
      have hprod : (pre.count y : ℤ) * G.deg y = (xs.count y : ℤ) * G.deg y := by
        rw [show (pre.count y : ℤ) = xs.count y from by exact_mod_cast heq]
      have hst_y := hst y
      have hun' : (G.deg y : ℤ) ≤ G.toppleList σ pre y := hun
      linarith
    intro w
    rw [List.count_append]
    by_cases hw : w = y
    · rw [hw, List.count_singleton_self]
      omega
    · have hz : [y].count w = 0 := List.count_eq_zero.2 (fun h => hw (List.mem_singleton.1 h))
      have hpw := hpre w
      omega

/-- Least action principle: a legal sequence is a permutation of a subsequence of any sequence that ends stable. -/
theorem subperm_of_isStable_of_isLegal (σ : G.Sandpile) (xs ys : List G.NonSink)
    (hst : G.IsStable (G.toppleList σ xs)) (hleg : G.IsLegal σ ys) : ys.Subperm xs := by
  rw [List.subperm_ext_iff]
  exact fun x _ => G.count_le_of_isStable_of_isLegal σ xs ys hst hleg x

/-- Abelian property: two legal sequences that both end stable topple each vertex equally often. -/
theorem odometer_eq_of_isLegal_of_isStable (σ : G.Sandpile) (xs ys : List G.NonSink) (hxs : G.IsLegal σ xs)
    (hys : G.IsLegal σ ys) (hstx : G.IsStable (G.toppleList σ xs)) (hsty : G.IsStable (G.toppleList σ ys))
    (v : G.NonSink) : G.odometer ys v = G.odometer xs v :=
  le_antisymm (G.count_le_of_isStable_of_isLegal σ xs ys hstx hys v)
    (G.count_le_of_isStable_of_isLegal σ ys xs hsty hxs v)

end LaplacianGrowth.Digraph
