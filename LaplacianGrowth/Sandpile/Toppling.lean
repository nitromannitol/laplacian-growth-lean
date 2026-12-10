import LaplacianGrowth.Sandpile.Basic

/-!
# Toppling sequences

Append lemmas and the height formula `σ - uΔ` (`chapter-sandpile.tex`, the paragraph before `l.lemma:lap`).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

@[simp] theorem toppleList_nil (σ : G.Sandpile) : G.toppleList σ [] = σ := rfl

@[simp] theorem toppleList_cons (σ : G.Sandpile) (v : G.NonSink) (l : List G.NonSink) :
    G.toppleList σ (v :: l) = G.toppleList (G.topple σ v) l := rfl

theorem topple_apply (σ : G.Sandpile) (v w : G.NonSink) :
    G.topple σ v w = σ w + G.adj v w - if w = v then (G.deg v : ℤ) else 0 := rfl

theorem toppleList_append (σ : G.Sandpile) (l₁ l₂ : List G.NonSink) :
    G.toppleList σ (l₁ ++ l₂) = G.toppleList (G.toppleList σ l₁) l₂ := by
  unfold toppleList
  exact List.foldl_append

@[simp] theorem isLegal_nil (σ : G.Sandpile) : G.IsLegal σ [] := trivial

@[simp] theorem isLegal_cons (σ : G.Sandpile) (v : G.NonSink) (l : List G.NonSink) :
    G.IsLegal σ (v :: l) ↔ G.IsUnstable σ v ∧ G.IsLegal (G.topple σ v) l := Iff.rfl

theorem isLegal_append (σ : G.Sandpile) (l₁ l₂ : List G.NonSink) :
    G.IsLegal σ (l₁ ++ l₂) ↔ G.IsLegal σ l₁ ∧ G.IsLegal (G.toppleList σ l₁) l₂ := by
  induction l₁ generalizing σ with
  | nil => simp
  | cons v l ih => simp [ih, and_assoc]

theorem count_cons_int (x v : G.NonSink) (l : List G.NonSink) :
    ((v :: l).count x : ℤ) = (l.count x : ℤ) + if x = v then 1 else 0 := by
  by_cases h : x = v
  · subst h; simp
  · have h' : ¬ v = x := fun e => h e.symm
    simp [h, h']

/-- Height formula: toppling the list `l` from `σ` gives `σ - uΔ` with `u` the odometer of `l`. The sum runs over any
finset `S` that contains every vertex of `l`. -/
theorem toppleList_apply (σ : G.Sandpile) (l : List G.NonSink) (S : Finset G.NonSink) (hS : ∀ x ∈ l, x ∈ S)
    (w : G.NonSink) :
    G.toppleList σ l w = σ w + ∑ x ∈ S, (l.count x : ℤ) * G.adj x w - (l.count w : ℤ) * G.deg w := by
  revert hS
  induction l generalizing σ with
  | nil => intro _; simp
  | cons v l ih =>
    intro hS
    have hS' : ∀ x ∈ l, x ∈ S := fun x hx => hS x (by simp [hx])
    have hvS : v ∈ S := hS v (by simp)
    rw [toppleList_cons, ih (G.topple σ v) hS', topple_apply]
    simp only [count_cons_int, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos hvS]
    by_cases hwv : w = v
    · subst hwv
      simp
      ring
    · simp [hwv]
      ring

end LaplacianGrowth.Digraph
