import LaplacianGrowth.Sandpile.LeastAction

/-!
# Stabilization: general lemmas

From the least action principle: if some toppling sequence (legal or not) ends stable, then the sandpile stabilizes.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Legal toppling sequences from `σ` are no longer than any sequence from `σ` that ends stable. -/
theorem length_le_of_isStable_of_isLegal (σ : G.Sandpile) (xs ys : List G.NonSink)
    (hst : G.IsStable (G.toppleList σ xs)) (hleg : G.IsLegal σ ys) : ys.length ≤ xs.length := by
  have hsub : ys.Subperm xs :=
    List.subperm_ext_iff.2 fun x _ => G.count_le_of_isStable_of_isLegal σ xs ys hst hleg x
  exact hsub.length_le

/-- If some toppling sequence from `σ`, legal or not, ends at a stable sandpile, then `σ` stabilizes. -/
theorem stabilizes_of_isStable_toppleList (σ : G.Sandpile) (xs : List G.NonSink)
    (hst : G.IsStable (G.toppleList σ xs)) : G.Stabilizes σ := by
  -- one legal toppling at an unstable vertex extends a legal sequence
  have step : ∀ ys : List G.NonSink, G.IsLegal σ ys → ¬ G.IsStable (G.toppleList σ ys) →
      ∃ v : G.NonSink, G.IsLegal σ (ys ++ [v]) ∧ (ys ++ [v]).length = ys.length + 1 := by
    intro ys hys hns
    unfold IsStable at hns
    push Not at hns
    obtain ⟨v, hv⟩ := hns
    refine ⟨v, (isLegal_append G σ ys [v]).2 ⟨hys, (isLegal_cons G _ v []).2 ⟨hv, isLegal_nil G _⟩⟩, ?_⟩
    simp
  have key : ∀ n (ys : List G.NonSink), G.IsLegal σ ys → xs.length - ys.length = n → G.Stabilizes σ := by
    intro n
    induction n with
    | zero =>
      intro ys hys hn
      by_cases hs : G.IsStable (G.toppleList σ ys)
      · exact ⟨ys, hys, hs⟩
      · exfalso
        obtain ⟨v, hv, hlen⟩ := step ys hys hs
        have hle := length_le_of_isStable_of_isLegal G σ xs (ys ++ [v]) hst hv
        omega
    | succ n ih =>
      intro ys hys hn
      by_cases hs : G.IsStable (G.toppleList σ ys)
      · exact ⟨ys, hys, hs⟩
      · obtain ⟨v, hv, hlen⟩ := step ys hys hs
        exact ih (ys ++ [v]) hv (by rw [hlen]; omega)
  exact key _ [] (isLegal_nil G σ) rfl

/-- Toppling preserves the pointwise order of sandpiles. -/
theorem toppleList_mono (σ τ : G.Sandpile) (l : List G.NonSink) (h : σ ≤ τ) :
    G.toppleList σ l ≤ G.toppleList τ l := by
  induction l generalizing σ τ with
  | nil =>
    simp only [toppleList_nil]
    exact h
  | cons v l ih =>
    rw [toppleList_cons, toppleList_cons]
    apply ih
    have h' : ∀ w, σ w ≤ τ w := Pi.le_def.1 h
    rw [Pi.le_def]
    intro w
    simp only [topple_apply]
    linarith [h' w]

/-- A sandpile below one that stabilizes also stabilizes. -/
theorem stabilizes_of_le (σ τ : G.Sandpile) (h : σ ≤ τ) (hτ : G.Stabilizes τ) : G.Stabilizes σ := by
  obtain ⟨l, _, hst⟩ := hτ
  have hm : ∀ w, G.toppleList σ l w ≤ G.toppleList τ l w := Pi.le_def.1 (toppleList_mono G σ τ l h)
  exact stabilizes_of_isStable_toppleList G σ l (fun v => lt_of_le_of_lt (hm v) (hst v))

/-- Legal topplings keep a sandpile nonnegative. -/
theorem toppleList_nonneg (σ : G.Sandpile) (l : List G.NonSink) (hσ : 0 ≤ σ) (hl : G.IsLegal σ l) :
    0 ≤ G.toppleList σ l := by
  induction l generalizing σ with
  | nil => simpa using hσ
  | cons v l ih =>
    obtain ⟨hv, hl'⟩ := (isLegal_cons G σ v l).1 hl
    have hσ' : ∀ w, (0 : ℤ) ≤ σ w := Pi.le_def.1 hσ
    have hadj : ∀ x y, (0 : ℤ) ≤ G.adj x y := fun x y => by positivity
    have hnn : (0 : G.Sandpile) ≤ G.topple σ v := by
      rw [Pi.le_def]
      intro w
      rw [Pi.zero_apply, topple_apply]
      by_cases hw : w = v
      · rw [if_pos hw, hw]
        have h1 : (G.deg v : ℤ) ≤ σ v := hv
        linarith [hadj v v]
      · rw [if_neg hw]
        linarith [hσ' w, hadj v w]
    rw [toppleList_cons]
    exact ih (G.topple σ v) hnn hl'

end LaplacianGrowth.Digraph
