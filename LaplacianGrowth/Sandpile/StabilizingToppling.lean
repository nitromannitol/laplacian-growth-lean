import LaplacianGrowth.Sandpile.ToppleBy

/-!
# A sandpile with a stabilizing toppling function stabilizes

`chapter-sandpile.tex` (pin 65beea4), lines 1272-1275: "We call a function `g` with the properties in
Corollary c.corollary:least-action-principle a stabilizing toppling function for `σ`. A sandpile with a stabilizing
toppling function stabilizes, since by the corollary every maximal legal toppling sequence from it is finite and
therefore ends at a stable sandpile." The corollary is `not_exists_infinite_legal` (`ToppleBy.lean`).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Lines 1273-1275 (65beea4): a sandpile `σ` with a stabilizing toppling function `g` (finitely supported, `σ + gΔ`
stable) stabilizes. If no legal sequence from `σ` ended stable, every legal sequence could be extended by one legal
toppling, so a legal sequence would never be maximal, and extending step by step gives an infinite legal sequence;
by Corollary c.corollary:least-action-principle (`not_exists_infinite_legal`) there is none. -/
theorem stabilizes_of_isStable_toppleBy (σ : G.Sandpile) (g : G.NonSink → ℕ) (hg : (Function.support g).Finite)
    (hst : G.IsStable (G.toppleBy σ g)) : G.Stabilizes σ := by
  by_contra hns
  -- a legal sequence that does not end stable is not maximal: one more legal toppling extends it
  have step : ∀ ys : List G.NonSink, G.IsLegal σ ys → ∃ v : G.NonSink, G.IsLegal σ (ys ++ [v]) := by
    intro ys hys
    have hs : ¬ G.IsStable (G.toppleList σ ys) := fun hs => hns ⟨ys, hys, hs⟩
    unfold IsStable at hs
    push Not at hs
    obtain ⟨v, hv⟩ := hs
    exact ⟨v, (isLegal_append G σ ys [v]).2 ⟨hys, (isLegal_cons G _ v []).2 ⟨hv, isLegal_nil G _⟩⟩⟩
  -- extending step by step: the legal sequences `L n` of length `n`, each extending the previous one
  let L : ℕ → {ys : List G.NonSink // G.IsLegal σ ys} := fun n =>
    Nat.rec (motive := fun _ => {ys : List G.NonSink // G.IsLegal σ ys}) ⟨[], isLegal_nil G σ⟩
      (fun _ p => ⟨p.1 ++ [Classical.choose (step p.1 p.2)], Classical.choose_spec (step p.1 p.2)⟩) n
  let f : ℕ → G.NonSink := fun k => Classical.choose (step (L k).1 (L k).2)
  have hL : ∀ n, (L (n + 1)).1 = (L n).1 ++ [f n] := fun n => rfl
  have hmap : ∀ n, (List.range n).map f = (L n).1 := by
    intro n
    induction n with
    | zero => show List.map f (List.range 0) = ([] : List G.NonSink); simp
    | succ n ih => rw [List.range_succ, List.map_append, ih, hL, List.map_singleton]
  exact G.not_exists_infinite_legal σ g hg hst ⟨f, fun n => by rw [hmap n]; exact (L n).2⟩

end LaplacianGrowth.Digraph
