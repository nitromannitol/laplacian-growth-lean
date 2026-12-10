import LaplacianGrowth.Rotor.Recurrence

/-!
# Live paths (`chapter-rotor-basic.tex`, lines 1803-1822)

`r_v(w)` is the position of the edge `(v, w)` in the cyclic order of the out-edges of `v` that starts immediately after the
initial rotor (`1, …, deg v`): the walk leaves `v` along its out-edges in increasing order of `r_v`, one per visit. A path of
distinct vertices is live if at every internal vertex the edge forward comes before the edge back.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The position `r_v` of the out-edge `i` of `v` in the cyclic order starting immediately after the rotor `ρ v`
(book line 1810): the edge after the rotor has position `1`, the rotor's own edge has position `deg v`. -/
def rotorPos (ρ : G.RotorConfig (∅ : Set V)) (v : V) (i : Fin (G.deg v)) : ℕ :=
  (i.val + G.deg v - (ρ ⟨v, by simp⟩).val - 1) % G.deg v + 1

/-- An infinite live path (book line 1814): distinct vertices, consecutive ones adjacent, and at every internal vertex
`x (k+1)` the edge to `x (k+2)` comes before the edge back to `x k` in the order `r`. -/
def IsInfiniteLivePath (ρ : G.RotorConfig (∅ : Set V)) (x : ℕ → V) : Prop :=
  Function.Injective x ∧ (∀ k, G.Adj (x k) (x (k + 1))) ∧
    ∀ k (i j : Fin (G.deg (x (k + 1)))), G.head (x (k + 1)) i = x (k + 2) → G.head (x (k + 1)) j = x k →
      G.rotorPos ρ (x (k + 1)) i < G.rotorPos ρ (x (k + 1)) j

end LaplacianGrowth.Digraph
