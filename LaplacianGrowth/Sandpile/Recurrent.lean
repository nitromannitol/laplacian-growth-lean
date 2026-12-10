import LaplacianGrowth.Sandpile.Group

/-!
# Accessible, recurrent and reachable sandpiles

Definitions of `chapter-sandpile.tex`, Section "Recurrent Sandpiles" (the definition at line 792, and "reachable" at
line 972), and of strongly connected components of `G ∖ s` (line 988).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- One step of "adding a grain or toppling an unstable vertex". -/
def AddOrTopple (σ τ : G.Sandpile) : Prop :=
  (∃ v, τ = σ + Pi.single v 1) ∨ (∃ v, G.IsUnstable σ v ∧ τ = G.topple σ v)

/-- `σ` is accessible: from every sandpile, `σ` can be obtained by adding grains and toppling unstable vertices. -/
def Accessible (σ : G.Sandpile) : Prop := ∀ τ, Relation.ReflTransGen G.AddOrTopple τ σ

/-- A sandpile is recurrent if it is stable and accessible. -/
def IsRecurrent (σ : G.Sandpile) : Prop := G.IsStable σ ∧ G.Accessible σ

/-- `σ` is reachable from `ξ` by excitation-relaxation: `σ = (ξ + β)°` for some `β ≥ 0`. -/
def ReachableFrom (ξ σ : G.Sandpile) : Prop := ∃ β, 0 ≤ β ∧ G.StabilizesTo (ξ + β) σ

/-- A directed path from `v` to `w` in `G ∖ s` (avoiding the vertex `s`). -/
def ReachesAvoiding (s v w : V) : Prop :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ s ∧ b ≠ s) v w

end LaplacianGrowth.Digraph
