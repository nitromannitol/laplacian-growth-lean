import LaplacianGrowth.Rotor.Basic
import LaplacianGrowth.Graph.Eulerian

/-!
# Recurrence of rotor walk; reflecting boundaries

`chapter-rotor-basic.tex`, lines 269-272 (recurrent and transient rotor walks) and 713-725 (outer boundary, reflecting
boundary). A connected, locally finite undirected graph "with each edge replaced by its two orientations" and a rotor
mechanism on it is a simple digraph with symmetric adjacency (the numbering of the out-edges is the mechanism).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The rotor walk from `x` with initial rotors `ρ` (no absorbing set): the position at time `n`. -/
noncomputable def rotorWalk (ρ : G.RotorConfig (∅ : Set V)) (x : V) (n : ℕ) : V := (G.walkStep^[n] (ρ, x)).2

/-- The rotor walk from `x` is recurrent if it visits some vertex infinitely many times; transient otherwise. -/
def IsRecurrentWalk (ρ : G.RotorConfig (∅ : Set V)) (x : V) : Prop :=
  ∃ v, {n | G.rotorWalk ρ x n = v}.Infinite

/-- Undirected (each edge with both orientations): adjacency is symmetric. -/
def IsSymmetric : Prop := ∀ v w, G.Adj v w ↔ G.Adj w v

/-- The outer boundary `∂S` (`eq:external-vertex-boundary`). -/
def outerBoundary (S : Set V) : Set V := {y | y ∉ S ∧ ∃ x ∈ S, G.Adj x y}

/-- `S` has a reflecting boundary for the rotors `ρ`: for every `y ∈ ∂S`, advancing the rotor at `y` sends it to every
neighbour of `y` in `S` before it first sends it to a neighbour outside `S`. -/
def HasReflectingBoundary (S : Set V) (ρ : G.RotorConfig (∅ : Set V)) : Prop :=
  ∀ y (hy : y ∈ G.outerBoundary S), ∀ k, 1 ≤ k → k ≤ G.deg y →
    G.head y ((finRotate _)^[k] (ρ ⟨y, by simp⟩)) ∉ S →
      ∀ w ∈ S, G.Adj y w → ∃ j, 1 ≤ j ∧ j < k ∧ G.head y ((finRotate _)^[j] (ρ ⟨y, by simp⟩)) = w

/-- A locally finite Eulerian digraph (possibly infinite): strongly connected, and every vertex has as many incoming edges
as outgoing edges (finitely many). -/
def IsEulerianLF : Prop :=
  G.IsStronglyConnected ∧ ∀ v, Nat.card {p : (u : V) × Fin (G.deg u) // G.head p.1 p.2 = v} = G.deg v

/-- The directed edge traversed by the rotor walk at step `n`: from `rotorWalk ρ x n`, along the advanced rotor. -/
noncomputable def rotorEdge (ρ : G.RotorConfig (∅ : Set V)) (x : V) (n : ℕ) : (u : V) × Fin (G.deg u) :=
  ⟨G.rotorWalk ρ x n, (G.walkStep^[n + 1] (ρ, x)).1 ⟨G.rotorWalk ρ x n, by simp⟩⟩

end LaplacianGrowth.Digraph

/-! Moved from `Rotor/Range.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The range `R_t = {X_0, …, X_t}` of the rotor walk from `o` (book line 1165). -/
def rotorRange (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) : Set V := {x | ∃ s ≤ t, G.rotorWalk ρ o s = x}

end

end LaplacianGrowth.Digraph
