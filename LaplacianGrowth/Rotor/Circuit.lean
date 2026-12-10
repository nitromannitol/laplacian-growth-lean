import LaplacianGrowth.Rotor.ReflectingBoundary
import LaplacianGrowth.Graph.Distance

/-!
# Circuits of rotor walk (`chapter-rotor-basic.tex`, lines 827-1156)

The rotor walk `X` from `o` is cut at the times `T(n)` when the rotor at `o` has completed its `n`th full turn and the walk is
back at `o`; the `n`th circuit is the walk from `T(n-1)` to `T(n)`, complete if `T(n) < ∞`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The odometer `u_t(x)` (book eq. `odometer-rotor-walk`, line 835): the number of departures from `x` before time `t`. -/
noncomputable def rotorOdometer (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) (x : V) : ℕ :=
  Nat.count (fun r => G.rotorWalk ρ o r = x) t

/-- `t` ends the first `n` circuits: the walk is at `o` after at least `n deg(o)` departures from `o`. -/
def IsCircuitEnd (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n t : ℕ) : Prop :=
  G.rotorWalk ρ o t = o ∧ n * G.deg o ≤ G.rotorOdometer ρ o t o

open Classical in
/-- `T(n)` (book line 844): the first time that ends `n` circuits, `⊤` if there is none. -/
noncomputable def circuitTime (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n : ℕ) : ℕ∞ :=
  if h : ∃ t, G.IsCircuitEnd ρ o n t then (Nat.find h : ℕ∞) else ⊤

/-- The number of departures of the `n`th circuit (`n ≥ 1`) from `x`: the times `T(n-1) ≤ r < T(n)` with `X_r = x`. -/
noncomputable def circuitDepartures (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n : ℕ) (x : V) : ℕ∞ :=
  {r : ℕ | G.circuitTime ρ o (n - 1) ≤ r ∧ (r : ℕ∞) < G.circuitTime ρ o n ∧ G.rotorWalk ρ o r = x}.encard

/-- The circuit range `A_n` (book line 941): the sites visited during the `n`th circuit, both endpoints included (the whole
remaining walk if the circuit is incomplete); `A_0 = {o}`. -/
def circuitRange (ρ : G.RotorConfig (∅ : Set V)) (o : V) : ℕ → Set V
  | 0 => {o}
  | n + 1 => {x | ∃ r : ℕ, G.circuitTime ρ o n ≤ r ∧ (r : ℕ∞) ≤ G.circuitTime ρ o (n + 1) ∧ G.rotorWalk ρ o r = x}

/-- The rotor configuration `ρ_t` of the walk from `o` at time `t`. -/
noncomputable def rotorAt (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) : G.RotorConfig (∅ : Set V) :=
  (G.walkStep^[t] (ρ, o)).1

/-- `S` is connected: any two of its vertices are joined by a directed path inside `S`. -/
def IsConnectedSet (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ w ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) u w

end LaplacianGrowth.Digraph
