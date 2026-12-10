import LaplacianGrowth.Graph.Digraph

/-!
# Rotors: rotor configurations, particle-and-rotor states, actuation, rotor walk

`chapter-rotor-basic.tex`, lines 60-140. A rotor mechanism is a cyclic order of the out-edges of each vertex; here it is the
numbering of the out-edges (`Fin (G.deg v)`), and advancing a rotor is `finRotate` (`i ↦ i + 1 mod deg v`). Every rotor
mechanism has this form after renumbering the out-edges, so statements quantified over all digraphs cover all mechanisms.
The vertices of the absorbing set `Z` have no rotors and keep every particle that reaches them.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Simple digraph (the convention of `chapter-rotor-basic.tex`, line 69): no loops, at most one edge from `v` to `w`. -/
def IsSimple : Prop := (∀ v i, G.head v i ≠ v) ∧ ∀ v, Function.Injective (G.head v)

/-- A rotor configuration on the vertices outside `Z`: the rotor at `v` points along the out-edge `ρ v`. -/
abbrev RotorConfig (Z : Set V) := (v : {v : V // v ∉ Z}) → Fin (G.deg v.1)

/-- Advance the rotor at `v` to the next out-edge in the cyclic order. -/
def advance {Z : Set V} (ρ : G.RotorConfig Z) (v : {v : V // v ∉ Z}) : G.RotorConfig Z :=
  fun w => if w = v then finRotate _ (ρ w) else ρ w

/-- A particle-and-rotor state: a particle configuration and a rotor configuration on `V ∖ Z`. -/
@[ext]
structure PRState (Z : Set V) where
  /-- Number of particles at each vertex. -/
  σ : V → ℕ
  /-- The rotors. -/
  ρ : G.RotorConfig Z

/-- Actuating `v`: advance its rotor and move one particle from `v` to the head of the new rotor. -/
def actuate {Z : Set V} (s : G.PRState Z) (v : {v : V // v ∉ Z}) : G.PRState Z :=
  let ρ' := G.advance s.ρ v
  ⟨s.σ - Pi.single v.1 1 + Pi.single (G.head v.1 (ρ' v)) 1, ρ'⟩

/-- Actuate the vertices of `l` in order. -/
def actuateList {Z : Set V} (s : G.PRState Z) (l : List {v : V // v ∉ Z}) : G.PRState Z := l.foldl G.actuate s

/-- Every actuation in `l`, from `s`, is at a vertex holding a particle (each state is a successor of the one before). -/
def IsLegalAct {Z : Set V} : G.PRState Z → List {v : V // v ∉ Z} → Prop
  | _, [] => True
  | s, v :: l => 1 ≤ s.σ v.1 ∧ IsLegalAct (G.actuate s v) l

/-- A particle-and-rotor state is stable if no vertex can actuate: all particles are in `Z`. -/
def PRState.IsStable {G : Digraph V} {Z : Set V} (s : G.PRState Z) : Prop := ∀ v, v ∉ Z → s.σ v = 0

open Classical in
/-- One step of rotor walk of a single particle at `x` (staying put once in `Z`). -/
noncomputable def walkStep {Z : Set V} (p : G.RotorConfig Z × V) : G.RotorConfig Z × V :=
  if hx : p.2 ∉ Z then
    let ρ' := G.advance p.1 ⟨p.2, hx⟩
    (ρ', G.head p.2 (ρ' ⟨p.2, hx⟩))
  else p

end LaplacianGrowth.Digraph

/-! Moved from `Rotor/StartIndependentOrderA.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Counting: a predicate with no true value in `[a, a + u)` has the same count up to `a + u` as up to `a`. -/
theorem orderA_count_const (p : ℕ → Prop) [DecidablePred p] (a u : ℕ)
    (h : ∀ s, a ≤ s → s < a + u → ¬ p s) : Nat.count p (a + u) = Nat.count p a := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [← Nat.add_assoc, Nat.count_succ, if_neg (h (a + u) (by omega) (by omega)), add_zero,
      ih (fun s hs1 hs2 => h s hs1 (by omega))]

end

end LaplacianGrowth.Digraph

/-! Moved from `Rotor/CombCircuits.lean` (shared by several modules). -/

namespace LaplacianGrowth

noncomputable section

theorem val_finRotate {δ : ℕ} (x : Fin δ) : (finRotate δ x).val = (x.val + 1) % δ := by
  cases δ with
  | zero => exact x.elim0
  | succ n =>
    rw [finRotate_apply, Fin.val_add]
    simp

end

end LaplacianGrowth

/-! Moved from `Rotor/CombCircuits.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The rotor of `σ` at the vertex `u`. -/
def rt (σ : G.RotorConfig (∅ : Set V)) (u : V) : Fin (G.deg u) := σ ⟨u, Set.notMem_empty u⟩

end

end LaplacianGrowth.Digraph

/-! Moved from `Rotor/SinkEdge.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Casting a rotor along a degree equality commutes with `finRotate`. -/
theorem finRotate_cast {m n : ℕ} (h : m = n) (a : Fin m) :
    finRotate n (Fin.cast h a) = Fin.cast h (finRotate m a) := by
  subst h
  rfl

end

end LaplacianGrowth.Digraph
