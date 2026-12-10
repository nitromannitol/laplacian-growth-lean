import LaplacianGrowth.Rotor.StartIndependentTools

/-!
# Splitting a vertex into a source and an absorbing copy (proof of `l.rotor-recurrence-start-independent`)

`chapter-rotor-basic.tex`, lines 665-667: split `x` into a source, which has the rotor and the outgoing edges of `x`, and an
absorbing copy, which has the incoming edges of `x`. The vertices are `Option V`: `some v` for `v ∈ V` (`some x` is the source),
and `none` is the absorbing copy.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `G` with `x` split into a source `some x` and an absorbing copy `none`. -/
def splitAt (x : V) : Digraph (Option V) where
  deg u := match u with
    | none => 0
    | some v => G.deg v
  head u := match u with
    | none => fun i => i.elim0
    | some v => fun i => if G.head v i = x then none else some (G.head v i)

/-- Rotors of `G` on the split graph (the absorbing set `Z` of the split graph contains `none`). -/
def liftRotor (x : V) {Z : Set (Option V)} (hZ : none ∈ Z) (ρ : G.RotorConfig (∅ : Set V)) :
    (G.splitAt x).RotorConfig Z := fun u =>
  match u with
  | ⟨none, h⟩ => absurd hZ h
  | ⟨some v, _⟩ => ρ ⟨v, by simp⟩

/-- Lifting commutes with advancing the rotor at a vertex `w` of `G` (the source copy `some w` is not absorbing). -/
theorem split_advance_lift (x : V) {Z : Set (Option V)} (hZ : none ∈ Z) (σ : G.RotorConfig (∅ : Set V)) (w : V)
    (hw : some w ∉ Z) :
    (G.splitAt x).advance (G.liftRotor x hZ σ) ⟨some w, hw⟩ = G.liftRotor x hZ (G.advance σ ⟨w, by simp⟩) := by
  funext u
  obtain ⟨u, hu⟩ := u
  cases u with
  | none => exact absurd hZ hu
  | some u' =>
    by_cases h : u' = w
    · subst h
      simp [advance, liftRotor]
      rfl
    · simp [advance, liftRotor, h]

/-- One step of the split walk from the source copy `some p.2` (not absorbing): it follows the step of `G` from `p`, with the
lifted rotor, and moves to `none` exactly when the step of `G` arrives at `x`. -/
theorem split_step (x : V) {Z : Set (Option V)} (hZ : none ∈ Z) (p : G.RotorConfig (∅ : Set V) × V) (hp : some p.2 ∉ Z) :
    (G.splitAt x).walkStep (G.liftRotor x hZ p.1, some p.2) =
      (G.liftRotor x hZ (G.walkStep p).1, if (G.walkStep p).2 = x then none else some (G.walkStep p).2) := by
  have hp0 : p.2 ∉ (∅ : Set V) := by simp
  rw [(G.splitAt x).walkStep_eq_of_mem _ hp, G.split_advance_lift x hZ p.1 p.2 hp,
    G.walkStep_eq_of_mem p hp0]
  rfl

/-- While the walk in `G` from `v` stays outside `x` (at times `1, …, n`; the start may be `x`) and the corresponding vertices
are not absorbing, the walk in the split graph from `some v` follows it, with lifted rotors. -/
theorem walkStep_splitAt (x : V) {Z : Set (Option V)} (hZ : none ∈ Z) (ρ : G.RotorConfig (∅ : Set V)) (v : V) (n : ℕ)
    (hx : ∀ k, 1 ≤ k → k ≤ n → G.rotorWalk ρ v k ≠ x) (hZn : ∀ k < n, some (G.rotorWalk ρ v k) ∉ Z) :
    (G.splitAt x).walkStep^[n] (G.liftRotor x hZ ρ, some v) =
      (G.liftRotor x hZ (G.walkStep^[n] (ρ, v)).1, some (G.rotorWalk ρ v n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (fun k h1 h2 => hx k h1 (by omega)) (fun k hk => hZn k (by omega))
    have hZw : some (G.rotorWalk ρ v n) ∉ Z := hZn n (by omega)
    have hxn1 : G.rotorWalk ρ v (n + 1) ≠ x := hx (n + 1) (by omega) le_rfl
    have hnext : (G.walkStep (G.walkStep^[n] (ρ, v))).2 = G.rotorWalk ρ v (n + 1) := by
      unfold rotorWalk
      rw [G.walkStep_iterate_succ' (ρ, v) n]
    have hxn1' : (G.walkStep (G.walkStep^[n] (ρ, v))).2 ≠ x := by rw [hnext]; exact hxn1
    have hs : (G.splitAt x).walkStep (G.liftRotor x hZ (G.walkStep^[n] (ρ, v)).1, some (G.rotorWalk ρ v n)) =
        (G.liftRotor x hZ (G.walkStep (G.walkStep^[n] (ρ, v))).1,
          if (G.walkStep (G.walkStep^[n] (ρ, v))).2 = x then none else some (G.walkStep (G.walkStep^[n] (ρ, v))).2) :=
      G.split_step x hZ _ hZw
    rw [(G.splitAt x).walkStep_iterate_succ' _ n, ih', hs, if_neg hxn1', hnext, G.walkStep_iterate_succ' (ρ, v) n]

/-- When the walk in `G` first returns to `x` (at time `n ≥ 1`), the split walk is at the absorbing copy `none`. -/
theorem walkStep_splitAt_arrive (x : V) {Z : Set (Option V)} (hZ : none ∈ Z) (ρ : G.RotorConfig (∅ : Set V)) (v : V)
    (n : ℕ) (hx : ∀ k, 1 ≤ k → k ≤ n → G.rotorWalk ρ v k ≠ x) (hZn : ∀ k ≤ n, some (G.rotorWalk ρ v k) ∉ Z)
    (harr : G.rotorWalk ρ v (n + 1) = x) :
    (G.splitAt x).walkStep^[n + 1] (G.liftRotor x hZ ρ, some v) =
      (G.liftRotor x hZ (G.walkStep^[n + 1] (ρ, v)).1, none) := by
  have hmain := G.walkStep_splitAt x hZ ρ v n (fun k h1 h2 => hx k h1 h2) (fun k hk => hZn k hk.le)
  have hZw : some (G.rotorWalk ρ v n) ∉ Z := hZn n le_rfl
  have hnext : (G.walkStep (G.walkStep^[n] (ρ, v))).2 = G.rotorWalk ρ v (n + 1) := by
    unfold rotorWalk
    rw [G.walkStep_iterate_succ' (ρ, v) n]
  have hs : (G.splitAt x).walkStep (G.liftRotor x hZ (G.walkStep^[n] (ρ, v)).1, some (G.rotorWalk ρ v n)) =
      (G.liftRotor x hZ (G.walkStep (G.walkStep^[n] (ρ, v))).1,
        if (G.walkStep (G.walkStep^[n] (ρ, v))).2 = x then none else some (G.walkStep (G.walkStep^[n] (ρ, v))).2) :=
    G.split_step x hZ _ hZw
  rw [(G.splitAt x).walkStep_iterate_succ' _ n, hmain, hs, if_pos (hnext.trans harr),
    G.walkStep_iterate_succ' (ρ, v) n]

end LaplacianGrowth.Digraph
