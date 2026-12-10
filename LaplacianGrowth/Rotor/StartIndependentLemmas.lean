import LaplacianGrowth.Rotor.ReflectingBoundary
import LaplacianGrowth.Rotor.RoutingExists

/-!
# Lemmas for `l.rotor-recurrence-start-independent`

Start-independence without graph surgery. The walk with `x` absorbing (`Z = {x}`) follows
the free walk (`Z = ∅`) until it reaches `x`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Peel off the last step of an iterate of `walkStep`. -/
theorem walkStep_iterate_succ' {Z : Set V} (p : G.RotorConfig Z × V) (n : ℕ) :
    G.walkStep^[n + 1] p = G.walkStep (G.walkStep^[n] p) :=
  Function.iterate_succ_apply' _ _ _

/-- `advance` at the vertex itself: the rotor there is advanced. -/
theorem advance_self {Z : Set V} (σ : G.RotorConfig Z) (w : {v : V // v ∉ Z}) :
    G.advance σ w w = finRotate _ (σ w) := by
  simp [advance]

/-- On a strongly connected digraph, a rotor walk that visits some vertex infinitely often visits every vertex infinitely
often. -/
theorem infinite_visits_of_isRecurrentWalk (hc : G.IsStronglyConnected) (ρ : G.RotorConfig (∅ : Set V)) (x : V)
    (h : G.IsRecurrentWalk ρ x) (v : V) : {n | G.rotorWalk ρ x n = v}.Infinite := by
  obtain ⟨v₀, hv₀⟩ := h
  have hX : ∀ n, G.rotorWalk ρ x n ∉ (∅ : Set V) := fun n => by simp
  refine G.infinitely_visited_reaches (fun n => (G.walkStep^[n] (ρ, x)).1) (fun n => G.rotorWalk ρ x n) hX ?_ ?_ ?_
    v₀ hv₀ v (hc v₀ v)
  · intro n u hu h
    show (G.walkStep^[n + 1] (ρ, x)).1 ⟨u, hu⟩ = finRotate (G.deg u) ((G.walkStep^[n] (ρ, x)).1 ⟨u, hu⟩)
    rw [G.walkStep_iterate_succ' (ρ, x) n]
    exact G.walkStep_rotor_visit (G.walkStep^[n] (ρ, x)) (by simp) u hu h
  · intro n u hu h
    show (G.walkStep^[n + 1] (ρ, x)).1 ⟨u, hu⟩ = (G.walkStep^[n] (ρ, x)).1 ⟨u, hu⟩
    rw [G.walkStep_iterate_succ' (ρ, x) n]
    exact G.walkStep_rotor_other (G.walkStep^[n] (ρ, x)) (by simp) u hu h
  · intro n u hu h
    show (G.walkStep^[n + 1] (ρ, x)).2 = G.head u ((G.walkStep^[n + 1] (ρ, x)).1 ⟨u, hu⟩)
    subst h
    rw [G.walkStep_iterate_succ' (ρ, x) n]
    exact G.walkStep_head (G.walkStep^[n] (ρ, x)) (by simp)

end LaplacianGrowth.Digraph
