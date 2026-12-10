import LaplacianGrowth.Rotor.StartIndependentLemmas
import LaplacianGrowth.Rotor.Abelian

/-!
# Two tools for start-independence

The departures of the free rotor walk from `x` go along the successive rotor positions at `x`; and every legal actuation list
is no longer than a legal one that ends stable.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Helper for `rotorWalk_succ_of_eq`: the head of the step from `p`, when the particle is at `x`. -/
theorem si_walkStep_head_eq (p : G.RotorConfig (∅ : Set V) × V) (x : V) (hx : x ∉ (∅ : Set V)) (h : p.2 = x) :
    (G.walkStep p).2 = G.head x ((G.walkStep p).1 ⟨x, hx⟩) := by
  subst h
  exact G.walkStep_head p (by simp)

/-- At its `k`-th visit to `x` (counting the visits at times `0, …, t`), the walk leaves `x` along `finRotate^[k] (ρ x)`. -/
theorem rotorWalk_succ_of_eq (ρ : G.RotorConfig (∅ : Set V)) (v x : V) (t : ℕ) (ht : G.rotorWalk ρ v t = x) :
    G.rotorWalk ρ v (t + 1) =
      G.head x ((finRotate _)^[((Finset.range (t + 1)).filter (fun r => G.rotorWalk ρ v r = x)).card]
        (ρ ⟨x, by simp⟩)) := by
  have hx : x ∉ (∅ : Set V) := by simp
  have hp2 : (G.walkStep^[t] (ρ, v)).2 = x := ht
  -- the step at time `t` leaves `x` along the rotor advanced once more
  have hstep : G.rotorWalk ρ v (t + 1) = G.head x ((G.walkStep (G.walkStep^[t] (ρ, v))).1 ⟨x, hx⟩) := by
    show (G.walkStep^[t + 1] (ρ, v)).2 = _
    rw [Function.iterate_succ_apply']
    exact G.si_walkStep_head_eq _ x hx hp2
  have hvisit : (G.walkStep (G.walkStep^[t] (ρ, v))).1 ⟨x, hx⟩ =
      finRotate (G.deg x) ((G.walkStep^[t] (ρ, v)).1 ⟨x, hx⟩) :=
    G.walkStep_rotor_visit _ (by simp) x hx hp2
  -- the rotor at `x` after `t` steps: advanced once per earlier visit to `x`
  have hrot := G.rotor_formula ρ v t x hx
  have hit : finRotate (G.deg x) ((finRotate (G.deg x))^[Nat.count (fun j => G.rotorWalk ρ v j = x) t] (ρ ⟨x, hx⟩)) =
      (finRotate (G.deg x))^[Nat.count (fun j => G.rotorWalk ρ v j = x) t + 1] (ρ ⟨x, hx⟩) :=
    (Function.iterate_succ_apply' _ _ _).symm
  -- the count of visits to `x` at times `≤ t` is the cardinality of the filter
  have hc : Nat.count (fun j => G.rotorWalk ρ v j = x) t + 1 =
      ((Finset.range (t + 1)).filter (fun r => G.rotorWalk ρ v r = x)).card := by
    rw [← Nat.count_eq_card_filter_range (fun j => G.rotorWalk ρ v j = x) (t + 1),
      Nat.count_succ_eq_succ_count_iff.2 ht]
  rw [hstep, hvisit, hrot, hit, hc]

/-- A legal actuation list is no longer than a legal list (from the same state) that ends stable. -/
theorem length_le_of_isLegalAct {Z : Set V} (s : G.PRState Z) (xs ys : List {v : V // v ∉ Z})
    (hxs : G.IsLegalAct s xs) (hst : (G.actuateList s xs).IsStable) (hys : G.IsLegalAct s ys) :
    ys.length ≤ xs.length := by
  -- every count in `ys` is at most the count in `xs`, so `ys` is a sublist-permutation (subperm) of `xs`
  have hle : ∀ v, ys.count v ≤ xs.count v := fun v => G.count_le_of_isLegalAct s xs ys hxs hst hys v
  have hsub : List.Subperm ys xs := List.subperm_ext_iff.2 fun v _ => hle v
  exact hsub.length_le

end LaplacianGrowth.Digraph
