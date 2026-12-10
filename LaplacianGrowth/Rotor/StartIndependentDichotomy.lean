import LaplacianGrowth.Rotor.StartIndependent

/-!
# `l.rotor-recurrence-start-independent`: recurrent from every start or from none

`chapter-rotor-basic.tex` (book pin `65beea4`), lemma `l.rotor-recurrence-start-independent` (line 651), statement lines
652-655, proof lines 658-684. The proof is `isRecurrentWalk_of_isStronglyConnected` (`Rotor/StartIndependent.lean`); this
file states the printed dichotomy.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `l.rotor-recurrence-start-independent` (book `65beea4` lines 654-655): "The rotor walk is either recurrent for
every starting vertex, or transient for every starting vertex." The proof (lines 658-684) shows that recurrence from `x`
gives recurrence from each neighbour of `x`, hence from every vertex since `G` is connected (lines 659-661):
`isRecurrentWalk_of_isStronglyConnected`. FILL (the printed dichotomy from that implication): cases on whether the walk
from some vertex is recurrent. The step of lines 678-679 inside that proof (the abelian property of `l.abelian-rotor`
applied in its library form) is the difference of form E-009, marked at `startIndep_route`. -/
theorem isRecurrentWalk_forall_or_forall_not (hc : G.IsStronglyConnected) (ρ : G.RotorConfig (∅ : Set V)) :
    (∀ x, G.IsRecurrentWalk ρ x) ∨ (∀ x, ¬ G.IsRecurrentWalk ρ x) := by
  by_cases h : ∃ x, G.IsRecurrentWalk ρ x
  · obtain ⟨x, hx⟩ := h
    exact Or.inl fun z => G.isRecurrentWalk_of_isStronglyConnected hc ρ x z hx
  · exact Or.inr fun x hx => h ⟨x, hx⟩

end LaplacianGrowth.Digraph
