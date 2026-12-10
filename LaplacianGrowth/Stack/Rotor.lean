import LaplacianGrowth.Stack.Basic
import LaplacianGrowth.Rotor.Basic

/-!
# Rotor stacks and the stack aggregate

`chapter-rotor-router-single-source.tex`, lines 5-20 (rotor walk and rotor aggregation) and 98-110 (rotor stacks); the
aggregate of the stack picture is `chapter-idla-single-source.tex`, lines 151-155.

* `IsRotorStack`: each stack is periodic and cycles once through the out-edges (RR 98-99; the right half of
  Figure `fig:arrow-stack`, RR 93-94). The cyclic order and the first arrow may vary from site to site.
* `rotorStack ρ₀`: the stack of the library's rotor mechanism from the rotor configuration `ρ₀` (RR 5-11): the walker
  first advances the rotor at its location (`finRotate`) and then moves along it, so the `j`-th particle to leave `x`
  follows the arrow `(finRotate (deg x))^[j + 1] (ρ₀ x)`.
* `IsStackAggregate ρ σ₀ A v`: the set `A` of sites occupied and the odometer `v` of a complete sequence of legal moves
  (IDLA 151-155). By `c.abelianproperty` (`Stack.Abelian`) neither depends on the sequence.

This file has the definitions and two sanity lemmas; the discrepancy bound `eq:rotor-discrepancy-bound` and the rotor
walk as a stack walk are for later.
-/

namespace LaplacianGrowth.Stack

variable {V : Type*} [DecidableEq V] {G : Digraph V}

/-- A rotor stack (RR 98-99): at every site `x` the stack is periodic with period `deg x` and the first `deg x` arrows
use each out-edge of `x` exactly once. "Cycles once through the `2d` neighbours" on `ℤ^d` (the order of the neighbours and
the first arrow may differ from site to site, MS 73-75). -/
def IsRotorStack (ρ : Stacks G) : Prop :=
  ∀ x, (∀ j, ρ x (j + G.deg x) = ρ x j) ∧ Function.Injective fun i : Fin (G.deg x) => ρ x i

/-- The stack of the rotor mechanism of `G` (the numbering of the out-edges, advanced by `finRotate`) started from the
rotor configuration `ρ₀` (RR 5-11, 98-99): the `j`-th particle to leave `x` (counting from `0`) follows the arrow
`(finRotate (deg x))^[j + 1] (ρ₀ x)`. -/
def rotorStack (ρ₀ : G.RotorConfig (∅ : Set V)) : Stacks G :=
  fun x j => (finRotate (G.deg x))^[j + 1] (ρ₀ ⟨x, Set.notMem_empty x⟩)

/-- The set `A` of sites occupied by a complete sequence of legal moves from `σ₀` with the stacks `ρ`, and its odometer
`v` (IDLA 151-155): some finite sequence of legal moves leaves at most one particle at each site, `A` is the set of sites
it leaves occupied (with exactly one particle) and `v x` is the number of moves it makes at `x`. By `c.abelianproperty`,
`A` and `v` do not depend on the sequence (`Stack.Abelian`). -/
def IsStackAggregate (ρ : Stacks G) (σ₀ : V → ℤ) (A : Set V) (v : V → ℕ) : Prop :=
  ∃ l : List V, IsLegalSeq ρ (StackState.init σ₀) l ∧ IsCompleteSeq ρ (StackState.init σ₀) l ∧
    A = {x | (moveList ρ (StackState.init σ₀) l).σ x = 1} ∧ v = odometer l

/-- Iterating `finRotate n` adds one to the index modulo `n`. -/
theorem val_iterate_finRotate (n : ℕ) (a : Fin n) (k : ℕ) :
    ((finRotate n)^[k] a : Fin n).val = (a.val + k) % n := by
  cases n with
  | zero => exact a.elim0
  | succ m =>
    induction k with
    | zero => simp [Nat.mod_eq_of_lt a.isLt]
    | succ k ih =>
      rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Fin.val_one', ← Nat.add_mod,
        Nat.add_assoc]

omit [DecidableEq V] in
/-- The stack of a rotor configuration is a rotor stack (RR 98-99): it is periodic of period `deg x`, and its first
`deg x` arrows are the out-edges of `x` each once. -/
theorem rotorStack_isRotorStack (ρ₀ : G.RotorConfig (∅ : Set V)) : IsRotorStack (rotorStack ρ₀) := by
  intro x
  refine ⟨fun j => ?_, fun i i' h => ?_⟩
  · apply Fin.ext
    simp only [rotorStack, val_iterate_finRotate]
    rw [show ↑(ρ₀ ⟨x, Set.notMem_empty x⟩) + (j + G.deg x + 1) = (↑(ρ₀ ⟨x, Set.notMem_empty x⟩) + (j + 1)) + G.deg x by
      omega, Nat.add_mod_right]
  · have h1 := congrArg Fin.val h
    simp only [rotorStack, val_iterate_finRotate] at h1
    have h2 : (i.val : ℕ) ≡ i'.val [MOD G.deg x] :=
      Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.add_left_cancel' (ρ₀ ⟨x, Set.notMem_empty x⟩).val
        (by simpa [Nat.ModEq, Nat.add_assoc] using h1))
    exact Fin.ext (h2.eq_of_lt_of_lt i.isLt i'.isLt)

end LaplacianGrowth.Stack
