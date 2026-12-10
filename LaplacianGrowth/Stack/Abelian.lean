import LaplacianGrowth.Stack.Basic

/-!
# The abelian property of stack processes (`l.abelianproperty`, `c.abelianproperty`)

`chapter-idla-single-source.tex`, lines 74-136, on a general digraph `G` with stacks `ρ : Stacks G` and an initial
configuration `σ₀ : V → ℤ` (the book: `ℤ^d`, finitely many particles; neither is used).

* `odometer_le_of_isLegalSeq` is `l.abelianproperty` (IDLA 84-90, proof 92-106): every finite sequence of legal moves makes
  at most as many moves at each site as every complete sequence. As the remark IDLA 132-136 says, the proof uses only that
  the complete sequence uses the arrows of each stack in order and leaves at most one particle at each site, so the
  complete sequence is only assumed to leave at most one particle at each site (`IsCompleteSeq`), not to be legal.
* `odometer_eq_of_isCompleteSeq` and `moveList_eq_of_isCompleteSeq` are `c.abelianproperty` (IDLA 110-117, proof 119-127):
  two complete sequences of legal moves make the same number of moves at each site and produce the same final
  configuration (and the same arrows used).
-/

namespace LaplacianGrowth.Stack

variable {V : Type*} [DecidableEq V] {G : Digraph V}

/-- `l.abelianproperty` (IDLA 84-90). Let `l` be a sequence that leaves at most one particle at each site (a complete
sequence), and `m` a finite sequence of legal moves, both from the initial configuration `σ₀` with the same stacks `ρ`.
Then `m` makes at most as many moves at each site as `l`.

Proof (IDLA 93-105, following the book): we show that, throughout `m`, the number of moves it has made at each site is at
most the number `l` makes there. Induction on the moves of `m`: if the next move of `m` is at `z` and `m` had made at most
as many moves at every site before it, a violation at `z` means that before the move `m` has made exactly `l.count z`
moves at `z` (IDLA 97-99, "exactly as many moves at `x` as the complete sequence, and at most as many at every other
site"); both sequences use the arrows of each stack in order, so the arrows along which particles have moved into `z`
so far are among the arrows used by `l` (`arrowCount_mono`, IDLA 99-101); hence `z` holds at most as many particles as at
the end of `l`, namely at most one (`moveList_σ_eq_sum`, IDLA 101-104), so the move at `z` is not legal. -/
theorem odometer_le_of_isLegalSeq (ρ : Stacks G) (σ₀ : V → ℤ) {l m : List V}
    (hl : IsCompleteSeq ρ (StackState.init σ₀) l) (hm : IsLegalSeq ρ (StackState.init σ₀) m) (x : V) :
    odometer m x ≤ odometer l x := by
  have key : ∀ m : List V, IsLegalSeq ρ (StackState.init σ₀) m → ∀ x, odometer m x ≤ odometer l x := by
    intro m
    induction m using List.reverseRecOn with
    | nil => intro _ x; simp [odometer]
    | append_singleton m z ih =>
      intro hm x
      obtain ⟨hm', hz⟩ := (isLegalSeq_concat ρ _ m z).1 hm
      have ih' := ih hm'
      have hlt : odometer m z < odometer l z := by
        by_contra hcon
        have heq : odometer m z = odometer l z := le_antisymm (ih' z) (not_lt.1 hcon)
        have e_m := moveList_σ_eq_sum ρ σ₀ m (l.toFinset ∪ m.toFinset)
          (fun y hy => Finset.mem_union_right _ (List.mem_toFinset.2 hy)) z
        have e_l := moveList_σ_eq_sum ρ σ₀ l (l.toFinset ∪ m.toFinset)
          (fun y hy => Finset.mem_union_left _ (List.mem_toFinset.2 hy)) z
        have hsum : ∑ y ∈ l.toFinset ∪ m.toFinset, (arrowCount ρ y z (odometer m y) : ℤ)
            ≤ ∑ y ∈ l.toFinset ∪ m.toFinset, (arrowCount ρ y z (odometer l y) : ℤ) :=
          Finset.sum_le_sum fun y _ => by exact_mod_cast arrowCount_mono ρ y z (ih' y)
        have h1 := hl z
        omega
      by_cases hxz : x = z
      · subst hxz
        rw [odometer_concat, if_pos rfl]
        omega
      · rw [odometer_concat, if_neg hxz]
        exact ih' x
  exact key m hm x

/-- `c.abelianproperty`, the first half (IDLA 110-114, proof 120-122): two complete sequences of legal moves make the same
number of moves at each site. Proof: `odometer_le_of_isLegalSeq` with each of the two sequences in the role of the complete
one. -/
theorem odometer_eq_of_isCompleteSeq (ρ : Stacks G) (σ₀ : V → ℤ) {l₁ l₂ : List V}
    (h₁ : IsLegalSeq ρ (StackState.init σ₀) l₁) (c₁ : IsCompleteSeq ρ (StackState.init σ₀) l₁)
    (h₂ : IsLegalSeq ρ (StackState.init σ₀) l₂) (c₂ : IsCompleteSeq ρ (StackState.init σ₀) l₂) (x : V) :
    odometer l₁ x = odometer l₂ x :=
  le_antisymm (odometer_le_of_isLegalSeq ρ σ₀ c₂ h₁ x) (odometer_le_of_isLegalSeq ρ σ₀ c₁ h₂ x)

/-- `c.abelianproperty`, the second half (IDLA 114-116, proof 122-126): two complete sequences of legal moves produce the
same final configuration, and use the same arrows of each stack. Proof: the final number of particles at `x` is the
initial number, minus the number of moves at `x`, plus the number of arrows pointing to `x` among those used at the
sites (`moveList_σ_eq_sum`), and these numbers are determined by the odometer. -/
theorem moveList_eq_of_isCompleteSeq (ρ : Stacks G) (σ₀ : V → ℤ) {l₁ l₂ : List V}
    (h₁ : IsLegalSeq ρ (StackState.init σ₀) l₁) (c₁ : IsCompleteSeq ρ (StackState.init σ₀) l₁)
    (h₂ : IsLegalSeq ρ (StackState.init σ₀) l₂) (c₂ : IsCompleteSeq ρ (StackState.init σ₀) l₂) :
    moveList ρ (StackState.init σ₀) l₁ = moveList ρ (StackState.init σ₀) l₂ := by
  have hc := odometer_eq_of_isCompleteSeq ρ σ₀ h₁ c₁ h₂ c₂
  ext x
  · rw [moveList_σ_eq_sum ρ σ₀ l₁ (l₁.toFinset ∪ l₂.toFinset)
        (fun y hy => Finset.mem_union_left _ (List.mem_toFinset.2 hy)) x,
      moveList_σ_eq_sum ρ σ₀ l₂ (l₁.toFinset ∪ l₂.toFinset)
        (fun y hy => Finset.mem_union_right _ (List.mem_toFinset.2 hy)) x]
    simp only [hc]
  · rw [moveList_used, moveList_used, hc x]

end LaplacianGrowth.Stack
