import LaplacianGrowth.Stack.Existence

/-!
# The abelian property for rotor stacks (exercise `x.rotor-abelian`)

`chapter-rotor-router-single-source.tex`, lines 700-707; solution `chapter-solutions.tex`, lines 3474-3489 ("S").

* `length_le_of_isLegalSeq` (S 3478-3480): by `l.abelianproperty`, a finite sequence of legal moves makes at most as many
  moves at each site as a complete sequence, so it is not longer.
* `exists_not_isLegalSeq` (S 3480-3481): no sequence of legal moves has infinitely many moves.
* `rotor_abelian` (S 3475-3489): for rotor stacks on `ℤ^d`, a complete sequence of legal moves exists, every way of
  making legal moves ends, and all complete sequences of legal moves give the same final particle configuration and the
  same arrows used at every site.
-/

namespace LaplacianGrowth.RotorAggregate.ExercisesAbelian

open LaplacianGrowth LaplacianGrowth.Stack

variable {V : Type*} [DecidableEq V] {G : Digraph V}

/-- S 3478-3480: by `l.abelianproperty` (`odometer_le_of_isLegalSeq`), every finite sequence `m` of legal moves makes at
most `v(x)` moves at each site `x`, `v` the odometer of a complete sequence `l`; hence `m` has at most as many moves as
`l` (FILL: a list in which every site occurs at most as often as in `l` is not longer than `l`). -/
theorem length_le_of_isLegalSeq (ρ : Stacks G) (σ₀ : V → ℤ) {l m : List V}
    (hl : IsCompleteSeq ρ (StackState.init σ₀) l) (hm : IsLegalSeq ρ (StackState.init σ₀) m) :
    m.length ≤ l.length :=
  (List.subperm_ext_iff.2 fun x _ => odometer_le_of_isLegalSeq ρ σ₀ hl hm x).length_le

/-- S 3480-3481: "so no legal sequence has infinitely many moves". If a complete sequence `l` exists, then for every
infinite sequence of sites `f` some initial segment of `f` is not a sequence of legal moves: the segment of length
`|l| + 1` is longer than `l` (`length_le_of_isLegalSeq`). -/
theorem exists_not_isLegalSeq (ρ : Stacks G) (σ₀ : V → ℤ) {l : List V}
    (hl : IsCompleteSeq ρ (StackState.init σ₀) l) (f : ℕ → V) :
    ∃ k : ℕ, ¬ IsLegalSeq ρ (StackState.init σ₀) ((List.range k).map f) := by
  refine ⟨l.length + 1, fun hm => ?_⟩
  have h := length_le_of_isLegalSeq ρ σ₀ hl hm
  rw [List.length_map, List.length_range] at h
  omega

/-- The abelian property for rotor stacks (S 3475-3489). Fix rotor stacks `ρ` on `ℤ^d` and an initial configuration
`σ₀ ≥ 0` of finitely many particles. (1) Moving the particles one at a time, each until it first reaches an unoccupied
site, gives a finite complete sequence of legal moves (S 3475-3478: `IsRotorStack.exists_isStackAggregate`, the library
form of Section `s.rotor.point.inner`, a particle that follows the successive arrows leaves every finite set). (2) No
sequence of legal moves has infinitely many moves (S 3478-3481, `exists_not_isLegalSeq`), so making legal moves in an
arbitrary order as long as one exists ends, and then no site contains two particles: the sequence is complete
(S 3481-3483). (3) By `c.abelianproperty` (`moveList_eq_of_isCompleteSeq`), all complete sequences of legal moves give the
same final particle configuration and the same number of arrows used at every site, hence the same aggregate and the
same remaining stacks, that is the same final rotor configuration (S 3483-3488). -/
theorem rotor_abelian {d : ℕ} {ρ : Stacks (zd d)} (h : IsRotorStack ρ) {σ₀ : (Fin d → ℤ) → ℤ} (h₀ : ∀ x, 0 ≤ σ₀ x)
    (hfin : (Function.support σ₀).Finite) :
    (∃ l : List (Fin d → ℤ), IsLegalSeq ρ (StackState.init σ₀) l ∧ IsCompleteSeq ρ (StackState.init σ₀) l) ∧
    (∀ f : ℕ → (Fin d → ℤ), ∃ k : ℕ, ¬ IsLegalSeq ρ (StackState.init σ₀) ((List.range k).map f)) ∧
    ∀ l₁ l₂ : List (Fin d → ℤ),
      IsLegalSeq ρ (StackState.init σ₀) l₁ → IsCompleteSeq ρ (StackState.init σ₀) l₁ →
      IsLegalSeq ρ (StackState.init σ₀) l₂ → IsCompleteSeq ρ (StackState.init σ₀) l₂ →
        {x | (moveList ρ (StackState.init σ₀) l₁).σ x = 1} = {x | (moveList ρ (StackState.init σ₀) l₂).σ x = 1} ∧
          ∀ (x : Fin d → ℤ) (j : ℕ),
            ρ x ((moveList ρ (StackState.init σ₀) l₁).used x + j) =
              ρ x ((moveList ρ (StackState.init σ₀) l₂).used x + j) := by
  obtain ⟨A, v, l, hl, hc, -, -⟩ := h.exists_isStackAggregate h₀ hfin
  refine ⟨⟨l, hl, hc⟩, exists_not_isLegalSeq ρ σ₀ hc, fun l₁ l₂ h₁ c₁ h₂ c₂ => ?_⟩
  rw [moveList_eq_of_isCompleteSeq ρ σ₀ h₁ c₁ h₂ c₂]
  exact ⟨rfl, fun _ _ => rfl⟩

end LaplacianGrowth.RotorAggregate.ExercisesAbelian
