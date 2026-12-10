import LaplacianGrowth.Growth.RotorAggregate.ExercisesAbelianLineOdometer

/-!
# Rotor aggregation on `ℤ`: all rotors initially East (exercise `x.rotor-1d`, last part)

Solution `chapter-solutions.tex`, lines 3591-3600 ("S"): reflection through the origin maps the initial rotors pointing
West to initial rotors pointing East and preserves the rotor mechanism.

* `reflect`, `moveList_reflect`, `isStackAggregate_reflect`: the reflection `x ↦ -x` of a stack process on `ℤ`, for two
  families of stacks that are reflections of each other.
* `westStack`: the stacks East, West, East, … of the mechanism `(East, West)` with all rotors initially West.
* `rotor_line_east`: the statement of the exercise for all rotors initially East.
-/

namespace LaplacianGrowth.RotorAggregate.ExercisesAbelianLine

open LaplacianGrowth LaplacianGrowth.Stack

/-- The reflection through the origin of a state. -/
def reflect (s : StackState (Fin 1 → ℤ)) : StackState (Fin 1 → ℤ) := ⟨fun x => s.σ (-x), fun x => s.used (-x)⟩

theorem single_neg_apply {M : Type*} [Zero M] (p y : Fin 1 → ℤ) (c : M) :
    (Pi.single p c : (Fin 1 → ℤ) → M) (-y) = (Pi.single (-p) c : (Fin 1 → ℤ) → M) y := by
  simp only [Pi.single_apply, neg_eq_iff_eq_neg]

/-- On `ℤ^1` the function `Pi.single i 1` is the site with coordinate one. -/
theorem single_one (i : Fin 1) : (Pi.single i 1 : Fin 1 → ℤ) = 1 :=
  funext fun j => by
    rw [Subsingleton.elim j i, Pi.single_eq_same]
    rfl

section Reflection

variable {ρ ρ' : Stacks (zd 1)}
  (hrefl : ∀ (x : Fin 1 → ℤ) (j : ℕ), (zd 1).head x (ρ' x j) = -((zd 1).head (-x) (ρ (-x) j)))

include hrefl

/-- A move at `x` with the stacks `ρ` is, after reflection, a move at `-x` with the reflected stacks `ρ'`. -/
theorem move_reflect (s : StackState (Fin 1 → ℤ)) (x : Fin 1 → ℤ) :
    move ρ' (reflect s) (-x) = reflect (move ρ s x) := by
  have hu : (reflect s).used (-x) = s.used x := by
    show s.used (- -x) = s.used x
    rw [neg_neg]
  have hh : (zd 1).head (-x) (ρ' (-x) ((reflect s).used (-x))) = -((zd 1).head x (ρ x (s.used x))) := by
    rw [hu, hrefl, neg_neg]
  refine StackState.ext (funext fun y => ?_) (funext fun y => ?_)
  · show s.σ (-y) - (Pi.single (-x) 1 : (Fin 1 → ℤ) → ℤ) y
        + (Pi.single ((zd 1).head (-x) (ρ' (-x) ((reflect s).used (-x)))) 1 : (Fin 1 → ℤ) → ℤ) y
      = s.σ (-y) - (Pi.single x 1 : (Fin 1 → ℤ) → ℤ) (-y)
        + (Pi.single ((zd 1).head x (ρ x (s.used x))) 1 : (Fin 1 → ℤ) → ℤ) (-y)
    rw [hh, single_neg_apply, single_neg_apply]
  · show s.used (-y) + (Pi.single (-x) 1 : (Fin 1 → ℤ) → ℕ) y
      = s.used (-y) + (Pi.single x 1 : (Fin 1 → ℤ) → ℕ) (-y)
    rw [single_neg_apply]

theorem moveList_reflect (s : StackState (Fin 1 → ℤ)) (l : List (Fin 1 → ℤ)) :
    moveList ρ' (reflect s) (l.map fun x => -x) = reflect (moveList ρ s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, moveList_cons]
    rw [move_reflect hrefl, ih]

theorem isLegalSeq_reflect {s : StackState (Fin 1 → ℤ)} {l : List (Fin 1 → ℤ)} (hl : IsLegalSeq ρ s l) :
    IsLegalSeq ρ' (reflect s) (l.map fun x => -x) := by
  induction l generalizing s with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ : 2 ≤ s.σ x ∧ IsLegalSeq ρ (move ρ s x) l := hl
    have h2 : 2 ≤ (reflect s).σ (-x) := by
      show 2 ≤ s.σ (- -x)
      rw [neg_neg]
      exact hx
    have h3 : IsLegalSeq ρ' (move ρ' (reflect s) (-x)) (l.map fun x => -x) := by
      rw [move_reflect hrefl]
      exact ih hl'
    exact (show 2 ≤ (reflect s).σ (-x) ∧ IsLegalSeq ρ' (move ρ' (reflect s) (-x)) (l.map fun x => -x) from
      ⟨h2, h3⟩)

/-- S 3591-3593: the reflection through the origin of a complete sequence of legal moves is a complete sequence of legal
moves for the reflected stacks and the reflected initial configuration; the set of occupied sites and the odometer are
reflected. -/
theorem isStackAggregate_reflect {σ₀ : (Fin 1 → ℤ) → ℤ} {A : Set (Fin 1 → ℤ)} {v : (Fin 1 → ℤ) → ℕ}
    (h : IsStackAggregate ρ σ₀ A v) :
    IsStackAggregate ρ' (fun x => σ₀ (-x)) {x | -x ∈ A} (fun x => v (-x)) := by
  obtain ⟨l, hl, hc, rfl, rfl⟩ := h
  have hinit : reflect (StackState.init σ₀) = StackState.init fun x => σ₀ (-x) := rfl
  have hm := moveList_reflect hrefl (StackState.init σ₀) l
  rw [hinit] at hm
  refine ⟨l.map fun x => -x, ?_, fun x => ?_, ?_, ?_⟩
  · rw [← hinit]
    exact isLegalSeq_reflect hrefl hl
  · rw [hm]
    exact hc (-x)
  · rw [hm]
    rfl
  · funext x
    have h := List.count_map_of_injective l (fun x : Fin 1 → ℤ => -x) neg_injective (-x)
    simp only [neg_neg] at h
    exact h.symm

end Reflection

/-- The stacks of the rotor mechanism `(East, West)` with all rotors initially pointing West: the successive arrows at
every site are East, West, East, West, … (out-edge `0` of `zd 1` is East, out-edge `1` is West). -/
def westStack : Stacks (zd 1) := fun _ j =>
  if Even j then ⟨0, by show 0 < 2 * 1; omega⟩ else ⟨1, by show 1 < 2 * 1; omega⟩

theorem westStack_head (x : Fin 1 → ℤ) (j : ℕ) :
    (zd 1).head x (westStack x j) = if Even j then x + 1 else x - 1 := by
  unfold westStack
  split_ifs
  · rw [zdAux_head_lt x 0 (by omega) (by omega), single_one]
  · rw [zdAux_head_ge x 1 (by omega) (by omega), single_one]

/-- `x.rotor-1d`, all rotors initially pointing East (S 3591-3600): reflection through the origin maps the initial rotors
pointing West to initial rotors pointing East and preserves the rotor mechanism, so the aggregate is
`{-⌊n/2⌋, …, ⌊(n-1)/2⌋}` and the odometer is given by the formulas of `rotor_line_west` with `x` replaced by `-x`. -/
theorem rotor_line_east {ρ : Stacks (zd 1)}
    (hρ : ∀ (x : Fin 1 → ℤ) (j : ℕ), (zd 1).head x (ρ x j) = if Even j then x - 1 else x + 1) (n : ℕ)
    (hn : 1 ≤ n) :
    (∃ (A : Set (Fin 1 → ℤ)) (v : (Fin 1 → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v) ∧
    ∀ (A : Set (Fin 1 → ℤ)) (v : (Fin 1 → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
      A = {x | -((n / 2 : ℕ) : ℤ) ≤ x 0 ∧ x 0 ≤ (((n - 1) / 2 : ℕ) : ℤ)} ∧
      (∀ k : ℕ, n = 2 * k + 1 → ∀ x : Fin 1 → ℤ,
        (v x : ℤ) = if |x 0| ≤ (k : ℤ) then ((k : ℤ) - |x 0|) * ((k : ℤ) - |x 0| + 1) else 0) ∧
      (∀ k : ℕ, n = 2 * k → ∀ x : Fin 1 → ℤ,
        (v x : ℤ) =
          if -((k : ℤ) - 1) ≤ -(x 0) ∧ -(x 0) ≤ -1 then (-(x 0) + (k : ℤ) - 1) * (-(x 0) + (k : ℤ))
          else if 0 ≤ -(x 0) ∧ -(x 0) ≤ (k : ℤ) - 1 then ((k : ℤ) + x 0) * ((k : ℤ) + x 0 - 1) + 1
          else 0) := by
  have h1 : ∀ (x : Fin 1 → ℤ) (j : ℕ),
      (zd 1).head x (westStack x j) = -((zd 1).head (-x) (ρ (-x) j)) := fun x j => by
    rw [westStack_head, hρ]
    split_ifs <;> abel
  have h2 : ∀ (x : Fin 1 → ℤ) (j : ℕ),
      (zd 1).head x (ρ x j) = -((zd 1).head (-x) (westStack (-x) j)) := fun x j => by
    rw [westStack_head, hρ]
    split_ifs <;> abel
  have hsym : (fun x : Fin 1 → ℤ => (Pi.single 0 (n : ℤ) : (Fin 1 → ℤ) → ℤ) (-x)) = Pi.single 0 (n : ℤ) :=
    funext fun x => by rw [single_neg_apply, neg_zero]
  obtain ⟨⟨A, v, hAv⟩, hall⟩ := rotor_line_west westStack_head n hn
  refine ⟨?_, fun A' v' h' => ?_⟩
  · have h := isStackAggregate_reflect h2 hAv
    rw [hsym] at h
    exact ⟨_, _, h⟩
  · have hr := isStackAggregate_reflect h1 h'
    rw [hsym] at hr
    obtain ⟨hA, hodd, hevn⟩ := hall _ _ hr
    refine ⟨?_, fun k hk x => ?_, fun k hk x => ?_⟩
    · ext x
      have h := Set.ext_iff.1 hA (-x)
      simp only [Set.mem_setOf_eq, neg_neg, Pi.neg_apply] at h
      rw [h, Set.mem_setOf_eq]
      omega
    · have h := hodd k hk (-x)
      simp only [neg_neg, Pi.neg_apply, abs_neg] at h
      exact h
    · have h := hevn k hk (-x)
      simp only [neg_neg, Pi.neg_apply, sub_neg_eq_add] at h
      exact h

end LaplacianGrowth.RotorAggregate.ExercisesAbelianLine
