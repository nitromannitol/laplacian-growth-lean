/-
The mechanism and the process that releases the particles one at a time.
-/
import LaplacianGrowth.Rotor.Aligned.Statements

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack

/-! ### The departures -/

/-- The `j`-th departure from `x` depends on `j` modulo `4` only. -/
theorem alignedStack_eq (x : Fin 2 → ℤ) (j : ℕ) (r : Fin 4) (h : j % 4 = r.val) :
    alignedStack x j = (![0, 3, 2, 1] : Fin 4 → Fin 4) r := by
  unfold alignedStack
  exact congrArg _ (Fin.ext h)

theorem alignedStack_departures_holds : alignedStack_departures := by
  intro x k
  rw [alignedStack_eq x (4 * k) 0 (by simp), alignedStack_eq x (4 * k + 1) 1 (by simp [Nat.add_mod]),
    alignedStack_eq x (4 * k + 2) 2 (by simp [Nat.add_mod]), alignedStack_eq x (4 * k + 3) 3 (by simp [Nat.add_mod])]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show x + Pi.single (0 : Fin 2) 1 = x + ![1, 0]
    congr 1; funext i; fin_cases i <;> rfl
  · show x - Pi.single (1 : Fin 2) 1 = x + ![0, -1]
    rw [sub_eq_add_neg]; congr 1; funext i; fin_cases i <;> rfl
  · show x - Pi.single (0 : Fin 2) 1 = x + ![-1, 0]
    rw [sub_eq_add_neg]; congr 1; funext i; fin_cases i <;> rfl
  · show x + Pi.single (1 : Fin 2) 1 = x + ![0, 1]
    congr 1; funext i; fin_cases i <;> rfl

theorem alignedStack_isRotorStack_holds : alignedStack_isRotorStack := by
  intro x
  constructor
  · intro j
    have h : (j + (zd 2).deg x) % 4 = j % 4 := Nat.add_mod_right j 4
    exact congrArg (![0, 3, 2, 1] : Fin 4 → Fin 4) (Fin.ext h)
  · show Function.Injective fun i : Fin 4 => (![0, 3, 2, 1] : Fin 4 → Fin 4) ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩
    decide

/-! ### Releasing the particles one at a time -/

/-- A particle released on top of finitely many occupied sites reaches an unoccupied site. -/
theorem exists_newWalk_unoccupied {s : StackState (Fin 2 → ℤ)} (hs : (Function.support s.σ).Finite) :
    ∃ t, s.σ (newWalk s t).2 = 0 := by
  obtain ⟨t, ht⟩ := exists_stackWalk_notMem (ρ := alignedStack)
    (fun _ _ h m => IsRotorStack.abs_stackDisc_le alignedStack_isRotorStack_holds h m)
    ⟨s.σ + Pi.single 0 1, s.used⟩ 0 hs.toFinset
  exact ⟨t, by simpa [newWalk] using ht⟩

/-- `n` particles at the origin: none of the counts is negative. -/
theorem init_single_nonneg (n : ℕ) (x : Fin 2 → ℤ) :
    0 ≤ (StackState.init (Pi.single 0 (n : ℤ)) : StackState (Fin 2 → ℤ)).σ x := by
  show 0 ≤ (Pi.single 0 (n : ℤ) : (Fin 2 → ℤ) → ℤ) x
  rw [Pi.single_apply]
  split_ifs <;> omega

/-- `n` particles at the origin occupy finitely many sites. -/
theorem support_init_single_finite (n : ℕ) :
    (Function.support (StackState.init (Pi.single 0 (n : ℤ)) : StackState (Fin 2 → ℤ)).σ).Finite :=
  (Set.finite_singleton 0).subset Pi.support_single_subset

/-- The state `released n` is reached from `n` particles at the origin by legal moves, and holds at most one particle at
each site. -/
theorem exists_isLegalSeq_released (n : ℕ) :
    ∃ l : List (Fin 2 → ℤ), IsLegalSeq alignedStack (StackState.init (Pi.single 0 (n : ℤ))) l ∧
      moveList alignedStack (StackState.init (Pi.single 0 (n : ℤ))) l = released n ∧ ∀ x, (released n).σ x ≤ 1 := by
  induction n with
  | zero =>
    refine ⟨[], trivial, ?_, fun x => ?_⟩
    · show StackState.init (Pi.single 0 ((0 : ℕ) : ℤ)) = StackState.init 0
      rw [Nat.cast_zero, Pi.single_zero]
    · show (0 : ℤ) ≤ 1
      norm_num
  | succ n ih =>
    obtain ⟨l, hl, hm, h1⟩ := ih
    have h0 : ∀ x, 0 ≤ (released n).σ x := hm ▸ moveList_σ_nonneg _ (init_single_nonneg n) hl
    have hfin : (Function.support (released n).σ).Finite :=
      hm ▸ support_moveList_finite _ (support_init_single_finite n) l
    have hstop : (released n).σ (newWalk (released n) (stopTime (released n))).2 = 0 :=
      Nat.sInf_mem (exists_newWalk_unoccupied hfin)
    have hbefore : ∀ i < stopTime (released n), (released n).σ (newWalk (released n) i).2 = 1 := by
      intro i hi
      have hne : (released n).σ (newWalk (released n) i).2 ≠ 0 := Nat.notMem_of_lt_sInf hi
      have := h0 (newWalk (released n) i).2
      have := h1 (newWalk (released n) i).2
      omega
    -- the state with the new particle waiting at the origin
    set s' : StackState (Fin 2 → ℤ) := ⟨(released n).σ + Pi.single 0 1, (released n).used⟩ with hs'
    have hinit : (⟨(StackState.init (Pi.single 0 (n : ℤ))).σ + Pi.single 0 1,
        (StackState.init (Pi.single 0 (n : ℤ)) : StackState (Fin 2 → ℤ)).used⟩ : StackState (Fin 2 → ℤ))
          = StackState.init (Pi.single 0 ((n + 1 : ℕ) : ℤ)) := by
      refine StackState.ext ?_ rfl
      show Pi.single 0 (n : ℤ) + Pi.single 0 1 = (Pi.single 0 ((n + 1 : ℕ) : ℤ) : (Fin 2 → ℤ) → ℤ)
      rw [← Pi.single_add, Nat.cast_add, Nat.cast_one]
    have hc : ∀ x : Fin 2 → ℤ, 0 ≤ (Pi.single 0 1 : (Fin 2 → ℤ) → ℤ) x := fun x => by
      rw [Pi.single_apply]
      split_ifs <;> omega
    have hl₁ : IsLegalSeq alignedStack (StackState.init (Pi.single 0 ((n + 1 : ℕ) : ℤ))) l := hinit ▸ hl.add_σ hc
    have hm₁ : moveList alignedStack (StackState.init (Pi.single 0 ((n + 1 : ℕ) : ℤ))) l = s' := by
      rw [← hinit, moveList_add_σ, hm]
    have hl₂ : IsLegalSeq alignedStack s' (stackPath alignedStack s' 0 (stopTime (released n))) :=
      isLegalSeq_stackPath _ (η := (released n).σ) rfl hbefore
    refine ⟨l ++ stackPath alignedStack s' 0 (stopTime (released n)),
      (isLegalSeq_append _ _ _ _).2 ⟨hl₁, hm₁.symm ▸ hl₂⟩, ?_, fun x => ?_⟩
    · rw [moveList_append, hm₁, ← stackWalk_fst]
      rfl
    · change (stackWalk alignedStack s' 0 (stopTime (released n))).1.σ x ≤ 1
      change (released n).σ (stackWalk alignedStack s' 0 (stopTime (released n))).2 = 0 at hstop
      rw [stackWalk_σ alignedStack (s := s') (z := 0) (η := (released n).σ) rfl, Pi.add_apply, Pi.single_apply]
      split_ifs with h
      · rw [h, hstop]
        norm_num
      · have := h1 x
        omega

theorem alignedRelease_holds : alignedRelease := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · obtain ⟨l, -, hm, -⟩ := exists_isLegalSeq_released n
    exact exists_newWalk_unoccupied (hm ▸ support_moveList_finite _ (support_init_single_finite n) l)
  · obtain ⟨l, hl, hm, h1⟩ := exists_isLegalSeq_released n
    have hc : IsCompleteSeq alignedStack (StackState.init (Pi.single 0 (n : ℤ))) l := fun x => by
      rw [hm]
      exact h1 x
    refine ⟨{x | (released n).σ x = 1}, funext fun x => ?_, l, hl, hc, by rw [hm], funext fun x => ?_⟩
    · have h0 : 0 ≤ (released n).σ x := hm ▸ moveList_σ_nonneg _ (init_single_nonneg n) hl x
      have := h1 x
      by_cases h : (released n).σ x = 1
      · rw [Set.indicator_of_mem (show x ∈ {x | (released n).σ x = 1} from h)]
        exact h
      · rw [Set.indicator_of_notMem (show x ∉ {x | (released n).σ x = 1} from h)]
        omega
    · rw [← hm, moveList_used]
      exact Nat.zero_add _

end AlignedRotor
