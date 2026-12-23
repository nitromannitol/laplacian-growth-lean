/-
Stack fields: the lattice Laplacian, the period four of the stack, and the current with its bounded error.
-/
import LaplacianGrowth.Rotor.Aligned.Defs
import LaplacianGrowth.Lattice.Properties

namespace AlignedRotor

open LaplacianGrowth

/-! ### The four steps -/

theorem step_zero : step 0 = unitStep 0 := by
  funext i; fin_cases i <;> simp [step, unitStep]

theorem step_one : step 1 = unitStep 1 := by
  funext i; fin_cases i <;> simp [step, unitStep]

theorem step_two : step 2 = -unitStep 0 := by
  funext i; fin_cases i <;> simp [step, unitStep]

theorem step_three : step 3 = -unitStep 1 := by
  funext i; fin_cases i <;> simp [step, unitStep]

/-- The Laplacian written with the two positive unit steps. -/
theorem lap_eq_sum_unitStep (f : Z2 → ℝ) (x : Z2) :
    lap f x = ∑ i, (f (x + unitStep i) + f (x - unitStep i) - 2 * f x) := by
  simp only [lap, Fin.sum_univ_four, Fin.sum_univ_two, step_zero, step_one, step_two, step_three, ← sub_eq_add_neg]
  ring

theorem LapEq_holds : LapEq := by
  intro f x
  rw [lap_eq_sum_unitStep, zd_laplacian_apply]
  rfl

/-! ### Departure counts -/

theorem dep_add_four (d : Fin 4) (m k : ℤ) : dep d (m + 4 * k) = dep d m + k := by
  unfold dep; omega

/-- The four directions share the `m` departures. -/
theorem sum_dep (m : ℤ) : ∑ d : Fin 4, dep d m = m := by
  simp [Fin.sum_univ_four, dep]; omega

theorem topDir_add_four (m k : ℤ) : topDir (m + 4 * k) = topDir m := by
  unfold topDir
  exact congrArg _ (Fin.ext (by simp [Int.add_mul_emod_self_left]))

theorem ShiftFour_holds : ShiftFour := by
  intro u k
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp only [inflow, dep_add_four, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · simp only [topSite, topDir_add_four]

/-! ### The current -/

/-- `div j = -inflow`, in the integers. -/
theorem sum_cur_sub (u : Z2 → ℤ) (x : Z2) : ∑ i, (cur u i x - cur u i (x - unitStep i)) = -inflow u x := by
  have h := sum_dep (u x)
  simp only [Fin.sum_univ_four] at h
  simp only [inflow, Fin.sum_univ_four, Fin.sum_univ_two, step_zero, step_one, step_two, step_three, sub_neg_eq_add,
    cur, sub_add_cancel, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

theorem divg_cur (u : Z2 → ℤ) (x : Z2) : divg (fun i x => (cur u i x : ℝ)) x = -(inflow u x : ℝ) := by
  have h := congrArg (fun m : ℤ => (m : ℝ)) (sum_cur_sub u x)
  simpa [divg] using h

/-- Four times the error field is an integer between `-3` and `3`. -/
theorem abs_errField_le_three_quarters (u : Z2 → ℤ) (i : Fin 2) (x : Z2) : |errField u i x| ≤ 3 / 4 := by
  have key : -3 ≤ 4 * cur u i x + u (x + unitStep i) - u x - (![2, -2] : Fin 2 → ℤ) i ∧
      4 * cur u i x + u (x + unitStep i) - u x - (![2, -2] : Fin 2 → ℤ) i ≤ 3 := by
    fin_cases i <;> simp [cur, dep] <;> omega
  have hc : (![1 / 2, -1 / 2] : Fin 2 → ℝ) i = ((![2, -2] : Fin 2 → ℤ) i : ℝ) / 4 := by
    fin_cases i <;> norm_num
  have h1 : (-3 : ℝ) ≤ 4 * (cur u i x : ℝ) + u (x + unitStep i) - u x - ((![2, -2] : Fin 2 → ℤ) i : ℝ) := by
    exact_mod_cast key.1
  have h2 : 4 * (cur u i x : ℝ) + u (x + unitStep i) - u x - ((![2, -2] : Fin 2 → ℤ) i : ℝ) ≤ 3 := by
    exact_mod_cast key.2
  rw [abs_le, errField, hc]
  constructor <;> linarith

/-- `Δ (u/4) = inflow + div b`. -/
theorem lap_quarter (u : Z2 → ℤ) (x : Z2) :
    lap (fun y => (u y : ℝ) / 4) x = inflow u x + divg (errField u) x := by
  have h := divg_cur u x
  rw [lap_eq_sum_unitStep]
  simp only [divg, errField, Fin.sum_univ_two, sub_add_cancel] at h ⊢
  linarith

theorem StackField_holds : StackField := fun u =>
  ⟨divg_cur u, fun i x => (abs_errField_le_three_quarters u i x).trans (by norm_num), lap_quarter u⟩

end AlignedRotor
