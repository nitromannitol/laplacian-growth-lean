import LaplacianGrowth.Continuum.ExercisesBrownianChords

/-!
# Exercise `x.disk-chords`: the `n` arcs (`chapter-continuous-potential-theory.tex`, line 2747, book pin `65beea4`)

The points `p_k = e^{iθ_k}`, `θ_k = α + 2πk/n`, the ends `q_k` of the chords through `z` from them, and the arc from `q_k`
counterclockwise to `q_{k+1}` (`finRotate`). FILL (the bookkeeping of angles): `q_k = e^{i chordAngle z θ_k}`
(`eq_chordEnd`, `exp_chordAngle`); the angle `β` of `q_k` is `chordAngle z θ'` for some `θ' ≡ θ_k` (mod `2π`), and since
`chordAngle z` is increasing with `chordAngle z (θ + 2π) = chordAngle z θ + 2π`, the arc to `q_{k+1}` of length
`δ ∈ (0, 2π]` ends at the angle `chordAngle z (θ' + 2π/n)`. By `integral_poissonUnit_chordAngle` its harmonic measure is
`(1/2π)(2π/n) = 1/n`.
-/

open Complex Real Set MeasureTheory

noncomputable section

namespace LaplacianGrowth.Continuum.ExercisesBrownian

/-- The next point of the `n` equally spaced points is the rotation by `2π/n`. -/
theorem exp_angle_finRotate {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (k : Fin n) :
    exp (((α + 2 * Real.pi * (finRotate n k : ℕ) / n : ℝ) : ℂ) * I) =
      exp (((α + 2 * Real.pi * (k : ℕ) / n + 2 * Real.pi / n : ℝ) : ℂ) * I) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [finRotate_apply]
  by_cases hk : k = Fin.last m
  · subst hk
    rw [Fin.last_add_one, Fin.val_zero, Fin.val_last]
    have e : ((α + 2 * Real.pi * (m : ℕ) / (m + 1 : ℕ) + 2 * Real.pi / (m + 1 : ℕ) : ℝ) : ℂ) * I =
        ((α + 2 * Real.pi * (0 : ℕ) / (m + 1 : ℕ) : ℝ) : ℂ) * I + 2 * π * I := by
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hm ⊢
      field_simp
      ring
    rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · rw [Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last k) hk)]
    congr 3
    push_cast
    ring

/-- Exercise `x.disk-chords`: each of the `n` arcs between consecutive ends of the chords has harmonic measure `1/n`
seen from `z`. -/
theorem disk_chords {z : ℂ} (hz : ‖z‖ < 1) {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (q : Fin n → ℂ)
    (hq : ∀ k : Fin n, ‖q k‖ = 1 ∧ ∃ t : ℝ, 1 < t ∧
      q k = exp (((α + 2 * Real.pi * (k : ℕ) / n : ℝ) : ℂ) * I) +
        t * (z - exp (((α + 2 * Real.pi * (k : ℕ) / n : ℝ) : ℂ) * I)))
    (k : Fin n) (β δ : ℝ) (hβ : exp ((β : ℂ) * I) = q k)
    (hβδ : exp (((β + δ : ℝ) : ℂ) * I) = q (finRotate n k)) (hδ0 : 0 < δ) (hδ : δ ≤ 2 * Real.pi) :
    1 / (2 * Real.pi) * ∫ θ in β..β + δ, (1 - ‖z‖ ^ 2) / ‖exp ((θ : ℂ) * I) - z‖ ^ 2 = 1 / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : ∀ j : Fin n, q j = chordEnd z (exp (((α + 2 * Real.pi * (j : ℕ) / n : ℝ) : ℂ) * I)) := fun j => by
    obtain ⟨h1, t, ht, hqe⟩ := hq j
    exact eq_chordEnd hz (norm_exp_mul_I' _) (zero_lt_one.trans ht).ne' hqe h1
  set θk : ℝ := α + 2 * Real.pi * (k : ℕ) / n with hθk
  -- the angle `β` of `q_k`
  have hexp_int : ∀ (x : ℝ) (m : ℤ), exp (((x + m * (2 * π) : ℝ) : ℂ) * I) = exp ((x : ℂ) * I) := fun x m => by
    rw [show ((x + m * (2 * π) : ℝ) : ℂ) * I = (x : ℂ) * I + m * (2 * π * I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hreal : ∀ x y : ℝ, exp ((x : ℂ) * I) = exp ((y : ℂ) * I) → ∃ m : ℤ, x = y + m * (2 * π) := fun x y h => by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨m, ?_⟩
    have := congrArg Complex.im hm
    simpa using this
  obtain ⟨m, hm⟩ := hreal β (chordAngle z θk) (by rw [hβ, hq' k, exp_chordAngle hz])
  set θ0 := θk + m * (2 * π) with hθ0
  have hβ0 : β = chordAngle z θ0 := by rw [hθ0, chordAngle_add_int_mul, hm]
  -- the angle `β + δ` of `q_{k+1}`
  have hnext : exp (((β + δ : ℝ) : ℂ) * I) = exp ((chordAngle z (θ0 + 2 * π / n) : ℂ) * I) := by
    rw [hβδ, hq', exp_chordAngle hz, exp_angle_finRotate hn,
      show θ0 + 2 * π / n = (θk + 2 * π / n) + m * (2 * π) by rw [hθ0]; ring, hexp_int]
  obtain ⟨j, hj⟩ := hreal _ _ hnext
  have hmono := strictMono_chordAngle hz
  have hD0 : chordAngle z θ0 < chordAngle z (θ0 + 2 * π / n) := hmono (by linarith [div_pos two_pi_pos hnpos])
  have hD1 : chordAngle z (θ0 + 2 * π / n) ≤ chordAngle z θ0 + 2 * π := by
    rw [← chordAngle_add_two_pi]
    refine hmono.monotone (by linarith [div_le_self two_pi_pos.le (by exact_mod_cast hn : (1 : ℝ) ≤ n)])
  have hj0 : j = 0 := by
    have h1 : (j : ℝ) * (2 * π) < 2 * π := by linarith
    have h2 : -(2 * π) < (j : ℝ) * (2 * π) := by linarith
    have h1' : (j : ℝ) < 1 := by nlinarith [pi_pos]
    have h2' : (-1 : ℝ) < j := by nlinarith [pi_pos]
    have : j < 1 := by exact_mod_cast h1'
    have : -1 < j := by exact_mod_cast h2'
    omega
  rw [hj0, Int.cast_zero, zero_mul, add_zero] at hj
  have hint := integral_poissonUnit_chordAngle hz θ0 (θ0 + 2 * π / n)
  simp only [poissonUnit] at hint
  rw [hj, hβ0, hint]
  field_simp
  ring

end LaplacianGrowth.Continuum.ExercisesBrownian
