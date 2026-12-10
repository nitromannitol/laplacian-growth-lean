import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Affine and bounded, hence constant

`chapter-rotor-basic.tex` at `65beea4`, `c.degree-three-recurrence`, Step 1, lines 1943-1944: "So `h_j` is affine in `j`, and
being bounded, it is constant, equal to `h_0 = 1`."

The two facts about a real sequence used there: a sequence with `2 h_j = h_{j-1} + h_{j+1}` for `j ≥ 1` is affine in `j`
(`affine_of_harmonic`), and an affine sequence with `h_0 = 1` and `0 ≤ h_j ≤ 1` is constant, equal to `1`
(`const_of_affine_bounded`). The probabilities `h_j` themselves are defined in `Rotor/AdaptiveSampling.lean` (`reachProb`).
-/

namespace LaplacianGrowth

/-- Book line 1943, "So `h_j` is affine in `j`": from `2 h_j = h_{j-1} + h_{j+1}` for `j ≥ 1`, `h_n = h_0 + n (h_1 - h_0)`. -/
theorem affine_of_harmonic (h : ℕ → ℝ) (hh : ∀ j, 1 ≤ j → 2 * h j = h (j - 1) + h (j + 1)) :
    ∀ n : ℕ, h n = h 0 + n * (h 1 - h 0)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have e1 := affine_of_harmonic h hh n
    have e2 := affine_of_harmonic h hh (n + 1)
    have e3 := hh (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at e3
    push_cast at e1 e2 ⊢
    linarith

/-- Book lines 1943-1944, "and being bounded, it is constant, equal to `h_0 = 1`": an affine sequence with `h_0 = 1` and
`0 ≤ h_n ≤ 1` has `h_1 = 1` (otherwise `h_n = 1 - n (1 - h_1) < 0` for large `n`), so `h_n = 1` for every `n`. -/
theorem const_of_affine_bounded (h : ℕ → ℝ) (haff : ∀ n : ℕ, h n = h 0 + n * (h 1 - h 0)) (h0 : h 0 = 1)
    (hnn : ∀ n, 0 ≤ h n) (hle : ∀ n, h n ≤ 1) : ∀ n, h n = 1 := by
  have h1 : h 1 = 1 := by
    by_contra hne
    have hpos : 0 < 1 - h 1 := lt_of_le_of_ne (by linarith [hle 1]) (fun e => hne (by linarith))
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - h 1))
    have hn' : 1 < (n : ℝ) * (1 - h 1) := by
      rw [div_lt_iff₀ hpos] at hn
      exact hn
    have := hnn n
    rw [haff n, h0] at this
    linarith
  intro n
  rw [haff n, h0, h1]
  ring

end LaplacianGrowth
