import LaplacianGrowth.Rotor.ExercisesFLattice

/-!
# Uniform rotor walk on the `F`-lattice: the inequality of `t.quant-recurrence` fails for every `a > 1`

`chapter-rotor-basic.tex` (book `65beea4`), lines 2505-2518; solution `chapter-solutions.tex`, lines 5315-5318 ("S"), for
the last claim. The lemma takes the bound `ℙ{u_t(0) = 1} ≥ 1/(2t-1)` (`NoReturnBound`) as hypothesis.
-/

namespace LaplacianGrowth.ExercisesFLattice

open MeasureTheory Digraph

/-- For `a > 1` and `t ≥ 2^{1/(a-1)}`: `t^{-a} < 1/(2t-1)`, since `t^a = t^{a-1} t ≥ 2t > 2t - 1`. -/
theorem rpow_neg_lt_inv_two_mul_sub_one {a t : ℝ} (ha : 1 < a) (ht2 : 2 ≤ t)
    (ht : (2 : ℝ) ^ (1 / (a - 1)) ≤ t) : t ^ (-a) < 1 / (2 * t - 1) := by
  have ht0 : 0 < t := by linarith
  have h2 : (2 : ℝ) ≤ t ^ (a - 1) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) ht (by linarith : (0 : ℝ) ≤ a - 1)
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one] at h1
  have hpow : t ^ a = t ^ (a - 1) * t := by
    rw [← Real.rpow_add_one ht0.ne']
    ring_nf
  have hlt : 2 * t - 1 < t ^ a := by
    rw [hpow]
    nlinarith
  rw [Real.rpow_neg ht0.le, ← one_div]
  exact one_div_lt_one_div_of_lt (by linarith) hlt

/-- S 5315-5318 (book `65beea4`): "If `a > 1` and `c > 0`, then `c log t > 1` and `t^{a-1} > 2` for large `t`, so
`ℙ{u_t(0) < c log t} ≥ ℙ{u_t(0) = 1} ≥ 1/(2t-1) > t^{-a}`, and the inequality of `t.quant-recurrence` fails."
Large `t`: `t ≥ e^{1/c}` (so `c log t > 1`) and `t ≥ 2^{1/(a-1)}` (so `t^{a-1} ≥ 2`, enough for
`1/(2t-1) > t^{-a}`: `rpow_neg_lt_inv_two_mul_sub_one`). -/
theorem quant_fails (hb : NoReturnBound) {a c : ℝ} (ha : 1 < a) (hc : 0 < c) :
    ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
      ENNReal.ofReal ((t : ℝ) ^ (-a)) <
        DirectedLattice.fLattice.digraph.uniformRotorLaw
          {ρ | ((DirectedLattice.fLattice.digraph.rotorOdometer ρ 0 t 0 : ℕ) : ℝ) < c * Real.log t} := by
  refine ⟨max 2 (max (⌈Real.exp (1 / c)⌉₊ + 1) ⌈(2 : ℝ) ^ (1 / (a - 1))⌉₊), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hexp : Real.exp (1 / c) < t := by
    have h1 : Real.exp (1 / c) ≤ ⌈Real.exp (1 / c)⌉₊ := Nat.le_ceil _
    have h2 : (⌈Real.exp (1 / c)⌉₊ + 1 : ℝ) ≤ t := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
    linarith
  have hroot : (2 : ℝ) ^ (1 / (a - 1)) ≤ t := by
    have h1 : (2 : ℝ) ^ (1 / (a - 1)) ≤ ⌈(2 : ℝ) ^ (1 / (a - 1))⌉₊ := Nat.le_ceil _
    have h2 : (⌈(2 : ℝ) ^ (1 / (a - 1))⌉₊ : ℝ) ≤ t := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
    linarith
  -- `c log t > 1`
  have hlog : 1 < c * Real.log t := by
    have h1 : 1 / c < Real.log t := by
      rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
      exact hexp
    have h2 := mul_lt_mul_of_pos_left h1 hc
    rwa [mul_one_div_cancel hc.ne'] at h2
  have hsub : noReturn t ⊆
      {ρ | ((DirectedLattice.fLattice.digraph.rotorOdometer ρ 0 t 0 : ℕ) : ℝ) < c * Real.log t} := by
    intro ρ hρ
    have h1 : DirectedLattice.fLattice.digraph.rotorOdometer ρ 0 t 0 = 1 := hρ
    show ((DirectedLattice.fLattice.digraph.rotorOdometer ρ 0 t 0 : ℕ) : ℝ) < c * Real.log t
    rw [h1, Nat.cast_one]
    exact hlog
  calc ENNReal.ofReal ((t : ℝ) ^ (-a)) < ENNReal.ofReal (1 / (2 * (t : ℝ) - 1)) :=
        (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 (by linarith))).2
          (rpow_neg_lt_inv_two_mul_sub_one ha htR hroot)
    _ ≤ DirectedLattice.fLattice.digraph.uniformRotorLaw (noReturn t) := hb t ht2
    _ ≤ _ := measure_mono hsub

end LaplacianGrowth.ExercisesFLattice
