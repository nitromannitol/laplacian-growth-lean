import LaplacianGrowth.Potential.ExercisesBallEscape
import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.PolynomialGrowth

/-!
# The probability of leaving a ball of `ℤ²` before returning to the centre

The solution of the exercise `x.numberofreturns` of `chapter-discrete-potential-theory.tex` (book pin `65beea4`;
`chapter-solutions.tex`, lines 2238-2256): with `B = 𝔹^∙(0, r)` and `q = P_0{τ_{∂B} < τ_0^+}`,
`q = 1/(4 𝒢_B(0, 0))` (`ExercisesBall.escape_mul_killedGreen`), by `l.ballgreens`(b)
`4 𝒢_B(0, 0) = (2/π)(log r + γ_E + (3/2) log 2) + O(r⁻¹)`, and "taking the reciprocal proves the formula".
-/

namespace LaplacianGrowth.ExercisesBall

open LaplacianGrowth Digraph

/-- "Taking the reciprocal" (`chapter-solutions.tex`, line 2255): if `q a = 1`, `0 ≤ q ≤ 1`, `|a - b| ≤ E`,
`b ≥ L > 0` and `E ≤ K`, then `|q - 1/b| ≤ E (1 + K)/L²`. (From `q ≤ 1`, `a ≥ 1`; with `a ≥ L - K` this gives
`a ≥ L/(1 + K)`.) FILL: the print gives no estimate for the reciprocal; this elementary bound gives the
`O(1/(r log² r))`. -/
theorem abs_sub_inv_le {q a b E K L : ℝ} (hqa : q * a = 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hab : |a - b| ≤ E)
    (hL : 0 < L) (hbL : L ≤ b) (hEK : E ≤ K) : |q - 1 / b| ≤ E * (1 + K) / L ^ 2 := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hab
  have hK0 : 0 ≤ K := hE0.trans hEK
  have ha0 : 0 < a := by
    rcases lt_trichotomy a 0 with h | h | h
    · nlinarith [mul_nonneg hq0 (neg_nonneg.2 h.le)]
    · rw [h, mul_zero] at hqa
      exact absurd hqa (by norm_num)
    · exact h
  have ha1 : 1 ≤ a := by nlinarith [mul_le_mul_of_nonneg_right hq1 ha0.le]
  have hb0 : 0 < b := lt_of_lt_of_le hL hbL
  have habs := abs_le.1 hab
  have haL : L ≤ (1 + K) * a := by nlinarith [mul_le_mul_of_nonneg_left ha1 hK0]
  have hq : q = 1 / a := by
    rw [eq_div_iff ha0.ne']
    exact hqa
  have hdiff : q - 1 / b = (b - a) / (a * b) := by
    rw [hq, div_sub_div _ _ ha0.ne' hb0.ne', one_mul, mul_one]
  rw [hdiff, abs_div, abs_of_pos (mul_pos ha0 hb0), div_le_div_iff₀ (mul_pos ha0 hb0) (pow_pos hL 2)]
  have h1 : |b - a| ≤ E := by rw [abs_sub_comm]; exact hab
  have h2 : L ^ 2 ≤ (1 + K) * (a * b) := by
    calc L ^ 2 = L * L := by ring
      _ ≤ (1 + K) * a * b := mul_le_mul haL hbL hL.le (hL.le.trans haL)
      _ = (1 + K) * (a * b) := by ring
  calc |b - a| * L ^ 2 ≤ E * L ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ E * ((1 + K) * (a * b)) := mul_le_mul_of_nonneg_left h2 hE0
    _ = E * (1 + K) * (a * b) := by ring

/-- `4 κ = (2/π)(γ_E + (3/2) log 2)` for `κ = (2 γ_E + log 8)/(4π)` (the constant of `l.ballgreens`(b), written as in
`chapter-solutions.tex`, lines 2247-2253). -/
theorem four_mul_potentialKappa :
    4 * potentialKappa = 2 / Real.pi * (Real.eulerMascheroniConstant + 3 / 2 * Real.log 2) := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  unfold potentialKappa
  rw [h8]
  ring

/-- `x.numberofreturns` (`chapter-solutions.tex`, lines 2238-2256): there is `C` such that for every real `r ≥ 2`,
`|P_0{τ_{∂𝔹^∙(0, r)} < τ_0^+} - (π/2)/(γ_E + (3/2) log 2 + log r)| ≤ C/(r log² r)`. -/
theorem numberofreturns : ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r →
    |(driverLaw {ω | hitTime ((zd 2).outerBoundary (zdBall 2 r)) ((zd 2).walkPath 0 ω) <
          returnTime {0} ((zd 2).walkPath 0 ω)}).toReal -
        (Real.pi / 2) / (Real.eulerMascheroniConstant + 3 / 2 * Real.log 2 + Real.log r)| ≤
      C / (r * Real.log r ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := BallGreens.ballgreens_two
  have hπ : 0 < Real.pi := Real.pi_pos
  have hγ : 0 < Real.eulerMascheroniConstant := by linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * |C₀| * (1 + 4 * |C₀|) * (Real.pi / 2) ^ 2, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos (by linarith)
  -- the escape probability times `4 𝒢_B(0, 0)` is `1`
  have hesc := escape_mul_killedGreen (d := 2) (by norm_num) (PolynomialGrowth.finite_zdBall r)
    (BallGreens.zero_mem_zdBall hr0)
  have hesc' : (driverLaw {ω | hitTime ((zd 2).outerBoundary (zdBall 2 r)) ((zd 2).walkPath 0 ω) <
      returnTime {0} ((zd 2).walkPath 0 ω)}).toReal * (4 * (zdKilledGreen 2 (zdBall 2 r) 0 0).toReal) = 1 := by
    push_cast at hesc
    linarith
  have hq1 : (driverLaw {ω | hitTime ((zd 2).outerBoundary (zdBall 2 r)) ((zd 2).walkPath 0 ω) <
      returnTime {0} ((zd 2).walkPath 0 ω)}).toReal ≤ 1 := by
    haveI : MeasureTheory.IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
    exact (ENNReal.toReal_mono ENNReal.one_ne_top MeasureTheory.prob_le_one).trans_eq ENNReal.toReal_one
  -- `l.ballgreens`(b), multiplied by `4`
  have hb := (hC₀ r hr).2
  have hab : |4 * (zdKilledGreen 2 (zdBall 2 r) 0 0).toReal -
      2 / Real.pi * (Real.eulerMascheroniConstant + 3 / 2 * Real.log 2 + Real.log r)| ≤ 4 * |C₀| * r⁻¹ := by
    have e : 4 * (zdKilledGreen 2 (zdBall 2 r) 0 0).toReal -
        2 / Real.pi * (Real.eulerMascheroniConstant + 3 / 2 * Real.log 2 + Real.log r) =
        4 * ((zdKilledGreen 2 (zdBall 2 r) 0 0).toReal - (1 / (2 * Real.pi) * Real.log r + potentialKappa)) := by
      have h4 := four_mul_potentialKappa
      have hπ' : Real.pi ≠ 0 := hπ.ne'
      have e2 : 4 * (1 / (2 * Real.pi) * Real.log r) = 2 / Real.pi * Real.log r := by
        field_simp
        ring
      linarith
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hrinv : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₀) hrinv]
  have hrinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hEK : 4 * |C₀| * r⁻¹ ≤ 4 * |C₀| := by nlinarith [mul_le_mul_of_nonneg_left hrinv (abs_nonneg C₀)]
  have hbL : 2 / Real.pi * Real.log r ≤
      2 / Real.pi * (Real.eulerMascheroniConstant + 3 / 2 * Real.log 2 + Real.log r) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have key := abs_sub_inv_le hesc' ENNReal.toReal_nonneg hq1 hab (mul_pos (by positivity) hlogr) hbL hEK
  have htarget : 1 / (2 / Real.pi * (Real.eulerMascheroniConstant + 3 / 2 * Real.log 2 + Real.log r)) =
      (Real.pi / 2) / (Real.eulerMascheroniConstant + 3 / 2 * Real.log 2 + Real.log r) := by
    rw [one_div, mul_inv, inv_div, ← div_eq_mul_inv]
  rw [htarget] at key
  refine key.trans (le_of_eq ?_)
  field_simp

end LaplacianGrowth.ExercisesBall
