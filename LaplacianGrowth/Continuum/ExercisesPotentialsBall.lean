import LaplacianGrowth.Continuum.BallPotential

/-!
# The potential of a uniform ball at its centre (`chapter-solutions.tex` lines 1180 and 1209, book pin `65beea4`)

Exercises `x.potentialofaballdg3` (solution lines 1152-1181) and `x.potentialofaballd2` (solution lines 1183-1210)
treat three cases: `|x| ≥ r`, `0 < |x| < r` (both by Newton's shell theorem, the library's
`BallPotential.contPotential_ball_of_three_le` and `BallPotential.contPotential_ball_two`), and the centre `x = 0`:
"At `x = 0`, direct integration gives `r²/(2(d-2))`" (line 1180) and "Direct integration gives the same formula at
`x = 0`" (line 1209). This file is that separate case: in spherical shells about `0`, `𝒢(-y) = G(|y|)` is constant on
each shell (`𝒢` is radial, `eq:greenkernel`), so `𝒢1_B(0) = ∫_0^r d ω_d s^{d-1} G(s) ds`.
-/

open MeasureTheory Set Metric

namespace LaplacianGrowth.Continuum.ExercisesPotentials

open LaplacianGrowth.Continuum.NewtonShell LaplacianGrowth.Continuum.BallPotential

variable {d : ℕ}

/-- On the shell of radius `s` about `0`, `𝒢(0 - z) = G(|z|) = G(s)`: the shell average is `G(s)` (`𝒢` is radial,
`eq:greenkernel`). -/
theorem sphereAvg_contGreen_center (hd : 2 ≤ d) {G : ℝ → ℝ} (hG : ∀ w : EucSpace d, contGreen d w = G ‖w‖)
    {s : ℝ} (hs : 0 < s) : sphereAvg (fun z => contGreen d (0 - z)) 0 s = G s := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h : ∀ y : sphere (0 : EucSpace (n + 1)) 1,
      contGreen (n + 1) (0 - (0 + s • (y : EucSpace (n + 1)))) = G s := fun y => by
    have hy : ‖(y : EucSpace (n + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    rw [hG, zero_add, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hy, mul_one]
  have e : sphereAvg (fun z => contGreen (n + 1) (0 - z)) 0 s =
      sphereAvg (fun _ : EucSpace (n + 1) => G s) (0 : EucSpace (n + 1)) s := by
    unfold sphereAvg
    simp_rw [h]
  rw [e, sphereAvg_const]

/-- Direct integration at the centre: `𝒢1_{𝔹(0, r)}(0) = d ω_d ∫_0^r s^{d-1} G(s) ds`. -/
theorem contPotential_ball_center (hd : 2 ≤ d) {G : ℝ → ℝ} (hG : ∀ w : EucSpace d, contGreen d w = G ‖w‖)
    (r : ℝ) :
    contPotential d ((ball (0 : EucSpace d) r).indicator fun _ => (1 : ℝ)) 0 =
      (d * unitBallVolume d) * ∫ s in Ioo 0 r, s ^ (d - 1) * G s := by
  obtain ⟨-, heq⟩ := integral_ball_contGreen_sub_polar hd r 0 0
  rw [contPotential_indicator_ball, heq]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by
    simp only [sphereAvg_contGreen_center hd hG hs.1]

/-- Solution line 1180 (`d ≥ 3`): "At `x = 0`, direct integration gives `r²/(2(d-2))`":
`d ω_d ∫_0^r s^{d-1} a_d s^{2-d} ds = a_d d ω_d r²/2` with `a_d d ω_d = 1/(d - 2)` (`greenConstAd_mul`). -/
theorem contPotential_ball_center_of_three_le (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) :
    contPotential d ((ball (0 : EucSpace d) r).indicator fun _ => (1 : ℝ)) 0 = r ^ 2 / (2 * ((d : ℝ) - 2)) := by
  have hd2 : 2 ≤ d := by omega
  have hdne : d ≠ 2 := by omega
  have hG : ∀ w : EucSpace d, contGreen d w = (fun ρ : ℝ => greenConstAd d * ρ ^ (2 - (d : ℝ))) ‖w‖ := fun w => by
    unfold contGreen
    rw [if_neg hdne]
  have hpt : ∀ s ∈ Ioo (0 : ℝ) r, s ^ (d - 1) * (greenConstAd d * s ^ (2 - (d : ℝ))) = greenConstAd d * s :=
    fun s hs => by
      have hexp : ((d - 1 : ℕ) : ℝ) + (2 - (d : ℝ)) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        push_cast
        ring
      rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hs.1, hexp, Real.rpow_one]
  have hint : ∫ s in Ioo 0 r, s ^ (d - 1) * (greenConstAd d * s ^ (2 - (d : ℝ))) = greenConstAd d * (r ^ 2 / 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, integral_id]
    ring
  rw [contPotential_ball_center hd2 (G := fun ρ : ℝ => greenConstAd d * ρ ^ (2 - (d : ℝ))) hG r]
  show ((d : ℝ) * unitBallVolume d) * ∫ s in Ioo 0 r, s ^ (d - 1) * (greenConstAd d * s ^ (2 - (d : ℝ))) = _
  rw [hint, show ((d : ℝ) * unitBallVolume d) * (greenConstAd d * (r ^ 2 / 2)) =
    (greenConstAd d * (d * unitBallVolume d)) * (r ^ 2 / 2) by ring, greenConstAd_mul hd]
  have hdm : (d : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  field_simp

/-- Solution line 1209 (`d = 2`): "Direct integration gives the same formula at `x = 0`":
`2π ∫_0^r s (-(1/2π) log s) ds = -[s²/2 log s - s²/4]_0^r = (r²/4)(1 - 2 log r)` (`integral_mul_log`). -/
theorem contPotential_ball_center_two {r : ℝ} (hr : 0 < r) :
    contPotential 2 ((ball (0 : EucSpace 2) r).indicator fun _ => (1 : ℝ)) 0 = r ^ 2 / 4 * (1 - 2 * Real.log r) := by
  have hG : ∀ w : EucSpace 2, contGreen 2 w = (fun ρ : ℝ => -(1 / (2 * Real.pi)) * Real.log ρ) ‖w‖ := fun w => by
    unfold contGreen
    rw [if_pos rfl]
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hpt : ∀ s ∈ Ioo (0 : ℝ) r, s ^ (2 - 1) * (-(1 / (2 * Real.pi)) * Real.log s) =
      -(1 / (2 * Real.pi)) * (s * Real.log s) := fun s _ => by
    simp only [Nat.reduceSub, pow_one]
    ring
  have hint : ∫ s in Ioo 0 r, s ^ (2 - 1) * (-(1 / (2 * Real.pi)) * Real.log s) =
      -(1 / (2 * Real.pi)) * ((r ^ 2 / 2 * Real.log r - r ^ 2 / 4) - ((0 : ℝ) ^ 2 / 2 * Real.log 0 - (0 : ℝ) ^ 2 / 4)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, integral_mul_log le_rfl hr.le]
  rw [contPotential_ball_center le_rfl (G := fun ρ : ℝ => -(1 / (2 * Real.pi)) * Real.log ρ) hG r, unitBallVolume_two]
  show (((2 : ℕ) : ℝ) * Real.pi) * ∫ s in Ioo 0 r, s ^ (2 - 1) * (-(1 / (2 * Real.pi)) * Real.log s) = _
  rw [hint]
  push_cast
  field_simp
  ring


/-- `x.potentialofaballdg3`: the potential of the uniform ball `𝔹(0, r)` for `d ≥ 3` (the statement of
`Book/Statements/ContinuousPotentialExercisesPotentials.lean`). Three cases as printed: `|x| ≥ r` and `0 < |x| < r`
(solution lines 1153-1178, the library lemma for a ball about any centre `c`, here `c = 0`), and `x = 0` by direct
integration (line 1180, `contPotential_ball_center_of_three_le`). -/
theorem contPotential_ball_zero_of_three_le :
    ∀ r : ℝ, 0 < r → ∀ d : ℕ, 3 ≤ d → ∀ x : EucSpace d,
      contPotential d ((Metric.ball (0 : EucSpace d) r).indicator fun _ => (1 : ℝ)) x =
        if ‖x‖ < r then r ^ 2 / (2 * ((d : ℝ) - 2)) - ‖x‖ ^ 2 / (2 * (d : ℝ))
        else r ^ 2 / ((d : ℝ) * ((d : ℝ) - 2)) * (‖x‖ / r) ^ (2 - (d : ℝ)) := by
  intro r hr d hd x
  by_cases hx0 : x = 0
  · subst hx0
    rw [contPotential_ball_center_of_three_le hd hr, norm_zero, if_pos hr]
    ring
  · have h := BallPotential.contPotential_ball_of_three_le hd hr 0 x
    simpa only [sub_zero] using h

/-- `x.potentialofaballd2`: the potential of the uniform disk `𝔹(0, r) ⊂ ℝ²` (the statement of
`Book/Statements/ContinuousPotentialExercisesPotentials.lean`). Three cases as printed: `|x| ≥ r` and `0 < |x| < r`
(solution lines 1184-1207, the library lemma for a disk about any centre `c`, here `c = 0`), and `x = 0`, "Direct
integration gives the same formula at `x = 0`" (line 1209, `contPotential_ball_center_two`). -/
theorem contPotential_ball_zero_two :
    ∀ r : ℝ, 0 < r → ∀ x : EucSpace 2,
      contPotential 2 ((Metric.ball (0 : EucSpace 2) r).indicator fun _ => (1 : ℝ)) x =
        if ‖x‖ < r then r ^ 2 / 4 * (1 - 2 * Real.log r) - ‖x‖ ^ 2 / 4 else -(r ^ 2 / 2) * Real.log ‖x‖ := by
  intro r hr x
  by_cases hx0 : x = 0
  · subst hx0
    rw [contPotential_ball_center_two hr, norm_zero, if_pos hr]
    ring
  · have h := BallPotential.contPotential_ball_two hr 0 x
    simpa only [sub_zero] using h

end LaplacianGrowth.Continuum.ExercisesPotentials
