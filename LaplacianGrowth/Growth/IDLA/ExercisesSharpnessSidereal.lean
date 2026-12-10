import LaplacianGrowth.Growth.IDLA.BoxShells
import LaplacianGrowth.Potential.BallGreens

/-!
# Exercise `x.sidereal`: the upper bound matching `l.boxshells`

The solution of `x.sidereal` (`chapter-solutions.tex`, pin 65beea4, lines 3341-3355) follows the proof of
`l.boxshells` (`chapter-idla-single-source.tex` lines 464-530; library `IDLA.boxshells`): translate to `z = 0`, write
the hitting probability as `𝒢(y - 𝐞_1) - 𝒢(y + 𝐞_1)` (Step 1, `IDLA.hitProb_eq_green`), and bound the difference
of the values of `φ` by the mean value theorem from above, `≤ 4h |φ'(h²/4)|` (`boxPhi_diff_le`), with the error
`O(h^{-d})` of `t.greenasymp` (`green_sub_boxPhi_all`). The case `h = 1` uses that probabilities are at most `1`.
-/

open MeasureTheory

namespace LaplacianGrowth.IDLA.Sidereal

open LaplacianGrowth BallExit

variable {d : ℕ}

/-- `𝒢(x) = φ(|x|²) + O(|x|^{-d})` (solution line 3345, `t.greenasymp` in the form of Step 2 of `l.boxshells`), with
the error bounded by a dimensional constant times `|x|^{-d}` at every `x ≠ 0` (solution line 3351). FILL: the
statement for all `x ≠ 0` (not only as `|x| → ∞`) is the library form `BallGreens.green_asymp_ge_three_all`,
`BallGreens.green_asymp_two_all` of `t.greenasymp`; `φ(|x|²)` is rewritten as in `IDLA.green_sub_boxPhi`. -/
theorem green_sub_boxPhi_all (hd : 2 ≤ d) : ∃ C : ℝ, ∀ x : Fin d → ℤ, x ≠ 0 →
    |zdGreen d x - boxPhi d (zdNorm x ^ 2)| ≤ C * zdNorm x ^ (-(d : ℝ)) := by
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | hd3
  · obtain ⟨C, h⟩ := BallGreens.green_asymp_two_all
    refine ⟨C, fun x hx => ?_⟩
    have e2 : boxPhi 2 (zdNorm x ^ 2) = -(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa := by
      simp only [boxPhi, if_true, Real.log_pow]
      push_cast
      ring
    rw [e2]
    exact_mod_cast h x hx
  · obtain ⟨C, h⟩ := BallGreens.green_asymp_ge_three_all hd3
    refine ⟨C, fun x hx => ?_⟩
    have e2 : boxPhi d (zdNorm x ^ 2) = greenConstAd d * zdNorm x ^ (2 - (d : ℝ)) := by
      simp only [boxPhi, if_neg (show d ≠ 2 by omega)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zdNorm_nonneg x)]
      congr 2
      push_cast
      ring
    rw [e2]
    exact h x hx

/-- The squared norms of `y ± 𝐞_1` (Step 2 of `l.boxshells`, used at solution lines 3343-3345): if `y_i = h ≥ 2`, then
`|y - 𝐞_i|² ≥ h²/4` and `|y + 𝐞_i|² = |y - 𝐞_i|² + 4h`. -/
theorem sq_norms (i : Fin d) {h : ℕ} (hh : 2 ≤ h) {y : Fin d → ℤ} (hyi : y i = h) :
    (h : ℝ) ^ 2 / 4 ≤ zdNorm (y - Pi.single i 1) ^ 2 ∧
      zdNorm (y + Pi.single i 1) ^ 2 = zdNorm (y - Pi.single i 1) ^ 2 + 4 * h := by
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hyi' : ((y i : ℤ) : ℝ) = h := by exact_mod_cast hyi
  have hnsq_lo : (h : ℝ) ^ 2 ≤ nsq y := by
    have := Finset.single_le_sum (f := fun j => ((y j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hyi'] at this
    exact this
  rw [zdNorm_sq, zdNorm_sq, nsq_sub_single, nsq_add_single, hyi']
  constructor
  · nlinarith
  · ring

/-- Solution lines 3343-3349: the mean value theorem bounds the difference of the values of `φ` by `4h |φ'(h²/4)|`,
so `φ(|y - 𝐞_1|²) - φ(|y + 𝐞_1|²) ≤ 2^{d+1} h^{1-d}/(d ω_d)`. The squared norms are at least `h²/4` and differ by
`4h`, and `|φ'(u)| = u^{-d/2}/(2d ω_d)` is decreasing (`IDLA.hasDerivAt_boxPhi`); then
`4h (h²/4)^{-d/2}/(2d ω_d) = 2^{d+1} h^{1-d}/(d ω_d)`. -/
theorem boxPhi_diff_le (hd : 2 ≤ d) {h : ℕ} (hh : 2 ≤ h) (i : Fin d) {y : Fin d → ℤ} (hyi : y i = h) :
    boxPhi d (zdNorm (y - Pi.single i 1) ^ 2) - boxPhi d (zdNorm (y + Pi.single i 1) ^ 2) ≤
      2 ^ (d + 1) / (d * unitBallVolume d) * (h : ℝ) ^ (1 - (d : ℝ)) := by
  have hω := GreenContinuum.unitBallVolume_pos d
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < h := by linarith
  obtain ⟨hum_lo, hup⟩ := sq_norms i hh hyi
  set um := zdNorm (y - Pi.single i 1) ^ 2 with humdef
  set up := zdNorm (y + Pi.single i 1) ^ 2 with hupdef
  have hum_pos : 0 < um := lt_of_lt_of_le (by positivity) hum_lo
  have hlt : um < up := by rw [hup]; linarith
  have hdiff : up - um = 4 * h := by rw [hup]; ring
  -- the mean value theorem
  obtain ⟨ξ, ⟨hξ1, -⟩, hξ⟩ := exists_hasDerivAt_eq_slope (boxPhi d)
    (fun u => -(u ^ (-(d : ℝ) / 2)) / (2 * d * unitBallVolume d)) hlt
    (fun u hu => (hasDerivAt_boxPhi hd (lt_of_lt_of_le hum_pos hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => hasDerivAt_boxPhi hd (lt_trans hum_pos hu.1))
  have hξ0 : 0 < ξ := lt_trans hum_pos hξ1
  have hmvt : boxPhi d um - boxPhi d up = ξ ^ (-(d : ℝ) / 2) / (2 * d * unitBallVolume d) * (4 * h) := by
    rw [← hdiff]
    have hne : up - um ≠ 0 := (sub_pos.2 hlt).ne'
    rw [eq_div_iff hne, neg_div, neg_mul] at hξ
    linarith
  -- `|φ'|` is decreasing: `|φ'(ξ)| ≤ |φ'(h²/4)|`
  have hpow : ξ ^ (-(d : ℝ) / 2) ≤ ((h : ℝ) ^ 2 / 4) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (hum_lo.trans hξ1.le) (by linarith)
  have hsq : (h : ℝ) ^ 2 / 4 = ((h : ℝ) / 2) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    ring
  have hsplit : ((h : ℝ) ^ 2 / 4) ^ (-(d : ℝ) / 2) = 2 ^ d * (h : ℝ) ^ (-(d : ℝ)) := by
    rw [hsq, ← Real.rpow_mul (by positivity), show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring,
      Real.div_rpow hh0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    field_simp
  have hh1d : (h : ℝ) ^ (1 - (d : ℝ)) = h * (h : ℝ) ^ (-(d : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hh0, Real.rpow_one]
  rw [hmvt]
  calc ξ ^ (-(d : ℝ) / 2) / (2 * d * unitBallVolume d) * (4 * h)
      ≤ ((h : ℝ) ^ 2 / 4) ^ (-(d : ℝ) / 2) / (2 * d * unitBallVolume d) * (4 * h) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_div_of_nonneg_right hpow (by positivity)
    _ = 2 ^ (d + 1) / (d * unitBallVolume d) * (h : ℝ) ^ (1 - (d : ℝ)) := by
        rw [hsplit, hh1d]
        field_simp
        ring

/-- Solution lines 3346-3352: for `h ≥ 2` and `y_i = h`,
`P_y{X_{τ_Π} = 0} ≤ 2^{d+1} h^{1-d}/(d ω_d) + O(h^{-d}) ≤ C h^{1-d}`, the error bounded by a dimensional constant
times `h^{-d}` (from `|y ± 𝐞_1| ≥ h/2`), and `h^{-d} ≤ h^{1-d}`. Step 1 of `l.boxshells` is `IDLA.hitProb_eq_green`. -/
theorem hitProb_le_large (hd : 2 ≤ d) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ i : Fin d, ∀ h : ℕ, 2 ≤ h → ∀ y : Fin d → ℤ,
    y i = h → zdHitProb d (hyperplane i) y 0 ≤ C₁ * (h : ℝ) ^ (1 - (d : ℝ)) := by
  obtain ⟨C, hC⟩ := green_sub_boxPhi_all hd
  have hω := GreenContinuum.unitBallVolume_pos d
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  refine ⟨2 ^ (d + 1) / (d * unitBallVolume d) + 2 * (C' * 2 ^ d), by positivity, fun i h hh y hyi => ?_⟩
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < h := by linarith
  rw [hitProb_eq_green hd i (by rw [hyi]; exact_mod_cast (show 1 ≤ h by omega))]
  have hmain := boxPhi_diff_le hd hh i hyi
  obtain ⟨hum_lo, hup⟩ := sq_norms i hh hyi
  -- the error terms
  have herr : ∀ x : Fin d → ℤ, x ≠ 0 → (h : ℝ) ^ 2 / 4 ≤ zdNorm x ^ 2 →
      |zdGreen d x - boxPhi d (zdNorm x ^ 2)| ≤ C' * 2 ^ d * (h : ℝ) ^ (-(d : ℝ)) := by
    intro x hx0 hx
    have hxn : (h : ℝ) / 2 ≤ zdNorm x := by
      have := zdNorm_nonneg x
      nlinarith
    have h2 : zdNorm x ^ (-(d : ℝ)) ≤ ((h : ℝ) / 2) ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hxn (by linarith)
    have h3 : ((h : ℝ) / 2) ^ (-(d : ℝ)) = 2 ^ d * (h : ℝ) ^ (-(d : ℝ)) := by
      rw [Real.div_rpow hh0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      field_simp
    have h4 : 0 ≤ zdNorm x ^ (-(d : ℝ)) := Real.rpow_nonneg (zdNorm_nonneg x) _
    calc |zdGreen d x - boxPhi d (zdNorm x ^ 2)| ≤ C * zdNorm x ^ (-(d : ℝ)) := hC x hx0
      _ ≤ C' * zdNorm x ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) h4
      _ ≤ C' * ((h : ℝ) / 2) ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_left h2 hC'0
      _ = C' * 2 ^ d * (h : ℝ) ^ (-(d : ℝ)) := by rw [h3]; ring
  have hne1 : y - Pi.single i 1 ≠ 0 := fun h0 => by
    have := congrFun h0 i
    rw [Pi.sub_apply, Pi.single_eq_same, hyi, Pi.zero_apply] at this
    omega
  have hne2 : y + Pi.single i 1 ≠ 0 := fun h0 => by
    have := congrFun h0 i
    rw [Pi.add_apply, Pi.single_eq_same, hyi, Pi.zero_apply] at this
    omega
  have he1 := abs_le.1 (herr _ hne1 hum_lo)
  have he2 := abs_le.1 (herr _ hne2 (by rw [hup]; linarith))
  -- `h^{-d} ≤ h^{1-d}`
  have hhd : (h : ℝ) ^ (-(d : ℝ)) ≤ (h : ℝ) ^ (1 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hfin : C' * 2 ^ d * (h : ℝ) ^ (-(d : ℝ)) ≤ C' * 2 ^ d * (h : ℝ) ^ (1 - (d : ℝ)) :=
    mul_le_mul_of_nonneg_left hhd (by positivity)
  linarith

/-- `x.sidereal` (solution lines 3341-3355): for `d ≥ 2` there is `C = C(d)` such that, if `y_1 = h ≥ 1` and
`Π = {x : x_1 = 0}`, then `P_y{X_{τ_Π} = z} ≤ C h^{1-d}` for every `z ∈ Π ∩ 𝒬(y, h)`. Translation to `z = 0` as in
the proof of `l.boxshells` (`IDLA.zdHitProb_translate_hyperplane`, solution lines 3342-3343); `h ≥ 2` is
`hitProb_le_large`; for `h = 1` every `C ≥ 1` works, since probabilities are at most `1` (lines 3353-3354). -/
theorem sidereal (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ h : ℕ, 1 ≤ h → ∀ y : Fin d → ℤ, y ⟨0, by omega⟩ = h →
      ∀ z : Fin d → ℤ, z ⟨0, by omega⟩ = 0 → z ∈ zdCube d y h →
        zdHitProb d {x | x ⟨0, by omega⟩ = 0} y z ≤ C * (h : ℝ) ^ (1 - (d : ℝ)) := by
  set i : Fin d := ⟨0, by omega⟩ with hi
  obtain ⟨C₁, -, hlarge⟩ := hitProb_le_large hd
  refine ⟨max 1 C₁, lt_max_of_lt_left one_pos, fun h hh y hy z hz _ => ?_⟩
  have hyz : (y - z) i = h := by
    simp only [Pi.sub_apply]
    rw [hy, hz, sub_zero]
  change zdHitProb d (hyperplane i) y z ≤ _
  rw [zdHitProb_translate_hyperplane (by omega) i y z hz]
  have hh0 : (0 : ℝ) ≤ (h : ℝ) ^ (1 - (d : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases (show h = 1 ∨ 2 ≤ h by omega) with rfl | h2
  · rw [Nat.cast_one, Real.one_rpow, mul_one]
    haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
    refine le_trans ?_ (le_max_left _ _)
    unfold zdHitProb
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  · exact (hlarge i h h2 (y - z) hyz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh0)

end LaplacianGrowth.IDLA.Sidereal
