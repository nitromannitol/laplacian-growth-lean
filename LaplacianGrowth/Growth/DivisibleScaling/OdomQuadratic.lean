import LaplacianGrowth.Growth.DivisibleScaling.DivSandCirc

/-!
# `p.divsandodomquadraticgrowth`: the odometer of the point source grows quadratically from the boundary

`chapter-divisible-zd-scaling.tex` (pin `65beea4`): statement lines 357-369, proof lines 371-380. Line numbers below are
lines of that file.

* Lines 372-374: `t.divsandcirc` (ii) in the form `eq:pointsourceodomest2` (lines 343-347) gives
  `u_∞(x) ≥ γ_r - γ(x) - C` on `𝔹^∙_r` (`odometer_ge_reference_sub_obstacle`, from the library theorem `divsandcirc` and
  the identity `pointSourceReference_sub_obstacle`, lines 342-343).
* Lines 375-378: for `x ∈ 𝔹^∙_r ∖ 𝔹^∙_{r/3}` the number `ξ` of `eq:taylorobstacle` (lines 184-189, library
  `taylorobstacle`) satisfies `ξ ≤ r`, so `(r/ξ)^d ≥ 1` and the coefficient `(1/2d)[1 + (d - 1)(r/ξ)^d]` of `(r - |x|)²`
  is at least `1/2` (`half_le_taylorobstacle_coeff`), whence `γ_r - γ(x) ≥ (r - |x|)²/2 - C`
  (`reference_sub_obstacle_ge_half_sq`).
* Lines 378-379: the two bounds together, "after increasing `C`" (`divsandodomquadraticgrowth`, whose conclusion is the
  body of the frozen statement `p_divsandodomquadraticgrowth` at `d`).

FILL (marked in the docstrings): `eq:taylorobstacle` applies to `x ∉ 𝔹^∙_{r/3}`, since `|x| ≥ r/3 > r/4` for `r > 0`
(line 187); `ξ ≤ r` because `ξ` lies between `|x|` and `r` and `|x| < r` (lines 182-183, 375-376); the arithmetic of
the coefficient (`(1/2d)[1 + (d - 1)] = 1/2`, lines 377-378), and the explicit constant `C₁ + C₂` for "after increasing
`C`" (line 379), `C₁` the constant of `t.divsandcirc` (ii) and `C₂` that of `eq:taylorobstacle`.

Objects: `ℤ^d` is the digraph `zd d`, `u_∞` is `(zd d).divOdometerLim (Pi.single 0 m) v` (read through `.toReal`;
finite by `t.divsandcirc`), `r` is `pointSourceRadius d m`, `γ` is `pointSourceObstacle d m`, `γ_r` is
`pointSourceReference d m`, `𝔹^∙_ρ` is `zdBall d ρ`, and `|x|` is `zdNorm x`.
-/

namespace LaplacianGrowth.DivisibleScaling

open Set Digraph

variable {d : ℕ}

/-- Lines 372-374: by `t.divsandcirc` (ii) (library `divsandcirc`), in the form `eq:pointsourceodomest2` (lines
343-347, through the identity `pointSourceReference_sub_obstacle`, lines 342-343), there is `C = C(d)` with
`u_∞(x) ≥ γ_r - γ(x) - C` for every `m > 0`, every thorough toppling sequence and every `x ∈ 𝔹^∙_r` (a subset of
`𝔹^∙_{r+c}`, since `c > 0`). -/
theorem odometer_ge_reference_sub_obstacle (hd : 2 ≤ d) : ∃ C : ℝ, ∀ m : ℝ, 0 < m →
    ∀ v : ℕ → (Fin d → ℤ), IsThorough v → ∀ x ∈ zdBall d (pointSourceRadius d m),
      pointSourceReference d m - pointSourceObstacle d m x - C ≤
        ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal := by
  obtain ⟨c, hc, C, hC⟩ := divsandcirc hd
  refine ⟨C, fun m hm v hv x hx => ?_⟩
  have hx' : x ∈ zdBall d (pointSourceRadius d m + c) := by
    have : zdNorm x < pointSourceRadius d m := hx
    show zdNorm x < pointSourceRadius d m + c
    linarith
  have h := (hC m hm v hv).2.2 x hx'
  rw [← pointSourceReference_sub_obstacle hd m x] at h
  linarith [(abs_le.1 h).1]

/-- Lines 376-378: if `0 < ξ ≤ r`, then `(r/ξ)^d ≥ 1`, so the coefficient `(1/2d)[1 + (d - 1)(r/ξ)^d]` of
`(r - |x|)²` in `eq:taylorobstacle` is at least `1/2` (FILL: the arithmetic `(1/2d)[1 + (d - 1)] = 1/2`). -/
theorem half_le_taylorobstacle_coeff (hd : 2 ≤ d) {r ξ : ℝ} (hξ : 0 < ξ) (hξr : ξ ≤ r) :
    1 / 2 ≤ 1 / (2 * d) * (1 + (d - 1) * (r / ξ) ^ d) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ r / ξ := by
    rw [le_div_iff₀ hξ]
    linarith
  have h2 : 1 ≤ (r / ξ) ^ d := one_le_pow₀ h1
  have h3 : (d - 1 : ℝ) ≤ (d - 1) * (r / ξ) ^ d := by
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ d - 1 by linarith)
    linarith
  rw [show 1 / (2 * (d : ℝ)) * (1 + (d - 1) * (r / ξ) ^ d) = (1 + (d - 1) * (r / ξ) ^ d) / (2 * d) by ring,
    le_div_iff₀ (by positivity)]
  linarith

/-- Lines 374-378: there is `C = C(d)` with `γ_r - γ(x) ≥ (r - |x|)²/2 - C` for every `m > 0` and
`x ∈ 𝔹^∙_r ∖ 𝔹^∙_{r/3}`, `C` the constant of `eq:taylorobstacle` (lines 184-189, library `taylorobstacle`). The number
`ξ` there satisfies `ξ ≤ r` (lines 375-376), so the coefficient of `(r - |x|)²` is at least `1/2`
(`half_le_taylorobstacle_coeff`, lines 376-378). FILL: `eq:taylorobstacle` applies, since `|x| ≥ r/3 > r/4` for `r > 0`
(line 187); `ξ ≤ r` since `ξ` lies between `|x|` and `r` (lines 182-183) and `|x| < r`. -/
theorem reference_sub_obstacle_ge_half_sq (hd : 2 ≤ d) : ∃ C : ℝ, ∀ m : ℝ, 0 < m →
    ∀ x ∈ zdBall d (pointSourceRadius d m) \ zdBall d (pointSourceRadius d m / 3),
      (pointSourceRadius d m - zdNorm x) ^ 2 / 2 - C ≤ pointSourceReference d m - pointSourceObstacle d m x := by
  obtain ⟨C, hC⟩ := taylorobstacle hd
  refine ⟨C, fun m hm x hx => ?_⟩
  have hr0 := pointSourceRadius_pos d hm
  have hxr : zdNorm x < pointSourceRadius d m := hx.1
  have hx3 : pointSourceRadius d m / 3 ≤ zdNorm x := by
    have : ¬ zdNorm x < pointSourceRadius d m / 3 := hx.2
    exact not_lt.1 this
  have hx4 : pointSourceRadius d m / 4 < zdNorm x := by linarith
  obtain ⟨ξ, hξ, hξ0, h⟩ := hC m hm x hx4
  have hξr : ξ ≤ pointSourceRadius d m := by
    rw [uIcc_of_le hxr.le] at hξ
    exact hξ.2
  have hcoef := mul_le_mul_of_nonneg_right (half_le_taylorobstacle_coeff hd hξ0 hξr)
    (sq_nonneg (pointSourceRadius d m - zdNorm x))
  linarith [(abs_le.1 h).1]

/-- `p.divsandodomquadraticgrowth` (lines 357-369): for `d ≥ 2` there is `C = C(d) < ∞` such that for every `m > 0` and
every thorough toppling sequence, the odometer `u_∞` of `m δ₀` satisfies `u_∞(x) ≥ (r - |x|)²/2 - C` for
`x ∈ 𝔹^∙_r ∖ 𝔹^∙_{r/3}`. This is the body of the frozen statement `p_divsandodomquadraticgrowth` at `d`.

The proof is the book's (lines 371-380): `u_∞(x) ≥ γ_r - γ(x) - C₁` on `𝔹^∙_r` by `t.divsandcirc` (ii)
(`odometer_ge_reference_sub_obstacle`, lines 372-374), and `γ_r - γ(x) ≥ (r - |x|)²/2 - C₂` on `𝔹^∙_r ∖ 𝔹^∙_{r/3}` by
`eq:taylorobstacle` with `ξ ≤ r` (`reference_sub_obstacle_ge_half_sq`, lines 374-378); "after increasing `C`" (line
379) is `C = C₁ + C₂` (FILL: the explicit constant). -/
theorem divsandodomquadraticgrowth (hd : 2 ≤ d) : ∃ C : ℝ, ∀ m : ℝ, 0 < m →
    ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
      ∀ x ∈ zdBall d (pointSourceRadius d m) \ zdBall d (pointSourceRadius d m / 3),
        (pointSourceRadius d m - zdNorm x) ^ 2 / 2 - C ≤ ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal := by
  obtain ⟨C₁, hC₁⟩ := odometer_ge_reference_sub_obstacle hd
  obtain ⟨C₂, hC₂⟩ := reference_sub_obstacle_ge_half_sq hd
  refine ⟨C₁ + C₂, fun m hm v hv x hx => ?_⟩
  have h1 := hC₁ m hm v hv x hx.1
  have h2 := hC₂ m hm x hx
  linarith

end LaplacianGrowth.DivisibleScaling
