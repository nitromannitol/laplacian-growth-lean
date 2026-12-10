import LaplacianGrowth.Potential.KilledGreen

/-!
# Divisible sandpile in `ℤ^d`, single source: definitions (`chapter-divisible-zd-scaling.tex`, book pin `65beea4`)

The objects of the chapter that the library does not have yet. Line numbers are lines of
`chapter-divisible-zd-scaling.tex` at `65beea4`.

* `pointSourceRadius d m`, the radius `r = (m/ω_d)^{1/d}` of the point source `m δ₀` (lines 87-88, 195; also 362 and,
  with `m = n`, 516), so that `m = ω_d r^d` (lines 135, 163);
* `pointSourceObstacle d m`, the obstacle `γ(x) = -|x|²/(2d) - m 𝒢(x)` (`eq:pointsourceobstacle`, line 126), whose
  discrete Laplacian is `m δ₀ - 1` (line 121);
* `pointSourceReference d m`, the constant `γ_r` (`eq:pointsource-reference`, lines 138-142);
* `zdCube d x k`, the cube `𝒬(x, k) = {y ∈ ℤ^d : |y - x|_∞ ≤ k}` of `(2k + 1)^d` sites (line 530).

The library objects they are built from: `𝒢` of `ℤ^d` (lines 68-71: the Green function for `d ≥ 3`, minus the potential
kernel for `d = 2`) is `zdGreen d`, the Green function `𝒢` of `ℝ^d` is `contGreen d`, `ω_d` is `unitBallVolume d`, `κ` is
`potentialKappa`, `|x|` is `zdNorm x`, and `𝐞₁` is `eucBasis d ⟨0, _⟩`. The book's `𝒢(0)` is a real number in every
dimension (`𝒢(0) = -a(0) = 0` for `d = 2`), and so is `zdGreen d 0`: no junk value enters `γ`.

Each definition has a sanity lemma.
-/

open Filter

namespace LaplacianGrowth

/-! ### The radius `r = (m/ω_d)^{1/d}` -/

/-- The radius `r = (m/ω_d)^{1/d}` of the point source `m δ₀` in `ℤ^d` (65beea4 line 88, `r ≔ (m/ω_d)^{1/d}`), `ω_d` the
volume of the unit ball of `ℝ^d`. -/
noncomputable def pointSourceRadius (d : ℕ) (m : ℝ) : ℝ := (m / unitBallVolume d) ^ (1 / (d : ℝ))

/-- Sanity (`pointSourceRadius`): `m = ω_d r^d` (65beea4 lines 135 and 163), for `d ≥ 1` and `m ≥ 0`. -/
theorem unitBallVolume_mul_pointSourceRadius_pow {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 0 ≤ m) :
    unitBallVolume d * pointSourceRadius d m ^ d = m := by
  have hω := GreenContinuum.unitBallVolume_pos d
  unfold pointSourceRadius
  rw [one_div, Real.rpow_inv_natCast_pow (div_nonneg hm hω.le) (by omega)]
  field_simp

/-- Sanity (`pointSourceRadius`): the radius of a positive mass is positive. -/
theorem pointSourceRadius_pos (d : ℕ) {m : ℝ} (hm : 0 < m) : 0 < pointSourceRadius d m :=
  Real.rpow_pos_of_pos (div_pos hm (GreenContinuum.unitBallVolume_pos d)) _

/-! ### The obstacle `γ` -/

/-- The obstacle `γ(x) = -|x|²/(2d) - m 𝒢(x)` for `x ∈ ℤ^d` (65beea4 line 126, `eq:pointsourceobstacle`), `𝒢 = zdGreen d`
the Green function of `ℤ^d` for `d ≥ 3` and minus the potential kernel for `d = 2` (lines 68-71). -/
noncomputable def pointSourceObstacle (d : ℕ) (m : ℝ) (x : Fin d → ℤ) : ℝ :=
  -(zdNorm x ^ 2 / (2 * d)) - m * zdGreen d x

/-- Sanity (`pointSourceObstacle`): `Δγ = m δ₀ - 1` (65beea4 line 121; from `Δ|x|² = 2d` and `Δ𝒢 = -δ₀`, lines 123-124),
for `d ≥ 2`. -/
theorem laplacian_pointSourceObstacle {d : ℕ} (hd : 2 ≤ d) (m : ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian (pointSourceObstacle d m) x = m * (if x = 0 then 1 else 0) - 1 := by
  have hN : (zd d).laplacian (fun y => zdNorm y ^ 2) x = 2 * d := by
    simp_rw [BallExit.zdNorm_sq]
    exact BallExit.sum_head_nsq d x
  have hlin : (zd d).laplacian (pointSourceObstacle d m) x =
      -((zd d).laplacian (fun y => zdNorm y ^ 2) x / (2 * d)) - m * (zd d).laplacian (zdGreen d) x := by
    simp only [Digraph.laplacian, pointSourceObstacle]
    rw [Finset.sum_div, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hd0 : (2 * d : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))
  rw [hlin, hN, KilledGreen.laplacian_zdGreen_all hd x, div_self hd0]
  ring

/-! ### The constant `γ_r` -/

/-- The constant `γ_r` (65beea4 lines 138-142, `eq:pointsource-reference`), `r = (m/ω_d)^{1/d}`:
`γ_r = -r²/4 - m (𝒢(r 𝐞₁) - κ)` for `d = 2` and `γ_r = -r²/(2d) - m 𝒢(r 𝐞₁)` for `d ≥ 3`, with `𝒢 = contGreen d` the
Green function of `ℝ^d` and `κ = potentialKappa`. The book defines it for `d ≥ 2`; `d = 1` falls in the second case, and
`d = 0` (no vector `𝐞₁`) has the junk value `0`. -/
noncomputable def pointSourceReference (d : ℕ) (m : ℝ) : ℝ :=
  if hd : 0 < d then
    if d = 2 then
      -(pointSourceRadius d m ^ 2 / 4) -
        m * (contGreen d (pointSourceRadius d m • eucBasis d ⟨0, hd⟩) - potentialKappa)
    else -(pointSourceRadius d m ^ 2 / (2 * d)) - m * contGreen d (pointSourceRadius d m • eucBasis d ⟨0, hd⟩)
  else 0

/-- Sanity (`pointSourceReference`): `γ_r` is the value on the sphere of radius `r` of the radial function obtained from `γ`
by replacing `𝒢` with `𝒢_{ℝ^d}` for `d ≥ 3`, or with `𝒢_{ℝ^d} - κ` for `d = 2` (65beea4 lines 132-136): for every
`y ∈ ℝ^d` with `|y| = r`, `γ_r = -|y|²/(2d) - m (𝒢_{ℝ^d}(y) - κ 1_{d = 2})`. -/
theorem pointSourceReference_eq_of_norm_eq {d : ℕ} (hd : 2 ≤ d) (m : ℝ) (y : EucSpace d)
    (hy : ‖y‖ = pointSourceRadius d m) :
    pointSourceReference d m = -(‖y‖ ^ 2 / (2 * d)) - m * (contGreen d y - if d = 2 then potentialKappa else 0) := by
  have hd0 : 0 < d := by omega
  have hr : 0 ≤ pointSourceRadius d m := hy ▸ norm_nonneg y
  have hG : contGreen d (pointSourceRadius d m • eucBasis d ⟨0, hd0⟩) = contGreen d y := by
    unfold contGreen
    rw [norm_smul_eucBasis, abs_of_nonneg hr, hy]
  unfold pointSourceReference
  rw [dif_pos hd0, hG, hy]
  split_ifs with h2
  · subst h2
    push_cast
    ring
  · ring

/-- Sanity (`pointSourceReference`), `d = 2` and `m ≥ 0`: `γ_r = -r²/4 + (m/2π) log r + m κ`, since
`𝒢(r 𝐞₁) = -(1/2π) log r` (65beea4 `chapter-continuous-potential-theory.tex` line 971). -/
theorem pointSourceReference_two {m : ℝ} (hm : 0 ≤ m) :
    pointSourceReference 2 m =
      -(pointSourceRadius 2 m ^ 2 / 4) + m / (2 * Real.pi) * Real.log (pointSourceRadius 2 m) + m * potentialKappa := by
  have hr : 0 ≤ pointSourceRadius 2 m := Real.rpow_nonneg (div_nonneg hm (GreenContinuum.unitBallVolume_pos 2).le) _
  unfold pointSourceReference
  rw [dif_pos (show 0 < 2 by norm_num), if_pos rfl]
  unfold contGreen
  rw [if_pos rfl, norm_smul_eucBasis, abs_of_nonneg hr]
  ring

/-- Sanity (`pointSourceReference`), `d ≥ 3` and `m ≥ 0`: `m 𝒢(r 𝐞₁) = r²/(d(d - 2))` (65beea4 lines 241-242), so
`γ_r = -r²/(2d) - r²/(d(d - 2))`. -/
theorem pointSourceReference_of_three_le {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm : 0 ≤ m) :
    pointSourceReference d m = -(pointSourceRadius d m ^ 2 / (2 * d)) - pointSourceRadius d m ^ 2 / (d * (d - 2)) := by
  have hω := GreenContinuum.unitBallVolume_pos d
  have hr : 0 ≤ pointSourceRadius d m := Real.rpow_nonneg (div_nonneg hm hω.le) _
  have hm' := unitBallVolume_mul_pointSourceRadius_pow (d := d) (by omega) hm
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hω0 : unitBallVolume d ≠ 0 := hω.ne'
  have hpos : 0 < d := by omega
  have hne : d ≠ 2 := by omega
  have key : m * greenConstAd d * pointSourceRadius d m ^ (2 - (d : ℝ)) =
      pointSourceRadius d m ^ 2 / (d * (d - 2)) := by
    set r := pointSourceRadius d m
    have hpow : r ^ d * r ^ (2 - (d : ℝ)) = r ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add' hr (by norm_num), show (d : ℝ) + (2 - d) = 2 by ring,
        Real.rpow_two]
    rw [← hm', ← hpow, greenConstAd]
    field_simp
  unfold pointSourceReference
  rw [dif_pos hpos, if_neg hne]
  unfold contGreen
  rw [if_neg hne, norm_smul_eucBasis, abs_of_nonneg hr, ← mul_assoc, key]

/-! ### The cube `𝒬(x, k)` -/

/-- The cube `𝒬(x, k) = {y ∈ ℤ^d : |y - x|_∞ ≤ k}` of `(2k + 1)^d` sites centred at `x` (65beea4 line 530), as a
`Finset` (the product of the intervals `[x_i - k, x_i + k]`), so that averages over it are finite sums. -/
noncomputable def zdCube (d : ℕ) (x : Fin d → ℤ) (k : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (x i - k) (x i + k)

/-- Sanity (`zdCube`): `y ∈ 𝒬(x, k)` iff `|y - x|_∞ ≤ k` (65beea4 line 530). -/
theorem mem_zdCube {d : ℕ} {x y : Fin d → ℤ} {k : ℕ} : y ∈ zdCube d x k ↔ ∀ i, |y i - x i| ≤ k := by
  simp only [zdCube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- Sanity (`zdCube`): `𝒬(x, k)` has `(2k + 1)^d` sites (65beea4 line 530). -/
theorem card_zdCube (d : ℕ) (x : Fin d → ℤ) (k : ℕ) : (zdCube d x k).card = (2 * k + 1) ^ d := by
  rw [zdCube, Fintype.card_piFinset]
  have : ∀ i, (Finset.Icc (x i - k) (x i + k)).card = 2 * k + 1 := by
    intro i
    rw [Int.card_Icc, show x i + k + 1 - (x i - k) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  simp [this]

end LaplacianGrowth
