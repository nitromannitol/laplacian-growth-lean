import LaplacianGrowth.Growth.DivisibleScaling.OdomQuadratic

/-!
# `x.quadraticgrowthexactconstant`: the odometer of a point source is `(r - |x|)²/2 + O(1 + |r - |x||³/r)` near `∂𝔹_r`

`chapter-divisible-zd-scaling.tex` (pin `65beea4`) lines 827-842; solution `chapter-solutions.tex` lines 3118-3136.

* lines 3119-3122: `δ = r - |x|`; for `|x| ≥ r/3` the `ξ` of `eq:taylorobstacle` (chapter lines 184-189, library
  `taylorobstacle`) lies between `|x|` and `r`, so `ξ ≥ r/3`, `|r - ξ| ≤ |δ|` and `q = r/ξ ≤ 3`
  (`reference_sub_obstacle_sub_half_sq`);
* lines 3122-3129: factoring `q^d - 1 = ((r - ξ)/ξ) ∑_{j<d} q^j`, `1/ξ ≤ 3/r` and `q^j ≤ 3^{d-1}` give
  `|q^d - 1| ≤ d 3^d |δ|/r` (`abs_div_pow_sub_one_le`);
* lines 3130-3132: the coefficient of `δ²` in `eq:taylorobstacle` is `1/2 + ((d-1)/(2d))(q^d - 1)`, so
  `γ_r - γ(x) = δ²/2 + O(1 + |δ|³/r)` for every `r > 0` (`reference_sub_obstacle_sub_half_sq`);
* lines 3132-3135: with `eq:pointsourceodomest2` (`u_∞ = γ_r - γ + O(1)` on `𝔹^∙_{r+c}`: library `divsandcirc` (ii)
  through `pointSourceReference_sub_obstacle`, chapter lines 341-347) (`quadraticgrowthexactconstant`).

FILL: `|x| ≥ r/3 > r/4`, so `eq:taylorobstacle` applies; the bounds on `ξ` from `ξ ∈ [min(|x|, r), max(|x|, r)]`; the
coefficient identity; the explicit constants `C₃ = |C_T| + (d-1)3^d/2` and `C = |C₁| + C₃`.

Objects: `u_∞` is `(zd d).divOdometerLim (Pi.single 0 m) v` read through `.toReal`, `r` is `pointSourceRadius d m`, `γ`
is `pointSourceObstacle d m`, `γ_r` is `pointSourceReference d m`, `𝔹^∙_ρ` is `zdBall d ρ`.
-/

open scoped ENNReal

namespace LaplacianGrowth.DivisibleScaling

open Set Digraph

variable {d : ℕ}

/-- Lines 3122-3129: if `ξ ≥ r/3 > 0` and `|r - ξ| ≤ D`, then for `q = r/ξ`, factoring
`q^d - 1 = ((r - ξ)/ξ) ∑_{j<d} q^j`, with `1/ξ ≤ 3/r` and `q^j ≤ 3^{d-1}` for `0 ≤ j ≤ d - 1` (as `0 ≤ q ≤ 3`),
`|q^d - 1| ≤ d 3^d D/r`. -/
theorem abs_div_pow_sub_one_le (hd : 1 ≤ d) {r ξ D : ℝ} (hr : 0 < r) (hξ : r / 3 ≤ ξ) (hrξ : |r - ξ| ≤ D) :
    |(r / ξ) ^ d - 1| ≤ d * 3 ^ d * D / r := by
  have hξ0 : 0 < ξ := by linarith
  have hq0 : 0 ≤ r / ξ := div_nonneg hr.le hξ0.le
  have hq3 : r / ξ ≤ 3 := by
    rw [div_le_iff₀ hξ0]
    linarith
  have hD : 0 ≤ D := (abs_nonneg _).trans hrξ
  -- factoring `q^d - 1`
  have hfac : (r / ξ) ^ d - 1 = (r - ξ) / ξ * ∑ j ∈ Finset.range d, (r / ξ) ^ j := by
    rw [← geom_sum_mul, sub_div, div_self hξ0.ne']
    ring
  -- each `q^j ≤ 3^{d-1}`
  have hsum : ∑ j ∈ Finset.range d, (r / ξ) ^ j ≤ d * 3 ^ (d - 1) := by
    have hj : ∀ j ∈ Finset.range d, (r / ξ) ^ j ≤ (3 : ℝ) ^ (d - 1) := fun j hj => by
      have hj' : j ≤ d - 1 := by
        have := Finset.mem_range.1 hj
        omega
      calc (r / ξ) ^ j ≤ 3 ^ j := pow_le_pow_left₀ hq0 hq3 j
        _ ≤ 3 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) hj'
    calc ∑ j ∈ Finset.range d, (r / ξ) ^ j ≤ ∑ _j ∈ Finset.range d, (3 : ℝ) ^ (d - 1) := Finset.sum_le_sum hj
      _ = d * 3 ^ (d - 1) := by simp
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range d, (r / ξ) ^ j := Finset.sum_nonneg fun j _ => pow_nonneg hq0 j
  -- `1/ξ ≤ 3/r`
  have h1 : |r - ξ| / ξ ≤ 3 * D / r := by
    rw [div_le_div_iff₀ hξ0 hr]
    nlinarith [mul_nonneg (sub_nonneg.2 hrξ) hr.le, mul_nonneg hD (show (0 : ℝ) ≤ 3 * ξ - r by linarith)]
  rw [hfac, abs_mul, abs_div, abs_of_pos hξ0, abs_of_nonneg hsum0]
  calc |r - ξ| / ξ * ∑ j ∈ Finset.range d, (r / ξ) ^ j ≤ 3 * D / r * (d * 3 ^ (d - 1)) :=
        mul_le_mul h1 hsum hsum0 (div_nonneg (mul_nonneg (by norm_num) hD) hr.le)
    _ = d * 3 ^ d * D / r := by
      have h3 : (3 : ℝ) ^ d = 3 * 3 ^ (d - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [h3]
      ring

/-- Lines 3119-3132: there is `C = C(d)` with `|γ_r - γ(x) - δ²/2| ≤ C (1 + |δ|³/r)`, `δ = r - |x|`, for every `m > 0`
and every `x` with `|x| ≥ r/3`. The `ξ` of `eq:taylorobstacle` (library `taylorobstacle`, applicable since
`|x| ≥ r/3 > r/4`) lies between `|x|` and `r`, so `ξ ≥ r/3` and `|r - ξ| ≤ |δ|` (lines 3119-3122); the coefficient of
`δ²` is `1/2 + ((d-1)/(2d))(q^d - 1)` (lines 3130-3131) and `|q^d - 1| ≤ d 3^d |δ|/r` (`abs_div_pow_sub_one_le`); so
`C = |C_T| + (d-1)3^d/2` (FILL: the constant). -/
theorem reference_sub_obstacle_sub_half_sq (hd : 2 ≤ d) : ∃ C : ℝ, ∀ m : ℝ, 0 < m → ∀ x : Fin d → ℤ,
    pointSourceRadius d m / 3 ≤ zdNorm x →
      |pointSourceReference d m - pointSourceObstacle d m x - (pointSourceRadius d m - zdNorm x) ^ 2 / 2| ≤
        C * (1 + |pointSourceRadius d m - zdNorm x| ^ 3 / pointSourceRadius d m) := by
  obtain ⟨CT, hCT⟩ := taylorobstacle hd
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  refine ⟨|CT| + (d - 1) * 3 ^ d / 2, fun m hm x hx => ?_⟩
  have hr0 : 0 < pointSourceRadius d m := pointSourceRadius_pos d hm
  obtain ⟨ξ, hξ, hξ0, h⟩ := hCT m hm x (by linarith)
  -- lines 3119-3122: `ξ` between `|x|` and `r`
  have hξ' : (zdNorm x ≤ ξ ∧ ξ ≤ pointSourceRadius d m) ∨ (pointSourceRadius d m ≤ ξ ∧ ξ ≤ zdNorm x) :=
    Set.mem_uIcc.1 hξ
  have hξ3 : pointSourceRadius d m / 3 ≤ ξ := by
    rcases hξ' with h' | h' <;> linarith
  have hrξ : |pointSourceRadius d m - ξ| ≤ |pointSourceRadius d m - zdNorm x| := by
    have a1 := le_abs_self (pointSourceRadius d m - zdNorm x)
    have a2 := neg_abs_le (pointSourceRadius d m - zdNorm x)
    rcases hξ' with h' | h' <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  -- lines 3122-3129
  have hq := abs_div_pow_sub_one_le (d := d) (by omega) hr0 hξ3 hrξ
  -- lines 3130-3132: the coefficient of `δ²`
  have hcoef : 1 / (2 * (d : ℝ)) * (1 + (d - 1) * (pointSourceRadius d m / ξ) ^ d) =
      1 / 2 + (d - 1) / (2 * d) * ((pointSourceRadius d m / ξ) ^ d - 1) := by
    field_simp
    ring
  have hrne : pointSourceRadius d m ≠ 0 := hr0.ne'
  set r := pointSourceRadius d m with hr
  set δ := r - zdNorm x with hδ
  set T := pointSourceReference d m - pointSourceObstacle d m x with hT
  have hk : 0 ≤ (d - 1 : ℝ) / (2 * d) := div_nonneg (by linarith) (by positivity)
  have hsplit : T - δ ^ 2 / 2 = (T - 1 / (2 * (d : ℝ)) * (1 + (d - 1) * (r / ξ) ^ d) * δ ^ 2) +
      (d - 1) / (2 * d) * ((r / ξ) ^ d - 1) * δ ^ 2 := by
    rw [hcoef]
    ring
  have hE : |(d - 1 : ℝ) / (2 * d) * ((r / ξ) ^ d - 1) * δ ^ 2| ≤ (d - 1) * 3 ^ d / 2 * (|δ| ^ 3 / r) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg (sq_nonneg δ)]
    calc (d - 1 : ℝ) / (2 * d) * |(r / ξ) ^ d - 1| * δ ^ 2 ≤ (d - 1) / (2 * d) * (d * 3 ^ d * |δ| / r) * δ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hk) (sq_nonneg δ)
      _ = (d - 1) * 3 ^ d / 2 * (|δ| ^ 3 / r) := by
        rw [show |δ| ^ 3 = |δ| * δ ^ 2 by rw [← sq_abs]; ring]
        field_simp
  have ht : 0 ≤ |δ| ^ 3 / r := by positivity
  have hK : 0 ≤ (d - 1 : ℝ) * 3 ^ d / 2 := by
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  calc |T - δ ^ 2 / 2| ≤ |T - 1 / (2 * (d : ℝ)) * (1 + (d - 1) * (r / ξ) ^ d) * δ ^ 2| +
        |(d - 1 : ℝ) / (2 * d) * ((r / ξ) ^ d - 1) * δ ^ 2| := by
        rw [hsplit]
        exact abs_add_le _ _
    _ ≤ CT + (d - 1) * 3 ^ d / 2 * (|δ| ^ 3 / r) := add_le_add h hE
    _ ≤ (|CT| + (d - 1) * 3 ^ d / 2) * (1 + |δ| ^ 3 / r) := by
        nlinarith [le_abs_self CT, mul_nonneg (abs_nonneg CT) ht]

/-- `x.quadraticgrowthexactconstant` (solution lines 3118-3136): with `c`, `C₁` the constants of `t.divsandcirc` (library
`divsandcirc`), its conclusions hold for `c`, and on `𝔹^∙_{r+c} ∖ 𝔹^∙_{r/3}`, `eq:pointsourceodomest2`
(`|u_∞(x) - (γ_r - γ(x))| ≤ C₁` on `𝔹^∙_{r+c}`, `divsandcirc` (ii) through `pointSourceReference_sub_obstacle`) and
`γ_r - γ(x) = δ²/2 + O(1 + |δ|³/r)` (`reference_sub_obstacle_sub_half_sq`) give
`|u_∞(x) - δ²/2| ≤ (|C₁| + C₃)(1 + |δ|³/r)` (lines 3132-3135; FILL: the constant). This is the body of the statement
`x_quadraticgrowthexactconstant` at `d`. -/
theorem quadraticgrowthexactconstant (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧
    (∃ C' : ℝ, ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
      (∀ x, (zd d).divOdometerLim (Pi.single 0 m) v x < ⊤ ∧
        0 ≤ (zd d).divFinal (Pi.single 0 m) v x ∧ (zd d).divFinal (Pi.single 0 m) v x ≤ 1) ∧
      (zdBall d (pointSourceRadius d m - c) ⊆ {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ∧
        {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ⊆ {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ∧
        {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ⊆ zdBall d (pointSourceRadius d m + c)) ∧
      ∀ x ∈ zdBall d (pointSourceRadius d m + c),
        |((zd d).divOdometerLim (Pi.single 0 m) v x).toReal -
            (m * zdGreen d x -
                m * contGreen d (pointSourceRadius d m • eucBasis d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) +
              (zdNorm x ^ 2 - pointSourceRadius d m ^ 2) / (2 * d) + (if d = 2 then m * potentialKappa else 0))| ≤ C') ∧
    ∃ C : ℝ, ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
      ∀ x ∈ zdBall d (pointSourceRadius d m + c) \ zdBall d (pointSourceRadius d m / 3),
        |((zd d).divOdometerLim (Pi.single 0 m) v x).toReal - (pointSourceRadius d m - zdNorm x) ^ 2 / 2| ≤
          C * (1 + |pointSourceRadius d m - zdNorm x| ^ 3 / pointSourceRadius d m) := by
  obtain ⟨c, hc, C1, hC1⟩ := divsandcirc hd
  obtain ⟨C3, hC3⟩ := reference_sub_obstacle_sub_half_sq hd
  refine ⟨c, hc, ⟨C1, hC1⟩, |C1| + C3, fun m hm v hv x hx => ?_⟩
  have hr0 := pointSourceRadius_pos d hm
  -- `eq:pointsourceodomest2` on `𝔹^∙_{r+c}` (lines 3132-3134)
  have h1 := (hC1 m hm v hv).2.2 x hx.1
  rw [← pointSourceReference_sub_obstacle hd m x] at h1
  -- `γ_r - γ(x) = δ²/2 + O(1 + |δ|³/r)` (lines 3130-3132)
  have hx3 : pointSourceRadius d m / 3 ≤ zdNorm x := not_lt.1 hx.2
  have h3 := hC3 m hm x hx3
  have ht : 0 ≤ |pointSourceRadius d m - zdNorm x| ^ 3 / pointSourceRadius d m := by positivity
  calc |((zd d).divOdometerLim (Pi.single 0 m) v x).toReal - (pointSourceRadius d m - zdNorm x) ^ 2 / 2|
      ≤ |((zd d).divOdometerLim (Pi.single 0 m) v x).toReal -
            (pointSourceReference d m - pointSourceObstacle d m x)| +
          |pointSourceReference d m - pointSourceObstacle d m x - (pointSourceRadius d m - zdNorm x) ^ 2 / 2| :=
        abs_sub_le _ _ _
    _ ≤ C1 + C3 * (1 + |pointSourceRadius d m - zdNorm x| ^ 3 / pointSourceRadius d m) := add_le_add h1 h3
    _ ≤ (|C1| + C3) * (1 + |pointSourceRadius d m - zdNorm x| ^ 3 / pointSourceRadius d m) := by
        nlinarith [le_abs_self C1, mul_nonneg (abs_nonneg C1) ht]

end LaplacianGrowth.DivisibleScaling
