import LaplacianGrowth.Growth.DivisibleScaling.Defs
import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.SlicedBall
import LaplacianGrowth.Continuum.BallPotential
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# `l.pointsourceobstacle`: the bounds on the point source obstacle

`chapter-divisible-zd-scaling.tex` (pin `65beea4`), lines 63-266 (in section `s.pointsource-ball`, which starts at
line 33). Line numbers below are
lines of that file.

* `eq:dggreen-asymp` (lines 73-83): `dggreen_asymp`, `𝒢(x) = 𝒢_{ℝ^d}(x) - κ 1_{d=2} + O(|x|^{-d})` for every `x ≠ 0`. The
  expansions of `t.greenasymp` for every `x ≠ 0`, with the constants enlarged for the finitely many sites of a ball (a
  sentence of an earlier version of the book, not in `65beea4`; FILL of lines 73-83), are the library theorems
  `BallGreens.green_asymp_two_all` and `BallGreens.green_asymp_ge_three_all`
  (built on `GreenAsymptotics.greenasymp_two`, `GreenAsymptotics.greenasymp_ge_three`, the two halves of `t.greenasymp`);
  `dggreen_asymp` writes them with `𝒢_{ℝ^d} = contGreen d`.
* The function `ψ(t) = t²/(2d) + m 𝒢_{ℝ^d}(t 𝐞₁)` (lines 155-160): `pointSourcePsi`; the derivative of `𝒢_{ℝ^d}(t 𝐞₁)`
  (lines 161-162): `hasDerivAt_contGreen_smul`; `ψ'` and `ψ''` (lines 163-169): `hasDerivAt_pointSourcePsi`,
  `hasDerivAt_pointSourcePsi_deriv`; the Taylor expansion of `ψ` about `r` with `ψ'(r) = 0` (lines 170, 181-183):
  `pointSourcePsi_taylor`, from Taylor's theorem of order two with the Lagrange remainder (`taylor_two_lagrange`, proved
  from Rolle's theorem, Mathlib `exists_hasDerivAt_eq_zero`).
* The comparison of `γ` with `γ_r` (lines 172-181): `pointSourceReference_sub_obstacle` (the identity printed at lines
  234-238, valid for every `x`) and `pointSourceReference_sub_obstacle_eq_psi` (`γ_r - γ(x) = ψ(|x|) - ψ(r) + m E(x)`,
  `E(x)` the error of `eq:dggreen-asymp`; the constant `κ m` cancels, lines 180-181).
* `eq:taylorobstacle` (lines 184-190): `taylorobstacle`, with `ξ` in the closed interval between `|x|` and `r` (so `ξ = r`
  when `|x| = r`, line 190). The `O(1)` is `O(m|x|^{-d})` for `|x| > r/4`, since `m = ω_d r^d` (lines 132-135).
* `l.pointsourceobstacle` (statement lines 192-213, proof lines 226-266): (i) `pointsourceobstacle_i` (lines 227-228);
  (ii) `pointsourceobstacle_ii` (lines 230-243); (iii) `pointsourceobstacle_iii_of_i` (lines 245-265), through the
  discrete minimum principle (library form `zd_discreteMP` of `l.discreteMP`, line 248); the three together:
  `pointsourceobstacle`, in the form of the statement `l_pointsourceobstacle`.

Objects: `𝒢` of `ℤ^d` is `zdGreen d`, `𝒢_{ℝ^d}` is `contGreen d`, the embedding `ℤ^d ⊂ ℝ^d` is `zdToEuc d`, `κ` is
`potentialKappa`, `ω_d` is `unitBallVolume d`, `r` is `pointSourceRadius d m`, `γ` is `pointSourceObstacle d m`, `γ_r` is
`pointSourceReference d m` (`Growth/DivisibleScaling/Defs.lean`).

FILL (marked in the docstrings): the explicit constants of (ii) (the book says each term "is bounded by a constant
depending only on `b` and `d`", line 239), and the arithmetic of the bounds.
-/

open Set Filter Topology

namespace LaplacianGrowth.DivisibleScaling

variable {d : ℕ}

/-! ### `eq:dggreen-asymp` for every `x ≠ 0` (lines 73-83) -/

/-- `eq:dggreen-asymp` (lines 73-83): there is `C = C(d)` with `|𝒢(x) - (𝒢_{ℝ^d}(x) - κ 1_{d=2})| ≤ C |x|^{-d}` for every
`x ∈ ℤ^d ∖ {0}`, where `𝒢` is the Green function of `ℤ^d` for `d ≥ 3` and minus the potential kernel for `d = 2` (lines
68-71). The case `d = 2` is `BallGreens.green_asymp_two_all` and the case `d ≥ 3` is `BallGreens.green_asymp_ge_three_all`:
`t.greenasymp` (line 83) for `|x| ≥ R₀`, and for the finitely many sites with `0 < |x| < R₀` the constant enlarged (a
sentence of an earlier version of the book, not in `65beea4`; FILL of lines 73-83; proved in those library theorems). -/
theorem dggreen_asymp (hd : 2 ≤ d) : ∃ C : ℝ, ∀ x : Fin d → ℤ, x ≠ 0 →
    |zdGreen d x - (contGreen d (zdToEuc d x) - if d = 2 then potentialKappa else 0)| ≤ C * zdNorm x ^ (-(d : ℝ)) := by
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    obtain ⟨C, hC⟩ := BallGreens.green_asymp_two_all
    refine ⟨C, fun x hx => ?_⟩
    have e : contGreen 2 (zdToEuc 2 x) - (if 2 = 2 then potentialKappa else 0) =
        -(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa := by
      rw [if_pos rfl]
      unfold contGreen
      rw [if_pos rfl, PolynomialGrowth.norm_zdToEuc]
    rw [e]
    exact_mod_cast hC x hx
  · obtain ⟨C, hC⟩ := BallGreens.green_asymp_ge_three_all h
    refine ⟨C, fun x hx => ?_⟩
    have e : contGreen d (zdToEuc d x) - (if d = 2 then potentialKappa else 0) =
        greenConstAd d * zdNorm x ^ (2 - (d : ℝ)) := by
      rw [if_neg (by omega), sub_zero]
      unfold contGreen
      rw [if_neg (by omega), PolynomialGrowth.norm_zdToEuc]
    rw [e]
    exact hC x hx

/-! ### The function `ψ` (lines 155-170) -/

/-- The book's `ψ(t) = t²/(2d) + m 𝒢_{ℝ^d}(t 𝐞₁)` (lines 156-160, for `t > 0`), `𝒢_{ℝ^d} = contGreen d`. The formula is
read at every real `t`; `d = 0` (no vector `𝐞₁`) has the junk value `0`. -/
noncomputable def pointSourcePsi (d : ℕ) (m t : ℝ) : ℝ :=
  if hd : 0 < d then t ^ 2 / (2 * d) + m * contGreen d (t • eucBasis d ⟨0, hd⟩) else 0

theorem pointSourcePsi_eq (hd : 0 < d) (m t : ℝ) :
    pointSourcePsi d m t = t ^ 2 / (2 * d) + m * contGreen d (t • eucBasis d ⟨0, hd⟩) := by
  rw [pointSourcePsi, dif_pos hd]

/-- Lines 161-162: for `d ≥ 2` and `t > 0`, the derivative of `𝒢_{ℝ^d}(t 𝐞ᵢ)` in `t` is `-1/(d ω_d t^{d-1})` in both
cases, `𝒢_{ℝ²}(t 𝐞ᵢ) = -(1/2π) log t` with `ω_2 = π` (`Continuum.BallPotential.unitBallVolume_two`) and
`𝒢_{ℝ^d}(t 𝐞ᵢ) = a_d t^{2-d}` with `a_d = 1/(d(d-2)ω_d)` for `d ≥ 3`. -/
theorem hasDerivAt_contGreen_smul (hd : 2 ≤ d) (i : Fin d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => contGreen d (s • eucBasis d i)) (-1 / (d * unitBallVolume d * t ^ (d - 1))) t := by
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    have hf : (fun s : ℝ => contGreen 2 (s • eucBasis 2 i)) = fun s => -(1 / (2 * Real.pi)) * Real.log s := by
      funext s
      unfold contGreen
      rw [if_pos rfl, norm_smul_eucBasis, Real.log_abs]
    rw [hf, Continuum.BallPotential.unitBallVolume_two]
    refine ((Real.hasDerivAt_log ht.ne').const_mul (-(1 / (2 * Real.pi)))).congr_deriv ?_
    have := Real.pi_pos
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    field_simp
  · have hne : d ≠ 2 := by omega
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast h
    have hω := GreenContinuum.unitBallVolume_pos d
    have hev : (fun s : ℝ => contGreen d (s • eucBasis d i)) =ᶠ[𝓝 t]
        fun s : ℝ => greenConstAd d * s ^ (2 - (d : ℝ)) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      unfold contGreen
      rw [if_neg hne, norm_smul_eucBasis, abs_of_pos hs]
    refine HasDerivAt.congr_of_eventuallyEq
      (((Real.hasDerivAt_rpow_const (p := 2 - (d : ℝ)) (Or.inl ht.ne')).const_mul (greenConstAd d)).congr_deriv ?_) hev
    have hcast : ((d - 1 : ℕ) : ℝ) = d - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have e : t ^ (2 - (d : ℝ) - 1) = (t ^ (d - 1))⁻¹ := by
      rw [show (2 : ℝ) - d - 1 = -((d - 1 : ℕ) : ℝ) by rw [hcast]; ring, Real.rpow_neg ht.le, Real.rpow_natCast]
    have h1 : (d : ℝ) - 2 ≠ 0 := by linarith
    have h2 : (d : ℝ) ≠ 0 := by linarith
    have h3 : t ^ (d - 1) ≠ 0 := pow_ne_zero _ ht.ne'
    rw [e, greenConstAd]
    field_simp
    ring

/-- `ψ'(t) = (t/d)[1 - (r/t)^d]` for `t > 0` (lines 163-165), from the derivative of `𝒢_{ℝ^d}(t 𝐞₁)` (lines 161-162) and
`m = ω_d r^d` (line 163, `unitBallVolume_mul_pointSourceRadius_pow`). -/
theorem hasDerivAt_pointSourcePsi (hd : 2 ≤ d) {m : ℝ} (hm : 0 ≤ m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (pointSourcePsi d m) (t / d * (1 - (pointSourceRadius d m / t) ^ d)) t := by
  have hd0 : 0 < d := by omega
  have hψ : pointSourcePsi d m = fun s => s ^ 2 / (2 * d) + m * contGreen d (s • eucBasis d ⟨0, hd0⟩) := by
    funext s
    exact pointSourcePsi_eq hd0 m s
  rw [hψ]
  refine (((hasDerivAt_pow 2 t).div_const (2 * (d : ℝ))).add
    ((hasDerivAt_contGreen_smul hd ⟨0, hd0⟩ ht).const_mul m)).congr_deriv ?_
  have hmr := unitBallVolume_mul_pointSourceRadius_pow (by omega : 1 ≤ d) hm
  have hω := (GreenContinuum.unitBallVolume_pos d).ne'
  set r := pointSourceRadius d m
  rw [← hmr]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.add_sub_cancel, div_pow, pow_succ t k]
  have htk : t ^ k ≠ 0 := pow_ne_zero _ ht.ne'
  have ht0 := ht.ne'
  push_cast
  field_simp
  ring

/-- `ψ''(t) = (1/d)[1 + (d - 1)(r/t)^d]` for `t > 0` (lines 165-167): the derivative of `ψ'(t) = (t/d)[1 - (r/t)^d]`. -/
theorem hasDerivAt_pointSourcePsi_deriv (hd : 1 ≤ d) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s / d * (1 - (r / s) ^ d)) (1 / d * (1 + (d - 1) * (r / t) ^ d)) t := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine (((hasDerivAt_id' t).div_const ((k + 1 : ℕ) : ℝ)).mul
    ((hasDerivAt_const t (1 : ℝ)).sub
      (((hasDerivAt_const t r).div (hasDerivAt_id' t) ht.ne').pow (k + 1)))).congr_deriv ?_
  simp only [Pi.div_apply, Pi.sub_apply, Pi.pow_apply, Nat.add_sub_cancel]
  rw [div_pow, div_pow, pow_succ t k, pow_succ r k]
  have htk : t ^ k ≠ 0 := pow_ne_zero _ ht.ne'
  have ht0 := ht.ne'
  push_cast
  field_simp
  ring

/-- Taylor's theorem of order two with the Lagrange remainder (used at lines 181-183): if `f'` is the derivative of
`f` and `f''` that of `f'` on
the closed interval between `a` and `b`, there is `ξ` in that interval with
`f(b) = f(a) + f'(a)(b - a) + f''(ξ)/2 (b - a)²`. The standard proof: Rolle's theorem (Mathlib
`exists_hasDerivAt_eq_zero`) for `φ(t) = f(b) - f(t) - f'(t)(b - t) - (K/2)(b - t)²`, `K` chosen with `φ(a) = 0`. -/
theorem taylor_two_lagrange {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ uIcc a b, HasDerivAt f' (f'' t) t) :
    ∃ ξ ∈ uIcc a b, f b = f a + f' a * (b - a) + f'' ξ / 2 * (b - a) ^ 2 := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, left_mem_uIcc, by ring⟩
  have hba : (b - a) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hab.symm)
  let K := 2 * (f b - f a - f' a * (b - a)) / (b - a) ^ 2
  let φ : ℝ → ℝ := fun t => f b - f t - f' t * (b - t) - K / 2 * (b - t) ^ 2
  have hφa : φ a = 0 := by
    simp only [φ, K]
    field_simp
    ring
  have hφb : φ b = 0 := by simp [φ]
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt φ ((b - t) * (K - f'' t)) t := by
    intro t ht
    have h1 := (hasDerivAt_const t (f b)).sub (hf t ht)
    have h2 := (hf' t ht).mul ((hasDerivAt_const t b).sub (hasDerivAt_id' t))
    have h3 := (((hasDerivAt_const t b).sub (hasDerivAt_id' t)).pow 2).const_mul (K / 2)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    simp only [Pi.sub_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  have hlt : a ⊓ b < a ⊔ b := inf_lt_sup.2 hab
  have hends : φ (a ⊓ b) = φ (a ⊔ b) := by
    rcases le_total a b with h | h
    · rw [inf_eq_left.2 h, sup_eq_right.2 h, hφa, hφb]
    · rw [inf_eq_right.2 h, sup_eq_left.2 h, hφa, hφb]
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hlt
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) hends
    (fun t ht => hderiv t (Ioo_subset_Icc_self ht))
  have hcb : b - c ≠ 0 := by
    intro h0
    have hbc : c = b := by linarith
    rw [hbc] at hc
    rcases le_total a b with h | h
    · rw [sup_eq_right.2 h] at hc
      exact lt_irrefl _ hc.2
    · rw [inf_eq_right.2 h] at hc
      exact lt_irrefl _ hc.1
  have hK : K = f'' c := by
    rcases mul_eq_zero.1 hc0 with h | h
    · exact absurd h hcb
    · linarith
  refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
  rw [← hK]
  simp only [K]
  field_simp
  ring

/-- The Taylor expansion of `ψ` about `r` (lines 170, 181-183): since `ψ'(r) = 0`, for every `t > 0` there is `ξ > 0`
between `t` and `r` with `ψ(t) - ψ(r) = (1/2d)[1 + (d - 1)(r/ξ)^d](r - t)²`. -/
theorem pointSourcePsi_taylor (hd : 2 ≤ d) {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    ∃ ξ ∈ uIcc t (pointSourceRadius d m), 0 < ξ ∧
      pointSourcePsi d m t - pointSourcePsi d m (pointSourceRadius d m) =
        1 / (2 * d) * (1 + (d - 1) * (pointSourceRadius d m / ξ) ^ d) * (pointSourceRadius d m - t) ^ 2 := by
  have hr0 : 0 < pointSourceRadius d m := pointSourceRadius_pos d hm
  have hpos : ∀ s ∈ uIcc (pointSourceRadius d m) t, 0 < s := fun s hs =>
    lt_of_lt_of_le (lt_inf_iff.2 ⟨hr0, ht⟩) hs.1
  obtain ⟨ξ, hξ, h⟩ := taylor_two_lagrange (f := pointSourcePsi d m)
    (f' := fun s => s / d * (1 - (pointSourceRadius d m / s) ^ d))
    (f'' := fun s => 1 / d * (1 + (d - 1) * (pointSourceRadius d m / s) ^ d))
    (a := pointSourceRadius d m) (b := t)
    (fun s hs => hasDerivAt_pointSourcePsi hd hm.le (hpos s hs))
    (fun s hs => hasDerivAt_pointSourcePsi_deriv (by omega) _ (hpos s hs))
  refine ⟨ξ, uIcc_comm (pointSourceRadius d m) t ▸ hξ, hpos ξ hξ, ?_⟩
  have h1 : pointSourceRadius d m / pointSourceRadius d m = 1 := div_self hr0.ne'
  rw [h1, one_pow, sub_self, mul_zero, zero_mul, add_zero] at h
  rw [h]
  ring

/-! ### Comparison of `γ` with `γ_r` (lines 172-181) -/

/-- `γ_r - γ(x) = m 𝒢(x) - m 𝒢_{ℝ^d}(r 𝐞₁) + (|x|² - r²)/(2d) + m κ 1_{d=2}` for every `x ∈ ℤ^d` (the identity printed
at lines 234-238, from `eq:pointsourceobstacle` and `eq:pointsource-reference`, lines 125-143; it is the form of
`eq:pointsourceodomest`, lines 103-105). -/
theorem pointSourceReference_sub_obstacle (hd : 2 ≤ d) (m : ℝ) (x : Fin d → ℤ) :
    pointSourceReference d m - pointSourceObstacle d m x =
      m * zdGreen d x - m * contGreen d (pointSourceRadius d m • eucBasis d ⟨0, by omega⟩) +
        (zdNorm x ^ 2 - pointSourceRadius d m ^ 2) / (2 * d) + (if d = 2 then m * potentialKappa else 0) := by
  have hd0 : 0 < d := by omega
  unfold pointSourceReference pointSourceObstacle
  rw [dif_pos hd0]
  split_ifs with h2
  · subst h2
    push_cast
    ring
  · ring

/-- Lines 172-181: `γ_r - γ(x) = ψ(|x|) - ψ(r) + m E(x)` with `E(x) = 𝒢(x) - (𝒢_{ℝ^d}(x) - κ 1_{d=2})` the error of
`eq:dggreen-asymp` (so that `eq:dggreen-asymp` gives `γ_r - γ(x) = ψ(|x|) - ψ(r) + O(m|x|^{-d})` for `x ≠ 0`, lines
175-179; in dimension two `κ m` cancels, lines 180-181). Here `𝒢_{ℝ^d}(x) = 𝒢_{ℝ^d}(|x| 𝐞₁)`, since `𝒢_{ℝ^d}` is radial. -/
theorem pointSourceReference_sub_obstacle_eq_psi (hd : 2 ≤ d) (m : ℝ) (x : Fin d → ℤ) :
    pointSourceReference d m - pointSourceObstacle d m x =
      pointSourcePsi d m (zdNorm x) - pointSourcePsi d m (pointSourceRadius d m) +
        m * (zdGreen d x - (contGreen d (zdToEuc d x) - if d = 2 then potentialKappa else 0)) := by
  have hd0 : 0 < d := by omega
  rw [pointSourceReference_sub_obstacle hd, pointSourcePsi_eq hd0, pointSourcePsi_eq hd0]
  have hG : contGreen d (zdNorm x • eucBasis d ⟨0, hd0⟩) = contGreen d (zdToEuc d x) := by
    apply Continuum.NewtonShell.contGreen_congr_norm
    rw [norm_smul_eucBasis, abs_of_nonneg (BallExit.zdNorm_nonneg x), PolynomialGrowth.norm_zdToEuc]
  rw [hG]
  split_ifs <;> ring

/-! ### `eq:taylorobstacle` (lines 181-190) -/

/-- `eq:taylorobstacle` (lines 181-190): there is `C = C(d)` such that for every `m > 0` and every `x ∈ ℤ^d` with
`|x| > r/4` there is `ξ > 0` between `|x|` and `r` (`ξ = r` when `|x| = r`, line 190) with
`|γ_r - γ(x) - (1/2d)[1 + (d - 1)(r/ξ)^d](r - |x|)²| ≤ C`. The proof is the book's: `γ_r - γ(x) = ψ(|x|) - ψ(r) + m E(x)`
(lines 172-181, `pointSourceReference_sub_obstacle_eq_psi`), the Taylor expansion of `ψ` about `r` (lines 181-183,
`pointSourcePsi_taylor`), and `|m E(x)| ≤ C_𝒢 m |x|^{-d} ≤ C_𝒢 ω_d 4^d` for `|x| > r/4` by `eq:dggreen-asymp` and
`m = ω_d r^d` (lines 132-135). -/
theorem taylorobstacle (hd : 2 ≤ d) : ∃ C : ℝ, ∀ m : ℝ, 0 < m → ∀ x : Fin d → ℤ, pointSourceRadius d m / 4 < zdNorm x →
    ∃ ξ ∈ uIcc (zdNorm x) (pointSourceRadius d m), 0 < ξ ∧
      |pointSourceReference d m - pointSourceObstacle d m x -
          1 / (2 * d) * (1 + (d - 1) * (pointSourceRadius d m / ξ) ^ d) * (pointSourceRadius d m - zdNorm x) ^ 2| ≤ C := by
  obtain ⟨CG, hCG⟩ := dggreen_asymp hd
  refine ⟨|CG| * (unitBallVolume d * 4 ^ d), fun m hm x hx => ?_⟩
  have hr0 := pointSourceRadius_pos d hm
  have hx0 : 0 < zdNorm x := lt_trans (by positivity) hx
  have hxne : x ≠ 0 := by
    rintro rfl
    simp [zdNorm] at hx0
  obtain ⟨ξ, hξ, hξ0, hT⟩ := pointSourcePsi_taylor hd hm hx0
  refine ⟨ξ, hξ, hξ0, ?_⟩
  rw [pointSourceReference_sub_obstacle_eq_psi hd m x, hT, add_sub_cancel_left, abs_mul, abs_of_pos hm]
  have herr := hCG x hxne
  rw [Real.rpow_neg hx0.le, Real.rpow_natCast] at herr
  have hmr := unitBallVolume_mul_pointSourceRadius_pow (by omega : 1 ≤ d) hm.le
  have hω := GreenContinuum.unitBallVolume_pos d
  have hxd : 0 < zdNorm x ^ d := pow_pos hx0 d
  have key : m * (zdNorm x ^ d)⁻¹ ≤ unitBallVolume d * 4 ^ d := by
    rw [← hmr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hω.le
    rw [← div_eq_mul_inv, div_le_iff₀ hxd, ← mul_pow]
    exact pow_le_pow_left₀ hr0.le (by linarith) d
  calc m * |zdGreen d x - (contGreen d (zdToEuc d x) - if d = 2 then potentialKappa else 0)|
      ≤ m * (CG * (zdNorm x ^ d)⁻¹) := mul_le_mul_of_nonneg_left herr hm.le
    _ ≤ m * (|CG| * (zdNorm x ^ d)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 hxd.le)) hm.le
    _ = |CG| * (m * (zdNorm x ^ d)⁻¹) := by ring
    _ ≤ |CG| * (unitBallVolume d * 4 ^ d) := mul_le_mul_of_nonneg_left key (abs_nonneg _)

/-! ### `l.pointsourceobstacle` (statement lines 192-213, proof lines 226-266) -/

/-- `l.pointsourceobstacle` (i) (lines 199-203; proof lines 227-228, "directly from `eq:taylorobstacle`"): there is
`C = C(d)` with `γ_r - γ(x) ≥ (r - |x|)²/(2d) - C` for every `m > 0` and `|x| > r/4`, since the coefficient
`(1/2d)[1 + (d - 1)(r/ξ)^d]` of `eq:taylorobstacle` is at least `1/(2d)`. -/
theorem pointsourceobstacle_i (hd : 2 ≤ d) : ∃ C : ℝ, ∀ m : ℝ, 0 < m → ∀ x : Fin d → ℤ,
    pointSourceRadius d m / 4 < zdNorm x →
      (pointSourceRadius d m - zdNorm x) ^ 2 / (2 * d) - C ≤ pointSourceReference d m - pointSourceObstacle d m x := by
  obtain ⟨C, hC⟩ := taylorobstacle hd
  refine ⟨C, fun m hm x hx => ?_⟩
  obtain ⟨ξ, -, hξ0, h⟩ := hC m hm x hx
  have hd1 : (0 : ℝ) ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2d : (0 : ℝ) < 2 * d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hB : 0 ≤ (d - 1 : ℝ) * (pointSourceRadius d m / ξ) ^ d :=
    mul_nonneg hd1 (pow_nonneg (div_nonneg (pointSourceRadius_pos d hm).le hξ0.le) _)
  have hsplit : 1 / (2 * d) * (1 + (d - 1) * (pointSourceRadius d m / ξ) ^ d) * (pointSourceRadius d m - zdNorm x) ^ 2 =
      (pointSourceRadius d m - zdNorm x) ^ 2 / (2 * d) +
        (d - 1 : ℝ) * (pointSourceRadius d m / ξ) ^ d * (pointSourceRadius d m - zdNorm x) ^ 2 / (2 * d) := by
    field_simp
  have hpos : 0 ≤ (d - 1 : ℝ) * (pointSourceRadius d m / ξ) ^ d * (pointSourceRadius d m - zdNorm x) ^ 2 / (2 * d) :=
    div_nonneg (mul_nonneg hB (sq_nonneg _)) h2d.le
  linarith [(abs_le.1 h).1]

/-- Lines 241-242: `m 𝒢_{ℝ^d}(r 𝐞₁) = r²/(d(d - 2))` for `d ≥ 3` (from `pointSourceReference_of_three_le`). -/
theorem mul_contGreen_radius_of_three_le (hd : 3 ≤ d) {m : ℝ} (hm : 0 ≤ m) :
    m * contGreen d (pointSourceRadius d m • eucBasis d ⟨0, by omega⟩) =
      pointSourceRadius d m ^ 2 / (d * (d - 2)) := by
  have h1 := pointSourceReference_of_three_le hd hm
  unfold pointSourceReference at h1
  rw [dif_pos (by omega), if_neg (by omega)] at h1
  linarith

/-- Line 242: `m 𝒢_{ℝ²}(r 𝐞₁) = -(1/2) r² log r` for `d = 2`, from `m = ω_2 r² = π r²`. -/
theorem mul_contGreen_radius_two {m : ℝ} (hm : 0 ≤ m) :
    m * contGreen 2 (pointSourceRadius 2 m • eucBasis 2 ⟨0, by norm_num⟩) =
      -(1 / 2) * pointSourceRadius 2 m ^ 2 * Real.log (pointSourceRadius 2 m) := by
  have hmr := unitBallVolume_mul_pointSourceRadius_pow (d := 2) (by norm_num) hm
  rw [Continuum.BallPotential.unitBallVolume_two] at hmr
  unfold contGreen
  rw [if_pos rfl, norm_smul_eucBasis, Real.log_abs]
  set r := pointSourceRadius 2 m
  rw [← hmr]
  have := Real.pi_pos
  field_simp

/-- Lines 242-243, upper bound: `-(1/2) r² log r ≤ 1/(4e)` for every `r` (`y e^{-y} ≤ e^{-1}` at `y = -log r²`, Mathlib
`Real.mul_exp_neg_le_exp_neg_one`). -/
theorem neg_half_sq_mul_log_le (r : ℝ) : -(1 / 2) * r ^ 2 * Real.log r ≤ Real.exp (-1) / 4 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
    positivity
  have h := Real.mul_exp_neg_le_exp_neg_one (-Real.log (r ^ 2))
  rw [neg_neg, Real.exp_log (by positivity), Real.log_pow] at h
  push_cast at h
  linarith

/-- Lines 242-243, lower bound: `-(1/2) r² log r ≥ -2b² max{log(2b), 0}` for `0 < r < 2b`. -/
theorem neg_two_mul_sq_max_log_le {r b : ℝ} (hr : 0 < r) (hrb : r < 2 * b) :
    -(2 * b ^ 2 * max (Real.log (2 * b)) 0) ≤ -(1 / 2) * r ^ 2 * Real.log r := by
  have hmax0 : 0 ≤ max (Real.log (2 * b)) 0 := le_max_right _ _
  rcases le_or_gt r 1 with h1 | h1
  · have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le h1
    have : 0 ≤ 2 * b ^ 2 * max (Real.log (2 * b)) 0 := by positivity
    nlinarith [sq_nonneg r]
  · have hlog : 0 ≤ Real.log r := Real.log_nonneg h1.le
    have hlog2 : Real.log r ≤ max (Real.log (2 * b)) 0 :=
      (Real.log_le_log hr hrb.le).trans (le_max_left _ _)
    have hr2 : r ^ 2 ≤ 4 * b ^ 2 := by nlinarith
    nlinarith [mul_le_mul hr2 hlog2 hlog (by positivity)]

/-- Lines 241-243: for `d ≥ 2`, `m > 0` and `r < 2b`, `|m 𝒢_{ℝ^d}(r 𝐞₁)| ≤ 4b² + 2b² max{log(2b), 0} + 1/(4e)`:
for `d ≥ 3`, `m 𝒢_{ℝ^d}(r 𝐞₁) = r²/(d(d - 2)) ∈ [0, 4b²]`; for `d = 2`, `m 𝒢_{ℝ²}(r 𝐞₁) = -(1/2) r² log r` lies between
`-2b² max{log(2b), 0}` and `1/(4e)`. (FILL: the sum of the two bounds, one constant for both cases.) -/
theorem abs_mul_contGreen_radius_le (hd : 2 ≤ d) {m b : ℝ} (hm : 0 < m) (hrb : pointSourceRadius d m < 2 * b) :
    |m * contGreen d (pointSourceRadius d m • eucBasis d ⟨0, by omega⟩)| ≤
      4 * b ^ 2 + 2 * b ^ 2 * max (Real.log (2 * b)) 0 + Real.exp (-1) / 4 := by
  have hr0 := pointSourceRadius_pos d hm
  have hmax0 : 0 ≤ max (Real.log (2 * b)) 0 := le_max_right _ _
  have he : 0 < Real.exp (-1) / 4 := by positivity
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    rw [mul_contGreen_radius_two hm.le, abs_le]
    have h1 := neg_half_sq_mul_log_le (pointSourceRadius 2 m)
    have h2 := neg_two_mul_sq_max_log_le hr0 hrb
    have : 0 ≤ 2 * b ^ 2 * max (Real.log (2 * b)) 0 := by positivity
    constructor <;> nlinarith [sq_nonneg b]
  · rw [mul_contGreen_radius_of_three_le h hm.le]
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast h
    have hden : 1 ≤ (d : ℝ) * (d - 2) := by nlinarith
    have hq0 : 0 ≤ pointSourceRadius d m ^ 2 / (d * (d - 2)) := div_nonneg (sq_nonneg _) (by linarith)
    have hq : pointSourceRadius d m ^ 2 / (d * (d - 2)) ≤ pointSourceRadius d m ^ 2 :=
      div_le_self (sq_nonneg _) hden
    have hr2 : pointSourceRadius d m ^ 2 ≤ 4 * b ^ 2 := by nlinarith
    rw [abs_of_nonneg hq0]
    have : 0 ≤ 2 * b ^ 2 * max (Real.log (2 * b)) 0 := by positivity
    linarith

/-- `l.pointsourceobstacle` (ii) (lines 204-206; proof lines 230-243): for every `b > 0` there is `C_b = C(b, d)` with
`|γ_r - γ(x)| ≤ C_b` for every `m > 0` and `x ∈ 𝔹^∙_{r+b} ∖ 𝔹^∙_{r-b}`. The book's two cases:

* `r ≥ 2b` (lines 230-232): `|x| ≥ r - b ≥ r/2 > r/4`, and `eq:taylorobstacle` with `ξ ≥ r/2` (so `(r/ξ)^d ≤ 2^d`) and
  `(r - |x|)² ≤ b²` gives `|γ_r - γ(x)| ≤ (1/2d)[1 + (d - 1)2^d] b² + C`;
* `r < 2b` (lines 232-243): `m < ω_d (2b)^d`, `|x| < 3b`, and in the identity `pointSourceReference_sub_obstacle` (lines
  234-238) each term is bounded (lines 239-243): `|(|x|² - r²)/(2d)| ≤ 9b²/(2d)`, `|m 𝒢(x)| ≤ ω_d (2b)^d M` with `M` a
  bound of `|𝒢|` on the finite set `𝔹^∙_{3b}` (`BallGreens.exists_abs_le_ball`), `|m 𝒢_{ℝ^d}(r 𝐞₁)|` by
  `abs_mul_contGreen_radius_le`, and `|m κ| ≤ ω_2 (2b)² |κ|`.

FILL: the explicit constants (the book: "bounded by a constant depending only on `b` and `d`"). -/
theorem pointsourceobstacle_ii (hd : 2 ≤ d) : ∀ b : ℝ, 0 < b → ∃ Cb : ℝ, ∀ m : ℝ, 0 < m →
    ∀ x ∈ zdBall d (pointSourceRadius d m + b) \ zdBall d (pointSourceRadius d m - b),
      |pointSourceReference d m - pointSourceObstacle d m x| ≤ Cb := by
  intro b hb
  obtain ⟨CT, hCT⟩ := taylorobstacle hd
  obtain ⟨M, hM0, hM⟩ := BallGreens.exists_abs_le_ball (zdGreen d) (3 * b)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d : (0 : ℝ) < 2 * d := by linarith
  have hω := GreenContinuum.unitBallVolume_pos d
  refine ⟨max (1 / (2 * d) * (1 + (d - 1) * 2 ^ d) * b ^ 2 + CT)
    (9 * b ^ 2 / (2 * d) + unitBallVolume d * (2 * b) ^ d * M +
      (4 * b ^ 2 + 2 * b ^ 2 * max (Real.log (2 * b)) 0 + Real.exp (-1) / 4) +
      unitBallVolume d * (2 * b) ^ d * |potentialKappa|), fun m hm x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := hx
  have hx1 : zdNorm x < pointSourceRadius d m + b := hx1
  have hx2 : pointSourceRadius d m - b ≤ zdNorm x := not_lt.1 hx2
  have hr0 := pointSourceRadius_pos d hm
  have hx0 := BallExit.zdNorm_nonneg x
  rcases le_or_gt (2 * b) (pointSourceRadius d m) with hrb | hrb
  · -- the case `r ≥ 2b` (lines 230-232)
    refine le_trans ?_ (le_max_left _ _)
    have hx4 : pointSourceRadius d m / 4 < zdNorm x := by linarith
    obtain ⟨ξ, hξ, hξ0, hT⟩ := hCT m hm x hx4
    have hξ2 : pointSourceRadius d m / 2 ≤ ξ := le_trans (le_inf (by linarith) (by linarith)) hξ.1
    have hq0 : 0 ≤ (pointSourceRadius d m / ξ) ^ d := pow_nonneg (div_nonneg hr0.le hξ0.le) _
    have hq : (pointSourceRadius d m / ξ) ^ d ≤ 2 ^ d := by
      refine pow_le_pow_left₀ (div_nonneg hr0.le hξ0.le) ?_ d
      rw [div_le_iff₀ hξ0]
      linarith
    have hsq : (pointSourceRadius d m - zdNorm x) ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hd1 : (0 : ℝ) ≤ d - 1 := by linarith
    have hA : 1 + (d - 1 : ℝ) * (pointSourceRadius d m / ξ) ^ d ≤ 1 + (d - 1) * 2 ^ d := by
      have := mul_le_mul_of_nonneg_left hq hd1
      linarith
    have hA0 : 0 ≤ 1 + (d - 1 : ℝ) * (pointSourceRadius d m / ξ) ^ d := by
      have := mul_nonneg hd1 hq0
      linarith
    have hc : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
    have hmain0 : 0 ≤ 1 / (2 * d) * (1 + (d - 1) * (pointSourceRadius d m / ξ) ^ d) *
        (pointSourceRadius d m - zdNorm x) ^ 2 := mul_nonneg (mul_nonneg hc hA0) (sq_nonneg _)
    have hmain : 1 / (2 * d) * (1 + (d - 1) * (pointSourceRadius d m / ξ) ^ d) * (pointSourceRadius d m - zdNorm x) ^ 2 ≤
        1 / (2 * d) * (1 + (d - 1) * 2 ^ d) * b ^ 2 := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hA hsq (sq_nonneg _) (by linarith)) hc
    have htri := abs_add_le (pointSourceReference d m - pointSourceObstacle d m x -
      1 / (2 * d) * (1 + (d - 1) * (pointSourceRadius d m / ξ) ^ d) * (pointSourceRadius d m - zdNorm x) ^ 2)
      (1 / (2 * d) * (1 + (d - 1) * (pointSourceRadius d m / ξ) ^ d) * (pointSourceRadius d m - zdNorm x) ^ 2)
    rw [sub_add_cancel, abs_of_nonneg hmain0] at htri
    linarith
  · -- the case `r < 2b` (lines 232-243)
    refine le_trans ?_ (le_max_right _ _)
    have hx3 : zdNorm x < 3 * b := by linarith
    have hmr := unitBallVolume_mul_pointSourceRadius_pow (by omega : 1 ≤ d) hm.le
    have hm2 : m ≤ unitBallVolume d * (2 * b) ^ d := by
      rw [← hmr]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hrb.le d) hω.le
    rw [pointSourceReference_sub_obstacle hd]
    have t1 : |m * zdGreen d x| ≤ unitBallVolume d * (2 * b) ^ d * M := by
      rw [abs_mul, abs_of_pos hm]
      exact mul_le_mul hm2 (hM x hx3) (abs_nonneg _) (by positivity)
    have t2 := abs_mul_contGreen_radius_le hd hm hrb
    have t3 : |(zdNorm x ^ 2 - pointSourceRadius d m ^ 2) / (2 * d)| ≤ 9 * b ^ 2 / (2 * d) := by
      rw [abs_div, abs_of_pos h2d]
      refine div_le_div_of_nonneg_right ?_ h2d.le
      rw [abs_le]
      constructor <;> nlinarith
    have t4 : |if d = 2 then m * potentialKappa else 0| ≤ unitBallVolume d * (2 * b) ^ d * |potentialKappa| := by
      split_ifs
      · rw [abs_mul, abs_of_pos hm]
        exact mul_le_mul_of_nonneg_right hm2 (abs_nonneg _)
      · rw [abs_zero]
        positivity
    calc |m * zdGreen d x - m * contGreen d (pointSourceRadius d m • eucBasis d ⟨0, by omega⟩) +
            (zdNorm x ^ 2 - pointSourceRadius d m ^ 2) / (2 * d) + (if d = 2 then m * potentialKappa else 0)|
        ≤ |m * zdGreen d x| + |m * contGreen d (pointSourceRadius d m • eucBasis d ⟨0, by omega⟩)| +
            |(zdNorm x ^ 2 - pointSourceRadius d m ^ 2) / (2 * d)| + |if d = 2 then m * potentialKappa else 0| := by
          exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ ≤ _ := by linarith

/-- `l.pointsourceobstacle` (iii) (lines 207-211; proof lines 245-265), from (i) with the constant `C` replaced by
`C + 6/d` (lines 264-265). For `|x| ≥ r/3` it follows from (i), since `r/3 > r/4` (lines 245-246). For `x ∈ 𝔹^∙_{r/3}`
(lines 246-263): `γ + |·|²/(2d) = -m 𝒢` has discrete Laplacian `m δ₀ ≥ 0`, so by the minimum principle applied to its
negative `m 𝒢` (library form `zd_discreteMP` of `l.discreteMP`, line 248) there is `z ∈ ∂𝔹^∙_{r/3}` with
`γ(x) + |x|²/(2d) ≤ γ(z) + |z|²/(2d)` (lines 249-252); with `r/3 ≤ |z| < r/3 + 1` (`BallGreens.bdry_norm`) and (i) at `z`,
`γ_r - γ(x) ≥ γ_r - γ(z) - |z|²/(2d) ≥ (r² - 2r|z|)/(2d) - C ≥ r²/(6d) - r/d - C` (lines 252-261), and
`r²/24 - r = (r - 12)²/24 - 6`, `(r - |x|)² ≤ r²` give the bound `(r - |x|)²/(8d) - C - 6/d` (lines 262-263). -/
theorem pointsourceobstacle_iii_of_i (hd : 2 ≤ d) {C : ℝ}
    (hC : ∀ m : ℝ, 0 < m → ∀ x : Fin d → ℤ, pointSourceRadius d m / 4 < zdNorm x →
      (pointSourceRadius d m - zdNorm x) ^ 2 / (2 * d) - C ≤ pointSourceReference d m - pointSourceObstacle d m x) :
    ∀ m : ℝ, 0 < m → ∀ x : Fin d → ℤ,
      (pointSourceRadius d m - zdNorm x) ^ 2 / (8 * d) - (C + 6 / d) ≤
        pointSourceReference d m - pointSourceObstacle d m x := by
  intro m hm x
  have hr0 := pointSourceRadius_pos d hm
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have h6 : 0 ≤ 6 / (d : ℝ) := by positivity
  have hx0 := BallExit.zdNorm_nonneg x
  rcases le_or_gt (pointSourceRadius d m / 3) (zdNorm x) with hx | hx
  · -- `|x| ≥ r/3`: part (i) (lines 245-246)
    have h := hC m hm x (by linarith)
    have : (pointSourceRadius d m - zdNorm x) ^ 2 / (8 * d) ≤ (pointSourceRadius d m - zdNorm x) ^ 2 / (2 * d) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    linarith
  · -- `x ∈ 𝔹^∙_{r/3}`: the minimum principle (lines 246-263)
    have hA : (zdBall d (pointSourceRadius d m / 3)).Finite := PolynomialGrowth.finite_zdBall _
    have hne : (zdBall d (pointSourceRadius d m / 3)).Nonempty := ⟨0, BallGreens.zero_mem_zdBall (by positivity)⟩
    have hf : (fun y => -(pointSourceObstacle d m y + zdNorm y ^ 2 / (2 * d))) = fun y => m * zdGreen d y := by
      funext y
      unfold pointSourceObstacle
      ring
    have hΔ : ∀ y ∈ zdBall d (pointSourceRadius d m / 3),
        (zd d).laplacian (fun y => -(pointSourceObstacle d m y + zdNorm y ^ 2 / (2 * d))) y ≤ 0 := by
      intro y _
      rw [hf, KilledGreen.laplacian_const_mul, KilledGreen.laplacian_zdGreen_all hd]
      split_ifs <;> linarith
    obtain ⟨-, hmp⟩ := zd_discreteMP d (by omega) _ hA hne _ hΔ
    obtain ⟨z, hz, hfz⟩ := hmp x (Or.inl hx)
    obtain ⟨hz1, hz2⟩ := BallGreens.bdry_norm (pointSourceRadius d m / 3) (by positivity) z hz
    have h1 : pointSourceObstacle d m x ≤ pointSourceObstacle d m z + zdNorm z ^ 2 / (2 * d) := by
      have : 0 ≤ zdNorm x ^ 2 / (2 * d) := by positivity
      linarith
    have h2 := hC m hm z (by linarith)
    have h3 : (pointSourceRadius d m ^ 2 - 2 * pointSourceRadius d m * zdNorm z) / (2 * d) - C ≤
        pointSourceReference d m - pointSourceObstacle d m x := by
      have : (pointSourceRadius d m - zdNorm z) ^ 2 / (2 * d) - zdNorm z ^ 2 / (2 * d) =
          (pointSourceRadius d m ^ 2 - 2 * pointSourceRadius d m * zdNorm z) / (2 * d) := by ring
      linarith
    have h4 : (pointSourceRadius d m ^ 2 / 6 - pointSourceRadius d m) / d ≤
        (pointSourceRadius d m ^ 2 - 2 * pointSourceRadius d m * zdNorm z) / (2 * d) := by
      have h4' : pointSourceRadius d m ^ 2 / 3 - 2 * pointSourceRadius d m ≤
          pointSourceRadius d m ^ 2 - 2 * pointSourceRadius d m * zdNorm z := by
        nlinarith [mul_lt_mul_of_pos_left hz2 hr0]
      have e2 : (pointSourceRadius d m ^ 2 / 6 - pointSourceRadius d m) / d =
          (pointSourceRadius d m ^ 2 / 3 - 2 * pointSourceRadius d m) / (2 * d) := by
        field_simp
        ring
      rw [e2]
      exact div_le_div_of_nonneg_right h4' (by linarith)
    have h5 : ((pointSourceRadius d m - zdNorm x) ^ 2 / 8 - 6) / d ≤
        (pointSourceRadius d m ^ 2 / 6 - pointSourceRadius d m) / d := by
      refine div_le_div_of_nonneg_right ?_ hdpos.le
      have hsq : (pointSourceRadius d m - zdNorm x) ^ 2 ≤ pointSourceRadius d m ^ 2 := by nlinarith
      nlinarith [sq_nonneg (pointSourceRadius d m - 12)]
    have e1 : ((pointSourceRadius d m - zdNorm x) ^ 2 / 8 - 6) / d =
        (pointSourceRadius d m - zdNorm x) ^ 2 / (8 * d) - 6 / d := by
      field_simp
    linarith

/-- `l.pointsourceobstacle` (lines 192-213): for `d ≥ 2` there is `C = C(d)` with (i) `γ_r - γ(x) ≥ (r - |x|)²/(2d) - C` for
`|x| > r/4`, (ii) for every `b > 0` a bound `|γ_r - γ(x)| ≤ C_b` on `𝔹^∙_{r+b} ∖ 𝔹^∙_{r-b}`, and (iii)
`γ_r - γ(x) ≥ (r - |x|)²/(8d) - C` for every `x`, uniformly in `m > 0`. The constant is `C + 6/d` with `C` the constant
of (i), which preserves (i) (lines 264-265). This is the body of the statement `l_pointsourceobstacle` at `d`. -/
theorem pointsourceobstacle (hd : 2 ≤ d) : ∃ C : ℝ,
    (∀ m : ℝ, 0 < m → ∀ x : Fin d → ℤ, pointSourceRadius d m / 4 < zdNorm x →
      (pointSourceRadius d m - zdNorm x) ^ 2 / (2 * d) - C ≤ pointSourceReference d m - pointSourceObstacle d m x) ∧
    (∀ b : ℝ, 0 < b → ∃ Cb : ℝ, ∀ m : ℝ, 0 < m →
      ∀ x ∈ zdBall d (pointSourceRadius d m + b) \ zdBall d (pointSourceRadius d m - b),
        |pointSourceReference d m - pointSourceObstacle d m x| ≤ Cb) ∧
    ∀ m : ℝ, 0 < m → ∀ x : Fin d → ℤ,
      (pointSourceRadius d m - zdNorm x) ^ 2 / (8 * d) - C ≤ pointSourceReference d m - pointSourceObstacle d m x := by
  obtain ⟨C, hC⟩ := pointsourceobstacle_i hd
  refine ⟨C + 6 / d, fun m hm x hx => ?_, pointsourceobstacle_ii hd, pointsourceobstacle_iii_of_i hd hC⟩
  have := hC m hm x hx
  have : 0 ≤ 6 / (d : ℝ) := by positivity
  linarith

end LaplacianGrowth.DivisibleScaling
