import LaplacianGrowth.Continuum.ExercisesPotentialsQuadratic

/-!
# The gradient of `𝒢` and the derivative of `h_r` in `r` (`chapter-solutions.tex` lines 1285-1302, pin `65beea4`)

Exercise `x.poisson-kernel-no-derivative`, with `h_r(x) = 𝒢(x - ry) - 𝒢(rx - y)`:

* Lines 1286-1290, "`∇𝒢(w) = -w/(d ω_d |w|^d)`": `contGreenGrad` and `hasGradientAt_contGreen`, for `w ≠ 0`. FILL (the
  book reads it off `eq:greenkernel`): `d ω_d 𝒢(w) = scaledProfile(|w|²)` (`mul_contGreen_eq_scaledProfile`), the
  derivative `-(1/2) t^{-d/2}` of `scaledProfile` (`hasDerivAt_scaledProfile`) and `∇|w|² = 2w`.
* Lines 1292-1302, "differentiating at `r = 1` gives, for `x ∈ B`,
  `∂h_r(x)/∂r |_{r=1} = -∇𝒢(x - y)·(x + y) = (|x|² - 1)/(d ω_d |x - y|^d) = -p(x)/(d ω_d)`": by the chain rule,
  `∂_s h_s(x) = -∇𝒢(x - sy)·y - ∇𝒢(sx - y)·x` (`greenDiffDeriv`, `hasDerivAt_greenDiff`), at `s = 1`
  `-∇𝒢(x - y)·(x + y)` (`greenDiffDeriv_one`), and its value `-p(x)/(d ω_d)` (`neg_inner_contGreenGrad_eq`,
  `hasDerivAt_greenDiff_one`).
* The derivative formula is continuous in `(s, x)` where both arguments of `𝒢` are nonzero
  (`continuousAt_greenDiffDeriv`); this is what "by the formula for `h_r`" (line 1305) gives for the locally uniform
  convergence (`ExercisesPotentialsPoisson.tendstoUniformlyOn_poissonQuot`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesPotentials

open LaplacianGrowth.ContGreenCalculus LaplacianGrowth.BallGreenContinuous LaplacianGrowth.Continuum.NewtonShell

variable {d : ℕ}

/-- `(n²)^{-d/2} = 1/n^d` for `n > 0`. -/
theorem sq_rpow_neg_half {n : ℝ} (hn : 0 < n) : (n ^ 2) ^ (-(d : ℝ) / 2) = (n ^ d)⁻¹ := by
  rw [← Real.rpow_natCast n 2, ← Real.rpow_mul hn.le, ← Real.rpow_natCast n d, ← Real.rpow_neg hn.le]
  congr 1
  push_cast
  ring

/-- The vector `∇𝒢(w) = -w/(d ω_d |w|^d)` of solution lines 1287-1289. -/
noncomputable def contGreenGrad (d : ℕ) (w : EucSpace d) : EucSpace d :=
  -((d * unitBallVolume d) * ‖w‖ ^ d)⁻¹ • w

/-- Solution lines 1286-1290: for `w ≠ 0`, the gradient of `𝒢` at `w` is `-w/(d ω_d |w|^d)`. -/
theorem hasGradientAt_contGreen (hd : 2 ≤ d) {w : EucSpace d} (hw : w ≠ 0) :
    HasGradientAt (contGreen d) (contGreenGrad d w) w := by
  have hc : 0 < (d : ℝ) * unitBallVolume d :=
    mul_pos (Nat.cast_pos.2 (by omega)) (GreenContinuum.unitBallVolume_pos d)
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hT : 0 < ‖w‖ ^ 2 := pow_pos hn 2
  have h1 := ((hasDerivAt_scaledProfile hd hT).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_mul
    ((d : ℝ) * unitBallVolume d)⁻¹
  have hev : (fun v => ((d : ℝ) * unitBallVolume d)⁻¹ * (scaledProfile d ∘ fun v : EucSpace d => ‖v‖ ^ 2) v) =ᶠ[𝓝 w]
      contGreen d := by
    filter_upwards [isOpen_ne.mem_nhds hw] with v hv
    simp only [Function.comp_apply]
    rw [← mul_contGreen_eq_scaledProfile hd hv, inv_mul_cancel_left₀ hc.ne']
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, contGreenGrad, real_inner_smul_left, nsmul_eq_mul]
  rw [sq_rpow_neg_half hn, mul_inv]
  push_cast
  simp only [Pi.mul_apply, Pi.ofNat_apply, innerSL_apply_apply]
  ring

/-- The derivative `∂_s h_s(x) = -∇𝒢(x - sy)·y - ∇𝒢(sx - y)·x` of `s ↦ h_s(x) = 𝒢(x - sy) - 𝒢(sx - y)` (chain rule,
solution lines 1292-1296). -/
noncomputable def greenDiffDeriv (d : ℕ) (y : EucSpace d) (s : ℝ) (x : EucSpace d) : ℝ :=
  -inner ℝ (contGreenGrad d (x - s • y)) y - inner ℝ (contGreenGrad d (s • x - y)) x

/-- Solution lines 1292-1296, the chain rule: where `x - sy ≠ 0` and `sx - y ≠ 0`, `s ↦ h_s(x)` has derivative
`-∇𝒢(x - sy)·y - ∇𝒢(sx - y)·x`. -/
theorem hasDerivAt_greenDiff (hd : 2 ≤ d) (y x : EucSpace d) {s : ℝ} (h₁ : x - s • y ≠ 0) (h₂ : s • x - y ≠ 0) :
    HasDerivAt (fun s : ℝ => contGreen d (x - s • y) - contGreen d (s • x - y)) (greenDiffDeriv d y s x) s := by
  have hc₁ : HasDerivAt (fun s : ℝ => x - s • y) (-((1 : ℝ) • y)) s :=
    ((hasDerivAt_id s).smul_const y).const_sub x
  have hc₂ : HasDerivAt (fun s : ℝ => s • x - y) ((1 : ℝ) • x) s :=
    ((hasDerivAt_id s).smul_const x).sub_const y
  have hg₁ := (hasGradientAt_contGreen hd h₁).hasFDerivAt.comp_hasDerivAt s hc₁
  have hg₂ := (hasGradientAt_contGreen hd h₂).hasFDerivAt.comp_hasDerivAt s hc₂
  refine (hg₁.sub hg₂).congr_deriv ?_
  simp only [InnerProductSpace.toDual_apply_apply, one_smul, inner_neg_right, greenDiffDeriv]

/-- Solution line 1296: at `s = 1` the derivative is `-∇𝒢(x - y)·(x + y)`. -/
theorem greenDiffDeriv_one (y x : EucSpace d) :
    greenDiffDeriv d y 1 x = -inner ℝ (contGreenGrad d (x - y)) (x + y) := by
  simp only [greenDiffDeriv, one_smul, inner_add_right]
  ring

/-- Solution lines 1296-1300: for `|y| = 1` and `|x| < 1`, `-∇𝒢(x - y)·(x + y) = (|x|² - 1)/(d ω_d |x - y|^d)
= -p(x)/(d ω_d)`. -/
theorem neg_inner_contGreenGrad_eq (hd : 2 ≤ d) {y : EucSpace d} (hy : ‖y‖ = 1) (x : EucSpace d) :
    -inner ℝ (contGreenGrad d (x - y)) (x + y) = (‖x‖ ^ 2 - 1) / ((d * unitBallVolume d) * ‖x - y‖ ^ d) ∧
      (‖x‖ ^ 2 - 1) / ((d * unitBallVolume d) * ‖x - y‖ ^ d) = -(poissonKernel x y) / (d * unitBallVolume d) := by
  have hc : 0 < (d : ℝ) * unitBallVolume d :=
    mul_pos (Nat.cast_pos.2 (by omega)) (GreenContinuum.unitBallVolume_pos d)
  have hi : inner ℝ (x - y) (x + y) = ‖x‖ ^ 2 - 1 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy,
      real_inner_comm x y]
    ring
  refine ⟨?_, ?_⟩
  · rw [contGreenGrad, real_inner_smul_left, hi]
    ring
  · unfold poissonKernel
    rw [← neg_div, neg_sub, div_div, mul_comm (‖x - y‖ ^ d)]

/-- Solution lines 1292-1302, "differentiating at `r = 1` gives, for `x ∈ B`, `∂h_r(x)/∂r |_{r=1} = -p(x)/(d ω_d)`". -/
theorem hasDerivAt_greenDiff_one (hd : 2 ≤ d) {y : EucSpace d} (hy : ‖y‖ = 1) {x : EucSpace d} (hx : ‖x‖ < 1) :
    HasDerivAt (fun r : ℝ => contGreen d (x - r • y) - contGreen d (r • x - y))
      (-(poissonKernel x y) / (d * unitBallVolume d)) 1 := by
  have hxy : x - y ≠ 0 := sub_ne_zero.2 fun h => by
    rw [h, hy] at hx
    exact lt_irrefl _ hx
  have h := hasDerivAt_greenDiff hd y x (s := 1) (by rwa [one_smul]) (by rwa [one_smul])
  obtain ⟨e₁, e₂⟩ := neg_inner_contGreenGrad_eq hd hy x
  rwa [greenDiffDeriv_one, e₁, e₂] at h

/-- `∇𝒢` is continuous off `0`. -/
theorem continuousAt_contGreenGrad {w : EucSpace d} (hw : w ≠ 0) : ContinuousAt (contGreenGrad d) w := by
  have hne : (d : ℝ) * unitBallVolume d * ‖w‖ ^ d ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (GreenContinuum.unitBallVolume_pos d).ne') (pow_ne_zero _ (norm_ne_zero_iff.2 hw))
    intro h0
    have hd0 : d = 0 := by exact_mod_cast h0
    subst hd0
    exact hw (Subsingleton.elim _ _)
  have h1 : ContinuousAt (fun v : EucSpace d => ((d : ℝ) * unitBallVolume d * ‖v‖ ^ d)) w := by fun_prop
  exact ((h1.inv₀ hne).neg).smul continuousAt_id

/-- The derivative formula `(s, x) ↦ -∇𝒢(x - sy)·y - ∇𝒢(sx - y)·x` is continuous where `x - sy ≠ 0` and `sx - y ≠ 0`
("by the formula for `h_r`", solution line 1305). -/
theorem continuousAt_greenDiffDeriv (y : EucSpace d) {p : ℝ × EucSpace d} (h₁ : p.2 - p.1 • y ≠ 0)
    (h₂ : p.1 • p.2 - y ≠ 0) : ContinuousAt (fun q : ℝ × EucSpace d => greenDiffDeriv d y q.1 q.2) p := by
  have hA : ContinuousAt (fun q : ℝ × EucSpace d => contGreenGrad d (q.2 - q.1 • y)) p :=
    (continuousAt_contGreenGrad h₁).comp (f := fun q : ℝ × EucSpace d => q.2 - q.1 • y) (by fun_prop)
  have hB : ContinuousAt (fun q : ℝ × EucSpace d => contGreenGrad d (q.1 • q.2 - y)) p :=
    (continuousAt_contGreenGrad h₂).comp (f := fun q : ℝ × EucSpace d => q.1 • q.2 - y) (by fun_prop)
  exact (hA.inner continuousAt_const).neg.sub (hB.inner continuousAt_snd)

end LaplacianGrowth.Continuum.ExercisesPotentials
