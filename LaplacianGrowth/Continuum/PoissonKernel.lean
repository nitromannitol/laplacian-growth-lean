import LaplacianGrowth.Continuum.DivergenceBall
import LaplacianGrowth.Potential.LaplacianRadial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Poisson kernel of the unit ball (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

The Poisson kernel `P(x, y) = (1 - |x|²)/|x - y|^d` (line 476, `eq:thepoissonkernel`; `poissonKernel` in
`Continuum/Basic.lean`) and the facts about it used in the proof of `t.poisson` (lines 493-536,
`Continuum/Poisson.lean`).

The first step of the proof of `t.poisson` (lines 508-522): for fixed `y` with `|y| = 1`, `P(·, y)` is harmonic in `B` by an
explicit calculation. Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* `hasFDerivAt_inv_norm_sub_pow` (line 510): `∇_x|x - y|^{-d} = -d (x - y)|x - y|^{-d-2}` for `x ≠ y`.
* `euclLaplacian_inv_norm_sub_pow` (line 512): `Δ_x|x - y|^{-d} = 2d|x - y|^{-d-2}` for `x ≠ y`. FILL: `|x - y|^{-d}` is
  `f(|x - y|²)` with `f(s) = s^{-d/2}`, and the library's Laplacian of a function of `|x - y|²`
  (`LaplacianRadial.euclLaplacian_comp_sq`: `Δ f(|x - y|²) = 4 s f''(s) + 2d f'(s)`, `s = |x - y|²`) gives
  `4 s (d/2)(d/2 + 1) s^{-d/2-2} - d² s^{-d/2-1} = 2d s^{-d/2-1}`.
* `hasFDerivAt_one_sub_norm_sq`, `euclLaplacian_one_sub_norm_sq` (line 515): `∇(1 - |x|²) = -2x`, `Δ(1 - |x|²) = -2d`.
* `euclLaplacian_mul` (line 515, "the product rule"): `Δ(uv) = u Δv + 2 ∇u · ∇v + v Δu` for `u, v ∈ C²`. FILL: the product
  rule for the first derivative, differentiated once more, and `Δ = ∑_i ∂_i²` (`euclLaplacian_eq_sum_fderiv_fderiv`).
* `euclLaplacian_poissonKernel` (lines 517-522): `Δ_x P(x, y) = 2d|x - y|^{-d-2}(1 - |x|² + 2x·(x - y) - |x - y|²)
  = 2d|x - y|^{-d-2}(1 - |y|²)`, "expanding `|x - y|²`".
* `euclLaplacian_poissonKernel_eq_zero` (line 522, "the right side vanishes since `|y| = 1`") and
  `isHarmonicR_poissonKernel` (line 508: `P(·, y)` is `C²` with vanishing Laplacian in `B`; FILL: `C²` because `x ≠ y` in
  `B`, `contDiffOn_poissonKernel_left`).
* `contDiffOn_poissonKernel_uncurry` (FILL for line 522): `P` is smooth as a function of the pair `(x, y)` on `{x ≠ y}`;
  this gives the joint continuity of the first two `x`-derivatives used to bound them on compact sets.

Positivity and bounds used in lines 524-535: `poissonKernel_nonneg` (with `poissonKernel_pos` of `Continuum/Basic.lean`),
`poissonKernel_le_of_half_le_norm_sub` (line 526: `|x - y| ≥ δ/2` gives `P(x, y) ≤ (1 - |x|²)(2/δ)^d`), and the symmetry
`poissonKernel_map_linearIsometryEquiv` (line 524: `P(Qx, Qy) = P(x, y)` for orthogonal `Q`).
-/

open Filter Topology Set Metric
open scoped RealInnerProductSpace

namespace LaplacianGrowth.Continuum

namespace PoissonKernel

variable {d : ℕ}

open DivergenceBall

section ProductRule

/-- The product rule for the Laplacian (65beea4 line 515, "the product rule"): for `u, v ∈ C²(U)`, `U` open, and `x ∈ U`,
`Δ(uv)(x) = u(x) Δv(x) + 2 ∑_i ∂_i u(x) ∂_i v(x) + v(x) Δu(x)`. FILL: `D(uv) = u Dv + v Du` near `x`, differentiated once
more at `x`, and `Δ = ∑_i D²(𝐞_i, 𝐞_i)`. -/
theorem euclLaplacian_mul {U : Set (EucSpace d)} (hU : IsOpen U) {u v : EucSpace d → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) {x : EucSpace d} (hx : x ∈ U) :
    euclLaplacian d (fun z => u z * v z) x =
      u x * euclLaplacian d v x + 2 * ∑ i, fderiv ℝ u x (eucBasis d i) * fderiv ℝ v x (eucBasis d i) +
        v x * euclLaplacian d u x := by
  have hdu : ∀ z ∈ U, HasFDerivAt u (fderiv ℝ u z) z := fun z hz =>
    (((hu.differentiableOn two_ne_zero) z hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hdv : ∀ z ∈ U, HasFDerivAt v (fderiv ℝ v z) z := fun z hz =>
    (((hv.differentiableOn two_ne_zero) z hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hddu : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((((hu.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero) x
      hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hddv : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x :=
    ((((hv.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero) x
      hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have h1 : fderiv ℝ (fun z => u z * v z) =ᶠ[𝓝 x] fun z => u z • fderiv ℝ v z + v z • fderiv ℝ u z :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => ((hdu z hz).mul (hdv z hz)).fderiv
  have h2 : HasFDerivAt (fun z => u z • fderiv ℝ v z + v z • fderiv ℝ u z)
      ((u x • fderiv ℝ (fderiv ℝ v) x + (fderiv ℝ u x).smulRight (fderiv ℝ v x)) +
        (v x • fderiv ℝ (fderiv ℝ u) x + (fderiv ℝ v x).smulRight (fderiv ℝ u x))) x :=
    ((hdu x hx).smul hddv).add ((hdv x hx).smul hddu)
  rw [euclLaplacian_eq_sum_fderiv_fderiv, h1.fderiv_eq, h2.fderiv, euclLaplacian_eq_sum_fderiv_fderiv,
    euclLaplacian_eq_sum_fderiv_fderiv, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  ring

end ProductRule

section Factors

/-- `∇(1 - |x|²) = -2x` (65beea4 line 515). -/
theorem hasFDerivAt_one_sub_norm_sq (x : EucSpace d) :
    HasFDerivAt (fun z : EucSpace d => 1 - ‖z‖ ^ 2) ((-2 : ℝ) • innerSL ℝ x) x := by
  refine (((hasFDerivAt_id x).norm_sq).const_sub 1).congr_fderiv ?_
  ext v
  simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, id_eq, ContinuousLinearMap.coe_id', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- `Δ(1 - |x|²) = -2d` (65beea4 line 515). FILL: `1 - |x|² = f(|x|²)` with `f(s) = 1 - s`
(`LaplacianRadial.euclLaplacian_comp_sq`: `4 s f''(s) + 2d f'(s) = -2d`). -/
theorem euclLaplacian_one_sub_norm_sq (x : EucSpace d) :
    euclLaplacian d (fun z : EucSpace d => 1 - ‖z‖ ^ 2) x = -2 * d := by
  have h := LaplacianRadial.euclLaplacian_comp_sq (f := fun s : ℝ => 1 - s) (S := univ) isOpen_univ
    (contDiff_const.sub contDiff_id).contDiffOn 0 x (mem_univ _)
  simp only [sub_zero] at h
  rw [h]
  have hd1 : deriv (fun s : ℝ => 1 - s) = fun _ => -1 := by
    funext s
    simp
  rw [hd1]
  simp

/-- `(|w|²)^{-n/2} = |w|^{-n}`. -/
theorem sq_rpow_neg_half (w : EucSpace d) (n : ℕ) : (‖w‖ ^ 2) ^ (-(n : ℝ) / 2) = (‖w‖ ^ n)⁻¹ := by
  rw [neg_div, Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul (norm_nonneg w)]
  congr 1
  rw [show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = ((n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- `|z - y|^{-d} = f(|z - y|²)` with `f(s) = s^{-d/2}`. -/
theorem inv_norm_sub_pow_eq (y : EucSpace d) :
    (fun z : EucSpace d => (‖z - y‖ ^ d)⁻¹) = fun z => (‖z - y‖ ^ 2) ^ (-(d : ℝ) / 2) := by
  funext z
  rw [sq_rpow_neg_half]

/-- `∇_x|x - y|^{-d} = -d (x - y)|x - y|^{-d-2}` for `x ≠ y` (65beea4 line 510). -/
theorem hasFDerivAt_inv_norm_sub_pow {x y : EucSpace d} (hxy : x ≠ y) :
    HasFDerivAt (fun z : EucSpace d => (‖z - y‖ ^ d)⁻¹)
      ((-(d : ℝ) * (‖x - y‖ ^ (d + 2))⁻¹) • innerSL ℝ (x - y)) x := by
  rw [inv_norm_sub_pow_eq]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hs : ‖x - y‖ ^ 2 ≠ 0 := (pow_pos hpos 2).ne'
  have h1 := ((hasFDerivAt_id x).sub_const y).norm_sq
  have h2 := (Real.hasDerivAt_rpow_const (p := -(d : ℝ) / 2) (Or.inl hs)).comp_hasFDerivAt x h1
  refine h2.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show -(d : ℝ) / 2 - 1 = -((d + 2 : ℕ) : ℝ) / 2 by push_cast; ring, sq_rpow_neg_half]
  ring

/-- `Δ_x|x - y|^{-d} = 2d|x - y|^{-d-2}` for `x ≠ y` (65beea4 line 512). FILL: `|x - y|^{-d} = f(|x - y|²)` with
`f(s) = s^{-d/2}`, and `Δ f(|x - y|²) = 4 s f''(s) + 2d f'(s)` (`LaplacianRadial.euclLaplacian_comp_sq`). -/
theorem euclLaplacian_inv_norm_sub_pow {x y : EucSpace d} (hxy : x ≠ y) :
    euclLaplacian d (fun z : EucSpace d => (‖z - y‖ ^ d)⁻¹) x = 2 * d * (‖x - y‖ ^ (d + 2))⁻¹ := by
  rw [inv_norm_sub_pow_eq]
  have hf : ContDiffOn ℝ 2 (fun s : ℝ => s ^ (-(d : ℝ) / 2)) (Ioi 0) := fun s hs =>
    (Real.contDiffAt_rpow_const_of_ne hs.ne').contDiffWithinAt
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  rw [LaplacianRadial.euclLaplacian_comp_sq isOpen_Ioi hf y x (pow_pos hpos 2), Real.deriv_rpow_const',
    deriv_const_mul_field', Real.deriv_rpow_const',
    show -(d : ℝ) / 2 - 1 - 1 = -((d + 4 : ℕ) : ℝ) / 2 by push_cast; ring,
    show -(d : ℝ) / 2 - 1 = -((d + 2 : ℕ) : ℝ) / 2 by push_cast; ring]
  beta_reduce
  rw [sq_rpow_neg_half, sq_rpow_neg_half]
  have hne : ‖x - y‖ ≠ 0 := hpos.ne'
  field_simp
  push_cast
  ring

end Factors

section Laplacian

/-- `x ↦ |x - y|^{-d}` is smooth off `y`. -/
theorem contDiffOn_inv_norm_sub_pow (y : EucSpace d) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun z : EucSpace d => (‖z - y‖ ^ d)⁻¹) {z | z ≠ y} := fun z hz =>
  ((((contDiffAt_norm ℝ (sub_ne_zero.2 hz)).comp z (contDiffAt_id.sub contDiffAt_const)).pow d).inv
    (pow_ne_zero d (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)))).contDiffWithinAt

/-- `P(·, y)` is smooth off `y` (FILL for 65beea4 line 508). -/
theorem contDiffOn_poissonKernel_left (y : EucSpace d) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun z : EucSpace d => poissonKernel z y) {z | z ≠ y} := by
  have hfun : (fun z : EucSpace d => poissonKernel z y) = fun z => (1 - ‖z‖ ^ 2) * (‖z - y‖ ^ d)⁻¹ := by
    funext z
    simp only [poissonKernel, div_eq_mul_inv]
  rw [hfun]
  exact (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn.mul (contDiffOn_inv_norm_sub_pow y n)

/-- The explicit calculation of 65beea4 lines 508-522: for `x ≠ y`,
`Δ_x P(x, y) = 2d|x - y|^{-d-2}(1 - |x|² + 2x·(x - y) - |x - y|²) = 2d|x - y|^{-d-2}(1 - |y|²)`, by the product rule
(`euclLaplacian_mul`) applied to `1 - |x|²` and `|x - y|^{-d}`, and expanding `|x - y|²`. -/
theorem euclLaplacian_poissonKernel {x y : EucSpace d} (hxy : x ≠ y) :
    euclLaplacian d (fun z => poissonKernel z y) x = 2 * d * (‖x - y‖ ^ (d + 2))⁻¹ * (1 - ‖y‖ ^ 2) := by
  have hU : IsOpen {z : EucSpace d | z ≠ y} := isOpen_ne
  have hA : ContDiffOn ℝ 2 (fun z : EucSpace d => 1 - ‖z‖ ^ 2) {z | z ≠ y} :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  have hfun : (fun z : EucSpace d => poissonKernel z y) = fun z => (1 - ‖z‖ ^ 2) * (‖z - y‖ ^ d)⁻¹ := by
    funext z
    simp only [poissonKernel, div_eq_mul_inv]
  rw [hfun, euclLaplacian_mul hU hA (contDiffOn_inv_norm_sub_pow y 2) hxy, euclLaplacian_inv_norm_sub_pow hxy,
    euclLaplacian_one_sub_norm_sq, (hasFDerivAt_one_sub_norm_sq x).fderiv, (hasFDerivAt_inv_norm_sub_pow hxy).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  set T := (‖x - y‖ ^ (d + 2))⁻¹ with hT
  have hsum : ∑ i, -2 * ⟪x, eucBasis d i⟫ * (-(d : ℝ) * T * ⟪x - y, eucBasis d i⟫) =
      2 * d * T * ⟪x, x - y⟫ := by
    have h := sum_apply_eucBasis_mul_inner (innerSL ℝ x) (x - y)
    simp only [innerSL_apply_apply] at h
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hinv : (‖x - y‖ ^ d)⁻¹ = ‖x - y‖ ^ 2 * T := by
    rw [hT, pow_add]
    field_simp
  have hinner : ⟪x, x - y⟫ = ‖x‖ ^ 2 - ⟪x, y⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  rw [hsum, hinv, hinner, hnorm]
  ring

/-- `Δ_x P(x, y) = 0` for `|y| = 1` and `x ≠ y` (65beea4 line 522, "the right side vanishes since `|y| = 1`"). -/
theorem euclLaplacian_poissonKernel_eq_zero {x y : EucSpace d} (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    euclLaplacian d (fun z => poissonKernel z y) x = 0 := by
  rw [euclLaplacian_poissonKernel hxy, hy]
  ring

/-- A point of the open unit ball is not on the unit sphere. -/
theorem ne_of_mem_ball_of_norm_eq_one {x y : EucSpace d} (hx : x ∈ ball (0 : EucSpace d) 1) (hy : ‖y‖ = 1) :
    x ≠ y := by
  rintro rfl
  rw [mem_ball_zero_iff, hy] at hx
  exact lt_irrefl _ hx

/-- For `|y| = 1`, `P(·, y)` is harmonic in `B = 𝔹(0, 1)` in the `C²` sense (65beea4 line 508: `C²` with vanishing
Laplacian, `IsHarmonicR`). -/
theorem isHarmonicR_poissonKernel {y : EucSpace d} (hy : ‖y‖ = 1) :
    IsHarmonicR d (ball (0 : EucSpace d) 1) (fun x => poissonKernel x y) :=
  ⟨(contDiffOn_poissonKernel_left y 2).mono fun _ hx => ne_of_mem_ball_of_norm_eq_one hx hy,
    fun _ hx => euclLaplacian_poissonKernel_eq_zero hy (ne_of_mem_ball_of_norm_eq_one hx hy)⟩

/-- The open set `{(x, y) : x ≠ y}` of `ℝ^d × ℝ^d`. -/
theorem isOpen_offDiag : IsOpen {p : EucSpace d × EucSpace d | p.1 ≠ p.2} :=
  isOpen_ne_fun continuous_fst continuous_snd

/-- `P` is smooth as a function of the pair `(x, y)` on `{x ≠ y}` (FILL for 65beea4 line 522: the first two
`x`-derivatives of `P` are continuous in `(x, y)`). -/
theorem contDiffOn_poissonKernel_uncurry (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun p : EucSpace d × EucSpace d => poissonKernel p.1 p.2) {p | p.1 ≠ p.2} := fun p hp => by
  have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
  refine ContDiffAt.contDiffWithinAt ?_
  unfold poissonKernel
  exact (contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.comp p contDiffAt_fst)).div
    (((contDiffAt_norm ℝ hne).comp p (contDiffAt_fst.sub contDiffAt_snd)).pow d)
    (pow_ne_zero d (norm_ne_zero_iff.2 hne))

end Laplacian

section Bounds

/-- `P(x, y) ≥ 0` for `|x| ≤ 1` (65beea4 line 526, "the kernel is positive"). -/
theorem poissonKernel_nonneg {x y : EucSpace d} (hx : ‖x‖ ≤ 1) : 0 ≤ poissonKernel x y := by
  unfold poissonKernel
  have h1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  positivity

/-- If `|x - y| ≥ δ/2`, then `P(x, y) ≤ (1 - |x|²)(2/δ)^d` (65beea4 line 526), for `|x| ≤ 1` and `δ > 0`. -/
theorem poissonKernel_le_of_half_le_norm_sub {x y : EucSpace d} {δ : ℝ} (hδ : 0 < δ) (hx : ‖x‖ ≤ 1)
    (hxy : δ / 2 ≤ ‖x - y‖) : poissonKernel x y ≤ (1 - ‖x‖ ^ 2) * (2 / δ) ^ d := by
  unfold poissonKernel
  have h1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hδ2 : 0 < δ / 2 := by positivity
  calc (1 - ‖x‖ ^ 2) / ‖x - y‖ ^ d ≤ (1 - ‖x‖ ^ 2) / (δ / 2) ^ d :=
        div_le_div_of_nonneg_left h1 (pow_pos hδ2 d) (pow_le_pow_left₀ hδ2.le hxy d)
    _ = (1 - ‖x‖ ^ 2) * (2 / δ) ^ d := by
        rw [div_eq_mul_inv, ← inv_pow, inv_div]

/-- `P(Qx, Qy) = P(x, y)` for every orthogonal `Q` (65beea4 line 524). -/
theorem poissonKernel_map_linearIsometryEquiv (Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d) (x y : EucSpace d) :
    poissonKernel (Q x) (Q y) = poissonKernel x y := by
  unfold poissonKernel
  rw [← map_sub, Q.norm_map, Q.norm_map]

end Bounds

end PoissonKernel

end LaplacianGrowth.Continuum
