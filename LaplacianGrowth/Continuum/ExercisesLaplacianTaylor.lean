import LaplacianGrowth.Continuum.SmallBalls
import LaplacianGrowth.Potential.LaplacianRadial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The Laplacian at a point of twice differentiability (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Library lemmas for Exercise `x.pointwise-laplacian-counterexample` (line 2257; solution lines 326-346 of
`chapter-solutions.tex`), and the second-order expansion at a point, which also serves Exercise
`x.comparison-with-laplacian` (solution lines 354-356, the Hessian at an interior minimum).

Here "`u` is twice differentiable at `x`" means: `u` is differentiable at every point of a neighbourhood of `x`, and
`Du` is differentiable at `x`, with derivative `B = D²u(x)`.

Map of the Lean names to the solution of `x.pointwise-laplacian-counterexample`:

* Solution lines 327-328, "its second-order expansion": `abs_taylor_le`,
  `|u(x + h) - u(x) - Du(x) h - ½ D²u(x)(h, h)| ≤ ε |h|²` for `|h| < δ`. FILL (the solution uses the expansion without
  proof): the remainder `g(h)` has `g(0) = 0` and derivative `Du(x + h) - Du(x) - D²u(x) h` (the second derivative is
  symmetric, `second_derivative_symmetric_of_eventually_of_real`), of norm at most `ε |h|` by the differentiability of
  `Du` at `x`; the mean value inequality on the ball `𝔹̄(0, |h|)` gives the bound.
* Solution lines 329-335, `Avg_r u(x) - u(x) = r²/(2(d+2)) Δu(x) + o(r²)`: `abs_ballAvg_sub_le`. FILLs: the
  coordinates of the linear and of the quadratic term (`clm_apply_eq_sum`, `bilin_apply_eq_sum`), the average of the
  expansion over the ball (`integral_ball_quadraticPolynomial`, from the moments of `l.linearquadratic`,
  `integral_ball_coord` and `setAverage_ball_quadratic`), and the integrability of `u` on small balls (`u` is
  continuous near `x`).
* Solution lines 327-337, "If `u` is superharmonic at `x`, then ... the centered mean value inequality give[s]
  `Avg_r u(x) - u(x) ≤ 0`. Dividing by `r²` and letting `r ↓ 0` shows that `Δu(x) ≤ 0`":
  `laplacian_nonpos_of_isSuperharmonicAt` (the quotient `(Avg_r u(x) - u(x))/r²` is `≤ 0` for small `r` and tends to
  `Δu(x)/(2(d+2))` as `r ↓ 0`, `le_of_tendsto`).
* Solution lines 339-340, "The smooth function `u(y) = |y - x|⁴` satisfies `Δu(x) = 0`": `contDiff_norm_sub_pow_four`,
  `euclLaplacian_norm_sub_pow_four` (the Laplacian of a function of `|y - x|²`, `LaplacianRadial.euclLaplacian_comp_sq`).
* Solution lines 340-344, "for every `r > 0`, `Avg_r u(x) = d/(d+4) r⁴ > u(x)`": `integral_ball_norm_pow_four` (polar
  coordinates, as `integral_ball_norm_sq`), `setAverage_ball_norm_sub_pow_four`.
* Solution line 345, "Thus `u` is not superharmonic at `x`": `not_isSuperharmonicAt_norm_sub_pow_four`.

For `x.comparison-with-laplacian`, solution lines 355-356, "at such a minimum its Hessian would be nonnegative
definite": `fderiv_fderiv_nonneg_of_isLocalMin`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesLaplacian

/-! ### The second-order expansion at a point -/

section Expansion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second-order expansion of a function twice differentiable at `x` (solution of
`x.pointwise-laplacian-counterexample`, lines 327-328): for every `ε > 0` there is `δ > 0` with
`|u(x + h) - u(x) - Du(x) h - ½ B(h, h)| ≤ ε |h|²` for `|h| < δ`, where `B = D²u(x)`. FILL: the mean value inequality
on `𝔹̄(0, |h|)` for the remainder, whose derivative at `k` is `Du(x + k) - Du(x) - B k`, of norm at most `ε |k|`. -/
theorem abs_taylor_le {u : E → ℝ} {x : E} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) (hB : HasFDerivAt (fderiv ℝ u) B x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : E, ‖h‖ < δ → |u (x + h) - u x - fderiv ℝ u x h - 1 / 2 * B h h| ≤ ε * ‖h‖ ^ 2 := by
  have hsymm : ∀ v w, B v w = B w v :=
    second_derivative_symmetric_of_eventually_of_real (hu.mono fun y hy => hy.hasFDerivAt) hB
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 hu
  obtain ⟨δ₂, hδ₂, h2⟩ :=
    Metric.eventually_nhds_iff_ball.1 ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hB).bound hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh => ?_⟩
  have hmem : ∀ k ∈ closedBall (0 : E) ‖h‖, x + k ∈ ball x δ₁ ∧ k ∈ ball (0 : E) δ₂ := by
    intro k hk
    have hk' : ‖k‖ ≤ ‖h‖ := mem_closedBall_zero_iff.1 hk
    refine ⟨?_, mem_ball_zero_iff.2 (hk'.trans_lt (hh.trans_le (min_le_right _ _)))⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hk'.trans_lt (hh.trans_le (min_le_left _ _))
  have hder : ∀ k ∈ closedBall (0 : E) ‖h‖,
      HasFDerivWithinAt (fun k : E => u (x + k) - u x - fderiv ℝ u x k - 1 / 2 * B k k)
        (fderiv ℝ u (x + k) - fderiv ℝ u x - B k) (closedBall (0 : E) ‖h‖) k := by
    intro k hk
    have hu1 : HasFDerivAt (fun k : E => u (x + k)) (fderiv ℝ u (x + k)) k :=
      (hasFDerivAt_comp_add_left x).2 (h1 (x + k) (hmem k hk).1).hasFDerivAt
    have hq : HasFDerivAt (fun k : E => B k k) ((B k).comp (ContinuousLinearMap.id ℝ E) + B.flip k) k :=
      (B.hasFDerivAt (x := k)).clm_apply (hasFDerivAt_id k)
    have h3 := ((hu1.sub (hasFDerivAt_const (u x) k)).sub (fderiv ℝ u x).hasFDerivAt).sub
      (hq.const_mul (1 / 2 : ℝ))
    refine (h3.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp only [_root_.sub_apply, _root_.zero_apply, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
      hsymm v k]
    ring
  have hbound : ∀ k ∈ closedBall (0 : E) ‖h‖, ‖fderiv ℝ u (x + k) - fderiv ℝ u x - B k‖ ≤ ε * ‖h‖ :=
    fun k hk => (h2 k (hmem k hk).2).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hk) hε.le)
  have hmv := (convex_closedBall (0 : E) ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound
    (mem_closedBall_self (norm_nonneg h)) (mem_closedBall_zero_iff.2 le_rfl)
  have hmv' : ‖(u (x + h) - u x - fderiv ℝ u x h - 1 / 2 * B h h) -
      (u (x + 0) - u x - fderiv ℝ u x 0 - 1 / 2 * B 0 0)‖ ≤ ε * ‖h‖ * ‖h - 0‖ := hmv
  have e0 : u (x + 0) - u x - fderiv ℝ u x 0 - 1 / 2 * B 0 0 = 0 := by simp
  rw [e0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv'
  calc |u (x + h) - u x - fderiv ℝ u x h - 1 / 2 * B h h| ≤ ε * ‖h‖ * ‖h‖ := hmv'
    _ = ε * ‖h‖ ^ 2 := by ring

/-- At an interior minimum the second derivative is nonnegative in every direction (solution of
`x.comparison-with-laplacian`, lines 355-356, "at such a minimum its Hessian would be nonnegative definite"). FILL:
if `B(e, e) < 0`, the expansion `abs_taylor_le` along `s e`, with `Du(x) = 0` at the minimum, gives
`u(x + s e) - u(x) ≤ ¼ s² B(e, e) < 0` for a small `s > 0`. -/
theorem fderiv_fderiv_nonneg_of_isLocalMin {u : E → ℝ} {x : E} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) (hB : HasFDerivAt (fderiv ℝ u) B x) (hmin : IsLocalMin u x)
    (e : E) : 0 ≤ B e e := by
  refine not_lt.1 fun hneg => ?_
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ‖e‖ ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact sq_nonneg _
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = -(B e e) / 4 / (N + 1) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; exact div_pos (by linarith) (by linarith)
  have hεN : ε * N + ε = -(B e e) / 4 := by
    have h := div_mul_cancel₀ (-(B e e) / 4) (by linarith : (0 : ℝ) < N + 1).ne'
    rw [← hε] at h
    linarith
  obtain ⟨δ, hδ, htay⟩ := abs_taylor_le hu hB hεpos
  obtain ⟨ρ, hρ, hρmin⟩ := Metric.eventually_nhds_iff_ball.1 hmin
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min δ ρ := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hm]; exact lt_min hδ hρ
  have hmδ : m ≤ δ := by rw [hm]; exact min_le_left _ _
  have hmρ : m ≤ ρ := by rw [hm]; exact min_le_right _ _
  have hne : 0 < ‖e‖ + 1 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = m / 2 / (‖e‖ + 1) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; exact div_pos (half_pos hmpos) hne
  have hsm : s * ‖e‖ + s = m / 2 := by
    have h := div_mul_cancel₀ (m / 2) hne.ne'
    rw [← hs] at h
    linarith
  have hnorm : ‖s • e‖ = s * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hspos]
  have hlt : ‖s • e‖ < m := by rw [hnorm]; linarith
  have h1 := (abs_le.1 (htay (s • e) (hlt.trans_le hmδ))).2
  have h2 : u x ≤ u (x + s • e) := hρmin (x + s • e) (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hlt.trans_le hmρ)
  have hL : fderiv ℝ u x (s • e) = 0 := by simp [hmin.fderiv_eq_zero]
  have hBs : B (s • e) (s • e) = s * s * B e e := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  rw [hL, hBs, hnorm] at h1
  have h3 : ε * (s * ‖e‖) ^ 2 = ε * N * (s * s) := by rw [hN]; ring
  have h4 : ε * N = -(B e e) / 4 - ε := by linarith
  rw [h3, h4] at h1
  have hss : 0 < s * s := mul_pos hspos hspos
  have h5 : s * s * B e e < 0 := mul_neg_of_pos_of_neg hss hneg
  have h6 : 0 < ε * (s * s) := mul_pos hεpos hss
  linarith

end Expansion

variable {d : ℕ}

/-- A function of class `C²` on an open set is twice differentiable at each of its points: it is differentiable near the
point, and its derivative is differentiable at the point. -/
theorem twice_differentiable_of_contDiffOn {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) {x : EucSpace d} (hx : x ∈ Ω) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) ∧ DifferentiableAt ℝ (fderiv ℝ u) x := by
  have hdu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  exact ⟨eventually_of_mem (hΩ.mem_nhds hx) fun y hy =>
      (hu.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num),
    ((hdu.differentiableOn one_ne_zero) x hx).differentiableAt (hΩ.mem_nhds hx)⟩

/-! ### Coordinates -/

/-- FILL (coordinates of the linear term of the expansion): `L w = ∑_i L(𝐞_i) w_i`. -/
theorem clm_apply_eq_sum (L : EucSpace d →L[ℝ] ℝ) (w : EucSpace d) :
    L w = ∑ i, L (eucBasis d i) * w i := by
  rw [← DivergenceBall.sum_apply_eucBasis_mul_inner L w]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [eucBasis, EuclideanSpace.inner_single_right]

/-- FILL (coordinates of the quadratic term of the expansion): `B(w, w) = ∑_{i,j} B(𝐞_i, 𝐞_j) w_i w_j`. -/
theorem bilin_apply_eq_sum (B : EucSpace d →L[ℝ] EucSpace d →L[ℝ] ℝ) (w : EucSpace d) :
    B w w = ∑ i, ∑ j, B (eucBasis d i) (eucBasis d j) * w i * w j := by
  have h1 : B w w = ∑ i, B (eucBasis d i) w * w i := by
    have h := clm_apply_eq_sum (B.flip w) w
    simpa only [ContinuousLinearMap.flip_apply] using h
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clm_apply_eq_sum (B (eucBasis d i)) w, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### The ball average of the expansion (solution lines 329-335) -/

/-- The integral over `𝔹(0, r)` of a polynomial of degree two, `∫ (a + ∑ b_i w_i + ∑ M_ij w_i w_j) dw
= |𝔹(0, r)| (a + r²/(d+2) ∑_i M_ii)` (the moments of `l.linearquadratic`: `integral_ball_coord`,
`setAverage_ball_quadratic`). -/
theorem integral_ball_quadraticPolynomial (hd : 1 ≤ d) (a : ℝ) (b : Fin d → ℝ) (M : Fin d → Fin d → ℝ) {r : ℝ}
    (hr : 0 < r) :
    ∫ w in ball (0 : EucSpace d) r, (a + ∑ i, b i * w i + ∑ i, ∑ j, M i j * w i * w j) =
      volume.real (ball (0 : EucSpace d) r) * (a + r ^ 2 / (d + 2) * ∑ i, M i i) := by
  have hV : 0 < volume.real (ball (0 : EucSpace d) r) := by
    rw [volume_real_ball hd 0 hr.le]
    exact mul_pos (GreenContinuum.unitBallVolume_pos d) (pow_pos hr d)
  have hlin : ∫ w in ball (0 : EucSpace d) r, ∑ i, b i * w i = 0 := by
    rw [integral_finsetSum]
    · simp only [integral_const_mul, integral_ball_coord, mul_zero, Finset.sum_const_zero]
    · exact fun i _ => integrableOn_ball_of_continuous (by fun_prop) 0 r
  have hquad : ∫ w in ball (0 : EucSpace d) r, ∑ i, ∑ j, M i j * w i * w j =
      volume.real (ball (0 : EucSpace d) r) * (r ^ 2 / (d + 2) * ∑ i, M i i) := by
    have h := setAverage_ball_quadratic hd M (0 : EucSpace d) hr
    rw [setAverage_eq, smul_eq_mul] at h
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h
    rw [← h, mul_inv_cancel_left₀ hV.ne']
  rw [integral_add, integral_add, setIntegral_const, hlin, hquad, smul_eq_mul]
  · ring
  all_goals exact integrableOn_ball_of_continuous (by fun_prop) 0 r

/-- Solution of `x.pointwise-laplacian-counterexample`, lines 329-335: if `u` is twice differentiable at `x`, then
`Avg_r u(x) - u(x) = r²/(2(d+2)) Δu(x) + o(r²)` as `r ↓ 0`; written: for every `ε > 0` there is `δ > 0` with
`|Avg_r u(x) - (u(x) + r²/(2(d+2)) Δu(x))| ≤ ε r²` for `0 < r < δ`. The average over `𝔹(0, r)` of the second-order
expansion (`abs_taylor_le`) is `u(x) + r²/(d+2) ∑_i ½ D²u(x)(𝐞_i, 𝐞_i)` (`integral_ball_quadraticPolynomial`), and the
average of the remainder is at most `ε r²`. -/
theorem abs_ballAvg_sub_le (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d}
    (hu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) (hu2 : DifferentiableAt ℝ (fderiv ℝ u) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      |(⨍ z in ball x r, u z) - (u x + r ^ 2 / (2 * ((d : ℝ) + 2)) * euclLaplacian d u x)| ≤ ε * r ^ 2 := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = fderiv ℝ (fderiv ℝ u) x := ⟨_, rfl⟩
  have hB : HasFDerivAt (fderiv ℝ u) B x := by rw [hBdef]; exact hu2.hasFDerivAt
  have hΔ : euclLaplacian d u x = ∑ i, B (eucBasis d i) (eucBasis d i) := by
    rw [hBdef]
    exact DivergenceBall.euclLaplacian_eq_sum_fderiv_fderiv u x
  obtain ⟨δ₀, hδ₀, htay⟩ := abs_taylor_le hu hB hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 hu
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun r hr hrδ => ?_⟩
  have hV : 0 < volume.real (ball (0 : EucSpace d) r) := by
    rw [volume_real_ball hd 0 hr.le]
    exact mul_pos (GreenContinuum.unitBallVolume_pos d) (pow_pos hr d)
  -- FILL: `u` is continuous on `𝔹̄(x, r)`, hence integrable on `𝔹(x, r)`
  have hcont : ContinuousOn u (closedBall x r) := fun z hz =>
    (h1 z (lt_of_le_of_lt (mem_closedBall.1 hz)
      (hrδ.trans_le (min_le_right _ _)))).continuousAt.continuousWithinAt
  have hF : IntegrableOn (fun w => u (x + w)) (ball (0 : EucSpace d) r) :=
    (SmallBalls.integrableOn_ball_iff_zero_center x r).1
      ((hcont.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall)
  -- the expansion in coordinates
  have hP : ∀ w : EucSpace d, u x + ∑ i, fderiv ℝ u x (eucBasis d i) * w i +
      ∑ i, ∑ j, 1 / 2 * B (eucBasis d i) (eucBasis d j) * w i * w j =
        u x + fderiv ℝ u x w + 1 / 2 * B w w := by
    intro w
    rw [clm_apply_eq_sum (fderiv ℝ u x) w, bilin_apply_eq_sum B w, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hPint := integral_ball_quadraticPolynomial hd (u x) (fun i => fderiv ℝ u x (eucBasis d i))
    (fun i j => 1 / 2 * B (eucBasis d i) (eucBasis d j)) hr
  simp only [hP] at hPint
  have hPI : IntegrableOn (fun w : EucSpace d => u x + fderiv ℝ u x w + 1 / 2 * B w w)
      (ball (0 : EucSpace d) r) := integrableOn_ball_of_continuous (by fun_prop) 0 r
  have hsum : ∑ i, 1 / 2 * B (eucBasis d i) (eucBasis d i) = 1 / 2 * euclLaplacian d u x := by
    rw [hΔ, Finset.mul_sum]
  have hc : r ^ 2 / ((d : ℝ) + 2) * (1 / 2 * euclLaplacian d u x) =
      r ^ 2 / (2 * ((d : ℝ) + 2)) * euclLaplacian d u x := by
    rw [mul_comm (2 : ℝ) ((d : ℝ) + 2), ← div_div]
    ring
  -- the remainder
  have hbound : ‖∫ w in ball (0 : EucSpace d) r, (u (x + w) - (u x + fderiv ℝ u x w + 1 / 2 * B w w))‖ ≤
      ε * r ^ 2 * volume.real (ball (0 : EucSpace d) r) := by
    refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun w hw => ?_
    have hw' : ‖w‖ < r := mem_ball_zero_iff.1 hw
    have h := htay w (hw'.trans (hrδ.trans_le (min_le_left _ _)))
    rw [Real.norm_eq_abs, show u (x + w) - (u x + fderiv ℝ u x w + 1 / 2 * B w w) =
      u (x + w) - u x - fderiv ℝ u x w - 1 / 2 * B w w by ring]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw'.le 2) hε.le)
  have hsub : ∫ w in ball (0 : EucSpace d) r, (u (x + w) - (u x + fderiv ℝ u x w + 1 / 2 * B w w)) =
      (∫ w in ball (0 : EucSpace d) r, u (x + w)) -
        volume.real (ball (0 : EucSpace d) r) *
          (u x + r ^ 2 / (2 * ((d : ℝ) + 2)) * euclLaplacian d u x) := by
    rw [integral_sub hF hPI, hPint, hsum, hc]
  have key : ∀ V I c : ℝ, V ≠ 0 → V⁻¹ * (I - V * c) = V⁻¹ * I - c := fun V I c hV0 => by
    rw [mul_sub, inv_mul_cancel_left₀ hV0]
  have heq : (⨍ z in ball x r, u z) - (u x + r ^ 2 / (2 * ((d : ℝ) + 2)) * euclLaplacian d u x) =
      (volume.real (ball (0 : EucSpace d) r))⁻¹ *
        ∫ w in ball (0 : EucSpace d) r, (u (x + w) - (u x + fderiv ℝ u x w + 1 / 2 * B w w)) := by
    rw [hsub, key _ _ _ hV.ne', SmallBalls.setAverage_ball_eq_zero_center, setAverage_eq, smul_eq_mul]
  rw [heq, abs_mul, abs_of_pos (inv_pos.2 hV)]
  rw [Real.norm_eq_abs] at hbound
  refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hV.le)).trans (le_of_eq ?_)
  rw [mul_comm (ε * r ^ 2) (volume.real (ball (0 : EucSpace d) r)), inv_mul_cancel_left₀ hV.ne']

/-- Solution of `x.pointwise-laplacian-counterexample`, lines 327-337: if `u` is twice differentiable at `x` and
superharmonic at `x`, then `Δu(x) ≤ 0`. "Its second-order expansion and the centered mean value inequality give
`Avg_r u(x) - u(x) = r²/(2(d+2)) Δu(x) + o(r²) ≤ 0`. Dividing by `r²` and letting `r ↓ 0` shows that `Δu(x) ≤ 0`":
the quotient `(Avg_r u(x) - u(x))/r²` tends to `Δu(x)/(2(d+2))` as `r ↓ 0` (the expansion `abs_ballAvg_sub_le`
divided by `r²`), and it is `≤ 0` for small `r > 0` (the centered mean value inequality on the balls `𝔹(x, r)` inside
the neighbourhood `W` of `d.superharmonic`); so `Δu(x)/(2(d+2)) ≤ 0` (`le_of_tendsto`). -/
theorem laplacian_nonpos_of_isSuperharmonicAt (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d}
    (hu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) (hu2 : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hsup : IsSuperharmonicAt (fun y => (u y : EReal)) x) : euclLaplacian d u x ≤ 0 := by
  have hc : (0 : ℝ) < 2 * ((d : ℝ) + 2) := by positivity
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  -- lines 329-335, divided by `r²`: the quotient tends to `Δu(x)/(2(d+2))` as `r ↓ 0`
  have hlim : Tendsto (fun r : ℝ => ((⨍ z in ball x r, u z) - u x) / r ^ 2) (𝓝[>] 0)
      (𝓝 (euclLaplacian d u x / (2 * ((d : ℝ) + 2)))) := by
    refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hexp⟩ := abs_ballAvg_sub_le hd hu hu2 (half_pos hε)
    refine ⟨δ, hδ, fun {r} hr hrδ => ?_⟩
    have hr0 : 0 < r := hr
    have hrδ' : r < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hrδ
      exact hrδ
    have hr2 : 0 < r ^ 2 := pow_pos hr0 2
    have e : ((⨍ z in ball x r, u z) - u x) / r ^ 2 - euclLaplacian d u x / (2 * ((d : ℝ) + 2)) =
        ((⨍ z in ball x r, u z) - (u x + r ^ 2 / (2 * ((d : ℝ) + 2)) * euclLaplacian d u x)) / r ^ 2 := by
      field_simp
      ring
    rw [Real.dist_eq, e, abs_div, abs_of_pos hr2, div_lt_iff₀ hr2]
    exact (hexp r hr0 hrδ').trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hr2)
  -- lines 328 and 333: the centered mean value inequality, `Avg_r u(x) - u(x) ≤ 0` for small `r > 0`
  obtain ⟨W, hW, -, hmv⟩ := hsup
  obtain ⟨t, ht, htW⟩ := Metric.mem_nhds_iff.1 hW
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ((⨍ z in ball x r, u z) - u x) / r ^ 2 ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT ht] with r hr
    have hle := hmv x r hr.1 ((ball_subset_ball hr.2.le).trans htW)
    simp only [eBallAvg, EReal.toReal_coe, EReal.coe_le_coe_iff] at hle
    exact div_nonpos_iff.2 (Or.inr ⟨sub_nonpos.2 hle, sq_nonneg r⟩)
  -- lines 336-337: dividing by `r²` and letting `r ↓ 0`
  have h := le_of_tendsto hlim hev
  refine not_lt.1 fun hpos => ?_
  exact absurd h (not_le.2 (div_pos hpos hc))

/-! ### The example `u(y) = |y - x|⁴` (solution lines 339-345) -/

/-- Solution of `x.pointwise-laplacian-counterexample`, line 339, "the smooth function `u(y) = |y - x|⁴`": it is of
class `C²` (written `(|y - x|²)²`). -/
theorem contDiff_norm_sub_pow_four (x : EucSpace d) :
    ContDiff ℝ 2 (fun y : EucSpace d => (‖y - x‖ ^ 2) ^ 2) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).pow 2

/-- Solution of `x.pointwise-laplacian-counterexample`, lines 339-340: `u(y) = |y - x|⁴` "satisfies `Δu(x) = 0`"
(the Laplacian of `f(|y - x|²)` is `4 s f''(s) + 2 d f'(s)` at `s = |y - x|²`, and `f(s) = s²` has `f'(0) = 0`). -/
theorem euclLaplacian_norm_sub_pow_four (x : EucSpace d) :
    euclLaplacian d (fun y : EucSpace d => (‖y - x‖ ^ 2) ^ 2) x = 0 := by
  have h : euclLaplacian d (fun y : EucSpace d => (‖y - x‖ ^ 2) ^ 2) x = _ :=
    LaplacianRadial.euclLaplacian_comp_sq (f := fun s : ℝ => s ^ 2) (S := univ) isOpen_univ
      (contDiff_id.pow 2).contDiffOn x x (mem_univ _)
  have e0 : ‖x - x‖ ^ 2 = (0 : ℝ) := by simp
  have hd1 : deriv (fun s : ℝ => s ^ 2) (0 : ℝ) = 0 := by
    rw [(hasDerivAt_pow 2 (0 : ℝ)).deriv]
    simp
  rw [h, e0, hd1]
  ring

/-- The radial integral `∫_{𝔹(0, r)} |w|⁴ dw = d ω_d r^{d+4}/(d+4)` (polar coordinates, as `integral_ball_norm_sq`;
solution of `x.pointwise-laplacian-counterexample`, line 342). -/
theorem integral_ball_norm_pow_four (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∫ w in ball (0 : EucSpace d) r, ‖w‖ ^ 4 = d * unitBallVolume d * (r ^ (d + 4) / (d + 4)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : ∫ w in ball (0 : EucSpace d) r, ‖w‖ ^ 4 =
      ∫ w : EucSpace d, (Iio r).indicator (fun s : ℝ => s ^ 4) ‖w‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext w
    simp only [indicator, mem_ball_zero_iff, mem_Iio]
  have h2 : ∫ s in Ioi (0 : ℝ), s ^ (d - 1) • (Iio r).indicator (fun s : ℝ => s ^ 4) s =
      r ^ (d + 4) / (d + 4) := by
    have h3 : EqOn (fun s : ℝ => s ^ (d - 1) • (Iio r).indicator (fun s : ℝ => s ^ 4) s)
        ((Iio r).indicator fun s : ℝ => s ^ (d + 3)) (Ioi 0) := by
      intro s _
      by_cases hsr : s < r
      · simp only [indicator, mem_Iio, hsr, if_true, smul_eq_mul, ← pow_add]
        congr 1
        omega
      · simp [indicator, hsr]
    rw [setIntegral_congr_fun measurableSet_Ioi h3, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_pow]
    push_cast
    ring_nf
  rw [h1, integral_fun_norm_addHaar volume (fun s => (Iio r).indicator (fun s : ℝ => s ^ 4) s),
    finrank_euclideanSpace_fin, h2, nsmul_eq_mul, smul_eq_mul, measureReal_def, unitBallVolume]
  ring

/-- Solution of `x.pointwise-laplacian-counterexample`, lines 340-343: for `u(y) = |y - x|⁴` and every `r > 0`,
`Avg_r u(x) = d/(d+4) r⁴`. -/
theorem setAverage_ball_norm_sub_pow_four (hd : 1 ≤ d) (x : EucSpace d) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball x r, (‖z - x‖ ^ 2) ^ 2 = d / (d + 4) * r ^ 4 := by
  have h : ∀ w : EucSpace d, (‖x + w - x‖ ^ 2) ^ 2 = ‖w‖ ^ 4 := fun w => by
    rw [add_sub_cancel_left]
    ring
  rw [SmallBalls.setAverage_ball_eq_zero_center, setAverage_eq, smul_eq_mul]
  simp only [h]
  rw [integral_ball_norm_pow_four hd hr, volume_real_ball hd 0 hr.le]
  have e : (d : ℝ) * unitBallVolume d * (r ^ (d + 4) / (d + 4)) =
      unitBallVolume d * r ^ d * (d / (d + 4) * r ^ 4) := by ring
  rw [e, inv_mul_cancel_left₀ (mul_pos (GreenContinuum.unitBallVolume_pos d) (pow_pos hr d)).ne']

/-- Solution of `x.pointwise-laplacian-counterexample`, lines 340-345: `u(y) = |y - x|⁴` is not superharmonic at `x`,
since `Avg_r u(x) = d/(d+4) r⁴ > 0 = u(x)` for every `r > 0`, and the mean value inequality at `x` would hold on some
ball `𝔹(x, r)` inside the neighbourhood `W` of `d.superharmonic`. -/
theorem not_isSuperharmonicAt_norm_sub_pow_four (hd : 1 ≤ d) (x : EucSpace d) :
    ¬ IsSuperharmonicAt (fun y : EucSpace d => (((‖y - x‖ ^ 2) ^ 2 : ℝ) : EReal)) x := by
  rintro ⟨W, hW, -, hmv⟩
  obtain ⟨t, ht, htW⟩ := Metric.mem_nhds_iff.1 hW
  have hle := hmv x t ht htW
  simp only [eBallAvg, EReal.toReal_coe, EReal.coe_le_coe_iff] at hle
  rw [setAverage_ball_norm_sub_pow_four hd x ht] at hle
  have e0 : (‖x - x‖ ^ 2) ^ 2 = (0 : ℝ) := by simp
  rw [e0] at hle
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ) / (d + 4) * t ^ 4 := mul_pos (div_pos hd0 (by positivity)) (pow_pos ht 4)
  linarith

end LaplacianGrowth.Continuum.ExercisesLaplacian
