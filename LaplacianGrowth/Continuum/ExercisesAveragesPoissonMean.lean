import LaplacianGrowth.Continuum.ExercisesLaplacianComparison
import LaplacianGrowth.Continuum.PoissonBall

/-!
# The mean value inequality without Green's identity: the unit ball
(`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Library lemmas for Exercise `x.mvt-without-green` (line 2479), parts (a) and (b) on `B = 𝔹(0, 1)`, on the route of its
solution (lines 778-805 of `chapter-solutions.tex`). Here `u ∈ C²` near `B̄` with `Δu ≤ 0`, and `w` is equal to the
Poisson integral `⨍_{∂B} P(x, y) u(y) dS(y)` in `B` and to `u` on `∂B`. The surface measure is `unitSphereMeasure d`, the
Poisson integral of `F : ∂B → ℝ` is the library's `Poisson.poissonIntegral F`, and `h₁` is the Poisson integral of the
constant `1`. The minimum principle and Lemma `l.equivalentdefs` are not used: Exercise `x.comparison-with-laplacian`
(`ExercisesLaplacian.exists_isMinOn_frontier`) takes their place. Map of the Lean names to the solution:

* Lines 779-784, "`Δ_x P(x, y) = 0` ... Differentiating twice under the integral sign therefore gives `Δw = 0` in `B`
  directly": the library's `Poisson.isHarmonicR_poissonIntegral`, used in `mvt_part_a`. FILL: `w` equals the Poisson
  integral near each point of `B`, so it has the same derivatives (`euclLaplacian_congr_of_eventuallyEq`).
* Lines 784-787, "The boundary argument in that proof also needs the kernel to have mean one ... The same
  differentiation gives `Δh₁ = 0`": `Poisson.isHarmonicR_poissonIntegral` for the constants `1` and `-1`, inside
  `poissonIntegral_one_eq_on_closedBall_of_comparison`. FILL: the Poisson integral of `-1` is `-h₁`
  (`poissonIntegral_neg_one`).
* Lines 788-791, "repeat that derivation with Exercise `x.comparison-with-laplacian`, applied on `𝔹(0, r)` to `±h₁`, in
  place of the minimum principle": `poissonIntegral_one_eq_on_closedBall_of_comparison` (`h₁` is constant on each sphere
  `∂𝔹(0, r)`, the library's `Poisson.poissonIntegral_one_eq_of_norm_eq`, so the minimum of `h₁` and of `-h₁` over
  `𝔹̄(0, r)`, attained on `∂𝔹(0, r)`, is that constant).
* Lines 791-792, "This shows that `h₁ = h₁(0) = 1` on `𝔹̄(0, r)` for `0 < r < 1`, so `h₁ ≡ 1` in `B`":
  `poissonIntegral_one_of_comparison` (the library's `Poisson.poissonIntegral_one_zero` for `h₁(0) = 1`).
* Lines 792-794, "Now the boundary argument in the proof of Theorem `t.poisson` gives `w ∈ C(B̄)` with `w = u` on
  `∂B`": the boundary argument of the library (`Poisson.abs_poissonIntegral_sub_le`, `Poisson.tendsto_poissonIntegral`)
  restated with the mean `h₁ = 1` as a hypothesis, `abs_poissonIntegral_sub_le_of_mean_one`,
  `tendsto_poissonIntegral_of_mean_one`; then `mvt_part_a`. FILL: at a point of `B`, `w` is continuous as a `C²`
  function; at `y₀ ∈ ∂B` the limit within `B` and the continuity of `u` on `∂B` combine on `B̄ = B ∪ ∂B`, as in the
  library's `PoissonBall.continuousOn_poissonExtension`.
* Lines 796-797, "(b) Since `Δ(u - w) ≤ 0` in `B` and `u - w = 0` on `∂B`, by Exercise `x.comparison-with-laplacian` we
  have `u - w ≥ 0` in `B`": `mvt_part_b` (FILL: `Δ(u - w) = Δu - Δw`, the library's `euclLaplacian_sub`).
* Lines 798-802, "since `P(0, y)` does not depend on `y ∈ ∂B`, `avg₁ u(0) = w(0) ≤ u(0)`": `mvt_part_b` (the
  library's `poissonKernel_zero_left`, `P(0, y) = 1`).

The translation and scaling of line 803 are in `ExercisesAveragesPoissonMeanBall.lean`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesAverages.PoissonMean

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.Continuum.DivergenceBall
  LaplacianGrowth.Continuum.PoissonKernel LaplacianGrowth.Continuum.Poisson

variable {d : ℕ}

/-! ### `h₁ ≡ 1` by Exercise `x.comparison-with-laplacian` (lines 784-792) -/

/-- FILL (lines 787-790, "to `±h₁`"): the Poisson integral of the constant `-1` is `-h₁`. -/
theorem poissonIntegral_neg_one (x : EucSpace d) :
    poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (-1 : ℝ)) x =
      -poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x := by
  simp only [poissonIntegral, mul_neg, mul_one]
  rw [average_eq, average_eq, integral_neg, smul_neg]

/-- Lines 787-791: "The same differentiation gives `Δh₁ = 0`, so we can repeat that derivation with
Exercise `x.comparison-with-laplacian`, applied on `𝔹(0, r)` to `±h₁`, in place of the minimum principle." For
`0 < r < 1` and `|x| = r`, `h₁ = h₁(x)` on `𝔹̄(0, r)`: `h₁` and `-h₁` are `C²` with vanishing Laplacian in `B`
(`Poisson.isHarmonicR_poissonIntegral` for the constants `1` and `-1`), so by the exercise each attains its minimum over
`𝔹̄(0, r)` at a point of `∂𝔹(0, r)`, where `h₁` has the value `h₁(x)` (`Poisson.poissonIntegral_one_eq_of_norm_eq`). -/
theorem poissonIntegral_one_eq_on_closedBall_of_comparison (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {x : EucSpace d} (hx : ‖x‖ = r) {z : EucSpace d} (hz : z ∈ closedBall (0 : EucSpace d) r) :
    poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) z =
      poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x := by
  -- line 787: `Δh₁ = 0`, and the same for `-h₁`
  have hh1 : IsHarmonicR d (ball (0 : EucSpace d) 1)
      (poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ))) :=
    isHarmonicR_poissonIntegral (integrable_const 1)
  have hh2 : IsHarmonicR d (ball (0 : EucSpace d) 1)
      (poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (-1 : ℝ))) :=
    isHarmonicR_poissonIntegral (integrable_const (-1))
  have hsub : ball (0 : EucSpace d) r ⊆ ball 0 1 := ball_subset_ball hr1.le
  have hcsub : closedBall (0 : EucSpace d) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hcl : closure (ball (0 : EucSpace d) r) = closedBall 0 r := closure_ball 0 hr.ne'
  have hfr : frontier (ball (0 : EucSpace d) r) = sphere 0 r := frontier_ball 0 hr.ne'
  have hne : (closure (ball (0 : EucSpace d) r)).Nonempty := ⟨0, by rw [hcl]; exact mem_closedBall_self hr.le⟩
  have hconst : ∀ y ∈ frontier (ball (0 : EucSpace d) r),
      poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) y =
        poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x := fun y hy => by
    rw [hfr, mem_sphere_zero_iff_norm] at hy
    exact poissonIntegral_one_eq_of_norm_eq (hy.trans hx.symm)
  -- lines 788-790: Exercise `x.comparison-with-laplacian` on `𝔹(0, r)` for `h₁`
  obtain ⟨y, hy, hymin⟩ := ExercisesLaplacian.exists_isMinOn_frontier hd isOpen_ball isBounded_ball
    (hh1.1.mono hsub) (by rw [hcl]; exact hh1.1.continuousOn.mono hcsub) (fun p hp => (hh1.2 p (hsub hp)).le) hne
  -- and for `-h₁`
  obtain ⟨y', hy', hy'min⟩ := ExercisesLaplacian.exists_isMinOn_frontier hd isOpen_ball isBounded_ball
    (hh2.1.mono hsub) (by rw [hcl]; exact hh2.1.continuousOn.mono hcsub) (fun p hp => (hh2.2 p (hsub hp)).le) hne
  rw [hcl] at hymin hy'min
  have a1 := hymin z hz
  have a2 := hy'min z hz
  rw [hconst y hy] at a1
  rw [poissonIntegral_neg_one, poissonIntegral_neg_one, hconst y' hy'] at a2
  linarith

/-- Lines 791-792: "This shows that `h₁ = h₁(0) = 1` on `𝔹̄(0, r)` for `0 < r < 1`, so `h₁ ≡ 1` in `B`" (`h₁(0) = 1`
since `P(0, y) = 1`, the library's `Poisson.poissonIntegral_one_zero`). -/
theorem poissonIntegral_one_of_comparison (hd : 1 ≤ d) {x : EucSpace d} (hx : x ∈ ball (0 : EucSpace d) 1) :
    poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x = 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact poissonIntegral_one_zero hd
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hr1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  rw [← poissonIntegral_one_eq_on_closedBall_of_comparison hd hr hr1 rfl (mem_closedBall_self hr.le),
    poissonIntegral_one_zero hd]

/-! ### The boundary argument of `t.poisson`, with the mean `h₁ = 1` as a hypothesis (lines 792-794) -/

/-- The inequality of the boundary argument in the proof of `t.poisson` (the library's
`Poisson.abs_poissonIntegral_sub_le`, the same proof), with `h₁(x) = 1` as a hypothesis instead of the library's
`Poisson.poissonIntegral_one` (which uses the minimum principle): for `x ∈ B` with `|x - y₀| < δ/2`, where
`|F(y) - F(y₀)| ≤ ε` whenever `|y - y₀| < δ`, `|h(x) - F(y₀)| ≤ ε + (1 - |x|²)(2/δ)^d ⨍ |F(y) - F(y₀)| dS(y)`. -/
theorem abs_poissonIntegral_sub_le_of_mean_one (hd : 1 ≤ d) {F : sphere (0 : EucSpace d) 1 → ℝ}
    (hF : Integrable F (unitSphereMeasure d)) {y₀ : sphere (0 : EucSpace d) 1} {x : EucSpace d}
    (hx : x ∈ ball (0 : EucSpace d) 1) (hone : poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x = 1)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hFε : ∀ y : sphere (0 : EucSpace d) 1, dist y y₀ < δ → |F y - F y₀| ≤ ε)
    (hxy₀ : ‖x - (y₀ : EucSpace d)‖ < δ / 2) :
    |poissonIntegral F x - F y₀| ≤
      ε + (1 - ‖x‖ ^ 2) * (2 / δ) ^ d * ⨍ y, |F y - F y₀| ∂unitSphereMeasure d := by
  set μ := unitSphereMeasure d with hμ
  set c := (μ.real univ)⁻¹ with hc
  have hcpos : 0 < c := inv_pos.2 (unitSphereMeasure_real_univ_pos hd)
  set K := (1 - ‖x‖ ^ 2) * (2 / δ) ^ d with hK
  have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le
  have hK0 : 0 ≤ K := mul_nonneg (by nlinarith [norm_nonneg x]) (by positivity)
  have hP : Integrable (fun y : sphere (0 : EucSpace d) 1 => poissonKernel x (y : EucSpace d)) μ := by
    simpa using integrable_poissonKernel_mul (integrable_const (1 : ℝ)) hx
  have hPF := integrable_poissonKernel_mul hF hx
  have hPG := integrable_poissonKernel_mul (hF.sub (integrable_const (F y₀))) hx
  have hG : Integrable (fun y => |F y - F y₀|) μ := (hF.sub (integrable_const _)).abs
  -- `h₁(x) = 1`: the kernel has mean one (the hypothesis)
  have h1 : c * ∫ y, poissonKernel x (y : EucSpace d) ∂μ = 1 := by
    have h := hone
    simpa only [poissonIntegral, average_eq, smul_eq_mul, mul_one] using h
  -- `h(x) - F(y₀) = ⨍ P(x, y)(F(y) - F(y₀)) dS(y)`
  have hdiff : poissonIntegral F x - F y₀ = c * ∫ y, poissonKernel x (y : EucSpace d) * (F y - F y₀) ∂μ := by
    have hsplit : ∫ y, poissonKernel x (y : EucSpace d) * (F y - F y₀) ∂μ =
        ∫ y, poissonKernel x (y : EucSpace d) * F y ∂μ - (∫ y, poissonKernel x (y : EucSpace d) ∂μ) * F y₀ := by
      rw [← integral_mul_const, ← integral_sub hPF (hP.mul_const _)]
      congr 1
      funext y
      ring
    rw [poissonIntegral, average_eq, smul_eq_mul, hsplit, mul_sub, ← mul_assoc, h1, one_mul]
  -- the pointwise bound
  have hpt : ∀ y : sphere (0 : EucSpace d) 1,
      |poissonKernel x (y : EucSpace d) * (F y - F y₀)| ≤ ε * poissonKernel x (y : EucSpace d) + K * |F y - F y₀| := by
    intro y
    have hPnn : 0 ≤ poissonKernel x (y : EucSpace d) := poissonKernel_nonneg hx1
    rw [abs_mul, abs_of_nonneg hPnn]
    by_cases hy : dist y y₀ < δ
    · have h := hFε y hy
      nlinarith [abs_nonneg (F y - F y₀)]
    · push Not at hy
      have hxy : δ / 2 ≤ ‖x - (y : EucSpace d)‖ := by
        rw [Subtype.dist_eq, dist_eq_norm] at hy
        have h := norm_sub_le_norm_sub_add_norm_sub (y : EucSpace d) x y₀
        rw [norm_sub_rev (y : EucSpace d) x] at h
        linarith
      have hPK := poissonKernel_le_of_half_le_norm_sub hδ hx1 hxy
      nlinarith [abs_nonneg (F y - F y₀)]
  calc |poissonIntegral F x - F y₀| = c * |∫ y, poissonKernel x (y : EucSpace d) * (F y - F y₀) ∂μ| := by
        rw [hdiff, abs_mul, abs_of_pos hcpos]
    _ ≤ c * ∫ y, (ε * poissonKernel x (y : EucSpace d) + K * |F y - F y₀|) ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ hcpos.le
        exact abs_integral_le_integral_abs.trans
          (integral_mono hPG.abs ((hP.const_mul ε).add (hG.const_mul K)) hpt)
    _ = ε * (c * ∫ y, poissonKernel x (y : EucSpace d) ∂μ) + K * (c * ∫ y, |F y - F y₀| ∂μ) := by
        rw [integral_add (hP.const_mul ε) (hG.const_mul K), integral_const_mul, integral_const_mul]
        ring
    _ = ε + K * ⨍ y, |F y - F y₀| ∂μ := by
        rw [h1, average_eq, smul_eq_mul]
        ring

/-- The boundary limit of `t.poisson` (the library's `Poisson.tendsto_poissonIntegral`, the same proof), with `h₁ = 1`
in `B` as a hypothesis: if `F` is continuous at `y₀ ∈ ∂B`, then `h(x) → F(y₀)` as `x → y₀` within `B`. -/
theorem tendsto_poissonIntegral_of_mean_one (hd : 1 ≤ d) {F : sphere (0 : EucSpace d) 1 → ℝ}
    (hF : Integrable F (unitSphereMeasure d))
    (hone : ∀ x ∈ ball (0 : EucSpace d) 1, poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x = 1)
    {y₀ : sphere (0 : EucSpace d) 1} (hcont : ContinuousAt F y₀) :
    Tendsto (poissonIntegral F) (𝓝[ball (0 : EucSpace d) 1] (y₀ : EucSpace d)) (𝓝 (F y₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (half_pos hε)
  set M := ⨍ y, |F y - F y₀| ∂unitSphereMeasure d with hM
  have hy₀ : ‖(y₀ : EucSpace d)‖ = 1 := norm_eq_of_mem_sphere y₀
  have hlim : Tendsto (fun x : EucSpace d => (1 - ‖x‖ ^ 2) * (2 / δ) ^ d * M) (𝓝 (y₀ : EucSpace d)) (𝓝 0) := by
    have hc : Continuous fun x : EucSpace d => (1 - ‖x‖ ^ 2) * (2 / δ) ^ d * M := by fun_prop
    simpa [hy₀] using hc.tendsto (y₀ : EucSpace d)
  have hev1 : ∀ᶠ x in 𝓝 (y₀ : EucSpace d), (1 - ‖x‖ ^ 2) * (2 / δ) ^ d * M < ε / 2 :=
    hlim.eventually_lt_const (half_pos hε)
  have hev2 : ∀ᶠ x in 𝓝 (y₀ : EucSpace d), ‖x - (y₀ : EucSpace d)‖ < δ / 2 := by
    filter_upwards [ball_mem_nhds (y₀ : EucSpace d) (half_pos hδ)] with x hx
    rwa [mem_ball, dist_eq_norm] at hx
  filter_upwards [nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hev2, self_mem_nhdsWithin] with x h1 h2 hx
  have hFε : ∀ y : sphere (0 : EucSpace d) 1, dist y y₀ < δ → |F y - F y₀| ≤ ε / 2 := fun y hy => by
    rw [← Real.dist_eq]
    exact (hFδ hy).le
  have h := abs_poissonIntegral_sub_le_of_mean_one hd hF hx (hone x hx) (half_pos hε).le hδ hFε h2
  rw [Real.dist_eq]
  linarith

/-! ### Part (a) -/

/-- FILL (line 783, "gives `Δw = 0` in `B`"): the Laplacian at `x` depends only on the values near `x`. -/
theorem euclLaplacian_congr_of_eventuallyEq {f g : EucSpace d → ℝ} {x : EucSpace d} (h : f =ᶠ[𝓝 x] g) :
    euclLaplacian d f x = euclLaplacian d g x := by
  have h2 : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := by
    filter_upwards [h.eventuallyEq_nhds] with z hz
    exact hz.fderiv_eq
  rw [euclLaplacian_eq_sum_fderiv_fderiv f x, h2.fderiv_eq, ← euclLaplacian_eq_sum_fderiv_fderiv g x]

/-- Exercise `x.mvt-without-green` (a) (solution lines 779-794): for `u` continuous on `B̄` and `w` equal to the
Poisson integral of `u|_{∂B}` in `B` and to `u` on `∂B`, `w ∈ C(B̄)`, `w ∈ C²(B)` and `Δw = 0` in `B`. The Laplacian:
`Poisson.isHarmonicR_poissonIntegral` (lines 779-784). The continuity on `B̄`: the boundary argument
`tendsto_poissonIntegral_of_mean_one` with `h₁ ≡ 1` from `poissonIntegral_one_of_comparison` (lines 784-794). -/
theorem mvt_part_a (hd : 1 ≤ d) {u : EucSpace d → ℝ} (hu : ContinuousOn u (closedBall (0 : EucSpace d) 1))
    {w : EucSpace d → ℝ}
    (hwB : ∀ x ∈ ball (0 : EucSpace d) 1,
      w x = ⨍ y, poissonKernel x (y : EucSpace d) * u (y : EucSpace d) ∂unitSphereMeasure d)
    (hwS : ∀ x ∈ sphere (0 : EucSpace d) 1, w x = u x) :
    ContinuousOn w (closedBall (0 : EucSpace d) 1) ∧ ContDiffOn ℝ 2 w (ball (0 : EucSpace d) 1) ∧
      ∀ x ∈ ball (0 : EucSpace d) 1, euclLaplacian d w x = 0 := by
  have hS : ContinuousOn u (sphere (0 : EucSpace d) 1) := hu.mono sphere_subset_closedBall
  have hF : Integrable (fun y : sphere (0 : EucSpace d) 1 => u (y : EucSpace d)) (unitSphereMeasure d) :=
    PoissonBall.integrable_restrict hS
  -- lines 779-784: `Δ` of the Poisson integral, by differentiating under the integral sign
  have hP : IsHarmonicR d (ball (0 : EucSpace d) 1)
      (poissonIntegral fun y : sphere (0 : EucSpace d) 1 => u (y : EucSpace d)) :=
    isHarmonicR_poissonIntegral hF
  have hwP : ∀ x ∈ ball (0 : EucSpace d) 1,
      w x = poissonIntegral (fun y : sphere (0 : EucSpace d) 1 => u (y : EucSpace d)) x := hwB
  have hev : ∀ x ∈ ball (0 : EucSpace d) 1,
      poissonIntegral (fun y : sphere (0 : EucSpace d) 1 => u (y : EucSpace d)) =ᶠ[𝓝 x] w := fun x hx =>
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun z hz => (hwP z hz).symm
  -- lines 784-792: `h₁ ≡ 1`
  have hone : ∀ x ∈ ball (0 : EucSpace d) 1,
      poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x = 1 := fun x hx =>
    poissonIntegral_one_of_comparison hd hx
  refine ⟨?_, hP.1.congr hwP, fun x hx => ?_⟩
  · -- lines 792-794: the boundary argument
    intro x hx
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
    · have hxb : x ∈ ball (0 : EucSpace d) 1 := mem_ball_zero_iff.2 hlt
      have hcont : ContinuousAt (poissonIntegral fun y : sphere (0 : EucSpace d) 1 => u (y : EucSpace d)) x :=
        hP.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hxb)
      exact (hcont.congr (hev x hxb)).continuousWithinAt
    · have hxs : x ∈ sphere (0 : EucSpace d) 1 := mem_sphere_zero_iff_norm.2 heq
      have hy₀ : ContinuousAt (fun y : sphere (0 : EucSpace d) 1 => u (y : EucSpace d)) ⟨x, hxs⟩ :=
        hS.restrict.continuousAt
      unfold ContinuousWithinAt
      rw [← ball_union_sphere, nhdsWithin_union, tendsto_sup, hwS x hxs]
      refine ⟨?_, ?_⟩
      · have h := tendsto_poissonIntegral_of_mean_one hd hF hone hy₀
        refine Tendsto.congr' ?_ h
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (hwP z hz).symm
      · have h := (hS x hxs).tendsto
        refine Tendsto.congr' ?_ h
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (hwS z hz).symm
  · -- line 783: `Δw = 0` in `B`
    rw [← euclLaplacian_congr_of_eventuallyEq (hev x hx)]
    exact hP.2 x hx

/-! ### Part (b) on `B` -/

/-- Exercise `x.mvt-without-green` (b) on `B` (solution lines 796-802): for `u ∈ C²(B) ∩ C(B̄)` with `Δu ≤ 0` in `B`
and `w` as in (a), `avg₁ u(0) = w(0) ≤ u(0)`. "Since `Δ(u - w) ≤ 0` in `B` and `u - w = 0` on `∂B`, by Exercise
`x.comparison-with-laplacian` we have `u - w ≥ 0` in `B`" (`Δw = 0` from `mvt_part_a`; FILL: `Δ(u - w) = Δu - Δw`,
`euclLaplacian_sub`), "and since `P(0, y)` does not depend on `y ∈ ∂B`" (`P(0, y) = 1`, `poissonKernel_zero_left`),
`avg₁ u(0) = w(0) ≤ u(0)`. -/
theorem mvt_part_b (hd : 1 ≤ d) {u : EucSpace d → ℝ} (hu2 : ContDiffOn ℝ 2 u (ball (0 : EucSpace d) 1))
    (hΔ : ∀ x ∈ ball (0 : EucSpace d) 1, euclLaplacian d u x ≤ 0)
    (hu : ContinuousOn u (closedBall (0 : EucSpace d) 1)) {w : EucSpace d → ℝ}
    (hwB : ∀ x ∈ ball (0 : EucSpace d) 1,
      w x = ⨍ y, poissonKernel x (y : EucSpace d) * u (y : EucSpace d) ∂unitSphereMeasure d)
    (hwS : ∀ x ∈ sphere (0 : EucSpace d) 1, w x = u x) :
    sphereAvg u 0 1 = w 0 ∧ w 0 ≤ u 0 := by
  obtain ⟨hwc, hw2, hwΔ⟩ := mvt_part_a hd hu hwB hwS
  have hcl : closure (ball (0 : EucSpace d) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  -- lines 796-797: Exercise `x.comparison-with-laplacian` for `u - w` on `B`
  obtain ⟨y, hy, hymin⟩ := ExercisesLaplacian.exists_isMinOn_frontier hd isOpen_ball isBounded_ball
    (hu2.sub hw2) (by rw [hcl]; exact hu.sub hwc)
    (fun p hp => by
      rw [euclLaplacian_sub (hu2.contDiffAt (isOpen_ball.mem_nhds hp)) (hw2.contDiffAt (isOpen_ball.mem_nhds hp)),
        hwΔ p hp, sub_zero]
      exact hΔ p hp)
    ⟨0, by rw [hcl]; exact mem_closedBall_self zero_le_one⟩
  rw [frontier_ball (0 : EucSpace d) one_ne_zero] at hy
  have h0 : u y - w y ≤ u 0 - w 0 := hymin 0 (subset_closure (mem_ball_self one_pos))
  rw [hwS y hy, sub_self] at h0
  -- lines 798-802: `P(0, y) = 1`, so `w(0) = avg₁ u(0)`
  have hw0 : w 0 = sphereAvg u 0 1 := by
    rw [hwB 0 (mem_ball_self one_pos)]
    unfold sphereAvg
    refine average_congr (Filter.Eventually.of_forall fun y => ?_)
    show poissonKernel 0 (y : EucSpace d) * u (y : EucSpace d) = u (0 + (1 : ℝ) • (y : EucSpace d))
    rw [poissonKernel_zero_left (mem_sphere_zero_iff_norm.1 y.2), one_mul, zero_add, one_smul]
  exact ⟨hw0.symm, by linarith⟩

end LaplacianGrowth.Continuum.ExercisesAverages.PoissonMean
