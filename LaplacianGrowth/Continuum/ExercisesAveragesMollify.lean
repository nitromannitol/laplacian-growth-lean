import LaplacianGrowth.Continuum.HarmonicSmooth

/-!
# Mollification as a mixture of ball averages: bounds, smoothness, and the integral over a ball

For Exercise `x.supersmoothapprox` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter line 2565;
solution in `chapter-solutions.tex`, lines 915-966). With `φ_ε(y) = ε^{-d} η(y/ε)` the rescaled mollifier of the library
(`mollifierScaled`; the solution's `η_n` is `φ_{1/n}`), `mollify d ε F x = ∫ F(y) φ_ε(x - y) dy` is the solution's
`u_n(x) = ∫_{𝔹(0, 1/n)} u(x - y) η_n(y) dy` after the change of variable `y ↦ x - y` (`mollify_eq_integral_sub`).

* `mollify_eq_mixture`: formula `eq:mixtureofaverages` with `V = q_n` (solution lines 932-940),
  `u_n(x) = ∫_0^ε (-q'(r)) |𝔹(x, r)| Avg_r F(x) dr`;
* `integral_mixtureWeights_eq_one`: the same formula for the constant function `1`, so the weights have total mass one
  (lines 941-943);
* `mollify_le`, `le_mollify`: comparing the two integrals, `u_n(x) ≤ a` if all `Avg_r F(x) ≤ a`, and `u_n(x) ≥ b` if all
  `Avg_r F(x) ≥ b` (lines 943-944);
* `contDiffAt_mollify`: "`u_n` is smooth on `Ω_{1/n}`" (line 928);
* `setIntegral_mollify_eq`: Fubini's theorem (lines 944-949), `∫_{𝔹(y, r)} u_n = ∫ η_n(t) ∫_{𝔹(y - t, r)} F dt`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesAverages

variable {d : ℕ}

/-- `u_ε(x) = ∫ F(y) φ_ε(x - y) dy`, the convolution of `F` with the rescaled mollifier (solution lines 922-926 with
`ε = 1/n`). -/
noncomputable def mollify (d : ℕ) (ε : ℝ) (F : EucSpace d → ℝ) (x : EucSpace d) : ℝ :=
  ∫ y, F y * mollifierScaled d ε (x - y)

/-- `φ_ε ≤ V(0)`, the value of its decreasing profile at `0`. -/
theorem mollifierScaled_le {ε : ℝ} (hε : 0 < ε) (y : EucSpace d) :
    mollifierScaled d ε y ≤ mollifierProfile d ε 0 := by
  rw [mollifierScaled_eq hε]
  exact antitoneOn_mollifierProfile hε (mem_Ici.2 le_rfl) (mem_Ici.2 (norm_nonneg y)) (norm_nonneg y)

/-- FILL: `t ↦ φ_ε(t) H(t)` is integrable for `H` integrable (`φ_ε` is continuous and bounded). -/
theorem integrable_mollifierScaled_mul {ε : ℝ} (hε : 0 < ε) {H : EucSpace d → ℝ} (hH : Integrable H) :
    Integrable (fun t => mollifierScaled d ε t * H t) := by
  have hcont : Continuous (mollifierScaled d ε) := (contDiff_mollifierScaled d ε).continuous
  refine (hH.norm.const_mul (mollifierProfile d ε 0)).mono'
    (hcont.aestronglyMeasurable.mul hH.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Real.norm_of_nonneg (mollifierScaled_nonneg hε t)]
  exact mul_le_mul_of_nonneg_right (mollifierScaled_le hε t) (norm_nonneg _)

/-- FILL: the integrand of `u_ε(x)` is integrable when `F ∈ L¹(𝔹(x, ε))` (`φ_ε(x - ·)` vanishes off `𝔹(x, ε)`). -/
theorem integrable_mul_mollifierScaled {ε : ℝ} (hε : 0 < ε) {F : EucSpace d → ℝ} {x : EucSpace d}
    (hF : IntegrableOn F (ball x ε)) : Integrable (fun y => F y * mollifierScaled d ε (x - y)) := by
  have hG : Integrable ((ball x ε).indicator F) := hF.integrable_indicator measurableSet_ball
  have hcont : Continuous fun y : EucSpace d => mollifierScaled d ε (x - y) :=
    (contDiff_mollifierScaled d ε).continuous.comp (continuous_const.sub continuous_id)
  have heq : (fun y => F y * mollifierScaled d ε (x - y)) =
      fun y => (ball x ε).indicator F y * mollifierScaled d ε (x - y) := by
    funext y
    by_cases hy : y ∈ ball x ε
    · rw [indicator_of_mem hy]
    · have h1 : ε ≤ ‖x - y‖ := by
        rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hy
        exact hy
      rw [indicator_of_notMem hy, mollifierScaled_eq_zero hε h1, mul_zero, zero_mul]
  rw [heq]
  refine (hG.norm.mul_const (mollifierProfile d ε 0)).mono'
    (hG.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (mollifierScaled_nonneg hε _)]
  exact mul_le_mul_of_nonneg_left (mollifierScaled_le hε _) (norm_nonneg _)

/-- `u_ε(x)` depends only on the values of `F` in `𝔹(x, ε)`. -/
theorem mollify_congr {ε : ℝ} (hε : 0 < ε) {F G : EucSpace d → ℝ} {x : EucSpace d}
    (h : ∀ y ∈ ball x ε, F y = G y) : mollify d ε F x = mollify d ε G x := by
  show ∫ y, F y * mollifierScaled d ε (x - y) = ∫ y, G y * mollifierScaled d ε (x - y)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show F y * mollifierScaled d ε (x - y) = G y * mollifierScaled d ε (x - y)
  by_cases hy : y ∈ ball x ε
  · rw [h y hy]
  · have h1 : ε ≤ ‖x - y‖ := by
      rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hy
      exact hy
    rw [mollifierScaled_eq_zero hε h1, mul_zero, mul_zero]

/-- The printed form of `u_ε` (solution lines 922-926): `u_ε(x) = ∫ φ_ε(t) F(x - t) dt`. -/
theorem mollify_eq_integral_sub (ε : ℝ) (F : EucSpace d → ℝ) (x : EucSpace d) :
    mollify d ε F x = ∫ t, mollifierScaled d ε t * F (x - t) := by
  have h := integral_sub_left_eq_self (fun t => F t * mollifierScaled d ε (x - t)) volume x
  simp only [sub_sub_cancel] at h
  show ∫ t, F t * mollifierScaled d ε (x - t) = _
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show F (x - t) * mollifierScaled d ε t = mollifierScaled d ε t * F (x - t)
  ring

/-- `∫_{𝔹(x, r)} F = |𝔹(x, r)| Avg_r F(x)` (the volume `|𝔹(x, r)| = ω_d r^d`, as in the weights of solution line 938). -/
theorem setIntegral_ball_eq_measureReal_mul_average (F : EucSpace d → ℝ) (x : EucSpace d) (r : ℝ) :
    ∫ y in ball x r, F y = volume.real (ball x r) * ⨍ y in ball x r, F y := by
  rw [← smul_eq_mul]
  exact (measure_smul_setAverage F measure_ball_lt_top.ne).symm

/-- FILL (the solution integrates against the weights `(-q'(r)) ω_d r^d dr` without comment): for `F ∈ L¹(𝔹(x, ε))`,
`r ↦ (-q'(r)) ∫_{𝔹(x, r)} F` is integrable on `(0, ε)`: it is measurable (measurability of a parametric integral) and
bounded by `sup_{[0, ε]} |q'| ∫_{𝔹(x, ε)} |F|`. -/
theorem integrableOn_neg_deriv_mul_setIntegral {ε : ℝ} {F : EucSpace d → ℝ} {x : EucSpace d}
    (hF : IntegrableOn F (ball x ε)) :
    IntegrableOn (fun r => (-deriv (mollifierProfile d ε) r) * ∫ y in ball x r, F y) (Ioo 0 ε) := by
  have hG : Integrable ((ball x ε).indicator F) := hF.integrable_indicator measurableSet_ball
  obtain ⟨G', hG'm, hGG'⟩ : ∃ G' : EucSpace d → ℝ, StronglyMeasurable G' ∧ (ball x ε).indicator F =ᵐ[volume] G' :=
    ⟨_, hG.aestronglyMeasurable.stronglyMeasurable_mk, hG.aestronglyMeasurable.ae_eq_mk⟩
  have hG'i : Integrable G' := hG.congr hGG'
  set S : Set (ℝ × EucSpace d) := {p | dist p.2 x < p.1} with hSdef
  have hS : MeasurableSet S := (isOpen_lt (continuous_snd.dist continuous_const) continuous_fst).measurableSet
  have hmeas : StronglyMeasurable fun r : ℝ => ∫ y, S.indicator (fun p => G' p.2) (r, y) :=
    ((hG'm.comp_measurable measurable_snd).indicator hS).integral_prod_right'
  have heq : ∀ r ∈ Ioo 0 ε, ∫ y in ball x r, F y = ∫ y, S.indicator (fun p => G' p.2) (r, y) := by
    intro r hr
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [hGG'] with y hy
    by_cases hyr : y ∈ ball x r
    · have hS' : (r, y) ∈ S := hyr
      rw [indicator_of_mem hyr, indicator_of_mem hS', ← hy, indicator_of_mem (ball_subset_ball hr.2.le hyr)]
    · have hS' : (r, y) ∉ S := hyr
      rw [indicator_of_notMem hyr, indicator_of_notMem hS']
  have hcont : Continuous (deriv (mollifierProfile d ε)) :=
    (contDiff_mollifierProfile d ε).continuous_deriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Icc 0 ε))
  refine Integrable.mono' (integrableOn_const (C := C * ∫ y, ‖G' y‖) measure_Ioo_lt_top.ne) ?_ ?_
  · refine ((hcont.neg.aestronglyMeasurable).mul hmeas.aestronglyMeasurable).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_)
    dsimp only
    rw [heq r hr]
    rfl
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_)
    rw [norm_mul, norm_neg, heq r hr]
    have h1 : ‖∫ y, S.indicator (fun p => G' p.2) (r, y)‖ ≤ ∫ y, ‖G' y‖ := by
      refine norm_integral_le_of_norm_le hG'i.norm (Eventually.of_forall fun y => ?_)
      by_cases hy : (r, y) ∈ S
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, norm_zero]
        exact norm_nonneg _
    exact mul_le_mul (hC r (Ioo_subset_Icc_self hr)) h1 (norm_nonneg _)
      ((norm_nonneg _).trans (hC r (Ioo_subset_Icc_self hr)))

/-- Solution lines 932-940: "Let `q_n(r) = η_n(r e_1)`. Since `q_n` is decreasing and vanishes at `1/n`, by formula
`eq:mixtureofaverages` with `V = q_n` we have `u_n(x) = ∫_0^{1/n} (-q_n'(r)) ω_d r^d Avg_r u(x) dr`": the library's
mixture formula (`convolution_radial_eq_integral_ball`) for `F`, with `V = q` the profile of `φ_ε`
(`mollifierScaled_eq`, `mollifierProfile_eq_zero`); `ω_d r^d` is written `|𝔹(x, r)|`. -/
theorem mollify_eq_mixture {ε : ℝ} (hε : 0 < ε) {F : EucSpace d → ℝ} {x : EucSpace d}
    (hF : IntegrableOn F (ball x ε)) :
    mollify d ε F x = ∫ r in Ioo 0 ε, (-deriv (mollifierProfile d ε) r) *
      (volume.real (ball x r) * ⨍ y in ball x r, F y) := by
  have hV : ContDiff ℝ 1 (mollifierProfile d ε) :=
    (contDiff_mollifierProfile d ε).of_le (by exact_mod_cast le_top)
  have h := convolution_radial_eq_integral_ball hV hε (fun _ h => mollifierProfile_eq_zero hε h) x hF
  rw [convolution_mul] at h
  have e : mollify d ε F x = ∫ y, F y * mollifierProfile d ε ‖x - y‖ := by
    show ∫ y, F y * mollifierScaled d ε (x - y) = _
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show F y * mollifierScaled d ε (x - y) = F y * mollifierProfile d ε ‖x - y‖
    rw [mollifierScaled_eq hε]
  rw [e, h]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  show (-deriv (mollifierProfile d ε) r) * ∫ y in ball x r, F y = _
  rw [setIntegral_ball_eq_measureReal_mul_average]

/-- Solution lines 941-943: "Applying `eq:mixtureofaverages` to the constant function `1` shows that the nonnegative
weights `(-q_n'(r)) ω_d r^d dr` have total mass one": the library's mixture formula
(`convolution_radial_eq_integral_ball`) for the constant `1` at `x`, whose left side is `∫ φ_ε(x - y) dy = 1`
(`integral_mollifierScaled`). -/
theorem integral_mixtureWeights_eq_one {ε : ℝ} (hε : 0 < ε) (x : EucSpace d) :
    ∫ r in Ioo 0 ε, (-deriv (mollifierProfile d ε) r) * volume.real (ball x r) = 1 := by
  have hV : ContDiff ℝ 1 (mollifierProfile d ε) :=
    (contDiff_mollifierProfile d ε).of_le (by exact_mod_cast le_top)
  have h := convolution_radial_eq_integral_ball hV hε (fun _ h => mollifierProfile_eq_zero hε h)
    (f := fun _ : EucSpace d => (1 : ℝ)) x (integrableOn_const measure_ball_lt_top.ne)
  rw [convolution_mul] at h
  have h1 : ∫ y, (1 : ℝ) * mollifierProfile d ε ‖x - y‖ = 1 := by
    have e : (fun y : EucSpace d => (1 : ℝ) * mollifierProfile d ε ‖x - y‖) =
        fun y => mollifierScaled d ε (x - y) := by
      funext y
      rw [one_mul, mollifierScaled_eq hε]
    rw [e, integral_sub_left_eq_self (mollifierScaled d ε) volume x, integral_mollifierScaled hε]
  rw [← h1, h]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  rw [setIntegral_const, smul_eq_mul, mul_one]

/-- FILL: the weights `r ↦ (-q'(r)) |𝔹(x, r)|` are integrable on `(0, ε)` (`integrableOn_neg_deriv_mul_setIntegral`
for the constant `1`). -/
theorem integrableOn_mixtureWeights {ε : ℝ} (x : EucSpace d) :
    IntegrableOn (fun r => (-deriv (mollifierProfile d ε) r) * volume.real (ball x r)) (Ioo 0 ε) :=
  (integrableOn_neg_deriv_mul_setIntegral (F := fun _ => (1 : ℝ)) (x := x)
    (integrableOn_const measure_ball_lt_top.ne)).congr_fun
    (fun r _ => by simp only [setIntegral_const, smul_eq_mul, mul_one]) measurableSet_Ioo

/-- FILL: the integrand `r ↦ (-q'(r)) |𝔹(x, r)| Avg_r F(x)` of the formula for `u_ε(x)` is integrable on `(0, ε)`. -/
theorem integrableOn_mixture {ε : ℝ} {F : EucSpace d → ℝ} {x : EucSpace d}
    (hF : IntegrableOn F (ball x ε)) :
    IntegrableOn (fun r => (-deriv (mollifierProfile d ε) r) *
      (volume.real (ball x r) * ⨍ y in ball x r, F y)) (Ioo 0 ε) :=
  (integrableOn_neg_deriv_mul_setIntegral hF).congr_fun
    (fun r _ => by simp only [setIntegral_ball_eq_measureReal_mul_average]) measurableSet_Ioo

/-- Solution lines 941-944: the formula for `u_ε(x)` (`mollify_eq_mixture`, lines 932-940) and the total mass one of its
nonnegative weights (`integral_mixtureWeights_eq_one`, lines 941-943) give `u_ε(x) ≤ a` when `Avg_r F(x) ≤ a` for all
`0 < r < ε` ("so `u_n ≤ u` on `Ω_{1/n}`", with `a = u(x)` in `mollify_le_self`): compare the two integrals. -/
theorem mollify_le {ε : ℝ} (hε : 0 < ε) {F : EucSpace d → ℝ} {x : EucSpace d}
    (hF : IntegrableOn F (ball x ε)) {a : ℝ} (h : ∀ r ∈ Ioo 0 ε, ⨍ y in ball x r, F y ≤ a) :
    mollify d ε F x ≤ a := by
  rw [mollify_eq_mixture hε hF]
  have hle : ∫ r in Ioo 0 ε, (-deriv (mollifierProfile d ε) r) *
        (volume.real (ball x r) * ⨍ y in ball x r, F y) ≤
      ∫ r in Ioo 0 ε, a * ((-deriv (mollifierProfile d ε) r) * volume.real (ball x r)) :=
    setIntegral_mono_on (integrableOn_mixture hF) ((integrableOn_mixtureWeights (ε := ε) x).const_mul a)
      measurableSet_Ioo fun r hr => by
        have hw := mul_nonneg (neg_deriv_mollifierProfile_nonneg (d := d) hε hr.1)
          (measureReal_nonneg (μ := volume) (s := ball x r))
        nlinarith [mul_nonneg hw (sub_nonneg.2 (h r hr))]
  rwa [integral_const_mul, integral_mixtureWeights_eq_one hε x, mul_one] at hle

/-- The same with the inequalities reversed (used for solution line 958, `Avg_{1/n} u(x) ≤ u_n(x)`): the formula for
`u_ε(x)` and the total mass one of its weights, compared. -/
theorem le_mollify {ε : ℝ} (hε : 0 < ε) {F : EucSpace d → ℝ} {x : EucSpace d}
    (hF : IntegrableOn F (ball x ε)) {b : ℝ} (h : ∀ r ∈ Ioo 0 ε, b ≤ ⨍ y in ball x r, F y) :
    b ≤ mollify d ε F x := by
  rw [mollify_eq_mixture hε hF]
  have hle : ∫ r in Ioo 0 ε, b * ((-deriv (mollifierProfile d ε) r) * volume.real (ball x r)) ≤
      ∫ r in Ioo 0 ε, (-deriv (mollifierProfile d ε) r) *
        (volume.real (ball x r) * ⨍ y in ball x r, F y) :=
    setIntegral_mono_on ((integrableOn_mixtureWeights (ε := ε) x).const_mul b) (integrableOn_mixture hF)
      measurableSet_Ioo fun r hr => by
        have hw := mul_nonneg (neg_deriv_mollifierProfile_nonneg (d := d) hε hr.1)
          (measureReal_nonneg (μ := volume) (s := ball x r))
        nlinarith [mul_nonneg hw (sub_nonneg.2 (h r hr))]
  rwa [integral_const_mul, integral_mixtureWeights_eq_one hε x, mul_one] at hle

/-- Solution line 928, "`u_n` is smooth on `Ω_{1/n}`": if `F ∈ L¹(𝔹̄(x₀, R'))` with `R' > ε`, then `u_ε` is `C^∞` at
`x₀`. Near `x₀` it is the convolution of `F 1_{𝔹(x₀, R')} ∈ L¹(ℝ^d)` with `φ_ε ∈ C_c^∞`, which is smooth by Mathlib's
`HasCompactSupport.contDiff_convolution_right` (as in the library's proof of `t.harmonicsmooth`). -/
theorem contDiffAt_mollify {ε : ℝ} (hε : 0 < ε) {F : EucSpace d → ℝ} {x₀ : EucSpace d} {R' : ℝ} (hR' : ε < R')
    (hint : IntegrableOn F (closedBall x₀ R')) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollify d ε F) x₀ := by
  have hint' : IntegrableOn F (ball x₀ R') := hint.mono_set ball_subset_closedBall
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (convolution ((ball x₀ R').indicator F) (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    (hasCompactSupport_mollifierScaled hε).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (hint'.integrable_indicator measurableSet_ball).locallyIntegrable (contDiff_mollifierScaled d ε)
  have hev : convolution ((ball x₀ R').indicator F) (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume
      =ᶠ[𝓝 x₀] mollify d ε F := by
    filter_upwards [ball_mem_nhds x₀ (sub_pos.2 hR')] with x hx
    rw [convolution_mul]
    refine mollify_congr hε fun y hy => ?_
    have hy' : y ∈ ball x₀ R' := by
      rw [mem_ball] at hx hy ⊢
      linarith [dist_triangle y x x₀]
    exact indicator_of_mem hy' F
  exact hsm.contDiffAt.congr_of_eventuallyEq hev.symm

/-- Solution lines 944-949, "By Fubini's theorem": for `G ∈ L¹(ℝ^d)`,
`∫_{𝔹(y, r)} u_ε = ∫ φ_ε(t) (∫_{𝔹(y - t, r)} G) dt`, and the integrand on the right is integrable. (Divided by
`|𝔹(y, r)|` this is the printed `Avg_r u_n(x) = ∫ η_n(y) Avg_r u(x - y) dy`.) -/
theorem setIntegral_mollify_eq {ε : ℝ} (hε : 0 < ε) {G : EucSpace d → ℝ} (hG : Integrable G) (y : EucSpace d)
    (r : ℝ) :
    Integrable (fun t => mollifierScaled d ε t * ∫ w in ball (y - t) r, G w) ∧
      ∫ z in ball y r, mollify d ε G z = ∫ t, mollifierScaled d ε t * ∫ w in ball (y - t) r, G w := by
  have hP := (Continuum.DistributionalSuper.integrable_mollifierScaled (d := d) hε).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (μ := (volume : Measure (EucSpace d))) hG
  have hP0 : Integrable (fun p : EucSpace d × EucSpace d => mollifierScaled d ε p.2 * G (p.1 - p.2))
      ((volume : Measure (EucSpace d)).prod (volume : Measure (EucSpace d))) := by
    simpa only [ContinuousLinearMap.mul_apply'] using hP
  have hm : (volume.restrict (ball y r)).prod (volume : Measure (EucSpace d)) =
      ((volume : Measure (EucSpace d)).prod (volume : Measure (EucSpace d))).restrict (ball y r ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hP' : Integrable (Function.uncurry fun (z t : EucSpace d) => mollifierScaled d ε t * G (z - t))
      ((volume.restrict (ball y r)).prod (volume : Measure (EucSpace d))) := by
    rw [hm]
    exact hP0.integrableOn
  have hinner : ∀ t : EucSpace d, ∫ z in ball y r, mollifierScaled d ε t * G (z - t) =
      mollifierScaled d ε t * ∫ w in ball (y - t) r, G w := fun t => by
    rw [integral_const_mul, Continuum.DistributionalSuper.integral_ball_sub]
  have hI := hP'.integral_prod_right
  refine ⟨?_, ?_⟩
  · have e : (fun t => mollifierScaled d ε t * ∫ w in ball (y - t) r, G w) =
        fun t => ∫ z in ball y r, mollifierScaled d ε t * G (z - t) := funext fun t => (hinner t).symm
    rw [e]
    exact hI
  · have e1 : ∫ z in ball y r, mollify d ε G z =
        ∫ z in ball y r, ∫ t, mollifierScaled d ε t * G (z - t) :=
      integral_congr_ae (Eventually.of_forall fun z => mollify_eq_integral_sub ε G z)
    rw [e1, integral_integral_swap hP']
    exact integral_congr_ae (Eventually.of_forall fun t => hinner t)

end LaplacianGrowth.Continuum.ExercisesAverages
