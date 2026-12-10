import LaplacianGrowth.Continuum.ExercisesPotentialsPoissonDeriv
import LaplacianGrowth.Continuum.Averages
import LaplacianGrowth.Continuum.EquivalentDefs
import LaplacianGrowth.Continuum.HarmonicSmooth

/-!
# The Poisson kernel is harmonic, from the Green kernel (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Exercise `x.poisson-kernel-no-derivative` (line 2714): for `d ≥ 2` and `y ∈ ∂𝔹(0, 1)`, `p(x) = P(x, y)` satisfies
`Δp = 0` in `B = 𝔹(0, 1)`, without computing a second derivative. The printed solution (`chapter-solutions.tex` lines
1275-1310) is followed step by step. Map of the Lean names to the solution:

* Lines 1276-1282, `h_r(x) = 𝒢(x - ry) - 𝒢(rx - y)` for `0 < r ≤ 1`: `poissonQuot d y r` is the difference quotient
  `h_r/(r - 1)` of line 1304 (`h_1 = 0`, line 1285).
* Lines 1283-1285, "The first term is harmonic in `x` away from `ry`, and for `r < 1` the second is harmonic in `x` on
  a neighborhood of `B̄`, since its only pole `y/r` lies outside `B̄`", and lines 1303-1304, "the difference quotient
  `h_r/(r - 1)` is harmonic": `isMVHarmonicOn_poissonQuot`, on `𝔹(0, r)` (`NewtonShell.isMVHarmonicOn_contGreen_sub`;
  `𝒢(rx - y) = 𝒢(r(x - y/r))` is a multiple of `𝒢(x - y/r)` plus a constant, `exists_contGreen_smul`).
* Lines 1285-1302, "since `∇𝒢(w) = -w/(d ω_d |w|^d)`, differentiating at `r = 1` gives, for `x ∈ B`,
  `∂h_r(x)/∂r |_{r=1} = -∇𝒢(x - y)·(x + y) = (|x|² - 1)/(d ω_d |x - y|^d) = -p(x)/(d ω_d)`": in
  `ExercisesPotentialsPoissonDeriv` (`hasGradientAt_contGreen`, `hasDerivAt_greenDiff`, `greenDiffDeriv_one`,
  `neg_inner_contGreenGrad_eq`, `hasDerivAt_greenDiff_one`).
* Lines 1304-1306, "by the formula for `h_r` these quotients converge locally uniformly to `-p/(d ω_d)` as `r ↑ 1`":
  `tendstoUniformlyOn_poissonQuot`. The limit is the derivative at `r = 1` of the previous item; the uniformity (FILL)
  is the mean value theorem in `r` (`h_1 = 0`, so `h_r(x)/(r - 1) = ∂_s h_s(x)` at some `s ∈ (r, 1)`) and the uniform
  continuity of the derivative formula `-∇𝒢(x - sy)·y - ∇𝒢(sx - y)·x` on a compact set of `(s, x)`
  (`continuousAt_greenDiffDeriv`).
* Lines 1306-1309, "Applying Lemma `l.limitsuperharmonic` along a sequence `r_n ↑ 1` to these quotients on
  `𝔹(0, r_n)` and to their negatives, it follows that `p` is harmonic in `B`, so `Δp = 0` in `B`":
  `isHarmonicR_poissonKernel` (`Averages.limit_superharmonic`, `r_n = 1 - 1/(n + 2)`, `poissonRadius`;
  `IsSuperharmonicAt.isMVHarmonicAt`, the remark of chapter line 162 that a function both superharmonic and
  subharmonic is harmonic; the bridge `isMVHarmonicOn_iff_isHarmonicR`).

FILL (steps the solution leaves to the reader): linear combinations of harmonic functions are harmonic
(`isMVHarmonicOn_lincomb`); the uniformity behind "converge locally uniformly" (`tendstoUniformlyOn_poissonQuot`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesPotentials

open LaplacianGrowth.ContGreenCalculus LaplacianGrowth.BallGreenContinuous LaplacianGrowth.Continuum.NewtonShell

variable {d : ℕ}

/-! ### FILL: harmonic functions by the mean value property -/

/-- A function harmonic at `x` is integrable on a ball about `x` and has the mean value property for the balls inside
it. -/
theorem exists_ball_of_isMVHarmonicAt {u : EucSpace d → ℝ} {x : EucSpace d} (h : IsMVHarmonicAt u x) :
    ∃ ε : ℝ, 0 < ε ∧ IntegrableOn u (ball x ε) ∧
      ∀ y : EucSpace d, ∀ ρ : ℝ, 0 < ρ → ball y ρ ⊆ ball x ε → u y = ⨍ z in ball y ρ, u z := by
  obtain ⟨U, hU, hint, hmv⟩ := h
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨ε, hε, hint.mono_set hsub, fun y ρ hρ hb => hmv y ρ hρ (hb.trans hsub)⟩

/-- FILL: a function equal on an open set `Ω` to `a u₁ + b u₂ + k`, with `u₁`, `u₂` harmonic on `Ω`, is harmonic on
`Ω`. -/
theorem isMVHarmonicOn_lincomb {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u₁ u₂ u : EucSpace d → ℝ}
    (h₁ : IsMVHarmonicOn Ω u₁) (h₂ : IsMVHarmonicOn Ω u₂) (a b k : ℝ)
    (heq : ∀ x ∈ Ω, u x = a * u₁ x + b * u₂ x + k) : IsMVHarmonicOn Ω u := by
  intro x hx
  obtain ⟨ε₁, hε₁, hint₁, hmv₁⟩ := exists_ball_of_isMVHarmonicAt (h₁ x hx)
  obtain ⟨ε₂, hε₂, hint₂, hmv₂⟩ := exists_ball_of_isMVHarmonicAt (h₂ x hx)
  obtain ⟨ε₃, hε₃, hsub₃⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hε : 0 < min ε₁ (min ε₂ ε₃) := lt_min hε₁ (lt_min hε₂ hε₃)
  have hb₁ : ball x (min ε₁ (min ε₂ ε₃)) ⊆ ball x ε₁ := ball_subset_ball (min_le_left _ _)
  have hb₂ : ball x (min ε₁ (min ε₂ ε₃)) ⊆ ball x ε₂ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hb₃ : ball x (min ε₁ (min ε₂ ε₃)) ⊆ Ω :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hsub₃
  refine ⟨ball x (min ε₁ (min ε₂ ε₃)), ball_mem_nhds x hε, ?_, ?_⟩
  · have hI : IntegrableOn (fun z => a * u₁ z + b * u₂ z + k) (ball x (min ε₁ (min ε₂ ε₃))) :=
      (((hint₁.mono_set hb₁).const_mul a).add ((hint₂.mono_set hb₂).const_mul b)).add
        (integrableOn_const measure_ball_lt_top.ne)
    exact hI.congr_fun (fun z hz => (heq z (hb₃ hz)).symm) measurableSet_ball
  · intro y ρ hρ hsub
    have hyΩ : y ∈ Ω := hb₃ (hsub (mem_ball_self hρ))
    have hi₁ : IntegrableOn u₁ (ball y ρ) := hint₁.mono_set (hsub.trans hb₁)
    have hi₂ : IntegrableOn u₂ (ball y ρ) := hint₂.mono_set (hsub.trans hb₂)
    have hi₁₂ : IntegrableOn (fun z => a * u₁ z + b * u₂ z) (ball y ρ) := (hi₁.const_mul a).add (hi₂.const_mul b)
    have hik : IntegrableOn (fun _ : EucSpace d => k) (ball y ρ) := integrableOn_const measure_ball_lt_top.ne
    have hpos : 0 < volume.real (ball y ρ) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume y hρ).ne' measure_ball_lt_top.ne
    have hI : ∫ z in ball y ρ, u z =
        a * (∫ z in ball y ρ, u₁ z) + b * (∫ z in ball y ρ, u₂ z) + volume.real (ball y ρ) * k := by
      rw [setIntegral_congr_fun measurableSet_ball (fun z hz => heq z (hb₃ (hsub hz))),
        integral_add hi₁₂ hik,
        integral_add (hi₁.const_mul a) (hi₂.const_mul b), integral_const_mul, integral_const_mul,
        setIntegral_const, smul_eq_mul]
    rw [heq y hyΩ, hmv₁ y ρ hρ (hsub.trans hb₁), hmv₂ y ρ hρ (hsub.trans hb₂)]
    simp only [setAverage_eq, smul_eq_mul]
    rw [hI, mul_add, mul_add, inv_mul_cancel_left₀ hpos.ne']
    ring

/-! ### The difference quotients `h_r/(r - 1)` are harmonic (solution lines 1276-1285, 1303-1304) -/

/-- `𝒢(r w)` is a multiple of `𝒢(w)` plus a constant (`eq:greenkernel`): `𝒢(w) - (1/2π) log r` for `d = 2` and
`r^{2-d} 𝒢(w)` for `d ≥ 3`. -/
theorem exists_contGreen_smul {r : ℝ} (hr : 0 < r) :
    ∃ α β : ℝ, ∀ w : EucSpace d, w ≠ 0 → contGreen d (r • w) = α * contGreen d w + β := by
  by_cases h : d = 2
  · refine ⟨1, -(1 / (2 * Real.pi)) * Real.log r, fun w hw => ?_⟩
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    unfold contGreen
    rw [if_pos h, if_pos h, norm_smul, Real.norm_of_nonneg hr.le, Real.log_mul hr.ne' hn]
    ring
  · refine ⟨r ^ (2 - (d : ℝ)), 0, fun w _ => ?_⟩
    unfold contGreen
    rw [if_neg h, if_neg h, norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg w)]
    ring

/-- The difference quotient `h_r(x)/(r - 1)`, `h_r(x) = 𝒢(x - ry) - 𝒢(rx - y)` (solution lines 1276-1282 and 1304;
`h_1 = 0`). -/
noncomputable def poissonQuot (d : ℕ) (y : EucSpace d) (r : ℝ) (x : EucSpace d) : ℝ :=
  (r - 1)⁻¹ * (contGreen d (x - r • y) - contGreen d (r • x - y))

/-- Solution lines 1283-1285 and 1303-1304: for `0 < r < 1` the difference quotient `h_r/(r - 1)` is harmonic on
`𝔹(0, r)`: the first term of `h_r` is harmonic away from `ry`, the second away from its only pole `y/r`. -/
theorem isMVHarmonicOn_poissonQuot (hd : 2 ≤ d) {y : EucSpace d} (hy : ‖y‖ = 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) : IsMVHarmonicOn (ball (0 : EucSpace d) r) (poissonQuot d y r) := by
  obtain ⟨α, β, hαβ⟩ := exists_contGreen_smul (d := d) hr0
  have hn1 : ‖r • y‖ = r := by rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hr0.le]
  have hn2 : ‖r⁻¹ • y‖ = r⁻¹ := by rw [norm_smul, hy, mul_one, Real.norm_of_nonneg (inv_pos.2 hr0).le]
  have hrinv : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
  have hs₁ : ∀ x ∈ ball (0 : EucSpace d) r, x ≠ r • y := by
    intro x hx hxe
    rw [mem_ball_zero_iff, hxe, hn1] at hx
    exact lt_irrefl _ hx
  have hs₂ : ∀ x ∈ ball (0 : EucSpace d) r, x ≠ r⁻¹ • y := by
    intro x hx hxe
    rw [mem_ball_zero_iff, hxe, hn2] at hx
    linarith
  have h₁ : IsMVHarmonicOn (ball (0 : EucSpace d) r) (fun x => contGreen d (r • y - x)) :=
    fun x hx => isMVHarmonicOn_contGreen_sub hd (r • y) x (hs₁ x hx)
  have h₂ : IsMVHarmonicOn (ball (0 : EucSpace d) r) (fun x => contGreen d (r⁻¹ • y - x)) :=
    fun x hx => isMVHarmonicOn_contGreen_sub hd (r⁻¹ • y) x (hs₂ x hx)
  refine isMVHarmonicOn_lincomb isOpen_ball h₁ h₂ (r - 1)⁻¹ (-((r - 1)⁻¹ * α)) (-((r - 1)⁻¹ * β))
    fun x hx => ?_
  have hw : x - r⁻¹ • y ≠ 0 := sub_ne_zero.2 (hs₂ x hx)
  have he : r • x - y = r • (x - r⁻¹ • y) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  have hg₁ : contGreen d (x - r • y) = contGreen d (r • y - x) := contGreen_congr_norm (norm_sub_rev _ _)
  have hg₂ : contGreen d (x - r⁻¹ • y) = contGreen d (r⁻¹ • y - x) := contGreen_congr_norm (norm_sub_rev _ _)
  unfold poissonQuot
  rw [he, hαβ _ hw, hg₁, hg₂]
  ring

/-! ### The quotients converge locally uniformly to `-p/(d ω_d)` (solution lines 1285-1306) -/

/-- The sequence `r_n = 1 - 1/(n + 2) ↑ 1` of solution line 1307. -/
noncomputable def poissonRadius (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

theorem poissonRadius_pos (n : ℕ) : 0 < poissonRadius n := by
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  unfold poissonRadius
  linarith

theorem poissonRadius_lt_one (n : ℕ) : poissonRadius n < 1 := by
  have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  unfold poissonRadius
  linarith

/-- `1 - r_n < η` for all large `n`. -/
theorem eventually_one_sub_poissonRadius_lt {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, 1 - poissonRadius n < η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / ((n : ℝ) + 2) < η := (one_div_lt hpos hη).2 (by linarith)
  unfold poissonRadius
  linarith

/-- Solution lines 1304-1306: "by the formula for `h_r` these quotients converge locally uniformly to `-p/(d ω_d)` as
`r ↑ 1`", along `r_n = 1 - 1/(n + 2)`, uniformly on every compact `K ⊂ B`. The limit is identified as the derivative
of `r ↦ h_r(x)` at `r = 1` (solution lines 1292-1302, `hasDerivAt_greenDiff_one`). FILL (the uniformity, left to the
reader): with `ρ = max_K |x|`, on the compact set `S = [(1 + ρ)/2, 1] × 𝔹̄(0, ρ)` both arguments of `𝒢` in `h_s(x)` are
nonzero and the derivative formula `∂_s h_s(x) = -∇𝒢(x - sy)·y - ∇𝒢(sx - y)·x` is continuous
(`continuousAt_greenDiffDeriv`), hence uniformly continuous; since `h_1 = 0`, the mean value theorem in `s` writes
`h_r(x)/(r - 1) = ∂_s h_s(x)` at some `s ∈ (r, 1)`. -/
theorem tendstoUniformlyOn_poissonQuot (hd : 2 ≤ d) {y : EucSpace d} (hy : ‖y‖ = 1) {K : Set (EucSpace d)}
    (hKsub : K ⊆ ball (0 : EucSpace d) 1) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n : ℕ => poissonQuot d y (poissonRadius n))
      (fun x => -(poissonKernel x y) / (d * unitBallVolume d)) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hρ1 : ‖x₀‖ < 1 := mem_ball_zero_iff.1 (hKsub hx₀)
  have hρK : ∀ x ∈ K, ‖x‖ ≤ ‖x₀‖ := fun x hx => isMaxOn_iff.1 hmax x hx
  have hρ0 : 0 ≤ ‖x₀‖ := norm_nonneg _
  -- on `S` both arguments of `𝒢` are nonzero
  have hne₁ : ∀ (s : ℝ) (x : EucSpace d), (1 + ‖x₀‖) / 2 ≤ s → ‖x‖ ≤ ‖x₀‖ → x - s • y ≠ 0 := by
    intro s x hs hx h
    have h1 : ‖x‖ = ‖s • y‖ := by rw [sub_eq_zero.1 h]
    rw [norm_smul, hy, mul_one, Real.norm_of_nonneg (by linarith)] at h1
    linarith
  have hne₂ : ∀ (s : ℝ) (x : EucSpace d), s ≤ 1 → 0 ≤ s → ‖x‖ ≤ ‖x₀‖ → s • x - y ≠ 0 := by
    intro s x hs1 hs0 hx h
    have h1 : ‖s • x‖ = ‖y‖ := by rw [sub_eq_zero.1 h]
    rw [norm_smul, hy, Real.norm_of_nonneg hs0] at h1
    have h2 : s * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg x) hs1
    linarith
  have hcont : ContinuousOn (fun q : ℝ × EucSpace d => greenDiffDeriv d y q.1 q.2)
      (Icc ((1 + ‖x₀‖) / 2) 1 ×ˢ closedBall 0 ‖x₀‖) := fun q hq =>
    (continuousAt_greenDiffDeriv y (hne₁ _ _ hq.1.1 (mem_closedBall_zero_iff.1 hq.2))
      (hne₂ _ _ hq.1.2 (by linarith [hq.1.1]) (mem_closedBall_zero_iff.1 hq.2))).continuousWithinAt
  have hUC := (isCompact_Icc.prod (isCompact_closedBall (0 : EucSpace d) ‖x₀‖)).uniformContinuousOn_of_continuous hcont
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hUCδ⟩ := Metric.uniformContinuousOn_iff.1 hUC ε hε
  have hη : 0 < min ((1 - ‖x₀‖) / 2) δ := lt_min (by linarith) hδ
  filter_upwards [eventually_one_sub_poissonRadius_lt hη] with n hn x hx
  have hr1 : poissonRadius n < 1 := poissonRadius_lt_one n
  have hη₁ := min_le_left ((1 - ‖x₀‖) / 2) δ
  have hη₂ := min_le_right ((1 - ‖x₀‖) / 2) δ
  have hxρ := hρK x hx
  have hderiv : ∀ s ∈ Icc (poissonRadius n) 1, HasDerivAt
      (fun s : ℝ => contGreen d (x - s • y) - contGreen d (s • x - y)) (greenDiffDeriv d y s x) s :=
    fun s hs => hasDerivAt_greenDiff hd y x (hne₁ s x (by linarith [hs.1]) hxρ)
      (hne₂ s x hs.2 (by linarith [hs.1]) hxρ)
  -- the mean value theorem in `s` on `[r_n, 1]`
  obtain ⟨σ, hσ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ => contGreen d (x - s • y) - contGreen d (s • x - y)) (fun s => greenDiffDeriv d y s x) hr1
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt) (fun s hs => hderiv s (Ioo_subset_Icc_self hs))
  -- `h_1 = 0`: the slope is the quotient `h_r/(r - 1)`
  have hq : greenDiffDeriv d y σ x = poissonQuot d y (poissonRadius n) x := by
    rw [hslope]
    simp only [one_smul, sub_self, zero_sub]
    unfold poissonQuot
    rw [neg_div, ← div_neg, neg_sub, div_eq_inv_mul]
  -- the limit is the derivative at `r = 1` (solution lines 1292-1302)
  have hD1 : greenDiffDeriv d y 1 x = -(poissonKernel x y) / (d * unitBallVolume d) :=
    (hderiv 1 ⟨hr1.le, le_rfl⟩).unique (hasDerivAt_greenDiff_one hd hy (by linarith))
  have hmem1 : ((1 : ℝ), x) ∈ Icc ((1 + ‖x₀‖) / 2) 1 ×ˢ closedBall 0 ‖x₀‖ :=
    ⟨⟨by linarith, le_rfl⟩, mem_closedBall_zero_iff.2 hxρ⟩
  have hmemσ : (σ, x) ∈ Icc ((1 + ‖x₀‖) / 2) 1 ×ˢ closedBall 0 ‖x₀‖ :=
    ⟨⟨by linarith [hσ.1], hσ.2.le⟩, mem_closedBall_zero_iff.2 hxρ⟩
  have hdist : dist ((1 : ℝ), x) (σ, x) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_pos (by linarith [hσ.2] : (0 : ℝ) < 1 - σ)]
    exact max_lt (by linarith [hσ.1]) hδ
  have h := hUCδ _ hmem1 _ hmemσ hdist
  dsimp only at h
  rwa [hD1, hq] at h


/-! ### The Poisson kernel is harmonic (solution lines 1306-1309) -/

/-- Exercise `x.poisson-kernel-no-derivative` (solution lines 1275-1310): for `d ≥ 2` and `|y| = 1`,
`p(x) = P(x, y)` is harmonic in `B = 𝔹(0, 1)`: "Applying Lemma `l.limitsuperharmonic` along a sequence `r_n ↑ 1` to
these quotients on `𝔹(0, r_n)` and to their negatives, it follows that `p` is harmonic in `B`, so `Δp = 0` in `B`"
(the last step is the bridge of line 375 between the mean value property and `Δp = 0`). -/
theorem isHarmonicR_poissonKernel (hd : 2 ≤ d) {y : EucSpace d} (hy : ‖y‖ = 1) :
    IsHarmonicR d (ball (0 : EucSpace d) 1) (fun x => poissonKernel x y) := by
  have hc : 0 < (d : ℝ) * unitBallVolume d :=
    mul_pos (Nat.cast_pos.2 (by omega)) (GreenContinuum.unitBallVolume_pos d)
  have hopen : ∀ n : ℕ, IsOpen (ball (0 : EucSpace d) (poissonRadius n)) := fun n => isOpen_ball
  have hmono : Monotone fun n : ℕ => ball (0 : EucSpace d) (poissonRadius n) := by
    intro n m hnm
    refine ball_subset_ball ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      linarith
    have := one_div_le_one_div_of_le hpos hle
    unfold poissonRadius
    linarith
  have hunion : (⋃ n : ℕ, ball (0 : EucSpace d) (poissonRadius n)) = ball (0 : EucSpace d) 1 := by
    ext x
    simp only [mem_iUnion, mem_ball_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans (poissonRadius_lt_one n)
    · intro hx
      obtain ⟨n, hn⟩ := (eventually_one_sub_poissonRadius_lt (sub_pos.2 hx)).exists
      exact ⟨n, by linarith⟩
  have hMV : ∀ n : ℕ, IsMVHarmonicOn (ball (0 : EucSpace d) (poissonRadius n)) (poissonQuot d y (poissonRadius n)) :=
    fun n => isMVHarmonicOn_poissonQuot hd hy (poissonRadius_pos n) (poissonRadius_lt_one n)
  have hMVneg : ∀ n : ℕ, IsMVHarmonicOn (ball (0 : EucSpace d) (poissonRadius n))
      (fun x => -poissonQuot d y (poissonRadius n) x) :=
    fun n => isMVHarmonicOn_lincomb isOpen_ball (hMV n) (hMV n) (-1) 0 0 fun x _ => by ring
  have hconv : ∀ K ⊆ ball (0 : EucSpace d) 1, IsCompact K →
      TendstoUniformlyOn (fun n : ℕ => poissonQuot d y (poissonRadius n))
        (fun x => -(poissonKernel x y) / (d * unitBallVolume d)) atTop K :=
    fun K hKsub hK => tendstoUniformlyOn_poissonQuot hd hy hKsub hK
  have hconvneg : ∀ K ⊆ ball (0 : EucSpace d) 1, IsCompact K →
      TendstoUniformlyOn (fun (n : ℕ) (x : EucSpace d) => -poissonQuot d y (poissonRadius n) x)
        (fun x => -(-(poissonKernel x y) / (d * unitBallVolume d))) atTop K := by
    intro K hKsub hK
    have h := hconv K hKsub hK
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with n hn x hx
    simpa only [dist_neg_neg] using hn x hx
  have H1 := (Averages.limit_superharmonic (by omega) hopen hmono hunion
    (fun n => ⟨(hMV n).isSuperharmonicOn, ((hMV n).contDiffOn (by omega)).continuousOn⟩) hconv).1
  have H2 := (Averages.limit_superharmonic (by omega) hopen hmono hunion
    (fun n => ⟨(hMVneg n).isSuperharmonicOn, ((hMVneg n).contDiffOn (by omega)).continuousOn⟩) hconvneg).1
  have hv : IsMVHarmonicOn (ball (0 : EucSpace d) 1) (fun x => -(poissonKernel x y) / (d * unitBallVolume d)) :=
    fun x hx => IsSuperharmonicAt.isMVHarmonicAt (H1.2 x hx) (H2.2 x hx)
  have hp : IsMVHarmonicOn (ball (0 : EucSpace d) 1) (fun x => poissonKernel x y) := by
    refine isMVHarmonicOn_lincomb isOpen_ball hv hv (-((d : ℝ) * unitBallVolume d)) 0 0 fun x _ => ?_
    have h1 : (d * unitBallVolume d) * (-(poissonKernel x y) / (d * unitBallVolume d)) = -(poissonKernel x y) := by
      rw [mul_comm, div_mul_cancel₀ _ hc.ne']
    show poissonKernel x y = -((d : ℝ) * unitBallVolume d) * (-(poissonKernel x y) / (d * unitBallVolume d)) +
      0 * (-(poissonKernel x y) / (d * unitBallVolume d)) + 0
    rw [neg_mul, h1]
    ring
  exact (isMVHarmonicOn_iff_isHarmonicR (by omega) isOpen_ball).1 hp

end LaplacianGrowth.Continuum.ExercisesPotentials
