import LaplacianGrowth.Continuum.AllBalls
import LaplacianGrowth.Continuum.PoissonBall

/-!
# `t.harnack`: the Harnack inequality, by the Poisson kernel
(`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Theorem `t.harnack` (lines 850-888, the first proof, "using the Poisson kernel"): for `d ≥ 1`, `0 ≤ r < 1` and `h ≥ 0`
harmonic on `𝔹(0, 1) ⊂ ℝ^d`, `h(x) ≤ ((1 + r)/(1 - r))^d h(y)` for all `x, y ∈ 𝔹̄(0, r)`. The proof is the book's (text
863-887), in the book's order. Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* Line 864, "`z ↦ h(ρz)` is harmonic in `𝔹(0, 1)` and continuous on its closure": `isMVHarmonicOn_comp_smul` (FILL: harmonicity
  under `z ↦ ρz`, from `isHarmonicR_comp_affine`, since `h` is harmonic in the larger ball `𝔹(0, ρ⁻¹)` of the
  function `z ↦ h(ρz)`), and continuity of `h` in `𝔹(0, 1) ⊃ 𝔹̄(0, ρ)` (`t.harmonicsmooth`).
* Line 864, "it is the Poisson integral of its boundary values (Corollary `c.poisson-ball`)": `exists_dirichlet_ball` and
  `eq_of_dirichlet_ball` of `Continuum/PoissonBall.lean`; `eq_average_scaledKernel`.
* Lines 864-869, "scaling the surface measure we obtain `h(w) = ⨍_{∂𝔹(0, ρ)} ρ^{d-2} (ρ² - |w|²)/|w - v|^d h(v) dS(v)`":
  `eq_average_scaledKernel`, with `poissonKernel_inv_smul_eq` (`P(w/ρ, y) = ρ^{d-2}(ρ² - |w|²)/|w - ρy|^d`). The spherical
  average over `∂𝔹(0, ρ)` is written, as everywhere in the library (`sphereAvg`), on the unit sphere through `v = ρy`, so the
  scaling of the surface measure is the definition of `sphereAvg`. FILL: `ρ^{d-2}` is a power with an integer exponent
  (`ρ ^ ((d : ℤ) - 2)`), so that `d = 1` needs no special argument.
* Lines 870-877, "By the previous display, the inequalities `ρ - |w| ≤ |w - v| ≤ ρ + |w|` for `|v| = ρ`, and the fact that the
  spherical average of `h` equals `h(0)`": `norm_sub_smul_bounds` (the two inequalities), `l.allballsmeanvalue`
  (`AllBalls.sphereAvg_eq_of_isMVHarmonicOn`, `sphereAvg h 0 ρ = h(0)`), and `bounds_at_radius` (the two-sided bound; `h ≥ 0`
  is used to compare the integrands).
* Lines 878-885, "Letting `ρ ↑ 1` and taking the worst case over `|w| ≤ r` gives `eq:harnack-center-bounds`":
  `bounds_at_norm` (the limit `ρ ↑ 1`, `tendsto_kernel_lower`, `tendsto_kernel_upper`; FILL: the bound of `bounds_at_radius` holds
  for `ρ ∈ (|w|, 1)`, a neighbourhood of `1` in `𝓝[<] 1`) and `harnack_center_bounds` (FILL: the worst case over `|w| ≤ r`:
  `(1 - s²)/(1 + s)^d = (1 - s)/(1 + s)^{d-1}` is decreasing and `(1 - s²)/(1 - s)^d = (1 + s)/(1 - s)^{d-1}` is increasing in
  `s = |w|`).
* Lines 886-887, "Applying the upper bound to `x` and the lower bound to `y` proves the theorem": `harnack` (FILL: the algebra of
  the product `((1 + r)/(1 - r))^d`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.Harnack

open LaplacianGrowth.Continuum.PoissonBall LaplacianGrowth.Continuum.AllBalls

variable {d : ℕ}

/-! ### Averages over the sphere -/

/-- A continuous function on the sphere `∂𝔹(0, 1)` is integrable for the surface measure (compact sphere, finite measure). -/
theorem integrable_of_continuous_sphere {f : sphere (0 : EucSpace d) 1 → ℝ} (hf : Continuous f) :
    Integrable f (unitSphereMeasure d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A constant factor comes out of an average. -/
theorem average_const_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) (a : ℝ) (f : α → ℝ) :
    ⨍ x, a * f x ∂μ = a * ⨍ x, f x ∂μ := by
  simp only [average_eq, smul_eq_mul, integral_const_mul]
  ring

/-- The average is monotone (for integrable functions). -/
theorem average_mono_sphere {f g : sphere (0 : EucSpace d) 1 → ℝ} (hf : Integrable f (unitSphereMeasure d))
    (hg : Integrable g (unitSphereMeasure d)) (hfg : ∀ y, f y ≤ g y) :
    ⨍ y, f y ∂unitSphereMeasure d ≤ ⨍ y, g y ∂unitSphereMeasure d := by
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono hf hg hfg) (inv_nonneg.2 measureReal_nonneg)

/-! ### The Poisson integral at radius `ρ` -/

/-- FILL (line 864, "the function `z ↦ h(ρz)` is harmonic in `𝔹(0, 1)`"): if `h` is harmonic in `𝔹(0, 1)` and `0 < ρ < 1`, then
`z ↦ h(ρz)` is harmonic in `𝔹(0, 1)`. It is harmonic in the larger ball `𝔹(0, ρ⁻¹)` (`isHarmonicR_comp_affine` with
`x₀ = 0` and radius `ρ⁻¹`, in the `C²` characterization of line 375). -/
theorem isMVHarmonicOn_comp_smul (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn (ball (0 : EucSpace d) 1) h)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : IsMVHarmonicOn (ball (0 : EucSpace d) 1) (fun z => h (ρ • z)) := by
  have hH := (isMVHarmonicOn_iff_isHarmonicR hd isOpen_ball).1 hh
  have h1 := isHarmonicR_comp_affine (0 : EucSpace d) (inv_pos.2 hρ0) hH
  simp only [inv_inv, sub_zero] at h1
  have hsub : ball (0 : EucSpace d) 1 ⊆ ball 0 ρ⁻¹ := ball_subset_ball ((one_le_inv₀ hρ0).2 hρ1.le)
  exact (isMVHarmonicOn_iff_isHarmonicR hd isOpen_ball).2 ⟨h1.1.mono hsub, fun x hx => h1.2 x (hsub hx)⟩

/-- Lines 864-869, "scaling the surface measure": the Poisson kernel of the unit ball at `w/ρ`, against `y` on the unit sphere,
is the scaled kernel `ρ^{d-2}(ρ² - |w|²)/|w - ρy|^d` of `∂𝔹(0, ρ)` at `v = ρy` (`ρ^{d-2}` with an integer exponent). -/
theorem poissonKernel_inv_smul_eq {ρ : ℝ} (hρ : 0 < ρ) (w y : EucSpace d) :
    poissonKernel (ρ⁻¹ • w) y = ρ ^ ((d : ℤ) - 2) * (ρ ^ 2 - ‖w‖ ^ 2) / ‖w - ρ • y‖ ^ d := by
  have h1 : ρ⁻¹ • w - y = ρ⁻¹ • (w - ρ • y) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  unfold poissonKernel
  rw [h1, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
    mul_pow ρ⁻¹ ‖w - ρ • y‖ d, div_mul_eq_div_div]
  congr 1
  rw [zpow_sub₀ hρ.ne', zpow_natCast, zpow_ofNat, inv_pow]
  field_simp

/-- Lines 864-869 (`c.poisson-ball` and "scaling the surface measure"): for `|w| < ρ < 1`,
`h(w) = ⨍_{∂𝔹(0, ρ)} ρ^{d-2}(ρ² - |w|²)/|w - v|^d h(v) dS(v)`, written on the unit sphere through `v = ρy` (the definition of
`sphereAvg`). The function `z ↦ h(ρz)` is harmonic in `𝔹(0, 1)` and continuous on its closure, so it is the Poisson integral of
its boundary values (`exists_dirichlet_ball` and the uniqueness `eq_of_dirichlet_ball`), and `h(w) = h(ρ · w/ρ)`. -/
theorem eq_average_scaledKernel (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn (ball (0 : EucSpace d) 1) h)
    {w : EucSpace d} {ρ : ℝ} (hwρ : ‖w‖ < ρ) (hρ1 : ρ < 1) :
    h w = ⨍ y, ρ ^ ((d : ℤ) - 2) * (ρ ^ 2 - ‖w‖ ^ 2) / ‖w - ρ • (y : EucSpace d)‖ ^ d * h (ρ • (y : EucSpace d))
      ∂unitSphereMeasure d := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg w) hwρ
  set G : EucSpace d → ℝ := fun z => h (ρ • z) with hGdef
  have hGmv := isMVHarmonicOn_comp_smul hd hh hρ0 hρ1
  have hcontG : ContinuousOn G (closedBall (0 : EucSpace d) 1) := by
    refine (hh.contDiffOn hd).continuousOn.comp (continuous_const_smul ρ).continuousOn ?_
    intro z hz
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
    have := mem_closedBall_zero_iff.1 hz
    nlinarith
  obtain ⟨H, hHc, hHh, hHb, -, hHP⟩ :=
    exists_dirichlet_ball hd (0 : EucSpace d) one_pos (F := G) (hcontG.mono sphere_subset_closedBall)
  have hGH := eq_of_dirichlet_ball hd hHc hHh hcontG hGmv (fun y hy => (hHb y hy).symm)
  set z : EucSpace d := ρ⁻¹ • w with hzdef
  have hz : z ∈ ball (0 : EucSpace d) 1 := by
    rw [mem_ball_zero_iff, hzdef, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, inv_mul_lt_iff₀ hρ0, mul_one]
    exact hwρ
  have h1 : h w = G z := by
    simp only [hGdef, hzdef, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
  rw [h1, hGH z (ball_subset_closedBall hz), hHP rfl rfl z hz]
  refine average_congr (Filter.Eventually.of_forall fun y => ?_)
  show poissonKernel z (y : EucSpace d) * G y = _
  rw [hzdef, poissonKernel_inv_smul_eq hρ0]

/-- Line 870, "the inequalities `ρ - |w| ≤ |w - v| ≤ ρ + |w|` for `|v| = ρ`" (`v = ρy`, `|y| = 1`). -/
theorem norm_sub_smul_bounds {w y : EucSpace d} {ρ : ℝ} (hρ : 0 ≤ ρ) (hy : ‖y‖ = 1) :
    ρ - ‖w‖ ≤ ‖w - ρ • y‖ ∧ ‖w - ρ • y‖ ≤ ρ + ‖w‖ := by
  have hv : ‖ρ • y‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg hρ, hy, mul_one]
  constructor
  · have := norm_sub_norm_le (ρ • y) w
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le w (ρ • y)
    linarith

/-- Lines 870-877: for `|w| < ρ < 1` and `h ≥ 0` harmonic in `𝔹(0, 1)`,
`ρ^{d-2}(ρ² - |w|²)/(ρ + |w|)^d h(0) ≤ h(w) ≤ ρ^{d-2}(ρ² - |w|²)/(ρ - |w|)^d h(0)`. By `eq_average_scaledKernel`, the bounds on
`|w - v|`, `h ≥ 0`, and `⨍_{∂𝔹(0, ρ)} h = h(0)` (`l.allballsmeanvalue`). -/
theorem bounds_at_radius (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh0 : ∀ x ∈ ball (0 : EucSpace d) 1, 0 ≤ h x)
    (hh : IsMVHarmonicOn (ball (0 : EucSpace d) 1) h) {w : EucSpace d} {ρ : ℝ} (hwρ : ‖w‖ < ρ) (hρ1 : ρ < 1) :
    ρ ^ ((d : ℤ) - 2) * (ρ ^ 2 - ‖w‖ ^ 2) / (ρ + ‖w‖) ^ d * h 0 ≤ h w ∧
      h w ≤ ρ ^ ((d : ℤ) - 2) * (ρ ^ 2 - ‖w‖ ^ 2) / (ρ - ‖w‖) ^ d * h 0 := by
  have hs0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hρ0 : 0 < ρ := lt_of_le_of_lt hs0 hwρ
  have hρs : 0 < ρ - ‖w‖ := sub_pos.2 hwρ
  have hrep := eq_average_scaledKernel hd hh hwρ hρ1
  set c : ℝ := ρ ^ ((d : ℤ) - 2) * (ρ ^ 2 - ‖w‖ ^ 2) with hcdef
  have hc0 : 0 ≤ c := by
    refine mul_nonneg (zpow_nonneg hρ0.le _) ?_
    nlinarith
  have hD : ∀ y : sphere (0 : EucSpace d) 1,
      ρ - ‖w‖ ≤ ‖w - ρ • (y : EucSpace d)‖ ∧ ‖w - ρ • (y : EucSpace d)‖ ≤ ρ + ‖w‖ := fun y =>
    norm_sub_smul_bounds hρ0.le (mem_sphere_zero_iff_norm.1 y.2)
  have hDpos : ∀ y : sphere (0 : EucSpace d) 1, 0 < ‖w - ρ • (y : EucSpace d)‖ := fun y =>
    lt_of_lt_of_le hρs (hD y).1
  have hball : closedBall (0 : EucSpace d) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have hcont : ContinuousOn h (closedBall (0 : EucSpace d) ρ) :=
    (hh.contDiffOn hd).continuousOn.mono hball
  have hf : Continuous fun y : sphere (0 : EucSpace d) 1 => h (ρ • (y : EucSpace d)) := by
    have := continuous_comp_sphere hcont (r := ρ) (by rw [abs_of_pos hρ0])
    simpa only [zero_add] using this
  have hf0 : ∀ y : sphere (0 : EucSpace d) 1, 0 ≤ h (ρ • (y : EucSpace d)) := fun y => by
    refine hh0 _ ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le, mem_sphere_zero_iff_norm.1 y.2, mul_one]
    exact hρ1
  have hK : Continuous fun y : sphere (0 : EucSpace d) 1 => c / ‖w - ρ • (y : EucSpace d)‖ ^ d :=
    continuous_const.div (by fun_prop) fun y => (pow_pos (hDpos y) d).ne'
  have hmean : ⨍ y, h (ρ • (y : EucSpace d)) ∂unitSphereMeasure d = h 0 := by
    have := sphereAvg_eq_of_isMVHarmonicOn hd isOpen_ball hh hball hρ0 le_rfl
    simpa only [sphereAvg, zero_add] using this
  have hint1 : Integrable (fun y : sphere (0 : EucSpace d) 1 => c / ‖w - ρ • (y : EucSpace d)‖ ^ d * h (ρ • (y : EucSpace d)))
      (unitSphereMeasure d) := integrable_of_continuous_sphere (hK.mul hf)
  have hint2 : ∀ a : ℝ, Integrable (fun y : sphere (0 : EucSpace d) 1 => a * h (ρ • (y : EucSpace d)))
      (unitSphereMeasure d) := fun a => integrable_of_continuous_sphere (continuous_const.mul hf)
  constructor
  · calc c / (ρ + ‖w‖) ^ d * h 0
        = ⨍ y, c / (ρ + ‖w‖) ^ d * h (ρ • (y : EucSpace d)) ∂unitSphereMeasure d := by
          rw [average_const_mul, hmean]
      _ ≤ ⨍ y, c / ‖w - ρ • (y : EucSpace d)‖ ^ d * h (ρ • (y : EucSpace d)) ∂unitSphereMeasure d := by
          refine average_mono_sphere (hint2 _) hint1 fun y => ?_
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc0 (pow_pos (hDpos y) d)
            (pow_le_pow_left₀ (hDpos y).le (hD y).2 d)) (hf0 y)
      _ = h w := hrep.symm
  · calc h w
        = ⨍ y, c / ‖w - ρ • (y : EucSpace d)‖ ^ d * h (ρ • (y : EucSpace d)) ∂unitSphereMeasure d := hrep
      _ ≤ ⨍ y, c / (ρ - ‖w‖) ^ d * h (ρ • (y : EucSpace d)) ∂unitSphereMeasure d := by
          refine average_mono_sphere hint1 (hint2 _) fun y => ?_
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc0 (pow_pos hρs d)
            (pow_le_pow_left₀ hρs.le (hD y).1 d)) (hf0 y)
      _ = c / (ρ - ‖w‖) ^ d * h 0 := by
          rw [average_const_mul, hmean]

/-! ### Letting `ρ ↑ 1` -/

/-- Line 878, "Letting `ρ ↑ 1`", lower constant: `ρ^{d-2}(ρ² - s²)/(ρ + s)^d → (1 - s²)/(1 + s)^d`. -/
theorem tendsto_kernel_lower {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun ρ : ℝ => ρ ^ ((d : ℤ) - 2) * (ρ ^ 2 - s ^ 2) / (ρ + s) ^ d) (𝓝[<] 1)
      (𝓝 ((1 - s ^ 2) / (1 + s) ^ d)) := by
  have hne : ((1 : ℝ) + s) ^ d ≠ 0 := (pow_pos (by linarith) d).ne'
  have hc : ContinuousAt (fun ρ : ℝ => ρ ^ ((d : ℤ) - 2) * (ρ ^ 2 - s ^ 2) / (ρ + s) ^ d) 1 :=
    ((continuousAt_zpow₀ (1 : ℝ) _ (Or.inl one_ne_zero)).mul (by fun_prop)).div (by fun_prop) hne
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Line 878, "Letting `ρ ↑ 1`", upper constant: `ρ^{d-2}(ρ² - s²)/(ρ - s)^d → (1 - s²)/(1 - s)^d` for `s < 1`. -/
theorem tendsto_kernel_upper {s : ℝ} (hs1 : s < 1) :
    Tendsto (fun ρ : ℝ => ρ ^ ((d : ℤ) - 2) * (ρ ^ 2 - s ^ 2) / (ρ - s) ^ d) (𝓝[<] 1)
      (𝓝 ((1 - s ^ 2) / (1 - s) ^ d)) := by
  have hne : ((1 : ℝ) - s) ^ d ≠ 0 := (pow_pos (by linarith) d).ne'
  have hc : ContinuousAt (fun ρ : ℝ => ρ ^ ((d : ℤ) - 2) * (ρ ^ 2 - s ^ 2) / (ρ - s) ^ d) 1 :=
    ((continuousAt_zpow₀ (1 : ℝ) _ (Or.inl one_ne_zero)).mul (by fun_prop)).div (by fun_prop) hne
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Line 878, "Letting `ρ ↑ 1`": for `|w| < 1`,
`(1 - |w|²)/(1 + |w|)^d h(0) ≤ h(w) ≤ (1 - |w|²)/(1 - |w|)^d h(0)`. FILL: the bound of `bounds_at_radius` holds for all
`ρ ∈ (|w|, 1)`, a neighbourhood of `1` in `𝓝[<] 1`, so the limits apply. -/
theorem bounds_at_norm (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh0 : ∀ x ∈ ball (0 : EucSpace d) 1, 0 ≤ h x)
    (hh : IsMVHarmonicOn (ball (0 : EucSpace d) 1) h) {w : EucSpace d} (hw : ‖w‖ < 1) :
    (1 - ‖w‖ ^ 2) / (1 + ‖w‖) ^ d * h 0 ≤ h w ∧ h w ≤ (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ d * h 0 := by
  have hev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Ioo ‖w‖ 1 := Ioo_mem_nhdsLT hw
  constructor
  · refine le_of_tendsto ((tendsto_kernel_lower (norm_nonneg w)).mul_const (h 0)) ?_
    filter_upwards [hev] with ρ hρ
    exact (bounds_at_radius hd hh0 hh hρ.1 hρ.2).1
  · refine ge_of_tendsto ((tendsto_kernel_upper hw).mul_const (h 0)) ?_
    filter_upwards [hev] with ρ hρ
    exact (bounds_at_radius hd hh0 hh hρ.1 hρ.2).2

/-- FILL (lines 878-885, the worst case over `|w| ≤ r`, `eq:harnack-center-bounds` is the display 879-885): for `w ∈ 𝔹̄(0, r)`, `0 ≤ r < 1`,
`(1 - r)/(1 + r)^{d-1} h(0) ≤ h(w) ≤ (1 + r)/(1 - r)^{d-1} h(0)`. With `s = |w| ≤ r`,
`(1 - s²)/(1 + s)^d = (1 - s)/(1 + s)^{d-1} ≥ (1 - r)/(1 + r)^{d-1}` and
`(1 - s²)/(1 - s)^d = (1 + s)/(1 - s)^{d-1} ≤ (1 + r)/(1 - r)^{d-1}`. -/
theorem harnack_center_bounds (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh0 : ∀ x ∈ ball (0 : EucSpace d) 1, 0 ≤ h x)
    (hh : IsMVHarmonicOn (ball (0 : EucSpace d) 1) h) {r : ℝ} (hr1 : r < 1) {w : EucSpace d}
    (hw : w ∈ closedBall (0 : EucSpace d) r) :
    (1 - r) / (1 + r) ^ (d - 1) * h 0 ≤ h w ∧ h w ≤ (1 + r) / (1 - r) ^ (d - 1) * h 0 := by
  have hsr : ‖w‖ ≤ r := mem_closedBall_zero_iff.1 hw
  have hs0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hsr hr1
  have h00 : 0 ≤ h 0 := hh0 0 (mem_ball_self one_pos)
  obtain ⟨hlo, hup⟩ := bounds_at_norm hd hh0 hh hw1
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set s := ‖w‖ with hsdef
  have hr0 : 0 ≤ r := hs0.trans hsr
  have h1s : 0 < 1 - s := by linarith
  have h1r : 0 < 1 - r := by linarith
  have e1 : (1 - s ^ 2) / (1 + s) ^ (n + 1) = (1 - s) / (1 + s) ^ n := by
    have : (1 + s) ^ n ≠ 0 := (pow_pos (by linarith) n).ne'
    have h2 : (1 + s) ≠ 0 := by linarith
    rw [pow_succ]
    field_simp
    ring
  have e2 : (1 - s ^ 2) / (1 - s) ^ (n + 1) = (1 + s) / (1 - s) ^ n := by
    have : (1 - s) ^ n ≠ 0 := (pow_pos h1s n).ne'
    have h2 : (1 - s) ≠ 0 := h1s.ne'
    rw [pow_succ]
    field_simp
    ring
  rw [e1] at hlo
  rw [e2] at hup
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ h00) hlo
    exact div_le_div₀ (by linarith) (by linarith) (pow_pos (by linarith) n)
      (pow_le_pow_left₀ (by linarith) (by linarith) n)
  · refine le_trans hup (mul_le_mul_of_nonneg_right ?_ h00)
    exact div_le_div₀ (by linarith) (by linarith) (pow_pos h1r n)
      (pow_le_pow_left₀ h1r.le (by linarith) n)

/-- `t.harnack` (65beea4 lines 850-888, the proof using the Poisson kernel): for `d ≥ 1`, `0 ≤ r < 1` and `h` nonnegative and
harmonic in `𝔹(0, 1)`, `h(x) ≤ ((1 + r)/(1 - r))^d h(y)` for all `x, y ∈ 𝔹̄(0, r)`. The upper bound of `harnack_center_bounds`
at `x` and its lower bound at `y` (lines 886-887). FILL: `h(0) ≤ (1 + r)^{d-1}/(1 - r) h(y)` from the lower bound, and
`(1 + r)/(1 - r)^{d-1} · (1 + r)^{d-1}/(1 - r) = ((1 + r)/(1 - r))^d`. -/
theorem harnack (hd : 1 ≤ d) {r : ℝ} (hr1 : r < 1) {h : EucSpace d → ℝ}
    (hh0 : ∀ x ∈ ball (0 : EucSpace d) 1, 0 ≤ h x) (hh : IsMVHarmonicOn (ball (0 : EucSpace d) 1) h)
    {x y : EucSpace d} (hx : x ∈ closedBall (0 : EucSpace d) r) (hy : y ∈ closedBall (0 : EucSpace d) r) :
    h x ≤ ((1 + r) / (1 - r)) ^ d * h y := by
  have hr0 : 0 ≤ r := (norm_nonneg x).trans (mem_closedBall_zero_iff.1 hx)
  have h1r : 0 < 1 - r := by linarith
  have h00 : 0 ≤ h 0 := hh0 0 (mem_ball_self one_pos)
  have hxu := (harnack_center_bounds hd hh0 hh hr1 hx).2
  have hyl := (harnack_center_bounds hd hh0 hh hr1 hy).1
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hxu hyl
  have hp : 0 < (1 + r) ^ n := pow_pos (by linarith) n
  have hq : 0 < (1 - r) ^ n := pow_pos h1r n
  have h0y : h 0 ≤ (1 + r) ^ n / (1 - r) * h y := by
    have := mul_le_mul_of_nonneg_left hyl (div_nonneg hp.le h1r.le)
    have e : (1 + r) ^ n / (1 - r) * ((1 - r) / (1 + r) ^ n * h 0) = h 0 := by
      field_simp
    rwa [e] at this
  calc h x ≤ (1 + r) / (1 - r) ^ n * h 0 := hxu
    _ ≤ (1 + r) / (1 - r) ^ n * ((1 + r) ^ n / (1 - r) * h y) :=
        mul_le_mul_of_nonneg_left h0y (div_nonneg (by linarith) hq.le)
    _ = ((1 + r) / (1 - r)) ^ (n + 1) * h y := by
        rw [div_pow]
        field_simp
        ring

end LaplacianGrowth.Continuum.Harnack
