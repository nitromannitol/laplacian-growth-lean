import LaplacianGrowth.Continuum.ExercisesBrownianDiskExit

/-!
# Exercise `x.halfdisk-exit`: leaving the disk through a half circle (`chapter-solutions.tex`, lines 1379-1384)

"The probabilities of leaving `𝔹(0, s)` through its right and left half-circles", computed "by the harmonic measure
`eq:disk-exit-law` of the disk" (lines 1381-1383).

* `rightHalf s`, `leftHalf s`: the closed half circles `{|z| = s, Re z ≥ 0}` and `{|z| = s, Re z ≤ 0}`. FILL (the reading
  of "leaving through the right half-circle" for the reflection argument): the walk leaves through the right half circle
  (`Re Z_{τ_s} > 0`) iff it hits `rightHalf s` strictly before `leftHalf s` (`pathHit_right_lt_iff`,
  `setOf_right_eq`); both events are comparisons of hitting times of closed sets.
* `measure_right`, `measure_left`: their probabilities by `eq:disk-exit-law` (`measure_exit_mem`):
  `(2π)⁻¹ ∫_{-π/2}^{π/2} pker s w θ dθ` and `(2π)⁻¹ ∫_{-π/2}^{π/2} pker s w (θ + π) dθ`.
* `pker_real`, `pker_real_add_pi`: for a real starting point `x`, `a = x/s`, the kernels are `(1-a²)/(1 ∓ 2a cos θ + a²)`.
-/

open MeasureTheory Filter Topology Set Metric Complex Real
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.ExercisesBrownian

open LaplacianGrowth.Continuum

/-- The closed right half circle `{|z| = s, Re z ≥ 0}`. -/
def rightHalf (s : ℝ) : Set ℂ := sphere 0 s ∩ {z | 0 ≤ z.re}

/-- The closed left half circle `{|z| = s, Re z ≤ 0}`. -/
def leftHalf (s : ℝ) : Set ℂ := sphere 0 s ∩ {z | z.re ≤ 0}

theorem isClosed_rightHalf (s : ℝ) : IsClosed (rightHalf s) :=
  isClosed_sphere.inter (isClosed_le continuous_const Complex.continuous_re)

theorem isClosed_leftHalf (s : ℝ) : IsClosed (leftHalf s) :=
  isClosed_sphere.inter (isClosed_le Complex.continuous_re continuous_const)

section Path

variable {w : ℝ≥0 → ℂ} {s : ℝ}

/-- FILL: a continuous path that reaches the circle hits the right half circle strictly before the left one iff its
first point on the circle has positive real part. -/
theorem pathHit_right_lt_iff (hw : Continuous w) (h : Brownian.pathHit (sphere 0 s) w < ⊤) :
    Brownian.pathHit (rightHalf s) w < Brownian.pathHit (leftHalf s) w ↔
      0 < (w (Brownian.pathHit (sphere 0 s) w).toNNReal).re := by
  set τ := Brownian.pathHit (sphere 0 s) w with hτ
  have hmem := Brownian.pathHit_mem isClosed_sphere hw h
  have hcoe : ((τ.toNNReal : ℝ≥0) : ℝ≥0∞) = τ := ENNReal.coe_toNNReal h.ne
  have hR := Brownian.pathHit_anti (inter_subset_left : rightHalf s ⊆ sphere 0 s) w
  have hL := Brownian.pathHit_anti (inter_subset_left : leftHalf s ⊆ sphere 0 s) w
  constructor
  · intro hlt
    by_contra hre
    push Not at hre
    have h1 := Brownian.pathHit_le_of_mem (isClosed_leftHalf s) hw
      (show w τ.toNNReal ∈ leftHalf s from ⟨hmem, hre⟩)
    rw [hcoe] at h1
    exact lt_irrefl _ (lt_of_lt_of_le hlt (h1.trans hR))
  · intro hre
    have h1 := Brownian.pathHit_le_of_mem (isClosed_rightHalf s) hw
      (show w τ.toNNReal ∈ rightHalf s from ⟨hmem, hre.le⟩)
    rw [hcoe] at h1
    refine lt_of_le_of_lt h1 (lt_of_le_of_ne hL fun heq => ?_)
    have hLt : Brownian.pathHit (leftHalf s) w < ⊤ := heq ▸ h
    have h2 := Brownian.pathHit_mem (isClosed_leftHalf s) hw hLt
    rw [← heq] at h2
    exact absurd h2.2 (not_le.2 hre)

/-- FILL: the same for the left half circle and negative real part. -/
theorem pathHit_left_lt_iff (hw : Continuous w) (h : Brownian.pathHit (sphere 0 s) w < ⊤) :
    Brownian.pathHit (leftHalf s) w < Brownian.pathHit (rightHalf s) w ↔
      (w (Brownian.pathHit (sphere 0 s) w).toNNReal).re < 0 := by
  set τ := Brownian.pathHit (sphere 0 s) w with hτ
  have hmem := Brownian.pathHit_mem isClosed_sphere hw h
  have hcoe : ((τ.toNNReal : ℝ≥0) : ℝ≥0∞) = τ := ENNReal.coe_toNNReal h.ne
  have hR := Brownian.pathHit_anti (inter_subset_left : rightHalf s ⊆ sphere 0 s) w
  have hL := Brownian.pathHit_anti (inter_subset_left : leftHalf s ⊆ sphere 0 s) w
  constructor
  · intro hlt
    by_contra hre
    push Not at hre
    have h1 := Brownian.pathHit_le_of_mem (isClosed_rightHalf s) hw
      (show w τ.toNNReal ∈ rightHalf s from ⟨hmem, hre⟩)
    rw [hcoe] at h1
    exact lt_irrefl _ (lt_of_lt_of_le hlt (h1.trans hL))
  · intro hre
    have h1 := Brownian.pathHit_le_of_mem (isClosed_leftHalf s) hw
      (show w τ.toNNReal ∈ leftHalf s from ⟨hmem, hre.le⟩)
    rw [hcoe] at h1
    refine lt_of_le_of_lt h1 (lt_of_le_of_ne hR fun heq => ?_)
    have hRt : Brownian.pathHit (rightHalf s) w < ⊤ := heq ▸ h
    have h2 := Brownian.pathHit_mem (isClosed_rightHalf s) hw hRt
    rw [← heq] at h2
    exact absurd h2.2 (not_le.2 hre)

end Path

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℂ} {s : ℝ}

omit [MeasurableSpace Ω] in
theorem setOf_right_eq (hc : ∀ ω, Continuous fun t => Z t ω) :
    {ω | hittingAfter Z (rightHalf s) 0 ω < hittingAfter Z (leftHalf s) 0 ω} =
      {ω | hittingAfter Z (sphere 0 s) 0 ω < ⊤} ∩ exitPoint Z s ⁻¹' {z | 0 < z.re} := by
  ext ω
  simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, exitPoint]
  rw [Brownian.hittingAfter_eq_pathHit hc (isClosed_rightHalf s), Brownian.hittingAfter_eq_pathHit hc (isClosed_leftHalf s),
    Brownian.hittingAfter_eq_pathHit hc isClosed_sphere]
  constructor
  · intro h
    have htop : Brownian.pathHit (sphere 0 s) (fun t => Z t ω) < ⊤ :=
      lt_of_le_of_lt (Brownian.pathHit_anti (inter_subset_left : rightHalf s ⊆ sphere 0 s) _)
        (lt_of_lt_of_le h le_top)
    exact ⟨htop, (pathHit_right_lt_iff (hc ω) htop).1 h⟩
  · rintro ⟨htop, hre⟩
    exact (pathHit_right_lt_iff (hc ω) htop).2 hre

omit [MeasurableSpace Ω] in
theorem setOf_left_eq (hc : ∀ ω, Continuous fun t => Z t ω) :
    {ω | hittingAfter Z (leftHalf s) 0 ω < hittingAfter Z (rightHalf s) 0 ω} =
      {ω | hittingAfter Z (sphere 0 s) 0 ω < ⊤} ∩ exitPoint Z s ⁻¹' {z | z.re < 0} := by
  ext ω
  simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, exitPoint]
  rw [Brownian.hittingAfter_eq_pathHit hc (isClosed_rightHalf s), Brownian.hittingAfter_eq_pathHit hc (isClosed_leftHalf s),
    Brownian.hittingAfter_eq_pathHit hc isClosed_sphere]
  constructor
  · intro h
    have htop : Brownian.pathHit (sphere 0 s) (fun t => Z t ω) < ⊤ :=
      lt_of_le_of_lt (Brownian.pathHit_anti (inter_subset_left : leftHalf s ⊆ sphere 0 s) _)
        (lt_of_lt_of_le h le_top)
    exact ⟨htop, (pathHit_left_lt_iff (hc ω) htop).1 h⟩
  · rintro ⟨htop, hre⟩
    exact (pathHit_left_lt_iff (hc ω) htop).2 hre

theorem re_circle (s θ : ℝ) : ((s : ℂ) * exp ((θ : ℂ) * I)).re = s * Real.cos θ := by
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Lines 1381-1383, the right half circle, by `eq:disk-exit-law`. -/
theorem measure_right {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℂ} (hs : 0 < s) (hw : ‖w‖ < s) (hZ : IsPlanarBrownian P Z w) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) :
    P {ω | hittingAfter Z (rightHalf s) 0 ω < hittingAfter Z (leftHalf s) 0 ω} =
      ENNReal.ofReal ((2 * π)⁻¹ * ∫ θ in -(π / 2)..π / 2, pker s w θ) := by
  have hset : Ioc (-(π / 2)) (3 * π / 2) ∩ (fun θ : ℝ => (s : ℂ) * exp ((θ : ℂ) * I)) ⁻¹' {z | 0 < z.re} =
      Ioo (-(π / 2)) (π / 2) := by
    ext θ
    simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_setOf_eq, mem_Ioo, re_circle]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, not_le.1 fun h => ?_⟩
      have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
      nlinarith
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by linarith [pi_pos]⟩, mul_pos hs (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩)⟩
  rw [setOf_right_eq hc, measure_exit_mem hs hw hZ hm hc (isOpen_lt continuous_const Complex.continuous_re).measurableSet,
    hset, intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]

/-- Lines 1381-1383, the left half circle, by `eq:disk-exit-law` (and the substitution `θ ↦ θ + π`). -/
theorem measure_left {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℂ} (hs : 0 < s) (hw : ‖w‖ < s) (hZ : IsPlanarBrownian P Z w) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) :
    P {ω | hittingAfter Z (leftHalf s) 0 ω < hittingAfter Z (rightHalf s) 0 ω} =
      ENNReal.ofReal ((2 * π)⁻¹ * ∫ θ in -(π / 2)..π / 2, pker s w (θ + π)) := by
  have hset : Ioc (-(π / 2)) (3 * π / 2) ∩ (fun θ : ℝ => (s : ℂ) * exp ((θ : ℂ) * I)) ⁻¹' {z | z.re < 0} =
      Ioo (π / 2) (3 * π / 2) := by
    ext θ
    simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_setOf_eq, mem_Ioo, re_circle]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hc0 : Real.cos θ < 0 := by
        by_contra h
        push Not at h
        nlinarith
      refine ⟨not_le.1 fun h => ?_, lt_of_le_of_ne h2 fun h => ?_⟩
      · have := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩
        linarith
      · rw [h, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero] at hc0
        exact lt_irrefl _ hc0
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by linarith [pi_pos], h2.le⟩, ?_⟩
      have := Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
      nlinarith
  rw [setOf_left_eq hc, measure_exit_mem hs hw hZ hm hc (isOpen_lt Complex.continuous_re continuous_const).measurableSet,
    hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_comp_add_right (fun θ => pker s w θ) π]
  congr 3 <;> ring

end Process

/-- The Poisson kernel seen from a real point `x`, with `a = x/s`: `(1 - a²)/(1 - 2a cos θ + a²)`. -/
theorem pker_real {s : ℝ} (hs : 0 < s) (x θ : ℝ) :
    pker s x θ = (1 - (x / s) ^ 2) / (1 - 2 * (x / s) * Real.cos θ + (x / s) ^ 2) := by
  have hden : ‖(s : ℂ) * exp ((θ : ℂ) * I) - (x : ℂ)‖ ^ 2 = s ^ 2 - 2 * s * x * Real.cos θ + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, re_circle, Complex.ofReal_re, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, sub_zero]
    linear_combination s ^ 2 * Real.sin_sq_add_cos_sq θ
  unfold pker
  rw [hden, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp

/-- The Poisson kernel at `θ + π` seen from a real point: `(1 - a²)/(1 + 2a cos θ + a²)`. -/
theorem pker_real_add_pi {s : ℝ} (hs : 0 < s) (x θ : ℝ) :
    pker s x (θ + π) = (1 - (x / s) ^ 2) / (1 + 2 * (x / s) * Real.cos θ + (x / s) ^ 2) := by
  rw [pker_real hs, Real.cos_add_pi]
  ring_nf

end LaplacianGrowth.Continuum.ExercisesBrownian
