import LaplacianGrowth.Continuum.ExercisesBrownianHalfdiskReflect

/-!
# Exercise `x.halfdisk-exit`: the probability (`chapter-solutions.tex`, lines 1379-1399, book pin `65beea4`)

* `measure_axis_right_eq`: the reflection after the first visit to the axis, `P(T ∩ RL) = P(T ∩ LR)`, by the strong
  Markov property at `τ_{iℝ}` (`Brownian.measure_inter_restart_hittingAfter`; the event `T = {τ_{iℝ} < τ_s}` is in the
  past at `τ_{iℝ}`) and `brownianLaw_right_eq_left`;
* `measure_circle_eq`: `P(C) = P(RL) - P(LR)` ("the required probability is the difference", line 1381);
* `halfdisk_prob`: `P(C) = (4/π) arctan(x/s)` (lines 1383-1397).
-/

open MeasureTheory Filter Topology Set Metric Complex Real
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.ExercisesBrownian

open LaplacianGrowth.Continuum

/-- After the first visit to the axis, before the circle: comparing hitting times of closed subsets of the circle is
comparing those of the path restarted at the axis. -/
theorem pathHit_lt_iff_shift {v : ℝ≥0 → ℂ} {s : ℝ} {F G : Set ℂ} (hF : IsClosed F) (hG : IsClosed G)
    (hFs : F ⊆ sphere 0 s) (hGs : G ⊆ sphere 0 s) (hv : Continuous v)
    (hT : Brownian.pathHit imAxis v < Brownian.pathHit (sphere 0 s) v) :
    Brownian.pathHit F v < Brownian.pathHit G v ↔
      Brownian.pathHit F (fun t => v ((Brownian.pathHit imAxis v).toNNReal + t)) <
        Brownian.pathHit G (fun t => v ((Brownian.pathHit imAxis v).toNNReal + t)) := by
  have htop : Brownian.pathHit imAxis v < ⊤ := lt_of_lt_of_le hT le_top
  have hcoe : (((Brownian.pathHit imAxis v).toNNReal : ℝ≥0) : ℝ≥0∞) = Brownian.pathHit imAxis v :=
    ENNReal.coe_toNNReal htop.ne
  have hle : ∀ H : Set ℂ, H ⊆ sphere 0 s →
      (((Brownian.pathHit imAxis v).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ Brownian.pathHit H v := fun H hH => by
    rw [hcoe]
    exact hT.le.trans (Brownian.pathHit_anti hH v)
  rw [Brownian.pathHit_eq_add_pathHit_shift hF hv (hle F hFs), Brownian.pathHit_eq_add_pathHit_shift hG hv (hle G hGs),
    ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {w : ℂ} {s : ℝ}

/-- The event `T = {τ_{iℝ} < τ_s}` is in the past at `τ_{iℝ}`. -/
theorem measurableSet_axis_lt (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    MeasurableSet[(Brownian.isStoppingTime_hittingAfter (fun t => (hm t).stronglyMeasurable) hc
      isClosed_imAxis).measurableSpace]
      {ω | hittingAfter Z imAxis 0 ω < hittingAfter Z (sphere 0 s) 0 ω} := by
  have h := (IsStoppingTime.measurableSet_stopping_time_le
    (Brownian.isStoppingTime_hittingAfter (fun t => (hm t).stronglyMeasurable) hc (isClosed_sphere (x := (0 : ℂ))
      (ε := s)))
    (Brownian.isStoppingTime_hittingAfter (fun t => (hm t).stronglyMeasurable) hc isClosed_imAxis)).compl
  convert h using 1
  ext ω
  simp [not_le]

/-- The reflection after the first visit to the imaginary axis (lines 1379-1381). -/
theorem measure_axis_right_eq (hZ : IsPlanarBrownian P Z w) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) :
    P ({ω | hittingAfter Z imAxis 0 ω < hittingAfter Z (sphere 0 s) 0 ω} ∩
        {ω | hittingAfter Z (rightHalf s) 0 ω < hittingAfter Z (leftHalf s) 0 ω}) =
      P ({ω | hittingAfter Z imAxis 0 ω < hittingAfter Z (sphere 0 s) 0 ω} ∩
        {ω | hittingAfter Z (leftHalf s) 0 ω < hittingAfter Z (rightHalf s) 0 ω}) := by
  set T := {ω | hittingAfter Z imAxis 0 ω < hittingAfter Z (sphere 0 s) 0 ω} with hT
  have hA := measurableSet_axis_lt (s := s) hm hc
  have hfin : MeasurableSet {ω | hittingAfter Z imAxis 0 ω < ⊤} :=
    Brownian.measurableSet_hittingAfter_lt_top hm hc isClosed_imAxis
  have hS : MeasurableSet (T ∩ {ω | hittingAfter Z imAxis 0 ω < ⊤}) :=
    (IsStoppingTime.measurableSpace_le _ _ hA).inter hfin
  -- the events through the restarted path
  have hset : ∀ (F G : Set ℂ), IsClosed F → IsClosed G → F ⊆ sphere 0 s → G ⊆ sphere 0 s →
      T ∩ {ω | hittingAfter Z F 0 ω < hittingAfter Z G 0 ω} =
        T ∩ {ω | hittingAfter Z imAxis 0 ω < ⊤} ∩
          {ω | (fun t => Z (ENNReal.toNNReal (hittingAfter Z imAxis 0 ω) + t) ω) ∈
            {v | Brownian.pathHit F v < Brownian.pathHit G v}} := by
    intro F G hF hG hFs hGs
    ext ω
    simp only [hT, mem_inter_iff, mem_setOf_eq]
    rw [Brownian.hittingAfter_eq_pathHit hc isClosed_imAxis, Brownian.hittingAfter_eq_pathHit hc isClosed_sphere,
      Brownian.hittingAfter_eq_pathHit hc hF, Brownian.hittingAfter_eq_pathHit hc hG]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, lt_of_lt_of_le h1 le_top⟩, (pathHit_lt_iff_shift hF hG hFs hGs (hc ω) h1).1 h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, (pathHit_lt_iff_shift hF hG hFs hGs (hc ω) h1).2 h2⟩
  rw [hset _ _ (isClosed_rightHalf s) (isClosed_leftHalf s) inter_subset_left inter_subset_left,
    hset _ _ (isClosed_leftHalf s) (isClosed_rightHalf s) inter_subset_left inter_subset_left,
    Brownian.measure_inter_restart_hittingAfter hZ hm hc isClosed_imAxis hA
      (Brownian.measurableSet_pathHit_lt (rightHalf s) (leftHalf s)),
    Brownian.measure_inter_restart_hittingAfter hZ hm hc isClosed_imAxis hA
      (Brownian.measurableSet_pathHit_lt (leftHalf s) (rightHalf s))]
  refine setLIntegral_congr_fun hS fun ω hω => ?_
  have htop : Brownian.pathHit imAxis (fun t => Z t ω) < ⊤ := by
    rw [← Brownian.hittingAfter_eq_pathHit hc isClosed_imAxis]
    exact hω.2
  have hy := Brownian.pathHit_mem isClosed_imAxis (hc ω) htop
  rw [← Brownian.hittingAfter_eq_pathHit hc isClosed_imAxis] at hy
  exact brownianLaw_right_eq_left hy s

/-- "The required probability is the difference between the probabilities of leaving `𝔹(0, s)` through its right and
left half-circles" (lines 1379-1382), for a start in the right half plane. -/
theorem measure_circle_eq [IsProbabilityMeasure P] (hZ : IsPlanarBrownian P Z w) (hw : 0 < w.re)
    (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    (P {ω | hittingAfter Z (sphere 0 s) 0 ω < hittingAfter Z imAxis 0 ω}).toReal =
      (P {ω | hittingAfter Z (rightHalf s) 0 ω < hittingAfter Z (leftHalf s) 0 ω}).toReal -
        (P {ω | hittingAfter Z (leftHalf s) 0 ω < hittingAfter Z (rightHalf s) 0 ω}).toReal := by
  set C := {ω | hittingAfter Z (sphere 0 s) 0 ω < hittingAfter Z imAxis 0 ω}
  set T := {ω | hittingAfter Z imAxis 0 ω < hittingAfter Z (sphere 0 s) 0 ω}
  set RL := {ω | hittingAfter Z (rightHalf s) 0 ω < hittingAfter Z (leftHalf s) 0 ω}
  set LR := {ω | hittingAfter Z (leftHalf s) 0 ω < hittingAfter Z (rightHalf s) 0 ω}
  have hTm : MeasurableSet T := IsStoppingTime.measurableSpace_le _ _ (measurableSet_axis_lt hm hc)
  have hRLm : MeasurableSet RL := by
    rw [show RL = _ from setOf_right_eq hc]
    exact (Brownian.measurableSet_hittingAfter_lt_top hm hc isClosed_sphere).inter
      (measurable_exitPoint hm hc s (isOpen_lt continuous_const Complex.continuous_re).measurableSet)
  have hrw : ∀ ω, (hittingAfter Z imAxis 0 ω = Brownian.pathHit imAxis fun t => Z t ω) ∧
      (hittingAfter Z (sphere 0 s) 0 ω = Brownian.pathHit (sphere 0 s) fun t => Z t ω) ∧
      (hittingAfter Z (rightHalf s) 0 ω = Brownian.pathHit (rightHalf s) fun t => Z t ω) ∧
      (hittingAfter Z (leftHalf s) 0 ω = Brownian.pathHit (leftHalf s) fun t => Z t ω) := fun ω =>
    ⟨Brownian.hittingAfter_eq_pathHit hc isClosed_imAxis ω, Brownian.hittingAfter_eq_pathHit hc isClosed_sphere ω,
      Brownian.hittingAfter_eq_pathHit hc (isClosed_rightHalf s) ω,
      Brownian.hittingAfter_eq_pathHit hc (isClosed_leftHalf s) ω⟩
  have hRL : RL =ᵐ[P] (C ∪ T ∩ RL : Set Ω) := by
    filter_upwards [hZ.ae_eval_zero] with ω h0
    have h0' : 0 < (Z 0 ω).re := by rw [h0]; exact hw
    obtain ⟨e1, e2, e3, e4⟩ := hrw ω
    show (ω ∈ RL) = (ω ∈ C ∪ T ∩ RL)
    simp only [C, T, RL, mem_union, mem_inter_iff, mem_setOf_eq, eq_iff_iff, e1, e2, e3, e4]
    constructor
    · intro h
      by_cases hC : Brownian.pathHit (sphere 0 s) (fun t => Z t ω) < Brownian.pathHit imAxis fun t => Z t ω
      · exact Or.inl hC
      · exact Or.inr ⟨axis_lt_of_right (hc ω) h hC, h⟩
    · rintro (h | ⟨-, h⟩)
      · exact right_of_lt_axis (hc ω) h0' h
      · exact h
  have hLR : LR =ᵐ[P] (T ∩ LR : Set Ω) := by
    filter_upwards [hZ.ae_eval_zero] with ω h0
    have h0' : 0 < (Z 0 ω).re := by rw [h0]; exact hw
    obtain ⟨e1, e2, e3, e4⟩ := hrw ω
    show (ω ∈ LR) = (ω ∈ T ∩ LR)
    simp only [T, LR, mem_inter_iff, mem_setOf_eq, eq_iff_iff, e1, e2, e3, e4]
    exact ⟨fun h => ⟨axis_lt_of_left (hc ω) h0' h, h⟩, fun h => h.2⟩
  have hdisj : Disjoint C (T ∩ RL) := by
    rw [Set.disjoint_left]
    rintro ω h1 ⟨h2, -⟩
    simp only [C, T, mem_setOf_eq] at h1 h2
    exact lt_asymm h1 h2
  have h1 : P RL = P C + P (T ∩ RL) := by
    rw [measure_congr hRL, measure_union hdisj (hTm.inter hRLm)]
  have h2 : P LR = P (T ∩ RL) := by
    rw [measure_congr hLR]
    exact (measure_axis_right_eq hZ hm hc).symm
  rw [h1, h2, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

/-- Exercise `x.halfdisk-exit`, the identity (lines 1379-1397): from `x ∈ (0, s)`, the probability of reaching the
circle `|z| = s` before the imaginary axis is `(4/π) arctan(x/s)`. -/
theorem halfdisk_prob [IsProbabilityMeasure P] {x : ℝ} (hx : 0 < x) (hxs : x < s) (hZ : IsPlanarBrownian P Z x)
    (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    (P {ω | hittingAfter Z (sphere 0 s) 0 ω < hittingAfter Z imAxis 0 ω}).toReal = 4 / π * Real.arctan (x / s) := by
  have hs : 0 < s := hx.trans hxs
  have hxn : ‖(x : ℂ)‖ < s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; exact hxs
  set a := x / s with ha_def
  have ha : 0 < a := div_pos hx hs
  have ha1 : a < 1 := (div_lt_one hs).2 hxs
  have hint : ∀ c : ℝ, (c = -1 ∨ c = 1) → IntervalIntegrable (fun θ => (1 - a ^ 2) / (1 + c * 2 * a * Real.cos θ + a ^ 2))
      volume (-(π / 2)) (π / 2) := by
    intro c hc'
    refine (continuous_const.div (by fun_prop) fun θ => ?_).intervalIntegrable _ _
    rcases hc' with rfl | rfl
    · have := denom_pos ha ha1 (Real.cos θ) (abs_cos_le_one θ)
      linarith
    · have := denom_pos ha ha1 (-Real.cos θ) (by rw [abs_neg]; exact abs_cos_le_one θ)
      linarith
  have hR := measure_right hs hxn hZ hm hc
  have hL := measure_left hs hxn hZ hm hc
  have hpos : ∀ θ, 0 ≤ pker s x θ := fun θ => (pker_pos hs hxn θ).le
  rw [measure_circle_eq hZ (by simpa using hx) hm hc, hR, hL]
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (by positivity))
      (intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => hpos θ)),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (by positivity))
      (intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => hpos (θ + π)))]
  simp only [pker_real_add_pi hs]
  simp only [pker_real hs, ← ha_def]
  have e1 := hint (-1) (Or.inl rfl)
  have e2 := hint 1 (Or.inr rfl)
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at e1 e2
  rw [← mul_sub, ← intervalIntegral.integral_sub e1 e2, ← halfdisk_value ha ha1, ← halfdisk_integral ha ha1,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  funext θ
  have d1 := denom_pos ha ha1 (Real.cos θ) (abs_cos_le_one θ)
  have d2 := denom_pos ha ha1 (-Real.cos θ) (by rw [abs_neg]; exact abs_cos_le_one θ)
  field_simp


universe u in
/-- `x.halfdisk-exit` (65beea4 line 2736, solution `chapter-solutions.tex` lines 1378-1403): from `x ∈ (0, s)`, planar
Brownian motion reaches the circle `|z| = s` before the imaginary axis with probability `(4/π) arctan(x/s)` (the
statement of `Book/Statements/ContinuousPotentialExercisesBrownian.lean`). The reflection across the axis after its
first visit, the exit law `eq:disk-exit-law` of the disk and the integral over the half circle are `halfdisk_prob`;
the bound `4/π arctan(x/s) ≤ 4x/(πs)` is `arctan a ≤ a` (`halfdisk_bound`). -/
theorem halfdisk_exit :
    ∀ x s : ℝ, 0 < x → x < s →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
        IsPlanarBrownian P Z (x : ℂ) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
          (P {ω | hittingAfter Z (Metric.sphere 0 s) 0 ω < hittingAfter Z {z : ℂ | z.re = 0} 0 ω}).toReal =
              4 / Real.pi * Real.arctan (x / s) ∧
            (P {ω | hittingAfter Z (Metric.sphere 0 s) 0 ω < hittingAfter Z {z : ℂ | z.re = 0} 0 ω}).toReal ≤
              4 * x / (Real.pi * s) := by
  intro x s hx hxs Ω _ P _ Z hZ hm hc
  have h := halfdisk_prob hx hxs hZ hm hc
  simp only [imAxis] at h
  refine ⟨h, ?_⟩
  rw [h]
  have hs : 0 < s := hx.trans hxs
  calc 4 / Real.pi * Real.arctan (x / s) ≤ 4 * (x / s) / Real.pi := halfdisk_bound (div_pos hx hs).le
    _ = 4 * x / (Real.pi * s) := by
      field_simp

end LaplacianGrowth.Continuum.ExercisesBrownian
