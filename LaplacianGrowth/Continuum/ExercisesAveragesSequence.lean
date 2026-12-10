import LaplacianGrowth.Continuum.DiscontinuousExample

/-!
# A sequence of continuous superharmonic functions whose infimum is not continuous

For Exercise `x.sequenceinf` of `chapter-continuous-potential-theory.tex` (book `65beea4`, chapter line 2539;
solution in `chapter-solutions.tex`, lines 867-885): on the unit ball of `ℝ^d`, `d ≥ 2`, the functions `u_n(0) = 1`,
`u_n(x) = min(1, |x|^{2-d}/n)` for `d ≥ 3` and `u_n(x) = min(1, -(1/n) log|x|)` for `d = 2` (the minimum of a constant
and a positive multiple of the Green kernel) are continuous and superharmonic with boundary limit `1/n` (`0` for `d = 2`), and
their pointwise infimum is `1` at the origin and `0` elsewhere. Here the sequence is indexed by `n ≥ 0`, with `n + 1`
in place of `n`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesAverages

variable {d : ℕ}

/-! ### The positive multiple of the Green kernel -/

/-- The constant `c` with `c 𝒢(x) = |x|^{2-d}` for `d ≥ 3` and `c 𝒢(x) = -log|x|` for `d = 2` (solution lines 873 and
883-884; "a positive multiple of the Green kernel", line 878). -/
noncomputable def seqC (d : ℕ) : ℝ := if d = 2 then 2 * Real.pi else (greenConstAd d)⁻¹

theorem seqC_pos (hd : 2 ≤ d) : 0 < seqC d := by
  unfold seqC
  split_ifs with h
  · exact mul_pos two_pos Real.pi_pos
  · exact inv_pos.2 (ExternalDLA.HighDimHarmonic.greenConstAd_pos_of_three_le (by omega))

/-- `c 𝒢(x) = -log|x|` for `d = 2` (solution line 884). -/
theorem seqC_mul_contGreen_two (x : EucSpace 2) : seqC 2 * contGreen 2 x = -Real.log ‖x‖ := by
  have hπ : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  rw [seqC, contGreen, if_pos rfl, if_pos rfl, ← mul_assoc, mul_neg, mul_one_div_cancel hπ, neg_one_mul]

/-- `c 𝒢(x) = |x|^{2-d}` for `d ≥ 3` (solution lines 873 and 883). -/
theorem seqC_mul_contGreen_of_three_le (hd : 3 ≤ d) (x : EucSpace d) :
    seqC d * contGreen d x = ‖x‖ ^ (2 - (d : ℝ)) := by
  have h2 : d ≠ 2 := by omega
  rw [seqC, contGreen, if_neg h2, if_neg h2, inv_mul_cancel_left₀ (ExternalDLA.HighDimHarmonic.greenConstAd_pos_of_three_le hd).ne']

/-- The multiple of the Green kernel is nonnegative on the closed unit ball. -/
theorem seqC_mul_contGreen_nonneg (hd : 2 ≤ d) {x : EucSpace d} (hx : ‖x‖ ≤ 1) : 0 ≤ seqC d * contGreen d x := by
  rcases eq_or_lt_of_le hd with h | h
  · subst h
    rw [seqC_mul_contGreen_two]
    exact neg_nonneg.2 (Real.log_nonpos (norm_nonneg x) hx)
  · rw [seqC_mul_contGreen_of_three_le h]
    exact Real.rpow_nonneg (norm_nonneg x) _

/-! ### The functions `u_n` -/

/-- The functions of solution lines 871-874 and 883-884: `u_n(0) = 1` and `u_n(x) = min(1, c 𝒢(x)/(n + 1))` for
`x ≠ 0`, that is `min(1, |x|^{2-d}/(n + 1))` for `d ≥ 3` and `min(1, -log|x|/(n + 1))` for `d = 2`. -/
noncomputable def seqU (d n : ℕ) (x : EucSpace d) : ℝ :=
  if x = 0 then 1 else min 1 (seqC d * contGreen d x / ((n : ℝ) + 1))

theorem seqU_le_one (n : ℕ) (x : EucSpace d) : seqU d n x ≤ 1 := by
  unfold seqU
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem seqU_nonneg (hd : 2 ≤ d) (n : ℕ) {x : EucSpace d} (hx : ‖x‖ ≤ 1) : 0 ≤ seqU d n x := by
  unfold seqU
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (div_nonneg (seqC_mul_contGreen_nonneg hd hx) (by positivity))

theorem seqU_le (n : ℕ) {x : EucSpace d} (hx : x ≠ 0) :
    seqU d n x ≤ seqC d * contGreen d x / ((n : ℝ) + 1) := by
  rw [seqU, if_neg hx]
  exact min_le_right _ _

theorem measurable_seqU (n : ℕ) : Measurable (seqU d n) := by
  have h0 : MeasurableSet {x : EucSpace d | x = 0} := measurableSet_singleton 0
  show Measurable fun x : EucSpace d => if x = 0 then (1 : ℝ) else min 1 (seqC d * contGreen d x / ((n : ℝ) + 1))
  exact Measurable.ite h0 measurable_const
    (measurable_const.min (((GreenIntegrable.measurable_contGreen d).const_mul (seqC d)).div_const _))

/-- Solution line 877, "each `u_n` is continuous": near `x ≠ 0` it is the minimum of `1` and a multiple of `𝒢`, which
is continuous off `0`; near `0`, `𝒢 → +∞` and `u_n = 1`. -/
theorem continuous_seqU (hd : 2 ≤ d) (n : ℕ) : Continuous (seqU d n) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have hev : ∀ᶠ y in 𝓝[≠] (0 : EucSpace d), ((n : ℝ) + 1) / seqC d ≤ contGreen d y :=
      (BallGreenContinuous.tendsto_contGreen_nhdsNE_zero hd).eventually_ge_atTop _
    rw [eventually_nhdsWithin_iff] at hev
    have h1 : (fun _ : EucSpace d => (1 : ℝ)) =ᶠ[𝓝 0] seqU d n := by
      filter_upwards [hev] with y hy
      by_cases h0 : y = 0
      · rw [seqU, if_pos h0]
      · rw [seqU, if_neg h0]
        refine (min_eq_left ?_).symm
        have h2 := (div_le_iff₀ (seqC_pos hd)).1 (hy h0)
        rw [le_div_iff₀ (by positivity), one_mul, mul_comm]
        exact h2
    exact continuousAt_const.congr h1
  · have hc : ContinuousAt (contGreen d) x :=
      BallGreenContinuous.continuousOn_contGreen.continuousAt (isOpen_compl_singleton.mem_nhds hx)
    have h1 : ContinuousAt (fun y : EucSpace d => min (1 : ℝ) (seqC d * contGreen d y / ((n : ℝ) + 1))) x :=
      Filter.Tendsto.min tendsto_const_nhds ((tendsto_const_nhds.mul hc.tendsto).div_const _)
    refine h1.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hy0 : y ≠ 0 := hy
    rw [seqU, if_neg hy0]

/-- `u_n` is integrable on measurable subsets of the unit ball (`0 ≤ u_n ≤ 1` there). -/
theorem integrableOn_seqU (hd : 2 ≤ d) (n : ℕ) {s : Set (EucSpace d)} (hs : s ⊆ ball 0 1) (hms : MeasurableSet s) :
    IntegrableOn (seqU d n) s := by
  refine Measure.integrableOn_of_bounded (M := 1) ((measure_mono hs).trans_lt measure_ball_lt_top).ne
    (measurable_seqU n).aestronglyMeasurable (ae_restrict_of_forall_mem hms fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [seqU_nonneg hd n (mem_ball_zero_iff.1 (hs hx)).le], seqU_le_one n x⟩

/-- Solution lines 877-878, "superharmonic (it is the minimum of a constant and a positive multiple of the Green
kernel)": the ball average inequality `Avg_r u_n(a) ≤ u_n(a)` for `𝔹(a, r) ⊂ 𝔹(0, 1)`. At `a = 0` it is
`Avg_r u_n ≤ 1`. Otherwise `Avg_r u_n(a) ≤ 1` and `Avg_r u_n(a) ≤ Avg_r[c 𝒢/(n+1)](a) ≤ c 𝒢(a)/(n+1)`, the Green
kernel being superharmonic (`c.greensuperharmonic`, through `DiscontinuousExample.setIntegral_contGreen_sub_le`). -/
theorem setAverage_seqU_le (hd : 2 ≤ d) (n : ℕ) {a : EucSpace d} {r : ℝ} (hr : 0 < r)
    (hsub : ball a r ⊆ ball 0 1) : ⨍ x in ball a r, seqU d n x ≤ seqU d n a := by
  have hint : IntegrableOn (seqU d n) (ball a r) := integrableOn_seqU hd n hsub measurableSet_ball
  have h1 : ⨍ x in ball a r, seqU d n x ≤ 1 := DiscontinuousExample.setAverage_le_one hr hint (seqU_le_one n)
  by_cases ha : a = 0
  · have h2 : seqU d n a = 1 := by rw [seqU, if_pos ha]
    rw [h2]
    exact h1
  · rw [seqU, if_neg ha]
    refine le_min h1 ?_
    have hck : 0 ≤ seqC d / ((n : ℝ) + 1) := div_nonneg (seqC_pos hd).le (by positivity)
    have hG : IntegrableOn (fun x => seqC d / ((n : ℝ) + 1) * contGreen d (x - 0)) (ball a r) :=
      ((NewtonShell.integrableOn_contGreen_sub_ball hd 0 a r).congr_fun
        (fun x _ => DiscontinuousExample.contGreen_sub_comm 0 x) measurableSet_ball).const_mul _
    haveI := nontrivial_eucSpace (by omega : 1 ≤ d)
    have hnull : ∀ᵐ x ∂(volume : Measure (EucSpace d)), x ∈ ({0}ᶜ : Set (EucSpace d)) :=
      compl_mem_ae_iff.2 (measure_singleton 0)
    have hae : ∀ᵐ x ∂volume.restrict (ball a r),
        seqU d n x ≤ seqC d / ((n : ℝ) + 1) * contGreen d (x - 0) := by
      filter_upwards [ae_restrict_of_ae hnull] with x hx
      have hx0 : x ≠ 0 := hx
      rw [sub_zero, div_mul_eq_mul_div]
      exact seqU_le n hx0
    refine le_trans (DiscontinuousExample.setAverage_mono_ae hint hG hae) ?_
    have hpos : 0 < volume.real (ball a r) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume a hr).ne' measure_ball_lt_top.ne
    have hI := mul_le_mul_of_nonneg_left
      (DiscontinuousExample.setIntegral_contGreen_sub_le hd (w := 0) ha hr) hck
    rw [sub_zero a] at hI
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos, integral_const_mul]
    calc seqC d / ((n : ℝ) + 1) * ∫ x in ball a r, contGreen d (x - 0)
        ≤ seqC d / ((n : ℝ) + 1) * (volume.real (ball a r) * contGreen d a) := hI
      _ = volume.real (ball a r) * (seqC d * contGreen d a / ((n : ℝ) + 1)) := by ring

/-- Solution lines 877-878: each `u_n` is superharmonic on the unit ball. -/
theorem isSuperharmonicOn_seqU (hd : 2 ≤ d) (n : ℕ) :
    IsSuperharmonicOn (ball (0 : EucSpace d) 1) (fun x => (seqU d n x : EReal)) := by
  refine ⟨fun _ _ => EReal.coe_ne_bot _, fun z hz => ⟨ball 0 1, isOpen_ball.mem_nhds hz,
    ⟨Eventually.of_forall fun x => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, fun a r hr hsub => ?_⟩⟩
  · simpa only [EReal.toReal_coe] using integrableOn_seqU hd n subset_rfl measurableSet_ball
  · simp only [eBallAvg, EReal.toReal_coe]
    exact EReal.coe_le_coe_iff.2 (setAverage_seqU_le hd n hr hsub)

/-- Solution lines 878-879 (book `65beea4`), "its boundary limit is `1/n`": on the unit sphere `u_n = 1/(n+1)` for
`d ≥ 3` (`|z|^{2-d} = 1`; the sequence is indexed from `0`, `n + 1` in place of `n`) and `u_n = 0` for `d = 2`
(`-log 1 = 0`; FILL: the case `d = 2` of lines 881-884, "The same construction works in every dimension"). -/
theorem seqU_of_norm_eq_one (hd : 2 ≤ d) (n : ℕ) {z : EucSpace d} (hz : ‖z‖ = 1) :
    seqU d n z = if d = 2 then 0 else 1 / ((n : ℝ) + 1) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  unfold seqU
  rw [if_neg hz0]
  rcases eq_or_lt_of_le hd with h | h
  · subst h
    rw [if_pos rfl, seqC_mul_contGreen_two, hz, Real.log_one, neg_zero, zero_div]
    exact min_eq_right zero_le_one
  · rw [if_neg (by omega), seqC_mul_contGreen_of_three_le h, hz, Real.one_rpow]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith
    exact min_eq_right ((div_le_one (by linarith)).2 hn)

/-- Solution lines 878-879 (book `65beea4`): the boundary limit of `u_n` at a point `z` of the unit sphere, along the
ball, is `1/(n+1)` for `d ≥ 3` and `0` for `d = 2` (`seqU_of_norm_eq_one`; `u_n` is continuous). -/
theorem tendsto_seqU_boundary (hd : 2 ≤ d) (n : ℕ) {z : EucSpace d} (hz : z ∈ frontier (ball (0 : EucSpace d) 1)) :
    Tendsto (fun x => (seqU d n x : EReal)) (𝓝[ball (0 : EucSpace d) 1] z)
      (𝓝 (((if d = 2 then 0 else 1 / ((n : ℝ) + 1) : ℝ)) : EReal)) := by
  have hz1 : ‖z‖ = 1 := by
    rw [frontier_ball (0 : EucSpace d) one_ne_zero] at hz
    simpa using hz
  rw [← seqU_of_norm_eq_one hd n hz1]
  exact (continuous_coe_real_ereal.tendsto _).comp
    (Filter.Tendsto.mono_left (continuous_seqU hd n).continuousAt nhdsWithin_le_nhds)

/-- Solution line 879, "so it belongs to the family": the boundary limit `1/(n+1)` (or `0` for `d = 2`) of
`tendsto_seqU_boundary` is at least `F = 0`. -/
theorem zero_le_liminf_seqU (hd : 2 ≤ d) (n : ℕ) {z : EucSpace d} (hz : z ∈ frontier (ball (0 : EucSpace d) 1)) :
    ((0 : ℝ) : EReal) ≤ liminf (fun x => (seqU d n x : EReal)) (𝓝[ball (0 : EucSpace d) 1] z) := by
  have hzcl : z ∈ closure (ball (0 : EucSpace d) 1) := frontier_subset_closure hz
  haveI := mem_closure_iff_nhdsWithin_neBot.1 hzcl
  rw [(tendsto_seqU_boundary hd n hz).liminf_eq]
  refine EReal.coe_le_coe_iff.2 ?_
  split_ifs
  · exact le_rfl
  · positivity

/-! ### The pointwise infimum -/

theorem bddBelow_range_seqU (hd : 2 ≤ d) {x : EucSpace d} (hx : ‖x‖ ≤ 1) :
    BddBelow (Set.range fun n => seqU d n x) :=
  ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact seqU_nonneg hd n hx⟩

/-- Solution line 880: "the pointwise infimum equals `1` at the origin". -/
theorem iInf_seqU_zero : ⨅ n, seqU d n (0 : EucSpace d) = 1 := by
  have h : ∀ n, seqU d n (0 : EucSpace d) = 1 := fun n => by rw [seqU, if_pos rfl]
  simp only [h]
  exact ciInf_const

/-- Solution line 880: "and `0` elsewhere" (in the closed unit ball). -/
theorem iInf_seqU_eq_zero (hd : 2 ≤ d) {x : EucSpace d} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1) : ⨅ n, seqU d n x = 0 := by
  refine le_antisymm ?_ (le_ciInf fun n => seqU_nonneg hd n hx)
  by_contra hlt
  have hI : 0 < ⨅ n, seqU d n x := not_le.1 hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (seqC d * contGreen d x / ⨅ n, seqU d n x)
  have h1 : ⨅ n, seqU d n x ≤ seqU d N x := ciInf_le (bddBelow_range_seqU hd hx) N
  have h2 := seqU_le N hx0
  have h3 : seqC d * contGreen d x / ((N : ℝ) + 1) < ⨅ n, seqU d n x := by
    rw [div_lt_iff₀ (by positivity)]
    have h4 := (div_lt_iff₀ hI).1 hN
    nlinarith
  linarith

/-- Solution line 880: "so it is not continuous" (at the origin). -/
theorem not_continuousAt_iInf_seqU (hd : 2 ≤ d) : ¬ ContinuousAt (fun x => ⨅ n, seqU d n x) (0 : EucSpace d) := by
  intro hc
  haveI := nontrivial_eucSpace (by omega : 1 ≤ d)
  have h1 : ∀ᶠ x in 𝓝 (0 : EucSpace d), (1 / 2 : ℝ) < ⨅ n, seqU d n x :=
    hc.eventually (lt_mem_nhds (by
      show (1 / 2 : ℝ) < ⨅ n, seqU d n (0 : EucSpace d)
      rw [iInf_seqU_zero]
      norm_num))
  have h2 : ∀ᶠ x in 𝓝 (0 : EucSpace d), x ∈ ball (0 : EucSpace d) 1 := ball_mem_nhds 0 one_pos
  have h3 : ∀ᶠ x in 𝓝[≠] (0 : EucSpace d),
      ((1 / 2 : ℝ) < ⨅ n, seqU d n x ∧ x ∈ ball (0 : EucSpace d) 1) ∧ x ∈ ({0}ᶜ : Set (EucSpace d)) :=
    ((h1.and h2).filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin
  obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := h3.exists
  have hx0' : x ≠ 0 := hx0
  rw [iInf_seqU_eq_zero hd hx0' (mem_ball_zero_iff.1 hx2).le] at hx1
  norm_num at hx1

end LaplacianGrowth.Continuum.ExercisesAverages
