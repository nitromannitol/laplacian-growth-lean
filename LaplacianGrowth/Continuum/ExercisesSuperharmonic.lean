import LaplacianGrowth.Continuum.LscRepresentative
import LaplacianGrowth.Continuum.HarmonicSmooth
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exercises on superharmonic functions (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

The library lemmas for the exercises `x.convexsubharmonic` (line 2191), `x.superharmonicboundedbelow` (line 2197) and
`x.stepfunction` (line 2218). Each proof follows the solution of `chapter-solutions.tex`; the steps a solution leaves
out are marked FILL. Map of the Lean names to the solutions' lines:

* `x.convexsubharmonic` (solution lines 204-217): `isSubharmonicOn_convex_comp` (line 205, "`f ∘ h` is continuous and
  hence locally integrable"; lines 206-214, the mean value property and Jensen's inequality, Mathlib's
  `ConvexOn.map_set_average_le`).
* `x.superharmonicboundedbelow` (solution lines 219-243): `exists_ball_lower_bound` (lines 221-230: the radius `r`
  with `𝔹̄(x, 3r) ⊂ W`, `u ≥ Avg_r u` on `𝔹(x, r)`, and `Avg_r u` continuous on `𝔹̄(x, r)`, hence bounded below there),
  `exists_lower_bound_of_isCompact` (lines 230-231: finitely many of these balls cover `K`),
  `exists_real_superharmonic_not_bddAbove` (lines 233-242: the example).
* `x.stepfunction` (solution lines 280-287): `setAverage_step` (lines 281-283: the average of `f` over the interval of
  radius `2ε` centered at `-ε` is `1/4`), `not_isSuperharmonicAt_step` (lines 281-284: the mean value inequality
  fails in every neighbourhood of `0`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesSuperharmonic

variable {d : ℕ}

/-! ### `x.convexsubharmonic` -/

/-- `x.convexsubharmonic` (65beea4 line 2191; solution lines 204-217): if `h` is harmonic on an open set `Ω ⊂ ℝ^d` and
`f : ℝ → ℝ` is convex, then `f ∘ h` is subharmonic on `Ω`. The solution's proof: `f ∘ h` is continuous, hence locally
integrable (line 205; FILL: `h` is continuous by `t.harmonicsmooth`, `f` is continuous as a convex function on `ℝ`, and
the neighbourhood is a ball whose closure lies in `Ω` and in the neighbourhood of `d.harmonic`); for every ball
`𝔹(y, r)` of that neighbourhood, `(f ∘ h)(y) = f(Avg_r h(y)) ≤ Avg_r (f ∘ h)(y)` by the mean value property and
Jensen's inequality (lines 206-214). -/
theorem isSubharmonicOn_convex_comp (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {h : EucSpace d → ℝ}
    (hh : IsMVHarmonicOn Ω h) {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    IsSubharmonicOn Ω (fun x => ((f (h x) : ℝ) : EReal)) := by
  have hfc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have hhc : ContinuousOn h Ω := (hh.contDiffOn hd).continuousOn
  refine ⟨fun x _ => ?_, fun x hx => ?_⟩
  · simp only [← EReal.coe_neg]
    exact EReal.coe_ne_bot _
  · obtain ⟨U, hU, hint, hmv⟩ := hh x hx
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU (hΩ.mem_nhds hx))
    have hcb : closedBall x (ρ / 2) ⊆ U ∩ Ω := (closedBall_subset_ball (by linarith)).trans hρU
    have hfhc : ContinuousOn (fun z => f (h z)) (closedBall x (ρ / 2)) :=
      hfc.comp_continuousOn (hhc.mono (hcb.trans inter_subset_right))
    have hfhi : IntegrableOn (fun z => f (h z)) (closedBall x (ρ / 2)) :=
      hfhc.integrableOn_compact (isCompact_closedBall x (ρ / 2))
    refine ⟨ball x (ρ / 2), ball_mem_nhds x (by positivity), ⟨ae_of_all _ fun z => ?_, ?_⟩,
      fun y r hr hsub => ?_⟩
    · simp only [← EReal.coe_neg]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    · simp only [← EReal.coe_neg, EReal.toReal_coe]
      exact (hfhi.mono_set ball_subset_closedBall).neg
    · simp only [eBallAvg, ← EReal.coe_neg, EReal.toReal_coe, average_neg, EReal.coe_le_coe_iff, neg_le_neg_iff]
      have hsubU : ball y r ⊆ U := hsub.trans (ball_subset_closedBall.trans (hcb.trans inter_subset_left))
      have hJ : f (⨍ z in ball y r, h z) ≤ ⨍ z in ball y r, f (h z) :=
        hf.map_set_average_le hfc.continuousOn isClosed_univ (Metric.measure_ball_pos volume y hr).ne'
          measure_ball_lt_top.ne (ae_of_all _ fun _ => mem_univ _) (hint.mono_set hsubU)
          (hfhi.mono_set (hsub.trans ball_subset_closedBall))
      rw [← hmv y r hr hsubU] at hJ
      exact hJ

/-! ### `x.superharmonicboundedbelow` -/

/-- `x.superharmonicboundedbelow` (65beea4 line 2197; solution lines 221-230): if `u` is superharmonic at `x`, there
are a radius `r > 0` and a real `c` with `u ≥ c` on `𝔹(x, r)`. The solution's proof: there are a neighbourhood `W` of
`x` and `r > 0` with `𝔹̄(x, 3r) ⊂ W` and `u(y) ≥ Avg_r u(y)` for `y ∈ 𝔹(x, r)`; `Avg_r u` is continuous on `𝔹̄(x, r)`
(the remark after `d.ballaverage`, `LscRepresentative.continuousAt_eBallAvg`), so it is bounded below there
(FILL: a continuous function attains its minimum on the compact ball `𝔹̄(x, r)`). Here `r = ρ/4` for a ball
`𝔹(x, ρ) ⊂ W`. -/
theorem exists_ball_lower_bound (hd : 1 ≤ d) {u : EucSpace d → EReal} {x : EucSpace d}
    (hu : IsSuperharmonicAt u x) : ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, ∀ y ∈ ball x r, (c : EReal) ≤ u y := by
  obtain ⟨W, hW, hL, hmv⟩ := hu
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1 hW
  have hr : 0 < ρ / 4 := by positivity
  have hcont : ContinuousOn (fun y => eBallAvg u y (ρ / 4)) (closedBall x (ρ / 4)) := by
    intro y hy
    have hsub : closedBall y (2 * (ρ / 4)) ⊆ W :=
      (closedBall_subset_ball' (by have := mem_closedBall.1 hy; linarith)).trans hρW
    exact (LscRepresentative.continuousAt_eBallAvg hd (u := u) (x := y) (R := ρ / 4) (R' := 2 * (ρ / 4))
      (by linarith) (hL.2.mono_set hsub)).continuousWithinAt
  obtain ⟨y₀, -, hmin⟩ := (isCompact_closedBall x (ρ / 4)).exists_isMinOn
    ⟨x, mem_closedBall_self hr.le⟩ hcont
  refine ⟨ρ / 4, hr, eBallAvg u y₀ (ρ / 4), fun y hy => ?_⟩
  have h1 : eBallAvg u y₀ (ρ / 4) ≤ eBallAvg u y (ρ / 4) := isMinOn_iff.1 hmin y (ball_subset_closedBall hy)
  have hsub : ball y (ρ / 4) ⊆ W :=
    (ball_subset_ball' (by have := mem_ball.1 hy; linarith)).trans hρW
  exact (EReal.coe_le_coe_iff.2 h1).trans (hmv y (ρ / 4) hr hsub)

/-- `x.superharmonicboundedbelow`, first part (65beea4 line 2197; solution lines 220-231): a function `u` that is
superharmonic at every point of a compact set `K` is bounded below on `K`. The solution's proof: each `x ∈ K` has a
ball on which `u` is bounded below (`exists_ball_lower_bound`), and since finitely many of these balls cover `K`
(`IsCompact.elim_nhds_subcover`, a finite set `t` of centres), `u` is bounded below on `K` by the minimum of the
finitely many lower bounds (`Finset.inf'`; FILL: for `t = ∅`, `K` is empty and any constant serves). -/
theorem exists_lower_bound_of_isCompact (hd : 1 ≤ d) {u : EucSpace d → EReal} {K : Set (EucSpace d)}
    (hK : IsCompact K) (hu : ∀ x ∈ K, IsSuperharmonicAt u x) : ∃ c : ℝ, ∀ x ∈ K, (c : EReal) ≤ u x := by
  choose! r hr c hc using fun x (hx : x ∈ K) => exists_ball_lower_bound hd (hu x hx)
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds x (hr x hx)
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx => by simpa using hcover hx⟩
  · refine ⟨t.inf' hne c, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hx)
    exact (EReal.coe_le_coe_iff.2 (Finset.inf'_le c hy)).trans (hc y (htK y hy) x hxy)

/-- `x.superharmonicboundedbelow`, the example (65beea4 line 2197; solution lines 233-242): with `x_n = 𝐞_1/n`
(`n ≥ 1`), the function on `ℝ^d` with `u(x_n) = n` and `u = 0` off `{x_1, x_2, …}` is real-valued and superharmonic
on `ℝ^d` (every ball average of `u` is zero while `u ≥ 0`), and it is unbounded on the compact set
`{0, x_1, x_2, …}`. The points are indexed from `0` (`x_{n+1} = 𝐞_1/(n+1)`), and `u(x) = 1/|x|` at these points, which
is `u(x_n) = n`. FILL: the countable set `{x_1, x_2, …}` is a null set, so `u = 0` almost everywhere. FILL: the set `{0, x_1, x_2, …}` is
compact, being a convergent sequence with its limit (`Tendsto.isCompact_insert_range`). -/
theorem exists_real_superharmonic_not_bddAbove (hd : 1 ≤ d) :
    ∃ u : EucSpace d → ℝ, IsSuperharmonicOn (univ : Set (EucSpace d)) (fun x => (u x : EReal)) ∧
      ∃ K : Set (EucSpace d), IsCompact K ∧ ¬ BddAbove (u '' K) := by
  classical
  haveI := nontrivial_eucSpace hd
  have he : ‖eucBasis d ⟨0, hd⟩‖ = 1 := by simp [eucBasis]
  let xs : ℕ → EucSpace d := fun n => ((n : ℝ) + 1)⁻¹ • eucBasis d ⟨0, hd⟩
  let u : EucSpace d → ℝ := fun x => if x ∈ range xs then ‖x‖⁻¹ else 0
  have hnonneg : ∀ x, 0 ≤ u x := by
    intro x
    by_cases hx : x ∈ range xs
    · simp only [u, if_pos hx]
      exact inv_nonneg.2 (norm_nonneg x)
    · simp only [u, if_neg hx]
      exact le_rfl
  have hnull : (volume : Measure (EucSpace d)) (range xs) = 0 := (countable_range xs).measure_zero volume
  have hae : ∀ᵐ x ∂(volume : Measure (EucSpace d)), u x = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    simp only [u, if_neg hx]
  have havg : ∀ (y : EucSpace d) (r : ℝ), ⨍ z in ball y r, u z = 0 := by
    intro y r
    have h0 : u =ᵐ[volume.restrict (ball y r)] fun _ => (0 : ℝ) := ae_restrict_of_ae hae
    rw [setAverage_eq, integral_congr_ae h0]
    simp
  have hxs : Tendsto xs atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := h1.smul_const (eucBasis d ⟨0, hd⟩)
    rwa [zero_smul] at h2
  refine ⟨u, ⟨fun _ _ => EReal.coe_ne_bot _, fun x _ => ⟨univ, univ_mem,
    ⟨ae_of_all _ fun _ => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, fun y r _ _ => ?_⟩⟩,
    insert 0 (range xs), hxs.isCompact_insert_range, ?_⟩
  · simp only [EReal.toReal_coe]
    have h0 : (fun _ => (0 : ℝ)) =ᵐ[volume.restrict (univ : Set (EucSpace d))] u :=
      (ae_restrict_of_ae hae).mono fun x hx => hx.symm
    exact (integrable_zero _ _ _).congr h0
  · simp only [eBallAvg, EReal.toReal_coe]
    rw [havg y r]
    exact EReal.coe_le_coe_iff.2 (hnonneg y)
  · rintro ⟨c, hc⟩
    obtain ⟨n, hn⟩ := exists_nat_gt c
    have h1 : u (xs n) ≤ c := hc (mem_image_of_mem u (mem_insert_of_mem _ (mem_range_self n)))
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : u (xs n) = (n : ℝ) + 1 := by
      simp only [u, if_pos (mem_range_self n)]
      simp only [xs, norm_smul, he, mul_one, norm_inv, Real.norm_of_nonneg hpos.le, inv_inv]
    rw [h2] at h1
    linarith

/-! ### `x.stepfunction` -/

/-- `x.stepfunction` (65beea4 line 2218; solution lines 281-283): for `ε > 0`, the average of the step function
`f = 1_{[0, ∞)}` over the interval of radius `2ε` centered at `-ε` is `1/4` (the interval is `(-3ε, ε)`, of length
`4ε`, and `f = 1` on its part `[0, ε)`, of length `ε`). -/
theorem setAverage_step {ε : ℝ} (hε : 0 < ε) :
    ⨍ x in ball (-ε) (2 * ε), (if 0 ≤ x then (1 : ℝ) else 0) = 1 / 4 := by
  have hf : (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0) = (Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [if_pos hx, indicator_of_mem (mem_Ici.2 hx)]
    · rw [if_neg hx, indicator_of_notMem (fun h => hx (mem_Ici.1 h))]
  have hset : Ioo (-ε - 2 * ε) (-ε + 2 * ε) ∩ Ici 0 = Ico 0 ε := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨h3, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, by linarith⟩, h1⟩
  have hI : ∫ x in Ioo (-ε - 2 * ε) (-ε + 2 * ε), (if 0 ≤ x then (1 : ℝ) else 0) = ε := by
    rw [hf, setIntegral_indicator measurableSet_Ici, hset, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ ε - 0 by linarith), sub_zero]
  have hV : volume.real (Ioo (-ε - 2 * ε) (-ε + 2 * ε)) = 4 * ε := by
    rw [measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (show (0 : ℝ) ≤ -ε + 2 * ε - (-ε - 2 * ε) by linarith)]
    ring
  rw [Real.ball_eq_Ioo, setAverage_eq, hI, hV, smul_eq_mul]
  have hε0 : ε ≠ 0 := hε.ne'
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hε0, mul_one]
  norm_num

/-- `x.stepfunction` (65beea4 line 2218; solution lines 280-284): the step function `f = 1_{[0, ∞)}` is not
superharmonic at `0`. The solution's proof: every neighbourhood of `0` contains an interval of radius `2ε` centered at
`-ε` (here `ε = δ/3` for `(-δ, δ)` in the neighbourhood), on which the average of `f` is `1/4`
(`setAverage_step`), but `f(-ε) = 0`; so the mean value inequality fails in every neighbourhood of `0`. -/
theorem not_isSuperharmonicAt_step :
    ¬ IsSuperharmonicAt (fun x : ℝ => (((if 0 ≤ x then 1 else 0 : ℝ)) : EReal)) 0 := by
  rintro ⟨W, hW, -, hmv⟩
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
  have hε : 0 < δ / 3 := by positivity
  have hdist : dist (-(δ / 3)) (0 : ℝ) = δ / 3 := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hε]
  have hsub : ball (-(δ / 3)) (2 * (δ / 3)) ⊆ W :=
    (ball_subset_ball' (by rw [hdist]; linarith)).trans hδW
  have h1 := hmv (-(δ / 3)) (2 * (δ / 3)) (by positivity) hsub
  simp only [eBallAvg, EReal.toReal_coe] at h1
  rw [setAverage_step hε, if_neg (by linarith : ¬ (0 : ℝ) ≤ -(δ / 3)), EReal.coe_le_coe_iff] at h1
  norm_num at h1

end LaplacianGrowth.Continuum.ExercisesSuperharmonic
