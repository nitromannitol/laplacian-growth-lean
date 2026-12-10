import LaplacianGrowth.Continuum.BrownianD.Bridge
import LaplacianGrowth.Continuum.BrownianD.HittingStop
import LaplacianGrowth.Continuum.Brownian.Recurrence
import LaplacianGrowth.Continuum.LscRepresentativeThm
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# `l.superharmonic-nonnegative-two-dimensions` by Brownian motion: the last two steps

Solution of `x.brownian-motion-superharmonic-nonnegative`, `chapter-solutions.tex` (pin 65beea4), lines 1346-1375.
This file writes out the end of the second part, from line 1358 on:

* Lines 1358-1365: the inequality `u(x) ≥ min_{𝔹̄(y,δ)} u · P_x{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}`. Here it is the hypothesis
  `HitLowerBound u x y`. It is proved from lines 1346-1357 in another file.
* Lines 1366-1368, "By neighborhood recurrence the probability tends to one as `R → ∞`, and letting `δ ↓ 0` gives
  `u(x) ≥ u(y)`, so by symmetry `u(x) = u(y)`": `tendsto_measure_hitBeforeExit`, `le_of_hitLowerBound`,
  `eq_of_hitLowerBound`.
* Lines 1368-1375, the general case: `exists_ae_eq_const_of_continuous_case`.

Notation. Brownian motion in `ℝ²` from `x` is `IsBrownianEuc P Z x` with measurable values and continuous paths
(`EucSpace 2`). The hitting time `τ_F` is `hittingAfter Z F 0`. The event `{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}` is
`hitBeforeExit Z y δ R`, compared in `WithTop ℝ≥0`, as in the frozen statements. `min_{𝔹̄(y,δ)} u` is
`sInf (u '' 𝔹̄(y, δ))`; for continuous `u` this infimum is attained (`IsCompact.sInf_mem`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.BrownianD

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The event `{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}` (line 1363) -/

/-- The event `{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}` of line 1363: the path hits the closed disk `𝔹̄(y, δ)` before the circle
`∂𝔹(y, R)`. -/
def hitBeforeExit (Z : ℝ≥0 → Ω → EucSpace 2) (y : EucSpace 2) (δ R : ℝ) : Set Ω :=
  {ω | hittingAfter Z (closedBall y δ) 0 ω < hittingAfter Z (frontier (ball y R)) 0 ω}

/-- FILL (measurability): for a process with measurable values and continuous paths, `{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}`
is an event. Both hitting times are stopping times of the natural filtration (`isStoppingTime_hittingAfter_natural`),
and `{τ_{∂𝔹(y,R)} ≤ τ_{𝔹̄(y,δ)}}` is measurable (`IsStoppingTime.measurableSet_stopping_time_le`). -/
theorem measurableSet_hitBeforeExit {Z : ℝ≥0 → Ω → EucSpace 2} (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (y : EucSpace 2) (δ R : ℝ) :
    MeasurableSet (hitBeforeExit Z y δ R) := by
  have h1 := isStoppingTime_hittingAfter_natural (fun t => (hm t).stronglyMeasurable) hc
    (isClosed_closedBall : IsClosed (closedBall y δ))
  have h2 := isStoppingTime_hittingAfter_natural (fun t => (hm t).stronglyMeasurable) hc
    (isClosed_frontier : IsClosed (frontier (ball y R)))
  have h := h1.measurableSpace_le _ (IsStoppingTime.measurableSet_stopping_time_le h2 h1)
  have e : hitBeforeExit Z y δ R = {ω | hittingAfter Z (frontier (ball y R)) 0 ω ≤
      hittingAfter Z (closedBall y δ) 0 ω}ᶜ := by
    ext ω
    simp [hitBeforeExit, not_le]
  rw [e]
  exact h.compl

omit [MeasurableSpace Ω] in
/-- FILL (for "the probability tends to one as `R → ∞`", line 1366): a continuous path that is in `𝔹̄(y, δ)` at time
`s` and stays in `𝔹(y, R)` up to time `s` is in the event `{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}`: `τ_{𝔹̄(y,δ)} ≤ s`, and the
circle `∂𝔹(y, R)` is not visited before `s`, so `τ_{∂𝔹(y,R)} > s` (`hittingAfter_le_coe_iff`). -/
theorem mem_hitBeforeExit {Z : ℝ≥0 → Ω → EucSpace 2} {y : EucSpace 2} {δ R : ℝ} {ω : Ω}
    (hc : Continuous fun t => Z t ω) {s : ℝ≥0} (hs : Z s ω ∈ closedBall y δ) (hR : ∀ r ≤ s, ‖Z r ω - y‖ < R) :
    ω ∈ hitBeforeExit Z y δ R := by
  have h1 : hittingAfter Z (closedBall y δ) 0 ω ≤ s :=
    (hittingAfter_le_coe_iff isClosed_closedBall hc s).2 ⟨s, le_rfl, hs⟩
  have h2 : ¬ hittingAfter Z (frontier (ball y R)) 0 ω ≤ s := by
    rw [hittingAfter_le_coe_iff isClosed_frontier hc s]
    rintro ⟨r, hr, hmem⟩
    have hsph := frontier_ball_subset_sphere hmem
    rw [mem_sphere, dist_eq_norm] at hsph
    exact (hR r hr).ne hsph
  exact lt_of_le_of_lt h1 (not_le.1 h2)

/-- Lines 1366-1367, "By neighborhood recurrence the probability tends to one as `R → ∞`": for Brownian motion in `ℝ²`
from `x` (measurable values, continuous paths), `δ > 0` and any `y`,
`P{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}} → 1` as `R → ∞`. Neighborhood recurrence is the library's
`Brownian.ae_exists_norm_sub_le` (the path almost surely enters `𝔹̄(y, δ)`), applied through the transfer
`IsBrownianEuc.isBrownianSpace` (distances times `1/√2`). FILL: once the path is in `𝔹̄(y, δ)` at a time `s`, it is
bounded on `[0, s]`, so it is in the event for every large `R` (`mem_hitBeforeExit`); then the measures converge
(`tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure`). -/
theorem tendsto_measure_hitBeforeExit [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → EucSpace 2} {x : EucSpace 2}
    (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (y : EucSpace 2) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun R : ℝ => P (hitBeforeExit Z y δ R)) atTop (𝓝 1) := by
  have h2 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hrec := Brownian.ae_exists_norm_sub_le hZ.isBrownianSpace (eucLibPoint 2 y) (mul_pos h2 hδ)
  have hlim : ∀ᵐ ω ∂P, ∀ᶠ R in atTop, ω ∈ hitBeforeExit Z y δ R ↔ ω ∈ (univ : Set Ω) := by
    filter_upwards [hrec] with ω ⟨s, hs⟩
    have hs' : Z s ω ∈ closedBall y δ := by
      rw [mem_closedBall, dist_eq_norm]
      have e : eucLibProcess Z s ω - eucLibPoint 2 y = (Real.sqrt 2)⁻¹ • (Z s ω - y) := by
        simp only [eucLibProcess, eucLibPoint, smul_sub]
        norm_num
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos h2] at hs
      exact le_of_mul_le_mul_left hs h2
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_bound_of_continuousOn
      ((hc ω).sub continuous_const).continuousOn
    filter_upwards [eventually_gt_atTop M] with R hR
    simp only [mem_univ, iff_true]
    exact mem_hitBeforeExit (hc ω) hs' fun r hr => (hM r ⟨(zero_le : (0 : ℝ≥0) ≤ r), hr⟩).trans_lt hR
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.univ
    (fun R => measurableSet_hitBeforeExit hm hc y δ R) hlim
  rwa [measure_univ] at h

/-! ### `u(x) ≥ u(y)` and `u(x) = u(y)` (lines 1366-1368) -/

/-- The inequality of lines 1358-1365 for the points `x`, `y`: for `0 < δ < |x - y| < R` and every Brownian motion
`Z` in `ℝ²` from `x` (measurable values, continuous paths),
`u(x) ≥ min_{𝔹̄(y,δ)} u · P_x{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}`. -/
def HitLowerBound (u : EucSpace 2 → ℝ) (x y : EucSpace 2) : Prop :=
  ∀ δ R : ℝ, 0 < δ → δ < ‖x - y‖ → ‖x - y‖ < R →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → EucSpace 2),
      IsBrownianEuc P Z x → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        sInf (u '' closedBall y δ) * (P (hitBeforeExit Z y δ R)).toReal ≤ u x

/-- Lines 1366-1367: letting `R → ∞` in the inequality of lines 1358-1365 gives `u(x) ≥ min_{𝔹̄(y,δ)} u` for every
`0 < δ < |x - y|`, by `tendsto_measure_hitBeforeExit`. The Brownian motion from `x` is the one of
`exists_isBrownianEuc`. -/
theorem sInf_le_of_hitLowerBound {u : EucSpace 2 → ℝ} {x y : EucSpace 2} (h : HitLowerBound u x y) {δ : ℝ}
    (hδ : 0 < δ) (hδx : δ < ‖x - y‖) : sInf (u '' closedBall y δ) ≤ u x := by
  obtain ⟨Ω, mΩ, P, Z, hP, hZ, hm, hc⟩ := exists_isBrownianEuc 2 x
  have ht := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
    (tendsto_measure_hitBeforeExit hZ hm hc y hδ)).const_mul (sInf (u '' closedBall y δ))
  rw [ENNReal.toReal_one, mul_one] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop ‖x - y‖] with R hR
  exact h δ R hδ hδx hR P Z hZ hm hc

/-- Line 1367, "letting `δ ↓ 0` gives `u(x) ≥ u(y)`". FILL: if `u(x) < u(y)`, continuity of `u` at `y` gives
`δ < |x - y|` with `u > u(x)` on `𝔹̄(y, δ)`; the minimum over this compact disk is a value of `u` there
(`IsCompact.sInf_mem`), so it is `> u(x)`, against `sInf_le_of_hitLowerBound`. -/
theorem le_of_hitLowerBound {u : EucSpace 2 → ℝ} (hu : Continuous u) {x y : EucSpace 2} (hxy : x ≠ y)
    (h : HitLowerBound u x y) : u y ≤ u x := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1 hu.continuousAt (u y - u x) (sub_pos.2 hlt)
  have hδ : 0 < min (ρ / 2) (‖x - y‖ / 2) := lt_min (half_pos hρ) (half_pos hpos)
  have hδx : min (ρ / 2) (‖x - y‖ / 2) < ‖x - y‖ := (min_le_right _ _).trans_lt (half_lt_self hpos)
  have hδρ : min (ρ / 2) (‖x - y‖ / 2) < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hK : IsCompact (u '' closedBall y (min (ρ / 2) (‖x - y‖ / 2))) := (isCompact_closedBall _ _).image hu
  obtain ⟨z, hz, hzeq⟩ := hK.sInf_mem ⟨u y, mem_image_of_mem u (mem_closedBall_self hδ.le)⟩
  have hdz : dist z y < ρ := (mem_closedBall.1 hz).trans_lt hδρ
  have hu' := hball hdz
  rw [Real.dist_eq, abs_lt] at hu'
  have hlow := sInf_le_of_hitLowerBound h hδ hδx
  rw [← hzeq] at hlow
  linarith [hu'.1]

/-- Line 1368, "so by symmetry `u(x) = u(y)`": if the inequality of lines 1358-1365 holds for every pair of distinct
points, the continuous function `u` is constant. -/
theorem eq_of_hitLowerBound {u : EucSpace 2 → ℝ} (hu : Continuous u) (h : ∀ x y, x ≠ y → HitLowerBound u x y)
    (x y : EucSpace 2) : u x = u y := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · exact le_antisymm (le_of_hitLowerBound hu hxy.symm (h y x hxy.symm)) (le_of_hitLowerBound hu hxy (h x y hxy))

/-! ### The general case (lines 1368-1375) -/

/-- FILL: the ball average of a nonnegative function is nonnegative. -/
theorem eBallAvg_nonneg {u : EucSpace 2 → EReal} (hu0 : ∀ z, 0 ≤ u z) (z : EucSpace 2) (r : ℝ) :
    0 ≤ eBallAvg u z r := by
  unfold eBallAvg
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (setIntegral_nonneg measurableSet_ball fun y _ => EReal.toReal_nonneg (hu0 y))

/-- FILL (for "the representative" being a nonnegative superharmonic function, line 1370): the lower semicontinuous
representative `ũ` of `t.lscrepresentative`(b) of a nonnegative function is nonnegative, as `ũ(x) ≥ Avg_1 u(x) ≥ 0`. -/
theorem tildeU_nonneg {u : EucSpace 2 → EReal} (hu0 : ∀ z, 0 ≤ u z) (z : EucSpace 2) :
    0 ≤ LscRepresentativeThm.tildeU univ u z :=
  le_trans (EReal.coe_nonneg.2 (eBallAvg_nonneg hu0 z 1))
    (LscRepresentativeThm.le_tildeU one_pos (subset_univ _))

/-- Lines 1371-1374, "By Lemma `l.approximationbylocalaverages` and the approximation after it, the continuous
nonnegative superharmonic functions `Avg_r u` increase to this representative. Each of them is constant, so the
representative is constant". Let `w` be lower semicontinuous, nonnegative and superharmonic on `ℝ²`. For `r > 0`,
`Avg_r w` is continuous (`continuousAt_eBallAvg_of_superharmonic`), nonnegative (`eBallAvg_nonneg`) and superharmonic
(`l.averagesaresuperharmonic`, `isSuperharmonicAt_eBallAvg`). So it is constant by the continuous case `hcont`
(lines 1346-1368). By `l.approximationbylocalaverages` (`approximation_by_local_averages`),
`w(x) = lim_{r↓0} Avg_r w(x)`.
Since `Avg_r w(x) = Avg_r w(y)` for every `r`, `w(x) = w(y)`. The monotonicity of the convergence ("increase", the
remark after the lemma) is not needed for this conclusion. -/
theorem eq_of_lsc_of_continuous_case {w : EucSpace 2 → EReal} (hw0 : ∀ z, 0 ≤ w z) (hlsc : LowerSemicontinuous w)
    (hsh : IsSuperharmonicOn (univ : Set (EucSpace 2)) w)
    (hcont : ∀ v : EucSpace 2 → ℝ, Continuous v → (∀ z, 0 ≤ v z) →
      IsSuperharmonicOn (univ : Set (EucSpace 2)) (fun z => (v z : EReal)) → ∀ x y, v x = v y)
    (x y : EucSpace 2) : w x = w y := by
  have hd : 1 ≤ 2 := by norm_num
  have hconst : ∀ r : ℝ, 0 < r → eBallAvg w x r = eBallAvg w y r := by
    intro r hr
    refine hcont (fun z => eBallAvg w z r) ?_ (fun z => eBallAvg_nonneg hw0 z r) ?_ x y
    · exact continuous_iff_continuousAt.2 fun z =>
        LscRepresentative.continuousAt_eBallAvg_of_superharmonic hd isOpen_univ hsh hr (subset_univ _)
    · exact ⟨fun _ _ => EReal.coe_ne_bot _, fun z _ =>
        SmallBalls.isSuperharmonicAt_eBallAvg hd isOpen_univ hr (subset_univ _) hsh⟩
  have hx := LscRepresentative.approximation_by_local_averages isOpen_univ (hlsc.lowerSemicontinuousOn univ) hsh
    (mem_univ x)
  have hy := LscRepresentative.approximation_by_local_averages isOpen_univ (hlsc.lowerSemicontinuousOn univ) hsh
    (mem_univ y)
  refine tendsto_nhds_unique hx (hy.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [hconst r hr]

/-- FILL (the frozen statement asks for a real constant): a nonnegative superharmonic function on `ℝ²` that is constant
is a real constant. It is not `-∞` as `w ≥ 0`. If it were `+∞`, superharmonicity at `0` gives a neighbourhood `W` of
`0` with `w ∈ L¹(W)` (`IsEL1On`: `w` finite almost everywhere on `W`), but `W` has positive measure. -/
theorem exists_real_of_const {w : EucSpace 2 → EReal} (hw0 : ∀ z, 0 ≤ w z)
    (hsh : IsSuperharmonicOn (univ : Set (EucSpace 2)) w) (heq : ∀ x y, w x = w y) : ∃ c : ℝ, ∀ x, w x = c := by
  have hbot : w 0 ≠ ⊥ := (EReal.bot_lt_zero.trans_le (hw0 0)).ne'
  have htop : w 0 ≠ ⊤ := by
    intro htop
    obtain ⟨W, hW, hL, -⟩ := hsh.2 0 (mem_univ _)
    have hall : ∀ᵐ z ∂(volume.restrict W), False := by
      filter_upwards [hL.1] with z hz
      rw [heq z 0, htop] at hz
      exact hz.1 rfl
    have hzero : (volume : Measure (EucSpace 2)).restrict W = 0 := by
      rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
      exact hall
    rw [Measure.restrict_eq_zero] at hzero
    exact (Measure.measure_pos_of_mem_nhds volume hW).ne' hzero
  exact ⟨(w 0).toReal, fun x => by rw [EReal.coe_toReal htop hbot, heq x 0]⟩

/-- Lines 1368-1375, the general case: "For a general nonnegative superharmonic function, we first replace it by its
lower semicontinuous representative from Theorem `t.lscrepresentative`(b), which changes it only on a null set" (the
representative `ũ = tildeU univ u`: `lowerSemicontinuous_tildeU`, `isSuperharmonicOn_tildeU`, `tildeU_ae_eq`;
FILL `tildeU_nonneg`). Then "the representative is constant" (`eq_of_lsc_of_continuous_case`, lines 1371-1374), a
real constant (FILL `exists_real_of_const`), so `u` equals it almost everywhere. The continuous case (lines 1346-1368)
is the hypothesis `hcont`. -/
theorem exists_ae_eq_const_of_continuous_case {u : EucSpace 2 → EReal} (hu0 : ∀ z, 0 ≤ u z)
    (hsup : IsSuperharmonicOn (univ : Set (EucSpace 2)) u)
    (hcont : ∀ v : EucSpace 2 → ℝ, Continuous v → (∀ z, 0 ≤ v z) →
      IsSuperharmonicOn (univ : Set (EucSpace 2)) (fun z => (v z : EReal)) → ∀ x y, v x = v y) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure (EucSpace 2)), u x = c := by
  have hd : 1 ≤ 2 := by norm_num
  have hlsc := LscRepresentativeThm.lowerSemicontinuous_tildeU hd isOpen_univ hsup
  have hsh := LscRepresentativeThm.isSuperharmonicOn_tildeU hd isOpen_univ hsup
  have hw0 := tildeU_nonneg hu0
  obtain ⟨c, hc⟩ := exists_real_of_const hw0 hsh (eq_of_lsc_of_continuous_case hw0 hlsc hsh hcont)
  refine ⟨c, ?_⟩
  have hae := LscRepresentativeThm.tildeU_ae_eq hd isOpen_univ hsup
  rw [Measure.restrict_univ] at hae
  filter_upwards [hae] with z hz
  rw [← hz, hc z]

end LaplacianGrowth.Continuum.BrownianD
