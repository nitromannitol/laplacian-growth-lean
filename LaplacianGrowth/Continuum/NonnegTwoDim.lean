import LaplacianGrowth.Continuum.LscRepresentativeThm
import LaplacianGrowth.Continuum.MinimumPrinciple
import LaplacianGrowth.Continuum.NewtonShell

/-!
# Nonnegative superharmonic functions on the plane (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Lemma `l.superharmonic-nonnegative-two-dimensions` (statement lines 1057-1059, proof lines 1061-1076): if `u ≥ 0` is
superharmonic in `ℝ²`, then `u` is constant almost everywhere. The lower semicontinuous case is the part of the proof
after the first sentence (lines 1062-1065, the reduction to a lower semicontinuous `u` by `t.lscrepresentative`(b)); the
reduction itself is `exists_ae_eq_const`, the last declaration of this file. Map of the Lean names to the book
(FILL = a step the book leaves to the reader):

* Lines 1066-1067, "Fix `x ≠ y` ... fix a real number `M` with `0 ≤ M < u(y)`": the hypotheses of `ge_of_lsc` (the
  proof does not use `0 ≤ M`, so `ge_of_lsc` is stated for every real `M < u(y)`).
* Line 1067-1068, "By lower semicontinuity, there exists `0 < δ < |x - y|` such that `u > M` on `𝔹̄(y, δ)`":
  `exists_closedBall_lt` (FILL: a ball `𝔹(y, ε)` on which `u > M`, then `δ = min (ε/2) (|x - y|/2)`).
* Lines 1068-1070, the function `h_R(z) = M log(R/|z - y|)/log(R/δ)`: `hR`.
* Lines 1072-1073, "`h_R` is harmonic in the annulus `A_R = 𝔹(y, R) ∖ 𝔹̄(y, δ)`": `isMVHarmonicOn_hR` (FILL: `h_R` is
  an affine function `a + b 𝒢(y - z)` of the Green function of the plane, `log(R/|z - y|) = log R + 2π 𝒢(y - z)`,
  `hR_eq_affine`; `𝒢(y - ·)` is harmonic off `y`, `isMVHarmonicOn_contGreen_sub`; an affine function of a harmonic
  function is harmonic, `isMVHarmonicOn_of_eq_affine`).
* Line 1073, "`u ≥ h_R` on `∂A_R` (since `h_R` equals `M` on the inner circle and `0` on the outer circle)": the frontier
  step of `hR_le`.
* Line 1074, "By Lemma `l.minimumprinciple`(b) we have `u ≥ h_R` in `A_R`": `hR_le`, by `minimumPrinciple_majorize`
  (FILL: `A_R` is bounded and open, `h_R` is continuous on `Ā_R`, where `|z - y| ≥ δ > 0`).
* Line 1074, "`u(x) ≥ lim_{R → ∞} h_R(x) = M`": `tendsto_hR` and `ge_of_lsc`.
* Line 1074, "Letting `M ↑ u(y)` gives `u(x) ≥ u(y)`, and by symmetry `u(x) = u(y)`": `le_of_lsc`, `eq_of_lsc`
  (FILL: in `[-∞, +∞]` a real `M` with `u(x) < M < u(y)` exists when `u(x) < u(y)`).
* Lines 1074-1075, "The common value is finite because `u` is locally integrable": `exists_eq_const_of_lsc` (FILL: if
  `u ≡ +∞`, then `u ∈ L¹(W)` on a neighbourhood `W` of `0` fails, `IsEL1On` asks `u` finite almost everywhere on `W`,
  and a neighbourhood has positive measure).
* Lines 1062-1065, "By Theorem `t.lscrepresentative`(b), replacing `u` by its lower semicontinuous representative changes
  `u` only on a null set, and the representative is superharmonic and nonnegative (being a limit of averages of `u`), so we
  may assume that `u` is lower semicontinuous": `exists_ae_eq_const`, with the representative `tildeU` of
  `LscRepresentativeThm` (`lowerSemicontinuous_tildeU`, `isSuperharmonicOn_tildeU`, `tildeU_ae_eq`); FILL: `ũ ≥ 0`, as
  `ũ(x) ≥ Avg_ε u(x) ≥ 0` (`le_tildeU`, the average of a nonnegative function).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.NonnegTwoDim

/-! ### Harmonic functions: an affine function of a harmonic function -/

/-- FILL (line 1072, "`h_R` is harmonic in the annulus"): if `g` is harmonic in the open set `Ω` and `f = a + b g` on `Ω`,
then `f` is harmonic in `Ω`. On `V = int(U) ∩ 𝔹(x, 1) ∩ Ω`, `U` the neighbourhood of `x` given by the mean value property
of `g`, the constant is integrable, `f = a + b g` there, and the average of `a + b g` over a ball is `a` plus `b` times the
average of `g`. -/
theorem isMVHarmonicOn_of_eq_affine {d : ℕ} {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {g f : EucSpace d → ℝ}
    (hg : IsMVHarmonicOn Ω g) (a b : ℝ) (hf : ∀ z ∈ Ω, f z = a + b * g z) : IsMVHarmonicOn Ω f := by
  intro x hx
  obtain ⟨U, hU, hint, hmv⟩ := hg x hx
  have hVo : IsOpen (interior U ∩ ball x 1 ∩ Ω) := (isOpen_interior.inter isOpen_ball).inter hΩ
  have hVn : interior U ∩ ball x 1 ∩ Ω ∈ 𝓝 x :=
    hVo.mem_nhds ⟨⟨mem_interior_iff_mem_nhds.2 hU, mem_ball_self one_pos⟩, hx⟩
  have hc : ∀ s : Set (EucSpace d), s ⊆ ball x 1 → IntegrableOn (fun _ : EucSpace d => a) s := fun s hs =>
    (integrableOn_const measure_ball_lt_top.ne).mono_set hs
  have hVU : interior U ∩ ball x 1 ∩ Ω ⊆ U := fun z hz => interior_subset hz.1.1
  have hVb : interior U ∩ ball x 1 ∩ Ω ⊆ ball x 1 := fun z hz => hz.1.2
  refine ⟨interior U ∩ ball x 1 ∩ Ω, hVn, ?_, fun y r hr hsub => ?_⟩
  · have h1 : IntegrableOn (fun z => a + b * g z) (interior U ∩ ball x 1 ∩ Ω) :=
      (hc _ hVb).add ((hint.mono_set hVU).const_mul b)
    exact h1.congr_fun (fun z hz => (hf z hz.2).symm) hVo.measurableSet
  · have hsubΩ : ball y r ⊆ Ω := hsub.trans fun z hz => hz.2
    have hi : IntegrableOn g (ball y r) := hint.mono_set (hsub.trans hVU)
    have hic : IntegrableOn (fun _ : EucSpace d => a) (ball y r) := hc _ (hsub.trans hVb)
    have hpos : (volume : Measure (EucSpace d)) (ball y r) ≠ 0 := (measure_ball_pos volume y hr).ne'
    have hne : (volume : Measure (EucSpace d)).real (ball y r) ≠ 0 :=
      (ENNReal.toReal_pos hpos measure_ball_lt_top.ne).ne'
    have hcongr : ∫ z in ball y r, f z = ∫ z in ball y r, (a + b * g z) :=
      setIntegral_congr_fun measurableSet_ball fun z hz => hf z (hsubΩ hz)
    have hsum : ⨍ z in ball y r, f z = a + b * ⨍ z in ball y r, g z := by
      rw [setAverage_eq, setAverage_eq, hcongr, integral_add hic (hi.const_mul b), integral_const_mul,
        setIntegral_const, smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_eq_mul, smul_eq_mul]
      ring
    show f y = ⨍ z in ball y r, f z
    rw [hsum, ← hmv y r hr (hsub.trans hVU), hf y (hsubΩ (mem_ball_self hr))]

/-! ### The functions `h_R` (line 1070) -/

/-- `h_R(z) = M log(R/|z - y|)/log(R/δ)` (line 1070), the function of the proof; `y` is the centre, `M` the height on the
inner circle `|z - y| = δ`, and `R` the radius of the outer circle. -/
noncomputable def hR (y : EucSpace 2) (M δ R : ℝ) (z : EucSpace 2) : ℝ :=
  M * (Real.log (R / ‖z - y‖) / Real.log (R / δ))

/-- FILL (line 1072): off the centre `y`, `h_R` is an affine function of the Green function of the plane
(`eq:greenkernel`, `𝒢(w) = -(1/2π) log |w|`): `log(R/|z - y|) = log R + 2π 𝒢(y - z)`, so
`h_R(z) = M log R/log(R/δ) + (2π M/log(R/δ)) 𝒢(y - z)`. -/
theorem hR_eq_affine {y z : EucSpace 2} (hz : z ≠ y) {R : ℝ} (hR0 : 0 < R) (M δ : ℝ) :
    hR y M δ R z = M * Real.log R / Real.log (R / δ) +
      (2 * Real.pi * M / Real.log (R / δ)) * contGreen 2 (y - z) := by
  have hn : ‖z - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hG : contGreen 2 (y - z) = -(1 / (2 * Real.pi)) * Real.log ‖z - y‖ := by
    simp [contGreen, norm_sub_rev]
  rw [hR, hG, Real.log_div hR0.ne' hn]
  by_cases hL : Real.log (R / δ) = 0
  · simp [hL]
  · field_simp
    ring

/-- `h_R` is harmonic in the open set `Ω`, which does not contain `y` (line 1072, "`h_R` is harmonic in the annulus
`A_R`"; `Ω = A_R`). FILL: through `hR_eq_affine`, `isMVHarmonicOn_contGreen_sub` and `isMVHarmonicOn_of_eq_affine`. -/
theorem isMVHarmonicOn_hR {y : EucSpace 2} {Ω : Set (EucSpace 2)} (hΩ : IsOpen Ω) (hy : y ∉ Ω) {R : ℝ}
    (hR0 : 0 < R) (M δ : ℝ) : IsMVHarmonicOn Ω (hR y M δ R) := by
  have hG : IsMVHarmonicOn Ω (fun w => contGreen 2 (y - w)) := fun x hx =>
    NewtonShell.isMVHarmonicOn_contGreen_sub (le_refl 2) y x (fun h => hy (by rwa [mem_singleton_iff.1 h] at hx))
  exact isMVHarmonicOn_of_eq_affine hΩ hG _ _ fun z hz =>
    hR_eq_affine (fun h => hy (by rwa [h] at hz)) hR0 M δ

/-- The limit `lim_{R → ∞} h_R(x) = M` (line 1074), for `δ < |x - y|`, `δ > 0`. FILL: with `a = log |x - y|`,
`b = log δ` we have `a > b` and `h_R(x) = M (log R - a)/(log R - b) = M (1 + (b - a)/(log R - b)) → M`. -/
theorem tendsto_hR (y x : EucSpace 2) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδx : δ < ‖x - y‖) :
    Tendsto (fun R : ℝ => hR y M δ R x) atTop (𝓝 M) := by
  have hn : 0 < ‖x - y‖ := hδ.trans hδx
  have hab : Real.log δ < Real.log ‖x - y‖ := Real.log_lt_log hδ hδx
  have h0 : Tendsto (fun t : ℝ => (Real.log δ - Real.log ‖x - y‖) / (t - Real.log δ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-Real.log δ) tendsto_id
  have h1 : Tendsto (fun t : ℝ => 1 + (Real.log δ - Real.log ‖x - y‖) / (t - Real.log δ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have h2 : Tendsto (fun R : ℝ =>
      M * (1 + (Real.log δ - Real.log ‖x - y‖) / (Real.log R - Real.log δ))) atTop (𝓝 M) := by
    simpa using (tendsto_const_nhds (x := M)).mul (h1.comp Real.tendsto_log_atTop)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop ‖x - y‖] with R hRx
  have hR0 : 0 < R := hn.trans hRx
  have hlogR : Real.log ‖x - y‖ < Real.log R := Real.log_lt_log hn hRx
  have hne : Real.log R - Real.log δ ≠ 0 := (sub_pos.2 (hab.trans hlogR)).ne'
  rw [hR, Real.log_div hR0.ne' hn.ne', Real.log_div hR0.ne' hδ.ne']
  field_simp
  ring

/-! ### The annulus `A_R` and the minimum principle (lines 1072-1074) -/

/-- `u ≥ h_R` in `A_R` (lines 1072-1074): let `u ≥ 0` be lower semicontinuous and superharmonic in `ℝ²`, `y ∈ ℝ²`,
`0 < δ < R`, and `M` real with `u > M` on `𝔹̄(y, δ)`. Then `u(z) ≥ h_R(z)` for `δ < |z - y| < R`. The book's proof: `h_R` is
harmonic in `A_R = 𝔹(y, R) ∖ 𝔹̄(y, δ)` (`isMVHarmonicOn_hR`), `u ≥ h_R` on `∂A_R` since `h_R` is `M` on the inner circle
and `0` on the outer circle, and `l.minimumprinciple`(b) (`minimumPrinciple_majorize`) gives `u ≥ h_R` in `A_R`.
FILL: `A_R` is bounded and open, `u ≠ -∞` as `u ≥ 0`, `∂A_R ⊂ {|z - y| = δ} ∪ {|z - y| = R}` (a point of `∂A_R` is in
`Ā_R ⊂ {δ ≤ |z - y| ≤ R}` and not in the open set `A_R`), and `h_R` is continuous on `Ā_R`, where `|z - y| ≥ δ > 0`. -/
theorem hR_le {u : EucSpace 2 → EReal} (hu0 : ∀ z, 0 ≤ u z) (hlsc : LowerSemicontinuous u)
    (hsup : IsSuperharmonicOn (univ : Set (EucSpace 2)) u) {y : EucSpace 2} {M δ R : ℝ}
    (hδ : 0 < δ) (hδR : δ < R) (hMu : ∀ z ∈ closedBall y δ, (M : EReal) < u z) :
    ∀ z, δ < ‖z - y‖ → ‖z - y‖ < R → (hR y M δ R z : EReal) ≤ u z := by
  have hR0 : 0 < R := hδ.trans hδR
  have hL : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).2 hδR)
  set Ω : Set (EucSpace 2) := ball y R \ closedBall y δ with hΩdef
  have hΩ : IsOpen Ω := isOpen_ball.sdiff isClosed_closedBall
  have hbdd : Bornology.IsBounded Ω := Metric.isBounded_ball.subset sdiff_subset
  have hyΩ : y ∉ Ω := fun h => h.2 (mem_closedBall_self hδ.le)
  have hmemΩ : ∀ z, z ∈ Ω ↔ δ < ‖z - y‖ ∧ ‖z - y‖ < R := fun z => by
    simp [hΩdef, mem_ball, mem_closedBall, dist_eq_norm, and_comm]
  -- the closure of `A_R` lies in `{δ ≤ |z - y| ≤ R}`
  have hcl : closure Ω ⊆ {z | δ ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ R} := by
    refine closure_minimal (fun z hz => ?_) ?_
    · exact ⟨((hmemΩ z).1 hz).1.le, ((hmemΩ z).1 hz).2.le⟩
    · have hcont : Continuous fun z : EucSpace 2 => ‖z - y‖ := continuous_norm.comp (continuous_id.sub continuous_const)
      exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hhc : ContinuousOn (hR y M δ R) (closure Ω) := by
    have hcont : Continuous fun z : EucSpace 2 => ‖z - y‖ := continuous_norm.comp (continuous_id.sub continuous_const)
    have h1 : ContinuousOn (fun z : EucSpace 2 => Real.log (R / ‖z - y‖)) (closure Ω) := by
      refine ContinuousOn.log (continuousOn_const.div hcont.continuousOn fun z hz => ?_) fun z hz => ?_
      · exact (hδ.trans_le (hcl hz).1).ne'
      · exact (div_pos hR0 (hδ.trans_le (hcl hz).1)).ne'
    exact continuousOn_const.mul (h1.div_const _)
  have hbot : ∀ z ∈ closure Ω, u z ≠ ⊥ := fun z _ => (EReal.bot_lt_zero.trans_le (hu0 z)).ne'
  have hmain := minimumPrinciple_majorize (d := 2) (by norm_num) hbdd hΩ hbot (hlsc.lowerSemicontinuousOn _)
    (hsup.mono (subset_univ _)) (isMVHarmonicOn_hR hΩ hyΩ hR0 M δ) hhc ?_
  · intro z hz1 hz2
    exact hmain z (subset_closure ((hmemΩ z).2 ⟨hz1, hz2⟩))
  · intro z hz
    have hzcl := hcl (frontier_subset_closure hz)
    have hzΩ : z ∉ Ω := by
      rw [frontier, hΩ.interior_eq] at hz
      exact hz.2
    rw [hmemΩ] at hzΩ
    by_cases hzR : ‖z - y‖ = R
    · have h0 : hR y M δ R z = 0 := by
        rw [hR, hzR, div_self hR0.ne', Real.log_one]
        simp
      rw [h0]
      simpa using hu0 z
    · have hzδ : ‖z - y‖ = δ := by
        by_contra hne
        exact hzΩ ⟨lt_of_le_of_ne hzcl.1 (Ne.symm hne), lt_of_le_of_ne hzcl.2 hzR⟩
      have hM' : hR y M δ R z = M := by
        rw [hR, hzδ, div_self hL.ne', mul_one]
      rw [hM']
      exact (hMu z (by rw [mem_closedBall, dist_eq_norm, hzδ])).le

/-! ### Lower semicontinuity: `u > M` on `𝔹̄(y, δ)` (lines 1067-1068) -/

/-- Lines 1067-1068, "By lower semicontinuity, there exists `0 < δ < |x - y|` such that `u > M` on `𝔹̄(y, δ)`".
FILL: lower semicontinuity at `y` gives `ε > 0` with `u > M` on `𝔹(y, ε)`, and `δ = min (ε/2) (|x - y|/2)`. -/
theorem exists_closedBall_lt {u : EucSpace 2 → EReal} (hlsc : LowerSemicontinuous u) {x y : EucSpace 2}
    (hxy : x ≠ y) {M : ℝ} (hM : (M : EReal) < u y) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ‖x - y‖ ∧ ∀ z ∈ closedBall y δ, (M : EReal) < u z := by
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (hlsc y M hM)
  have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  refine ⟨min (ε / 2) (‖x - y‖ / 2), lt_min (half_pos hε) (half_pos hn),
    (min_le_right _ _).trans_lt (half_lt_self hn), fun z hz => hεsub ?_⟩
  exact closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε)) hz

/-! ### The proof (lines 1066-1076) -/

/-- Lines 1066-1074: let `u ≥ 0` be lower semicontinuous and superharmonic in `ℝ²`, `x ≠ y` and `M` a real number with
`M < u(y)` (the book takes `0 ≤ M < u(y)`; the argument does not use `0 ≤ M`). Then `u(x) ≥ M`. The book's proof:
`0 < δ < |x - y|` with `u > M` on `𝔹̄(y, δ)` (`exists_closedBall_lt`); for `R > |x - y|`, `u ≥ h_R` in `A_R ∋ x`
(`hR_le`), so `u(x) ≥ lim_{R → ∞} h_R(x) = M` (`tendsto_hR`; FILL: `le_of_tendsto` in `[-∞, +∞]`, the embedding of `ℝ`
being continuous). -/
theorem ge_of_lsc {u : EucSpace 2 → EReal} (hu0 : ∀ z, 0 ≤ u z) (hlsc : LowerSemicontinuous u)
    (hsup : IsSuperharmonicOn (univ : Set (EucSpace 2)) u) {x y : EucSpace 2} (hxy : x ≠ y) {M : ℝ}
    (hMy : (M : EReal) < u y) : (M : EReal) ≤ u x := by
  obtain ⟨δ, hδ, hδx, hMu⟩ := exists_closedBall_lt hlsc hxy hMy
  have hlim : Tendsto (fun R : ℝ => (hR y M δ R x : EReal)) atTop (𝓝 (M : EReal)) :=
    (continuous_coe_real_ereal.tendsto M).comp (tendsto_hR y x M hδ hδx)
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop ‖x - y‖] with R hR
  exact hR_le hu0 hlsc hsup hδ (hδx.trans hR) hMu x hδx hR

/-- Lines 1066, 1074, "Letting `M ↑ u(y)` gives `u(x) ≥ u(y)`": for `x ≠ y`, `u(y) ≤ u(x)`. FILL: if `u(x) < u(y)`
there is a real `M` with `u(x) < M < u(y)` (`EReal.lt_iff_exists_real_btwn`), so `M ≤ u(x)` by `ge_of_lsc`, a
contradiction. (The case `u(y) = 0`, line 1066, is the case with no such `M`, `u(x) ≥ 0 = u(y)`, and `u(x) ≥ 0` is why
a real `M` with `u(x) < M` is positive, as in the book's `0 ≤ M`.) -/
theorem le_of_lsc {u : EucSpace 2 → EReal} (hu0 : ∀ z, 0 ≤ u z) (hlsc : LowerSemicontinuous u)
    (hsup : IsSuperharmonicOn (univ : Set (EucSpace 2)) u) {x y : EucSpace 2} (hxy : x ≠ y) : u y ≤ u x := by
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hxM, hMy⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  exact absurd (ge_of_lsc hu0 hlsc hsup hxy hMy) (not_le.2 hxM)

/-- `l.superharmonic-nonnegative-two-dimensions` for lower semicontinuous `u` (line 1074, "and by symmetry
`u(x) = u(y)`"): a nonnegative lower semicontinuous superharmonic function on `ℝ²` takes the same value at every pair
of points. -/
theorem eq_of_lsc {u : EucSpace 2 → EReal} (hu0 : ∀ z, 0 ≤ u z) (hlsc : LowerSemicontinuous u)
    (hsup : IsSuperharmonicOn (univ : Set (EucSpace 2)) u) (x y : EucSpace 2) : u x = u y := by
  by_cases hxy : x = y
  · rw [hxy]
  · exact le_antisymm (le_of_lsc hu0 hlsc hsup (Ne.symm hxy)) (le_of_lsc hu0 hlsc hsup hxy)

/-- Lines 1074-1075, "The common value is finite because `u` is locally integrable": a nonnegative lower
semicontinuous superharmonic function on `ℝ²` is a real constant `c ≥ 0`. FILL: if the
common value were `+∞`, then `u ≡ +∞`, but superharmonicity at `0` gives a neighbourhood `W` of `0` with `u ∈ L¹(W)`
(`IsEL1On`: `u` is finite almost everywhere on `W`), and `W` has positive measure. The common value is not `-∞`
as `u ≥ 0`. -/
theorem exists_eq_const_of_lsc {u : EucSpace 2 → EReal} (hu0 : ∀ z, 0 ≤ u z) (hlsc : LowerSemicontinuous u)
    (hsup : IsSuperharmonicOn (univ : Set (EucSpace 2)) u) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, u x = c := by
  have hbot : u 0 ≠ ⊥ := (EReal.bot_lt_zero.trans_le (hu0 0)).ne'
  have htop : u 0 ≠ ⊤ := by
    intro htop
    obtain ⟨W, hW, hL, -⟩ := hsup.2 0 (mem_univ _)
    have hall : ∀ᵐ z ∂(volume.restrict W), False := by
      filter_upwards [hL.1] with z hz
      rw [eq_of_lsc hu0 hlsc hsup z 0, htop] at hz
      exact hz.1 rfl
    have hzero : (volume : Measure (EucSpace 2)).restrict W = 0 := by
      rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
      exact hall
    rw [Measure.restrict_eq_zero] at hzero
    exact (Measure.measure_pos_of_mem_nhds volume hW).ne' hzero
  refine ⟨(u 0).toReal, ?_, fun x => ?_⟩
  · have h0 : ((0 : ℝ) : EReal) ≤ ((u 0).toReal : EReal) := by
      rw [EReal.coe_toReal htop hbot]
      simpa using hu0 0
    exact EReal.coe_le_coe_iff.1 h0
  · rw [EReal.coe_toReal htop hbot]
    exact eq_of_lsc hu0 hlsc hsup x 0

/-- `l.superharmonic-nonnegative-two-dimensions` (lines 1057-1076): if `u ≥ 0` is superharmonic in `ℝ²`, then `u` is
a real constant almost everywhere. Lines 1062-1065: the lower semicontinuous representative `ũ = tildeU univ u` of
`t.lscrepresentative`(b) is lower semicontinuous and superharmonic in `ℝ²` and equals `u` almost everywhere; FILL:
`ũ ≥ 0`, since `ũ(x) ≥ Avg_1 u(x) ≥ 0` (`le_tildeU`, `u ≥ 0`). Then `exists_eq_const_of_lsc` (lines 1066-1075) for `ũ`
gives a real `c` with `ũ ≡ c`, so `u = c` almost everywhere. -/
theorem exists_ae_eq_const {u : EucSpace 2 → EReal} (hu0 : ∀ z, 0 ≤ u z)
    (hsup : IsSuperharmonicOn (univ : Set (EucSpace 2)) u) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure (EucSpace 2)), u x = c := by
  have hd : 1 ≤ 2 := by norm_num
  have hlsc := LscRepresentativeThm.lowerSemicontinuous_tildeU hd isOpen_univ hsup
  have hsh := LscRepresentativeThm.isSuperharmonicOn_tildeU hd isOpen_univ hsup
  have h0 : ∀ z, 0 ≤ LscRepresentativeThm.tildeU univ u z := fun z => by
    refine le_trans ?_ (LscRepresentativeThm.le_tildeU one_pos (subset_univ _))
    have hnn : 0 ≤ eBallAvg u z 1 := by
      unfold eBallAvg
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (setIntegral_nonneg measurableSet_ball fun y _ => EReal.toReal_nonneg (hu0 y))
    exact_mod_cast hnn
  obtain ⟨c, -, hc⟩ := exists_eq_const_of_lsc h0 hlsc hsh
  refine ⟨c, ?_⟩
  have hae := LscRepresentativeThm.tildeU_ae_eq hd isOpen_univ hsup
  rw [Measure.restrict_univ] at hae
  filter_upwards [hae] with y hy
  rw [← hy, hc y]

end LaplacianGrowth.Continuum.NonnegTwoDim
