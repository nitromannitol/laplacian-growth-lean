import LaplacianGrowth.Continuum.BallPotential
import LaplacianGrowth.Continuum.DiscontinuousExample
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# An example for quadratic growth (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Exercise `x.counterexamplequadraticgrowth` (line 2615): for `d ≥ 2` there is a nonnegative continuous `f` on `𝔹(0, 2)`
with `f(0) = 0` and `f - |x|²` superharmonic which is not at most `100|x|²` on `𝔹(0, 1)`. The printed solution
(`chapter-solutions.tex` lines 1050-1076) is followed step by step; `𝐞` is the first basis vector `𝐞_1` and `x_1` is
`⟨x, 𝐞⟩`. Map of the Lean names to the solution:

* Lines 1051-1056, `g(x) = d ω_d (𝒢(x + 𝐞_1) - 𝒢(𝐞_1)) + x_1`: `exampleG`.
* Lines 1057-1058, "By Corollary `c.greensuperharmonic`, `g` is superharmonic, since the added affine function is
  harmonic": `isSuperharmonicOn_exampleG` (`NewtonShell.isSuperharmonicOn_contGreen_sub` for the pole `-𝐞_1`,
  `isMVHarmonicOn_affine`, `isSuperharmonicOn_const_mul_add_harmonic`). `g` has the value `+∞` at the pole.
* Line 1058, "`g(0) = 0`": in `exampleT_zero`. Line 1059, "`g(x) → +∞` as `x → -𝐞_1`": `eventually_le_exampleG`
  (`BallGreenContinuous.tendsto_contGreen_nhdsNE_zero`).
* Lines 1059-1061, "by `eq:greenkernel` the function `t ↦ d ω_d 𝒢(√t 𝐞_1)` has derivative `-(1/2) t^{-d/2}` for
  `t > 0`, so it is convex": `scaledProfile`, `mul_contGreen_eq_scaledProfile`, `hasDerivAt_scaledProfile`,
  `convexOn_scaledProfile`.
* Lines 1061-1067, "Its tangent line at `t = 1`, evaluated at `t = |x + 𝐞_1|²`, gives `g(x) ≥ -(1/2)(|x + 𝐞_1|² - 1)
  + x_1 = -(1/2)|x|²`": `scaledProfile_tangent`, `neg_half_sq_le_exampleG`.
* Line 1069, `f(x) = |x|² + min{101, g(x)}`: `exampleT` is `min{101, g}`, with the value `101` at the pole.
* Lines 1069-1070, "The truncation at `101` makes `f` finite and continuous, also at `-𝐞_1`": `continuous_exampleT`.
* Lines 1070-1071, "by the lower bound `f(x) ≥ |x|²/2` and `f(0) = 0`": `neg_half_sq_le_exampleT`, `exampleT_zero`.
* Lines 1071-1072, "Since the minimum of two superharmonic functions is superharmonic, `f(x) - |x|²` is
  superharmonic": `isSuperharmonicOn_min_const` (the minimum of a superharmonic function and a constant),
  `isSuperharmonicOn_exampleT`.
* Lines 1073-1075, "For sufficiently small `0 < s < 1`, the point `x = -(1 - s)𝐞_1` lies in the unit ball and
  satisfies `g(x) ≥ 101`, hence `f(x) = |x|² + 101 > 100|x|²`": in `exists_quadratic_growth_example`.

FILL (steps the solution leaves to the reader): the ball average of an affine function is its value at the centre
(`setIntegral_ball_inner_sub`, by the symmetry `y ↦ 2a - y` of the ball); a nonnegative multiple of a superharmonic
function plus a harmonic function is superharmonic; the minimum of a superharmonic function and a constant is
superharmonic.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesPotentials

open LaplacianGrowth.ContGreenCalculus LaplacianGrowth.BallGreenContinuous LaplacianGrowth.Continuum.NewtonShell

variable {d : ℕ}

/-! ### The function `t ↦ d ω_d 𝒢(√t 𝐞_1)` (solution lines 1059-1067) -/

/-- The function `t ↦ d ω_d 𝒢(√t 𝐞_1)` of solution line 1060, by `eq:greenkernel`: `-(1/2) log t` for `d = 2` and
`t^{(2-d)/2}/(d - 2)` for `d ≥ 3`. -/
noncomputable def scaledProfile (d : ℕ) (t : ℝ) : ℝ :=
  if d = 2 then -(1 / 2) * Real.log t else 1 / ((d : ℝ) - 2) * t ^ ((2 - (d : ℝ)) / 2)

/-- `d ω_d 𝒢(w)` is `scaledProfile` at `t = |w|²` (`eq:greenkernel`, with `ω_2 = π` and `a_d d ω_d = 1/(d - 2)`). -/
theorem mul_contGreen_eq_scaledProfile (hd : 2 ≤ d) {w : EucSpace d} (hw : w ≠ 0) :
    (d * unitBallVolume d) * contGreen d w = scaledProfile d (‖w‖ ^ 2) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  unfold scaledProfile contGreen
  by_cases h : d = 2
  · rw [if_pos h, if_pos h]
    subst h
    rw [BallPotential.unitBallVolume_two, Real.log_pow]
    push_cast
    have h1 : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := mul_one_div_cancel (by positivity)
    linear_combination (-Real.log ‖w‖) * h1
  · rw [if_neg h, if_neg h]
    have hK := BallPotential.greenConstAd_mul (by omega : 3 ≤ d)
    have hpow : (‖w‖ ^ 2) ^ ((2 - (d : ℝ)) / 2) = ‖w‖ ^ (2 - (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
      congr 1
      push_cast
      ring
    rw [hpow, ← hK]
    ring

/-- Solution lines 1060-1061: the function `t ↦ d ω_d 𝒢(√t 𝐞_1)` has derivative `-(1/2) t^{-d/2}` for `t > 0`. -/
theorem hasDerivAt_scaledProfile (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (scaledProfile d) (-(1 / 2) * t ^ (-(d : ℝ) / 2)) t := by
  by_cases h : d = 2
  · have hfun : scaledProfile d = fun t => -(1 / 2) * Real.log t := by
      funext s
      unfold scaledProfile
      rw [if_pos h]
    rw [hfun]
    have h1 := (Real.hasDerivAt_log ht.ne').const_mul (-(1 / 2 : ℝ))
    refine h1.congr_deriv ?_
    have he : -(d : ℝ) / 2 = -1 := by
      rw [h]
      norm_num
    rw [he, Real.rpow_neg_one]
  · have hfun : scaledProfile d = fun t => 1 / ((d : ℝ) - 2) * t ^ ((2 - (d : ℝ)) / 2) := by
      funext s
      unfold scaledProfile
      rw [if_neg h]
    rw [hfun]
    have hdm : (d : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
      linarith
    have h1 := (Real.hasDerivAt_rpow_const (p := (2 - (d : ℝ)) / 2) (Or.inl ht.ne')).const_mul (1 / ((d : ℝ) - 2))
    refine h1.congr_deriv ?_
    have hp : (2 - (d : ℝ)) / 2 - 1 = -(d : ℝ) / 2 := by ring
    have hcoef : 1 / ((d : ℝ) - 2) * ((2 - (d : ℝ)) / 2) = -(1 / 2) := by
      rw [div_mul_div_comm, one_mul, div_eq_iff (mul_ne_zero hdm two_ne_zero)]
      ring
    rw [hp, ← mul_assoc, hcoef]

/-- Solution line 1061, "so it is convex": the derivative `-(1/2) t^{-d/2}` is increasing on `(0, ∞)`. -/
theorem convexOn_scaledProfile (hd : 2 ≤ d) : ConvexOn ℝ (Ioi (0 : ℝ)) (scaledProfile d) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (fun t ht => (hasDerivAt_scaledProfile hd ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun t ht => (hasDerivAt_scaledProfile hd ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro s hs t ht hst
    have hs0 : 0 < s := hs
    have ht0 : 0 < t := ht
    rw [(hasDerivAt_scaledProfile hd hs0).deriv, (hasDerivAt_scaledProfile hd ht0).deriv]
    have hq : -(d : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have := Real.rpow_le_rpow_of_nonpos hs0 hst hq
    linarith

/-- Solution lines 1061-1062, the tangent line at `t = 1` of the convex function `t ↦ d ω_d 𝒢(√t 𝐞_1)`, whose
derivative at `1` is `-1/2`, lies below it. -/
theorem scaledProfile_tangent (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    scaledProfile d 1 - 1 / 2 * (t - 1) ≤ scaledProfile d t := by
  have h1 : HasDerivAt (scaledProfile d) (-(1 / 2)) 1 := by
    have h := hasDerivAt_scaledProfile hd (t := 1) one_pos
    rwa [Real.one_rpow, mul_one] at h
  have hc := convexOn_scaledProfile hd
  have h1m : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.2 one_pos
  have htm : t ∈ Ioi (0 : ℝ) := mem_Ioi.2 ht
  rcases lt_trichotomy t 1 with hlt | heq | hgt
  · have h := hc.slope_le_of_hasDerivAt htm h1m hlt h1
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at h
    linarith
  · rw [heq]
    linarith
  · have h := hc.le_slope_of_hasDerivAt h1m htm hgt h1
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at h
    linarith

/-! ### FILL: affine functions are harmonic; superharmonic functions under two operations -/

/-- FILL: the integral over a ball of `y ↦ ⟨y - a, e⟩`, `a` the centre, is `0` (the symmetry `y ↦ 2a - y` of the ball
changes the sign of the integrand). -/
theorem setIntegral_ball_inner_sub (a e : EucSpace d) (r : ℝ) : ∫ y in ball a r, (inner ℝ (y - a) e : ℝ) = 0 := by
  have h1 : ∫ y, (ball a r).indicator (fun y : EucSpace d => (inner ℝ (y - a) e : ℝ)) y =
      ∫ y in ball a r, (inner ℝ (y - a) e : ℝ) := integral_indicator measurableSet_ball
  have h2 : ∫ y, (ball a r).indicator (fun y : EucSpace d => (inner ℝ (y - a) e : ℝ)) (a + a - y) =
      ∫ y, (ball a r).indicator (fun y : EucSpace d => (inner ℝ (y - a) e : ℝ)) y :=
    integral_sub_left_eq_self (fun y => (ball a r).indicator (fun y : EucSpace d => (inner ℝ (y - a) e : ℝ)) y)
      volume (a + a)
  have h3 : ∀ y : EucSpace d, (ball a r).indicator (fun y : EucSpace d => (inner ℝ (y - a) e : ℝ)) (a + a - y) =
      -(ball a r).indicator (fun y : EucSpace d => (inner ℝ (y - a) e : ℝ)) y := by
    intro y
    have hv : a + a - y - a = -(y - a) := by abel
    have hmem : a + a - y ∈ ball a r ↔ y ∈ ball a r := by
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, hv, norm_neg]
    by_cases hy : y ∈ ball a r
    · rw [indicator_of_mem (hmem.2 hy), indicator_of_mem hy, hv, inner_neg_left]
    · rw [indicator_of_notMem (fun h => hy (hmem.1 h)), indicator_of_notMem hy, neg_zero]
  simp_rw [h3] at h2
  rw [integral_neg] at h2
  rw [← h1]
  linarith

/-- "The added affine function is harmonic" (solution line 1058; FILL): `x ↦ k + ⟨x, e⟩` has the mean value property
on every ball, `setIntegral_ball_inner_sub`. -/
theorem isMVHarmonicOn_affine (k : ℝ) (e : EucSpace d) :
    IsMVHarmonicOn (univ : Set (EucSpace d)) (fun x => k + (inner ℝ x e : ℝ)) := by
  intro x _
  have hcont : Continuous fun y : EucSpace d => k + (inner ℝ y e : ℝ) :=
    continuous_const.add (continuous_id.inner continuous_const)
  refine ⟨ball x 1, ball_mem_nhds x one_pos,
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall x 1)).mono_set ball_subset_closedBall, ?_⟩
  intro a r hr _
  have hpos : 0 < volume.real (ball a r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume a hr).ne' measure_ball_lt_top.ne
  have hcont2 : Continuous fun y : EucSpace d => (inner ℝ (y - a) e : ℝ) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hI2 : IntegrableOn (fun y : EucSpace d => (inner ℝ (y - a) e : ℝ)) (ball a r) :=
    (hcont2.continuousOn.integrableOn_compact (isCompact_closedBall a r)).mono_set ball_subset_closedBall
  have hI1 : IntegrableOn (fun _ : EucSpace d => k + (inner ℝ a e : ℝ)) (ball a r) :=
    integrableOn_const measure_ball_lt_top.ne
  have hInt : ∫ y in ball a r, (k + (inner ℝ y e : ℝ)) = volume.real (ball a r) * (k + inner ℝ a e) :=
    calc ∫ y in ball a r, (k + (inner ℝ y e : ℝ))
        = ∫ y in ball a r, ((k + inner ℝ a e) + (inner ℝ (y - a) e : ℝ)) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          show k + (inner ℝ y e : ℝ) = (k + inner ℝ a e) + (inner ℝ (y - a) e : ℝ)
          rw [inner_sub_left]
          ring
      _ = volume.real (ball a r) * (k + inner ℝ a e) := by
          rw [integral_add hI1 hI2, setIntegral_const,
            setIntegral_ball_inner_sub, smul_eq_mul, add_zero]
  show k + (inner ℝ a e : ℝ) = ⨍ z in ball a r, (k + (inner ℝ z e : ℝ))
  rw [setAverage_eq, hInt, smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

/-- FILL (solution lines 1057-1058, "superharmonic, since the added affine function is harmonic"): if `u` is
superharmonic on `Ω`, `c ≥ 0` and `h` is harmonic on `Ω`, then `c u + h` is superharmonic on `Ω`; `v` is any function
with `v = +∞` where `u = +∞` and `v = c u + h` elsewhere. -/
theorem isSuperharmonicOn_const_mul_add_harmonic {Ω : Set (EucSpace d)} {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) {c : ℝ} (hc : 0 ≤ c) {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn Ω h)
    {v : EucSpace d → EReal} (hvtop : ∀ x, u x = ⊤ → v x = ⊤)
    (hv : ∀ x, u x ≠ ⊤ → v x = ((c * (u x).toReal + h x : ℝ) : EReal)) : IsSuperharmonicOn Ω v := by
  refine ⟨fun x _ => ?_, fun z hz => ?_⟩
  · by_cases hx : u x = ⊤
    · rw [hvtop x hx]
      simp
    · rw [hv x hx]
      exact EReal.coe_ne_bot _
  · obtain ⟨W, hW, ⟨hfin, hint⟩, hmv⟩ := hu.2 z hz
    obtain ⟨U, hU, hhint, hhmv⟩ := hh z hz
    have hfin' : ∀ᵐ y ∂volume.restrict (W ∩ U), u y ≠ ⊤ ∧ u y ≠ ⊥ :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hfin
    refine ⟨W ∩ U, Filter.inter_mem hW hU, ⟨?_, ?_⟩, ?_⟩
    · filter_upwards [hfin'] with y hy
      rw [hv y hy.1]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    · have hI : IntegrableOn (fun y => c * (u y).toReal + h y) (W ∩ U) :=
        ((hint.mono_set inter_subset_left).const_mul c).add (hhint.mono_set inter_subset_right)
      refine hI.congr ?_
      filter_upwards [hfin'] with y hy
      rw [hv y hy.1, EReal.toReal_coe]
    · intro a r hr hsub
      have hsubW : ball a r ⊆ W := hsub.trans inter_subset_left
      have hsubU : ball a r ⊆ U := hsub.trans inter_subset_right
      have h0 := hmv a r hr hsubW
      have hIu : IntegrableOn (fun y => (u y).toReal) (ball a r) := hint.mono_set hsubW
      have hIh : IntegrableOn h (ball a r) := hhint.mono_set hsubU
      have havg : eBallAvg v a r = c * eBallAvg u a r + h a := by
        have hae : ∀ᵐ y ∂volume.restrict (ball a r), (v y).toReal = c * (u y).toReal + h y := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubW hfin] with y hy
          rw [hv y hy.1, EReal.toReal_coe]
        unfold eBallAvg
        rw [hhmv a r hr hsubU]
        simp only [setAverage_eq, smul_eq_mul]
        rw [integral_congr_ae hae, integral_add (hIu.const_mul c) hIh, integral_const_mul]
        ring
      by_cases htop : u a = ⊤
      · rw [hvtop a htop]
        exact le_top
      · have hbot : u a ≠ ⊥ := by
          intro hb
          rw [hb] at h0
          exact EReal.coe_ne_bot _ (le_bot_iff.1 h0)
        have h0' : eBallAvg u a r ≤ (u a).toReal :=
          EReal.coe_le_coe_iff.1 (by rw [EReal.coe_toReal htop hbot]; exact h0)
        rw [hv a htop, havg]
        exact EReal.coe_le_coe_iff.2 (by linarith [mul_le_mul_of_nonneg_left h0' hc])

/-- FILL (solution lines 1071-1072, "the minimum of two superharmonic functions is superharmonic", for a
superharmonic function and a constant): if `u` is superharmonic on `Ω`, then `min{M, u}` is superharmonic on `Ω`;
`w` is the real function equal to `M` where `u = +∞` and to `min{M, u}` elsewhere. For a ball of the neighbourhood,
`Avg_r w(a) ≤ M` since `w ≤ M`, and `Avg_r w(a) ≤ Avg_r u(a) ≤ u(a)` since `w ≤ u`. -/
theorem isSuperharmonicOn_min_const {Ω : Set (EucSpace d)} {u : EucSpace d → EReal} (hu : IsSuperharmonicOn Ω u)
    (M : ℝ) {w : EucSpace d → ℝ} (hwtop : ∀ x, u x = ⊤ → w x = M)
    (hw : ∀ x, u x ≠ ⊤ → w x = min M (u x).toReal) : IsSuperharmonicOn Ω (fun x => (w x : EReal)) := by
  have hwM : ∀ x, w x ≤ M := fun x => by
    by_cases hx : u x = ⊤
    · rw [hwtop x hx]
    · rw [hw x hx]
      exact min_le_left _ _
  refine ⟨fun x _ => EReal.coe_ne_bot _, fun z hz => ?_⟩
  obtain ⟨W, hW, ⟨hfin, hint⟩, hmv⟩ := hu.2 z hz
  have hsubW : W ∩ ball z 1 ⊆ W := inter_subset_left
  have hfinV : volume (W ∩ ball z 1) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  have hae : ∀ᵐ y ∂volume.restrict W, w y = min M (u y).toReal := by
    filter_upwards [hfin] with y hy using hw y hy.1
  have hI : IntegrableOn w (W ∩ ball z 1) := by
    have h1 : IntegrableOn (fun y => min M (u y).toReal) (W ∩ ball z 1) :=
      Integrable.inf (integrableOn_const hfinV) (hint.mono_set hsubW)
    exact h1.congr ((ae_restrict_of_ae_restrict_of_subset hsubW hae).mono fun y hy => hy.symm)
  refine ⟨W ∩ ball z 1, Filter.inter_mem hW (ball_mem_nhds z one_pos),
    ⟨Eventually.of_forall fun y => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, ?_⟩
  · simpa only [EReal.toReal_coe] using hI
  · intro a r hr hsub
    have hsubW' : ball a r ⊆ W := hsub.trans hsubW
    have h0 := hmv a r hr hsubW'
    have hIw : IntegrableOn w (ball a r) := hI.mono_set hsub
    have hIu : IntegrableOn (fun y => (u y).toReal) (ball a r) := hint.mono_set hsubW'
    have hM : ⨍ y in ball a r, w y ≤ M := by
      have h1 := DiscontinuousExample.setAverage_mono_ae hIw
        (integrableOn_const measure_ball_lt_top.ne : IntegrableOn (fun _ => M) (ball a r))
        (Eventually.of_forall hwM)
      rwa [setAverage_const (Metric.measure_ball_pos volume a hr).ne' measure_ball_lt_top.ne] at h1
    simp only [eBallAvg, EReal.toReal_coe]
    refine EReal.coe_le_coe_iff.2 ?_
    by_cases htop : u a = ⊤
    · rw [hwtop a htop]
      exact hM
    · have hbot : u a ≠ ⊥ := by
        intro hb
        rw [hb] at h0
        exact EReal.coe_ne_bot _ (le_bot_iff.1 h0)
      have h0' : ⨍ y in ball a r, (u y).toReal ≤ (u a).toReal :=
        EReal.coe_le_coe_iff.1 (by rw [EReal.coe_toReal htop hbot]; exact h0)
      rw [hw a htop]
      refine le_min hM (le_trans (DiscontinuousExample.setAverage_mono_ae hIw hIu ?_) h0')
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubW' hae] with y hy
      rw [hy]
      exact min_le_right _ _

/-! ### The functions `g` and `min{101, g}` of the solution -/

section Example

open scoped Classical

/-- Solution lines 1051-1056: `g(x) = d ω_d (𝒢(x + 𝐞) - 𝒢(𝐞)) + ⟨x, 𝐞⟩` (`𝐞 = 𝐞_1`, `⟨x, 𝐞_1⟩ = x_1`), the real
expression; the book's value at the pole `x = -𝐞` is `+∞`. -/
noncomputable def exampleG (d : ℕ) (e x : EucSpace d) : ℝ :=
  (d * unitBallVolume d) * (contGreen d (x + e) - contGreen d e) + inner ℝ x e

/-- Solution line 1069: `min{101, g(x)}`, with the value `101` at the pole `x = -𝐞` where `g = +∞`; the function of
the solution is `f(x) = |x|² + min{101, g(x)}`. -/
noncomputable def exampleT (d : ℕ) (e x : EucSpace d) : ℝ :=
  if x = -e then 101 else min 101 (exampleG d e x)

variable {e : EucSpace d}

theorem add_ne_zero_of_ne_neg {x : EucSpace d} (hx : x ≠ -e) : x + e ≠ 0 :=
  fun h => hx (eq_neg_of_add_eq_zero_left h)

theorem ne_zero_of_norm_eq_one (he : ‖e‖ = 1) : e ≠ 0 := by
  intro h
  rw [h, norm_zero] at he
  exact zero_ne_one he

/-- Solution lines 1057-1058: "By Corollary `c.greensuperharmonic`, `g` is superharmonic, since the added affine
function is harmonic" (`g = +∞` at the pole `-𝐞`). -/
theorem isSuperharmonicOn_exampleG (hd : 2 ≤ d) (e : EucSpace d) :
    IsSuperharmonicOn (univ : Set (EucSpace d))
      (fun x : EucSpace d => if x = -e then (⊤ : EReal) else ((exampleG d e x : ℝ) : EReal)) := by
  have h0 : IsSuperharmonicOn (univ : Set (EucSpace d))
      (fun y : EucSpace d => if y = -e then (⊤ : EReal) else ((contGreen d (-e - y) : ℝ) : EReal)) :=
    isSuperharmonicOn_contGreen_sub hd (-e) (if_pos rfl) (fun y hy => if_neg hy)
  have hc : 0 ≤ (d : ℝ) * unitBallVolume d := mul_nonneg (Nat.cast_nonneg d) (GreenContinuum.unitBallVolume_pos d).le
  refine isSuperharmonicOn_const_mul_add_harmonic h0 hc
    (isMVHarmonicOn_affine (-((d * unitBallVolume d) * contGreen d e)) e) (fun x hx => ?_) (fun x hx => ?_)
  · by_cases h : x = -e
    · exact if_pos h
    · have hx' : (if x = -e then (⊤ : EReal) else ((contGreen d (-e - x) : ℝ) : EReal)) = ⊤ := hx
      rw [if_neg h] at hx'
      exact absurd hx' (EReal.coe_ne_top _)
  · have h : x ≠ -e := fun h => hx (if_pos h)
    show (if x = -e then (⊤ : EReal) else ((exampleG d e x : ℝ) : EReal)) =
      ((((d : ℝ) * unitBallVolume d) *
          (if x = -e then (⊤ : EReal) else ((contGreen d (-e - x) : ℝ) : EReal)).toReal +
        (-((d * unitBallVolume d) * contGreen d e) + inner ℝ x e) : ℝ) : EReal)
    rw [if_neg h, if_neg h, EReal.toReal_coe]
    have hneg : -e - x = -(x + e) := by abel
    have hG : contGreen d (-e - x) = contGreen d (x + e) :=
      contGreen_congr_norm (by rw [hneg, norm_neg])
    rw [hG]
    unfold exampleG
    congr 1
    ring

/-- Solution line 1059: "`g(x) → +∞` as `x → -𝐞_1`": `g ≥ M` on a punctured neighbourhood of `-𝐞`, for every `M`
(`𝒢 → +∞` at `0`, and `⟨x, 𝐞⟩ ≥ -2` on `𝔹(-𝐞, 1)`). -/
theorem eventually_le_exampleG (hd : 2 ≤ d) (he : ‖e‖ = 1) (M : ℝ) : ∀ᶠ x in 𝓝[≠] (-e), M ≤ exampleG d e x := by
  have hc : 0 < (d : ℝ) * unitBallVolume d :=
    mul_pos (Nat.cast_pos.2 (by omega)) (GreenContinuum.unitBallVolume_pos d)
  have hsub : Tendsto (fun x : EucSpace d => x + e) (𝓝[≠] (-e)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : EucSpace d => x + e) (𝓝 (-e)) (𝓝 (-e + e)) :=
        (continuous_id.add continuous_const).tendsto (-e)
      rw [neg_add_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using add_ne_zero_of_ne_neg hx
  have hbig := tendsto_atTop.1 ((tendsto_contGreen_nhdsNE_zero hd).comp hsub)
    ((M + 2) / ((d : ℝ) * unitBallVolume d) + contGreen d e)
  have hball : ∀ᶠ x in 𝓝[≠] (-e), x ∈ ball (-e) 1 := nhdsWithin_le_nhds (ball_mem_nhds _ one_pos)
  filter_upwards [hbig, hball] with x hx hxb
  have hxn : ‖x‖ < 2 := by
    rw [mem_ball, dist_eq_norm] at hxb
    have h1 : ‖x‖ ≤ ‖x - -e‖ + ‖-e‖ := by
      have := norm_add_le (x - -e) (-e)
      rwa [sub_add_cancel] at this
    rw [norm_neg, he] at h1
    linarith
  have hin : -‖x‖ ≤ (inner ℝ x e : ℝ) := by
    have := abs_real_inner_le_norm x e
    rw [he, mul_one] at this
    exact (abs_le.1 this).1
  have h1 : (M + 2) / ((d : ℝ) * unitBallVolume d) ≤ contGreen d (x + e) - contGreen d e := by
    have h := hx
    simp only [Function.comp_apply] at h
    linarith
  have h2 := (div_le_iff₀' hc).1 h1
  unfold exampleG
  linarith

/-- Solution lines 1061-1067: "Its tangent line at `t = 1`, evaluated at `t = |x + 𝐞_1|²`, gives
`g(x) ≥ -(1/2)(|x + 𝐞_1|² - 1) + x_1 = -(1/2)|x|²`" (off the pole). -/
theorem neg_half_sq_le_exampleG (hd : 2 ≤ d) (he : ‖e‖ = 1) {x : EucSpace d} (hx : x ≠ -e) :
    -(‖x‖ ^ 2 / 2) ≤ exampleG d e x := by
  have hw : x + e ≠ 0 := add_ne_zero_of_ne_neg hx
  have ht : 0 < ‖x + e‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
  have h1 := scaledProfile_tangent hd ht
  have h2 := mul_contGreen_eq_scaledProfile hd hw
  have h3 := mul_contGreen_eq_scaledProfile hd (ne_zero_of_norm_eq_one he)
  rw [he, one_pow] at h3
  have h4 : ‖x + e‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x e + 1 := by
    rw [norm_add_sq_real, he, one_pow]
  unfold exampleG
  rw [mul_sub, h2, h3]
  linarith

/-- Solution lines 1070-1071: "by the lower bound `f(x) ≥ |x|²/2`", that is `min{101, g(x)} ≥ -|x|²/2` (also at the
pole). -/
theorem neg_half_sq_le_exampleT (hd : 2 ≤ d) (he : ‖e‖ = 1) (x : EucSpace d) :
    -(‖x‖ ^ 2 / 2) ≤ exampleT d e x := by
  have hsq : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  unfold exampleT
  split_ifs with h
  · linarith
  · exact le_min (by linarith) (neg_half_sq_le_exampleG hd he h)

/-- Solution lines 1058 and 1071: `g(0) = 0`, so `min{101, g(0)} = 0` and `f(0) = 0`. -/
theorem exampleT_zero (he : ‖e‖ = 1) : exampleT d e 0 = 0 := by
  have h0 : (0 : EucSpace d) ≠ -e := fun h => ne_zero_of_norm_eq_one he (neg_eq_zero.1 h.symm)
  have hG : exampleG d e 0 = 0 := by
    unfold exampleG
    rw [zero_add, sub_self, mul_zero, inner_zero_left, add_zero]
  unfold exampleT
  rw [if_neg h0, hG]
  exact min_eq_right (by norm_num)

/-- Solution lines 1069-1070: "The truncation at `101` makes `f` finite and continuous, also at `-𝐞_1`": off the pole
`g` is continuous (`𝒢` is continuous off `0`); near the pole `g ≥ 101`, so `min{101, g} = 101` there. -/
theorem continuous_exampleT (hd : 2 ≤ d) (he : ‖e‖ = 1) : Continuous (exampleT d e) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = -e
  · rw [hx]
    have hev : ∀ᶠ y in 𝓝 (-e), exampleT d e y = 101 := by
      have h := eventually_le_exampleG hd he 101
      rw [eventually_nhdsWithin_iff] at h
      filter_upwards [h] with y hy
      by_cases hy' : y = -e
      · unfold exampleT
        rw [if_pos hy']
      · unfold exampleT
        rw [if_neg hy']
        exact min_eq_left (hy hy')
    have h101 : ContinuousAt (fun _ : EucSpace d => (101 : ℝ)) (-e) := continuousAt_const
    exact h101.congr_of_eventuallyEq hev
  · have hw : x + e ≠ 0 := add_ne_zero_of_ne_neg hx
    have hg : ContinuousAt (contGreen d) (x + e) :=
      continuousOn_contGreen.continuousAt (isOpen_compl_singleton.mem_nhds hw)
    have h1 : ContinuousAt (fun y : EucSpace d => contGreen d (y + e)) x :=
      ContinuousAt.comp (g := contGreen d) (f := fun y : EucSpace d => y + e) hg
        (continuous_id.add continuous_const).continuousAt
    have h2 : ContinuousAt (fun y : EucSpace d => (inner ℝ y e : ℝ)) x :=
      (continuous_id.inner continuous_const).continuousAt
    have hG : ContinuousAt (fun y : EucSpace d => exampleG d e y) x := by
      unfold exampleG
      exact (continuousAt_const.mul (h1.sub continuousAt_const)).add h2
    have hev : (fun y => min 101 (exampleG d e y)) =ᶠ[𝓝 x] exampleT d e := by
      filter_upwards [(isOpen_compl_singleton (x := -e)).mem_nhds hx] with y hy
      have hy' : y ≠ -e := hy
      unfold exampleT
      rw [if_neg hy']
    have hmin : ContinuousAt (fun y : EucSpace d => min (101 : ℝ) (exampleG d e y)) x := by
      unfold ContinuousAt
      exact Filter.Tendsto.min tendsto_const_nhds hG
    exact hmin.congr_of_eventuallyEq hev.symm

/-- Solution lines 1071-1072: "Since the minimum of two superharmonic functions is superharmonic, `f(x) - |x|²`",
which is `min{101, g}`, "is superharmonic". -/
theorem isSuperharmonicOn_exampleT (hd : 2 ≤ d) (e : EucSpace d) :
    IsSuperharmonicOn (univ : Set (EucSpace d)) (fun x => (exampleT d e x : EReal)) := by
  refine isSuperharmonicOn_min_const (isSuperharmonicOn_exampleG hd e) 101 (fun x hx => ?_) (fun x hx => ?_)
  · have h : x = -e := by
      by_contra h
      have hx' : (if x = -e then (⊤ : EReal) else ((exampleG d e x : ℝ) : EReal)) = ⊤ := hx
      rw [if_neg h] at hx'
      exact EReal.coe_ne_top _ hx'
    unfold exampleT
    rw [if_pos h]
  · have h : x ≠ -e := fun h => hx (if_pos h)
    show exampleT d e x = min 101 (if x = -e then (⊤ : EReal) else ((exampleG d e x : ℝ) : EReal)).toReal
    rw [if_neg h, EReal.toReal_coe]
    unfold exampleT
    rw [if_neg h]

end Example

/-- Exercise `x.counterexamplequadraticgrowth` (solution lines 1050-1076): for `d ≥ 2`, `f(x) = |x|² + min{101, g(x)}`
is nonnegative and continuous on `𝔹(0, 2)`, `f(0) = 0`, `f - |x|²` is superharmonic in `𝔹(0, 2)`, and at
`x = -(1 - s)𝐞_1` for small `0 < s < 1`, a point of the unit ball, `g(x) ≥ 101` and `f(x) = |x|² + 101 > 100|x|²`. -/
theorem exists_quadratic_growth_example (hd : 2 ≤ d) :
    ∃ f : EucSpace d → ℝ, (∀ x ∈ ball (0 : EucSpace d) 2, 0 ≤ f x) ∧ ContinuousOn f (ball (0 : EucSpace d) 2) ∧
      f 0 = 0 ∧ IsSuperharmonicOn (ball (0 : EucSpace d) 2) (fun x => ((f x - ‖x‖ ^ 2 : ℝ) : EReal)) ∧
      ∃ x ∈ ball (0 : EucSpace d) 1, 100 * ‖x‖ ^ 2 < f x := by
  obtain ⟨e, he⟩ : ∃ e : EucSpace d, ‖e‖ = 1 :=
    ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ), by simp⟩
  have he0 := ne_zero_of_norm_eq_one he
  refine ⟨fun x => ‖x‖ ^ 2 + exampleT d e x, fun x _ => ?_,
    ((continuous_norm.pow 2).add (continuous_exampleT hd he)).continuousOn, ?_, ?_, ?_⟩
  · show 0 ≤ ‖x‖ ^ 2 + exampleT d e x
    linarith [neg_half_sq_le_exampleT hd he x, sq_nonneg ‖x‖]
  · show ‖(0 : EucSpace d)‖ ^ 2 + exampleT d e 0 = 0
    rw [exampleT_zero he, norm_zero]
    norm_num
  · have h := isSuperharmonicOn_exampleT hd e
    have hfun : (fun x : EucSpace d => ((‖x‖ ^ 2 + exampleT d e x - ‖x‖ ^ 2 : ℝ) : EReal)) =
        fun x => (exampleT d e x : EReal) := by
      funext x
      rw [add_sub_cancel_left]
    show IsSuperharmonicOn (ball (0 : EucSpace d) 2)
      (fun x : EucSpace d => ((‖x‖ ^ 2 + exampleT d e x - ‖x‖ ^ 2 : ℝ) : EReal))
    rw [hfun]
    exact ⟨fun x _ => h.1 x (mem_univ x), fun x _ => h.2 x (mem_univ x)⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (eventually_le_exampleG hd he 101))
    obtain ⟨s, hs0, hs1, hsε⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s < ε := by
      refine ⟨min ε 1 / 2, ?_, ?_, ?_⟩
      · have := lt_min hε one_pos
        linarith
      · have := min_le_right ε 1
        linarith
      · have h1 := min_le_left ε 1
        have h2 := lt_min hε one_pos
        linarith
    have hxe : (s - 1) • e + e = s • e := by rw [sub_smul, one_smul, sub_add_cancel]
    have hne : (s - 1) • e ≠ -e := by
      intro h
      have h2 : s • e = 0 := by rw [← hxe, h, neg_add_cancel]
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact hs0.ne' h3
      · exact he0 h3
    have hdist : dist ((s - 1) • e) (-e) < ε := by
      rw [dist_eq_norm, sub_neg_eq_add, hxe, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
      exact hsε
    have hG : (101 : ℝ) ≤ exampleG d e ((s - 1) • e) := hball hdist hne
    have hnorm : ‖(s - 1) • e‖ = 1 - s := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
      ring
    have hT : exampleT d e ((s - 1) • e) = 101 := by
      unfold exampleT
      rw [if_neg hne]
      exact min_eq_left hG
    refine ⟨(s - 1) • e, by rw [mem_ball_zero_iff, hnorm]; linarith, ?_⟩
    show 100 * ‖(s - 1) • e‖ ^ 2 < ‖(s - 1) • e‖ ^ 2 + exampleT d e ((s - 1) • e)
    rw [hT, hnorm]
    have hsq : (1 - s) ^ 2 < 1 := by nlinarith
    linarith

end LaplacianGrowth.Continuum.ExercisesPotentials
