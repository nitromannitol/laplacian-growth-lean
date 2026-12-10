import LaplacianGrowth.Continuum.ExercisesAveragesMollify
import LaplacianGrowth.Continuum.LscRepresentativeThm
import LaplacianGrowth.Continuum.DiscontinuousExample
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth superharmonic approximations from below (`x.supersmoothapprox`)

Exercise `x.supersmoothapprox` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter line 2565;
solution in `chapter-solutions.tex`, lines 915-966), for `u` superharmonic in the open set `Ω ⊂ ℝ^d`. Here
`u_ε = mollify d ε (zeroExt Ω u)`, the mollification of the real part of `u` extended by zero off `Ω`, considered at the
points `x` with `𝔹̄(x, ε) ⊂ Ω` (the solution's `u_n` on `Ω_{1/n}` for `ε = 1/n`). In the order of the solution:

* `contDiffAt_mollify_zeroExt` (line 928): `u_ε` is smooth on `Ω_ε`;
* `mollify_le_self` (lines 928-944): `Avg_r u(x) ≤ u(x)` by `c.allballs-superharmonic`, the mixture formula, total mass
  one, so `u_ε ≤ u` on `Ω_ε`;
* `setIntegral_mollify_le`, `isSuperharmonicAt_mollify` (lines 944-953): by Fubini's theorem `u_ε` is superharmonic;
* `eBallAvg_le_mollify`, `mollify_le_tildeU`, `tendsto_mollify`, `ae_tendsto_mollify` (lines 953-963):
  `Avg_ε u(x) ≤ u_ε(x) ≤ ũ(x)`, the left side tends to `ũ(x)`, and `ũ = u` almost everywhere;
* `dist_mollify_lt`, `tendstoUniformlyOn_mollify` (lines 963-965): uniform convergence on compact sets for continuous
  `u`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesAverages

open LscRepresentativeThm

variable {d : ℕ} {Ω : Set (EucSpace d)} {u : EucSpace d → EReal}

/-- The real part of `u` on `Ω`, extended by zero (the values of `u` off `Ω` do not enter the solution). -/
noncomputable def zeroExt (Ω : Set (EucSpace d)) (u : EucSpace d → EReal) : EucSpace d → ℝ :=
  Ω.indicator fun y => (u y).toReal

theorem zeroExt_of_mem {y : EucSpace d} (hy : y ∈ Ω) : zeroExt Ω u y = (u y).toReal :=
  indicator_of_mem hy _

/-- FILL: a superharmonic function is integrable on the compact subsets of `Ω` (library
`SmallBalls.integrableOn_ae_ne_top`). -/
theorem integrableOn_zeroExt (hu : IsSuperharmonicOn Ω u) {K : Set (EucSpace d)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : IntegrableOn (zeroExt Ω u) K :=
  (SmallBalls.integrableOn_ae_ne_top hu hK hKΩ).1.congr_fun (fun _ hy => (zeroExt_of_mem (hKΩ hy)).symm)
    hK.measurableSet

theorem average_zeroExt {x : EucSpace d} {r : ℝ} (hxr : ball x r ⊆ Ω) :
    ⨍ y in ball x r, zeroExt Ω u y = eBallAvg u x r := by
  show ⨍ y in ball x r, zeroExt Ω u y = ⨍ y in ball x r, (u y).toReal
  exact setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun y hy => zeroExt_of_mem (hxr hy))

/-- Solution line 928: "`u_n` is smooth on `Ω_{1/n}`". -/
theorem contDiffAt_mollify_zeroExt (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u) {ε : ℝ} (hε : 0 < ε)
    {x₀ : EucSpace d} (hx₀ : closedBall x₀ ε ⊆ Ω) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollify d ε (zeroExt Ω u)) x₀ := by
  obtain ⟨R', hεR', hK⟩ := AllBalls.exists_lt_closedBall_subset hΩ hε.le hx₀
  exact contDiffAt_mollify hε hεR' (integrableOn_zeroExt hu (isCompact_closedBall _ _) hK)

/-- Solution lines 928-944: "by `c.allballs-superharmonic`, `Avg_r u(x) ≤ u(x)` whenever `𝔹̄(x, r) ⊂ Ω`", the mixture
formula and total mass one, "so `u_n ≤ u` on `Ω_{1/n}`". -/
theorem mollify_le_self (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u) {ε : ℝ} (hε : 0 < ε)
    {x : EucSpace d} (hx : closedBall x ε ⊆ Ω) : ((mollify d ε (zeroExt Ω u) x : ℝ) : EReal) ≤ u x := by
  have hxΩ : x ∈ Ω := hx (mem_closedBall_self hε.le)
  have hF : IntegrableOn (zeroExt Ω u) (ball x ε) :=
    (integrableOn_zeroExt hu (isCompact_closedBall x ε) hx).mono_set ball_subset_closedBall
  by_cases htop : u x = ⊤
  · rw [htop]
    exact le_top
  · have hux : u x = (((u x).toReal : ℝ) : EReal) := (EReal.coe_toReal htop (hu.1 x hxΩ)).symm
    rw [hux, EReal.coe_le_coe_iff]
    refine mollify_le hε hF fun r hr => ?_
    have hsub : closedBall x r ⊆ Ω := (closedBall_subset_closedBall hr.2.le).trans hx
    rw [average_zeroExt (ball_subset_closedBall.trans hsub)]
    have h := allballs_superharmonic hd hΩ hu hr.1 hsub
    rw [hux] at h
    exact EReal.coe_le_coe_iff.1 h

/-- Solution line 958, left inequality: `Avg_ε u(x) ≤ u_ε(x)`, from the mixture formula and
`t.lscrepresentative` (a) (`Avg_ε u(x) ≤ Avg_r u(x)` for `r < ε`). -/
theorem eBallAvg_le_mollify (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u) {ε : ℝ} (hε : 0 < ε)
    {x : EucSpace d} (hx : closedBall x ε ⊆ Ω) : eBallAvg u x ε ≤ mollify d ε (zeroExt Ω u) x := by
  have hF : IntegrableOn (zeroExt Ω u) (ball x ε) :=
    (integrableOn_zeroExt hu (isCompact_closedBall x ε) hx).mono_set ball_subset_closedBall
  refine le_mollify hε hF fun r hr => ?_
  have hsub : closedBall x r ⊆ Ω := (closedBall_subset_closedBall hr.2.le).trans hx
  rw [average_zeroExt (ball_subset_closedBall.trans hsub)]
  exact eBallAvg_antitone hd hΩ hu hr.1 hr.2 hx

/-- Solution line 958, right inequality: `u_ε(x) ≤ ũ(x)`, from the mixture formula and `Avg_r u(x) ≤ ũ(x)`
(`t.lscrepresentative` (a): the averages increase to `ũ(x)`). -/
theorem mollify_le_tildeU (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u) {ε : ℝ} (hε : 0 < ε)
    {x : EucSpace d} (hx : closedBall x ε ⊆ Ω) :
    ((mollify d ε (zeroExt Ω u) x : ℝ) : EReal) ≤ tildeU Ω u x := by
  have hxΩ : x ∈ Ω := hx (mem_closedBall_self hε.le)
  have hF : IntegrableOn (zeroExt Ω u) (ball x ε) :=
    (integrableOn_zeroExt hu (isCompact_closedBall x ε) hx).mono_set ball_subset_closedBall
  by_cases htop : tildeU Ω u x = ⊤
  · rw [htop]
    exact le_top
  · have hT : tildeU Ω u x = (((tildeU Ω u x).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal htop (tildeU_ne_bot hΩ hxΩ)).symm
    rw [hT, EReal.coe_le_coe_iff]
    refine mollify_le hε hF fun r hr => ?_
    have hsub : closedBall x r ⊆ Ω := (closedBall_subset_closedBall hr.2.le).trans hx
    rw [average_zeroExt (ball_subset_closedBall.trans hsub)]
    have h : ((eBallAvg u x r : ℝ) : EReal) ≤ tildeU Ω u x := le_tildeU hr.1 hsub
    rw [hT] at h
    exact EReal.coe_le_coe_iff.1 h

/-- Solution lines 944-951: "By Fubini's theorem, for every radius `r` with `0 < r < dist(x, ℝ^d ∖ Ω) - 1/n`,
`Avg_r u_n(x) = ∫ η_n(y) Avg_r u(x - y) dy ≤ u_n(x)`", here multiplied by `|𝔹(y, r)|`, for the balls `𝔹(y, r)` inside
`𝔹(x₀, (R' - ε)/2)` where `𝔹̄(x₀, R') ⊂ Ω`, `R' > ε`. FILL: `Avg_r u(y - t) ≤ u(y - t)` is used where `u(y - t) < +∞`,
which holds for almost every `t`. -/
theorem setIntegral_mollify_le (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u) {ε : ℝ} (hε : 0 < ε)
    {x₀ : EucSpace d} {R' : ℝ} (hεR' : ε < R') (hK : closedBall x₀ R' ⊆ Ω) {y : EucSpace d} {r : ℝ} (hr : 0 < r)
    (hyr : ball y r ⊆ ball x₀ ((R' - ε) / 2)) :
    ∫ z in ball y r, mollify d ε (zeroExt Ω u) z ≤ volume.real (ball y r) * mollify d ε (zeroExt Ω u) y := by
  obtain ⟨hI, hfin⟩ := SmallBalls.integrableOn_ae_ne_top hu (isCompact_closedBall x₀ R') hK
  obtain ⟨G, hGdef⟩ : ∃ G : EucSpace d → ℝ, G = (closedBall x₀ R').indicator fun s => (u s).toReal := ⟨_, rfl⟩
  have hG : Integrable G := hGdef ▸ hI.integrable_indicator measurableSet_closedBall
  have hGK : ∀ s ∈ closedBall x₀ R', G s = (u s).toReal := fun s hs => by rw [hGdef, indicator_of_mem hs]
  have hcongr : ∀ z ∈ ball x₀ ((R' - ε) / 2), mollify d ε (zeroExt Ω u) z = mollify d ε G z := fun z hz =>
    mollify_congr hε fun s hs => by
      have hsK : s ∈ closedBall x₀ R' := by
        rw [mem_ball] at hz hs
        rw [mem_closedBall]
        linarith [dist_triangle s z x₀]
      rw [zeroExt_of_mem (hK hsK), hGK s hsK]
  have hy : y ∈ ball x₀ ((R' - ε) / 2) := hyr (mem_ball_self hr)
  obtain ⟨hint, hfub⟩ := setIntegral_mollify_eq hε hG y r
  have e1 : ∫ z in ball y r, mollify d ε (zeroExt Ω u) z = ∫ z in ball y r, mollify d ε G z :=
    setIntegral_congr_fun measurableSet_ball fun z hz => hcongr z (hyr hz)
  have hint2 : Integrable (fun t => mollifierScaled d ε t * (volume.real (ball y r) * G (y - t))) :=
    integrable_mollifierScaled_mul hε ((hG.comp_sub_left y).const_mul _)
  have e2 : volume.real (ball y r) * mollify d ε G y =
      ∫ t, mollifierScaled d ε t * (volume.real (ball y r) * G (y - t)) := by
    rw [mollify_eq_integral_sub, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show volume.real (ball y r) * (mollifierScaled d ε t * G (y - t)) =
      mollifierScaled d ε t * (volume.real (ball y r) * G (y - t))
    ring
  have hpt : ∀ t : EucSpace d, ‖t‖ < ε → (y - t ∈ closedBall x₀ R' → u (y - t) ≠ ⊤) →
      ∫ w in ball (y - t) r, G w ≤ volume.real (ball y r) * G (y - t) := by
    intro t ht htop
    have hsub : ball (y - t) r ⊆ ball x₀ ((R' - ε) / 2 + ε) := fun w hw => by
      have hw' : w + t ∈ ball y r := by
        rw [mem_ball] at hw ⊢
        have e : dist (w + t) y = dist w (y - t) := by
          rw [dist_eq_norm, dist_eq_norm]
          congr 1
          abel
        rwa [e]
      have h1 := hyr hw'
      rw [mem_ball, dist_eq_norm] at h1 ⊢
      have h2 : ‖w - x₀‖ ≤ ‖w + t - x₀‖ + ‖t‖ := by
        have h3 := norm_sub_le (w + t - x₀) t
        have e : w + t - x₀ - t = w - x₀ := by abel
        rwa [e] at h3
      linarith
    have hcl : closedBall (y - t) r ⊆ closedBall x₀ R' := by
      rw [← closure_ball (y - t) hr.ne']
      exact (closure_mono hsub).trans
        (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
    have hsK : y - t ∈ closedBall x₀ R' := hcl (mem_closedBall_self hr.le)
    have e3 : ∫ w in ball (y - t) r, G w = ∫ w in ball (y - t) r, (u w).toReal :=
      setIntegral_congr_fun measurableSet_ball fun w hw => hGK w (hcl (ball_subset_closedBall hw))
    have e4 : ∫ w in ball (y - t) r, (u w).toReal = volume.real (ball (y - t) r) * eBallAvg u (y - t) r := by
      rw [← smul_eq_mul]
      exact (measure_smul_setAverage (fun w => (u w).toReal) measure_ball_lt_top.ne).symm
    have e5 : volume.real (ball (y - t) r) = volume.real (ball y r) := by
      rw [volume_real_ball hd _ hr.le, volume_real_ball hd _ hr.le]
    have h := allballs_superharmonic hd hΩ hu hr (hcl.trans hK)
    have hux : u (y - t) = (((u (y - t)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (htop hsK) (hu.1 _ (hK hsK))).symm
    rw [hux, EReal.coe_le_coe_iff] at h
    rw [e3, e4, e5, hGK _ hsK]
    exact mul_le_mul_of_nonneg_left h measureReal_nonneg
  have hae0 : ∀ᵐ s : EucSpace d, s ∈ closedBall x₀ R' → u s ≠ ⊤ :=
    (ae_restrict_iff' measurableSet_closedBall).1 hfin
  have hae : ∀ᵐ t : EucSpace d, y - t ∈ closedBall x₀ R' → u (y - t) ≠ ⊤ :=
    (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure (EucSpace d)) y).ae hae0
  rw [e1, hfub, hcongr y hy, e2]
  refine integral_mono_ae hint hint2 ?_
  filter_upwards [hae] with t ht
  show mollifierScaled d ε t * ∫ w in ball (y - t) r, G w ≤
    mollifierScaled d ε t * (volume.real (ball y r) * G (y - t))
  by_cases htε : ε ≤ ‖t‖
  · rw [mollifierScaled_eq_zero hε htε, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hpt t (not_le.1 htε) ht) (mollifierScaled_nonneg hε t)

/-- Solution lines 944-953: "so `u_n` is superharmonic" (at each point of `Ω_{1/n}`). FILL: the neighbourhood
`W = 𝔹(x₀, (R' - ε)/2)` with `𝔹̄(x₀, R') ⊂ Ω`, `R' > ε`, on which `u_ε` is continuous, hence integrable. -/
theorem isSuperharmonicAt_mollify (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u) {ε : ℝ} (hε : 0 < ε)
    {x₀ : EucSpace d} (hx₀ : closedBall x₀ ε ⊆ Ω) :
    IsSuperharmonicAt (fun z => ((mollify d ε (zeroExt Ω u) z : ℝ) : EReal)) x₀ := by
  obtain ⟨R', hεR', hK⟩ := AllBalls.exists_lt_closedBall_subset hΩ hε.le hx₀
  have hδ : 0 < (R' - ε) / 2 := by linarith
  have hco : ContinuousOn (mollify d ε (zeroExt Ω u)) (closedBall x₀ ((R' - ε) / 2)) := fun z hz => by
    have hzK : closedBall z ((R' + ε) / 2) ⊆ Ω :=
      (closedBall_subset_closedBall' (by
        rw [mem_closedBall] at hz
        linarith)).trans hK
    exact (contDiffAt_mollify hε (by linarith : ε < (R' + ε) / 2)
      (integrableOn_zeroExt hu (isCompact_closedBall _ _) hzK)).continuousAt.continuousWithinAt
  have hint : IntegrableOn (mollify d ε (zeroExt Ω u)) (ball x₀ ((R' - ε) / 2)) :=
    (hco.integrableOn_compact (isCompact_closedBall x₀ _)).mono_set ball_subset_closedBall
  refine ⟨ball x₀ ((R' - ε) / 2), ball_mem_nhds x₀ hδ,
    ⟨Eventually.of_forall fun z => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, ?_⟩
  · simpa only [EReal.toReal_coe] using hint
  · intro y r hr hyr
    simp only [eBallAvg, EReal.toReal_coe]
    rw [EReal.coe_le_coe_iff]
    have h := setIntegral_mollify_le hd hΩ hu hε hεR' hK hr hyr
    have hpos : 0 < volume.real (ball y r) :=
      ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
    have e : ∫ z in ball y r, mollify d ε (zeroExt Ω u) z =
        volume.real (ball y r) * ⨍ z in ball y r, mollify d ε (zeroExt Ω u) z := by
      rw [← smul_eq_mul]
      exact (measure_smul_setAverage (mollify d ε (zeroExt Ω u)) measure_ball_lt_top.ne).symm
    rw [e] at h
    exact le_of_mul_le_mul_left h hpos

/-- Solution lines 953-962: "`Avg_{1/n} u(x) ≤ u_n(x) ≤ ũ(x)`. The left side tends to `ũ(x)`, so `u_n(x) → ũ(x)` for
every `x ∈ Ω` (once `x ∈ Ω_{1/n}`)". The index is `n + 1` for `n ≥ 0`. -/
theorem tendsto_mollify (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u) {x : EucSpace d} (hx : x ∈ Ω) :
    Tendsto (fun n : ℕ => ((mollify d (1 / ((n : ℝ) + 1)) (zeroExt Ω u) x : ℝ) : EReal)) atTop
      (𝓝 (tildeU Ω u x)) := by
  have hεt : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun _ => mem_Ioi.2 Nat.one_div_pos_of_nat⟩
  have h1 : Tendsto (fun n : ℕ => ((eBallAvg u x (1 / ((n : ℝ) + 1)) : ℝ) : EReal)) atTop
      (𝓝 (tildeU Ω u x)) := (tendsto_tildeU hd hΩ hu hx).comp hεt
  obtain ⟨ε₀, hε₀, hxε₀⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  have hev : ∀ᶠ n : ℕ in atTop, closedBall x (1 / ((n : ℝ) + 1)) ⊆ Ω :=
    (hεt.eventually hI).mono fun n hn => (closedBall_subset_ball hn.2).trans hxε₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    (hev.mono fun n hn => EReal.coe_le_coe_iff.2 (eBallAvg_le_mollify hd hΩ hu Nat.one_div_pos_of_nat hn))
    (hev.mono fun n hn => mollify_le_tildeU hΩ hu Nat.one_div_pos_of_nat hn)

/-- Solution lines 962-963: "since `ũ = u` almost everywhere, `u_n → u` almost everywhere" (in `Ω`). -/
theorem ae_tendsto_mollify (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u) :
    ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n : ℕ => ((mollify d (1 / ((n : ℝ) + 1)) (zeroExt Ω u) x : ℝ) : EReal)) atTop (𝓝 (u x)) := by
  filter_upwards [tildeU_ae_eq hd hΩ hu, ae_restrict_mem hΩ.measurableSet] with x h1 h2
  rw [← h1]
  exact tendsto_mollify hd hΩ hu h2

/-- Solution lines 963-965, one point: if `u = w` on `Ω` with `w` real, and `|w(x') - w(y)| < η/2` for the points
`x', y` of a compact neighbourhood `K_{δ₀} ⊂ Ω` of `K` at distance `< δ₁`, then `|w(x) - u_ε(x)| < η` for `x ∈ K` and
`ε < min(δ₀, δ₁)`: every average `Avg_r u(x)`, `r < ε`, is within `η/2` of `w(x)`, and so is their mixture. -/
theorem dist_mollify_lt (hu : IsSuperharmonicOn Ω u) {w : EucSpace d → ℝ} (huw : ∀ x ∈ Ω, u x = (w x : EReal))
    {K : Set (EucSpace d)} {ε η δ₀ δ₁ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hthick : cthickening δ₀ K ⊆ Ω)
    (huc : ∀ x ∈ cthickening δ₀ K, ∀ y ∈ cthickening δ₀ K, dist x y < δ₁ → dist (w x) (w y) < η / 2)
    (hεδ : ε < min δ₀ δ₁) {x : EucSpace d} (hx : x ∈ K) :
    dist (w x) (mollify d ε (zeroExt Ω u) x) < η := by
  have hr0 : ε < δ₀ := hεδ.trans_le (min_le_left _ _)
  have hr1 : ε < δ₁ := hεδ.trans_le (min_le_right _ _)
  have hcl : closedBall x ε ⊆ cthickening δ₀ K := fun y hy =>
    mem_cthickening_of_dist_le y x δ₀ K hx ((mem_closedBall.1 hy).trans hr0.le)
  have hxK' : x ∈ cthickening δ₀ K := self_subset_cthickening K hx
  have hclΩ : closedBall x ε ⊆ Ω := hcl.trans hthick
  have hF : IntegrableOn (zeroExt Ω u) (ball x ε) :=
    (integrableOn_zeroExt hu (isCompact_closedBall x ε) hclΩ).mono_set ball_subset_closedBall
  have hnear : ∀ y ∈ ball x ε, |w x - zeroExt Ω u y| < η / 2 := fun y hy => by
    have hyΩ : y ∈ Ω := hclΩ (ball_subset_closedBall hy)
    have h := huc x hxK' y (hcl (ball_subset_closedBall hy)) (by
      rw [dist_comm]
      exact (mem_ball.1 hy).trans hr1)
    rw [Real.dist_eq] at h
    rw [zeroExt_of_mem hyΩ, huw y hyΩ, EReal.toReal_coe]
    exact h
  have hlo : w x - η / 2 ≤ mollify d ε (zeroExt Ω u) x := le_mollify hε hF fun r hr => by
    have hFr : IntegrableOn (zeroExt Ω u) (ball x r) := hF.mono_set (ball_subset_ball hr.2.le)
    have h := DiscontinuousExample.setAverage_mono_ae (f := fun _ => w x - η / 2) (g := zeroExt Ω u)
      (integrableOn_const measure_ball_lt_top.ne) hFr
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => by
        have := abs_lt.1 (hnear y (ball_subset_ball hr.2.le hy))
        linarith [this.1, this.2])
    rwa [setAverage_const (Metric.measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne] at h
  have hhi : mollify d ε (zeroExt Ω u) x ≤ w x + η / 2 := mollify_le hε hF fun r hr => by
    have hFr : IntegrableOn (zeroExt Ω u) (ball x r) := hF.mono_set (ball_subset_ball hr.2.le)
    have h := DiscontinuousExample.setAverage_mono_ae (f := zeroExt Ω u) (g := fun _ => w x + η / 2)
      hFr (integrableOn_const measure_ball_lt_top.ne)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => by
        have := abs_lt.1 (hnear y (ball_subset_ball hr.2.le hy))
        linarith [this.1, this.2])
    rwa [setAverage_const (Metric.measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne] at h
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Solution lines 963-965: "If `u` is continuous, then by uniform continuity on a slightly larger compact set the
convergence is uniform on each compact subset of `Ω`." -/
theorem tendstoUniformlyOn_mollify (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u) {w : EucSpace d → ℝ}
    (huw : ∀ x ∈ Ω, u x = (w x : EReal)) (hw : ContinuousOn w Ω) {K : Set (EucSpace d)} (hKΩ : K ⊆ Ω)
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (x : EucSpace d) => mollify d (1 / ((n : ℝ) + 1)) (zeroExt Ω u) x) w atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨δ₀, hδ₀, hthick⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hunif : UniformContinuousOn w (cthickening δ₀ K) :=
    hK.cthickening.uniformContinuousOn_of_continuous (hw.mono hthick)
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.1 hunif (η / 2) (half_pos hη)
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < min δ₀ δ₁ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (lt_min hδ₀ hδ₁))
  filter_upwards [hsmall] with n hn x hx
  exact dist_mollify_lt hu huw Nat.one_div_pos_of_nat hη hthick huc hn hx

end LaplacianGrowth.Continuum.ExercisesAverages
