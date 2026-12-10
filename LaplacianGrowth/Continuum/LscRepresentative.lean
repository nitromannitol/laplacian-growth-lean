import LaplacianGrowth.Continuum.MinimumPrinciple
import LaplacianGrowth.Continuum.SmallBalls
import LaplacianGrowth.Continuum.Averages

/-!
# Lower semicontinuous superharmonic functions (`chapter-continuous-potential-theory.tex`, 65beea4)

`l.approximationbylocalaverages` (statement lines 756-765, proof lines 767-779). Map of the Lean names to the book (FILL =
a step the book leaves to the reader):

* `approximation_by_local_averages` (lines 768-778). Superharmonic at `x` gives a neighbourhood `W` of `x` with
  `Avg_r u(x) ≤ u(x)` for the balls `𝔹(x, r) ⊂ W` (lines 768-769, "there exists `δ > 0` such that `u(x) ≥ Avg_r u(x)`
  for all `r ≤ δ`": `𝔹(x, δ) ⊂ W`). For a real `a < u(x)`, lower semicontinuity at `x` and `l.openhalfline`
  (`Continuum.LscExercises.openhalfline`) give `δ₁` with `u > a` on `𝔹(x, δ₁)` (lines 769-771); then
  `a ≤ Avg_r u(x) ≤ u(x)` for the small `r` (lines 771-775), the left inequality being `le_eBallAvg_of_lt`
  (FILL: the average of a function that is `> a` on the ball is `≥ a`). "Letting `a ↑ u(x)`, also when `u(x) = +∞`"
  (lines 777-778): in `EReal`, a real `a` between any `a' < u(x)` and `u(x)` exists
  (`EReal.lt_iff_exists_real_btwn`), so the same argument covers `u(x) = +∞`; the upper bound `Avg_r u(x) ≤ u(x) < a'`
  is the first inequality. The two bounds are the two clauses of `tendsto_order`.

The analytic lemmas on ball averages used by `t.lscrepresentative` (statement lines 681-697, proof lines 699-739; its
proof is in `Continuum/LscRepresentativeThm.lean`), each with the book sentence it serves:

* `continuousAt_setAverage_ball`, `continuousAt_eBallAvg`, `continuousAt_eBallAvg_of_superharmonic`: the remark after
  `d.ballaverage` (lines 28-34), "`Avg_r u` is continuous on `Ω_r`: `|Avg_r u(x_n) - Avg_r u(x)| ≤ (ω_d r^d)⁻¹ ∫ |u|
  |1_{𝔹(x_n, r)} - 1_{𝔹(x, r)}|`, which tends to `0` by the dominated convergence theorem". FILL: the indicators converge
  off the sphere `∂𝔹(x, r)`, a null set; `u` is replaced by `1_{𝔹̄(x, r')} u` with `r' > r`, integrable on `ℝ^d`.
* `setAverage_setAverage_comm`, `setAverage_eBallAvg_comm`: Fubini's theorem for two averages (lines 708-709, "By Fubini's
  theorem, the two sides of `eq:twoavgs-change` equal `Avg_ε(Avg_R u)` and `Avg_ε(Avg_r u)`", and lines 721-722, "commuting
  the two averages by Fubini's theorem"). FILL: the strongly measurable representative of the real part of `u` on the
  compact ball, so that the integrand of Fubini's theorem is measurable, and its integrability on the product of the two
  balls (`SmallBalls.integrable_double`).
* `tendsto_setAverage_ball_nhdsGT`, `tendsto_setAverage_eBallAvg`: "since `Avg_R u` is continuous, `ε ↓ 0`" (lines 709-711)
  and "since `Avg_R u` is continuous at `x`, the left side tends to the right side" (lines 731-732): the average over
  `𝔹(x, ε)` of a function continuous near `x` tends to its value at `x`. FILL, the book does not prove it.
* `setAverage_mono_ae`: FILL, the average of an integrable function is monotone in the function (lines 725-729).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.LscRepresentative

variable {d : ℕ}

/-- FILL (lines 771-775, "`u > a` on `𝔹(x, δ₁)`, thus `a ≤ Avg_r u(x)`" for `r ≤ δ₁`): if `u ∈ L¹(W)`, `𝔹(x, r) ⊂ W`
and `u > a` on `𝔹(x, r)`, then `a ≤ Avg_r u(x)`. The function `u` is finite almost everywhere on `W`, where its real
part is `u` itself, so the average of the real part is an average of a function `≥ a` almost everywhere. -/
theorem le_eBallAvg_of_lt {u : EucSpace d → EReal} {W : Set (EucSpace d)} {x : EucSpace d} {r a : ℝ} (hr : 0 < r)
    (hL : IsEL1On u W) (hsub : ball x r ⊆ W) (ha : ∀ y ∈ ball x r, (a : EReal) < u y) : a ≤ eBallAvg u x r := by
  have hint : IntegrableOn (fun y => (u y).toReal) (ball x r) := hL.2.mono_set hsub
  have hae : ∀ᵐ y ∂(volume.restrict (ball x r)), a ≤ (u y).toReal := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hL.1, ae_restrict_mem measurableSet_ball] with y hy hyb
    have h := ha y hyb
    rw [← EReal.coe_toReal hy.1 hy.2] at h
    exact (EReal.coe_lt_coe_iff.1 h).le
  calc a = ⨍ _y in ball x r, a :=
        (setAverage_const (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne a).symm
    _ ≤ eBallAvg u x r := by
        unfold eBallAvg
        rw [setAverage_eq, setAverage_eq]
        exact smul_le_smul_of_nonneg_left (integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hint hae)
          (inv_nonneg.2 measureReal_nonneg)

/-- `l.approximationbylocalaverages` (65beea4 lines 756-779): if `u` is lower semicontinuous and superharmonic on an
open set `Ω ⊂ ℝ^d`, then `u(x) = lim_{r↓0} Avg_r u(x)` for all `x ∈ Ω`, in `ℝ ∪ {+∞}` and also when
`u(x) = +∞`. The proof is the book's: `Avg_r u(x) ≤ u(x)` for `r ≤ δ` (superharmonic at `x`, lines 768-769), and for a
real `a < u(x)` there is `δ₁` with `u > a` on `𝔹(x, δ₁)` (lower semicontinuity and `l.openhalfline`, lines 769-771), so
`a ≤ Avg_r u(x) ≤ u(x)` for `r ≤ min(δ, δ₁)` (lines 771-775). Letting `a ↑ u(x)` (lines 777-778) is the order topology of
`EReal`: every `a' < u(x)` has a real `a` with `a' < a < u(x)`, and every `a' > u(x)` bounds the averages from above. -/
theorem approximation_by_local_averages {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hlsc : LowerSemicontinuousOn u Ω) (hsh : IsSuperharmonicOn Ω u) {x : EucSpace d} (hx : x ∈ Ω) :
    Tendsto (fun r : ℝ => (eBallAvg u x r : EReal)) (𝓝[>] 0) (𝓝 (u x)) := by
  obtain ⟨W, hW, hL, hmv⟩ := hsh.2 x hx
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
  rw [tendsto_order]
  refine ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · obtain ⟨a, ha'a, hau⟩ := EReal.lt_iff_exists_real_btwn.1 ha'
    obtain ⟨δ₁, hδ₁, hδ₁sub⟩ :=
      Metric.isOpen_iff.1 ((Continuum.LscExercises.openhalfline hΩ).1 hlsc a) x ⟨hx, hau⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hδ₁)] with r hr
    have h1 : (a : EReal) ≤ eBallAvg u x r :=
      EReal.coe_le_coe_iff.2 (le_eBallAvg_of_lt hr.1 hL ((ball_subset_ball (hr.2.trans_le (min_le_left _ _)).le).trans hδW)
        fun y hy => (hδ₁sub (ball_subset_ball (hr.2.trans_le (min_le_right _ _)).le hy)).2)
    exact ha'a.trans_le h1
  · filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact (hmv x r hr.1 ((ball_subset_ball hr.2.le).trans hδW)).trans_lt ha'

/-! ### The averages as functions of the center (lines 29-33, 700-711) -/

/-- FILL: the average over a set is monotone in the integrand, for integrable functions. -/
theorem setAverage_mono_ae {S : Set (EucSpace d)} {f g : EucSpace d → ℝ} (hf : IntegrableOn f S)
    (hg : IntegrableOn g S) (hfg : ∀ᵐ y ∂(volume.restrict S), f y ≤ g y) : ⨍ y in S, f y ≤ ⨍ y in S, g y := by
  rw [setAverage_eq, setAverage_eq]
  exact smul_le_smul_of_nonneg_left (integral_mono_ae hf hg hfg) (inv_nonneg.2 measureReal_nonneg)

/-- The remark after `d.ballaverage` (lines 29-33, "`Avg_r u` is continuous"), for an integrable `g`: the average
`y ↦ ⨍_{𝔹(y, R)} g` is continuous. The book's proof: `|Avg_R g(y) - Avg_R g(x)| ≤ (ω_d R^d)⁻¹ ∫ |g| |1_{𝔹(y, R)} - 1_{𝔹(x, R)}|`,
and the right side tends to `0` as `y → x` by the dominated convergence theorem (`continuousAt_of_dominated`, the dominating
function `|g|`, the indicators converging off the sphere `∂𝔹(x, R)`, a null set; FILL, line 33). -/
theorem continuousAt_setAverage_ball (hd : 1 ≤ d) {g : EucSpace d → ℝ} (hg : Integrable g) (x : EucSpace d) (R : ℝ) :
    ContinuousAt (fun y => ⨍ z in ball y R, g z) x := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hvol : ∀ y : EucSpace d, volume.real (ball y R) = volume.real (ball x R) := fun y => by
    simp only [measureReal_def, Measure.addHaar_ball_center]
  have hF : ∀ y : EucSpace d, ⨍ z in ball y R, g z =
      (volume.real (ball x R))⁻¹ * ∫ z, (ball y R).indicator g z := fun y => by
    rw [setAverage_eq, smul_eq_mul, hvol y, integral_indicator measurableSet_ball]
  simp only [hF]
  refine continuousAt_const.mul ?_
  refine continuousAt_of_dominated (bound := fun z => ‖g z‖)
    (Eventually.of_forall fun y => hg.aestronglyMeasurable.indicator measurableSet_ball)
    (Eventually.of_forall fun y => Eventually.of_forall fun z => norm_indicator_le_norm_self _ _) hg.norm ?_
  have hnull : ∀ᵐ z ∂(volume : Measure (EucSpace d)), z ∉ sphere x R :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume x R)
  filter_upwards [hnull] with z hz
  rcases lt_trichotomy (dist z x) R with h | h | h
  · have hx : x ∈ ball z R := by rw [mem_ball, dist_comm]; exact h
    have hev : ∀ᶠ y in 𝓝 x, z ∈ ball y R := eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => by
      rw [mem_ball] at hy ⊢
      rwa [dist_comm]
    exact continuousAt_const.congr (hev.mono fun y hy => (indicator_of_mem hy g).symm)
  · exact absurd (mem_sphere.2 h) hz
  · have hx : x ∈ (closedBall z R)ᶜ := by
      rw [mem_compl_iff, mem_closedBall, dist_comm, not_le]
      exact h
    have hev : ∀ᶠ y in 𝓝 x, z ∉ ball y R := eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx) fun y hy => by
      rw [mem_compl_iff, mem_closedBall, not_le, dist_comm] at hy
      rw [mem_ball, not_lt]
      exact hy.le
    exact continuousAt_const.congr (hev.mono fun y hy => (indicator_of_notMem hy g).symm)

/-- The remark after `d.ballaverage` (lines 29-33) for `u` with values in `[-∞, +∞]`: if the real part of `u` is
integrable on `𝔹̄(x, R')`, `R < R'`, then `y ↦ Avg_R u(y)` is continuous at `x`. (FILL: the integrable function
`1_{𝔹̄(x, R')} u` agrees with `u` on the balls `𝔹(y, R)`, `y ∈ 𝔹(x, R' - R)`.) -/
theorem continuousAt_eBallAvg (hd : 1 ≤ d) {u : EucSpace d → EReal} {x : EucSpace d} {R R' : ℝ} (hRR' : R < R')
    (hu : IntegrableOn (fun y => (u y).toReal) (closedBall x R')) : ContinuousAt (fun y => eBallAvg u y R) x := by
  have hG : Integrable ((closedBall x R').indicator fun y => (u y).toReal) :=
    (integrable_indicator_iff measurableSet_closedBall).2 hu
  refine (continuousAt_setAverage_ball hd hG x R).congr ?_
  filter_upwards [ball_mem_nhds x (sub_pos.2 hRR')] with y hy
  refine setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun z hz => ?_)
  refine indicator_of_mem (mem_closedBall.2 ?_) _
  rw [mem_ball] at hy hz
  calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
    _ ≤ R' := by linarith

/-- Lines 700-701, "`Avg_ε u` is continuous in `Ω_ε`": for `u` superharmonic in the open set `Ω` and `𝔹̄(x, R) ⊂ Ω`, the function
`y ↦ Avg_R u(y)` is continuous at `x`. (FILL: `Ω` open gives `R' > R` with `𝔹̄(x, R') ⊂ Ω`, where `u ∈ L¹`.) -/
theorem continuousAt_eBallAvg_of_superharmonic (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω)
    {u : EucSpace d → EReal} (hu : IsSuperharmonicOn Ω u) {x : EucSpace d} {R : ℝ} (hR : 0 < R)
    (hxR : closedBall x R ⊆ Ω) : ContinuousAt (fun y => eBallAvg u y R) x := by
  obtain ⟨R', hRR', hxR'⟩ := AllBalls.exists_lt_closedBall_subset hΩ hR.le hxR
  exact continuousAt_eBallAvg hd hRR' (SmallBalls.integrableOn_ae_ne_top hu (isCompact_closedBall x R') hxR').1

/-- FILL (lines 725 and 731, "`Avg_R u` is continuous at `x`, so `Avg_ε(Avg_R u)(x) → Avg_R u(x)`"): the average of a
function continuous on a closed ball `𝔹̄(x, ρ)` over `𝔹(x, ε)` tends to the value at the center as `ε ↓ 0`. -/
theorem tendsto_setAverage_ball_nhdsGT {h : EucSpace d → ℝ} {x : EucSpace d} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ContinuousOn h (closedBall x ρ)) :
    Tendsto (fun ε : ℝ => ⨍ y in ball x ε, h y) (𝓝[>] 0) (𝓝 (h x)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨σ, hσ, hσh⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (closedBall_mem_nhds x hρ)) (δ / 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ hσ)] with ε hε
  have hερ : ε ≤ ρ := (hε.2.trans_le (min_le_left _ _)).le
  have hεσ : ε ≤ σ := (hε.2.trans_le (min_le_right _ _)).le
  have hI : IntegrableOn h (ball x ε) :=
    ((hc.mono (closedBall_subset_closedBall hερ)).integrableOn_compact (isCompact_closedBall x ε)).mono_set
      ball_subset_closedBall
  have hae : ∀ y ∈ ball x ε, |h y - h x| < δ / 2 := fun y hy => by
    simpa [Real.dist_eq] using hσh (lt_of_lt_of_le (mem_ball.1 hy) hεσ)
  have hpos : volume (ball x ε) ≠ 0 := (measure_ball_pos volume x hε.1).ne'
  have hconst : ∀ c : ℝ, ⨍ _y in ball x ε, c = c := fun c => setAverage_const hpos measure_ball_lt_top.ne c
  have hup : ⨍ y in ball x ε, h y ≤ h x + δ / 2 := by
    rw [← hconst (h x + δ / 2)]
    refine setAverage_mono_ae hI (integrableOn_const measure_ball_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := x) (ε := ε))] with y hy
    linarith [(abs_lt.1 (hae y hy)).2]
  have hlo : h x - δ / 2 ≤ ⨍ y in ball x ε, h y := by
    rw [← hconst (h x - δ / 2)]
    refine setAverage_mono_ae (integrableOn_const measure_ball_lt_top.ne) hI ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := x) (ε := ε))] with y hy
    linarith [(abs_lt.1 (hae y hy)).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The tendsto of the averages of the average: for `𝔹̄(x, R) ⊂ Ω`, `Avg_ε(Avg_R u)(x) → Avg_R u(x)` as `ε ↓ 0`
(FILL, line 731: `Avg_R u` is continuous on a ball around `x`, as `Ω` is open). -/
theorem tendsto_setAverage_eBallAvg (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) {x : EucSpace d} {R : ℝ} (hR : 0 < R) (hxR : closedBall x R ⊆ Ω) :
    Tendsto (fun ε : ℝ => ⨍ z in ball x ε, eBallAvg u z R) (𝓝[>] 0) (𝓝 (eBallAvg u x R)) := by
  obtain ⟨R', hRR', hxR'⟩ := AllBalls.exists_lt_closedBall_subset hΩ hR.le hxR
  refine tendsto_setAverage_ball_nhdsGT (half_pos (sub_pos.2 hRR')) fun y hy => ?_
  refine (continuousAt_eBallAvg_of_superharmonic hd hΩ hu hR ?_).continuousWithinAt
  refine (closedBall_subset_closedBall' ?_).trans hxR'
  have := mem_closedBall.1 hy
  linarith

/-! ### Fubini's theorem for two averages (lines 708-709 and 721-722) -/

/-- FILL: a strongly measurable function that is almost everywhere equal to an integrable one on `K`. -/
theorem exists_stronglyMeasurable_rep {f : EucSpace d → ℝ} {K : Set (EucSpace d)} (hf : IntegrableOn f K) :
    ∃ g : EucSpace d → ℝ, StronglyMeasurable g ∧ IntegrableOn g K ∧ f =ᵐ[volume.restrict K] g :=
  ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk, hf.congr hf.aestronglyMeasurable.ae_eq_mk,
    hf.aestronglyMeasurable.ae_eq_mk⟩

/-- Fubini's theorem for two ball averages (lines 708-709 and 721-722, "commuting the two averages by Fubini's theorem"):
`Avg_R(Avg_ε g)(x) = Avg_ε(Avg_R g)(x)`, for `g` strongly measurable and integrable on `𝔹̄(x, R + ε)`. -/
theorem setAverage_setAverage_comm {g : EucSpace d → ℝ} (hgm : StronglyMeasurable g) {x : EucSpace d} {R ε : ℝ}
    (hgI : IntegrableOn g (closedBall x (R + ε))) :
    ⨍ z in ball x R, ⨍ w in ball z ε, g w = ⨍ z in ball x ε, ⨍ w in ball z R, g w := by
  have hK : ∀ a ∈ ball (0 : EucSpace d) R, ∀ b ∈ ball (0 : EucSpace d) ε, x + a + b ∈ closedBall x (R + ε) := by
    intro a ha b hb
    rw [mem_ball_zero_iff] at ha hb
    rw [mem_closedBall, dist_eq_norm]
    calc ‖x + a + b - x‖ = ‖a + b‖ := by congr 1; abel
      _ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
      _ ≤ R + ε := by linarith
  have hF := SmallBalls.integrable_double hgm hgI (y := x) (ρ := R) (r := ε) hK
  have hswap := integral_integral_swap (f := fun a b => g (x + a + b)) hF
  have avg0 : ∀ (h : EucSpace d → ℝ) (y : EucSpace d) (ρ : ℝ), ⨍ z in ball y ρ, h z =
      (volume.real (ball (0 : EucSpace d) ρ))⁻¹ * ∫ a in ball (0 : EucSpace d) ρ, h (y + a) :=
    fun h y ρ => by rw [SmallBalls.setAverage_ball_eq_zero_center, setAverage_eq, smul_eq_mul]
  have e1 : ⨍ z in ball x R, ⨍ w in ball z ε, g w = (volume.real (ball (0 : EucSpace d) R))⁻¹ *
      ((volume.real (ball (0 : EucSpace d) ε))⁻¹ *
        ∫ a in ball (0 : EucSpace d) R, ∫ b in ball (0 : EucSpace d) ε, g (x + a + b)) := by
    rw [avg0 (fun z => ⨍ w in ball z ε, g w) x R]
    simp only [avg0 g _ ε, integral_const_mul]
  have e2 : ⨍ z in ball x ε, ⨍ w in ball z R, g w = (volume.real (ball (0 : EucSpace d) R))⁻¹ *
      ((volume.real (ball (0 : EucSpace d) ε))⁻¹ *
        ∫ a in ball (0 : EucSpace d) R, ∫ b in ball (0 : EucSpace d) ε, g (x + a + b)) := by
    rw [avg0 (fun z => ⨍ w in ball z R, g w) x ε]
    simp only [avg0 g _ R, integral_const_mul]
    have e3 : ∫ b in ball (0 : EucSpace d) ε, ∫ a in ball (0 : EucSpace d) R, g (x + b + a) =
        ∫ b in ball (0 : EucSpace d) ε, ∫ a in ball (0 : EucSpace d) R, g (x + a + b) := by
      congr 1
      ext b
      congr 1
      ext a
      rw [add_right_comm]
    rw [e3, ← hswap]
    ring
  rw [e1, e2]

/-- FILL: if `z ∈ 𝔹(x, R)` then `𝔹(z, ε) ⊂ 𝔹̄(x, R + ε)`. -/
theorem ball_subset_closedBall_add {x z : EucSpace d} {R : ℝ} (ε : ℝ) (hz : z ∈ ball x R) :
    ball z ε ⊆ closedBall x (R + ε) := by
  intro w hw
  rw [mem_ball] at hz hw
  rw [mem_closedBall]
  calc dist w x ≤ dist w z + dist z x := dist_triangle _ _ _
    _ ≤ R + ε := by linarith

/-- Lines 708-709, "By Fubini's theorem, the two sides of `eq:twoavgs-change` equal `Avg_ε(Avg_R u)` and `Avg_ε(Avg_r u)`",
and lines 721-722: `Avg_R(Avg_ε u)(x) = Avg_ε(Avg_R u)(x)` for `u` superharmonic in `Ω` and `𝔹̄(x, R + ε) ⊂ Ω`. The function `u` is in
`L¹(𝔹̄(x, R + ε))` (compactness, `integrableOn_ae_ne_top`) and is replaced there by a strongly measurable representative of
its real part (FILL). -/
theorem setAverage_eBallAvg_comm {Ω : Set (EucSpace d)} {u : EucSpace d → EReal} (hu : IsSuperharmonicOn Ω u)
    {x : EucSpace d} {R ε : ℝ} (hsub : closedBall x (R + ε) ⊆ Ω) :
    ⨍ z in ball x R, eBallAvg u z ε = ⨍ z in ball x ε, eBallAvg u z R := by
  have hI := (SmallBalls.integrableOn_ae_ne_top hu (isCompact_closedBall x (R + ε)) hsub).1
  obtain ⟨g, hgm, hgI, hge⟩ := exists_stronglyMeasurable_rep hI
  have hrep : ∀ (ρ : ℝ) (z : EucSpace d), ball z ρ ⊆ closedBall x (R + ε) → eBallAvg u z ρ = ⨍ w in ball z ρ, g w :=
    fun ρ z hz => average_congr (ae_restrict_of_ae_restrict_of_subset hz hge)
  rw [setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun z hz => hrep ε z (ball_subset_closedBall_add ε hz)),
    setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun z hz =>
      hrep R z (by simpa [add_comm] using ball_subset_closedBall_add R hz))]
  exact setAverage_setAverage_comm hgm hgI

end LaplacianGrowth.Continuum.LscRepresentative
