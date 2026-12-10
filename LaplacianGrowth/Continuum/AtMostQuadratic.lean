import LaplacianGrowth.Continuum.Harnack
import LaplacianGrowth.Continuum.MinimumPrinciple
import LaplacianGrowth.Potential.BallGreenHarnack

/-!
# `p.continuumatmostquadratic`: a function between a subharmonic and a superharmonic quadratic perturbation
(`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Proposition `p.continuumatmostquadratic` (statement lines 936-941, proof lines 944-952): let `f` be a nonnegative continuous
function on `𝔹(0, R) ⊂ ℝ^d`, `λ > 0` and `1/2 ≤ β < 1`. If `f(x) + λ|x|²` is subharmonic and `f(x) - λ|x|²` is superharmonic
in `𝔹(0, R)`, then `f(x) ≤ C (f(0) + 8λ|x|²)` for every `x ∈ 𝔹(0, βR)`, `C = (1 + β)/(1 - β)^{d-1}`.

The proof is the book's (lines 944-952), in the book's order. Map of the Lean names to the book (FILL = a step the book leaves
to the reader):

* Line 944, "let `h` be the harmonic function on the ball `B = 𝔹(0, r)`, continuous on `B̄`, which agrees with `f` on `∂B`
  (Corollary `c.poisson-ball`)": `PoissonBall.exists_dirichlet_ball`, the library form of `c.poisson-ball` (existence).
* Line 944, "Since `f ≥ 0`, we have `h ≥ 0` in `B` by the minimum principle": `nonneg_of_dirichlet_ball`
  (`minimumPrinciple_majorize`, `l.minimumprinciple` (b), for the superharmonic function `h` and the harmonic function `0`).
* Lines 944-949, "Since the harmonic functions `h ± λr²` agree with `f_±` on `∂B`, by Lemma `l.minimumprinciple` (b) applied to
  the superharmonic functions `f_-` and `-f_+` we have `|f(z) - h(z)| ≤ λ(r² - |z|²)` for all `z ∈ B`" (display
  `eq:f_+upperbound`): `abs_sub_le_of_dirichlet_ball` (`minimumPrinciple_majorize` twice; FILL: `h ± λr²` is harmonic,
  `isMVHarmonicOn_add_const`).
* Line 950, "Since `|x|/r = β`, by the Harnack inequality in the form of the upper bound in `eq:harnack-center-bounds` (the
  display of lines 879-885; after rescaling) we have `h(x) ≤ C h(0)`": `harnack_upper_bound_ball`
  (`Harnack.harnack_center_bounds` for `z ↦ h(rz)`; FILL: the rescaling `𝔹(0, r) → 𝔹(0, 1)`, `isMVHarmonicOn_comp_smul_ball`,
  from `isHarmonicR_comp_smul_ball`).
* Lines 950-952, "Hence by `eq:f_+upperbound` at `x` and at `0`, `f(x) ≤ C h(0) + λr² ≤ C f(0) + (C + 1)λr² ≤ C (f(0) + 8λ|x|²)`,
  where in the last step we have used `r = |x|/β ≤ 2|x|` and `C ≥ 1`": `atMostQuadratic` (FILL: the arithmetic of the chain).
* Line 944, "The case `x = 0` is immediate since `C ≥ 1`": `one_le_constant` and the first case of `atMostQuadratic`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.AtMostQuadratic

open LaplacianGrowth.Continuum.PoissonBall

variable {d : ℕ}

/-! ### Harmonic functions: a constant, and the rescaling `𝔹(0, t) → 𝔹(0, 1)` -/

/-- FILL (line 944, "the harmonic functions `h ± λr²`"): a constant added to a function harmonic in `Ω` is harmonic in `Ω`. On
`U ∩ 𝔹(x, 1)`, where `U` is the neighbourhood of `x` given by the mean value property of `h`, the constant is integrable, and
the average of `h + c` over a ball is the average of `h` plus `c`. -/
theorem isMVHarmonicOn_add_const {Ω : Set (EucSpace d)} {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn Ω h) (c : ℝ) :
    IsMVHarmonicOn Ω (fun x => h x + c) := by
  intro x hx
  obtain ⟨U, hU, hint, hmv⟩ := hh x hx
  have hc : IntegrableOn (fun _ : EucSpace d => c) (ball x 1) := integrableOn_const measure_ball_lt_top.ne
  refine ⟨U ∩ ball x 1, inter_mem hU (ball_mem_nhds x one_pos),
    (hint.mono_set inter_subset_left).add (hc.mono_set inter_subset_right), fun y r hr hsub => ?_⟩
  have hi : IntegrableOn h (ball y r) := hint.mono_set (hsub.trans inter_subset_left)
  have hic : IntegrableOn (fun _ : EucSpace d => c) (ball y r) := integrableOn_const measure_ball_lt_top.ne
  have hpos : (volume : Measure (EucSpace d)) (ball y r) ≠ 0 := (measure_ball_pos volume y hr).ne'
  have hne : (volume : Measure (EucSpace d)).real (ball y r) ≠ 0 :=
    (ENNReal.toReal_pos hpos measure_ball_lt_top.ne).ne'
  have hsum : ⨍ z in ball y r, (h z + c) = (⨍ z in ball y r, h z) + c := by
    rw [setAverage_eq, setAverage_eq, integral_add hi hic, setIntegral_const, smul_add, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  show h y + c = ⨍ z in ball y r, (h z + c)
  rw [hsum, ← hmv y r hr (hsub.trans inter_subset_left)]

/-- FILL (line 950, "after rescaling"): harmonicity under `z ↦ tz`, in the mean value sense. If `u` is harmonic in `𝔹(0, t)`,
`t > 0`, then `z ↦ u(tz)` is harmonic in `𝔹(0, 1)`: `isHarmonicR_comp_smul_ball` (`Δ(u(t ·))(z) = t² (Δu)(tz)`) in the `C²`
characterization of line 375 in both directions. -/
theorem isMVHarmonicOn_comp_smul_ball (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) {u : EucSpace d → ℝ}
    (hu : IsMVHarmonicOn (ball (0 : EucSpace d) t) u) : IsMVHarmonicOn (ball (0 : EucSpace d) 1) (fun z => u (t • z)) :=
  (isMVHarmonicOn_iff_isHarmonicR hd isOpen_ball).2
    (LaplacianGrowth.BallGreenContinuous.isHarmonicR_comp_smul_ball ht
      ((isMVHarmonicOn_iff_isHarmonicR hd isOpen_ball).1 hu))

/-! ### The comparison on the ball `B = 𝔹(0, r)` -/

/-- Line 944, "Since `f ≥ 0`, we have `h ≥ 0` in `B` by the minimum principle": if `h` is continuous on `B̄`, harmonic in
`B = 𝔹(0, r)` and equal on `∂B` to a nonnegative function `f`, then `h ≥ 0` in `B`. The minimum principle `l.minimumprinciple`
(b) is applied to the superharmonic function `h` and the harmonic function `0`. -/
theorem nonneg_of_dirichlet_ball (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {f h : EucSpace d → ℝ}
    (hc : ContinuousOn h (closedBall 0 r)) (hh : IsMVHarmonicOn (ball 0 r) h)
    (hb : ∀ y ∈ sphere (0 : EucSpace d) r, h y = f y) (hf0 : ∀ y ∈ sphere (0 : EucSpace d) r, 0 ≤ f y) :
    ∀ z ∈ ball (0 : EucSpace d) r, 0 ≤ h z := by
  have hcl : closure (ball (0 : EucSpace d) r) = closedBall 0 r := closure_ball 0 hr.ne'
  have hfr : frontier (ball (0 : EucSpace d) r) = sphere 0 r := frontier_ball 0 hr.ne'
  have hlsc : LowerSemicontinuousOn (fun x => (h x : EReal)) (closure (ball (0 : EucSpace d) r)) := by
    rw [hcl]
    exact (continuous_coe_real_ereal.comp_continuousOn hc).lowerSemicontinuousOn
  have hzero : IsMVHarmonicOn (ball (0 : EucSpace d) r) (fun _ => (0 : ℝ)) := fun x _ =>
    isMVHarmonicOn_const d 0 x (mem_univ x)
  have key := minimumPrinciple_majorize hd Metric.isBounded_ball isOpen_ball (u := fun x => (h x : EReal))
    (fun x _ => EReal.coe_ne_bot _) hlsc hh.isSuperharmonicOn (h := fun _ => (0 : ℝ)) hzero
    continuousOn_const (fun x hx => by
      rw [hfr] at hx
      refine EReal.coe_le_coe_iff.2 ?_
      show (0 : ℝ) ≤ h x
      rw [hb x hx]
      exact hf0 x hx)
  intro z hz
  exact EReal.coe_le_coe_iff.1 (key z (subset_closure hz))

/-- Lines 944-949 (display `eq:f_+upperbound`): let `f` be continuous in `𝔹(0, R)`, `f + λ|x|²` subharmonic and `f - λ|x|²`
superharmonic in `𝔹(0, R)`, `0 < r < R`, and `h` continuous on `B̄`, harmonic in `B = 𝔹(0, r)` and equal to `f` on `∂B`. The
harmonic functions `h ± λr²` agree with `f_± = f ± λ|x|²` on `∂B` (there `|x| = r`), so Lemma `l.minimumprinciple` (b), applied to
the superharmonic functions `f_-` and `-f_+` (and the harmonic functions `h - λr²` and `-(h + λr²)`), gives `f_- ≥ h - λr²`
and `-f_+ ≥ -(h + λr²)` in `B̄`, that is `|f(z) - h(z)| ≤ λ(r² - |z|²)` for all `z ∈ B`. -/
theorem abs_sub_le_of_dirichlet_ball (hd : 1 ≤ d) {R r : ℝ} (hr : 0 < r) (hrR : r < R) {f h : EucSpace d → ℝ} {lam : ℝ}
    (hfc : ContinuousOn f (ball (0 : EucSpace d) R))
    (hsub : IsSubharmonicOn (ball (0 : EucSpace d) R) (fun x => ((f x + lam * ‖x‖ ^ 2 : ℝ) : EReal)))
    (hsup : IsSuperharmonicOn (ball (0 : EucSpace d) R) (fun x => ((f x - lam * ‖x‖ ^ 2 : ℝ) : EReal)))
    (hc : ContinuousOn h (closedBall 0 r)) (hh : IsMVHarmonicOn (ball 0 r) h)
    (hb : ∀ y ∈ sphere (0 : EucSpace d) r, h y = f y) :
    ∀ z ∈ ball (0 : EucSpace d) r, |f z - h z| ≤ lam * (r ^ 2 - ‖z‖ ^ 2) := by
  have hcl : closure (ball (0 : EucSpace d) r) = closedBall 0 r := closure_ball 0 hr.ne'
  have hfr : frontier (ball (0 : EucSpace d) r) = sphere 0 r := frontier_ball 0 hr.ne'
  have hBR : closedBall (0 : EucSpace d) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hbR : ball (0 : EucSpace d) r ⊆ ball 0 R := ball_subset_ball hrR.le
  have hfc' : ContinuousOn f (closedBall 0 r) := hfc.mono hBR
  have hq : ContinuousOn (fun x : EucSpace d => lam * ‖x‖ ^ 2) (closedBall 0 r) :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hsphere : ∀ x ∈ sphere (0 : EucSpace d) r, ‖x‖ = r := fun x hx => mem_sphere_zero_iff_norm.1 hx
  -- the lower bound: `f_-` against the harmonic function `h - λr²`
  have hlow : ∀ x ∈ closure (ball (0 : EucSpace d) r), h x + -(lam * r ^ 2) ≤ f x - lam * ‖x‖ ^ 2 := by
    have hlsc : LowerSemicontinuousOn (fun x => ((f x - lam * ‖x‖ ^ 2 : ℝ) : EReal)) (closure (ball (0 : EucSpace d) r)) := by
      rw [hcl]
      exact (continuous_coe_real_ereal.comp_continuousOn (hfc'.sub hq)).lowerSemicontinuousOn
    have key := minimumPrinciple_majorize hd Metric.isBounded_ball isOpen_ball
      (u := fun x => ((f x - lam * ‖x‖ ^ 2 : ℝ) : EReal)) (fun x _ => EReal.coe_ne_bot _) hlsc
      (IsSuperharmonicOn.mono hsup hbR) (h := fun x => h x + -(lam * r ^ 2)) (isMVHarmonicOn_add_const hh _)
      (by rw [hcl]; exact hc.add continuousOn_const) (fun x hx => by
        rw [hfr] at hx
        refine EReal.coe_le_coe_iff.2 (le_of_eq ?_)
        show h x + -(lam * r ^ 2) = f x - lam * ‖x‖ ^ 2
        rw [hb x hx, hsphere x hx]
        ring)
    intro x hx
    exact EReal.coe_le_coe_iff.1 (key x hx)
  -- the upper bound: `-f_+` against the harmonic function `-(h + λr²)`
  have hup : ∀ x ∈ closure (ball (0 : EucSpace d) r), -(h x + lam * r ^ 2) ≤ -(f x + lam * ‖x‖ ^ 2) := by
    have hneg : (fun x : EucSpace d => -((f x + lam * ‖x‖ ^ 2 : ℝ) : EReal)) =
        fun x => ((-(f x + lam * ‖x‖ ^ 2) : ℝ) : EReal) := funext fun x => (EReal.coe_neg _).symm
    have hlsc : LowerSemicontinuousOn (fun x => -((f x + lam * ‖x‖ ^ 2 : ℝ) : EReal))
        (closure (ball (0 : EucSpace d) r)) := by
      rw [hneg, hcl]
      exact (continuous_coe_real_ereal.comp_continuousOn (hfc'.add hq).neg).lowerSemicontinuousOn
    have key := minimumPrinciple_majorize hd Metric.isBounded_ball isOpen_ball
      (u := fun x => -((f x + lam * ‖x‖ ^ 2 : ℝ) : EReal)) (fun x _ => by
        show -((f x + lam * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊥
        rw [← EReal.coe_neg]
        exact EReal.coe_ne_bot _) hlsc
      (IsSuperharmonicOn.mono hsub hbR) (h := fun x => -(h x + lam * r ^ 2))
      (isMVHarmonicOn_add_const hh _).neg
      (by rw [hcl]; exact (hc.add continuousOn_const).neg) (fun x hx => by
        rw [hfr] at hx
        show ((-(h x + lam * r ^ 2) : ℝ) : EReal) ≤ -((f x + lam * ‖x‖ ^ 2 : ℝ) : EReal)
        rw [← EReal.coe_neg]
        refine EReal.coe_le_coe_iff.2 (le_of_eq ?_)
        rw [hb x hx, hsphere x hx])
    intro x hx
    have : ((-(h x + lam * r ^ 2) : ℝ) : EReal) ≤ -((f x + lam * ‖x‖ ^ 2 : ℝ) : EReal) := key x hx
    rwa [← EReal.coe_neg, EReal.coe_le_coe_iff] at this
  intro z hz
  have h1 := hlow z (subset_closure hz)
  have h2 := hup z (subset_closure hz)
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The Harnack inequality for `h` on the ball `𝔹(0, r)`, after rescaling -/

/-- Line 950, "Since `|x|/r = β`, by the Harnack inequality in the form of the upper bound in `eq:harnack-center-bounds` (the display
of lines 879-885; after rescaling) we have `h(x) ≤ C h(0)`": if `h ≥ 0` is harmonic in `𝔹(0, r)`, `r > 0`, `0 ≤ β < 1` and `|x| ≤ β r`, then
`h(x) ≤ (1 + β)/(1 - β)^{d-1} h(0)`. The function `z ↦ h(rz)` is nonnegative and harmonic in `𝔹(0, 1)`
(`isMVHarmonicOn_comp_smul_ball`), and `x/r ∈ 𝔹̄(0, β)`. -/
theorem harnack_upper_bound_ball (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {h : EucSpace d → ℝ}
    (hh0 : ∀ z ∈ ball (0 : EucSpace d) r, 0 ≤ h z) (hh : IsMVHarmonicOn (ball 0 r) h) {β : ℝ} (hβ : β < 1)
    {x : EucSpace d} (hx : ‖x‖ ≤ β * r) : h x ≤ (1 + β) / (1 - β) ^ (d - 1) * h 0 := by
  have hH := isMVHarmonicOn_comp_smul_ball hd hr hh
  have hH0 : ∀ z ∈ ball (0 : EucSpace d) 1, 0 ≤ h (r • z) := fun z hz => by
    refine hh0 _ ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
  have hw : r⁻¹ • x ∈ closedBall (0 : EucSpace d) β := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    linarith
  have := (Continuum.Harnack.harnack_center_bounds hd hH0 hH hβ hw).2
  simpa only [smul_inv_smul₀ hr.ne', smul_zero] using this

/-- The constant `C = (1 + β)/(1 - β)^{d-1}` is at least `1` for `0 ≤ β < 1`
(line 944, "since `C ≥ 1`"; line 952, "and `C ≥ 1`"). -/
theorem one_le_constant {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : 1 ≤ (1 + β) / (1 - β) ^ (d - 1) := by
  have hpos : 0 < (1 - β) ^ (d - 1) := pow_pos (sub_pos.2 hβ1) _
  rw [one_le_div hpos]
  have : (1 - β) ^ (d - 1) ≤ 1 := pow_le_one₀ (sub_nonneg.2 hβ1.le) (by linarith)
  linarith

/-! ### The proposition -/

/-- `p.continuumatmostquadratic` (65beea4 lines 936-952): let `d ≥ 1`, `f` be nonnegative and continuous on `𝔹(0, R) ⊂ ℝ^d`,
`λ > 0` and `1/2 ≤ β < 1`. If `f + λ|x|²` is subharmonic and `f - λ|x|²` is superharmonic in `𝔹(0, R)`, then
`f(x) ≤ C (f(0) + 8λ|x|²)` for every `x ∈ 𝔹(0, βR)`, `C = (1 + β)/(1 - β)^{d-1}`.

The proof is the book's (lines 944-952). The case `x = 0` is `C ≥ 1` (`one_le_constant`). For `x ≠ 0` let `r = |x|/β < R`, and
let `h` be the harmonic function on `B = 𝔹(0, r)`, continuous on `B̄`, with `h = f` on `∂B` (`exists_dirichlet_ball`, i.e.
`c.poisson-ball`). Then `h ≥ 0` in `B` (`nonneg_of_dirichlet_ball`), `|f - h| ≤ λ(r² - |z|²)` in `B`
(`abs_sub_le_of_dirichlet_ball`, display `eq:f_+upperbound`), and `h(x) ≤ C h(0)` (`harnack_upper_bound_ball`, as
`|x|/r = β`). Hence `f(x) ≤ C h(0) + λr² ≤ C f(0) + (C + 1) λr² ≤ C (f(0) + 8λ|x|²)`, by `eq:f_+upperbound` at `x` and at `0`, and
`r = |x|/β ≤ 2|x|`, `C ≥ 1` (FILL: the arithmetic of the last step). -/
theorem atMostQuadratic (hd : 1 ≤ d) {R : ℝ} {f : EucSpace d → ℝ} (hf0 : ∀ x ∈ ball (0 : EucSpace d) R, 0 ≤ f x)
    (hfc : ContinuousOn f (ball (0 : EucSpace d) R)) {lam β : ℝ} (hlam : 0 < lam) (hβ1 : 1 / 2 ≤ β) (hβ2 : β < 1)
    (hsub : IsSubharmonicOn (ball (0 : EucSpace d) R) (fun x => ((f x + lam * ‖x‖ ^ 2 : ℝ) : EReal)))
    (hsup : IsSuperharmonicOn (ball (0 : EucSpace d) R) (fun x => ((f x - lam * ‖x‖ ^ 2 : ℝ) : EReal)))
    {x : EucSpace d} (hx : x ∈ ball (0 : EucSpace d) (β * R)) :
    f x ≤ (1 + β) / (1 - β) ^ (d - 1) * (f 0 + 8 * lam * ‖x‖ ^ 2) := by
  have hβ0 : 0 < β := by linarith
  have hC : 1 ≤ (1 + β) / (1 - β) ^ (d - 1) := one_le_constant hβ0.le hβ2
  set C : ℝ := (1 + β) / (1 - β) ^ (d - 1) with hCdef
  have hxR : ‖x‖ < β * R := mem_ball_zero_iff.1 hx
  have hRpos : 0 < R := by
    by_contra hR
    push Not at hR
    nlinarith [mul_nonneg hβ0.le (neg_nonneg.2 hR), norm_nonneg x]
  rcases eq_or_ne x 0 with rfl | hx0
  · -- the case `x = 0`
    have h0 := hf0 0 (mem_ball_self hRpos)
    have h1 : f 0 ≤ C * f 0 := by nlinarith
    simpa using h1
  -- `x ≠ 0`: `r = |x|/β < R`
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = ‖x‖ / β := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ div_pos hxpos hβ0
  have hrR : r < R := by
    rw [hrdef, div_lt_iff₀ hβ0]
    linarith
  have hxr : ‖x‖ = β * r := by
    rw [hrdef]
    field_simp
  have hBR : closedBall (0 : EucSpace d) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hFc : ContinuousOn f (sphere (0 : EucSpace d) r) := hfc.mono (sphere_subset_closedBall.trans hBR)
  -- the harmonic function `h` on `B = 𝔹(0, r)` with boundary values `f` (`c.poisson-ball`)
  obtain ⟨h, hc, hh, hb, -, -⟩ := exists_dirichlet_ball hd (0 : EucSpace d) hr hFc
  have hnn : ∀ z ∈ ball (0 : EucSpace d) r, 0 ≤ h z :=
    nonneg_of_dirichlet_ball hd hr hc hh hb fun y hy => hf0 y (hBR (sphere_subset_closedBall hy))
  have hcmp := abs_sub_le_of_dirichlet_ball hd hr hrR hfc hsub hsup hc hh hb
  have hxB : x ∈ ball (0 : EucSpace d) r := by
    rw [mem_ball_zero_iff, hxr]
    exact mul_lt_of_lt_one_left hr hβ2
  have h0B : (0 : EucSpace d) ∈ ball (0 : EucSpace d) r := mem_ball_self hr
  -- `h(x) ≤ C h(0)`
  have hHarnack : h x ≤ C * h 0 := harnack_upper_bound_ball hd hr hnn hh hβ2 (le_of_eq hxr)
  have hx1 := (abs_le.1 (hcmp x hxB)).2
  have h01 := (abs_le.1 (hcmp 0 h0B)).1
  simp only [norm_zero] at h01
  -- `f(x) ≤ C h(0) + λr² ≤ C f(0) + (C + 1) λr²`
  have hr2 : r ≤ 2 * ‖x‖ := by
    rw [hrdef, div_le_iff₀ hβ0]
    nlinarith
  have hr2' : r ^ 2 ≤ 4 * ‖x‖ ^ 2 := by nlinarith
  have hstep : f x ≤ C * f 0 + (C + 1) * (lam * r ^ 2) := by
    have h0 : h 0 ≤ f 0 + lam * r ^ 2 := by nlinarith
    have h1 : C * h 0 ≤ C * (f 0 + lam * r ^ 2) := mul_le_mul_of_nonneg_left h0 (by linarith)
    have hxx : 0 ≤ lam * ‖x‖ ^ 2 := by positivity
    nlinarith
  have hlr : lam * r ^ 2 ≤ lam * (4 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hr2' hlam.le
  have hlr0 : 0 ≤ lam * r ^ 2 := by positivity
  have h3 : (C + 1) * (lam * r ^ 2) ≤ 2 * C * (lam * (4 * ‖x‖ ^ 2)) :=
    mul_le_mul (by linarith) hlr hlr0 (by linarith)
  nlinarith

end LaplacianGrowth.Continuum.AtMostQuadratic
