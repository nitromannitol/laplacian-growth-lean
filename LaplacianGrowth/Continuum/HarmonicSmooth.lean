import LaplacianGrowth.Continuum.Basic
import LaplacianGrowth.Continuum.MinimumPrinciple
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Harmonic functions are infinitely differentiable (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Section `s.harmonic`, lines 56-118: the mollifier `η` (eq. `mollifier-example`, lines 57-66), the convolution as a mixture
of averaging operators (eq. `mixtureofaverages`, lines 92-103), and `t.harmonicsmooth` (lines 105-116).

The proof follows the book's proof, in the book's order:

* **H1** (lines 57-64): `η(x) = C_d e^{1/(|x|²-1)}` for `|x| < 1`, `0` otherwise, with `C_d` chosen so that `∫ η = 1`
  (`mollifier`, `integral_mollifier`); `η` is `C^∞`, nonnegative, supported in `𝔹(0, 1)`, radial with the weakly decreasing
  profile `V(ρ) = C_d e^{1/(ρ²-1)}`; `φ_ε(y) = ε^{-d} η(y/ε)` (line 112, `mollifierScaled`) has the profile
  `mollifierProfile d ε`, which is `C^∞`, weakly decreasing on `[0, ∞)` and vanishes on `[ε, ∞)`.
* **H2** (lines 92-103): for a spherically symmetric `v(y) = V(|y|)` with `V` of class `C¹` vanishing on `[ε, ∞)`:
  `v(y) = ∫_0^ε (-V'(r)) 1_{𝔹(0,r)}(y) dr` by the fundamental theorem of calculus (`radial_eq_integral_ball`), hence by
  Fubini's theorem the mixture of averages `(u * v)(x) = ∫_0^ε (-V'(r)) ω_d r^d Avg_r u(x) dr`
  (`convolution_radial_eq_mixtureOfAverages`); taking `u ≡ 1` gives the total mass of the weights
  (`integral_mixtureWeights`), whence `(u * v)(x) = a ∫ v` whenever `Avg_r u(x) = a` for `0 < r < ε`
  (`convolution_radial_eq_mul_integral`).
* **H3** (lines 111-115): `ũ = u 1_U` for `U = 𝔹(x₀, 2ε)`: `(ũ * φ_ε)(x) = u(x)` on `𝔹(x₀, ε)`
  (`convolution_mollifierScaled_indicator_eq`).
* **H4** (lines 66-90 and 115): `ũ * φ_ε` is infinitely differentiable. The book's derivation (differentiation under the
  integral sign, lines 85-90, by dominated convergence) is Mathlib's `HasCompactSupport.contDiff_convolution_right`, which is
  used as it stands (`contDiff_convolution_indicator_mollifierScaled`).
* **H5** (line 115): `u` is `C^∞` at `x₀` (`IsMVHarmonicAt.contDiffAt`), hence on `Ω` (`IsMVHarmonicOn.contDiffOn`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum

/-! ### H1: the mollifier (lines 57-66, 112) -/

section Mollifier

variable (d : ℕ)

/-- The unnormalised mollifier `x ↦ e^{1/(|x|²-1)}` for `|x| < 1`, `0` for `|x| ≥ 1` (65beea4 line 59, eq. `mollifier-example`
without the constant `C_d`): Mathlib's `expNegInvGlue (1 - |x|²)`, with `expNegInvGlue t = e^{-1/t}` for `t > 0` and `0`
otherwise (`mollifierBump_eq_exp`). -/
noncomputable def mollifierBump (x : EucSpace d) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)

/-- `mollifierBump` is the book's `e^{1/(|x|²-1)}` for `|x| < 1` (65beea4 line 60). -/
theorem mollifierBump_eq_exp {x : EucSpace d} (hx : ‖x‖ < 1) :
    mollifierBump d x = Real.exp (1 / (‖x‖ ^ 2 - 1)) := by
  have h : ¬ (1 - ‖x‖ ^ 2 ≤ 0) := by nlinarith [norm_nonneg x]
  simp only [mollifierBump, expNegInvGlue, h, if_false]
  congr 1
  rw [one_div, ← inv_neg, neg_sub]

/-- `mollifierBump` vanishes for `|x| ≥ 1` (65beea4 line 61). -/
theorem mollifierBump_eq_zero {x : EucSpace d} (hx : 1 ≤ ‖x‖) : mollifierBump d x = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith [norm_nonneg x])

theorem mollifierBump_nonneg (x : EucSpace d) : 0 ≤ mollifierBump d x := expNegInvGlue.nonneg _

theorem mollifierBump_pos {x : EucSpace d} (hx : ‖x‖ < 1) : 0 < mollifierBump d x :=
  expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg x])

/-- `mollifierBump` is `C^∞` (the flat junction of `expNegInvGlue` at `0`, composed with `x ↦ 1 - |x|²`). -/
theorem contDiff_mollifierBump : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifierBump d) :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem hasCompactSupport_mollifierBump : HasCompactSupport (mollifierBump d) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : EucSpace d) 1) fun x hx =>
    mollifierBump_eq_zero d (by
      have : 1 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hx
      exact this.le)

/-- `∫ e^{1/(|x|²-1)} dx > 0`, so that the normalizing constant `C_d` of 65beea4 line 64 exists. FILL (the book chooses
`C_d` without comment): a continuous nonnegative function with compact support that is positive at `0`. -/
theorem integral_mollifierBump_pos : 0 < ∫ x, mollifierBump d x :=
  Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (contDiff_mollifierBump d).continuous (hasCompactSupport_mollifierBump d) (mollifierBump_nonneg d)
    (mollifierBump_pos d (by simp)).ne'

/-- The normalizing constant `C_d` of the mollifier (65beea4 line 64): `C_d = (∫ e^{1/(|x|²-1)} dx)⁻¹`. -/
noncomputable def mollifierConst : ℝ := (∫ x, mollifierBump d x)⁻¹

theorem mollifierConst_pos : 0 < mollifierConst d := inv_pos.2 (integral_mollifierBump_pos d)

/-- The mollifier `η(x) = C_d e^{1/(|x|²-1)}` for `|x| < 1`, `η(x) = 0` for `|x| ≥ 1` (65beea4 lines 58-63, eq.
`mollifier-example`). -/
noncomputable def mollifier (x : EucSpace d) : ℝ := mollifierConst d * mollifierBump d x

/-- `η` is `C^∞` (65beea4 line 57). -/
theorem contDiff_mollifier : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifier d) :=
  contDiff_const.mul (contDiff_mollifierBump d)

/-- `η ≥ 0` (65beea4 line 57). -/
theorem mollifier_nonneg (x : EucSpace d) : 0 ≤ mollifier d x :=
  mul_nonneg (mollifierConst_pos d).le (mollifierBump_nonneg d x)

/-- `η` is supported in the unit ball (65beea4 lines 57, 61). -/
theorem mollifier_eq_zero {x : EucSpace d} (hx : 1 ≤ ‖x‖) : mollifier d x = 0 := by
  simp [mollifier, mollifierBump_eq_zero d hx]

/-- `∫ η = 1` (65beea4 line 64): the choice of `C_d`. -/
theorem integral_mollifier : ∫ x, mollifier d x = 1 := by
  have h : ∫ x, mollifier d x = ∫ x, mollifierConst d * mollifierBump d x := rfl
  rw [h, integral_const_mul, mollifierConst]
  exact inv_mul_cancel₀ (integral_mollifierBump_pos d).ne'

variable {d}

/-- The rescaled mollifier `φ_ε(y) = ε^{-d} η(y/ε)` (65beea4 line 112). -/
noncomputable def mollifierScaled (d : ℕ) (ε : ℝ) (y : EucSpace d) : ℝ := (ε ^ d)⁻¹ * mollifier d (ε⁻¹ • y)

/-- The radial profile of `φ_ε`: `φ_ε(y) = V(|y|)` with `V(ρ) = ε^{-d} C_d e^{1/((ρ/ε)²-1)}` (`ρ < ε`), the profile `V` of
65beea4 line 92 (`mollifierScaled_eq`); for `ε = 1` it is the profile `V(ρ) = C_d e^{1/(ρ²-1)}` of `η`. -/
noncomputable def mollifierProfile (d : ℕ) (ε : ℝ) (ρ : ℝ) : ℝ :=
  (ε ^ d)⁻¹ * (mollifierConst d * expNegInvGlue (1 - (ε⁻¹ * ρ) ^ 2))

/-- `φ_ε` is spherically symmetric with profile `V` (65beea4 lines 57, 92). -/
theorem mollifierScaled_eq {ε : ℝ} (hε : 0 < ε) (y : EucSpace d) :
    mollifierScaled d ε y = mollifierProfile d ε ‖y‖ := by
  simp only [mollifierScaled, mollifier, mollifierBump, mollifierProfile, norm_smul, norm_inv,
    Real.norm_of_nonneg hε.le]

/-- `φ_ε ∈ C^∞(ℝ^d)` (65beea4 line 115). -/
theorem contDiff_mollifierScaled (d : ℕ) (ε : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifierScaled d ε) :=
  contDiff_const.mul ((contDiff_mollifier d).comp (contDiff_const_smul ε⁻¹))

/-- The profile `V` of `φ_ε` is `C^∞` (65beea4 line 92, "`V` is smooth"). -/
theorem contDiff_mollifierProfile (d : ℕ) (ε : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifierProfile d ε) :=
  contDiff_const.mul (contDiff_const.mul ((expNegInvGlue.contDiff (n := ⊤)).comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).pow 2))))

/-- `V` vanishes on `[ε, ∞)` (65beea4 line 92). -/
theorem mollifierProfile_eq_zero {ε : ℝ} (hε : 0 < ε) {ρ : ℝ} (hρ : ε ≤ ρ) : mollifierProfile d ε ρ = 0 := by
  have h1 : 1 ≤ ε⁻¹ * ρ := by
    rw [inv_mul_eq_div, le_div_iff₀ hε]
    linarith
  simp [mollifierProfile, expNegInvGlue.zero_of_nonpos (by nlinarith : 1 - (ε⁻¹ * ρ) ^ 2 ≤ 0)]

/-- `V` is weakly decreasing on `[0, ∞)` (65beea4 line 92). -/
theorem antitoneOn_mollifierProfile {ε : ℝ} (hε : 0 < ε) : AntitoneOn (mollifierProfile d ε) (Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ ε⁻¹ * a := mul_nonneg (inv_nonneg.2 hε.le) ha
  have hle : ε⁻¹ * a ≤ ε⁻¹ * b := mul_le_mul_of_nonneg_left hab (inv_nonneg.2 hε.le)
  have hsq : (ε⁻¹ * a) ^ 2 ≤ (ε⁻¹ * b) ^ 2 := pow_le_pow_left₀ ha' hle 2
  have hglue := expNegInvGlue.monotone (show 1 - (ε⁻¹ * b) ^ 2 ≤ 1 - (ε⁻¹ * a) ^ 2 by linarith)
  have hc : 0 ≤ (ε ^ d)⁻¹ * mollifierConst d :=
    mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le d)) (mollifierConst_pos d).le
  simp only [mollifierProfile, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hglue hc

/-- The weights `-V'(r)` of the mixture of averages are nonnegative (65beea4 lines 92, 102). -/
theorem neg_deriv_mollifierProfile_nonneg {ε : ℝ} (hε : 0 < ε) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ -deriv (mollifierProfile d ε) ρ := by
  set g : ℝ → ℝ := fun t => mollifierProfile d ε (max t 0) with hg
  have hanti : Antitone g := fun a b hab =>
    antitoneOn_mollifierProfile hε (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have heq : g =ᶠ[𝓝 ρ] mollifierProfile d ε := by
    filter_upwards [Ioi_mem_nhds hρ] with t ht
    simp [hg, max_eq_left (le_of_lt (mem_Ioi.1 ht))]
  rw [neg_nonneg, ← heq.deriv_eq]
  exact hanti.deriv_nonpos

/-- `∫ φ_ε = 1` (65beea4 line 112, where `φ_ε` is used as a mollifier). FILL (the book does not compute it): the change of
variables `y ↦ y/ε` gives `∫ η(y/ε) dy = ε^d ∫ η = ε^d`. -/
theorem integral_mollifierScaled {ε : ℝ} (hε : 0 < ε) : ∫ y, mollifierScaled d ε y = 1 := by
  unfold mollifierScaled
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume (mollifier d) ε, integral_mollifier,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hε d)]
  simp [(pow_pos hε d).ne']

/-- `φ_ε ≥ 0`. -/
theorem mollifierScaled_nonneg {ε : ℝ} (hε : 0 < ε) (y : EucSpace d) : 0 ≤ mollifierScaled d ε y :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le d)) (mollifier_nonneg d _)

/-- `φ_ε` is supported in `𝔹̄(0, ε)` (65beea4 line 92: `V` vanishes on `[ε, ∞)`). -/
theorem mollifierScaled_eq_zero {ε : ℝ} (hε : 0 < ε) {y : EucSpace d} (hy : ε ≤ ‖y‖) :
    mollifierScaled d ε y = 0 := by
  rw [mollifierScaled_eq hε, mollifierProfile_eq_zero hε hy]

/-- `φ_ε` has compact support (65beea4 line 85, "bounded support"). -/
theorem hasCompactSupport_mollifierScaled {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mollifierScaled d ε) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : EucSpace d) ε) fun y hy =>
    mollifierScaled_eq_zero hε (by
      have : ε < ‖y‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hy
      exact this.le)

end Mollifier


/-! ### H2: the mixture of averages (lines 92-103) -/

section Mixture

variable {d : ℕ} {V : ℝ → ℝ} {ε : ℝ}

/-- The fundamental theorem of calculus step of 65beea4 lines 92-96: for a radial `v(y) = V(|y|)` with `V` of class `C¹`
vanishing on `[ε, ∞)`, `v(y) = ∫_0^ε (-V'(r)) 1_{𝔹(0,r)}(y) dr`, where `1_{𝔹(0,r)}(y) = 1` if `|y| < r` and `0` otherwise.
FILL (the book writes the formula without cases): for `|y| < ε` the integrand is `-V'` on `(|y|, ε)`, so the integral is
`V(|y|) - V(ε) = V(|y|)`; for `|y| ≥ ε` it vanishes on `(0, ε)` and `V(|y|) = 0`. -/
theorem radial_eq_integral_ball (hV : ContDiff ℝ 1 V) (hVε : ∀ ρ, ε ≤ ρ → V ρ = 0) (z : EucSpace d) :
    V ‖z‖ = ∫ r in Ioo 0 ε, (-deriv V r) * (if ‖z‖ < r then (1 : ℝ) else 0) := by
  have hint : ∀ r : ℝ, (-deriv V r) * (if ‖z‖ < r then (1 : ℝ) else 0) =
      (Ioi ‖z‖).indicator (fun r => -deriv V r) r := by
    intro r
    by_cases h : ‖z‖ < r <;> simp [Set.indicator, h]
  simp_rw [hint]
  rw [setIntegral_indicator measurableSet_Ioi]
  by_cases hz : ‖z‖ < ε
  · have hset : Ioo 0 ε ∩ Ioi ‖z‖ = Ioo ‖z‖ ε := by
      ext r
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩
        exact ⟨⟨lt_of_le_of_lt (norm_nonneg z) h2, h1⟩, h2⟩
    have hderiv : ∀ r ∈ uIcc ‖z‖ ε, HasDerivAt (fun r => -V r) (-deriv V r) r := fun r _ =>
      ((hV.differentiable (by simp) r).hasDerivAt).neg
    rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hV.continuous_deriv_one.neg).intervalIntegrable _ _)]
    simp [hVε ε le_rfl]
  · have hz' : ε ≤ ‖z‖ := not_lt.1 hz
    have hset : Ioo 0 ε ∩ Ioi ‖z‖ = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun r hr => ?_
      have h1 : r < ε := hr.1.2
      have h2 : ‖z‖ < r := hr.2
      linarith
    rw [hset, setIntegral_empty, hVε _ hz']

/-- The mixture of averages in terms of ball integrals (65beea4 eq. `mixtureofaverages`, line 99, before the rewriting
`∫_{𝔹(x,r)} u = ω_d r^d Avg_r u(x)`): for `u` integrable on `𝔹(x, ε)` and a radial `v(y) = V(|y|)` as in
`radial_eq_integral_ball`, `(u * v)(x) = ∫_0^ε (-V'(r)) ∫_{𝔹(x,r)} u dr`. Proof as in the book (lines 92-98): the
fundamental theorem of calculus (`radial_eq_integral_ball`) for `v(x - y)`, then Fubini's theorem. FILL (the book applies
Fubini's theorem without comment): the integrand `(y, r) ↦ u(y) (-V'(r)) 1_{|x-y|<r}` on `ℝ^d × (0, ε)` is dominated by
`M |u(y)| 1_{𝔹(x,ε)}(y)` with `M = sup_{[0,ε]} |V'|` (`V'` is continuous), and `u(y) v(x - y)` vanishes for
`y ∉ 𝔹(x, ε)`, so only `u 1_{𝔹(x,ε)} ∈ L¹(ℝ^d)` enters. -/
theorem convolution_radial_eq_integral_ball (hV : ContDiff ℝ 1 V) (hε : 0 < ε)
    (hVε : ∀ ρ, ε ≤ ρ → V ρ = 0) {f : EucSpace d → ℝ} (x : EucSpace d) (hf : IntegrableOn f (ball x ε)) :
    convolution f (fun y => V ‖y‖) (ContinuousLinearMap.mul ℝ ℝ) volume x =
      ∫ r in Ioo 0 ε, (-deriv V r) * ∫ y in ball x r, f y := by
  obtain ⟨g, hg⟩ : ∃ g : EucSpace d → ℝ, g = (ball x ε).indicator f := ⟨_, rfl⟩
  have hgint : Integrable g := hg ▸ hf.integrable_indicator measurableSet_ball
  -- the convolution at `x` only sees `f` on `𝔹(x, ε)`
  have hconv : convolution f (fun y => V ‖y‖) (ContinuousLinearMap.mul ℝ ℝ) volume x =
      ∫ y, g y * V ‖x - y‖ := by
    rw [convolution_mul]
    congr 1
    funext y
    by_cases hy : y ∈ ball x ε
    · simp [hg, indicator_of_mem hy]
    · have h1 : ¬ ‖y - x‖ < ε := fun h => hy (mem_ball_iff_norm.2 h)
      rw [norm_sub_rev] at h1
      simp [hg, indicator_of_notMem hy, hVε _ (not_lt.1 h1)]
  rw [hconv]
  -- the fundamental theorem of calculus, pointwise in `y`
  have h1 : ∀ y, g y * V ‖x - y‖ =
      ∫ r in Ioo 0 ε, g y * ((-deriv V r) * (if ‖x - y‖ < r then (1 : ℝ) else 0)) := by
    intro y
    rw [integral_const_mul, ← radial_eq_integral_ball hV hVε (x - y)]
  -- integrability on the product
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ r ∈ Icc 0 ε, ‖deriv V r‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn hV.continuous_deriv_one.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM ε ⟨hε.le, le_rfl⟩)
  have hprod : Integrable (Function.uncurry fun (y : EucSpace d) (r : ℝ) =>
      g y * ((-deriv V r) * (if ‖x - y‖ < r then (1 : ℝ) else 0)))
      (volume.prod (volume.restrict (Ioo 0 ε))) := by
    have hB : Integrable (fun p : EucSpace d × ℝ => ‖g p.1‖ * M)
        (volume.prod (volume.restrict (Ioo 0 ε))) :=
      hgint.norm.mul_prod (integrable_const M)
    refine hB.mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun p : EucSpace d × ℝ => g p.1)
          (volume.prod (volume.restrict (Ioo 0 ε))) :=
        hgint.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hm2 : AEStronglyMeasurable (fun p : EucSpace d × ℝ => -deriv V p.2)
          (volume.prod (volume.restrict (Ioo 0 ε))) :=
        (hV.continuous_deriv_one.neg.aestronglyMeasurable (μ := volume.restrict (Ioo 0 ε))
          ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hm3 : Measurable (fun p : EucSpace d × ℝ => if ‖x - p.1‖ < p.2 then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const measurable_const
      exact hm1.mul (hm2.mul hm3.aestronglyMeasurable)
    · have hae : ∀ᵐ p ∂((volume : Measure (EucSpace d)).prod (volume.restrict (Ioo 0 ε))), p.2 ∈ Ioo 0 ε :=
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (EucSpace d)))
          (ν := volume.restrict (Ioo 0 ε))).ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hae] with p hp
      show ‖g p.1 * ((-deriv V p.2) * (if ‖x - p.1‖ < p.2 then (1 : ℝ) else 0))‖ ≤ ‖g p.1‖ * M
      have h1 : ‖(if ‖x - p.1‖ < p.2 then (1 : ℝ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      have h2 : ‖-deriv V p.2‖ ≤ M := by
        rw [norm_neg]
        exact hM _ (Ioo_subset_Icc_self hp)
      rw [norm_mul, norm_mul]
      calc ‖g p.1‖ * (‖-deriv V p.2‖ * ‖(if ‖x - p.1‖ < p.2 then (1 : ℝ) else 0)‖)
          ≤ ‖g p.1‖ * (M * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (norm_nonneg _) hM0) (norm_nonneg _)
        _ = ‖g p.1‖ * M := by rw [mul_one]
  simp_rw [h1]
  rw [integral_integral_swap hprod]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have h2 : ∀ y, g y * ((-deriv V r) * (if ‖x - y‖ < r then (1 : ℝ) else 0)) =
      (-deriv V r) * (ball x r).indicator f y := by
    intro y
    by_cases hy : y ∈ ball x r
    · have hy' : ‖x - y‖ < r := by
        rw [norm_sub_rev]
        exact mem_ball_iff_norm.1 hy
      have hyε : y ∈ ball x ε := ball_subset_ball hr.2.le hy
      rw [if_pos hy', hg, indicator_of_mem hyε, indicator_of_mem hy]
      ring
    · have hy' : ¬ ‖x - y‖ < r := fun h => hy (mem_ball_iff_norm.2 (by rwa [norm_sub_rev]))
      rw [if_neg hy', indicator_of_notMem hy]
      ring
  simp_rw [h2]
  rw [integral_const_mul, integral_indicator measurableSet_ball]

/-- `∫_{𝔹(x, r)} f = ω_d r^d ⨍_{𝔹(x, r)} f` (65beea4 lines 22, 99: `Avg_r u (x) = (ω_d r^d)⁻¹ ∫_{𝔹(x,r)} u`). -/
theorem setIntegral_ball_eq_mul_average (hd : 1 ≤ d) (f : EucSpace d → ℝ) (x : EucSpace d) {r : ℝ}
    (hr : 0 < r) : ∫ y in ball x r, f y = unitBallVolume d * r ^ d * ⨍ y in ball x r, f y := by
  rw [← volume_real_ball hd x hr.le]
  exact (measure_smul_setAverage f measure_ball_lt_top.ne).symm

/-- Eq. `mixtureofaverages` (65beea4 lines 92-101): for a radial `v(y) = V(|y|)` with `V` of class `C¹` vanishing on
`[ε, ∞)` and `u` integrable on `𝔹(x, ε)` (the book: `u` locally integrable),
`(u * v)(x) = ∫_0^ε (-V'(r)) ω_d r^d Avg_r u(x) dr`. -/
theorem convolution_radial_eq_mixtureOfAverages (hd : 1 ≤ d) (hV : ContDiff ℝ 1 V) (hε : 0 < ε)
    (hVε : ∀ ρ, ε ≤ ρ → V ρ = 0) {f : EucSpace d → ℝ} (x : EucSpace d) (hf : IntegrableOn f (ball x ε)) :
    convolution f (fun y => V ‖y‖) (ContinuousLinearMap.mul ℝ ℝ) volume x =
      ∫ r in Ioo 0 ε, (-deriv V r) * (unitBallVolume d * r ^ d * ⨍ y in ball x r, f y) := by
  rw [convolution_radial_eq_integral_ball hV hε hVε x hf]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [setIntegral_ball_eq_mul_average hd f x hr.1]

/-- "Taking `u ≡ 1` shows that the nonnegative weights in this integral have total mass `1`" (65beea4 lines 102-103):
`∫_0^ε (-V'(r)) ω_d r^d dr = ∫ v`, the mixture of averages (`convolution_radial_eq_integral_ball`) for `u ≡ 1` at `x = 0`.
(The weights are nonnegative when `V` is weakly decreasing, `neg_deriv_mollifierProfile_nonneg`; for a mollifier `∫ v = 1`.) -/
theorem integral_mixtureWeights (hd : 1 ≤ d) (hV : ContDiff ℝ 1 V) (hε : 0 < ε)
    (hVε : ∀ ρ, ε ≤ ρ → V ρ = 0) :
    ∫ r in Ioo 0 ε, (-deriv V r) * (unitBallVolume d * r ^ d) = ∫ y : EucSpace d, V ‖y‖ := by
  have h := convolution_radial_eq_integral_ball (d := d) hV hε hVε (f := fun _ => (1 : ℝ)) 0
    (integrableOn_const measure_ball_lt_top.ne)
  rw [convolution_mul] at h
  simp only [one_mul, zero_sub, norm_neg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_ball hd 0 hr.1.le]

/-- The consequence of eq. `mixtureofaverages` used by the proof of `t.harmonicsmooth` (65beea4 lines 114-115, "by
`mixtureofaverages` with `v = φ_ε` and the normalization of its weights"): if `Avg_r u(x) = a` for all `0 < r < ε`, then
`(u * v)(x) = a ∫ v`. -/
theorem convolution_radial_eq_mul_integral (hd : 1 ≤ d) (hV : ContDiff ℝ 1 V) (hε : 0 < ε)
    (hVε : ∀ ρ, ε ≤ ρ → V ρ = 0) {f : EucSpace d → ℝ} (x : EucSpace d) (hf : IntegrableOn f (ball x ε))
    {a : ℝ} (ha : ∀ r ∈ Ioo 0 ε, ⨍ y in ball x r, f y = a) :
    convolution f (fun y => V ‖y‖) (ContinuousLinearMap.mul ℝ ℝ) volume x = a * ∫ y : EucSpace d, V ‖y‖ := by
  rw [convolution_radial_eq_mixtureOfAverages hd hV hε hVε x hf, ← integral_mixtureWeights hd hV hε hVε,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [ha r hr]
  ring

end Mixture

/-! ### H3-H5: the proof of `t.harmonicsmooth` (lines 105-116) -/

section Smooth

variable {d : ℕ}

/-- H3 (65beea4 lines 111-115): let `u ∈ L¹(U)` for `U = 𝔹(x₀, 2ε)` with `Avg_r u(x) = u(x)` whenever `𝔹(x, r) ⊂ U`, and
let `ũ` be `u` extended by zero outside `U`. For `x ∈ 𝔹(x₀, ε)` the convolution `(ũ * φ_ε)(x)` uses only values of `u` in
`U` (`𝔹(x, r) ⊂ U` for `r < ε`), so by eq. `mixtureofaverages` and the normalization `∫ φ_ε = 1`,
`(ũ * φ_ε)(x) = u(x)`. -/
theorem convolution_mollifierScaled_indicator_eq (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x₀ : EucSpace d} {ε : ℝ}
    (hε : 0 < ε) (hint : IntegrableOn u (ball x₀ (2 * ε)))
    (hmv : ∀ y : EucSpace d, ∀ r : ℝ, 0 < r → ball y r ⊆ ball x₀ (2 * ε) → u y = ⨍ z in ball y r, u z)
    {x : EucSpace d} (hx : x ∈ ball x₀ ε) :
    convolution ((ball x₀ (2 * ε)).indicator u) (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume x =
      u x := by
  have hV : ContDiff ℝ 1 (mollifierProfile d ε) :=
    (contDiff_mollifierProfile d ε).of_le (by exact_mod_cast le_top)
  have hsub : ∀ r : ℝ, r ≤ ε → ball x r ⊆ ball x₀ (2 * ε) := by
    intro r hr z hz
    rw [mem_ball_iff_norm] at hx hz ⊢
    have h1 : ‖z - x₀‖ ≤ ‖z - x‖ + ‖x - x₀‖ := by
      have := norm_add_le (z - x) (x - x₀)
      rwa [sub_add_sub_cancel] at this
    linarith
  have hfun : mollifierScaled d ε = fun y => mollifierProfile d ε ‖y‖ := funext (mollifierScaled_eq hε)
  rw [hfun]
  have hmass : ∫ y : EucSpace d, mollifierProfile d ε ‖y‖ = 1 := by
    rw [← integral_mollifierScaled (d := d) hε, hfun]
  rw [convolution_radial_eq_mul_integral hd hV hε (fun _ h => mollifierProfile_eq_zero hε h) x
    ((hint.integrable_indicator measurableSet_ball).integrableOn) (a := u x), hmass, mul_one]
  intro r hr
  rw [setAverage_congr_fun measurableSet_ball (g := u)
    (Eventually.of_forall fun y hy => indicator_of_mem (hsub r hr.2.le hy) u)]
  exact (hmv x r hr.1 (hsub r hr.2.le)).symm

/-- H4 (65beea4 lines 66-90 and 115, "since `φ_ε ∈ C^∞(ℝ^d)`, the convolution `ũ * φ_ε` is infinitely differentiable"):
the convolution of a locally integrable function with a `C^∞` function of compact support is `C^∞`.
DIFFERENCE OF FORM (E-048): lines 85-90 (differentiation under the integral by
dominated convergence) are Mathlib's `HasCompactSupport.contDiff_convolution_right`, proved by that argument. -/
theorem contDiff_convolution_indicator_mollifierScaled {u : EucSpace d → ℝ} {x₀ : EucSpace d} {ε : ℝ}
    (hε : 0 < ε) (hint : IntegrableOn u (ball x₀ (2 * ε))) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (convolution ((ball x₀ (2 * ε)).indicator u) (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume) :=
  (hasCompactSupport_mollifierScaled hε).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hint.integrable_indicator measurableSet_ball).locallyIntegrable (contDiff_mollifierScaled d ε)

/-- `t.harmonicsmooth`, pointwise (65beea4 lines 110-115): a function harmonic at `x₀` (`d.harmonic`, `IsMVHarmonicAt`)
is infinitely differentiable at `x₀`. Choose `ε > 0` with `U = 𝔹(x₀, 2ε)` inside the neighbourhood of `d.harmonic`
(so `u ∈ L¹(U)` and `Avg_r u(x) = u(x)` for `𝔹(x, r) ⊂ U`), extend `u` by zero, and use `u = ũ * φ_ε` on `𝔹(x₀, ε)`
(`convolution_mollifierScaled_indicator_eq`) and the smoothness of `ũ * φ_ε`
(`contDiff_convolution_indicator_mollifierScaled`). -/
theorem IsMVHarmonicAt.contDiffAt (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x₀ : EucSpace d}
    (h : IsMVHarmonicAt u x₀) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u x₀ := by
  obtain ⟨U, hU, hUint, hUmv⟩ := h
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  have hε0 : 0 < ρ / 2 := half_pos hρ
  have h2ε : 2 * (ρ / 2) = ρ := by ring
  have hsub : ball x₀ (2 * (ρ / 2)) ⊆ U := by
    rw [h2ε]
    exact hρU
  have hint : IntegrableOn u (ball x₀ (2 * (ρ / 2))) := hUint.mono_set hsub
  have hmv : ∀ y : EucSpace d, ∀ r : ℝ, 0 < r → ball y r ⊆ ball x₀ (2 * (ρ / 2)) →
      u y = ⨍ z in ball y r, u z := fun y r hr hyr => hUmv y r hr (hyr.trans hsub)
  have hev : convolution ((ball x₀ (2 * (ρ / 2))).indicator u) (mollifierScaled d (ρ / 2))
      (ContinuousLinearMap.mul ℝ ℝ) volume =ᶠ[𝓝 x₀] u := by
    filter_upwards [ball_mem_nhds x₀ hε0] with x hx
    exact convolution_mollifierScaled_indicator_eq hd hε0 hint hmv hx
  exact (contDiff_convolution_indicator_mollifierScaled hε0 hint).contDiffAt.congr_of_eventuallyEq hev.symm

/-- `t.harmonicsmooth` (65beea4 lines 105-116): a function harmonic on `Ω` is `C^∞` on `Ω`. -/
theorem IsMVHarmonicOn.contDiffOn (hd : 1 ≤ d) {Ω : Set (EucSpace d)} {u : EucSpace d → ℝ}
    (h : IsMVHarmonicOn Ω u) : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u Ω :=
  fun x hx => ((h x hx).contDiffAt hd).contDiffWithinAt

end Smooth

end LaplacianGrowth.Continuum

/-! Moved from `Continuum/DistributionalSuper.lean` (shared by several modules). -/

namespace LaplacianGrowth.Continuum.DistributionalSuper

noncomputable section

open MeasureTheory Filter Topology Set Metric
variable {d : ℕ}
variable {u : EucSpace d → ℝ}

theorem integrable_mollifierScaled {ε : ℝ} (hε : 0 < ε) : Integrable (mollifierScaled d ε) :=
  (contDiff_mollifierScaled d ε).continuous.integrable_of_hasCompactSupport (hasCompactSupport_mollifierScaled hε)

end

end LaplacianGrowth.Continuum.DistributionalSuper
