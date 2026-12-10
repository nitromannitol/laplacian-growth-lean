import LaplacianGrowth.MultipleSources.Defs
import LaplacianGrowth.Continuum.BallPotential
import LaplacianGrowth.Continuum.GreenIntegrable
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# `t.ms-oval`, Step 1: for `a ≥ r₀` the shape `𝒪_a` is two disks (`chapter-multiple-sources.tex`, book pin `65beea4`)

Theorem `t.ms-oval` (statement lines 157-167) for `a ≥ r₀`, following Step 1 of its proof (lines 219-230). For
`a ≥ r₀` the shape `𝒪_a` is the union of the two open disks of radius `r₀` about `-a` and `a` (lines 35-42), which
are disjoint, even when tangent (lines 45-46: the point of contact is excluded) and each of area one (line 31). The
book's `W = 𝒢 - 𝒢1_{𝔹(0, r₀)}` (line 220) is `W` below. Map of the Lean names to the book (FILL = a step the book leaves
to the reader):

* Lines 219-220, "the two disks are disjoint and each has area one": `disjoint_ball_of_le` (FILL: the centres are at
  distance `2a ≥ 2 r₀`), `volume_ball_r₀` (line 31, `π r₀² = 1`), and `volume_oval_of_le`, "`𝒪_a` has area two" (line 158).
* Line 221, "By Lemma `l.potentialofaball`" (`chapter-continuous-potential-theory.tex` lines 1143-1147, the library's
  `BallPotential.contPotential_ball_two` for a ball about any centre), read on `ℂ` through `Continuum.Planar.planarEquiv`:
  `cPotential_ball` (FILL: `Continuum.Planar.planarEquiv` maps `𝔹(c, r)` onto `𝔹(planarEquiv c, r)` and preserves `|z - c|`).
* Lines 221-227, `W` vanishes for `|z| ≥ r₀` and is `(|z|² - r₀²)/4 - (r₀²/2) log(|z|/r₀)` for `0 < |z| < r₀`:
  `W_of_le`, `W_of_lt` (FILL: `1/(2π) = r₀²/2`, `one_div_two_pi`). `radialW` is `W` as a function of `|z|`
  (`W_eq_radialW`).
* Line 228, "The radial derivative of `W` is `(|z|² - r₀²)/(2|z|) < 0`, so `W > 0` inside": `hasDerivAt_radialW_formula`
  and `W_pos` (the formula is strictly decreasing on `(0, r₀]` and vanishes at `r₀`); with `W_of_le`, `W_nonneg` and
  `W_pos_iff` away from `0`.
* Lines 229-230, "zero boundary gradient, including when the disks are tangent": the radial derivative vanishes at
  `|z| = r₀` and `W = 0` for `|z| ≥ r₀`, so `W` has derivative `0` at every `|z| ≥ r₀`: `hasDerivAt_radialW_of_le`
  (FILL: the derivatives from the left and from the right at `r₀` are both `0`) and `hasFDerivAt_W` (FILL: the chain rule
  through `z ↦ |z|`, differentiable away from `0`).
* Line 229, "`w_a(z) = W(z - a) + W(z + a)`": `potentialW_eq_of_le` (FILL: the potential of the union of the two
  disjoint disks is the sum of their potentials, `cPotential_indicator_union`, and `𝒢1_{𝔹(c, r₀)}(z) = 𝒢1_{𝔹(0, r₀)}(z - c)`,
  `cPotential_ball_sub`). It is an identity of the two real functions at every `z`; it does not use the value of `𝒢`
  at a source.
* Line 229, "has the required sign": `potentialW_nonneg_and_pos_iff_of_le`, for `z ≠ ±a`; the sources lie in `𝒪_a`,
  `ofReal_mem_oval` (`Defs.lean`). "`w_a` and `∇w_a` vanish on `ℂ ∖ 𝒪_a`" (lines 160-161): `potentialW_eq_zero_of_le` and
  `hasFDerivAt_potentialW_of_le`.
* Line 185, "The differentiability assertion follows from the next lemma" (`l.ms-potential-c1`, lines 187-194, `𝒢σ` is
  continuously differentiable): `contDiffOn_potentialW`, for every `a`, takes that `𝒢1_{𝒪_a}` is `C¹` as a hypothesis;
  the two terms `𝒢(z ∓ a)` are smooth away from the sources (`contDiffAt_cGreen`, FILL: `log ∘ |·|` is smooth away from
  `0`). `l.ms-potential-c1` is the library theorem `PotentialC1.contDiff_cPotential`.
* `t_ms_oval_of_le`: the part of the frozen `t_ms_oval` for `r₀ ≤ a` (all conjuncts but the quartic one, which is for
  `a < r₀`), under the hypothesis that `𝒢σ` is `C¹` for `σ` bounded, measurable, with bounded support (the first conclusion
  of `l.ms-potential-c1`).
-/

open MeasureTheory Filter Topology Set

namespace LaplacianGrowth.MultipleSources.OvalDisks

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.MultipleSources

/-! ### The two disks (lines 219-220) -/

/-- Lines 219-220 and 45-46, FILL: for `a ≥ r₀` the open disks of radius `r₀` about `-a` and `a` are disjoint (their
centres are at distance `2a ≥ 2 r₀`; when `a = r₀` they are tangent and the point of contact belongs to neither). -/
theorem disjoint_ball_of_le {a : ℝ} (ha : r₀ ≤ a) :
    Disjoint (Metric.ball (-(a : ℂ)) r₀) (Metric.ball (a : ℂ) r₀) := by
  apply Metric.ball_disjoint_ball
  have h0 : 0 ≤ a := r₀_pos.le.trans ha
  rw [dist_eq_norm, show -(a : ℂ) - a = ((-(2 * a) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-- Line 31 and line 220, "each has area one": a disk of radius `r₀` has area `π r₀² = 1`. -/
theorem volume_ball_r₀ (c : ℂ) : volume (Metric.ball c r₀) = 1 := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow r₀_pos.le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (sq_nonneg r₀), mul_comm, pi_mul_r₀_sq, ENNReal.ofReal_one]

/-- Line 158, "`𝒪_a` has area two", for `a ≥ r₀` (lines 219-220: two disjoint disks of area one). -/
theorem volume_oval_of_le {a : ℝ} (ha : r₀ ≤ a) : volume (oval a) = 2 := by
  rw [oval_of_le ha, measure_union (disjoint_ball_of_le ha) measurableSet_ball, volume_ball_r₀, volume_ball_r₀,
    one_add_one_eq_two]

/-! ### The potential of a disk on `ℂ` (line 221, `l.potentialofaball`) -/

/-- Line 221, Lemma `l.potentialofaball` for `d = 2` (`chapter-continuous-potential-theory.tex` lines 1143-1147,
`eq:ballpotentialdim2`), for a disk `𝔹(c, r)` of `ℂ` about any centre: the library's `contPotential_ball_two` read
through `Continuum.Planar.planarEquiv` (FILL: `Continuum.Planar.planarEquiv` maps `𝔹(c, r)` onto `𝔹(planarEquiv c, r)` and `|planarEquiv z - planarEquiv c| =
|z - c|`). -/
theorem cPotential_ball {r : ℝ} (hr : 0 < r) (c z : ℂ) :
    cPotential ((Metric.ball c r).indicator fun _ => (1 : ℝ)) z =
      if ‖z - c‖ < r then r ^ 2 / 4 * (1 - 2 * Real.log r) - ‖z - c‖ ^ 2 / 4
      else -(r ^ 2 / 2) * Real.log ‖z - c‖ := by
  have h : (fun x => (Metric.ball c r).indicator (fun _ => (1 : ℝ)) (Continuum.Planar.planarEquiv.symm x)) =
      (Metric.ball (Continuum.Planar.planarEquiv c) r).indicator fun _ => (1 : ℝ) := by
    funext x
    have hiff : Continuum.Planar.planarEquiv.symm x ∈ Metric.ball c r ↔ x ∈ Metric.ball (Continuum.Planar.planarEquiv c) r := by
      rw [Metric.mem_ball, Metric.mem_ball, ← Continuum.Planar.planarEquiv.dist_map, LinearIsometryEquiv.apply_symm_apply]
    by_cases hx : x ∈ Metric.ball (Continuum.Planar.planarEquiv c) r
    · rw [indicator_of_mem hx, indicator_of_mem (hiff.2 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (hiff.1 h))]
  rw [cPotential, h, BallPotential.contPotential_ball_two hr, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Line 229, FILL (the potential of a translated disk): `𝒢1_{𝔹(c, r₀)}(z) = 𝒢1_{𝔹(0, r₀)}(z - c)`, both sides being
given by `cPotential_ball`. -/
theorem cPotential_ball_sub (c z : ℂ) :
    cPotential ((Metric.ball c r₀).indicator fun _ => (1 : ℝ)) z =
      cPotential ((Metric.ball (0 : ℂ) r₀).indicator fun _ => (1 : ℝ)) (z - c) := by
  rw [cPotential_ball r₀_pos, cPotential_ball r₀_pos, sub_zero]

/-- Line 229, FILL (the potential of the union of the two disks is the sum of their potentials): for disjoint bounded
measurable sets `A` and `B`, `𝒢1_{A ∪ B} = 𝒢1_A + 𝒢1_B`, by linearity of the integral (`1_{A ∪ B} = 1_A + 1_B`, and each
integrand `y ↦ 1_A(y) 𝒢(z - y)` is integrable, `GreenIntegrable.convolutionExistsAt_contPotential`). -/
theorem cPotential_indicator_union {A B : Set ℂ} (hAB : Disjoint A B) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) (z : ℂ) :
    cPotential ((A ∪ B).indicator fun _ => (1 : ℝ)) z =
      cPotential (A.indicator fun _ => (1 : ℝ)) z + cPotential (B.indicator fun _ => (1 : ℝ)) z := by
  have hex : ∀ S : Set ℂ, MeasurableSet S → Bornology.IsBounded S →
      ConvolutionExistsAt (fun x => S.indicator (fun _ => (1 : ℝ)) (Continuum.Planar.planarEquiv.symm x)) (contGreen 2)
        (Continuum.Planar.planarEquiv z) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    intro S hS hSb
    obtain ⟨L, hL⟩ := hSb.subset_ball 0
    refine GreenIntegrable.convolutionExistsAt_contPotential (M := 1) (L := L) le_rfl ?_ ?_ ?_ _
    · exact (measurable_const.indicator hS).comp Continuum.Planar.planarEquiv.symm.continuous.measurable
    · intro y
      by_cases h : Continuum.Planar.planarEquiv.symm y ∈ S
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h]
    · intro y hy
      refine indicator_of_notMem (fun hS' => hy ?_) _
      have h1 := hL hS'
      rw [mem_ball_zero_iff] at h1 ⊢
      rwa [LinearIsometryEquiv.norm_map] at h1
  have h := (hex A hA hAb).add_distrib (hex B hB hBb)
  rw [cPotential, cPotential, cPotential, indicator_union_of_disjoint hAB]
  exact h

/-! ### The function `W = 𝒢 - 𝒢1_{𝔹(0, r₀)}` (lines 220-228) -/

/-- The book's `W = 𝒢 - 𝒢1_{𝔹(0, r₀)}` (line 220), on `ℂ`. At `0` the book's value is `+∞` and the library's `𝒢(0) = 0`
gives a junk real number: the statements below about `W` are made away from `0`. -/
noncomputable def W (z : ℂ) : ℝ :=
  cGreen z - cPotential ((Metric.ball (0 : ℂ) r₀).indicator fun _ => (1 : ℝ)) z

/-- FILL (the constant of `𝒢` in terms of `r₀`): `1/(2π) = r₀²/2`, from `π r₀² = 1`. -/
theorem one_div_two_pi : 1 / (2 * Real.pi) = r₀ ^ 2 / 2 := by
  rw [eq_one_div_of_mul_eq_one_right pi_mul_r₀_sq]
  ring

/-- Line 221: `W` vanishes for `|z| ≥ r₀` (by `l.potentialofaball`, `𝒢1_{𝔹(0, r₀)}(z) = -(r₀²/2) log |z| = 𝒢(z)`). -/
theorem W_of_le {z : ℂ} (hz : r₀ ≤ ‖z‖) : W z = 0 := by
  rw [W, cGreen_apply, cPotential_ball r₀_pos, sub_zero, if_neg (not_lt.2 hz), one_div_two_pi]
  ring

/-- Lines 222-227: `W(z) = (|z|² - r₀²)/4 - (r₀²/2) log(|z|/r₀)` for `0 < |z| < r₀` (by `l.potentialofaball`,
`𝒢1_{𝔹(0, r₀)}(z) = (r₀²/4)(1 - 2 log r₀) - |z|²/4`). -/
theorem W_of_lt {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < r₀) :
    W z = (‖z‖ ^ 2 - r₀ ^ 2) / 4 - r₀ ^ 2 / 2 * Real.log (‖z‖ / r₀) := by
  rw [W, cGreen_apply, cPotential_ball r₀_pos, sub_zero, if_pos hz, one_div_two_pi,
    Real.log_div (norm_ne_zero_iff.2 hz0) r₀_pos.ne']
  ring

/-- `W` as a function of `|z|` (lines 221-227): `(ρ² - r₀²)/4 - (r₀²/2) log(ρ/r₀)` for `ρ < r₀` and `0` for `ρ ≥ r₀`.
Used for `ρ > 0`. -/
noncomputable def radialW (ρ : ℝ) : ℝ :=
  if ρ < r₀ then (ρ ^ 2 - r₀ ^ 2) / 4 - r₀ ^ 2 / 2 * Real.log (ρ / r₀) else 0

/-- Lines 221-227: `W(z) = radialW |z|` for `z ≠ 0`. -/
theorem W_eq_radialW {z : ℂ} (hz0 : z ≠ 0) : W z = radialW ‖z‖ := by
  rw [radialW]
  split_ifs with h
  · exact W_of_lt hz0 h
  · exact W_of_le (not_lt.1 h)

/-- Line 228, "The radial derivative of `W` is `(|z|² - r₀²)/(2|z|)`": the derivative of the formula of lines 224-225
at `ρ > 0`. -/
theorem hasDerivAt_radialW_formula {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun ρ : ℝ => (ρ ^ 2 - r₀ ^ 2) / 4 - r₀ ^ 2 / 2 * Real.log (ρ / r₀))
      ((ρ ^ 2 - r₀ ^ 2) / (2 * ρ)) ρ := by
  have hr := r₀_pos.ne'
  have hρ' := hρ.ne'
  have h := (((hasDerivAt_pow 2 ρ).sub_const (r₀ ^ 2)).div_const 4).sub
    ((((hasDerivAt_id ρ).div_const r₀).log (div_ne_zero hρ' hr)).const_mul (r₀ ^ 2 / 2))
  refine h.congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- Line 228, the value of the formula at `ρ = r₀`: `(r₀² - r₀²)/4 - (r₀²/2) log 1 = 0`. -/
theorem radialW_formula_r₀ : (r₀ ^ 2 - r₀ ^ 2) / 4 - r₀ ^ 2 / 2 * Real.log (r₀ / r₀) = 0 := by
  rw [div_self r₀_pos.ne', Real.log_one]
  ring

/-- Line 228, "so `W > 0` inside": for `0 < |z| < r₀`, `W(z) > 0`. The radial derivative `(ρ² - r₀²)/(2ρ)` is negative
on `(0, r₀)`, so the formula of lines 224-225 is strictly decreasing on `(0, r₀]`, and it vanishes at `ρ = r₀`. -/
theorem W_pos {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < r₀) : 0 < W z := by
  have hr := r₀_pos
  have hanti : StrictAntiOn (fun ρ : ℝ => (ρ ^ 2 - r₀ ^ 2) / 4 - r₀ ^ 2 / 2 * Real.log (ρ / r₀)) (Ioc 0 r₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r₀)
      (fun x hx => (hasDerivAt_radialW_formula hx.1).continuousAt.continuousWithinAt) (fun x hx => ?_)
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_radialW_formula hx.1).deriv]
    apply div_neg_of_neg_of_pos
    · nlinarith [hx.1, hx.2]
    · linarith [hx.1]
  have h := hanti ⟨norm_pos_iff.2 hz0, hz.le⟩ ⟨hr, le_rfl⟩ hz
  beta_reduce at h
  rw [radialW_formula_r₀] at h
  rw [W_of_lt hz0 hz]
  exact h

/-- Lines 221 and 228: `W ≥ 0` away from `0`. -/
theorem W_nonneg {z : ℂ} (hz0 : z ≠ 0) : 0 ≤ W z := by
  rcases lt_or_ge ‖z‖ r₀ with h | h
  · exact (W_pos hz0 h).le
  · exact (W_of_le h).ge

/-- Lines 221 and 228: away from `0`, `W(z) > 0` exactly when `|z| < r₀`. -/
theorem W_pos_iff {z : ℂ} (hz0 : z ≠ 0) : 0 < W z ↔ ‖z‖ < r₀ := by
  refine ⟨fun h => ?_, W_pos hz0⟩
  by_contra h'
  rw [W_of_le (not_lt.1 h')] at h
  exact lt_irrefl 0 h

/-- Lines 221-227: `radialW ρ` is the formula of lines 224-225 for `ρ ≤ r₀` (at `ρ = r₀` both are `0`). -/
theorem radialW_of_le_r₀ {ρ : ℝ} (hρ : ρ ≤ r₀) :
    radialW ρ = (ρ ^ 2 - r₀ ^ 2) / 4 - r₀ ^ 2 / 2 * Real.log (ρ / r₀) := by
  rcases hρ.lt_or_eq with h | h
  · rw [radialW, if_pos h]
  · rw [h, radialW, if_neg (lt_irrefl _), radialW_formula_r₀]

/-- Line 221: `radialW ρ = 0` for `ρ ≥ r₀`. -/
theorem radialW_of_r₀_le {ρ : ℝ} (hρ : r₀ ≤ ρ) : radialW ρ = 0 := by
  rw [radialW, if_neg (not_lt.2 hρ)]

/-- Lines 228-230, "zero boundary gradient, including when the disks are tangent": `radialW` has derivative `0` at every
`ρ ≥ r₀`. For `ρ > r₀` it vanishes near `ρ`; at `ρ = r₀` (FILL) the derivative from the left is the radial derivative
`(r₀² - r₀²)/(2 r₀) = 0` of the formula of lines 224-225, and from the right that of `0`. -/
theorem hasDerivAt_radialW_of_le {ρ : ℝ} (hρ : r₀ ≤ ρ) : HasDerivAt radialW 0 ρ := by
  have hr := r₀_pos
  rcases hρ.lt_or_eq with h | h
  · have hev : radialW =ᶠ[𝓝 ρ] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      exact radialW_of_r₀_le (mem_Ioi.1 hx).le
    exact (hasDerivAt_const ρ (0 : ℝ)).congr_of_eventuallyEq hev
  · subst h
    have hf := hasDerivAt_radialW_formula hr
    rw [sub_self, zero_div] at hf
    have h1 : HasDerivWithinAt radialW 0 (Iic r₀) r₀ :=
      hf.hasDerivWithinAt.congr (fun x hx => radialW_of_le_r₀ (mem_Iic.1 hx)) (radialW_of_le_r₀ le_rfl)
    have h2 : HasDerivWithinAt radialW 0 (Ici r₀) r₀ :=
      (hasDerivWithinAt_const r₀ (Ici r₀) (0 : ℝ)).congr (fun x hx => radialW_of_r₀_le (mem_Ici.1 hx))
        (radialW_of_r₀_le le_rfl)
    have h3 := h1.union h2
    rw [Iic_union_Ici] at h3
    exact hasDerivWithinAt_univ.1 h3

/-- Lines 229-230, "zero boundary gradient": `W` has derivative `0` at every `z` with `|z| ≥ r₀` (FILL: the chain rule
for `W = radialW ∘ |·|` near `z ≠ 0`, with `hasDerivAt_radialW_of_le`). -/
theorem hasFDerivAt_W {z : ℂ} (hz : r₀ ≤ ‖z‖) : HasFDerivAt W (0 : ℂ →L[ℝ] ℝ) z := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (r₀_pos.trans_le hz)
  have hn : HasFDerivAt (fun v : ℂ => ‖v‖) (fderiv ℝ (fun v : ℂ => ‖v‖) z) z :=
    ((contDiffAt_norm ℝ hz0 (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have h := HasDerivAt.comp_hasFDerivAt (f := fun v : ℂ => ‖v‖) z (hasDerivAt_radialW_of_le hz) hn
  rw [zero_smul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz0] with v hv
  exact W_eq_radialW hv

/-! ### `w_a = W(· - a) + W(· + a)` (line 229) -/

/-- Line 229: for `a ≥ r₀`, `w_a(z) = W(z - a) + W(z + a)` (FILL: `𝒪_a` is the union of the two disjoint disks, the
potential of the union is the sum of the potentials of the disks, `cPotential_indicator_union`, and each is that of
`𝔹(0, r₀)` translated, `cPotential_ball_sub`). An identity at every `z`, which does not use the value of `𝒢` at `0`. -/
theorem potentialW_eq_of_le {a : ℝ} (ha : r₀ ≤ a) (z : ℂ) : potentialW a z = W (z - a) + W (z + a) := by
  rw [potentialW, oval_of_le ha, cPotential_indicator_union (disjoint_ball_of_le ha) measurableSet_ball
    measurableSet_ball Metric.isBounded_ball Metric.isBounded_ball, cPotential_ball_sub (-(a : ℂ)) z,
    cPotential_ball_sub (a : ℂ) z, W, W,
    sub_neg_eq_add]
  ring

/-- Line 229, "has the required sign": for `a ≥ r₀` and `z ≠ ±a`, `w_a(z) ≥ 0`, and `w_a(z) > 0` exactly when `z ∈ 𝒪_a`
(lines 158-159; `W(z ∓ a) ≥ 0`, with `W(z ∓ a) > 0` exactly when `|z ∓ a| < r₀`). -/
theorem potentialW_nonneg_and_pos_iff_of_le {a : ℝ} (ha : r₀ ≤ a) {z : ℂ} (hza : z ≠ (a : ℂ))
    (hzna : z ≠ -(a : ℂ)) : 0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a) := by
  have h1 : z - a ≠ 0 := sub_ne_zero.2 hza
  have h2 : z + a ≠ 0 := fun h => hzna (eq_neg_of_add_eq_zero_left h)
  rw [potentialW_eq_of_le ha, oval_of_le ha]
  have n1 := W_nonneg h1
  have n2 := W_nonneg h2
  refine ⟨add_nonneg n1 n2, ?_⟩
  rw [mem_union, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, ← W_pos_iff h1,
    ← W_pos_iff h2]
  constructor
  · intro h
    rcases lt_or_ge 0 (W (z + a)) with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> linarith

/-- Lines 160-161, "`w_a` vanishes on `ℂ ∖ 𝒪_a`", for `a ≥ r₀` (line 229: outside the two disks `W(z ∓ a) = 0`). -/
theorem potentialW_eq_zero_of_le {a : ℝ} (ha : r₀ ≤ a) {z : ℂ} (hz : z ∉ oval a) : potentialW a z = 0 := by
  rw [oval_of_le ha, mem_union, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_neg_eq_add,
    not_or, not_lt, not_lt] at hz
  rw [potentialW_eq_of_le ha, W_of_le hz.1, W_of_le hz.2, add_zero]

/-- Lines 160-161, "`∇w_a` vanishes on `ℂ ∖ 𝒪_a`", for `a ≥ r₀` (lines 229-230, "zero boundary gradient, including when the
disks are tangent": `W` has derivative `0` at `z ∓ a`, `hasFDerivAt_W`). -/
theorem hasFDerivAt_potentialW_of_le {a : ℝ} (ha : r₀ ≤ a) {z : ℂ} (hz : z ∉ oval a) :
    HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z := by
  rw [oval_of_le ha, mem_union, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_neg_eq_add,
    not_or, not_lt, not_lt] at hz
  have hp := (hasFDerivAt_W hz.1).comp z ((hasFDerivAt_id z).add_const (a : ℂ))
  have hm := (hasFDerivAt_W hz.2).comp z ((hasFDerivAt_id z).sub_const (a : ℂ))
  have h := hp.add hm
  simp only [ContinuousLinearMap.zero_comp, add_zero] at h
  have he : potentialW a = fun v => W (v + a) + W (v - a) := by
    funext v
    rw [potentialW_eq_of_le ha, add_comm]
  rw [he]
  exact h

/-! ### Differentiability away from the sources (line 185) -/

/-- FILL: `𝒢(z) = -(2π)⁻¹ log |z|` is smooth away from `0` (`log` is smooth away from `0`, `|·|` away from `0`). -/
theorem contDiffAt_cGreen {n : WithTop ℕ∞} {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ n cGreen z := by
  have he : cGreen = fun v : ℂ => -(1 / (2 * Real.pi)) * Real.log ‖v‖ := funext cGreen_apply
  rw [he]
  exact contDiffAt_const.mul ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z (contDiffAt_norm ℝ hz))

/-- Line 185, "The differentiability assertion follows from the next lemma" (`l.ms-potential-c1`, lines 187-194), for
every `a`: if `𝒢1_{𝒪_a}` is `C¹` (the conclusion of `l.ms-potential-c1` for `σ = 1_{𝒪_a}`, here a hypothesis), then
`w_a = 𝒢(· - a) + 𝒢(· + a) - 𝒢1_{𝒪_a}` is `C¹` away from the two sources, where the two terms `𝒢(z ∓ a)` are smooth
(`contDiffAt_cGreen`). -/
theorem contDiffOn_potentialW {a : ℝ}
    (hc1 : ContDiff ℝ 1 (cPotential ((oval a).indicator fun _ => (1 : ℝ)))) :
    ContDiffOn ℝ 1 (potentialW a) {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)} := by
  intro z hz
  have h1 : z - a ≠ 0 := sub_ne_zero.2 hz.1
  have h2 : z + a ≠ 0 := fun h => hz.2 (eq_neg_of_add_eq_zero_left h)
  have g1 : ContDiffAt ℝ 1 (fun v : ℂ => cGreen (v - a)) z :=
    ContDiffAt.comp (g := cGreen) (f := fun v : ℂ => v - a) z (contDiffAt_cGreen h1)
      (contDiffAt_id.sub contDiffAt_const)
  have g2 : ContDiffAt ℝ 1 (fun v : ℂ => cGreen (v + a)) z :=
    ContDiffAt.comp (g := cGreen) (f := fun v : ℂ => v + a) z (contDiffAt_cGreen h2)
      (contDiffAt_id.add contDiffAt_const)
  exact ((g1.add g2).sub hc1.contDiffAt).contDiffWithinAt

/-! ### `t.ms-oval` for `a ≥ r₀` -/

/-- `t.ms-oval` (65beea4 line 157, statement lines 157-167) for `a ≥ r₀`, Step 1 of the proof (lines 219-230): the part of
the frozen `t_ms_oval` for this `a` (the quartic conjunct is for `a < r₀` only). `𝒪_a` has area two
(`volume_oval_of_le`), the sources lie in `𝒪_a` (`ofReal_mem_oval`), `w_a` is nonnegative and positive exactly on `𝒪_a`
away from the sources (`potentialW_nonneg_and_pos_iff_of_le`), `C¹` away from the sources (`contDiffOn_potentialW`), and
`w_a` and `∇w_a` vanish off `𝒪_a` (`potentialW_eq_zero_of_le`, `hasFDerivAt_potentialW_of_le`). The hypothesis `hc1` is
the first conclusion of `l.ms-potential-c1` (lines 187-194: `𝒢σ` is continuously differentiable for `σ` bounded,
measurable, with bounded support), from which the book derives the differentiability assertion (line 185). -/
theorem t_ms_oval_of_le
    (hc1 : ∀ σ : ℂ → ℝ, Measurable σ → (∃ M : ℝ, ∀ z, |σ z| ≤ M) → Bornology.IsBounded (Function.support σ) →
      ContDiff ℝ 1 (cPotential σ))
    {a : ℝ} (ha : r₀ ≤ a) :
    volume (oval a) = 2 ∧
    ((a : ℂ) ∈ oval a ∧ -(a : ℂ) ∈ oval a) ∧
    (∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a)) ∧
    ContDiffOn ℝ 1 (potentialW a) {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)} ∧
    (∀ z : ℂ, z ∉ oval a → potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z) := by
  have hmeas : MeasurableSet (oval a) := by
    rw [oval_of_le ha]
    exact measurableSet_ball.union measurableSet_ball
  have hσ : ContDiff ℝ 1 (cPotential ((oval a).indicator fun _ => (1 : ℝ))) := by
    refine hc1 _ (measurable_const.indicator hmeas) ⟨1, fun z => ?_⟩
      ((isBounded_oval a).subset support_indicator_subset)
    by_cases h : z ∈ oval a
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  exact ⟨volume_oval_of_le ha, ofReal_mem_oval (r₀_pos.le.trans ha),
    fun z h1 h2 => potentialW_nonneg_and_pos_iff_of_le ha h1 h2, contDiffOn_potentialW hσ,
    fun z hz => ⟨potentialW_eq_zero_of_le ha hz, hasFDerivAt_potentialW_of_le ha hz⟩⟩

end LaplacianGrowth.MultipleSources.OvalDisks
