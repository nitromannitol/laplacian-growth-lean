import LaplacianGrowth.MultipleSources.Defs
import LaplacianGrowth.Continuum.AtMostQuadratic
import LaplacianGrowth.Continuum.DistributionalSuper
import LaplacianGrowth.Continuum.GreenInverse
import LaplacianGrowth.Continuum.NewtonShell
import LaplacianGrowth.Continuum.PotentialRegularity
import LaplacianGrowth.Continuum.EquivalentDefs
import LaplacianGrowth.Potential.BallGreenContinuous
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Circle

/-!
# `l.ms-domain-continuity` (ii) and (iii) (`chapter-multiple-sources.tex`, book pin `65beea4`)

Lemma `l.ms-domain-continuity` (statement lines 330-346), parts (ii) and (iii), following the book's proof (lines 396-411):
(ii) the shape `Ω(q)` contains the open disks of radius `r₀` about the sources `0` and `q`; (iii) for every `w ∈ ∂Ω(q)` and
every `z` with `|z - w| < r₀/4`, `0 ≤ U_q(z) ≤ 6|z - w|²` (`eq:ms-quadratic`, line 341). Part (i) is not here.

What is used from Theorem `t.ms-oval` (lines 157-167) is taken as hypotheses stated exactly as the conjuncts of the frozen
`Statement.t_ms_oval`, for every `a ≥ 0`: the sign conjunct `hsign` and the vanishing conjunct `hext`. Map of the Lean names to
the book (FILL = a step the book leaves to the reader):

* Lines 396-399, "put `z = x + iy` and `r = |z| > 0`. If `|z - a| < r₀`, then the left side of `eq:ms-quartic` is strictly
  less than `-(r² - 2ax)²`, hence negative. The origin also belongs to `𝒪_a`": `quartic_lt_neg_sq` (FILL: the left side plus
  `(r² - 2ax)²` is `2r²(|z - a|² - r₀²)`), and `ball_subset_oval_of_lt`, where a negative left side is membership in `𝒪_a`
  by the cartesian form of the definition (`mem_oval_iff_of_lt`, `Defs.lean`) and the origin is `zero_mem_oval`.
* Line 400, "By reflection, the same holds for the disk about `-a`": `neg_conj_mem_oval_iff` (FILL: the reflection
  `z ↦ -z̄` in the imaginary axis preserves the left side of `eq:ms-quartic`); lines 400-401, "for `a ≥ r₀` the inclusion
  is part of the definition": `oval_of_le`. Together: `ball_subset_oval`.
* The passage from `𝒪_{|q|/2}` to `Ω(q) = q/2 + (q/|q|) 𝒪_{|q|/2}` (lines 43-45; line 325, "after rotation and
  translation"), FILL: `shapeRotation` (multiplication by `q/|q| = e^{i arg q}`, a linear isometry of `ℂ`) and `shapeMap`
  (`y ↦ q/2 + (q/|q|) y`), with `limitShape_eq_image`, `mem_limitShape_shapeMap`, `shapeMap_half` and `shapeMap_neg_half`
  (the sources `±|q|/2` go to `q` and `0`), and `potentialU_shapeMap`: `U_q(q/2 + (q/|q|) y) = w_{|q|/2}(y)` (`𝒢` is
  radial, and the change of variables `y ↦ q/2 + (q/|q|) y` preserves the area, `cPotential_indicator_shapeMap`).
* Lines 325-326, "By Theorem `t.ms-oval`, after rotation and translation, `U_q` is nonnegative, and `U_q` ... vanish[es] outside
  `Ω(q)`": `potentialU_nonneg` and `potentialU_eq_zero` (from `hsign` and `hext`; for `q = 0`, `Ω(0) = 𝒪_0` and `U_0 = w_0`).
* Lines 337-338 and 396-401, part (ii): `ball_subset_limitShape`. Lines 401-402, "Thus every boundary point is at distance at
  least `r₀` from the sources": `le_norm_of_mem_frontier` (the disks are open, so they lie in the interior of `Ω(q)`).
* Lines 404-406, "Fix `w ∈ ∂Ω(q)`. By part (ii), no source lies in the disk of radius `r₀/2` centered at `w`, so
  `ΔU_q = 1_{Ω(q)}` there distributionally": `integral_shiftedU_mul_laplacian`, on `ℝ² = EucSpace 2` with the origin moved to
  `w` (`shiftedU`, `shiftedIndicator`). FILL: the source terms `𝒢(z)` and `𝒢(z - q)` are harmonic off the sources
  (`chapter-continuous-potential-theory.tex` line 977; the library's `NewtonShell.isMVHarmonicOn_contGreen_sub`), hence `C²`
  with `Δ = 0` there (`l.equivalentdefs` with `t.harmonicsmooth`, `isMVHarmonicOn_iff_isHarmonicR`), and integration by parts
  gives `∫ 𝒢(c + x) Δψ(x) dx = 0` (`integral_contGreen_add_mul_laplacian`); the term `-𝒢1_{Ω(q)}` gives `∫ 1_{Ω(q)} ψ` by
  `c.otherorder.dist` (`GreenInverse.integral_contPotential_mul_euclLaplacian`), which needs `Ω(q)` measurable
  (`measurableSet_oval`, `measurableSet_limitShape`) and bounded.
* Lines 406-409, "Hence `U_q + |z - w|²/4` is subharmonic and `U_q - |z - w|²/4` is superharmonic, by Theorem
  `t.distributionalsuper`": `isSubharmonicOn_shiftedU_add` and `isSuperharmonicOn_shiftedU_sub`, by
  `DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos`. FILL: `Δ(|x|²/4) = 1` in the distributional
  sense (`integral_quadratic_mul_laplacian`, integration by parts and `GreenInverse.euclLaplacian_quadratic`), and the
  continuity of `U_q` off the sources that `t.distributionalsuper` requires (`continuousOn_potentialU`: `𝒢` is continuous off
  `0`, and `𝒢1_{Ω(q)}` is continuous by `l.potential-regularity` (a), `PotentialRegularity.continuous_contPotential`).
* Lines 409-411, "Now `eq:ms-quadratic` follows from Proposition `p.continuumatmostquadratic`, centered at the zero `w` of
  `U_q`, with `λ = 1/4` and `β = 1/2`": `potentialU_le_of_mem_frontier`, by `AtMostQuadratic.atMostQuadratic` on the disk of
  radius `R = r₀/2` (FILL: `C = (1 + β)/(1 - β) = 3`, `3 · 8λ = 6`, `βR = r₀/4`); the lower bound `0 ≤ U_q(z)` is the sign of
  lines 325-326 (`potentialU_nonneg`). FILL, "the zero `w` of `U_q`": `potentialU_eq_zero_of_mem_frontier` (`w` is a limit of
  points outside `Ω(q)`, where `U_q` vanishes, and `U_q` is continuous at `w`).
* `l_ms_domain_continuity_ii_iii`: the conjuncts (ii) and (iii) of the frozen `Statement.l_ms_domain_continuity`, for every
  `q`, under the hypotheses `hsign` and `hext` (two conjuncts of `Statement.t_ms_oval`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.MultipleSources.DomainContinuity

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.MultipleSources

/-! ### Part (ii) for the shape `𝒪_a` (lines 396-401) -/

/-- Lines 396-399: for `z = x + iy ≠ 0` (`r = |z| > 0`) with `|z - a| < r₀`, the left side of `eq:ms-quartic` is strictly
less than `-(r² - 2ax)²`. FILL: the left side plus `(r² - 2ax)²` is `2r²(|z - a|² - r₀²) < 0`. -/
theorem quartic_lt_neg_sq {a : ℝ} {z : ℂ} (hz : z ≠ 0) (hza : ‖z - a‖ < r₀) :
    (z.re ^ 2 + z.im ^ 2) ^ 2 - 2 * r₀ ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * a ^ 2 * (z.re ^ 2 - z.im ^ 2) <
      -((z.re ^ 2 + z.im ^ 2) - 2 * a * z.re) ^ 2 := by
  have hr : 0 < z.re ^ 2 + z.im ^ 2 := by
    have h := Complex.normSq_pos.2 hz
    rw [Complex.normSq_apply] at h
    nlinarith
  have hd : (z.re - a) ^ 2 + z.im ^ 2 < r₀ ^ 2 := by
    have h1 : ‖z - a‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      ring
    have h0 := norm_nonneg (z - a)
    nlinarith [r₀_pos]
  nlinarith [mul_pos hr (sub_pos.2 hd)]

/-- Lines 396-399, the oval case: for `a < r₀`, the open disk `𝔹(a, r₀)` lies in `𝒪_a`. For `z ≠ 0` in the disk the left side
of `eq:ms-quartic` is negative (`quartic_lt_neg_sq`), which is membership in `𝒪_a` by the cartesian form of the definition
(`mem_oval_iff_of_lt`); "The origin also belongs to `𝒪_a`" (line 399) is `zero_mem_oval`. -/
theorem ball_subset_oval_of_lt {a : ℝ} (h : a < r₀) : ball (a : ℂ) r₀ ⊆ oval a := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact zero_mem_oval h
  rw [mem_oval_iff_of_lt h hz0]
  have h1 := quartic_lt_neg_sq hz0 (by rwa [mem_ball, dist_eq_norm] at hz)
  nlinarith [sq_nonneg ((z.re ^ 2 + z.im ^ 2) - 2 * a * z.re)]

/-- Line 400, "By reflection": for `a < r₀`, the reflection `z ↦ -z̄` in the imaginary axis maps `𝒪_a` onto itself. FILL:
`-z̄ = -x + iy`, and the left side of `eq:ms-quartic` depends on `x²` and `y²` only (`mem_oval_iff_of_lt`). -/
theorem neg_conj_mem_oval_iff {a : ℝ} (h : a < r₀) (z : ℂ) : -(starRingEnd ℂ z) ∈ oval a ↔ z ∈ oval a := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hz' : -(starRingEnd ℂ z) ≠ 0 := by simpa using hz0
  rw [mem_oval_iff_of_lt h hz0, mem_oval_iff_of_lt h hz']
  simp only [Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg, neg_sq]

/-- Lines 396-401: `𝒪_a` contains the open disks of radius `r₀` about `a` and `-a`. For `a < r₀`: `ball_subset_oval_of_lt`
and, "By reflection, the same holds for the disk about `-a`" (line 400), `neg_conj_mem_oval_iff` (`|-z̄ - a| = |z + a|`);
"for `a ≥ r₀` the inclusion is part of the definition" (lines 400-401), `oval_of_le`. -/
theorem ball_subset_oval (a : ℝ) : ball (a : ℂ) r₀ ⊆ oval a ∧ ball (-(a : ℂ)) r₀ ⊆ oval a := by
  by_cases h : a < r₀
  · refine ⟨ball_subset_oval_of_lt h, fun z hz => ?_⟩
    rw [← neg_conj_mem_oval_iff h]
    apply ball_subset_oval_of_lt h
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have e : -(starRingEnd ℂ z) - (a : ℂ) = -(starRingEnd ℂ (z - -(a : ℂ))) := by
      rw [map_sub, map_neg, Complex.conj_ofReal]
      ring
    rwa [e, norm_neg, Complex.norm_conj]
  · rw [oval_of_le (not_lt.1 h)]
    exact ⟨subset_union_right, subset_union_left⟩

/-! ### The rotation and translation `Ω(q) = q/2 + (q/|q|) 𝒪_{|q|/2}` (lines 43-45, 325) -/

/-- The rotation `z ↦ (q/|q|) z` of the definition `Ω(q) = q/2 + (q/|q|) 𝒪_{|q|/2}` (lines 43-44): multiplication by
`e^{i arg q}`, a linear isometry of `ℂ` (Mathlib's `rotation`). -/
noncomputable def shapeRotation (q : ℂ) : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (Complex.arg q))

/-- `shapeRotation q` is multiplication by `q/|q|`, for `q ≠ 0` (`q = |q| e^{i arg q}`). -/
theorem shapeRotation_apply {q : ℂ} (hq : q ≠ 0) (z : ℂ) : shapeRotation q z = q / (‖q‖ : ℂ) * z := by
  rw [shapeRotation, rotation_apply, Circle.coe_exp]
  congr 1
  have hn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hq
  rw [eq_div_iff hn, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I q

/-- The rotation and translation `y ↦ q/2 + (q/|q|) y` of lines 43-44 (line 325, "after rotation and translation"). -/
noncomputable def shapeMap (q y : ℂ) : ℂ := q / 2 + shapeRotation q y

/-- `Ω(q)` is the image of `𝒪_{|q|/2}` under `shapeMap q`, for `q ≠ 0` (the definition, lines 43-44). -/
theorem limitShape_eq_image {q : ℂ} (hq : q ≠ 0) : limitShape q = shapeMap q '' oval (‖q‖ / 2) := by
  rw [limitShape, if_neg hq]
  congr 1
  funext y
  rw [shapeMap, shapeRotation_apply hq]

/-- `shapeMap q` is an isometry. -/
theorem dist_shapeMap (q y y' : ℂ) : dist (shapeMap q y) (shapeMap q y') = dist y y' := by
  rw [dist_eq_norm, dist_eq_norm, shapeMap, shapeMap, add_sub_add_left_eq_sub, ← map_sub,
    LinearIsometryEquiv.norm_map]

theorem shapeMap_injective (q : ℂ) : Function.Injective (shapeMap q) := fun y y' h => by
  rw [← dist_eq_zero, ← dist_shapeMap q, h, dist_self]

/-- Every point of `ℂ` is `shapeMap q y` for `y = (q/|q|)⁻¹ (z - q/2)`. -/
theorem shapeMap_symm (q z : ℂ) : shapeMap q ((shapeRotation q).symm (z - q / 2)) = z := by
  rw [shapeMap, LinearIsometryEquiv.apply_symm_apply]
  ring

theorem mem_limitShape_shapeMap {q : ℂ} (hq : q ≠ 0) (y : ℂ) :
    shapeMap q y ∈ limitShape q ↔ y ∈ oval (‖q‖ / 2) := by
  rw [limitShape_eq_image hq, (shapeMap_injective q).mem_set_image]

/-- The source `|q|/2` of `𝒪_{|q|/2}` goes to the source `q` of `Ω(q)`. -/
theorem shapeMap_half {q : ℂ} (hq : q ≠ 0) : shapeMap q ((‖q‖ / 2 : ℝ) : ℂ) = q := by
  have hn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hq
  rw [shapeMap, shapeRotation_apply hq]
  push_cast
  field_simp
  ring

/-- The source `-|q|/2` of `𝒪_{|q|/2}` goes to the source `0` of `Ω(q)`. -/
theorem shapeMap_neg_half {q : ℂ} (hq : q ≠ 0) : shapeMap q (-((‖q‖ / 2 : ℝ) : ℂ)) = 0 := by
  have hn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hq
  rw [shapeMap, shapeRotation_apply hq]
  push_cast
  field_simp
  ring

/-- FILL (lines 405-406): `Ω(q)` is measurable (`measurableSet_oval`, and `Ω(q)` is the preimage of `𝒪_{|q|/2}` under the
continuous map `z ↦ (q/|q|)⁻¹ (z - q/2)`). -/
theorem measurableSet_limitShape (q : ℂ) : MeasurableSet (limitShape q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [limitShape_zero]
    exact measurableSet_oval 0
  · have e : limitShape q = (fun z => (shapeRotation q).symm (z - q / 2)) ⁻¹' oval (‖q‖ / 2) := by
      ext z
      rw [mem_preimage, ← mem_limitShape_shapeMap hq, shapeMap_symm]
    rw [e]
    exact (measurableSet_oval _).preimage
      ((shapeRotation q).symm.continuous.comp (continuous_sub_right _)).measurable

/-- `𝒢(z)` depends on `|z|` only (`cGreen_apply`). -/
theorem cGreen_congr_norm {z z' : ℂ} (h : ‖z‖ = ‖z'‖) : cGreen z = cGreen z' := by
  rw [cGreen_apply, cGreen_apply, h]

/-- FILL (line 325): the potential of the indicator of the image of `A` under `shapeMap q`, at `shapeMap q y`, is the potential
of `1_A` at `y`: the change of variables `w = q/2 + (q/|q|) w'` preserves the area (a translation and a rotation), and
`|shapeMap q y - shapeMap q w'| = |y - w'|`. -/
theorem cPotential_indicator_shapeMap (q : ℂ) (A : Set ℂ) (y : ℂ) :
    cPotential ((shapeMap q '' A).indicator fun _ => (1 : ℝ)) (shapeMap q y) =
      cPotential (A.indicator fun _ => (1 : ℝ)) y := by
  rw [cPotential_apply, cPotential_apply]
  have h1 := integral_add_left_eq_self (μ := (volume : Measure ℂ))
    (fun w => cGreen (shapeMap q y - w) * (shapeMap q '' A).indicator (fun _ => (1 : ℝ)) w) (q / 2)
  have h2 := (LinearIsometryEquiv.measurePreserving (shapeRotation q)).integral_comp'
    (f := (shapeRotation q).toHomeomorph.toMeasurableEquiv)
    (fun w => cGreen (shapeMap q y - (q / 2 + w)) * (shapeMap q '' A).indicator (fun _ => (1 : ℝ)) (q / 2 + w))
  rw [← h1, ← h2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hT : q / 2 + (shapeRotation q).toHomeomorph.toMeasurableEquiv w = shapeMap q w := rfl
  simp only [hT]
  rw [cGreen_congr_norm (by rw [← dist_eq_norm, dist_shapeMap, dist_eq_norm] :
    ‖shapeMap q y - shapeMap q w‖ = ‖y - w‖)]
  congr 1
  by_cases hw : w ∈ A
  · rw [indicator_of_mem ((shapeMap_injective q).mem_set_image.2 hw), indicator_of_mem hw]
  · rw [indicator_of_notMem (fun h => hw ((shapeMap_injective q).mem_set_image.1 h)), indicator_of_notMem hw]

/-- Line 325, "after rotation and translation", FILL: for `q ≠ 0`, `U_q(q/2 + (q/|q|) y) = w_{|q|/2}(y)`. The two source
terms match since `𝒢` is radial and `shapeMap q` is an isometry taking `∓|q|/2` to `0` and `q`; the potentials of the
shapes match by `cPotential_indicator_shapeMap`. -/
theorem potentialU_shapeMap {q : ℂ} (hq : q ≠ 0) (y : ℂ) :
    potentialU q (shapeMap q y) = potentialW (‖q‖ / 2) y := by
  have h1 : cGreen (shapeMap q y) = cGreen (y + ((‖q‖ / 2 : ℝ) : ℂ)) := by
    apply cGreen_congr_norm
    have h := dist_shapeMap q y (-((‖q‖ / 2 : ℝ) : ℂ))
    rw [shapeMap_neg_half hq, dist_zero_right, dist_eq_norm, sub_neg_eq_add] at h
    exact h
  have h2 : cGreen (shapeMap q y - q) = cGreen (y - ((‖q‖ / 2 : ℝ) : ℂ)) := by
    apply cGreen_congr_norm
    have h := dist_shapeMap q y ((‖q‖ / 2 : ℝ) : ℂ)
    rw [shapeMap_half hq, dist_eq_norm, dist_eq_norm] at h
    exact h
  simp only [potentialU, potentialW]
  rw [limitShape_eq_image hq, cPotential_indicator_shapeMap, h1, h2]
  ring

/-! ### What `t.ms-oval` gives for `U_q` (lines 325-326) -/

/-- Lines 325-326, "By Theorem `t.ms-oval`, after rotation and translation, `U_q` is nonnegative": `U_q(z) ≥ 0` for `z ≠ 0, q`,
from the sign conjunct `hsign` of `t.ms-oval` at `a = |q|/2` (`potentialU_shapeMap`; for `q = 0`, `U_0 = w_0`). -/
theorem potentialU_nonneg
    (hsign : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) →
      0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a))
    (q : ℂ) {z : ℂ} (hz0 : z ≠ 0) (hzq : z ≠ q) : 0 ≤ potentialU q z := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [potentialU_zero]
    exact (hsign 0 le_rfl z (by simpa using hz0) (by simpa using hz0)).1
  · obtain ⟨y, rfl⟩ : ∃ y, shapeMap q y = z := ⟨_, shapeMap_symm q z⟩
    rw [potentialU_shapeMap hq]
    refine (hsign _ (by positivity) y (fun h => hzq ?_) (fun h => hz0 ?_)).1
    · rw [h, shapeMap_half hq]
    · rw [h, shapeMap_neg_half hq]

/-- Lines 325-326, "`U_q` ... vanish[es] outside `Ω(q)`": from the conjunct `hext` of `t.ms-oval` at `a = |q|/2`
(`potentialU_shapeMap`, `mem_limitShape_shapeMap`; for `q = 0`, `Ω(0) = 𝒪_0` and `U_0 = w_0`). -/
theorem potentialU_eq_zero
    (hext : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ∉ oval a →
      potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    (q : ℂ) {z : ℂ} (hz : z ∉ limitShape q) : potentialU q z = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [potentialU_zero]
    rw [limitShape_zero] at hz
    exact (hext 0 le_rfl z hz).1
  · obtain ⟨y, rfl⟩ : ∃ y, shapeMap q y = z := ⟨_, shapeMap_symm q z⟩
    rw [potentialU_shapeMap hq]
    rw [mem_limitShape_shapeMap hq] at hz
    exact (hext _ (by positivity) y hz).1

/-! ### Part (ii) for `Ω(q)` (lines 337-338, 396-402) -/

/-- Part (ii) (lines 337-338, proof lines 396-401): `Ω(q)` contains the open disks of radius `r₀` about `0` and `q`. The disks
of radius `r₀` about `∓|q|/2` lie in `𝒪_{|q|/2}` (`ball_subset_oval`), and `shapeMap q` is an isometry taking them onto the
disks about `0` and `q`; for `q = 0`, `Ω(0) = 𝒪_0`. -/
theorem ball_subset_limitShape (q : ℂ) : ball (0 : ℂ) r₀ ⊆ limitShape q ∧ ball q r₀ ⊆ limitShape q := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [limitShape_zero]
    have h := (ball_subset_oval 0).1
    rw [Complex.ofReal_zero] at h
    exact ⟨h, h⟩
  · have key : ∀ c y₀ : ℂ, shapeMap q y₀ = c → ball y₀ r₀ ⊆ oval (‖q‖ / 2) → ball c r₀ ⊆ limitShape q := by
      intro c y₀ hc hsub z hz
      obtain ⟨y, rfl⟩ : ∃ y, shapeMap q y = z := ⟨_, shapeMap_symm q z⟩
      rw [mem_limitShape_shapeMap hq]
      apply hsub
      rw [mem_ball, ← dist_shapeMap q, hc]
      exact hz
    exact ⟨key 0 _ (shapeMap_neg_half hq) (ball_subset_oval _).2, key q _ (shapeMap_half hq) (ball_subset_oval _).1⟩

/-- Lines 401-402, "Thus every boundary point is at distance at least `r₀` from the sources": the open disks of part (ii)
lie in the interior of `Ω(q)`, which a boundary point avoids. -/
theorem le_norm_of_mem_frontier {q w : ℂ} (hw : w ∈ frontier (limitShape q)) : r₀ ≤ ‖w‖ ∧ r₀ ≤ ‖w - q‖ := by
  have hint : w ∉ interior (limitShape q) := hw.2
  obtain ⟨h0, hq⟩ := ball_subset_limitShape q
  constructor
  · by_contra h
    exact hint (interior_maximal h0 isOpen_ball (mem_ball_zero_iff.2 (not_le.1 h)))
  · by_contra h
    refine hint (interior_maximal hq isOpen_ball ?_)
    rw [mem_ball, dist_eq_norm]
    exact not_le.1 h

/-- A point at distance `< r₀` from a point `w` with `|w| ≥ r₀` and `|w - q| ≥ r₀` is not a source. -/
theorem add_ne_zero_and_ne {q w : ℂ} (hw0 : r₀ ≤ ‖w‖) (hwq : r₀ ≤ ‖w - q‖) {v : ℂ} (hv : ‖v‖ < r₀) :
    w + v ≠ 0 ∧ w + v ≠ q := by
  constructor
  · intro h
    rw [eq_neg_of_add_eq_zero_left h, norm_neg] at hw0
    linarith
  · intro h
    have e : w - q = -v := by rw [← h]; ring
    rw [e, norm_neg] at hwq
    linarith

/-! ### Part (iii): the potential on `ℝ²` with the origin at `w` (lines 404-411) -/

/-- FILL (lines 406-408, the continuity that `t.distributionalsuper` requires): `𝒢` is continuous off the origin. -/
theorem continuousOn_cGreen : ContinuousOn cGreen {0}ᶜ :=
  BallGreenContinuous.continuousOn_contGreen.comp Continuum.Planar.planarEquiv.continuous.continuousOn fun z hz => by
    simpa using hz

/-- `1_{Ω(q)}` read on `ℝ² = EucSpace 2` with the origin moved to `c ∈ ℂ`: `x ↦ 1_{Ω(q)}(c + x)`. -/
noncomputable def shiftedIndicator (q c : ℂ) (x : EucSpace 2) : ℝ :=
  (limitShape q).indicator (fun _ => (1 : ℝ)) (c + Continuum.Planar.planarEquiv.symm x)

theorem measurable_shiftedIndicator (q c : ℂ) : Measurable (shiftedIndicator q c) :=
  (measurable_const.indicator (measurableSet_limitShape q)).comp
    (measurable_const.add Continuum.Planar.planarEquiv.symm.continuous.measurable)

theorem shiftedIndicator_nonneg (q c : ℂ) (x : EucSpace 2) : 0 ≤ shiftedIndicator q c x := by
  unfold shiftedIndicator
  by_cases h : c + Continuum.Planar.planarEquiv.symm x ∈ limitShape q <;> simp [h]

theorem shiftedIndicator_le_one (q c : ℂ) (x : EucSpace 2) : shiftedIndicator q c x ≤ 1 := by
  unfold shiftedIndicator
  by_cases h : c + Continuum.Planar.planarEquiv.symm x ∈ limitShape q <;> simp [h]

theorem abs_shiftedIndicator_le (q c : ℂ) (x : EucSpace 2) : |shiftedIndicator q c x| ≤ 1 := by
  rw [abs_of_nonneg (shiftedIndicator_nonneg q c x)]
  exact shiftedIndicator_le_one q c x

/-- `Ω(q)` is bounded (`isBounded_limitShape`), so the shifted indicator has compact support. -/
theorem hasCompactSupport_shiftedIndicator (q c : ℂ) : HasCompactSupport (shiftedIndicator q c) := by
  obtain ⟨R, hR⟩ := (isBounded_limitShape q).subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : EucSpace 2) (R + ‖c‖)) fun x hx => ?_
  unfold shiftedIndicator
  refine indicator_of_notMem (fun hmem => hx ?_) _
  have h1 := hR hmem
  rw [mem_closedBall_zero_iff] at h1 ⊢
  rw [← Continuum.Planar.planarEquiv.symm.norm_map x]
  calc ‖Continuum.Planar.planarEquiv.symm x‖ = ‖(c + Continuum.Planar.planarEquiv.symm x) - c‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖c + Continuum.Planar.planarEquiv.symm x‖ + ‖c‖ := norm_sub_le _ _
    _ ≤ R + ‖c‖ := by linarith

/-- `𝒢1_{Ω(q)}` on `ℂ` is the library potential of the indicator read on `ℝ²` (the definition `cPotential`). -/
theorem cPotential_indicator_eq (q z : ℂ) :
    cPotential ((limitShape q).indicator fun _ => (1 : ℝ)) z =
      contPotential 2 (shiftedIndicator q 0) (Continuum.Planar.planarEquiv z) := by
  rw [cPotential]
  congr 1
  funext x
  simp [shiftedIndicator]

/-- FILL (lines 406-408, the continuity that `t.distributionalsuper` requires): `U_q` is continuous off the sources. `𝒢` is
continuous off `0` (`continuousOn_cGreen`) and `𝒢1_{Ω(q)}` is continuous by `l.potential-regularity` (a)
(`PotentialRegularity.continuous_contPotential`). -/
theorem continuousOn_potentialU (q : ℂ) : ContinuousOn (potentialU q) {z | z ≠ 0 ∧ z ≠ q} := by
  have hP : Continuous fun z => cPotential ((limitShape q).indicator fun _ => (1 : ℝ)) z := by
    simp only [cPotential_indicator_eq]
    exact (PotentialRegularity.continuous_contPotential (by norm_num) (measurable_shiftedIndicator q 0)
      (abs_shiftedIndicator_le q 0) (hasCompactSupport_shiftedIndicator q 0)).comp Continuum.Planar.planarEquiv.continuous
  have hG1 : ContinuousOn cGreen {z : ℂ | z ≠ 0 ∧ z ≠ q} := continuousOn_cGreen.mono fun z hz => hz.1
  have hG2 : ContinuousOn (fun z => cGreen (z - q)) {z : ℂ | z ≠ 0 ∧ z ≠ q} :=
    continuousOn_cGreen.comp (continuous_sub_right q).continuousOn fun z hz => sub_ne_zero.2 hz.2
  exact (hG1.add hG2).sub hP.continuousOn

/-- `U_q` read on `ℝ² = EucSpace 2` with the origin moved to `w ∈ ℂ` ("centered at `w`", line 410): `x ↦ U_q(w + x)`. -/
noncomputable def shiftedU (q w : ℂ) (x : EucSpace 2) : ℝ := potentialU q (w + Continuum.Planar.planarEquiv.symm x)

/-- `shiftedU q w` is continuous on the disk of radius `r₀` about the origin when `w` is at distance `≥ r₀` from both sources
(`continuousOn_potentialU`, `add_ne_zero_and_ne`). -/
theorem continuousOn_shiftedU {q w : ℂ} (hw0 : r₀ ≤ ‖w‖) (hwq : r₀ ≤ ‖w - q‖) :
    ContinuousOn (shiftedU q w) (ball (0 : EucSpace 2) r₀) := by
  refine (continuousOn_potentialU q).comp (continuous_const.add Continuum.Planar.planarEquiv.symm.continuous).continuousOn
    fun x hx => ?_
  have hx' : ‖Continuum.Planar.planarEquiv.symm x‖ < r₀ := by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.1 hx
  exact add_ne_zero_and_ne hw0 hwq hx'

/-- The library potential `𝒢σ` commutes with translations: `𝒢σ(c + x) = 𝒢(σ(c + ·))(x)` (the change of variables
`y = c + y'`). -/
theorem contPotential_add_left (σ : EucSpace 2 → ℝ) (c x : EucSpace 2) :
    contPotential 2 σ (c + x) = contPotential 2 (fun y => σ (c + y)) x := by
  rw [contPotential_apply, contPotential_apply,
    ← integral_add_left_eq_self (μ := volume) (fun y => contGreen 2 (c + x - y) * σ y) c]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [add_sub_add_left_eq_sub]

/-- `U_q(w + x) = 𝒢(w + x) + 𝒢(w - q + x) - 𝒢1_{Ω(q)}(w + x)` written with the library's `𝒢` and potential on `ℝ²`. -/
theorem shiftedU_eq (q w : ℂ) (x : EucSpace 2) :
    shiftedU q w x = contGreen 2 (Continuum.Planar.planarEquiv w + x) + contGreen 2 (Continuum.Planar.planarEquiv (w - q) + x) -
      contPotential 2 (shiftedIndicator q w) x := by
  simp only [shiftedU, potentialU, cGreen, cPotential_indicator_eq]
  have e1 : Continuum.Planar.planarEquiv (w + Continuum.Planar.planarEquiv.symm x) = Continuum.Planar.planarEquiv w + x := by
    rw [map_add, LinearIsometryEquiv.apply_symm_apply]
  have e2 : Continuum.Planar.planarEquiv (w + Continuum.Planar.planarEquiv.symm x - q) = Continuum.Planar.planarEquiv (w - q) + x := by
    rw [show w + Continuum.Planar.planarEquiv.symm x - q = (w - q) + Continuum.Planar.planarEquiv.symm x by ring, map_add,
      LinearIsometryEquiv.apply_symm_apply]
  have e3 : (fun y => shiftedIndicator q 0 (Continuum.Planar.planarEquiv w + y)) = shiftedIndicator q w := by
    funext y
    simp [shiftedIndicator]
  rw [e1, e2, contPotential_add_left, e3]

/-- `Δψ` vanishes off the support of `ψ`. -/
theorem support_euclLaplacian_subset (ψ : EucSpace 2 → ℝ) :
    Function.support (euclLaplacian 2 ψ) ⊆ tsupport ψ := fun x hx => by
  by_contra h
  exact hx (DistributionalSuper.euclLaplacian_eq_zero_of_notMem_tsupport h)

/-- FILL (lines 405-406, the source terms of `ΔU_q = 1_{Ω(q)}`): `𝒢(c + ·)` is harmonic off `-c` (`𝒢` is harmonic on
`ℝ² ∖ {0}`, `chapter-continuous-potential-theory.tex` line 977, `NewtonShell.isMVHarmonicOn_contGreen_sub`), so it is `C²`
with zero Laplacian there (`l.equivalentdefs`, whose forward direction is `t.harmonicsmooth`:
`isMVHarmonicOn_iff_isHarmonicR`); integrating by parts twice (`DistributionalSuper.integral_mul_laplacian_eq`),
`∫ 𝒢(c + x) Δψ(x) dx = ∫ ψ Δ𝒢(c + ·) = 0` for `ψ ∈ C^∞` with compact support avoiding `-c`. -/
theorem integral_contGreen_add_mul_laplacian {c : EucSpace 2} {ψ : EucSpace 2 → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hc : -c ∉ tsupport ψ) :
    ∫ x, contGreen 2 (c + x) * euclLaplacian 2 ψ x = 0 := by
  have hfun : (fun x : EucSpace 2 => contGreen 2 (-c - x)) = fun x => contGreen 2 (c + x) :=
    funext fun x => NewtonShell.contGreen_congr_norm (by rw [← neg_add', norm_neg])
  have hharm : IsHarmonicR 2 ({-c}ᶜ) (fun x => contGreen 2 (c + x)) := by
    have h := NewtonShell.isMVHarmonicOn_contGreen_sub (d := 2) le_rfl (-c)
    rw [hfun] at h
    exact (isMVHarmonicOn_iff_isHarmonicR (by norm_num) isOpen_compl_singleton).1 h
  have hV : tsupport ψ ⊆ ({-c}ᶜ : Set (EucSpace 2)) := fun x hx h => by
    rw [mem_singleton_iff] at h
    exact hc (h ▸ hx)
  rw [DistributionalSuper.integral_mul_laplacian_eq isOpen_compl_singleton hharm.1 hψ hψc hV]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  show ψ x * euclLaplacian 2 (fun x => contGreen 2 (c + x)) x = 0
  by_cases hx : x = -c
  · rw [hx, image_eq_zero_of_notMem_tsupport hc, zero_mul]
  · rw [hharm.2 x hx, mul_zero]

/-- Lines 404-406, "no source lies in the disk of radius `r₀/2` centered at `w`, so `ΔU_q = 1_{Ω(q)}` there
distributionally" (FILL): for `w` at distance `≥ r₀` from both sources and `ψ ∈ C^∞` with compact support in the disk of
radius `r₀/2` about the origin, `∫ U_q(w + x) Δψ(x) dx = ∫ 1_{Ω(q)}(w + x) ψ(x) dx`. The source terms give `0`
(`integral_contGreen_add_mul_laplacian`) and `-𝒢1_{Ω(q)}` gives `∫ 1_{Ω(q)} ψ` by `c.otherorder.dist`
(`GreenInverse.integral_contPotential_mul_euclLaplacian`). -/
theorem integral_shiftedU_mul_laplacian {q w : ℂ} (hw0 : r₀ ≤ ‖w‖) (hwq : r₀ ≤ ‖w - q‖) {ψ : EucSpace 2 → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψB : tsupport ψ ⊆ ball (0 : EucSpace 2) (r₀ / 2)) :
    ∫ x, shiftedU q w x * euclLaplacian 2 ψ x = ∫ x, shiftedIndicator q w x * ψ x := by
  have hS : IsCompact (tsupport ψ) := hψc
  have hL : Continuous (euclLaplacian 2 ψ) := DistributionalSuper.continuous_euclLaplacian hψ
  have hLs := support_euclLaplacian_subset ψ
  have hpole : ∀ c : ℂ, r₀ ≤ ‖c‖ → -(Continuum.Planar.planarEquiv c) ∉ tsupport ψ := fun c hc h => by
    have h' := hψB h
    rw [mem_ball_zero_iff, norm_neg, LinearIsometryEquiv.norm_map] at h'
    linarith [r₀_pos]
  have hcontG : ∀ c : ℂ, r₀ ≤ ‖c‖ →
      ContinuousOn (fun x : EucSpace 2 => contGreen 2 (Continuum.Planar.planarEquiv c + x)) (tsupport ψ) := fun c hc =>
    BallGreenContinuous.continuousOn_contGreen.comp (continuous_const.add continuous_id).continuousOn
      fun x hx h0 => by
        rw [mem_singleton_iff] at h0
        rw [eq_neg_of_add_eq_zero_right h0] at hx
        exact hpole c hc hx
  have hP : Continuous (contPotential 2 (shiftedIndicator q w)) :=
    PotentialRegularity.continuous_contPotential (by norm_num) (measurable_shiftedIndicator q w)
      (abs_shiftedIndicator_le q w) (hasCompactSupport_shiftedIndicator q w)
  have hI1 := DistributionalSuper.integrable_mul_of_support_subset hS (hcontG w hw0) hL hLs
  have hI2 := DistributionalSuper.integrable_mul_of_support_subset hS (hcontG (w - q) hwq) hL hLs
  have hI3 := DistributionalSuper.integrable_mul_of_support_subset hS hP.continuousOn hL hLs
  have hI12 : Integrable fun x => contGreen 2 (Continuum.Planar.planarEquiv w + x) * euclLaplacian 2 ψ x +
      contGreen 2 (Continuum.Planar.planarEquiv (w - q) + x) * euclLaplacian 2 ψ x := hI1.add hI2
  have h1 := integral_contGreen_add_mul_laplacian hψ hψc (hpole w hw0)
  have h2 := integral_contGreen_add_mul_laplacian hψ hψc (hpole (w - q) hwq)
  have h3 := GreenInverse.integral_contPotential_mul_euclLaplacian (by norm_num : 2 ≤ 2)
    (measurable_shiftedIndicator q w) (abs_shiftedIndicator_le q w) (hasCompactSupport_shiftedIndicator q w)
    (hψ.of_le (DistributionalSuper.natCast_le_top 2)) hψc
  calc ∫ x, shiftedU q w x * euclLaplacian 2 ψ x
      = ∫ x, (contGreen 2 (Continuum.Planar.planarEquiv w + x) * euclLaplacian 2 ψ x +
          contGreen 2 (Continuum.Planar.planarEquiv (w - q) + x) * euclLaplacian 2 ψ x) -
          contPotential 2 (shiftedIndicator q w) x * euclLaplacian 2 ψ x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [shiftedU_eq]
        ring
    _ = (∫ x, contGreen 2 (Continuum.Planar.planarEquiv w + x) * euclLaplacian 2 ψ x) +
          (∫ x, contGreen 2 (Continuum.Planar.planarEquiv (w - q) + x) * euclLaplacian 2 ψ x) -
          ∫ x, contPotential 2 (shiftedIndicator q w) x * euclLaplacian 2 ψ x := by
        rw [integral_sub hI12 hI3, integral_add hI1 hI2]
    _ = ∫ x, shiftedIndicator q w x * ψ x := by
        rw [h1, h2, h3]
        ring

/-- FILL (lines 406-408, `Δ(|z - w|²/4) = 1`): `∫ (|x|²/4) Δψ(x) dx = ∫ ψ` for `ψ ∈ C^∞` with compact support, by
integrating by parts twice (`DistributionalSuper.integral_mul_laplacian_eq`) and `Δ(-|x|²/4) = -1`
(`GreenInverse.euclLaplacian_quadratic`). -/
theorem integral_quadratic_mul_laplacian {ψ : EucSpace 2 → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) : ∫ x, 1 / 4 * ‖x‖ ^ 2 * euclLaplacian 2 ψ x = ∫ x, ψ x := by
  have h := DistributionalSuper.integral_mul_laplacian_eq isOpen_univ
    (GreenInverse.contDiff_quadratic (d := 2) 0 0).contDiffOn hψ hψc (subset_univ _)
  have hL : ∀ y : EucSpace 2,
      euclLaplacian 2 (fun x : EucSpace 2 => 0 - ‖x - 0‖ ^ 2 / (2 * ((2 : ℕ) : ℝ))) y = -1 :=
    GreenInverse.euclLaplacian_quadratic (by norm_num) 0 0
  simp only [hL] at h
  have e : ∀ x : EucSpace 2, (0 - ‖x - 0‖ ^ 2 / (2 * ((2 : ℕ) : ℝ))) * euclLaplacian 2 ψ x =
      -(1 / 4 * ‖x‖ ^ 2 * euclLaplacian 2 ψ x) := fun x => by
    rw [sub_zero]
    push_cast
    ring
  simp only [e, integral_neg, mul_neg_one] at h
  exact neg_injective h

/-- Lines 406-409, "`U_q - |z - w|²/4` is superharmonic, by Theorem `t.distributionalsuper`", in the disk of radius `r₀/2` about
`w` (about the origin, after the shift): `∫ (U_q(w + x) - |x|²/4) Δψ(x) dx = ∫ (1_{Ω(q)}(w + x) - 1) ψ(x) dx ≤ 0` for
nonnegative `ψ` (`integral_shiftedU_mul_laplacian`, `integral_quadratic_mul_laplacian`), and
`DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos`. -/
theorem isSuperharmonicOn_shiftedU_sub {q w : ℂ} (hw0 : r₀ ≤ ‖w‖) (hwq : r₀ ≤ ‖w - q‖) :
    IsSuperharmonicOn (ball (0 : EucSpace 2) (r₀ / 2))
      (fun x => ((shiftedU q w x - 1 / 4 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  have hB : ball (0 : EucSpace 2) (r₀ / 2) ⊆ ball 0 r₀ := ball_subset_ball (by linarith [r₀_pos])
  have hQ : Continuous fun x : EucSpace 2 => 1 / 4 * ‖x‖ ^ 2 := continuous_const.mul (continuous_norm.pow 2)
  have hc : ContinuousOn (fun x => shiftedU q w x - 1 / 4 * ‖x‖ ^ 2) (ball (0 : EucSpace 2) (r₀ / 2)) :=
    ((continuousOn_shiftedU hw0 hwq).mono hB).sub hQ.continuousOn
  refine (DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos (by norm_num) isOpen_ball hc).2
    fun ψ hψ hψc hψB hψ0 => ?_
  have hS : IsCompact (tsupport ψ) := hψc
  have hL : Continuous (euclLaplacian 2 ψ) := DistributionalSuper.continuous_euclLaplacian hψ
  have hI1 := DistributionalSuper.integrable_mul_of_support_subset hS
    ((continuousOn_shiftedU hw0 hwq).mono (hψB.trans hB)) hL (support_euclLaplacian_subset ψ)
  have hI2 := DistributionalSuper.integrable_mul_of_support_subset hS hQ.continuousOn hL (support_euclLaplacian_subset ψ)
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hσψ : ∫ x, shiftedIndicator q w x * ψ x ≤ ∫ x, ψ x :=
    integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (shiftedIndicator_nonneg q w x) (hψ0 x)) hψi
      (Eventually.of_forall fun x => by
        have h1 := shiftedIndicator_le_one q w x
        have h2 := hψ0 x
        show shiftedIndicator q w x * ψ x ≤ ψ x
        nlinarith)
  calc ∫ x, (shiftedU q w x - 1 / 4 * ‖x‖ ^ 2) * euclLaplacian 2 ψ x
      = (∫ x, shiftedU q w x * euclLaplacian 2 ψ x) - ∫ x, 1 / 4 * ‖x‖ ^ 2 * euclLaplacian 2 ψ x := by
        rw [← integral_sub hI1 hI2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        ring
    _ = (∫ x, shiftedIndicator q w x * ψ x) - ∫ x, ψ x := by
        rw [integral_shiftedU_mul_laplacian hw0 hwq hψ hψc hψB, integral_quadratic_mul_laplacian hψ hψc]
    _ ≤ 0 := by linarith

/-- Lines 406-409, "`U_q + |z - w|²/4` is subharmonic ... by Theorem `t.distributionalsuper`", in the disk of radius `r₀/2`
about `w`: `-(U_q(w + x) + |x|²/4)` is superharmonic since `∫ -(U_q(w + x) + |x|²/4) Δψ(x) dx = -∫ (1_{Ω(q)}(w + x) + 1) ψ(x) dx
≤ 0` for nonnegative `ψ`. -/
theorem isSubharmonicOn_shiftedU_add {q w : ℂ} (hw0 : r₀ ≤ ‖w‖) (hwq : r₀ ≤ ‖w - q‖) :
    IsSubharmonicOn (ball (0 : EucSpace 2) (r₀ / 2))
      (fun x => ((shiftedU q w x + 1 / 4 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  have hneg : (fun x : EucSpace 2 => -((shiftedU q w x + 1 / 4 * ‖x‖ ^ 2 : ℝ) : EReal)) =
      fun x => ((-(shiftedU q w x + 1 / 4 * ‖x‖ ^ 2) : ℝ) : EReal) := funext fun x => (EReal.coe_neg _).symm
  show IsSuperharmonicOn _ (fun x => -((shiftedU q w x + 1 / 4 * ‖x‖ ^ 2 : ℝ) : EReal))
  rw [hneg]
  have hB : ball (0 : EucSpace 2) (r₀ / 2) ⊆ ball 0 r₀ := ball_subset_ball (by linarith [r₀_pos])
  have hQ : Continuous fun x : EucSpace 2 => 1 / 4 * ‖x‖ ^ 2 := continuous_const.mul (continuous_norm.pow 2)
  have hc : ContinuousOn (fun x => -(shiftedU q w x + 1 / 4 * ‖x‖ ^ 2)) (ball (0 : EucSpace 2) (r₀ / 2)) :=
    (((continuousOn_shiftedU hw0 hwq).mono hB).add hQ.continuousOn).neg
  refine (DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos (by norm_num) isOpen_ball hc).2
    fun ψ hψ hψc hψB hψ0 => ?_
  have hS : IsCompact (tsupport ψ) := hψc
  have hL : Continuous (euclLaplacian 2 ψ) := DistributionalSuper.continuous_euclLaplacian hψ
  have hI1 := DistributionalSuper.integrable_mul_of_support_subset hS
    ((continuousOn_shiftedU hw0 hwq).mono (hψB.trans hB)) hL (support_euclLaplacian_subset ψ)
  have hI2 := DistributionalSuper.integrable_mul_of_support_subset hS hQ.continuousOn hL (support_euclLaplacian_subset ψ)
  have hσψ : 0 ≤ ∫ x, shiftedIndicator q w x * ψ x :=
    integral_nonneg fun x => mul_nonneg (shiftedIndicator_nonneg q w x) (hψ0 x)
  have hψpos : 0 ≤ ∫ x, ψ x := integral_nonneg hψ0
  calc ∫ x, -(shiftedU q w x + 1 / 4 * ‖x‖ ^ 2) * euclLaplacian 2 ψ x
      = -((∫ x, shiftedU q w x * euclLaplacian 2 ψ x) + ∫ x, 1 / 4 * ‖x‖ ^ 2 * euclLaplacian 2 ψ x) := by
        rw [← integral_add hI1 hI2, ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        ring
    _ = -((∫ x, shiftedIndicator q w x * ψ x) + ∫ x, ψ x) := by
        rw [integral_shiftedU_mul_laplacian hw0 hwq hψ hψc hψB, integral_quadratic_mul_laplacian hψ hψc]
    _ ≤ 0 := by linarith

/-- Line 410, "the zero `w` of `U_q`" (FILL): for `w ∈ ∂Ω(q)`, `U_q(w) = 0`. The point `w` is a limit of points outside
`Ω(q)`, where `U_q` vanishes (`potentialU_eq_zero`), and `U_q` is continuous at `w` (`continuousOn_potentialU`; `w` is not a
source, `le_norm_of_mem_frontier`). -/
theorem potentialU_eq_zero_of_mem_frontier
    (hext : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ∉ oval a →
      potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    {q w : ℂ} (hw : w ∈ frontier (limitShape q)) : potentialU q w = 0 := by
  obtain ⟨hw0, hwq⟩ := le_norm_of_mem_frontier hw
  have hsrc := add_ne_zero_and_ne hw0 hwq (v := 0) (by rw [norm_zero]; exact r₀_pos)
  rw [add_zero] at hsrc
  have hcont : ContinuousAt (potentialU q) w :=
    (continuousOn_potentialU q).continuousAt
      ((isOpen_compl_singleton.inter isOpen_compl_singleton).mem_nhds hsrc)
  have hcl : w ∈ closure (limitShape q)ᶜ := by
    rw [closure_compl]
    exact hw.2
  have himg : potentialU q '' (limitShape q)ᶜ ⊆ {0} := by
    rintro _ ⟨z, hz, rfl⟩
    exact potentialU_eq_zero hext q hz
  have h := closure_mono himg (hcont.continuousWithinAt.mem_closure_image hcl)
  rwa [closure_singleton, mem_singleton_iff] at h

/-- Part (iii) (lines 339-342, proof lines 404-411): for `w ∈ ∂Ω(q)` and `|z - w| < r₀/4`, `0 ≤ U_q(z) ≤ 6|z - w|²`.
By part (ii) the sources are at distance `≥ r₀` from `w` (`le_norm_of_mem_frontier`), so `z` is not a source and
`0 ≤ U_q(z)` (line 325, `potentialU_nonneg`). Proposition `p.continuumatmostquadratic` (`AtMostQuadratic.atMostQuadratic`),
"centered at the zero `w` of `U_q`" (`potentialU_eq_zero_of_mem_frontier`), applied to `x ↦ U_q(w + x)` on the disk of radius
`R = r₀/2` with `λ = 1/4` and `β = 1/2` (`isSubharmonicOn_shiftedU_add`, `isSuperharmonicOn_shiftedU_sub`), gives
`U_q(z) ≤ C (U_q(w) + 8λ|z - w|²) = 6|z - w|²` for `|z - w| < βR = r₀/4` (FILL: `C = (1 + β)/(1 - β) = 3`). -/
theorem potentialU_le_of_mem_frontier
    (hsign : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) →
      0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a))
    (hext : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ∉ oval a →
      potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    {q w : ℂ} (hw : w ∈ frontier (limitShape q)) {z : ℂ} (hz : dist z w < r₀ / 4) :
    0 ≤ potentialU q z ∧ potentialU q z ≤ 6 * dist z w ^ 2 := by
  obtain ⟨hw0, hwq⟩ := le_norm_of_mem_frontier hw
  have hr := r₀_pos
  -- `z = w + (z - w)` is not a source
  have hzw : ‖z - w‖ < r₀ := by rw [← dist_eq_norm]; linarith
  have hsrc := add_ne_zero_and_ne hw0 hwq hzw
  rw [add_sub_cancel] at hsrc
  refine ⟨potentialU_nonneg hsign q hsrc.1 hsrc.2, ?_⟩
  -- `p.continuumatmostquadratic` for `x ↦ U_q(w + x)` on `𝔹(0, r₀/2)`, `λ = 1/4`, `β = 1/2`
  have hf0 : ∀ x ∈ ball (0 : EucSpace 2) (r₀ / 2), 0 ≤ shiftedU q w x := fun x hx => by
    have hx' : ‖Continuum.Planar.planarEquiv.symm x‖ < r₀ := by
      rw [LinearIsometryEquiv.norm_map]
      linarith [mem_ball_zero_iff.1 hx]
    have h := add_ne_zero_and_ne hw0 hwq hx'
    exact potentialU_nonneg hsign q h.1 h.2
  have hfc : ContinuousOn (shiftedU q w) (ball (0 : EucSpace 2) (r₀ / 2)) :=
    (continuousOn_shiftedU hw0 hwq).mono (ball_subset_ball (by linarith))
  have hx : Continuum.Planar.planarEquiv (z - w) ∈ ball (0 : EucSpace 2) (1 / 2 * (r₀ / 2)) := by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    linarith
  have h := AtMostQuadratic.atMostQuadratic (d := 2) (by norm_num) hf0 hfc (lam := 1 / 4) (β := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (isSubharmonicOn_shiftedU_add hw0 hwq)
    (isSuperharmonicOn_shiftedU_sub hw0 hwq) hx
  have e1 : shiftedU q w (Continuum.Planar.planarEquiv (z - w)) = potentialU q z := by
    rw [shiftedU, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
  have e0 : shiftedU q w 0 = 0 := by
    rw [shiftedU, map_zero, add_zero]
    exact potentialU_eq_zero_of_mem_frontier hext hw
  rw [e1, e0, LinearIsometryEquiv.norm_map, ← dist_eq_norm] at h
  norm_num at h
  linarith

/-- `l.ms-domain-continuity` (ii) and (iii) (65beea4 lines 330-346, proof lines 396-411): the conjuncts (ii) and (iii) of the
frozen `Statement.l_ms_domain_continuity`, for every `q ∈ ℂ`, under the two conjuncts of `Statement.t_ms_oval` that the proof
uses (line 325): the sign of `w_a` (`hsign`) and its vanishing outside `𝒪_a` (`hext`), for every `a ≥ 0`. -/
theorem l_ms_domain_continuity_ii_iii
    (hsign : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) →
      0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a))
    (hext : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ∉ oval a →
      potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    (q : ℂ) :
    (Metric.ball (0 : ℂ) r₀ ⊆ limitShape q ∧ Metric.ball q r₀ ⊆ limitShape q) ∧
    ∀ w ∈ frontier (limitShape q), ∀ z : ℂ, dist z w < r₀ / 4 →
      0 ≤ potentialU q z ∧ potentialU q z ≤ 6 * dist z w ^ 2 :=
  ⟨ball_subset_limitShape q, fun _ hw _ hz => potentialU_le_of_mem_frontier hsign hext hw hz⟩

end LaplacianGrowth.MultipleSources.DomainContinuity
