import LaplacianGrowth.MultipleSources.OvalPositivityHarmonic

/-!
# `t.ms-oval`, Step 3: inside the oval the potential is positive (`chapter-multiple-sources.tex`, book pin `65beea4`)

Step 3 of the proof of Theorem `t.ms-oval` (lines 267-303), for `0 ≤ a < r₀`: `w_a > 0` on `𝒪_a` away from the
sources. Step 2 (lines 232-265, `w_a` and `∇w_a` vanish outside `𝒪_a`) is the hypothesis `hext`. The plane is `ℂ`; the
library's potential theory lives on `ℝ² = EucSpace 2`, read through the isometry `Continuum.Planar.planarEquiv` (`Defs.lean`).
`V = ∂_y w_a` is `fderiv ℝ (potentialW a) z I`, and `𝒪⁺ = 𝒪_a ∩ {y > 0}`. The geometry of `𝒪_a` and the quartic
boundary (lines 301-303) are in `OvalQuartic.lean`. Map of the Lean names to the book (FILL = a step the book leaves
to the reader):

* Lines 277-278 and 300-301, "by reflection symmetry": `potentialW_conj` (`w_a(z̄) = w_a(z)`; FILL:
  `𝒢(z̄ ∓ a) = 𝒢(z ∓ a)`, and the change of variables `w ↦ w̄` in `𝒢1_{𝒪_a}`, `𝒪_a` being symmetric,
  `conj_mem_oval_iff`), and `fderiv_conj_apply_I` (FILL: the derivative `∂_y` of a function even in `y` is odd in `y`,
  so it vanishes on the real axis, `fderiv_apply_I_eq_zero_of_im_eq_zero`).
* Lines 270-271, "By Corollaries `c.otherorder` and `c.otherorder.dist`, `Δw_a = 1` inside the oval away from the
  sources": `integral_mul_euclLaplacian_eq` (`∫ (w_a - m 𝒢(· - s) - |· - c|²/4) Δψ = -ψ(a) - ψ(-a) + m ψ(s)` for
  `ψ` with compact support in `𝒪_a`), from `integral_cGreen_sub_mul_euclLaplacian` (`c.otherorder`,
  `GreenInverse.contPotential_euclLaplacian`), `integral_cPotential_oval_mul_euclLaplacian` (`c.otherorder.dist`,
  `GreenInverse.integral_contPotential_mul_euclLaplacian`) and FILL `integral_norm_sub_sq_mul_euclLaplacian`
  (`Δ|z - c|²/4 = 1`, integrating by parts twice, `DistributionalSuper.integral_mul_laplacian_eq`).
* Lines 271-274, "`w_a - |z|²/4` is harmonic there by `t.distributionalsuper`": `isMVHarmonicOn_of_integral` (the
  distributional Laplacian vanishes, so the function and its negative are superharmonic,
  `DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos`, hence harmonic,
  `IsSuperharmonicAt.isMVHarmonicAt`) and `isMVHarmonicOn_potentialW_sub`. "And hence smooth by `t.harmonicsmooth`"
  enters through `Planar.isMVHarmonicOn_iff_contDiffOn_laplacian` (harmonic functions are `C²`, from
  `IsMVHarmonicOn.contDiffOn`).
* Lines 274-276, "`V` is harmonic on `𝒪⁺`": `isMVHarmonicOn_fderiv_I` (FILL: `∂_y(w_a - |z|²/4) = -Im g` for the
  holomorphic `g = ∂_x - i∂_y` of `ss.planar-harmonic`, `Planar.differentiableOn_partialXSubIPartialY`, and
  `∂_y |z|²/4 = Im(z/2)`, so `V = Im(z/2 - g)` is harmonic, `Planar.isMVHarmonicOn_im`); `V` is continuous away from
  the sources (`continuousOn_fderiv_I`, from `l.ms-potential-c1`). "The connected set `𝒪⁺`":
  `isPreconnected_oval_upper` (`OvalQuartic.lean`).
* Lines 276-278, "`V = 0` on the boundary of `𝒪⁺` except at the sources": on the curved boundary by Step 2
  (`fderiv_I_eq_zero_of_notMem`, from `hext`), on the real axis by reflection symmetry
  (`fderiv_I_eq_zero_of_im_eq_zero`).
* Lines 278-285, the mass `m_s` and "`w_a - m_s 𝒢(· - s) - |z - s|²/4` is harmonic and even in `y` on a small disk
  about `s`, so `V(x, y) = -m_s y/(2π((x - s)² + y²)) + O(y)`": `isMVHarmonicOn_source` (FILL: the same distributional
  computation, `-ψ(a) - ψ(-a) + m_s ψ(s) = 0` for `ψ` supported in the disk), and inside
  `exists_fderiv_I_neg_near_source` the bound `|∂_y g| ≤ C |y|` (FILL: `∂_y` of the even `C²` function `g` vanishes on
  the real axis and is Lipschitz, the mean value inequality) and the formula `V = ∂_y g - m_s y/(2π|z - s|²) + y/2`
  (FILL: `V` is the sum of `∂_y` of the three terms, `∂_y 𝒢(z - s) = -y/(2π|z - s|²)`,
  `hasFDerivAt_norm_sub_sq_div_four`).
* Lines 286-287, "Therefore `V ≤ 0` on sufficiently small upper half-circles about the sources":
  `exists_fderiv_I_neg_near_source` (`V < 0` at the points `z` with `|z - s| < ε₀` and `y > 0`).
* Lines 287-289, "Applying the minimum principle, Lemma `l.minimumprinciple`(a), to `-V` with these half-disks removed
  and letting their radii decrease to zero gives `V ≤ 0` on `𝒪⁺`": `fderiv_I_nonpos` (`minimumPrinciple_attained` on
  `ℝ²`, with `isSuperharmonicOn_neg_fderiv_I` and `continuousOn_neg_fderiv_I_symm`).
* Lines 289-291, "The strict inequality near each source and the strong minimum principle, Lemma `l.strongmin`, give
  `V < 0` throughout `𝒪⁺`": `fderiv_I_neg` (`strongMin` on `ℝ²`).
* Lines 292-300, the vertical segment to the first boundary point and `w_a(x, y) = -∫_y^{t₁} V(x, t) dt > 0`, also on
  `𝒪_a ∩ ℝ` away from the sources: `potentialW_pos_of_im_nonneg`; lines 300-301, "By reflection, `w_a > 0` in the lower
  half of the oval": `potentialW_pos`.
* `t_ms_oval_of_lt`: the conjuncts of the frozen `t_ms_oval` for `0 ≤ a < r₀` that Step 3 proves (the sources lie in
  the oval, the sign of `w_a`, and the quartic boundary), from Step 2 as the hypothesis `hext`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate

namespace LaplacianGrowth.MultipleSources.OvalPositivity
open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.MultipleSources
variable {a : ℝ}

/-! ### Near the sources (lines 278-287) -/

/-- Lines 280-281, "The function `w_a - m_s 𝒢(· - s) - |z - s|²/4` is harmonic ... on a small disk about `s`", with the
mass `m_s` (lines 278-279: one, or two if `a = 0`). FILL: on a disk `𝔹(s, ρ) ⊂ 𝒪_a` not containing the other source,
`isMVHarmonicOn_of_integral` applies: the source terms are `-ψ(s) - ψ(-s) + m_s ψ(s) = 0` (for `a > 0`, `ψ(-s) = 0`; for
`a = 0`, `-2ψ(0) + 2ψ(0) = 0`), and the function is continuous on the disk, being `𝒢(z + s) - 𝒢1_{𝒪_a}(z) - |z - s|²/4`
(`a > 0`) or `-𝒢1_{𝒪_a}(z) - |z|²/4` (`a = 0`) there. -/
theorem isMVHarmonicOn_source (ha0 : 0 ≤ a) (ha : a < r₀) {s : ℝ} (hs : s = a ∨ s = -a) {ρ : ℝ}
    (hρO : ball (s : ℂ) ρ ⊆ oval a) (hρs : a ≠ 0 → ρ ≤ 2 * a) :
    IsMVHarmonicOn (ball (s : ℂ) ρ)
      (fun z => potentialW a z - (if a = 0 then 2 else 1) * cGreen (z - s) - ‖z - s‖ ^ 2 / 4) := by
  have hcP := (contDiff_cPotential_oval ha0 ha).continuous
  -- the other source is not in the disk
  have hfar : a ≠ 0 → ∀ t : ℝ, (t = a ∨ t = -a) → ((-t : ℝ) : ℂ) ∉ ball (t : ℂ) ρ := by
    intro ha' t ht hmem
    have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha')
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show -t - t = -(2 * t) by ring, abs_neg, abs_mul, abs_two] at hmem
    have : |t| = a := by rcases ht with rfl | rfl <;> simp [abs_of_nonneg ha0]
    linarith [hρs ha']
  apply isMVHarmonicOn_of_integral ha0 ha _ s s isOpen_ball hρO
  · rcases eq_or_ne a 0 with h0 | h0
    · subst h0
      have hs0 : s = 0 := by rcases hs with rfl | rfl <;> simp
      subst hs0
      refine ContinuousOn.congr (f := fun z => -cPotential ((oval 0).indicator fun _ => (1 : ℝ)) z - ‖z‖ ^ 2 / 4)
        (by fun_prop) fun z _ => ?_
      simp only [potentialW, if_pos, Complex.ofReal_zero, sub_zero, add_zero]
      ring
    · have hother : ∀ z ∈ ball (s : ℂ) ρ, z + s ≠ 0 := fun z hz h => by
        have : z = ((-s : ℝ) : ℂ) := by push_cast; linear_combination h
        exact hfar h0 s hs (this ▸ hz)
      have hG : ContinuousOn (fun z : ℂ => cGreen (z + s)) (ball (s : ℂ) ρ) := fun z hz =>
        (ContinuousAt.comp (g := cGreen) (f := fun w : ℂ => w + (s : ℂ))
          (OvalDisks.contDiffAt_cGreen (n := 0) (hother z hz)).continuousAt
          (continuous_add_const _).continuousAt).continuousWithinAt
      refine ContinuousOn.congr (f := fun z => cGreen (z + s) -
          cPotential ((oval a).indicator fun _ => (1 : ℝ)) z - ‖z - s‖ ^ 2 / 4)
        ((hG.sub hcP.continuousOn).sub (by fun_prop)) fun z _ => ?_
      simp only [potentialW, if_neg h0, one_mul]
      rcases hs with rfl | rfl
      · ring
      · simp only [Complex.ofReal_neg, sub_neg_eq_add, ← sub_eq_add_neg]
        ring
  · intro ψ hψU
    rcases eq_or_ne a 0 with h0 | h0
    · subst h0
      have hs0 : s = 0 := by rcases hs with rfl | rfl <;> simp
      subst hs0
      simp
      ring
    · simp only [if_neg h0, one_mul]
      rcases hs with rfl | rfl
      · rw [show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by push_cast; ring,
          apply_eq_zero_of_notMem hψU (hfar h0 s (Or.inl rfl))]
        ring
      · have h1 := apply_eq_zero_of_notMem hψU (hfar h0 (-a) (Or.inr rfl))
        rw [neg_neg] at h1
        rw [h1, show (-(a : ℂ)) = ((-a : ℝ) : ℂ) by push_cast; ring]
        ring

/-- Lines 280-285, the step "`∂_y g = O(y)`" in the proof of `exists_fderiv_I_neg_near_source` (FILL: the mean value
inequality). If `g` is `C²` on `𝔹(s, ρ)` (`s` real) and even in `y` (`g(z̄) = g(z)`), then `∂_y g = 0` on the real
axis (`fderiv_apply_I_eq_zero_of_im_eq_zero`) and, `∂_y g` being `C¹`, `|∂_y g(z)| ≤ C |y|` on `cl 𝔹(s, ρ/2)`. -/
theorem abs_fderiv_I_le_mul_abs_im {g : ℂ → ℝ} {s ρ : ℝ} (hρ : 0 < ρ) (hg2 : ContDiffOn ℝ 2 g (ball (s : ℂ) ρ))
    (hgconj : ∀ z, g (conj z) = g z) :
    ∃ C, ∀ z ∈ closedBall (s : ℂ) (ρ / 2), |fderiv ℝ g z Complex.I| ≤ C * |z.im| := by
  have hgd : ∀ z ∈ ball (s : ℂ) ρ, DifferentiableAt ℝ g z := fun z hz =>
    (hg2.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  set φ : ℂ → ℝ := fun z => fderiv ℝ g z Complex.I with hφ
  have hφ1 : ContDiffOn ℝ 1 φ (ball (s : ℂ) ρ) :=
    (hg2.fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply contDiffOn_const
  have hsub : closedBall (s : ℂ) (ρ / 2) ⊆ ball (s : ℂ) ρ := closedBall_subset_ball (half_lt_self hρ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (s : ℂ) (ρ / 2)).exists_bound_of_continuousOn
    ((hφ1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub)
  refine ⟨C, fun z hz => ?_⟩
  have hre : ((z.re : ℝ) : ℂ) ∈ closedBall (s : ℂ) (ρ / 2) := by
    rw [mem_closedBall, Complex.dist_eq] at hz ⊢
    refine le_trans ?_ hz
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |z.re - s| = |(z - s).re| := by simp
      _ ≤ ‖z - s‖ := Complex.abs_re_le_norm _
  have hφre : φ (z.re : ℂ) = 0 :=
    fderiv_apply_I_eq_zero_of_im_eq_zero hgconj (Complex.ofReal_im _) (hgd _ (hsub hre))
  have hlip := (convex_closedBall (s : ℂ) (ρ / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hφ1.differentiableOn one_ne_zero x (hsub hx)).differentiableAt (isOpen_ball.mem_nhds (hsub hx)))
    hC hre hz
  rw [hφre, sub_zero, Real.norm_eq_abs] at hlip
  have hzr : ‖z - (z.re : ℂ)‖ = |z.im| := by
    rw [show z - (z.re : ℂ) = ((z.im : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  rwa [hzr] at hlip

/-- Lines 280-287: near a source `s` (mass `m_s`), `V(x, y) = -m_s y/(2π((x - s)² + y²)) + O(y)`, so `V < 0` at the
points of the upper half-plane close to `s` ("Therefore `V ≤ 0` on sufficiently small upper half-circles about the
sources", with strict inequality). Proof: on a disk `𝔹(s, ρ)`, `g = w_a - m_s 𝒢(· - s) - |z - s|²/4` is harmonic
(`isMVHarmonicOn_source`), hence `C²` (`t.harmonicsmooth`), and even in `y` (`potentialW_conj`), so `∂_y g = 0` on the
real axis and, `∂_y g` being `C¹`, `|∂_y g(z)| ≤ C |y|` on `cl 𝔹(s, ρ/2)` (`abs_fderiv_I_le_mul_abs_im`). Then
`V = ∂_y g + m_s ∂_y 𝒢(· - s) + ∂_y |· - s|²/4 = ∂_y g - m_s y/(2π|z - s|²) + y/2` (FILL), which is negative for `y > 0`
and `|z - s|` small. -/
theorem exists_fderiv_I_neg_near_source (ha0 : 0 ≤ a) (ha : a < r₀) {s : ℝ} (hs : s = a ∨ s = -a) :
    ∃ ε₀ > 0, ∀ z : ℂ, ‖z - s‖ < ε₀ → 0 < z.im → fderiv ℝ (potentialW a) z Complex.I < 0 := by
  have hsO : (s : ℂ) ∈ oval a := by
    rcases hs with rfl | rfl
    · exact (ofReal_mem_oval ha0).1
    · rw [Complex.ofReal_neg]
      exact (ofReal_mem_oval ha0).2
  obtain ⟨ρ₁, hρ₁, hρ₁O⟩ := Metric.isOpen_iff.1 (isOpen_oval ha0 ha) _ hsO
  obtain ⟨ρ, hρ, hρO, hρs⟩ : ∃ ρ > 0, ball (s : ℂ) ρ ⊆ oval a ∧ (a ≠ 0 → ρ ≤ 2 * a) := by
    rcases eq_or_ne a 0 with h | h
    · exact ⟨ρ₁, hρ₁, hρ₁O, fun h' => absurd h h'⟩
    · have : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h)
      exact ⟨min ρ₁ (2 * a), by positivity, (ball_subset_ball (min_le_left _ _)).trans hρ₁O,
        fun _ => min_le_right _ _⟩
  set m : ℝ := if a = 0 then 2 else 1 with hm
  have hm1 : 1 ≤ m := by
    rw [hm]
    split_ifs <;> norm_num
  set g : ℂ → ℝ := fun z => potentialW a z - m * cGreen (z - s) - ‖z - s‖ ^ 2 / 4 with hg
  have hg2 : ContDiffOn ℝ 2 g (ball (s : ℂ) ρ) :=
    ((Planar.isMVHarmonicOn_iff_contDiffOn_laplacian isOpen_ball).1 (isMVHarmonicOn_source ha0 ha hs hρO hρs)).1
  have hgconj : ∀ z, g (conj z) = g z := fun z => by
    simp only [hg]
    rw [potentialW_conj ha, cGreen_conj_sub_ofReal, show conj z - (s : ℂ) = conj (z - s) by simp, Complex.norm_conj]
  have hgd : ∀ z ∈ ball (s : ℂ) ρ, DifferentiableAt ℝ g z := fun z hz =>
    (hg2.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  -- `∂_y g = O(y)`
  obtain ⟨C, hφbd⟩ := abs_fderiv_I_le_mul_abs_im hρ hg2 hgconj
  set φ : ℂ → ℝ := fun z => fderiv ℝ g z Complex.I with hφ
  -- `V = ∂_y g + m_s ∂_y 𝒢(· - s) + ∂_y |· - s|²/4`
  have hV : ∀ z ∈ ball (s : ℂ) ρ, z ≠ s → fderiv ℝ (potentialW a) z Complex.I =
      φ z - m / (2 * Real.pi) * z.im / ‖z - s‖ ^ 2 + z.im / 2 := by
    intro z hz hzs
    have hzs' : z - s ≠ 0 := sub_ne_zero.2 hzs
    have hG : HasFDerivAt (fun w : ℂ => cGreen (w - s))
        ((-(1 / (2 * Real.pi)) * (‖z - s‖ ^ 2)⁻¹) • innerSL ℝ (z - s)) z := by
      have h1 := (PotentialC1.hasFDerivAt_cGreen hzs').comp z ((hasFDerivAt_id z).sub_const (s : ℂ))
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1
    have hW : potentialW a = fun w => g w + m * cGreen (w - s) + ‖w - s‖ ^ 2 / 4 := by
      funext w
      simp only [hg]
      ring
    have hsum := ((hgd z hz).hasFDerivAt.add (hG.const_mul m)).add (hasFDerivAt_norm_sub_sq_div_four (s : ℂ) z)
    rw [hW, (show HasFDerivAt (fun w => g w + m * cGreen (w - (s : ℂ)) + ‖w - (s : ℂ)‖ ^ 2 / 4) _ z from hsum).fderiv]
    simp only [add_apply, _root_.smul_apply, innerSL_apply_apply, inner_I_right,
      smul_eq_mul, Complex.sub_im, Complex.ofReal_im, sub_zero, hφ]
    field_simp
    ring
  -- the choice of `ε₀`
  set K : ℝ := |C| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hπ := Real.pi_pos
  refine ⟨min (ρ / 2) (min 1 (1 / (2 * Real.pi * K))), by positivity, fun z hz hzim => ?_⟩
  have hz1 : ‖z - s‖ < ρ / 2 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 : ‖z - s‖ < 1 := lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _))
  have hz3 : ‖z - s‖ < 1 / (2 * Real.pi * K) := lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_right _ _))
  have hzs : z ≠ s := fun h => by
    rw [h, Complex.ofReal_im] at hzim
    exact lt_irrefl _ hzim
  have hzb : z ∈ ball (s : ℂ) ρ := by
    rw [mem_ball, Complex.dist_eq]
    linarith
  have hzcb : z ∈ closedBall (s : ℂ) (ρ / 2) := by
    rw [mem_closedBall, Complex.dist_eq]
    linarith
  rw [hV z hzb hzs]
  set δ := ‖z - s‖ with hδdef
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 hzs)
  have hφz : φ z ≤ |C| * z.im := by
    have h1 := hφbd z hzcb
    rw [abs_of_pos hzim] at h1
    have h2 : C * z.im ≤ |C| * z.im := mul_le_mul_of_nonneg_right (le_abs_self C) hzim.le
    linarith [le_abs_self (φ z)]
  have hKδ : 2 * Real.pi * K * δ ^ 2 < 1 := by
    have h1 : 2 * Real.pi * K * δ < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hz3
      linarith
    have h2 : δ ^ 2 < δ := by nlinarith
    nlinarith [mul_pos (mul_pos two_pos hπ) hK0]
  have hkey : 2 * Real.pi * δ ^ 2 * (φ z - m / (2 * Real.pi) * z.im / δ ^ 2 + z.im / 2) < 0 := by
    have e : 2 * Real.pi * δ ^ 2 * (φ z - m / (2 * Real.pi) * z.im / δ ^ 2 + z.im / 2) =
        2 * Real.pi * δ ^ 2 * φ z - m * z.im + Real.pi * δ ^ 2 * z.im := by
      field_simp
    rw [e]
    have h1 : 2 * Real.pi * δ ^ 2 * φ z ≤ 2 * Real.pi * δ ^ 2 * (|C| * z.im) :=
      mul_le_mul_of_nonneg_left hφz (by positivity)
    have h2 : 2 * Real.pi * δ ^ 2 * (|C| * z.im) + Real.pi * δ ^ 2 * z.im ≤ 2 * Real.pi * K * δ ^ 2 * z.im := by
      rw [hK]
      nlinarith [mul_pos (mul_pos hπ (pow_pos hδ 2)) hzim]
    have h3 : 2 * Real.pi * K * δ ^ 2 * z.im < z.im := by nlinarith
    nlinarith
  exact neg_of_mul_neg_right hkey (by positivity)

/-! ### `V < 0` on `𝒪⁺`: the minimum principles (lines 286-291) -/

/-- The superharmonic function `-V` read on `ℝ²`: on an open `D ⊂ 𝒪⁺`, `x ↦ -V(e⁻¹x)` is superharmonic on `e(D)`
(`isMVHarmonicOn_fderiv_I` read through `Continuum.Planar.planarEquiv`, `Planar.isMVHarmonicOn_planarEquiv_image_iff`). -/
theorem isSuperharmonicOn_neg_fderiv_I (ha0 : 0 ≤ a) (ha : a < r₀) {D : Set ℂ}
    (hD : D ⊆ oval a ∩ {w : ℂ | 0 < w.im}) :
    IsSuperharmonicOn (Continuum.Planar.planarEquiv '' D)
      (fun x => ((-fderiv ℝ (potentialW a) (Continuum.Planar.planarEquiv.symm x) Complex.I : ℝ) : EReal)) := by
  have h1 : IsMVHarmonicOn D (fun z => -fderiv ℝ (potentialW a) z Complex.I) := by
    refine fun z hz => (isMVHarmonicOn_fderiv_I ha0 ha).neg z ⟨(hD hz).1, ?_, ?_⟩
    · intro h
      have := (hD hz).2
      rw [h, mem_setOf_eq, Complex.ofReal_im] at this
      exact lt_irrefl _ this
    · intro h
      have := (hD hz).2
      rw [h, mem_setOf_eq, Complex.neg_im, Complex.ofReal_im, neg_zero] at this
      exact lt_irrefl _ this
  have h2 := Planar.isMVHarmonicOn_planarEquiv_image_iff.2 h1
  rw [planarEquiv_eq] at h2
  exact h2.isSuperharmonicOn

/-- `-V ∘ e⁻¹` is continuous, as an `[-∞, +∞]`-valued function, on `e(K)` for `K` away from the sources. -/
theorem continuousOn_neg_fderiv_I_symm (ha0 : 0 ≤ a) (ha : a < r₀) {K : Set ℂ}
    (hK : K ⊆ {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)}) :
    ContinuousOn (fun x => ((-fderiv ℝ (potentialW a) (Continuum.Planar.planarEquiv.symm x) Complex.I : ℝ) : EReal))
      (Continuum.Planar.planarEquiv '' K) := by
  refine continuous_coe_real_ereal.comp_continuousOn
    (((continuousOn_fderiv_I ha0 ha).comp Continuum.Planar.planarEquiv.symm.continuous.continuousOn ?_).neg)
  rintro _ ⟨z, hz, rfl⟩
  simpa using hK hz

/-- Lines 287-289, "Applying the minimum principle, Lemma `l.minimumprinciple`(a), to `-V` with these half-disks
removed and letting their radii decrease to zero gives `V ≤ 0` on `𝒪⁺`". For `z ∈ 𝒪⁺`, take `ε` smaller than the radii
`ε₀` of `exists_fderiv_I_neg_near_source` at both sources and than `|z ∓ a|`, and `D = 𝒪⁺ ∖ (cl 𝔹(a, ε) ∪ cl 𝔹(-a, ε))`,
a bounded open set containing `z`. `-V` is harmonic in `D` and continuous on `cl D` (which avoids the sources); by
`l.minimumprinciple` (a) (`minimumPrinciple_attained`, on `ℝ²` through `Continuum.Planar.planarEquiv`) its minimum over `cl D` is attained
at a point `p` of `∂D`, where `V(p) ≤ 0`: `V(p) = 0` if `p ∉ 𝒪_a` (Step 2, `hext`) or `p` is real (reflection), and
`V(p) < 0` if `p ∈ 𝒪⁺` lies on one of the two half-circles. ("Letting the radii decrease to zero" is the choice of `ε`
for the given `z`.) -/
theorem fderiv_I_nonpos
    (hext : ∀ z ∉ oval a, potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    (ha0 : 0 ≤ a) (ha : a < r₀) {z : ℂ} (hz : z ∈ oval a) (hzim : 0 < z.im) :
    fderiv ℝ (potentialW a) z Complex.I ≤ 0 := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_fderiv_I_neg_near_source ha0 ha (s := a) (Or.inl rfl)
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_fderiv_I_neg_near_source ha0 ha (s := -a) (Or.inr rfl)
  simp only [Complex.ofReal_neg] at h₂
  have hza : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => by
    rw [h, Complex.ofReal_im] at hzim
    exact lt_irrefl _ hzim)
  have hza' : 0 < ‖z - -(a : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => by
    rw [h, Complex.neg_im, Complex.ofReal_im, neg_zero] at hzim
    exact lt_irrefl _ hzim)
  set ε := min (min ε₁ ε₂) (min ‖z - a‖ ‖z - -(a : ℂ)‖) / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε < ε₁ := by
    have := min_le_left (min ε₁ ε₂) (min ‖z - a‖ ‖z - -(a : ℂ)‖)
    have := min_le_left ε₁ ε₂
    linarith
  have hε2 : ε < ε₂ := by
    have := min_le_left (min ε₁ ε₂) (min ‖z - a‖ ‖z - -(a : ℂ)‖)
    have := min_le_right ε₁ ε₂
    linarith
  have hεz1 : ε < ‖z - a‖ := by
    have := min_le_right (min ε₁ ε₂) (min ‖z - a‖ ‖z - -(a : ℂ)‖)
    have := min_le_left ‖z - a‖ ‖z - -(a : ℂ)‖
    linarith
  have hεz2 : ε < ‖z - -(a : ℂ)‖ := by
    have := min_le_right (min ε₁ ε₂) (min ‖z - a‖ ‖z - -(a : ℂ)‖)
    have := min_le_right ‖z - a‖ ‖z - -(a : ℂ)‖
    linarith
  set D := (oval a ∩ {w : ℂ | 0 < w.im}) \ (closedBall (a : ℂ) ε ∪ closedBall (-(a : ℂ)) ε) with hDdef
  have hDopen : IsOpen D := ((isOpen_oval ha0 ha).inter (isOpen_lt continuous_const Complex.continuous_im)).sdiff
    (isClosed_closedBall.union isClosed_closedBall)
  have hzD : z ∈ D := ⟨⟨hz, hzim⟩, by
    rintro (h | h)
    · rw [mem_closedBall_iff_norm] at h
      linarith
    · rw [mem_closedBall_iff_norm] at h
      linarith⟩
  -- the closure of `D` avoids the open disks about the sources
  have hfar : ∀ p ∈ closure D, ε ≤ ‖p - a‖ ∧ ε ≤ ‖p - -(a : ℂ)‖ := by
    intro p hp
    refine ⟨closure_minimal (s := D) (t := {w : ℂ | ε ≤ ‖w - a‖}) (fun w hw => ?_)
      (isClosed_le continuous_const (by fun_prop)) hp, closure_minimal (s := D) (t := {w : ℂ | ε ≤ ‖w - -(a : ℂ)‖})
      (fun w hw => ?_) (isClosed_le continuous_const (by fun_prop)) hp⟩
    · exact not_lt.1 fun h => hw.2 (Or.inl (mem_closedBall_iff_norm.2 h.le))
    · exact not_lt.1 fun h => hw.2 (Or.inr (mem_closedBall_iff_norm.2 h.le))
  have hclS : closure D ⊆ {w : ℂ | w ≠ (a : ℂ) ∧ w ≠ -(a : ℂ)} := fun p hp =>
    ⟨fun h => by
      have := (hfar p hp).1
      rw [h, sub_self, norm_zero] at this
      linarith,
    fun h => by
      have := (hfar p hp).2
      rw [h, sub_self, norm_zero] at this
      linarith⟩
  -- `V ≤ 0` on the boundary of `D`
  have hfrV : ∀ p ∈ frontier D, fderiv ℝ (potentialW a) p Complex.I ≤ 0 := by
    intro p hp
    rw [hDopen.frontier_eq] at hp
    obtain ⟨hpcl, hpD⟩ := hp
    have hpim : 0 ≤ p.im := closure_minimal (s := D) (t := {w : ℂ | 0 ≤ w.im})
      (fun w hw => show 0 ≤ w.im from le_of_lt hw.1.2) (isClosed_le continuous_const Complex.continuous_im) hpcl
    by_cases hpO : p ∈ oval a
    · rcases hpim.lt_or_eq with hpos | hzero
      · have hmem : p ∈ closedBall (a : ℂ) ε ∪ closedBall (-(a : ℂ)) ε := by
          by_contra hc
          exact hpD ⟨⟨hpO, hpos⟩, hc⟩
        rcases hmem with h | h
        · exact (h₁ p (lt_of_le_of_lt (mem_closedBall_iff_norm.1 h) hε1) hpos).le
        · exact (h₂ p (lt_of_le_of_lt (mem_closedBall_iff_norm.1 h) hε2) hpos).le
      · exact (fderiv_I_eq_zero_of_im_eq_zero ha0 ha hzero.symm (hclS hpcl)).le
    · exact (fderiv_I_eq_zero_of_notMem hext hpO).le
  -- the minimum principle on `ℝ²`
  set u : EucSpace 2 → EReal := fun x => ((-fderiv ℝ (potentialW a) (Continuum.Planar.planarEquiv.symm x) Complex.I : ℝ) : EReal)
    with hu
  have hcl : closure (Continuum.Planar.planarEquiv '' D) = Continuum.Planar.planarEquiv '' closure D := by
    simpa using (Continuum.Planar.planarEquiv.toHomeomorph.image_closure D).symm
  have hfr : frontier (Continuum.Planar.planarEquiv '' D) = Continuum.Planar.planarEquiv '' frontier D := by
    simpa using (Continuum.Planar.planarEquiv.toHomeomorph.image_frontier D).symm
  have hbdd : Bornology.IsBounded (Continuum.Planar.planarEquiv '' D) :=
    Continuum.Planar.planarEquiv.lipschitz.isBounded_image ((isBounded_oval a).subset fun w hw => hw.1.1)
  have hlsc : LowerSemicontinuousOn u (closure (Continuum.Planar.planarEquiv '' D)) := by
    rw [hcl]
    exact (continuousOn_neg_fderiv_I_symm ha0 ha hclS).lowerSemicontinuousOn
  obtain ⟨y, hy, hymin⟩ := minimumPrinciple_attained (d := 2) (u := u) (by norm_num) hbdd
    (Continuum.Planar.planarEquiv.toHomeomorph.isOpenMap D hDopen) (fun _ _ => EReal.coe_ne_bot _) hlsc
    (isSuperharmonicOn_neg_fderiv_I ha0 ha (D := D) sdiff_subset)
    ⟨Continuum.Planar.planarEquiv z, subset_closure (mem_image_of_mem _ hzD)⟩
  rw [hfr] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  have h0 : (0 : EReal) ≤ u (Continuum.Planar.planarEquiv p) := by
    simp only [hu, LinearIsometryEquiv.symm_apply_apply]
    exact EReal.coe_nonneg.2 (neg_nonneg.2 (hfrV p hp))
  have hz' := h0.trans (hymin (Continuum.Planar.planarEquiv z) (subset_closure (mem_image_of_mem _ hzD)))
  simp only [hu, LinearIsometryEquiv.symm_apply_apply] at hz'
  linarith [EReal.coe_nonneg.1 hz']

/-- Lines 289-291, "The strict inequality near each source and the strong minimum principle, Lemma `l.strongmin`, give
`V < 0` throughout `𝒪⁺`": if `V(z) = 0` at some `z ∈ 𝒪⁺`, then `-V ≥ 0` (`fderiv_I_nonpos`) attains its minimum `0`
over the connected open set `𝒪⁺` (`isPreconnected_oval_upper`) at `z`, so `-V ≡ 0` there by `l.strongmin` (`strongMin`,
on `ℝ²` through `Continuum.Planar.planarEquiv`); but `V < 0` at the points of `𝒪⁺` near the source `a`
(`exists_fderiv_I_neg_near_source`). -/
theorem fderiv_I_neg
    (hext : ∀ z ∉ oval a, potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    (ha0 : 0 ≤ a) (ha : a < r₀) {z : ℂ} (hz : z ∈ oval a) (hzim : 0 < z.im) :
    fderiv ℝ (potentialW a) z Complex.I < 0 := by
  refine lt_of_le_of_ne (fderiv_I_nonpos hext ha0 ha hz hzim) fun h0 => ?_
  -- a point `q` of `𝒪⁺` near the source `a` with `V(q) < 0`
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_fderiv_I_neg_near_source ha0 ha (s := a) (Or.inl rfl)
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (isOpen_oval ha0 ha) _ (ofReal_mem_oval ha0).1
  set t := min r ε₁ / 2 with ht
  have ht0 : 0 < t := by positivity
  set q : ℂ := (a : ℂ) + (t : ℂ) * Complex.I with hq
  have hqa : ‖q - a‖ = t := by
    rw [hq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht0]
  have htr : t < r := by
    have := min_le_left r ε₁
    linarith
  have htε : t < ε₁ := by
    have := min_le_right r ε₁
    linarith
  have hqO : q ∈ oval a := hrO (by rw [mem_ball, dist_eq_norm, hqa]; exact htr)
  have hqim : 0 < q.im := by simp [hq, ht0]
  have hVq := h₁ q (by rw [hqa]; exact htε) hqim
  -- the strong minimum principle on `e(𝒪⁺)`
  set Ω := oval a ∩ {w : ℂ | 0 < w.im} with hΩ
  have hΩopen : IsOpen (Continuum.Planar.planarEquiv '' Ω) := Continuum.Planar.planarEquiv.toHomeomorph.isOpenMap Ω
    ((isOpen_oval ha0 ha).inter (isOpen_lt continuous_const Complex.continuous_im))
  have hΩconn : IsPreconnected (Continuum.Planar.planarEquiv '' Ω) :=
    (isPreconnected_oval_upper ha0 ha).image _ Continuum.Planar.planarEquiv.continuous.continuousOn
  have hΩS : Ω ⊆ {w : ℂ | w ≠ (a : ℂ) ∧ w ≠ -(a : ℂ)} := fun w hw =>
    ⟨fun h => by
      have := hw.2
      rw [h, mem_setOf_eq, Complex.ofReal_im] at this
      exact lt_irrefl _ this,
    fun h => by
      have := hw.2
      rw [h, mem_setOf_eq, Complex.neg_im, Complex.ofReal_im, neg_zero] at this
      exact lt_irrefl _ this⟩
  have hconst := strongMin (d := 2) hΩopen hΩconn (isSuperharmonicOn_neg_fderiv_I ha0 ha (D := Ω) subset_rfl)
    (continuousOn_neg_fderiv_I_symm ha0 ha hΩS).lowerSemicontinuousOn (mem_image_of_mem _ ⟨hz, hzim⟩)
    (fun y hy => by
      obtain ⟨w, hw, rfl⟩ := hy
      simp only [LinearIsometryEquiv.symm_apply_apply, h0, neg_zero]
      exact EReal.coe_nonneg.2 (neg_nonneg.2 (fderiv_I_nonpos hext ha0 ha hw.1 hw.2)))
    (Continuum.Planar.planarEquiv q) (mem_image_of_mem _ ⟨hqO, hqim⟩)
  simp only [LinearIsometryEquiv.symm_apply_apply, h0, neg_zero] at hconst
  have h2 : -fderiv ℝ (potentialW a) q Complex.I = 0 := by exact_mod_cast hconst
  linarith

/-! ### Integrating down from the boundary (lines 292-301) -/

/-- Lines 292-300: for `z = (x, y) ∈ 𝒪_a` with `y ≥ 0` away from the sources, `w_a(z) > 0`. "Follow the upward vertical
segment to its first boundary point `(x, t₁)`": `t₁` is the least `t ≥ y` with `x + it ∉ 𝒪_a` (it exists since `𝒪_a` is
open and bounded); "Since `w_a(x, t₁) = 0`" (Step 2, `hext`), `w_a(x, y) = -∫_y^{t₁} V(x, t) dt > 0` (by the
fundamental theorem of calculus, `w_a` being `C¹` along the segment, which avoids the sources, and `V < 0` on `𝒪⁺`,
`fderiv_I_neg`).
For `y = 0` this is lines 299-300, "Integrating in the same way shows that `w_a > 0` on `𝒪_a ∩ ℝ` away from the
sources". -/
theorem potentialW_pos_of_im_nonneg
    (hext : ∀ z ∉ oval a, potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    (ha0 : 0 ≤ a) (ha : a < r₀) {z : ℂ} (hz : z ∈ oval a) (hzim : 0 ≤ z.im)
    (hzs : z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)) : 0 < potentialW a z := by
  set γ : ℝ → ℂ := fun t => (z.re : ℂ) + t • Complex.I with hγdef
  have hγim : ∀ t, (γ t).im = t := fun t => by simp [hγdef]
  have hγy : γ z.im = z := by
    apply Complex.ext <;> simp [hγdef]
  have hγc : Continuous γ := by fun_prop
  -- the first boundary point `t₁`
  set S := {t : ℝ | z.im ≤ t ∧ γ t ∉ oval a} with hSdef
  have hSclosed : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter ((isOpen_oval ha0 ha).isClosed_compl.preimage hγc)
  have hSne : S.Nonempty := by
    obtain ⟨R, hR⟩ := (isBounded_oval a).subset_closedBall 0
    refine ⟨max z.im (R + 1), le_max_left _ _, fun h => ?_⟩
    have h1 := hR h
    rw [mem_closedBall, dist_zero_right] at h1
    have h2 := Complex.abs_im_le_norm (γ (max z.im (R + 1)))
    rw [hγim] at h2
    have h3 := le_max_right z.im (R + 1)
    have h4 := le_abs_self (max z.im (R + 1))
    linarith
  have hSbdd : BddBelow S := ⟨z.im, fun t ht => ht.1⟩
  set t₁ := sInf S with ht₁def
  have ht₁S : t₁ ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hyt₁ : z.im < t₁ := lt_of_le_of_ne ht₁S.1 fun h => ht₁S.2 (by rw [← h, hγy]; exact hz)
  have hin : ∀ t, z.im ≤ t → t < t₁ → γ t ∈ oval a := fun t ht1 ht2 => by
    by_contra h
    exact absurd (csInf_le hSbdd ⟨ht1, h⟩) (not_le.2 ht2)
  -- the segment avoids the sources
  have hγs : ∀ t ∈ uIcc z.im t₁, γ t ≠ (a : ℂ) ∧ γ t ≠ -(a : ℂ) := by
    intro t ht
    rw [uIcc_of_le hyt₁.le] at ht
    rcases ht.1.lt_or_eq with h | h
    · have him : 0 < (γ t).im := by rw [hγim]; linarith
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · rw [h', Complex.ofReal_im] at him
        exact lt_irrefl _ him
      · rw [h', Complex.neg_im, Complex.ofReal_im, neg_zero] at him
        exact lt_irrefl _ him
    · rw [← h, hγy]
      exact hzs
  -- the fundamental theorem of calculus along the segment
  have hderiv : ∀ t ∈ uIcc z.im t₁,
      HasDerivAt (fun t => potentialW a (γ t)) (fderiv ℝ (potentialW a) (γ t) Complex.I) t := by
    intro t ht
    have hγd : HasDerivAt γ Complex.I t := by
      have h1 := ((hasDerivAt_id t).smul_const Complex.I).const_add (z.re : ℂ)
      rw [one_smul] at h1
      exact h1
    exact (differentiableAt_potentialW ha0 ha (hγs t ht)).hasFDerivAt.comp_hasDerivAt t hγd
  have hint : IntervalIntegrable (fun t => fderiv ℝ (potentialW a) (γ t) Complex.I) volume z.im t₁ :=
    ((continuousOn_fderiv_I ha0 ha).comp hγc.continuousOn fun t ht => hγs t ht).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hpos : 0 < ∫ t in z.im..t₁, -fderiv ℝ (potentialW a) (γ t) Complex.I :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint.neg
      (fun t ht => neg_pos.2 (fderiv_I_neg hext ha0 ha (hin t ht.1.le ht.2) (by rw [hγim]; linarith [ht.1])))
      hyt₁
  rw [intervalIntegral.integral_neg, hFTC, (hext _ ht₁S.2).1, hγy] at hpos
  linarith

/-- Lines 292-301: `w_a > 0` on `𝒪_a` away from the sources; "By reflection, `w_a > 0` in the lower half of the oval"
(`potentialW_conj`, `conj_mem_oval_iff`). -/
theorem potentialW_pos
    (hext : ∀ z ∉ oval a, potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    (ha0 : 0 ≤ a) (ha : a < r₀) {z : ℂ} (hz : z ∈ oval a) (hza : z ≠ (a : ℂ)) (hza' : z ≠ -(a : ℂ)) :
    0 < potentialW a z := by
  rcases le_or_gt 0 z.im with h | h
  · exact potentialW_pos_of_im_nonneg hext ha0 ha hz h ⟨hza, hza'⟩
  · rw [← potentialW_conj ha]
    refine potentialW_pos_of_im_nonneg hext ha0 ha ((conj_mem_oval_iff ha).2 hz) (by simp; linarith)
      ⟨fun h' => hza ?_, fun h' => hza' ?_⟩
    · simpa using congrArg conj h'
    · simpa using congrArg conj h'

/-- `t.ms-oval` (65beea4 line 157, statement lines 157-167) for `0 ≤ a < r₀`, Step 3 of the proof (lines 267-303),
from Step 2 (lines 232-265) taken as the hypothesis `hext` (`w_a` and `∇w_a` vanish on `ℂ ∖ 𝒪_a`): the sources lie in
the oval (lines 233-234, `ofReal_mem_oval`); away from the sources `w_a ≥ 0`, and `w_a > 0` exactly on `𝒪_a`
(`potentialW_pos` inside, `hext` outside); and the boundary of `𝒪_a` is the quartic `eq:ms-quartic` (lines 161-166 and
301-303, `frontier_oval`). -/
theorem t_ms_oval_of_lt
    (hext : ∀ z ∉ oval a, potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    (ha0 : 0 ≤ a) (ha : a < r₀) :
    ((a : ℂ) ∈ oval a ∧ -(a : ℂ) ∈ oval a) ∧
    (∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a)) ∧
    frontier (oval a) = {z : ℂ | z ≠ 0 ∧
      (z.re ^ 2 + z.im ^ 2) ^ 2 - 2 * r₀ ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * a ^ 2 * (z.re ^ 2 - z.im ^ 2) = 0} := by
  refine ⟨ofReal_mem_oval ha0, fun z h1 h2 => ?_, frontier_oval ha0 ha⟩
  by_cases hz : z ∈ oval a
  · have := potentialW_pos hext ha0 ha hz h1 h2
    exact ⟨this.le, fun _ => hz, fun _ => this⟩
  · rw [(hext z hz).1]
    exact ⟨le_rfl, fun h => absurd h (lt_irrefl _), fun h => absurd h hz⟩

end LaplacianGrowth.MultipleSources.OvalPositivity
