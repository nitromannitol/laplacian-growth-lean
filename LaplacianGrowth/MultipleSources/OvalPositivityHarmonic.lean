import LaplacianGrowth.MultipleSources.OvalQuartic
import LaplacianGrowth.MultipleSources.OvalDisks
import LaplacianGrowth.MultipleSources.PotentialC1
import LaplacianGrowth.Continuum.GreenInverse
import LaplacianGrowth.Continuum.DistributionalSuper
import LaplacianGrowth.Continuum.MinimumPrinciple
import LaplacianGrowth.Continuum.Planar

/-!
# Reflection symmetry, the distributional Laplacian, harmonicity of V

Moved unchanged from `LaplacianGrowth.MultipleSources.OvalPositivity`, which imports this file. Sections: Reflection
symmetry (lines 277-278, 300-301); The distributional Laplacian (lines 270-271); `w_a - |z|²/4` and `V = ∂_y w_a` are
harmonic in the oval away from the sources (lines 270-276); `V = 0` on the boundary of `𝒪⁺` except at the sources (lines
276-278).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate

namespace LaplacianGrowth.MultipleSources.OvalPositivity

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.MultipleSources

variable {a : ℝ}

/-! ### Reflection symmetry (lines 277-278, 300-301) -/

/-- FILL: `𝒢(z̄) = 𝒢(z)` (`𝒢` depends on `|z|` only). -/
theorem cGreen_conj (z : ℂ) : cGreen (conj z) = cGreen z := by
  rw [cGreen_apply, cGreen_apply, Complex.norm_conj]

/-- FILL: `𝒢(z̄ - c) = 𝒢(z - c)` for real `c`. -/
theorem cGreen_conj_sub_ofReal (z : ℂ) (c : ℝ) : cGreen (conj z - c) = cGreen (z - c) := by
  rw [show conj z - (c : ℂ) = conj (z - c) by simp, cGreen_conj]

/-- FILL (lines 277-278, "by reflection symmetry"): `𝒢1_{𝒪_a}(z̄) = 𝒢1_{𝒪_a}(z)`, by the change of variables `w ↦ w̄`
(a linear isometry, which preserves Lebesgue measure) and the symmetry of `𝒪_a` (`conj_mem_oval_iff`). -/
theorem cPotential_oval_conj (ha : a < r₀) (z : ℂ) :
    cPotential ((oval a).indicator fun _ => (1 : ℝ)) (conj z) =
      cPotential ((oval a).indicator fun _ => (1 : ℝ)) z := by
  rw [cPotential_apply, cPotential_apply]
  have hmp : MeasurePreserving (Complex.conjLIE : ℂ → ℂ) volume volume := Complex.conjLIE.measurePreserving
  rw [← hmp.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [Complex.conjLIE_apply]
  rw [show conj z - conj w = conj (z - w) by simp, cGreen_conj]
  congr 1
  by_cases hw : w ∈ oval a
  · rw [indicator_of_mem hw, indicator_of_mem ((conj_mem_oval_iff ha).2 hw)]
  · rw [indicator_of_notMem hw, indicator_of_notMem (fun h => hw ((conj_mem_oval_iff ha).1 h))]

/-- Lines 277-278 and 300-301, "reflection symmetry": `w_a(z̄) = w_a(z)` (FILL: termwise, `cGreen_conj_sub_ofReal` and
`cPotential_oval_conj`). An identity of the two real functions at every `z`. -/
theorem potentialW_conj (ha : a < r₀) (z : ℂ) : potentialW a (conj z) = potentialW a z := by
  have h2 : ∀ u : ℂ, u + (a : ℂ) = u - ((-a : ℝ) : ℂ) := fun u => by push_cast; ring
  simp only [potentialW]
  rw [h2, h2 z, cGreen_conj_sub_ofReal, cGreen_conj_sub_ofReal, cPotential_oval_conj ha]

/-- FILL (lines 277-278): for `f` even in `y` (`f(z̄) = f(z)`) and differentiable at `z`, `∂_y f(z̄) = -∂_y f(z)`. -/
theorem fderiv_conj_apply_I {f : ℂ → ℝ} (hf : ∀ z, f (conj z) = f z) {z : ℂ} (hd : DifferentiableAt ℝ f z) :
    fderiv ℝ f (conj z) Complex.I = -fderiv ℝ f z Complex.I := by
  have hg : HasFDerivAt f (fderiv ℝ f z) (Complex.conjCLE (conj z)) := by
    rw [Complex.conjCLE_apply, Complex.conj_conj]
    exact hd.hasFDerivAt
  have h1 := hg.comp (conj z) Complex.conjCLE.hasFDerivAt
  have h2 : f ∘ Complex.conjCLE = f := funext fun w => by simp [hf]
  rw [h2] at h1
  rw [h1.fderiv]
  simp

/-- FILL (lines 277-278, "`V = 0` ... on the real axis by reflection symmetry"): `∂_y f = 0` on the real axis for `f`
even in `y` and differentiable there. -/
theorem fderiv_apply_I_eq_zero_of_im_eq_zero {f : ℂ → ℝ} (hf : ∀ z, f (conj z) = f z) {z : ℂ} (hz : z.im = 0)
    (hd : DifferentiableAt ℝ f z) : fderiv ℝ f z Complex.I = 0 := by
  have h := fderiv_conj_apply_I hf hd
  rw [Complex.conj_eq_iff_im.2 hz] at h
  linarith

/-! ### The distributional Laplacian (lines 270-271) -/

section Distributional

variable {ψ : EucSpace 2 → ℝ}

/-- `𝒢(z - c)` read on `ℝ²`: `𝒢(e⁻¹x - c) = 𝒢(e c - x)` in the library's `contGreen 2`. -/
theorem cGreen_symm_sub (x : EucSpace 2) (c : ℂ) :
    cGreen (Continuum.Planar.planarEquiv.symm x - c) = contGreen 2 (Continuum.Planar.planarEquiv c - x) := by
  rw [cGreen, map_sub, LinearIsometryEquiv.apply_symm_apply, Continuum.DiscontinuousExample.contGreen_sub_comm]

/-- Line 270, `c.otherorder` (`GreenInverse.contPotential_euclLaplacian`) read on `ℂ`: `∫ 𝒢(z - c) Δψ(z) dz = 𝒢(Δψ)(c)
= -ψ(c)`. -/
theorem integral_cGreen_sub_mul_euclLaplacian (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (c : ℂ) :
    ∫ x, cGreen (Continuum.Planar.planarEquiv.symm x - c) * euclLaplacian 2 ψ x = -ψ (Continuum.Planar.planarEquiv c) := by
  simp_rw [cGreen_symm_sub]
  rw [← contPotential_apply]
  exact GreenInverse.contPotential_euclLaplacian le_rfl hψ hψc _

/-- The integral of `integral_cGreen_sub_mul_euclLaplacian` exists (`𝒢` is locally integrable,
`GreenIntegrable.integrable_mul_contGreen_sub_of_hasCompactSupport`). -/
theorem integrable_cGreen_sub_mul_euclLaplacian (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (c : ℂ) :
    Integrable fun x => cGreen (Continuum.Planar.planarEquiv.symm x - c) * euclLaplacian 2 ψ x := by
  obtain ⟨hφ, hφc⟩ := GreenInverse.continuous_euclLaplacian_and_hasCompactSupport hψ hψc
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ
  refine (GreenIntegrable.integrable_mul_contGreen_sub_of_hasCompactSupport (d := 2) le_rfl hφ.measurable
    (fun y => (Real.norm_eq_abs _).symm.trans_le (hM y)) hφc (Continuum.Planar.planarEquiv c)).congr (ae_of_all _ fun x => ?_)
  simp only
  rw [cGreen_symm_sub, mul_comm]

/-- `1_{𝒪_a}` read on `ℝ²`. -/
theorem indicator_oval_symm_bounds (ha0 : 0 ≤ a) (ha : a < r₀) :
    Measurable (fun y : EucSpace 2 => (oval a).indicator (fun _ => (1 : ℝ)) (Continuum.Planar.planarEquiv.symm y)) ∧
      (∀ y : EucSpace 2, |(oval a).indicator (fun _ => (1 : ℝ)) (Continuum.Planar.planarEquiv.symm y)| ≤ 1) ∧
      HasCompactSupport (fun y : EucSpace 2 => (oval a).indicator (fun _ => (1 : ℝ)) (Continuum.Planar.planarEquiv.symm y)) := by
  refine ⟨(measurable_const.indicator (measurableSet_oval ha0 ha)).comp Continuum.Planar.planarEquiv.symm.continuous.measurable,
    fun y => ?_, ?_⟩
  · by_cases h : Continuum.Planar.planarEquiv.symm y ∈ oval a
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  · have hb : Bornology.IsBounded (Continuum.Planar.planarEquiv '' oval a) := Continuum.Planar.planarEquiv.lipschitz.isBounded_image (isBounded_oval a)
    refine (hb.subset fun y hy => ?_).isCompact_closure
    have hy' : Continuum.Planar.planarEquiv.symm y ∈ oval a := by
      by_contra h
      exact hy (by simp [indicator_of_notMem h])
    exact ⟨Continuum.Planar.planarEquiv.symm y, hy', by simp⟩

/-- Line 270, `c.otherorder.dist` (`GreenInverse.integral_contPotential_mul_euclLaplacian`) read on `ℂ`: for `ψ` with
compact support in `𝒪_a`, `∫ 𝒢1_{𝒪_a} Δψ = -∫ 1_{𝒪_a} ψ = -∫ ψ`. -/
theorem integral_cPotential_oval_mul_euclLaplacian (ha0 : 0 ≤ a) (ha : a < r₀) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ Continuum.Planar.planarEquiv '' oval a) :
    ∫ x, cPotential ((oval a).indicator fun _ => (1 : ℝ)) (Continuum.Planar.planarEquiv.symm x) * euclLaplacian 2 ψ x =
      -∫ x, ψ x := by
  obtain ⟨hm, hM, hc⟩ := indicator_oval_symm_bounds ha0 ha
  simp_rw [cPotential, LinearIsometryEquiv.apply_symm_apply]
  rw [GreenInverse.integral_contPotential_mul_euclLaplacian le_rfl hm hM hc hψ hψc]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport ψ
  · obtain ⟨z, hz, rfl⟩ := hψO hx
    simp [indicator_of_mem hz]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The integral of `integral_cPotential_oval_mul_euclLaplacian` exists (`𝒢1_{𝒪_a}` is continuous,
`l.potential-regularity` (a), `PotentialRegularity.continuous_contPotential`). -/
theorem integrable_cPotential_oval_mul_euclLaplacian (ha0 : 0 ≤ a) (ha : a < r₀) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) :
    Integrable fun x => cPotential ((oval a).indicator fun _ => (1 : ℝ)) (Continuum.Planar.planarEquiv.symm x) * euclLaplacian 2 ψ x := by
  obtain ⟨hm, hM, hc⟩ := indicator_oval_symm_bounds ha0 ha
  obtain ⟨hφ, hφc⟩ := GreenInverse.continuous_euclLaplacian_and_hasCompactSupport hψ hψc
  simp_rw [cPotential, LinearIsometryEquiv.apply_symm_apply]
  exact ((PotentialRegularity.continuous_contPotential le_rfl hm hM hc).mul hφ).integrable_of_hasCompactSupport
    hφc.mul_left

/-- FILL (line 272, `Δ|z - c|²/4 = 1` in the sense of distributions): `∫ (|z - c|²/4) Δψ = ∫ ψ`, integrating by parts
twice (`DistributionalSuper.integral_mul_laplacian_eq`) with `Δ(-|x - c|²/4) = -1`
(`GreenInverse.euclLaplacian_quadratic`). -/
theorem integral_norm_sub_sq_mul_euclLaplacian (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (c : ℂ) :
    ∫ x, ‖Continuum.Planar.planarEquiv.symm x - c‖ ^ 2 / 4 * euclLaplacian 2 ψ x = ∫ x, ψ x := by
  have hQ : ∀ x : EucSpace 2, ‖Continuum.Planar.planarEquiv.symm x - c‖ ^ 2 / 4 =
      -((0 : ℝ) - ‖x - Continuum.Planar.planarEquiv c‖ ^ 2 / (2 * ((2 : ℕ) : ℝ))) := fun x => by
    rw [← Continuum.Planar.planarEquiv.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
    push_cast
    ring
  have h2 := DistributionalSuper.integral_mul_laplacian_eq isOpen_univ
    (GreenInverse.contDiff_quadratic (d := 2) 0 (Continuum.Planar.planarEquiv c)).contDiffOn hψ hψc (subset_univ _)
  simp_rw [hQ, neg_mul, integral_neg, h2, GreenInverse.euclLaplacian_quadratic (d := 2) (by norm_num)]
  rw [show (fun x => ψ x * -1) = fun x => -ψ x from funext fun x => by ring, integral_neg, neg_neg]

/-- The integral of `integral_norm_sub_sq_mul_euclLaplacian` exists (a continuous integrand with compact support). -/
theorem integrable_norm_sub_sq_mul_euclLaplacian (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (c : ℂ) :
    Integrable fun x => ‖Continuum.Planar.planarEquiv.symm x - c‖ ^ 2 / 4 * euclLaplacian 2 ψ x := by
  obtain ⟨hφ, hφc⟩ := GreenInverse.continuous_euclLaplacian_and_hasCompactSupport hψ hψc
  exact (((Continuum.Planar.planarEquiv.symm.continuous.sub continuous_const).norm.pow 2).div_const 4 |>.mul hφ)
    |>.integrable_of_hasCompactSupport hφc.mul_left

/-- Lines 270-271, "By Corollaries `c.otherorder` and `c.otherorder.dist`, `Δw_a = 1` inside the oval", in the sense of
distributions and with a source term subtracted: for `ψ` of class `C^∞` with compact support in `𝒪_a`, `m ∈ ℝ` and
`s, c ∈ ℂ`, `∫ (w_a - m 𝒢(· - s) - |· - c|²/4) Δψ = -ψ(a) - ψ(-a) + m ψ(s)`: the two sources contribute `-ψ(±a)`
(`c.otherorder`), `-𝒢1_{𝒪_a}` contributes `∫ ψ` (`c.otherorder.dist`), and `|· - c|²/4` contributes `∫ ψ`. -/
theorem integral_mul_euclLaplacian_eq (ha0 : 0 ≤ a) (ha : a < r₀) (m : ℝ) (s c : ℂ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψO : tsupport ψ ⊆ Continuum.Planar.planarEquiv '' oval a) :
    ∫ x, (potentialW a (Continuum.Planar.planarEquiv.symm x) - m * cGreen (Continuum.Planar.planarEquiv.symm x - s) -
        ‖Continuum.Planar.planarEquiv.symm x - c‖ ^ 2 / 4) * euclLaplacian 2 ψ x =
      -ψ (Continuum.Planar.planarEquiv a) - ψ (Continuum.Planar.planarEquiv (-a)) + m * ψ (Continuum.Planar.planarEquiv s) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (DistributionalSuper.natCast_le_top 2)
  have i1 := integrable_cGreen_sub_mul_euclLaplacian hψ2 hψc (a : ℂ)
  have i2 := integrable_cGreen_sub_mul_euclLaplacian hψ2 hψc (-(a : ℂ))
  have i3 := integrable_cPotential_oval_mul_euclLaplacian ha0 ha hψ2 hψc
  have i4 := (integrable_cGreen_sub_mul_euclLaplacian hψ2 hψc s).const_mul m
  have i5 := integrable_norm_sub_sq_mul_euclLaplacian hψ2 hψc c
  have hexp : ∀ x, (potentialW a (Continuum.Planar.planarEquiv.symm x) - m * cGreen (Continuum.Planar.planarEquiv.symm x - s) -
      ‖Continuum.Planar.planarEquiv.symm x - c‖ ^ 2 / 4) * euclLaplacian 2 ψ x =
      cGreen (Continuum.Planar.planarEquiv.symm x - a) * euclLaplacian 2 ψ x +
        cGreen (Continuum.Planar.planarEquiv.symm x - -(a : ℂ)) * euclLaplacian 2 ψ x -
        cPotential ((oval a).indicator fun _ => (1 : ℝ)) (Continuum.Planar.planarEquiv.symm x) * euclLaplacian 2 ψ x -
        m * (cGreen (Continuum.Planar.planarEquiv.symm x - s) * euclLaplacian 2 ψ x) -
        ‖Continuum.Planar.planarEquiv.symm x - c‖ ^ 2 / 4 * euclLaplacian 2 ψ x := fun x => by
    simp only [potentialW, sub_neg_eq_add]
    ring
  simp_rw [hexp]
  rw [integral_sub, integral_sub, integral_sub, integral_add, integral_const_mul,
    integral_cGreen_sub_mul_euclLaplacian hψ2 hψc, integral_cGreen_sub_mul_euclLaplacian hψ2 hψc,
    integral_cGreen_sub_mul_euclLaplacian hψ2 hψc, integral_cPotential_oval_mul_euclLaplacian ha0 ha hψ2 hψc hψO,
    integral_norm_sub_sq_mul_euclLaplacian hψ hψc, map_neg]
  all_goals first | exact i1 | exact i2 | exact i3 | exact i4 | exact i5 | exact i1.add i2 |
    exact (i1.add i2).sub i3 | exact ((i1.add i2).sub i3).sub i4 | ring

/-- The two names of the isometry `ℂ ≃ ℝ²` agree (both are `Complex.orthonormalBasisOneI.repr`). -/
theorem planarEquiv_eq : Planar.planarEquiv = Continuum.Planar.planarEquiv := rfl

/-- Lines 271-274, "`w_a - |z|²/4` is harmonic there by Theorem `t.distributionalsuper`", in the general form used at
the sources too: on an open `U ⊂ 𝒪_a` where `u = w_a - m 𝒢(· - s) - |· - c|²/4` is continuous and the source terms
`-ψ(a) - ψ(-a) + m ψ(s)` of `integral_mul_euclLaplacian_eq` vanish for every `ψ` supported in `U`, `∫ u Δψ = 0`, so
`u` and `-u` are superharmonic (`t.distributionalsuper`) and `u` is harmonic (`IsSuperharmonicAt.isMVHarmonicAt`); read
on `ℝ²` through `Continuum.Planar.planarEquiv` (`Planar.isMVHarmonicOn_planarEquiv_image_iff`). -/
theorem isMVHarmonicOn_of_integral (ha0 : 0 ≤ a) (ha : a < r₀) (m : ℝ) (s c : ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hUO : U ⊆ oval a) (hcont : ContinuousOn (fun z => potentialW a z - m * cGreen (z - s) - ‖z - c‖ ^ 2 / 4) U)
    (hsrc : ∀ ψ : EucSpace 2 → ℝ, tsupport ψ ⊆ Continuum.Planar.planarEquiv '' U →
      -ψ (Continuum.Planar.planarEquiv a) - ψ (Continuum.Planar.planarEquiv (-a)) + m * ψ (Continuum.Planar.planarEquiv s) = 0) :
    IsMVHarmonicOn U (fun z => potentialW a z - m * cGreen (z - s) - ‖z - c‖ ^ 2 / 4) := by
  set u : ℂ → ℝ := fun z => potentialW a z - m * cGreen (z - s) - ‖z - c‖ ^ 2 / 4 with hu
  have hU' : IsOpen (Continuum.Planar.planarEquiv '' U) := Continuum.Planar.planarEquiv.toHomeomorph.isOpenMap U hU
  have hcont' : ContinuousOn (u ∘ Continuum.Planar.planarEquiv.symm) (Continuum.Planar.planarEquiv '' U) := by
    refine hcont.comp Continuum.Planar.planarEquiv.symm.continuous.continuousOn ?_
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz
  have hint : ∀ ψ : EucSpace 2 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Continuum.Planar.planarEquiv '' U → ∫ x, (u ∘ Continuum.Planar.planarEquiv.symm) x * euclLaplacian 2 ψ x = 0 := by
    intro ψ hψ hψc hψU
    rw [← hsrc ψ hψU]
    exact integral_mul_euclLaplacian_eq ha0 ha m s c hψ hψc (hψU.trans (image_mono hUO))
  have hsup1 := (DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos (d := 2) (by norm_num) hU'
    hcont').2 fun ψ hψ hψc hψU _ => (hint ψ hψ hψc hψU).le
  have hsup2 := (DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos (d := 2) (by norm_num) hU'
    hcont'.neg).2 fun ψ hψ hψc hψU _ => by
      calc ∫ x, -(u ∘ Continuum.Planar.planarEquiv.symm) x * euclLaplacian 2 ψ x
          = -∫ x, (u ∘ Continuum.Planar.planarEquiv.symm) x * euclLaplacian 2 ψ x := by
            rw [← integral_neg]
            simp only [neg_mul]
        _ ≤ 0 := by rw [hint ψ hψ hψc hψU, neg_zero]
  have hharm : IsMVHarmonicOn (Continuum.Planar.planarEquiv '' U) (u ∘ Continuum.Planar.planarEquiv.symm) := fun x hx =>
    IsSuperharmonicAt.isMVHarmonicAt (hsup1.2 x hx) (hsup2.2 x hx)
  rw [← planarEquiv_eq] at hharm
  exact Planar.isMVHarmonicOn_planarEquiv_image_iff.1 hharm

end Distributional

/-! ### `w_a - |z|²/4` and `V = ∂_y w_a` are harmonic in the oval away from the sources (lines 270-276) -/

/-- Line 185 and `l.ms-potential-c1` (`PotentialC1.contDiff_cPotential`): `𝒢1_{𝒪_a}` is `C¹`. -/
theorem contDiff_cPotential_oval (ha0 : 0 ≤ a) (ha : a < r₀) :
    ContDiff ℝ 1 (cPotential ((oval a).indicator fun _ => (1 : ℝ))) := by
  refine PotentialC1.contDiff_cPotential (measurable_const.indicator (measurableSet_oval ha0 ha)) (M := 1)
    (fun y => ?_) ((isBounded_oval a).subset support_indicator_subset)
  by_cases h : y ∈ oval a
  · simp [indicator_of_mem h]
  · simp [indicator_of_notMem h]

/-- Line 185: `w_a` is `C¹` away from the two sources (`OvalDisks.contDiffOn_potentialW` with
`contDiff_cPotential_oval`). -/
theorem contDiffOn_potentialW_of_lt (ha0 : 0 ≤ a) (ha : a < r₀) :
    ContDiffOn ℝ 1 (potentialW a) {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)} :=
  OvalDisks.contDiffOn_potentialW (contDiff_cPotential_oval ha0 ha)

/-- The complement of the two sources is open. -/
theorem isOpen_ne_sources (a : ℝ) : IsOpen {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)} :=
  isOpen_ne.inter isOpen_ne

/-- `w_a` is differentiable away from the sources. -/
theorem differentiableAt_potentialW (ha0 : 0 ≤ a) (ha : a < r₀) {z : ℂ} (hz : z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)) :
    DifferentiableAt ℝ (potentialW a) z :=
  ((contDiffOn_potentialW_of_lt ha0 ha).differentiableOn one_ne_zero z hz).differentiableAt
    ((isOpen_ne_sources a).mem_nhds hz)

/-- `V = ∂_y w_a` is continuous away from the sources (`w_a` is `C¹` there). -/
theorem continuousOn_fderiv_I (ha0 : 0 ≤ a) (ha : a < r₀) :
    ContinuousOn (fun z => fderiv ℝ (potentialW a) z Complex.I) {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)} :=
  ((contDiffOn_potentialW_of_lt ha0 ha).continuousOn_fderiv_of_isOpen (isOpen_ne_sources a) le_rfl).clm_apply
    continuousOn_const

/-- If `ψ` is supported in `planarEquiv '' U` and `p ∉ U`, then `ψ(p) = 0`. -/
theorem apply_eq_zero_of_notMem {ψ : EucSpace 2 → ℝ} {U : Set ℂ} (hψU : tsupport ψ ⊆ Continuum.Planar.planarEquiv '' U) {p : ℂ}
    (hp : p ∉ U) : ψ (Continuum.Planar.planarEquiv p) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => by
    obtain ⟨z, hz, hzp⟩ := hψU h
    exact hp (Continuum.Planar.planarEquiv.injective hzp ▸ hz)

/-- Lines 271-274: `w_a - |z|²/4` is harmonic in `𝒪_a` away from the sources (`isMVHarmonicOn_of_integral` with
`m = 0`: for `ψ` supported away from the sources, `ψ(±a) = 0`). -/
theorem isMVHarmonicOn_potentialW_sub (ha0 : 0 ≤ a) (ha : a < r₀) :
    IsMVHarmonicOn (oval a ∩ {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)}) (fun z => potentialW a z - ‖z‖ ^ 2 / 4) := by
  have hU : IsOpen (oval a ∩ {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)}) :=
    (isOpen_oval ha0 ha).inter (isOpen_ne_sources a)
  have h := isMVHarmonicOn_of_integral ha0 ha 0 0 0 hU inter_subset_left ?_ ?_
  · simpa using h
  · refine ContinuousOn.congr (f := fun z => potentialW a z - ‖z‖ ^ 2 / 4)
      (((contDiffOn_potentialW_of_lt ha0 ha).continuousOn.mono inter_subset_right).sub (by fun_prop))
      fun z _ => by simp
  · intro ψ hψU
    rw [apply_eq_zero_of_notMem hψU fun h => h.2.1 rfl, apply_eq_zero_of_notMem hψU fun h => h.2.2 rfl]
    ring

/-- FILL: `⟨w, i⟩ = Im w` in `ℂ = ℝ²`. -/
theorem inner_I_right (w : ℂ) : inner ℝ w Complex.I = w.im := by
  rw [Complex.inner]
  simp

/-- FILL: the derivative of `|w - c|²/4` is `½ ⟨z - c, ·⟩`. -/
theorem hasFDerivAt_norm_sub_sq_div_four (c z : ℂ) :
    HasFDerivAt (fun w : ℂ => ‖w - c‖ ^ 2 / 4) ((1 / 2 : ℝ) • innerSL ℝ (z - c)) z := by
  have h := (((hasFDerivAt_id z).sub_const c).norm_sq).const_mul (1 / 4 : ℝ)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  · ext v
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, id]
    push_cast
    ring
  · show ‖w - c‖ ^ 2 / 4 = 1 / 4 * ‖w - c‖ ^ 2
    ring

/-- Lines 274-276, "Then `V` is harmonic on `𝒪⁺`" (FILL): with `h = w_a - |z|²/4` harmonic away from the sources
(`isMVHarmonicOn_potentialW_sub`), `g = ∂_x h - i∂_y h` is holomorphic there (`ss.planar-harmonic`, CPT lines 397-401,
`Planar.differentiableOn_partialXSubIPartialY`) and `V = ∂_y h + ∂_y |z|²/4 = -Im g + Im(z/2) = Im(z/2 - g)`, the
imaginary part of a holomorphic function, harmonic by `Planar.isMVHarmonicOn_im`. -/
theorem isMVHarmonicOn_fderiv_I (ha0 : 0 ≤ a) (ha : a < r₀) :
    IsMVHarmonicOn (oval a ∩ {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)})
      (fun z => fderiv ℝ (potentialW a) z Complex.I) := by
  set U := oval a ∩ {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)} with hUdef
  have hU : IsOpen U := (isOpen_oval ha0 ha).inter (isOpen_ne_sources a)
  have hh := isMVHarmonicOn_potentialW_sub ha0 ha
  have hg := Planar.differentiableOn_partialXSubIPartialY hU hh
  have hφ : DifferentiableOn ℂ
      (fun z => z / 2 - Planar.partialXSubIPartialY (fun z => potentialW a z - ‖z‖ ^ 2 / 4) z) U :=
    (differentiableOn_id.div_const 2).sub hg
  have him := Planar.isMVHarmonicOn_im hU hφ
  intro z hz
  refine Planar.isMVHarmonicAt_congr ?_ (him z hz)
  filter_upwards [hU.mem_nhds hz] with p hp
  have hdw := differentiableAt_potentialW ha0 ha hp.2
  have hq := hasFDerivAt_norm_sub_sq_div_four 0 p
  simp only [sub_zero] at hq
  have hfd : fderiv ℝ (fun z => potentialW a z - ‖z‖ ^ 2 / 4) p Complex.I =
      fderiv ℝ (potentialW a) p Complex.I - p.im / 2 := by
    rw [fderiv_fun_sub hdw hq.differentiableAt, hq.fderiv]
    simp
    ring
  simp only [Planar.partialXSubIPartialY, Complex.sub_im, Complex.div_ofNat_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, hfd]
  ring

/-! ### `V = 0` on the boundary of `𝒪⁺` except at the sources (lines 276-278) -/

/-- Lines 276-278, "`V = 0` ... on the real axis by reflection symmetry": `∂_y w_a = 0` at real points other than the
sources (`potentialW_conj`, `fderiv_apply_I_eq_zero_of_im_eq_zero`). -/
theorem fderiv_I_eq_zero_of_im_eq_zero (ha0 : 0 ≤ a) (ha : a < r₀) {z : ℂ} (hz : z.im = 0)
    (hzs : z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)) : fderiv ℝ (potentialW a) z Complex.I = 0 :=
  fderiv_apply_I_eq_zero_of_im_eq_zero (potentialW_conj ha) hz (differentiableAt_potentialW ha0 ha hzs)

/-- Lines 276-277, "`V = 0` on the curved boundary by Step 2": `∂_y w_a = 0` off `𝒪_a`, by the hypothesis `hext`
(Step 2, `∇w_a = 0` on `ℂ ∖ 𝒪_a`). -/
theorem fderiv_I_eq_zero_of_notMem
    (hext : ∀ z ∉ oval a, potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z) {z : ℂ}
    (hz : z ∉ oval a) : fderiv ℝ (potentialW a) z Complex.I = 0 := by
  rw [(hext z hz).2.fderiv]
  rfl

end LaplacianGrowth.MultipleSources.OvalPositivity
