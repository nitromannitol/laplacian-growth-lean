import LaplacianGrowth.Continuum.EquivalentDefs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Harmonic functions in the plane (`ss.planar-harmonic`, `l.harmonic-holomorphic-composition`)

The subsection `ss.planar-harmonic` (`chapter-continuous-potential-theory.tex`, book pin `65beea4`, lines 377-410) and
Lemma `l.harmonic-holomorphic-composition` (lines 415-423). `ℝ²` is `ℂ` with Lebesgue measure; harmonic means
`IsMVHarmonicOn` (`d.harmonic`, the mean value property), for functions `u : ℂ → ℝ`.

The library's theory of harmonic functions lives on `EucSpace d`. The transfer is one linear isometry
`planarEquiv : ℂ ≃ₗᵢ[ℝ] EucSpace 2`: it preserves Lebesgue measure and balls, so it carries `IsMVHarmonicOn` over
(`isMVHarmonicOn_planarEquiv_image_iff`), and `isMVHarmonicOn_iff_contDiffOn_laplacian` is the book's remark of line 375
(`isMVHarmonicOn_iff_isHarmonicR`: harmonic if and only if `C²` with `Δu = 0`) for `u : ℂ → ℝ`, with `Δu = ∂ₓ²u + ∂ᵧ²u`
written as `D²u(z)(1, 1) + D²u(z)(i, i)`. The Cauchy integral formula route of lines 391-394 is not used.

Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* `fderiv_re_apply`, `fderiv_im_apply`, `cauchy_riemann` (lines 379-385): the partial derivatives `∂ₓ`, `∂ᵧ` of
  `u = Re φ` and `v = Im φ` through `φ'`, and the Cauchy-Riemann equations `u_x = v_y`, `u_y = -v_x`.
* `contDiffOn_re`, `contDiffOn_im` (line 386, "holomorphic functions are infinitely differentiable"): `u, v ∈ C²(Ω)`.
* `laplacian_re_eq_zero` (lines 386-389): `u_xx = v_xy = -u_yy`, so `Δu = 0`. FILL: the mixed partials of the `C²`
  function `v` agree, `v_xy = v_yx` (the display of line 387 writes `∂²v/∂x∂y` for both).
* `isMVHarmonicOn_re` (lines 379-389): the real part of a holomorphic function is harmonic: `C²` with `Δu = 0`, which is
  harmonic by the remark of line 375. FILL: that remark (`isMVHarmonicOn_iff_isHarmonicR`, on `EucSpace 2`) transferred
  to `ℂ` along `planarEquiv` (`isMVHarmonicOn_iff_contDiffOn_laplacian`). `isMVHarmonicOn_im` (line 389, "a similar
  calculation shows that `Δv = 0`"). FILL: `Im φ = Re(-i φ)`.
* `partialXSubIPartialY` (line 399) is `g`, and `differentiableAt_partialXSubIPartialY`,
  `differentiableOn_partialXSubIPartialY` (lines 397-401): `g` satisfies the Cauchy-Riemann equations, so it is
  holomorphic. FILL: the book does not verify the two equations for `g`; they are `Δu = 0` and the symmetry
  `u_xy = u_yx` of the mixed partials of the `C²` function `u`, and a real differentiable function whose derivative is
  complex linear is holomorphic (Mathlib's `differentiableAt_complex_iff_differentiableAt_real`).
* `exists_differentiableOn_re_eq_ball` (lines 397-410, for `Ω` a disc, which is simply connected): the primitive
  `φ(z) = u(z₀) + ∫_{z₀}^z g` is Mathlib's `DifferentiableOn.isExactOn_ball` (`Complex.wedgeIntegral`, the integral
  along a path ending with a horizontal or vertical segment, which is line 408: `φ' = g`), with the value `u(z₀)`
  at `z₀` (`IsExactOn.with_val_at`); `Re ∇φ = ∇u` (line 409), and `u - Re φ` has zero gradient and vanishes at `z₀`,
  so it is `0` (line 410, `Convex.is_const_of_fderivWithin_eq_zero`; FILL: the disc is convex).
* `exists_re_eq_of_mem`: the local form of lines 397-410 used by lines 422-423: `u = Re φ` on a ball `B ⊂ Ω` about any
  point of the open set `Ω`.
* `isMVHarmonicOn_comp` (`l.harmonic-holomorphic-composition`, lines 415-423), with `isMVHarmonicAt_congr` (FILL:
  harmonicity is local, `IsMVHarmonicAt` being defined by a neighbourhood of the point).
-/

open MeasureTheory Filter Topology Set Metric Complex

namespace LaplacianGrowth.Continuum.Planar

/-! ### `ℂ = ℝ²` -/

/-- `planarEquiv` takes `1 ∈ ℂ` to the first coordinate vector. -/
theorem planarEquiv_symm_eucBasis_zero : planarEquiv.symm (eucBasis 2 0) = 1 := by
  simp [planarEquiv, eucBasis]

/-- `planarEquiv` takes `i ∈ ℂ` to the second coordinate vector. -/
theorem planarEquiv_symm_eucBasis_one : planarEquiv.symm (eucBasis 2 1) = I := by
  simp [planarEquiv, eucBasis]

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A linear isometry carries a function harmonic at `x` (`d.harmonic`, 65beea4 line 37) to a function harmonic at the
preimage point: it preserves balls and Lebesgue measure, hence the ball averages. -/
theorem isMVHarmonicAt_comp_linearIsometryEquiv {u : E → ℝ} {x : E} (e : F ≃ₗᵢ[ℝ] E)
    (h : IsMVHarmonicAt u x) : IsMVHarmonicAt (u ∘ e) (e.symm x) := by
  obtain ⟨U, hU, hint, hmv⟩ := h
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine ⟨e ⁻¹' U, ?_, ?_, fun y r hr hsub => ?_⟩
  · exact e.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  · exact (hmp.integrableOn_comp_preimage hemb).2 hint
  · have hball : ball y r = e ⁻¹' ball (e y) r := by
      rw [e.preimage_ball, e.symm_apply_apply]
    have hsub' : ball (e y) r ⊆ U := by
      intro w hw
      have : e.symm w ∈ ball y r := by
        rw [mem_ball, ← e.dist_map, e.apply_symm_apply]
        exact mem_ball.1 hw
      simpa using hsub this
    rw [hball] at *
    simp only [Function.comp]
    rw [hmv (e y) r hr hsub', setAverage_eq, setAverage_eq, hmp.setIntegral_preimage_emb hemb,
      hmp.measureReal_preimage measurableSet_ball.nullMeasurableSet]

end Transfer

/-- `u` is harmonic on `Ω ⊂ ℂ` if and only if `u ∘ planarEquiv.symm` is harmonic on `planarEquiv '' Ω ⊂ ℝ²`. -/
theorem isMVHarmonicOn_planarEquiv_image_iff {Ω : Set ℂ} {u : ℂ → ℝ} :
    IsMVHarmonicOn (planarEquiv '' Ω) (u ∘ planarEquiv.symm) ↔ IsMVHarmonicOn Ω u := by
  constructor
  · intro h z hz
    have := isMVHarmonicAt_comp_linearIsometryEquiv planarEquiv (h (planarEquiv z) (mem_image_of_mem _ hz))
    simpa [Function.comp_def] using this
  · intro h x hx
    obtain ⟨z, hz, rfl⟩ := hx
    have := isMVHarmonicAt_comp_linearIsometryEquiv planarEquiv.symm (h z hz)
    simpa using this

/-- `u` is `C^n` on `Ω ⊂ ℂ` if and only if `u ∘ planarEquiv.symm` is `C^n` on `planarEquiv '' Ω ⊂ ℝ²`. -/
theorem contDiffOn_planarEquiv_image_iff {Ω : Set ℂ} {u : ℂ → ℝ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (u ∘ planarEquiv.symm) (planarEquiv '' Ω) ↔ ContDiffOn ℝ n u Ω := by
  constructor
  · intro h
    have := h.comp planarEquiv.toContinuousLinearEquiv.contDiff.contDiffOn (mapsTo_image _ _)
    simpa [Function.comp_def] using this
  · intro h
    refine h.comp planarEquiv.symm.toContinuousLinearEquiv.contDiff.contDiffOn ?_
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz

/-- The Laplacian of `ℝ²` in the coordinates of `ℂ`: `Δ(u ∘ e⁻¹)(e z) = ∂ₓ²u(z) + ∂ᵧ²u(z)`, the second derivatives
in the directions `1` and `i`. -/
theorem euclLaplacian_comp_planarEquiv_symm (u : ℂ → ℝ) (z : ℂ) :
    euclLaplacian 2 (u ∘ planarEquiv.symm) (planarEquiv z) =
      fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z I I := by
  have key : iteratedFDeriv ℝ 2 (u ∘ planarEquiv.symm) (planarEquiv z) =
      (iteratedFDeriv ℝ 2 u (planarEquiv.symm (planarEquiv z))).compContinuousLinearMap
        fun _ => (planarEquiv.symm.toContinuousLinearEquiv : EucSpace 2 →L[ℝ] ℂ) := by
    have := planarEquiv.symm.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u
      (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℂ)) (x := planarEquiv z) (mem_univ _) 2
    rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at this
    exact this
  have h2 : ∀ (f : ℂ → ℝ) (x : ℂ) (a b : ℂ), iteratedFDeriv ℝ 2 f x ![a, b] = fderiv ℝ (fderiv ℝ f) x a b := by
    intro f x a b
    simp [iteratedFDeriv_two_apply]
  have hm0 : (fun i : Fin 2 => planarEquiv.symm (![eucBasis 2 0, eucBasis 2 0] i)) = ![1, 1] := by
    ext i
    fin_cases i <;> simp [planarEquiv_symm_eucBasis_zero]
  have hm1 : (fun i : Fin 2 => planarEquiv.symm (![eucBasis 2 1, eucBasis 2 1] i)) = ![I, I] := by
    ext i
    fin_cases i <;> simp [planarEquiv_symm_eucBasis_one]
  simp only [euclLaplacian, Fin.sum_univ_two, key, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [LinearIsometryEquiv.symm_apply_apply]
  have hc : ∀ g : Fin 2 → EucSpace 2,
      (fun i => (planarEquiv.symm.toContinuousLinearEquiv : EucSpace 2 →L[ℝ] ℂ) (g i)) =
        fun i => planarEquiv.symm (g i) := fun g => rfl
  rw [hc, hc, hm0, hm1, h2, h2]

/-- The book's remark of line 375 for `u : ℂ → ℝ` on an open `Ω ⊂ ℂ`: `u` is harmonic if and only if it is `C²` with
`Δu = ∂ₓ²u + ∂ᵧ²u = 0`. -/
theorem isMVHarmonicOn_iff_contDiffOn_laplacian {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℝ} :
    IsMVHarmonicOn Ω u ↔ ContDiffOn ℝ 2 u Ω ∧
      ∀ z ∈ Ω, fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z I I = 0 := by
  have hopen : IsOpen (planarEquiv '' Ω) := planarEquiv.toHomeomorph.isOpenMap Ω hΩ
  rw [← isMVHarmonicOn_planarEquiv_image_iff, isMVHarmonicOn_iff_isHarmonicR (by norm_num) hopen]
  unfold IsHarmonicR
  rw [contDiffOn_planarEquiv_image_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h z hz
    rw [← euclLaplacian_comp_planarEquiv_symm]
    exact h _ (mem_image_of_mem _ hz)
  · rintro h x ⟨z, hz, rfl⟩
    rw [euclLaplacian_comp_planarEquiv_symm]
    exact h z hz

/-! ### The real part of a holomorphic function is harmonic (lines 379-389) -/

section CauchyRiemann

variable {Ω : Set ℂ} {φ : ℂ → ℂ} {z : ℂ}

/-- `∂u/∂x`, `∂u/∂y` of `u = Re φ` (lines 379-385): `Du(z)(h) = Re(φ'(z) h)` for `φ` holomorphic at `z`. -/
theorem fderiv_re_apply (hφ : DifferentiableAt ℂ φ z) (h : ℂ) :
    fderiv ℝ (fun w => (φ w).re) z h = (deriv φ z * h).re := by
  have := reCLM.hasFDerivAt.comp z (hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [show (fun w => (φ w).re) = reCLM ∘ φ from rfl, this.fderiv]
  simp [mul_comm]

/-- `∂v/∂x`, `∂v/∂y` of `v = Im φ` (lines 379-385): `Dv(z)(h) = Im(φ'(z) h)` for `φ` holomorphic at `z`. -/
theorem fderiv_im_apply (hφ : DifferentiableAt ℂ φ z) (h : ℂ) :
    fderiv ℝ (fun w => (φ w).im) z h = (deriv φ z * h).im := by
  have := imCLM.hasFDerivAt.comp z (hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [show (fun w => (φ w).im) = imCLM ∘ φ from rfl, this.fderiv]
  simp [mul_comm]

/-- The Cauchy-Riemann equations (lines 379-385) for `φ = u + i v` holomorphic at `z`: `u_x = v_y` and `u_y = -v_x`. -/
theorem cauchy_riemann (hφ : DifferentiableAt ℂ φ z) :
    fderiv ℝ (fun w => (φ w).re) z 1 = fderiv ℝ (fun w => (φ w).im) z I ∧
      fderiv ℝ (fun w => (φ w).re) z I = -fderiv ℝ (fun w => (φ w).im) z 1 := by
  rw [fderiv_re_apply hφ, fderiv_re_apply hφ, fderiv_im_apply hφ, fderiv_im_apply hφ]
  simp

/-- The partial derivative `∂ᵥu` of a function `C²` at `z` is differentiable at `z`. -/
theorem differentiableAt_fderiv_apply {u : ℂ → ℝ} (hu : ContDiffAt ℝ 2 u z) (b : ℂ) :
    DifferentiableAt ℝ (fun w => fderiv ℝ u w b) z :=
  ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const b)

/-- The second derivative of a function `C²` at `z`, as the derivative of a partial derivative:
`∂ₐ(∂ᵦu)(z) = D²u(z)(a, b)`. -/
theorem fderiv_fderiv_apply {u : ℂ → ℝ} (hu : ContDiffAt ℝ 2 u z) (a b : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ u w b) z a = fderiv ℝ (fderiv ℝ u) z a b := by
  have hc : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hc (differentiableAt_const b)]
  simp

/-- `u = Re φ ∈ C²(Ω)` for `φ` holomorphic on the open set `Ω` (line 386: "holomorphic functions are infinitely
differentiable"). -/
theorem contDiffOn_re (hΩ : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω) : ContDiffOn ℝ 2 (fun w => (φ w).re) Ω :=
  reCLM.contDiff.comp_contDiffOn ((hφ.contDiffOn hΩ).restrict_scalars ℝ)

/-- `v = Im φ ∈ C²(Ω)` for `φ` holomorphic on the open set `Ω` (line 386). -/
theorem contDiffOn_im (hΩ : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω) : ContDiffOn ℝ 2 (fun w => (φ w).im) Ω :=
  imCLM.contDiff.comp_contDiffOn ((hφ.contDiffOn hΩ).restrict_scalars ℝ)

/-- `Δu = u_xx + u_yy = 0` for `u = Re φ`, `φ` holomorphic on `Ω` (lines 386-389): by the Cauchy-Riemann equations
`u_xx = v_xy = -u_yy`, where `u_xx = ∂ₓ(u_x) = ∂ₓ(v_y)` and `u_yy = ∂ᵧ(u_y) = -∂ᵧ(v_x)`. FILL: the mixed partials of
the `C²` function `v` agree, `v_xy = v_yx`. -/
theorem laplacian_re_eq_zero (hΩ : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω) (hz : z ∈ Ω) :
    fderiv ℝ (fderiv ℝ fun w => (φ w).re) z 1 1 + fderiv ℝ (fderiv ℝ fun w => (φ w).re) z I I = 0 := by
  have hu2 : ContDiffAt ℝ 2 (fun w => (φ w).re) z := (contDiffOn_re hΩ hφ).contDiffAt (hΩ.mem_nhds hz)
  have hv2 : ContDiffAt ℝ 2 (fun w => (φ w).im) z := (contDiffOn_im hΩ hφ).contDiffAt (hΩ.mem_nhds hz)
  have hcr : ∀ w ∈ Ω, _ := fun w hw => cauchy_riemann (hφ.differentiableAt (hΩ.mem_nhds hw))
  have e1 : (fun w => fderiv ℝ (fun w => (φ w).re) w 1) =ᶠ[𝓝 z] fun w => fderiv ℝ (fun w => (φ w).im) w I :=
    eventually_of_mem (hΩ.mem_nhds hz) fun w hw => (hcr w hw).1
  have e2 : (fun w => fderiv ℝ (fun w => (φ w).re) w I) =ᶠ[𝓝 z] fun w => -fderiv ℝ (fun w => (φ w).im) w 1 :=
    eventually_of_mem (hΩ.mem_nhds hz) fun w hw => (hcr w hw).2
  have step1 : fderiv ℝ (fderiv ℝ fun w => (φ w).re) z 1 1 = fderiv ℝ (fderiv ℝ fun w => (φ w).im) z 1 I := by
    rw [← fderiv_fderiv_apply hu2, ← fderiv_fderiv_apply hv2, e1.fderiv_eq]
  have step2 : fderiv ℝ (fderiv ℝ fun w => (φ w).re) z I I = -fderiv ℝ (fderiv ℝ fun w => (φ w).im) z I 1 := by
    rw [← fderiv_fderiv_apply hu2, ← fderiv_fderiv_apply hv2, e2.fderiv_eq, fderiv_fun_neg]
    simp
  have sym := hv2.isSymmSndFDerivAt (by simp) 1 I
  linarith

/-- Lines 379-389: the real part of a holomorphic function is harmonic (`d.harmonic`, `u ∈ C²(Ω)` with `Δu = 0`). -/
theorem isMVHarmonicOn_re (hΩ : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω) :
    IsMVHarmonicOn Ω (fun w => (φ w).re) :=
  (isMVHarmonicOn_iff_contDiffOn_laplacian hΩ).2 ⟨contDiffOn_re hΩ hφ, fun _ hz => laplacian_re_eq_zero hΩ hφ hz⟩

/-- Line 389 ("a similar calculation shows `Δv = 0`"): the imaginary part of a holomorphic function is harmonic.
FILL: `Im φ = Re(-i φ)`. -/
theorem isMVHarmonicOn_im (hΩ : IsOpen Ω) (hφ : DifferentiableOn ℂ φ Ω) :
    IsMVHarmonicOn Ω (fun w => (φ w).im) := by
  have h := isMVHarmonicOn_re hΩ (hφ.const_mul (-I))
  simpa using h

end CauchyRiemann


/-! ### A harmonic function is locally the real part of a holomorphic function (lines 397-410) -/

section Converse

variable {Ω : Set ℂ} {u : ℂ → ℝ} {z : ℂ}

/-- `g = ∂u/∂x - i ∂u/∂y` (65beea4 lines 398-400), for `u : ℂ → ℝ`. -/
noncomputable def partialXSubIPartialY (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((fderiv ℝ u z 1 : ℝ) : ℂ) - I * ((fderiv ℝ u z I : ℝ) : ℂ)

/-- `g` is real differentiable at `z` for `u` of class `C²` at `z`, with
`Dg(z)(h) = (D²u(z)(h, 1)) - i (D²u(z)(h, i))`: the partial derivatives `g_x`, `g_y` of `g` (lines 397-401). -/
theorem hasFDerivAt_partialXSubIPartialY (hu : ContDiffAt ℝ 2 u z) :
    HasFDerivAt (partialXSubIPartialY u)
      (ofRealCLM.comp (fderiv ℝ (fun w => fderiv ℝ u w 1) z) -
        I • ofRealCLM.comp (fderiv ℝ (fun w => fderiv ℝ u w I) z)) z := by
  have hA := (differentiableAt_fderiv_apply hu 1).hasFDerivAt
  have hB := (differentiableAt_fderiv_apply hu I).hasFDerivAt
  exact (ofRealCLM.hasFDerivAt.comp z hA).sub ((ofRealCLM.hasFDerivAt.comp z hB).const_mul I)

/-- Lines 397-401: if `u` is `C²` at `z` with `Δu(z) = 0`, then `g = ∂u/∂x - i ∂u/∂y` satisfies the Cauchy-Riemann
equations at `z`, so it is complex differentiable at `z`. The two Cauchy-Riemann equations are `Δu = 0` and (FILL) the
symmetry `u_xy = u_yx` of the mixed partials of the `C²` function `u`; with the real differentiability of `g` (`g_x`,
`g_y` exist since `u ∈ C²`) they give complex differentiability (Mathlib's
`differentiableAt_complex_iff_differentiableAt_real`). -/
theorem differentiableAt_partialXSubIPartialY (hu : ContDiffAt ℝ 2 u z)
    (hΔ : fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z I I = 0) :
    DifferentiableAt ℂ (partialXSubIPartialY u) z := by
  have hg := hasFDerivAt_partialXSubIPartialY hu
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hg.differentiableAt, ?_⟩
  rw [hg.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    smul_apply, smul_eq_mul, fderiv_fderiv_apply hu]
  have sym := hu.isSymmSndFDerivAt (by simp) I 1
  have hd : fderiv ℝ (fderiv ℝ u) z I I = -fderiv ℝ (fderiv ℝ u) z 1 1 := by linarith
  rw [sym, hd]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- Lines 397-401: for `u` harmonic on the open set `Ω`, `g = ∂u/∂x - i ∂u/∂y` is holomorphic on `Ω` (it satisfies the
Cauchy-Riemann equations; `u ∈ C²` with `Δu = 0` by line 375, `isMVHarmonicOn_iff_contDiffOn_laplacian`). -/
theorem differentiableOn_partialXSubIPartialY (hΩ : IsOpen Ω) (hu : IsMVHarmonicOn Ω u) :
    DifferentiableOn ℂ (partialXSubIPartialY u) Ω := by
  obtain ⟨hC2, hΔ⟩ := (isMVHarmonicOn_iff_contDiffOn_laplacian hΩ).1 hu
  exact fun z hz => (differentiableAt_partialXSubIPartialY (hC2.contDiffAt (hΩ.mem_nhds hz)) (hΔ z hz))
    |>.differentiableWithinAt

/-- Lines 397-410, for `Ω` a disc (a convex, hence simply connected, open set): a function `u` harmonic on a disc is the
real part of a holomorphic function `φ` on the disc. The primitive `φ(z) = u(z₀) + ∫_{z₀}^z g` of `g` is Mathlib's
`DifferentiableOn.isExactOn_ball` (`Complex.wedgeIntegral`: the integral along a path ending with a horizontal or a
vertical segment, line 408) with `φ(z₀) = u(z₀)` (`IsExactOn.with_val_at`); then `φ' = g` (line 408), so
`Re ∇φ = (Re g, -Im g) = ∇u` (line 409), and `u - Re φ`, with vanishing gradient and value `0` at `z₀`, is `0`
(line 410, `Convex.is_const_of_fderivWithin_eq_zero`).
DIFFERENCE OF FORM (E-049): the primitive of lines 403-408 on a ball, with the fixed
path of `Complex.wedgeIntegral` (horizontal, then vertical segment); the library has no path integral along arbitrary
paths, so the well-definedness by Cauchy's theorem on a simply connected set is not used. -/
theorem exists_differentiableOn_re_eq_ball {a : ℂ} {r : ℝ} (hu : IsMVHarmonicOn (ball a r) u) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball a r) ∧ ∀ z ∈ ball a r, (φ z).re = u z := by
  have hg := differentiableOn_partialXSubIPartialY isOpen_ball hu
  obtain ⟨hC2, -⟩ := (isMVHarmonicOn_iff_contDiffOn_laplacian isOpen_ball).1 hu
  obtain ⟨φ, hφa, hφ⟩ := hg.isExactOn_ball.with_val_at a (u a)
  have hφd : ∀ z ∈ ball a r, DifferentiableAt ℂ φ z := fun z hz => (hφ z hz).differentiableAt
  refine ⟨φ, fun z hz => (hφd z hz).differentiableWithinAt, ?_⟩
  have hd : ∀ z ∈ ball a r, DifferentiableAt ℝ (fun w => (φ w).re - u w) z := fun z hz =>
    (reCLM.differentiableAt.comp z ((hφd z hz).restrictScalars ℝ)).sub
      ((hC2.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num))
  have hconst : ∀ z ∈ ball a r, (φ z).re - u z = (φ a).re - u a := by
    intro z hz
    refine (convex_ball a r).is_const_of_fderivWithin_eq_zero (fun x hx => (hd x hx).differentiableWithinAt)
      (fun x hx => ?_) hz (mem_ball_self (dist_nonneg.trans_lt (mem_ball.1 hz)))
    rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hx) (hd x hx), fderiv_fun_sub]
    · ext h
      rw [sub_apply, fderiv_re_apply (hφd x hx), (hφ x hx).deriv]
      have hh : h = h.re • (1 : ℂ) + h.im • I := by simp
      conv_lhs => rw [hh]
      rw [map_add, map_smul, map_smul]
      simp [partialXSubIPartialY]
      ring
    · exact reCLM.differentiableAt.comp x ((hφd x hx).restrictScalars ℝ)
    · exact (hC2.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  intro z hz
  have := hconst z hz
  rw [hφa, Complex.ofReal_re, sub_self] at this
  linarith

/-- The local form of lines 397-410: if `u` is harmonic on an open set `Ω` and `z ∈ Ω`, then `u = Re φ` on a ball
`𝔹(z, r) ⊂ Ω` for a holomorphic function `φ` on `𝔹(z, r)`. -/
theorem exists_re_eq_of_mem (hΩ : IsOpen Ω) (hu : IsMVHarmonicOn Ω u) (hz : z ∈ Ω) :
    ∃ r > 0, ball z r ⊆ Ω ∧ ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball z r) ∧ ∀ w ∈ ball z r, (φ w).re = u w := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hΩ z hz
  exact ⟨r, hr, hsub, exists_differentiableOn_re_eq_ball fun w hw => hu w (hsub hw)⟩

end Converse

/-! ### Composition with a holomorphic map (lines 415-423) -/

/-- Harmonicity is local (`d.harmonic` is defined pointwise by a neighbourhood, `IsMVHarmonicAt`): a function that
agrees near `x` with a function harmonic at `x` is harmonic at `x`. -/
theorem isMVHarmonicAt_congr {u v : ℂ → ℝ} {x : ℂ} (h : u =ᶠ[𝓝 x] v) (hu : IsMVHarmonicAt u x) :
    IsMVHarmonicAt v x := by
  obtain ⟨U, hU, hint, hmv⟩ := hu
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU h)
  have hUV : ∀ y ∈ ball x ρ, u y = v y := fun y hy => (hball hy).2
  refine ⟨ball x ρ, ball_mem_nhds x hρ, (hint.mono_set fun y hy => (hball hy).1).congr_fun hUV measurableSet_ball,
    fun y r hr hsub => ?_⟩
  rw [← hUV y (hsub (mem_ball_self hr)), hmv y r hr fun w hw => (hball (hsub hw)).1]
  exact setAverage_congr_fun measurableSet_ball (ae_of_all _ fun w hw => hUV w (hsub hw))

/-- `l.harmonic-holomorphic-composition` (65beea4 lines 415-423): let `Ω₁, Ω₂ ⊂ ℂ` be open. If `u` is harmonic on `Ω₂`
and `ψ : Ω₁ → Ω₂` is holomorphic, then `u ∘ ψ` is harmonic on `Ω₁`. Fix `z ∈ Ω₁`; choose the ball `B ⊂ Ω₂` about `ψ(z)`
on which `u = Re φ` for a holomorphic `φ` (`exists_re_eq_of_mem`, lines 397-410) and the neighbourhood
`U = Ω₁ ∩ ψ⁻¹(B)` of `z` (open, since `ψ` is continuous) with `ψ(U) ⊂ B`. Since `φ ∘ ψ` is holomorphic,
`u ∘ ψ = Re(φ ∘ ψ)` is harmonic on `U` (`isMVHarmonicOn_re`, lines 379-389); as `z` was arbitrary, `u ∘ ψ` is
harmonic on `Ω₁`. The ball case of lines 397-410 is the one used ("choose a ball `B ⊂ Ω₂`"); there:
DIFFERENCE OF FORM (E-049): the primitive of lines 403-408 on a ball, with the fixed
path of `Complex.wedgeIntegral` (horizontal, then vertical segment); the library has no path integral along arbitrary
paths, so the well-definedness by Cauchy's theorem on a simply connected set is not used. -/
theorem isMVHarmonicOn_comp {Ω₁ Ω₂ : Set ℂ} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) {u : ℂ → ℝ}
    (hu : IsMVHarmonicOn Ω₂ u) {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ Ω₁) (hmaps : MapsTo ψ Ω₁ Ω₂) :
    IsMVHarmonicOn Ω₁ (u ∘ ψ) := by
  intro z hz
  obtain ⟨r, hr, hsub, φ, hφ, hφu⟩ := exists_re_eq_of_mem hΩ₂ hu (hmaps hz)
  have hU : IsOpen (Ω₁ ∩ ψ ⁻¹' ball (ψ z) r) := hψ.continuousOn.isOpen_inter_preimage hΩ₁ isOpen_ball
  have hzU : z ∈ Ω₁ ∩ ψ ⁻¹' ball (ψ z) r := ⟨hz, mem_ball_self hr⟩
  have hφψ : DifferentiableOn ℂ (φ ∘ ψ) (Ω₁ ∩ ψ ⁻¹' ball (ψ z) r) :=
    hφ.comp (hψ.mono inter_subset_left) fun w hw => hw.2
  have hharm := isMVHarmonicOn_re hU hφψ z hzU
  refine isMVHarmonicAt_congr ?_ hharm
  filter_upwards [hU.mem_nhds hzU] with w hw
  exact hφu (ψ w) hw.2

end LaplacianGrowth.Continuum.Planar
