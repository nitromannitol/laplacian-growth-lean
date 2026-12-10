import LaplacianGrowth.Continuum.PoissonKernel
import LaplacianGrowth.Continuum.EquivalentDefs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# `t.poisson`, the Poisson integral formula (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Theorem `t.poisson` (lines 493-536): for `B = 𝔹(0, 1) ⊂ ℝ^d` and `F : ∂B → ℝ` integrable for the surface measure `dS`, the
Poisson integral `h(x) = ⨍_{∂B} P(x, y) F(y) dS(y)` (`poissonIntegral`) is harmonic in `B`, and `h(x) → F(y₀)` as `x → y₀`
within `B` at every point `y₀ ∈ ∂B` where `F` is continuous. The surface measure is `unitSphereMeasure d` on the subtype
`sphere 0 1` (`Continuum/Basic.lean`), and `F` is a function on that subtype. The kernel and its calculus are in
`Continuum/PoissonKernel.lean`.

The proof is the book's, in the book's order. Map of the Lean names to the book (FILL = a step the book leaves to the
reader):

* Lines 508-522, `P(·, y)` is harmonic in `B`: `PoissonKernel.isHarmonicR_poissonKernel`,
  `PoissonKernel.euclLaplacian_poissonKernel_eq_zero`.
* Line 522, "the first two `x`-derivatives of `P(x, y)F(y)` are bounded by `C|F(y)|` ... differentiate twice under the
  integral sign, so `h ∈ C²(B)` and `Δh = 0`", for a kernel `Φ(x, y)` that is `C²` on an open set `W ⊂ ℝ^d × ℝ^d`
  containing `U × ∂B`:
  - `kernelDx`, `kernelDxx`, `hasFDerivAt_kernel`, `hasFDerivAt_kernelDx`, `continuousOn_kernelDx`,
    `continuousOn_kernelDxx`, `euclLaplacian_kernel_eq` (FILL): the first two `x`-derivatives of `Φ(x, y)`, read off the
    derivatives of `Φ` on the product, are continuous in `(x, y)` on `W`, and `Δ_x Φ(x, y) = ∑_i D_x²Φ(x, y)(𝐞_i, 𝐞_i)`.
  - `exists_bound_kernel` (FILL for "bounded by `C|F(y)|`"): on a compact `K ⊂ U` the pairs `(x, y)`, `x ∈ K`,
    `y ∈ ∂B`, form a compact subset of `W` (for `P`: `|x - y|` is bounded below, `W = {x ≠ y}`), on which the continuous
    derivatives are bounded.
  - `hasFDerivAt_integral_smul_kernel` (differentiation under the integral sign by dominated convergence, Mathlib's
    `hasFDerivAt_integral_of_dominated_of_fderiv_le`, with the bound `C|F(y)|` on a closed ball around the point) and
    `continuousOn_integral_smul_kernel` (FILL: the second derivative of `h` is continuous, by dominated convergence,
    Mathlib's `continuousAt_of_dominated`).
  - `contDiffOn_integral_kernel`: `x ↦ ∫ Φ(x, y) F(y) dS(y)` is `C²` on `U` with Laplacian `∫ Δ_x Φ(x, y) F(y) dS(y)`.
  - `isHarmonicR_poissonIntegral` (`h ∈ C²(B)`, `Δh = 0`) and `isMVHarmonicOn_poissonIntegral` ("`h` is harmonic in `B` by
    Lemma `l.equivalentdefs`": the bridge `isMVHarmonicOn_iff_isHarmonicR`, `Continuum/EquivalentDefs.lean`).
* Line 524, `h₁ ≡ 1`:
  - `poissonIntegral_one_map` ("spherically symmetric, since `P(Qx, Qy) = P(x, y)` for every orthogonal matrix `Q` and
    `Q` preserves surface measure"): `PoissonKernel.poissonKernel_map_linearIsometryEquiv` and
    `measurePreserving_sphereEquiv` (FILL: the invariance of the surface measure under `Q`, from the cone formula
    `S(A) = d · Leb(cone(A) ∩ 𝔹(0, 1))`, Mathlib's `Measure.toSphere_apply'`, and the invariance of Lebesgue measure under
    `Q`).
  - `poissonIntegral_one_eq_of_norm_eq` ("constant on each sphere"; FILL: a reflection `Q` moves `x` to `x'` when
    `|x| = |x'|`, Mathlib's `Submodule.reflection_sub`).
  - `poissonIntegral_one_eq_on_closedBall` ("by the minimum principle (Lemma `l.minimumprinciple`(a), applied on
    `𝔹(0, r)` to `h₁` and to `-h₁`) it is constant on `𝔹̄(0, r)`"; `minimumPrinciple_attained`).
  - `poissonIntegral_one_zero` (`P(0, y) = 1`, `h₁(0) = 1`) and `poissonIntegral_one` (`h₁ ≡ 1` in `B`).
* Lines 526-535, the boundary limit: `abs_poissonIntegral_sub_le` (the displayed inequality
  `|h(x) - F(y₀)| ≤ ε + (1 - |x|²)(2/δ)^d ⨍ |F(y) - F(y₀)| dS(y)` for `|x - y₀| < δ/2`; FILL: the split of the integral
  is done pointwise, `P(x, y)|F(y) - F(y₀)| ≤ ε P(x, y) + (1 - |x|²)(2/δ)^d |F(y) - F(y₀)|`, the first term bounding the
  points with `|y - y₀| < δ` and the second the others, where `|x - y| ≥ δ/2`) and `tendsto_poissonIntegral` (`1 - |x|² → 0`
  as `x → y₀`, and `ε` is arbitrary).
* `poissonIntegralFormula`: Theorem `t.poisson`.

No special care is needed for `d = 1` (`∂B = {-1, 1}`): every step holds for `d ≥ 1`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace Pointwise

namespace LaplacianGrowth.Continuum

namespace Poisson

open DivergenceBall PoissonKernel

variable {d : ℕ}

/-! ### Surface measure and orthogonal maps -/

section SurfaceMeasure

/-- An orthogonal map `Q` maps the unit sphere `∂B` to itself. -/
theorem map_mem_sphere (Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d) (y : sphere (0 : EucSpace d) 1) :
    Q (y : EucSpace d) ∈ sphere (0 : EucSpace d) 1 := by
  rw [mem_sphere_zero_iff_norm, Q.norm_map]
  exact norm_eq_of_mem_sphere y

/-- The map `y ↦ Qy` of the unit sphere `∂B` of `ℝ^d`, for an orthogonal map `Q` (65beea4 line 524). -/
noncomputable def sphereEquiv (Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d) :
    sphere (0 : EucSpace d) 1 ≃ᵐ sphere (0 : EucSpace d) 1 where
  toFun y := ⟨Q y, map_mem_sphere Q y⟩
  invFun y := ⟨Q.symm y, map_mem_sphere Q.symm y⟩
  left_inv y := Subtype.ext (Q.symm_apply_apply y)
  right_inv y := Subtype.ext (Q.apply_symm_apply y)
  measurable_toFun := (Q.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (Q.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

@[simp]
theorem sphereEquiv_apply (Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d) (y : sphere (0 : EucSpace d) 1) :
    ((sphereEquiv Q y : sphere (0 : EucSpace d) 1) : EucSpace d) = Q y := rfl

/-- An orthogonal map `Q` preserves the surface measure of `∂B` (65beea4 line 524, "`Q` preserves surface measure on
`∂B`"). FILL: by the cone formula `S(A) = d · Leb((0, 1) · A)` (Mathlib's `Measure.toSphere_apply'`), `(0, 1) · Q⁻¹A` is
the preimage of `(0, 1) · A` under `Q`, and `Q` preserves Lebesgue measure. -/
theorem measurePreserving_sphereEquiv (Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d) :
    MeasurePreserving (sphereEquiv Q) (unitSphereMeasure d) (unitSphereMeasure d) := by
  refine ⟨(sphereEquiv Q).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereEquiv Q).measurable hs, unitSphereMeasure, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((sphereEquiv Q).measurable hs)]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : EucSpace d) 1 → EucSpace d) '' (sphereEquiv Q ⁻¹' s)) =
      Q.toHomeomorph.toMeasurableEquiv ⁻¹' (Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : EucSpace d) 1 → EucSpace d) '' s)) := by
    ext z
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨a, ha, w, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨a, ha, Q y, ⟨sphereEquiv Q y, hy, rfl⟩, by simp⟩
    · rintro ⟨a, ha, w, ⟨y, hy, rfl⟩, hz⟩
      refine ⟨a, ha, Q.symm y, ⟨(sphereEquiv Q).symm y, ?_, rfl⟩, ?_⟩
      · simpa using hy
      · have hz' : Q (a • Q.symm (y : EucSpace d)) = Q z := by
          rw [map_smul, Q.apply_symm_apply]
          simpa using hz
        exact Q.injective hz'
  rw [hset]
  exact MeasurePreserving.measure_preimage_equiv (f := Q.toHomeomorph.toMeasurableEquiv)
    (LinearIsometryEquiv.measurePreserving Q) _

end SurfaceMeasure

/-! ### Differentiation under the integral sign (65beea4 line 522) -/

section Kernel

/-- `L ↦ L ∘ inl`: the restriction of a linear form on `ℝ^d × ℝ^d` to the first factor. -/
noncomputable def restrictLeft (d : ℕ) : (EucSpace d × EucSpace d →L[ℝ] ℝ) →L[ℝ] EucSpace d →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (EucSpace d) (EucSpace d × EucSpace d) ℝ).flip
    (ContinuousLinearMap.inl ℝ (EucSpace d) (EucSpace d))

theorem restrictLeft_apply (L : EucSpace d × EucSpace d →L[ℝ] ℝ) :
    restrictLeft d L = L.comp (ContinuousLinearMap.inl ℝ (EucSpace d) (EucSpace d)) := rfl

/-- The first `x`-derivative `D_x Φ(x, y)` of a kernel `Φ(x, y)`, read off the derivative of `Φ` on `ℝ^d × ℝ^d`. -/
noncomputable def kernelDx (Φ : EucSpace d × EucSpace d → ℝ) (p : EucSpace d × EucSpace d) : EucSpace d →L[ℝ] ℝ :=
  restrictLeft d (fderiv ℝ Φ p)

/-- The second `x`-derivative `D_x² Φ(x, y)` of a kernel `Φ(x, y)`, read off the second derivative of `Φ` on
`ℝ^d × ℝ^d`. -/
noncomputable def kernelDxx (Φ : EucSpace d × EucSpace d → ℝ) (p : EucSpace d × EucSpace d) :
    EucSpace d →L[ℝ] EucSpace d →L[ℝ] ℝ :=
  (restrictLeft d).comp ((fderiv ℝ (fderiv ℝ Φ) p).comp (ContinuousLinearMap.inl ℝ (EucSpace d) (EucSpace d)))

variable {Φ : EucSpace d × EucSpace d → ℝ} {W : Set (EucSpace d × EucSpace d)}

/-- `D_x Φ(x, y)` is the derivative of `x ↦ Φ(x, y)` (FILL for 65beea4 line 522). -/
theorem hasFDerivAt_kernel (hW : IsOpen W) (hΦ : ContDiffOn ℝ 2 Φ W) {x y : EucSpace d} (h : (x, y) ∈ W) :
    HasFDerivAt (fun x' => Φ (x', y)) (kernelDx Φ (x, y)) x := by
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ (x, y)) (x, y) :=
    ((hΦ.differentiableOn two_ne_zero (x, y) h).differentiableAt (hW.mem_nhds h)).hasFDerivAt
  rw [kernelDx, restrictLeft_apply]
  exact h1.comp x (hasFDerivAt_prodMk_left x y)

/-- `D_x² Φ(x, y)` is the derivative of `x ↦ D_x Φ(x, y)` (FILL for 65beea4 line 522). -/
theorem hasFDerivAt_kernelDx (hW : IsOpen W) (hΦ : ContDiffOn ℝ 2 Φ W) {x y : EucSpace d} (h : (x, y) ∈ W) :
    HasFDerivAt (fun x' => kernelDx Φ (x', y)) (kernelDxx Φ (x, y)) x := by
  have hd1 : ContDiffOn ℝ 1 (fderiv ℝ Φ) W := hΦ.fderiv_of_isOpen hW (by norm_num)
  have h1 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (x, y)) (x, y) :=
    ((hd1.differentiableOn one_ne_zero (x, y) h).differentiableAt (hW.mem_nhds h)).hasFDerivAt
  exact (restrictLeft d).hasFDerivAt.comp x (h1.comp x (hasFDerivAt_prodMk_left x y))

/-- `D_x Φ` is continuous in `(x, y)` on `W` (FILL for 65beea4 line 522). -/
theorem continuousOn_kernelDx (hW : IsOpen W) (hΦ : ContDiffOn ℝ 2 Φ W) : ContinuousOn (kernelDx Φ) W :=
  (restrictLeft d).continuous.comp_continuousOn (hΦ.continuousOn_fderiv_of_isOpen hW (by norm_num))

/-- `D_x² Φ` is continuous in `(x, y)` on `W` (FILL for 65beea4 line 522). -/
theorem continuousOn_kernelDxx (hW : IsOpen W) (hΦ : ContDiffOn ℝ 2 Φ W) : ContinuousOn (kernelDxx Φ) W := by
  have hd1 : ContDiffOn ℝ 1 (fderiv ℝ Φ) W := hΦ.fderiv_of_isOpen hW (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ Φ)) W := hd1.continuousOn_fderiv_of_isOpen hW le_rfl
  unfold kernelDxx
  exact continuousOn_const.clm_comp (h2.clm_comp continuousOn_const)

/-- `Δ_x Φ(x, y) = ∑_i D_x² Φ(x, y)(𝐞_i, 𝐞_i)` for `(x, y) ∈ W`. -/
theorem euclLaplacian_kernel_eq (hW : IsOpen W) (hΦ : ContDiffOn ℝ 2 Φ W) {x y : EucSpace d} (h : (x, y) ∈ W) :
    euclLaplacian d (fun x' => Φ (x', y)) x = ∑ i, kernelDxx Φ (x, y) (eucBasis d i) (eucBasis d i) := by
  have hc : Continuous fun x' : EucSpace d => (x', y) := continuous_id.prodMk continuous_const
  have hev : ∀ᶠ x' in 𝓝 x, (x', y) ∈ W := hc.continuousAt.preimage_mem_nhds (hW.mem_nhds h)
  have hfd : fderiv ℝ (fun x' => Φ (x', y)) =ᶠ[𝓝 x] fun x' => kernelDx Φ (x', y) :=
    hev.mono fun x' hx' => (hasFDerivAt_kernel hW hΦ hx').fderiv
  rw [euclLaplacian_eq_sum_fderiv_fderiv, hfd.fderiv_eq, (hasFDerivAt_kernelDx hW hΦ h).fderiv]

end Kernel

section Integral

variable {W : Set (EucSpace d × EucSpace d)} {ν : Measure (sphere (0 : EucSpace d) 1)}
  {F : sphere (0 : EucSpace d) 1 → ℝ} {V : Type*} [NormedAddCommGroup V]

/-- FILL for 65beea4 line 522 ("on each compact subset of `B` the distance `|x - y|` is bounded below uniformly in
`y ∈ ∂B`, so the first two `x`-derivatives ... are bounded"): for `K` compact with `K × ∂B ⊂ W`, a function continuous on
`W` is bounded on `K × ∂B`. -/
theorem exists_bound_kernel {Ψ : EucSpace d × EucSpace d → V} (hΨ : ContinuousOn Ψ W) {K : Set (EucSpace d)}
    (hK : IsCompact K) (hKW : ∀ x ∈ K, ∀ y : sphere (0 : EucSpace d) 1, (x, (y : EucSpace d)) ∈ W) :
    ∃ C, ∀ x ∈ K, ∀ y : sphere (0 : EucSpace d) 1, ‖Ψ (x, (y : EucSpace d))‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : EucSpace d) 1)).exists_bound_of_continuousOn
    (hΨ.mono fun p hp => hKW p.1 hp.1 ⟨p.2, hp.2⟩)
  exact ⟨C, fun x hx y => hC (x, y) ⟨hx, y.2⟩⟩

theorem continuous_kernel_slice {Ψ : EucSpace d × EucSpace d → V} (hΨ : ContinuousOn Ψ W) {x : EucSpace d}
    (hx : ∀ y : sphere (0 : EucSpace d) 1, (x, (y : EucSpace d)) ∈ W) :
    Continuous fun y : sphere (0 : EucSpace d) 1 => Ψ (x, (y : EucSpace d)) :=
  hΨ.comp_continuous (continuous_const.prodMk continuous_subtype_val) hx

theorem integrable_smul_kernel [NormedSpace ℝ V] {Ψ : EucSpace d × EucSpace d → V} (hΨ : ContinuousOn Ψ W) {x : EucSpace d}
    (hx : ∀ y : sphere (0 : EucSpace d) 1, (x, (y : EucSpace d)) ∈ W) (hF : Integrable F ν) :
    Integrable (fun y => F y • Ψ (x, (y : EucSpace d))) ν := by
  obtain ⟨C, hC⟩ := exists_bound_kernel hΨ isCompact_singleton fun x' hx' y => by
    rw [mem_singleton_iff.1 hx']
    exact hx y
  exact hF.smul_bdd C (continuous_kernel_slice hΨ hx).aestronglyMeasurable (ae_of_all _ fun y => hC x rfl y)

/-- Differentiation under the integral sign (65beea4 line 522, Mathlib's
`hasFDerivAt_integral_of_dominated_of_fderiv_le`): if `Ψ(x, y)` has `x`-derivative `Ψ'(x, y)` on `W`, both continuous on `W`,
and `U × ∂B ⊂ W` with `U` open, then `x ↦ ∫ F(y) Ψ(x, y) dν(y)` has derivative `∫ F(y) Ψ'(x, y) dν(y)` on `U`; the
dominating function is `C|F(y)|` on a closed ball around the point (`exists_bound_kernel`). -/
theorem hasFDerivAt_integral_smul_kernel [NormedSpace ℝ V] [CompleteSpace V] {Ψ : EucSpace d × EucSpace d → V}
    {Ψ' : EucSpace d × EucSpace d → EucSpace d →L[ℝ] V} (hΨ : ContinuousOn Ψ W) (hΨ' : ContinuousOn Ψ' W)
    (hd : ∀ x y, (x, y) ∈ W → HasFDerivAt (fun x' => Ψ (x', y)) (Ψ' (x, y)) x) {U : Set (EucSpace d)}
    (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ y : sphere (0 : EucSpace d) 1, (x, (y : EucSpace d)) ∈ W)
    (hF : Integrable F ν) {x₀ : EucSpace d} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ y, F y • Ψ (x, (y : EucSpace d)) ∂ν) (∫ y, F y • Ψ' (x₀, (y : EucSpace d)) ∂ν) x₀ := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hcb : closedBall x₀ (ε / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  obtain ⟨C, hC⟩ := exists_bound_kernel (V := EucSpace d →L[ℝ] V) hΨ' (isCompact_closedBall x₀ (ε / 2))
    fun x hx => hUW x (hcb hx)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := V) (H := EucSpace d)
    (F := fun x y => F y • Ψ (x, (y : EucSpace d))) (F' := fun x y => F y • Ψ' (x, (y : EucSpace d)))
    (bound := fun y => C * ‖F y‖)
    (ball_mem_nhds x₀ (half_pos hε)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.eventually_of_mem (hU.mem_nhds hx₀) fun x hx =>
      hF.aestronglyMeasurable.smul (continuous_kernel_slice hΨ (hUW x hx)).aestronglyMeasurable
  · exact integrable_smul_kernel hΨ (hUW x₀ hx₀) hF
  · exact hF.aestronglyMeasurable.smul (continuous_kernel_slice hΨ' (hUW x₀ hx₀)).aestronglyMeasurable
  · refine ae_of_all _ fun y x hx => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x (ball_subset_closedBall hx) y) (norm_nonneg _)
  · exact hF.norm.const_mul C
  · exact ae_of_all _ fun y x hx => (hd x y (hUW x (hcb (ball_subset_closedBall hx)) y)).const_smul (F y)

/-- FILL for 65beea4 line 522 (`h ∈ C²(B)`: the second derivative is continuous): if `Ψ` is continuous on `W` and
`U × ∂B ⊂ W`, then `x ↦ ∫ F(y) Ψ(x, y) dν(y)` is continuous on `U`, by dominated convergence (Mathlib's
`continuousAt_of_dominated`, with the bound `C|F(y)|`). -/
theorem continuousOn_integral_smul_kernel [NormedSpace ℝ V] {Ψ : EucSpace d × EucSpace d → V} (hW : IsOpen W)
    (hΨ : ContinuousOn Ψ W) {U : Set (EucSpace d)} (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ y : sphere (0 : EucSpace d) 1, (x, (y : EucSpace d)) ∈ W) (hF : Integrable F ν) :
    ContinuousOn (fun x => ∫ y, F y • Ψ (x, (y : EucSpace d)) ∂ν) U := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hcb : closedBall x₀ (ε / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  obtain ⟨C, hC⟩ := exists_bound_kernel hΨ (isCompact_closedBall x₀ (ε / 2)) fun x hx => hUW x (hcb hx)
  refine continuousAt_of_dominated (bound := fun y => C * ‖F y‖) ?_ ?_ (hF.norm.const_mul C) ?_
  · exact Filter.eventually_of_mem (hU.mem_nhds hx₀) fun x hx =>
      hF.aestronglyMeasurable.smul (continuous_kernel_slice hΨ (hUW x hx)).aestronglyMeasurable
  · refine Filter.eventually_of_mem (closedBall_mem_nhds x₀ (half_pos hε)) fun x hx => ae_of_all _ fun y => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x hx y) (norm_nonneg _)
  · refine ae_of_all _ fun y => ?_
    have h1 : ContinuousAt Ψ (x₀, (y : EucSpace d)) := hΨ.continuousAt (hW.mem_nhds (hUW x₀ hx₀ y))
    have h2 : ContinuousAt (fun x : EucSpace d => (x, (y : EucSpace d))) x₀ :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (ContinuousAt.comp (g := Ψ) (f := fun x : EucSpace d => (x, (y : EucSpace d))) h1 h2).const_smul (F y)

/-- 65beea4 line 522, "we may differentiate twice under the integral sign, so `h ∈ C²`": for a kernel `Φ` that is `C²`
on an open `W ⊂ ℝ^d × ℝ^d` with `U × ∂B ⊂ W` (`U` open) and `F` integrable, `x ↦ ∫ Φ(x, y) F(y) dν(y)` is `C²` on `U`,
with Laplacian `∫ Δ_x Φ(x, y) F(y) dν(y)`. -/
theorem contDiffOn_integral_kernel {Φ : EucSpace d × EucSpace d → ℝ} (hW : IsOpen W) (hΦ : ContDiffOn ℝ 2 Φ W)
    {U : Set (EucSpace d)} (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ y : sphere (0 : EucSpace d) 1, (x, (y : EucSpace d)) ∈ W) (hF : Integrable F ν) :
    ContDiffOn ℝ 2 (fun x => ∫ y, Φ (x, (y : EucSpace d)) * F y ∂ν) U ∧
      ∀ x ∈ U, euclLaplacian d (fun x => ∫ y, Φ (x, (y : EucSpace d)) * F y ∂ν) x =
        ∫ y, euclLaplacian d (fun x' => Φ (x', (y : EucSpace d))) x * F y ∂ν := by
  have hfun : (fun x => ∫ y, Φ (x, (y : EucSpace d)) * F y ∂ν) =
      fun x => ∫ y, F y • Φ (x, (y : EucSpace d)) ∂ν := by
    funext x
    congr 1
    funext y
    rw [smul_eq_mul, mul_comm]
  rw [hfun]
  have hD1 := continuousOn_kernelDx hW hΦ
  have hD2 := continuousOn_kernelDxx hW hΦ
  have hH : ∀ x ∈ U, HasFDerivAt (fun x => ∫ y, F y • Φ (x, (y : EucSpace d)) ∂ν)
      (∫ y, F y • kernelDx Φ (x, (y : EucSpace d)) ∂ν) x := fun x hx =>
    hasFDerivAt_integral_smul_kernel hΦ.continuousOn hD1 (fun x y h => hasFDerivAt_kernel hW hΦ h) hU hUW hF hx
  have hG1 : ∀ x ∈ U, HasFDerivAt (fun x => ∫ y, F y • kernelDx Φ (x, (y : EucSpace d)) ∂ν)
      (∫ y, F y • kernelDxx Φ (x, (y : EucSpace d)) ∂ν) x := fun x hx =>
    hasFDerivAt_integral_smul_kernel hD1 hD2 (fun x y h => hasFDerivAt_kernelDx hW hΦ h) hU hUW hF hx
  have hG2 : ContinuousOn (fun x => ∫ y, F y • kernelDxx Φ (x, (y : EucSpace d)) ∂ν) U :=
    continuousOn_integral_smul_kernel hW hD2 hU hUW hF
  constructor
  · have hC1 : ContDiffOn ℝ 1 (fun x => ∫ y, F y • kernelDx Φ (x, (y : EucSpace d)) ∂ν) U := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun x hx => (hG1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hG2.congr fun x hx => (hG1 x hx).fderiv
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hH x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hC1.congr fun x hx => (hH x hx).fderiv
  · intro x hx
    have hfd : fderiv ℝ (fun x => ∫ y, F y • Φ (x, (y : EucSpace d)) ∂ν) =ᶠ[𝓝 x]
        fun x => ∫ y, F y • kernelDx Φ (x, (y : EucSpace d)) ∂ν :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz => (hH z hz).fderiv
    rw [euclLaplacian_eq_sum_fderiv_fderiv, hfd.fderiv_eq, (hG1 x hx).fderiv]
    let Lap : (EucSpace d →L[ℝ] EucSpace d →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ∑ i, (ContinuousLinearMap.apply ℝ ℝ (eucBasis d i)).comp
        (ContinuousLinearMap.apply ℝ (EucSpace d →L[ℝ] ℝ) (eucBasis d i))
    have hLap : ∀ M : EucSpace d →L[ℝ] EucSpace d →L[ℝ] ℝ, Lap M = ∑ i, M (eucBasis d i) (eucBasis d i) :=
      fun M => by simp [Lap]
    rw [← hLap, ← ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := ℝ) Lap
      (integrable_smul_kernel (V := EucSpace d →L[ℝ] EucSpace d →L[ℝ] ℝ) hD2 (hUW x hx) hF)]
    congr 1
    funext y
    rw [map_smul, hLap, smul_eq_mul, euclLaplacian_kernel_eq hW hΦ (hUW x hx y), mul_comm]

end Integral

/-! ### The Poisson integral -/

section PoissonIntegral

/-- The Poisson integral `h(x) = ⨍_{∂B} P(x, y) F(y) dS(y)` of `F : ∂B → ℝ` (65beea4 line 498). -/
noncomputable def poissonIntegral (F : sphere (0 : EucSpace d) 1 → ℝ) (x : EucSpace d) : ℝ :=
  ⨍ y, poissonKernel x (y : EucSpace d) * F y ∂unitSphereMeasure d

/-- The average is the integral against `(S(∂B))⁻¹ F`. -/
theorem poissonIntegral_eq_integral (F : sphere (0 : EucSpace d) 1 → ℝ) :
    poissonIntegral F = fun x =>
      ∫ y, poissonKernel x (y : EucSpace d) * (((unitSphereMeasure d).real univ)⁻¹ * F y) ∂unitSphereMeasure d := by
  funext x
  rw [poissonIntegral, average_eq, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext y
  ring

/-- Every point of `B` is off `∂B`: `(x, y) ∈ {x ≠ y}` for `x ∈ B`, `y ∈ ∂B`. -/
theorem mem_offDiag_of_mem_ball {x : EucSpace d} (hx : x ∈ ball (0 : EucSpace d) 1) (y : sphere (0 : EucSpace d) 1) :
    (x, (y : EucSpace d)) ∈ {p : EucSpace d × EucSpace d | p.1 ≠ p.2} :=
  ne_of_mem_ball_of_norm_eq_one hx (norm_eq_of_mem_sphere y)

/-- `h ∈ C²(B)` and `Δh = 0` in `B` (65beea4 lines 508-522): `P(·, y)` is harmonic for each `y ∈ ∂B`, and `h` may be
differentiated twice under the integral sign (`contDiffOn_integral_kernel` for the kernel `P` on `{x ≠ y}`). -/
theorem isHarmonicR_poissonIntegral {F : sphere (0 : EucSpace d) 1 → ℝ} (hF : Integrable F (unitSphereMeasure d)) :
    IsHarmonicR d (ball (0 : EucSpace d) 1) (poissonIntegral F) := by
  rw [poissonIntegral_eq_integral]
  obtain ⟨h2, hlap⟩ := contDiffOn_integral_kernel (Φ := fun p : EucSpace d × EucSpace d => poissonKernel p.1 p.2)
    isOpen_offDiag (contDiffOn_poissonKernel_uncurry 2) isOpen_ball (fun x hx y => mem_offDiag_of_mem_ball hx y)
    (hF.const_mul _)
  refine ⟨h2, fun x hx => ?_⟩
  rw [hlap x hx]
  have h0 : ∀ y : sphere (0 : EucSpace d) 1, euclLaplacian d (fun x' => poissonKernel x' (y : EucSpace d)) x = 0 :=
    fun y => euclLaplacian_poissonKernel_eq_zero (norm_eq_of_mem_sphere y) (mem_offDiag_of_mem_ball hx y)
  simp only [h0, zero_mul, integral_zero]

/-- The Poisson integral is harmonic in `B` (65beea4 line 522, "`h` is harmonic in `B` by Lemma `l.equivalentdefs`", the
bridge `isMVHarmonicOn_iff_isHarmonicR` of line 375). -/
theorem isMVHarmonicOn_poissonIntegral (hd : 1 ≤ d) {F : sphere (0 : EucSpace d) 1 → ℝ}
    (hF : Integrable F (unitSphereMeasure d)) : IsMVHarmonicOn (ball (0 : EucSpace d) 1) (poissonIntegral F) :=
  (isMVHarmonicOn_iff_isHarmonicR hd isOpen_ball).2 (isHarmonicR_poissonIntegral hF)

/-- `h₁(0) = 1`, since `P(0, y) = 1` for `y ∈ ∂B` (65beea4 line 524). -/
theorem poissonIntegral_one_zero (hd : 1 ≤ d) :
    poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) 0 = 1 := by
  have hpos := unitSphereMeasure_real_univ_pos hd
  haveI : NeZero (unitSphereMeasure d) := ⟨fun h => by simp [h] at hpos⟩
  have hP : ∀ y : sphere (0 : EucSpace d) 1, poissonKernel 0 (y : EucSpace d) * 1 = 1 := fun y => by
    rw [poissonKernel_zero_left (norm_eq_of_mem_sphere y), mul_one]
  unfold poissonIntegral
  simp only [hP]
  exact average_const _ 1

/-- `h₁` is spherically symmetric (65beea4 line 524): `h₁(Qx) = h₁(x)` for every orthogonal `Q`, since
`P(Qx, Qy) = P(x, y)` and `Q` preserves the surface measure. -/
theorem poissonIntegral_one_map (Q : EucSpace d ≃ₗᵢ[ℝ] EucSpace d) (x : EucSpace d) :
    poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) (Q x) =
      poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x := by
  unfold poissonIntegral
  rw [average_eq, average_eq]
  congr 1
  have h := (measurePreserving_sphereEquiv Q).integral_comp'
    (fun y : sphere (0 : EucSpace d) 1 => poissonKernel (Q x) (y : EucSpace d) * 1)
  simp only [sphereEquiv_apply, poissonKernel_map_linearIsometryEquiv] at h
  rw [← h]

/-- `h₁` is constant on each sphere `∂𝔹(0, r)` (65beea4 line 524). FILL: if `|x| = |x'|`, the reflection in the
hyperplane orthogonal to `x - x'` is an orthogonal map sending `x` to `x'` (Mathlib's `Submodule.reflection_sub`). -/
theorem poissonIntegral_one_eq_of_norm_eq {x x' : EucSpace d} (h : ‖x‖ = ‖x'‖) :
    poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x =
      poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x' := by
  rw [← Submodule.reflection_sub h, poissonIntegral_one_map]

/-- `h₁` is constant on `𝔹̄(0, r)` for `0 < r < 1` (65beea4 line 524): by the minimum principle
(`l.minimumprinciple`(a), `minimumPrinciple_attained`) applied on `𝔹(0, r)` to `h₁` and to `-h₁`, the minimum and the
maximum of `h₁` over `𝔹̄(0, r)` are attained on `∂𝔹(0, r)`, where `h₁` is constant. -/
theorem poissonIntegral_one_eq_on_closedBall (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {x : EucSpace d}
    (hx : ‖x‖ = r) {z : EucSpace d} (hz : z ∈ closedBall (0 : EucSpace d) r) :
    poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) z =
      poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x := by
  set h₁ := poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) with hh₁
  have hharm : IsMVHarmonicOn (ball (0 : EucSpace d) 1) h₁ := isMVHarmonicOn_poissonIntegral hd (integrable_const 1)
  have hcont : ContinuousOn h₁ (ball (0 : EucSpace d) 1) :=
    (isHarmonicR_poissonIntegral (integrable_const (1 : ℝ))).1.continuousOn
  have hcl : closure (ball (0 : EucSpace d) r) = closedBall 0 r := closure_ball 0 hr.ne'
  have hfr : frontier (ball (0 : EucSpace d) r) = sphere 0 r := frontier_ball 0 hr.ne'
  have hsub : closedBall (0 : EucSpace d) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hharm_r : IsMVHarmonicOn (ball (0 : EucSpace d) r) h₁ := fun z hz =>
    hharm z (ball_subset_ball hr1.le hz)
  have hne : (closure (ball (0 : EucSpace d) r)).Nonempty := ⟨0, by rw [hcl]; exact mem_closedBall_self hr.le⟩
  have hconst : ∀ y ∈ frontier (ball (0 : EucSpace d) r), h₁ y = h₁ x := fun y hy => by
    rw [hfr, mem_sphere_zero_iff_norm] at hy
    exact poissonIntegral_one_eq_of_norm_eq (hy.trans hx.symm)
  -- the minimum principle for `h₁`
  obtain ⟨y, hy, hymin⟩ := minimumPrinciple_attained hd isBounded_ball isOpen_ball
    (u := fun z => ((h₁ z : ℝ) : EReal)) (fun _ _ => EReal.coe_ne_bot _)
    (by rw [hcl]; exact (continuous_coe_real_ereal.comp_continuousOn (hcont.mono hsub)).lowerSemicontinuousOn)
    hharm_r.isSuperharmonicOn hne
  -- the minimum principle for `-h₁`
  obtain ⟨y', hy', hy'min⟩ := minimumPrinciple_attained hd isBounded_ball isOpen_ball
    (u := fun z => ((-h₁ z : ℝ) : EReal)) (fun _ _ => EReal.coe_ne_bot _)
    (by rw [hcl]; exact (continuous_coe_real_ereal.comp_continuousOn (hcont.mono hsub).neg).lowerSemicontinuousOn)
    hharm_r.neg.isSuperharmonicOn hne
  rw [hcl] at hymin hy'min
  have a1 := EReal.coe_le_coe_iff.1 (hymin z hz)
  have a2 := EReal.coe_le_coe_iff.1 (hy'min z hz)
  rw [hconst y hy] at a1
  rw [hconst y' hy'] at a2
  linarith

/-- `h₁ ≡ 1` in `B` (65beea4 line 524). -/
theorem poissonIntegral_one (hd : 1 ≤ d) {x : EucSpace d} (hx : x ∈ ball (0 : EucSpace d) 1) :
    poissonIntegral (fun _ : sphere (0 : EucSpace d) 1 => (1 : ℝ)) x = 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact poissonIntegral_one_zero hd
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hr1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  rw [← poissonIntegral_one_eq_on_closedBall hd hr hr1 rfl (mem_closedBall_self hr.le), poissonIntegral_one_zero hd]

/-- The integrand `P(x, ·) F` is integrable for `x ∈ B` (`P(x, ·)` is bounded on `∂B`). -/
theorem integrable_poissonKernel_mul {F : sphere (0 : EucSpace d) 1 → ℝ} (hF : Integrable F (unitSphereMeasure d))
    {x : EucSpace d} (hx : x ∈ ball (0 : EucSpace d) 1) :
    Integrable (fun y : sphere (0 : EucSpace d) 1 => poissonKernel x (y : EucSpace d) * F y) (unitSphereMeasure d) := by
  have h := integrable_smul_kernel (Ψ := fun p : EucSpace d × EucSpace d => poissonKernel p.1 p.2)
    (contDiffOn_poissonKernel_uncurry (d := d) 0).continuousOn (fun y => mem_offDiag_of_mem_ball hx y) hF
  refine h.congr (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul]
  ring

/-- The inequality of 65beea4 lines 527-534: for `x ∈ B` with `|x - y₀| < δ/2`, where `|F(y) - F(y₀)| ≤ ε` whenever
`|y - y₀| < δ`, `|h(x) - F(y₀)| ≤ ε + (1 - |x|²)(2/δ)^d ⨍ |F(y) - F(y₀)| dS(y)`. The book's proof: `h₁ ≡ 1` and the
positivity of `P` give `|h(x) - F(y₀)| ≤ ⨍ P(x, y)|F(y) - F(y₀)| dS(y)`; a point `y` with `|y - y₀| ≥ δ` has
`|x - y| ≥ δ/2`, so `P(x, y) ≤ (1 - |x|²)(2/δ)^d`. FILL: the split is pointwise,
`P(x, y)|F(y) - F(y₀)| ≤ ε P(x, y) + (1 - |x|²)(2/δ)^d |F(y) - F(y₀)|`, integrated against `dS` (mean of `P(x, ·)` is
one). -/
theorem abs_poissonIntegral_sub_le (hd : 1 ≤ d) {F : sphere (0 : EucSpace d) 1 → ℝ}
    (hF : Integrable F (unitSphereMeasure d)) {y₀ : sphere (0 : EucSpace d) 1} {x : EucSpace d}
    (hx : x ∈ ball (0 : EucSpace d) 1) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hFε : ∀ y : sphere (0 : EucSpace d) 1, dist y y₀ < δ → |F y - F y₀| ≤ ε)
    (hxy₀ : ‖x - (y₀ : EucSpace d)‖ < δ / 2) :
    |poissonIntegral F x - F y₀| ≤
      ε + (1 - ‖x‖ ^ 2) * (2 / δ) ^ d * ⨍ y, |F y - F y₀| ∂unitSphereMeasure d := by
  set μ := unitSphereMeasure d with hμ
  set c := (μ.real univ)⁻¹ with hc
  have hcpos : 0 < c := inv_pos.2 (unitSphereMeasure_real_univ_pos hd)
  set K := (1 - ‖x‖ ^ 2) * (2 / δ) ^ d with hK
  have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le
  have hK0 : 0 ≤ K := mul_nonneg (by nlinarith [norm_nonneg x]) (by positivity)
  have hP : Integrable (fun y : sphere (0 : EucSpace d) 1 => poissonKernel x (y : EucSpace d)) μ := by
    simpa using integrable_poissonKernel_mul (integrable_const (1 : ℝ)) hx
  have hPF := integrable_poissonKernel_mul hF hx
  have hPG := integrable_poissonKernel_mul (hF.sub (integrable_const (F y₀))) hx
  have hG : Integrable (fun y => |F y - F y₀|) μ := (hF.sub (integrable_const _)).abs
  -- `h₁(x) = 1`: the kernel has mean one
  have h1 : c * ∫ y, poissonKernel x (y : EucSpace d) ∂μ = 1 := by
    have h := poissonIntegral_one hd hx
    simpa only [poissonIntegral, average_eq, smul_eq_mul, mul_one] using h
  -- `h(x) - F(y₀) = ⨍ P(x, y)(F(y) - F(y₀)) dS(y)`
  have hdiff : poissonIntegral F x - F y₀ = c * ∫ y, poissonKernel x (y : EucSpace d) * (F y - F y₀) ∂μ := by
    have hsplit : ∫ y, poissonKernel x (y : EucSpace d) * (F y - F y₀) ∂μ =
        ∫ y, poissonKernel x (y : EucSpace d) * F y ∂μ - (∫ y, poissonKernel x (y : EucSpace d) ∂μ) * F y₀ := by
      rw [← integral_mul_const, ← integral_sub hPF (hP.mul_const _)]
      congr 1
      funext y
      ring
    rw [poissonIntegral, average_eq, smul_eq_mul, hsplit, mul_sub, ← mul_assoc, h1, one_mul]
  -- the pointwise bound
  have hpt : ∀ y : sphere (0 : EucSpace d) 1,
      |poissonKernel x (y : EucSpace d) * (F y - F y₀)| ≤ ε * poissonKernel x (y : EucSpace d) + K * |F y - F y₀| := by
    intro y
    have hPnn : 0 ≤ poissonKernel x (y : EucSpace d) := poissonKernel_nonneg hx1
    rw [abs_mul, abs_of_nonneg hPnn]
    by_cases hy : dist y y₀ < δ
    · have h := hFε y hy
      nlinarith [abs_nonneg (F y - F y₀)]
    · push Not at hy
      have hxy : δ / 2 ≤ ‖x - (y : EucSpace d)‖ := by
        rw [Subtype.dist_eq, dist_eq_norm] at hy
        have h := norm_sub_le_norm_sub_add_norm_sub (y : EucSpace d) x y₀
        rw [norm_sub_rev (y : EucSpace d) x] at h
        linarith
      have hPK := poissonKernel_le_of_half_le_norm_sub hδ hx1 hxy
      nlinarith [abs_nonneg (F y - F y₀)]
  calc |poissonIntegral F x - F y₀| = c * |∫ y, poissonKernel x (y : EucSpace d) * (F y - F y₀) ∂μ| := by
        rw [hdiff, abs_mul, abs_of_pos hcpos]
    _ ≤ c * ∫ y, (ε * poissonKernel x (y : EucSpace d) + K * |F y - F y₀|) ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ hcpos.le
        exact abs_integral_le_integral_abs.trans
          (integral_mono hPG.abs ((hP.const_mul ε).add (hG.const_mul K)) hpt)
    _ = ε * (c * ∫ y, poissonKernel x (y : EucSpace d) ∂μ) + K * (c * ∫ y, |F y - F y₀| ∂μ) := by
        rw [integral_add (hP.const_mul ε) (hG.const_mul K), integral_const_mul, integral_const_mul]
        ring
    _ = ε + K * ⨍ y, |F y - F y₀| ∂μ := by
        rw [h1, average_eq, smul_eq_mul]
        ring

/-- The boundary limit of `t.poisson` (65beea4 lines 526-535): if `F` is continuous at `y₀ ∈ ∂B`, then `h(x) → F(y₀)` as
`x → y₀` within `B`: `limsup |h(x) - F(y₀)| ≤ ε` since `1 - |x|² → 0`, and `ε` is arbitrary. -/
theorem tendsto_poissonIntegral (hd : 1 ≤ d) {F : sphere (0 : EucSpace d) 1 → ℝ}
    (hF : Integrable F (unitSphereMeasure d)) {y₀ : sphere (0 : EucSpace d) 1} (hcont : ContinuousAt F y₀) :
    Tendsto (poissonIntegral F) (𝓝[ball (0 : EucSpace d) 1] (y₀ : EucSpace d)) (𝓝 (F y₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (half_pos hε)
  set M := ⨍ y, |F y - F y₀| ∂unitSphereMeasure d with hM
  have hy₀ : ‖(y₀ : EucSpace d)‖ = 1 := norm_eq_of_mem_sphere y₀
  have hlim : Tendsto (fun x : EucSpace d => (1 - ‖x‖ ^ 2) * (2 / δ) ^ d * M) (𝓝 (y₀ : EucSpace d)) (𝓝 0) := by
    have hc : Continuous fun x : EucSpace d => (1 - ‖x‖ ^ 2) * (2 / δ) ^ d * M := by fun_prop
    simpa [hy₀] using hc.tendsto (y₀ : EucSpace d)
  have hev1 : ∀ᶠ x in 𝓝 (y₀ : EucSpace d), (1 - ‖x‖ ^ 2) * (2 / δ) ^ d * M < ε / 2 :=
    hlim.eventually_lt_const (half_pos hε)
  have hev2 : ∀ᶠ x in 𝓝 (y₀ : EucSpace d), ‖x - (y₀ : EucSpace d)‖ < δ / 2 := by
    filter_upwards [ball_mem_nhds (y₀ : EucSpace d) (half_pos hδ)] with x hx
    rwa [mem_ball, dist_eq_norm] at hx
  filter_upwards [nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hev2, self_mem_nhdsWithin] with x h1 h2 hx
  have hFε : ∀ y : sphere (0 : EucSpace d) 1, dist y y₀ < δ → |F y - F y₀| ≤ ε / 2 := fun y hy => by
    rw [← Real.dist_eq]
    exact (hFδ hy).le
  have h := abs_poissonIntegral_sub_le hd hF hx (half_pos hε).le hδ hFε h2
  rw [Real.dist_eq]
  linarith

/-- Theorem `t.poisson` (65beea4 lines 493-536), the Poisson integral formula: for `F : ∂B → ℝ` integrable for the surface
measure, `h(x) = ⨍_{∂B} P(x, y) F(y) dS(y)` is harmonic in `B = 𝔹(0, 1)`, and `h(x) → F(y₀)` as `x → y₀` within `B` at
every `y₀ ∈ ∂B` where `F` is continuous. -/
theorem poissonIntegralFormula (hd : 1 ≤ d) {F : sphere (0 : EucSpace d) 1 → ℝ}
    (hF : Integrable F (unitSphereMeasure d)) :
    IsMVHarmonicOn (ball (0 : EucSpace d) 1)
        (fun x => ⨍ y, poissonKernel x (y : EucSpace d) * F y ∂unitSphereMeasure d) ∧
      ∀ y₀ : sphere (0 : EucSpace d) 1, ContinuousAt F y₀ →
        Tendsto (fun x => ⨍ y, poissonKernel x (y : EucSpace d) * F y ∂unitSphereMeasure d)
          (𝓝[ball (0 : EucSpace d) 1] (y₀ : EucSpace d)) (𝓝 (F y₀)) :=
  ⟨isMVHarmonicOn_poissonIntegral hd hF, fun _ hc => tendsto_poissonIntegral hd hF hc⟩

end PoissonIntegral

end Poisson

end LaplacianGrowth.Continuum
