import LaplacianGrowth.Continuum.DistributionalSuper
import LaplacianGrowth.Continuum.AllBalls

/-!
# `x.mudonsker`: `μ`-harmonic functions are harmonic (`chapter-continuous-potential-theory.tex`, pin `65beea4`)

Exercise `x.mudonsker` (chapter line 2364): `μ` a probability measure on `ℝ^d` with compact support,
`∫ y_i y_j dμ = c δ_{ij}` (`c > 0`); a continuous `u` on `Ω` with `u(x) = ∫ u(x + r y) dμ(y)` whenever
`x + r · supp μ ⊂ Ω` is harmonic, and has the mean value property on every sphere. The proof is the book's
(`chapter-solutions.tex`, lines 536-572; the lines cited below are lines of that file).

* Lines 537-539 ("it suffices to show that `u` is harmonic, by Lemma `l.allballsmeanvalue`"): `mean_value_of_mu_mean`.
* Lines 539-548 (`F(s) = ∫_Ω u(z) ∫ ψ(z - s y) dμ(y) dz` for `|s|` small; the compact set `K` and `s₀`): `g0`,
  `bigF`, and the first lines of `integral_mul_laplacian_eq_zero` (there `K'` is the book's `K`, the closed
  `δ`-neighbourhood of `supp ψ`; the name `K` is taken by the compact set carrying `μ`).
* Lines 548-551 ("`u` is bounded on `K`, `ψ` and its derivatives are bounded, so by dominated convergence we may
  differentiate twice under the integral sign, and `F` is `C²` on `(-s₀, s₀)`"): `g1`, `g2`, `bigF1`, `bigF2`,
  `hasDerivAt_g0`, `hasDerivAt_g1` (the inner integral over `μ`), `hasDerivAt_outer`, `continuousAt_outer` (the outer
  integral over `Ω`, with the bound `M_u C 1_K`), `bigF_C2` (Mathlib's
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `continuousAt_of_dominated`, `continuous_of_dominated`). FILL: the derivatives of `s ↦ ψ(z - s y)`
  (`hasDerivAt_comp_line`), the bounds, and the vanishing of the inner integrals off `K` (`inner_eq_zero`).
* Lines 553-558 ("integrating `u(x) = ∫ u(x + s y) dμ(y)` against `ψ(x)`, Fubini's theorem and the substitution
  `z = x + s y` give `∫_Ω u ψ = F(s)`; at `s = 0` this is the definition of `F`, so `F` is constant on `[0, s₀)`, and
  continuity of `F''` gives `F''(0) = 0`"): `bigF_eq`, `setIntegral_shift`, `bigF_zero`, `eq_zero_of_const`. FILL: the
  points of `supp μ` lie in the compact set carrying `μ`.
* Lines 559-567 ("differentiating twice under the integral sign and using `∫ y_i y_j dμ = c δ_{ij}`,
  `0 = F''(0) = c ∫_Ω u Δψ`"): `bilin_expand`, `integral_bilin`, `bigF2_zero`. FILL:
  `∫_Ω u Δψ = ∫ u Δψ`, as `Δψ = 0` off `supp ψ ⊆ Ω`.
* Lines 568-571 ("both `u` and `-u` satisfy `(distributionalsuper)`, so by Theorem `t.distributionalsuper` they are both
  superharmonic, that is, `u` is harmonic"): `isMVHarmonicOn_of_mu_mean`, `isMVHarmonicOn_of_superharmonic` (FILL:
  superharmonic and subharmonic means equality in the mean value inequalities).
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Continuum.MuHarmonic

open LaplacianGrowth LaplacianGrowth.Continuum

variable {d : ℕ}

/-! ### Coordinates and the Laplacian -/

/-- `y = ∑ y_i 𝐞_i`. -/
theorem eq_sum (y : EucSpace d) : y = ∑ i, y i • eucBasis d i := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr y
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
  exact h.symm

/-- Line 563: `D²ψ(z)(y, y) = ∑_{i,j} y_i y_j ∂_i∂_jψ(z)`. -/
theorem bilin_expand (B : EucSpace d →L[ℝ] EucSpace d →L[ℝ] ℝ) (y : EucSpace d) :
    B y y = ∑ i, ∑ j, y i * y j * B (eucBasis d j) (eucBasis d i) := by
  conv_lhs => rw [eq_sum y]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- FILL (line 560): `y ↦ y_i y_j` is `μ`-integrable when `μ` is finite and carried by a ball. -/
theorem integrable_coord_mul {μ : Measure (EucSpace d)} [IsFiniteMeasure μ] {R : ℝ}
    (hR : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (i j : Fin d) : Integrable (fun y : EucSpace d => y i * y j) μ := by
  refine Integrable.of_bound ((continuous_coord i).mul (continuous_coord j)).aestronglyMeasurable (R * R)
    (hR.mono fun y hy => ?_)
  show ‖y i * y j‖ ≤ R * R
  rw [norm_mul]
  exact mul_le_mul ((PiLp.norm_apply_le y i).trans hy) ((PiLp.norm_apply_le y j).trans hy) (norm_nonneg _)
    ((norm_nonneg _).trans hy)

/-- Lines 560-565: `∫ D²ψ(z)(y, y) dμ(y) = c ∑_i ∂_i²ψ(z)`, from `∫ y_i y_j dμ = c δ_{ij}`. -/
theorem integral_bilin {μ : Measure (EucSpace d)} [IsFiniteMeasure μ] {R : ℝ} (hR : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    {c : ℝ} (hcov : ∀ i j : Fin d, ∫ y, y i * y j ∂μ = if i = j then c else 0)
    (B : EucSpace d →L[ℝ] EucSpace d →L[ℝ] ℝ) :
    ∫ y, B y y ∂μ = c * ∑ i, B (eucBasis d i) (eucBasis d i) := by
  have hint : ∀ i j : Fin d,
      Integrable (fun y : EucSpace d => y i * y j * B (eucBasis d j) (eucBasis d i)) μ :=
    fun i j => (integrable_coord_mul hR i j).mul_const _
  have e : (fun y : EucSpace d => B y y) =
      fun y => ∑ i, ∑ j, y i * y j * B (eucBasis d j) (eucBasis d i) := funext (bilin_expand B)
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  simp only [integral_mul_const, hcov, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- `D²ψ = 0` off the support of `ψ`. -/
theorem fderiv_fderiv_eq_zero {ψ : EucSpace d → ℝ} {z : EucSpace d} (hz : z ∉ tsupport ψ) :
    fderiv ℝ (fderiv ℝ ψ) z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))

/-! ### Derivatives along lines -/

theorem hasDerivAt_line (z y : EucSpace d) (s : ℝ) : HasDerivAt (fun t : ℝ => z - t • y) (-y) s := by
  have h := ((hasDerivAt_id' s).smul_const y).const_sub z
  rw [one_smul] at h
  exact h

/-- FILL (line 550): `d/ds G(z - s y) = -DG(z - s y) y`. -/
theorem hasDerivAt_comp_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : EucSpace d → F}
    (hG : Differentiable ℝ G) (z y : EucSpace d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => G (z - t • y)) (-(fderiv ℝ G (z - s • y) y)) s := by
  have h := (hG (z - s • y)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line z y s)
  rw [map_neg] at h
  exact h

/-- The smoothness of `ψ ∈ C^∞` used below. -/
theorem diff_facts {ψ : EucSpace d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) :
    Differentiable ℝ ψ ∧ Differentiable ℝ (fderiv ℝ ψ) ∧ Continuous (fderiv ℝ ψ) ∧
      Continuous (fderiv ℝ (fderiv ℝ ψ)) := by
  obtain ⟨h1, h2⟩ := contDiff_infty_iff_fderiv.1 hψ
  obtain ⟨h3, h4⟩ := contDiff_infty_iff_fderiv.1 h2
  exact ⟨h1, h3, h2.continuous, h4.continuous⟩

theorem exists_bound {F : Type*} [NormedAddCommGroup F] {g : EucSpace d → F} (hg : Continuous g)
    (hgs : HasCompactSupport g) : ∃ M, 0 ≤ M ∧ ∀ w, ‖g w‖ ≤ M := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgs
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- Line 549 ("`ψ` and its derivatives are bounded"): a continuous function vanishing off the compact support of `ψ`
is bounded. -/
theorem exists_bound_of_tsupport {F : Type*} [NormedAddCommGroup F] {g : EucSpace d → F} {ψ : EucSpace d → ℝ}
    (hg : Continuous g) (hψs : HasCompactSupport ψ) (h0 : ∀ w, w ∉ tsupport ψ → g w = 0) :
    ∃ M, 0 ≤ M ∧ ∀ w, ‖g w‖ ≤ M := by
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport ψ) from hψs).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw : w ∈ tsupport ψ
  · exact (hM w hw).trans (le_max_left _ _)
  · rw [h0 w hw, norm_zero]
    exact le_max_right _ _

theorem fderiv_eq_zero {ψ : EucSpace d → ℝ} {z : EucSpace d} (hz : z ∉ tsupport ψ) : fderiv ℝ ψ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)

theorem exists_bound_fderiv {ψ : EucSpace d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψs : HasCompactSupport ψ) : ∃ M, 0 ≤ M ∧ ∀ w, ‖fderiv ℝ ψ w‖ ≤ M :=
  exists_bound_of_tsupport (diff_facts hψ).2.2.1 hψs fun _ hw => fderiv_eq_zero hw

theorem exists_bound_fderiv_fderiv {ψ : EucSpace d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψs : HasCompactSupport ψ) : ∃ M, 0 ≤ M ∧ ∀ w, ‖fderiv ℝ (fderiv ℝ ψ) w‖ ≤ M :=
  exists_bound_of_tsupport (F := EucSpace d →L[ℝ] EucSpace d →L[ℝ] ℝ) (g := fderiv ℝ (fderiv ℝ ψ))
    (diff_facts hψ).2.2.2 hψs fun _ hw => fderiv_fderiv_eq_zero hw

/-- Lines 557-558 ("`F` is constant on `[0, s₀)`, and continuity of `F''` gives `F''(0) = 0`"): if `F` is `C²` on
`(-s₀, s₀)` and constant on `[0, s₀)`, then `F''(0) = 0`. FILL: `F' = 0`, then `F'' = 0` on `(0, s₀)`, and the limit
at `0⁺` by continuity of `F''` at `0`. -/
theorem eq_zero_of_const {F F1 F2 : ℝ → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hF : ∀ s ∈ Set.Ioo (-s₀) s₀, HasDerivAt F (F1 s) s) (hF1 : ∀ s ∈ Set.Ioo (-s₀) s₀, HasDerivAt F1 (F2 s) s)
    (hc : ∀ s, 0 < s → s < s₀ → F s = F 0) (h2 : ContinuousAt F2 0) : F2 0 = 0 := by
  have hF1z : ∀ s, 0 < s → s < s₀ → F1 s = 0 := by
    intro s h1 h1'
    have hev : F =ᶠ[𝓝 s] fun _ => F 0 := by
      filter_upwards [Ioo_mem_nhds h1 h1'] with t ht
      exact hc t ht.1 ht.2
    exact (hF s ⟨by linarith, h1'⟩).unique ((hasDerivAt_const s (F 0)).congr_of_eventuallyEq hev)
  have hF2z : ∀ s, 0 < s → s < s₀ → F2 s = 0 := by
    intro s h1 h1'
    have hev : F1 =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds h1 h1'] with t ht
      exact hF1z t ht.1 ht.2
    exact (hF1 s ⟨by linarith, h1'⟩).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
  have ht : Tendsto F2 (𝓝[>] 0) (𝓝 (F2 0)) := h2.tendsto.mono_left nhdsWithin_le_nhds
  have hev : F2 =ᶠ[𝓝[>] 0] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hs₀] with t ht
    exact hF2z t ht.1 ht.2
  exact tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds

/-- FILL (line 571): a continuous function which is superharmonic and whose negative is superharmonic is harmonic
(both mean value inequalities hold on the balls of a common neighbourhood). -/
theorem isMVHarmonicOn_of_superharmonic {Ω : Set (EucSpace d)} {u : EucSpace d → ℝ}
    (h1 : IsSuperharmonicOn Ω (fun y => (u y : EReal)))
    (h2 : IsSuperharmonicOn Ω (fun y => ((-u y : ℝ) : EReal))) : IsMVHarmonicOn Ω u := by
  intro x hx
  obtain ⟨W₁, hW₁, hL₁, hm₁⟩ := h1.2 x hx
  obtain ⟨W₂, hW₂, -, hm₂⟩ := h2.2 x hx
  refine ⟨W₁ ∩ W₂, Filter.inter_mem hW₁ hW₂, ?_, fun y r hr hsub => ?_⟩
  · have h := hL₁.2.mono_set (Set.inter_subset_left (t := W₂))
    simpa only [EReal.toReal_coe] using h
  · have a := hm₁ y r hr (hsub.trans Set.inter_subset_left)
    have b := hm₂ y r hr (hsub.trans Set.inter_subset_right)
    simp only [eBallAvg, EReal.toReal_coe] at a b
    rw [EReal.coe_le_coe_iff] at a b
    rw [average_neg] at b
    exact le_antisymm (by linarith) a

/-! ### The inner integrals `∫ k(z - s y, y) dμ(y)` (lines 542, 548-551) -/

/-- FILL (line 550): the inner integral `(s, z) ↦ ∫ k(z - s y, y) dμ(y)` of a continuous kernel `k`, bounded for
`μ`-almost every `y`, is continuous (dominated convergence). -/
theorem continuous_inner {μ : Measure (EucSpace d)} [IsFiniteMeasure μ] {k : EucSpace d → EucSpace d → ℝ}
    (hk : Continuous fun p : EucSpace d × EucSpace d => k p.1 p.2) {C : ℝ} (hC : ∀ᵐ y ∂μ, ∀ w, ‖k w y‖ ≤ C) :
    Continuous fun q : ℝ × EucSpace d => ∫ y, k (q.2 - q.1 • y) y ∂μ := by
  have hm : ∀ q : ℝ × EucSpace d, Continuous fun y : EucSpace d => k (q.2 - q.1 • y) y := fun q =>
    hk.comp ((continuous_const.sub (continuous_id.const_smul q.1)).prodMk continuous_id)
  exact continuous_of_dominated (F := fun q y => k (q.2 - q.1 • y) y) (bound := fun _ => C)
    (fun q => (hm q).aestronglyMeasurable) (fun q => hC.mono fun y hy => hy _) (integrable_const C)
    (Eventually.of_forall fun y =>
      hk.comp ((continuous_snd.sub (continuous_fst.smul continuous_const)).prodMk continuous_const))

/-- Line 549: the inner integral is bounded by the bound of its kernel (`μ` is a probability measure). -/
theorem norm_inner_le {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] {k : EucSpace d → EucSpace d → ℝ}
    {C : ℝ} (hC : ∀ᵐ y ∂μ, ∀ w, ‖k w y‖ ≤ C) (s : ℝ) (z : EucSpace d) : ‖∫ y, k (z - s • y) y ∂μ‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => k (z - s • y) y) (hC.mono fun y hy => hy _)
  rwa [probReal_univ, mul_one] at h

/-- Lines 546-548: the inner integral vanishes when `z - s y` lies off `supp ψ` for `μ`-almost every `y` and the
kernel vanishes off `supp ψ`. -/
theorem inner_eq_zero {μ : Measure (EucSpace d)} {k : EucSpace d → EucSpace d → ℝ} {ψ : EucSpace d → ℝ}
    (hk0 : ∀ w y, w ∉ tsupport ψ → k w y = 0) {s : ℝ} {z : EucSpace d}
    (h : ∀ᵐ y ∂μ, z - s • y ∉ tsupport ψ) : ∫ y, k (z - s • y) y ∂μ = 0 :=
  integral_eq_zero_of_ae (h.mono fun _ hy => hk0 _ _ hy)

theorem norm_k1_le {ψ : EucSpace d → ℝ} {M R : ℝ} (hM0 : 0 ≤ M) (hM : ∀ w, ‖fderiv ℝ ψ w‖ ≤ M)
    (w y : EucSpace d) (hy : ‖y‖ ≤ R) : ‖-(fderiv ℝ ψ w y)‖ ≤ M * R := by
  rw [norm_neg]
  exact ((fderiv ℝ ψ w).le_opNorm y).trans (mul_le_mul (hM w) hy (norm_nonneg _) hM0)

theorem norm_k2_le {ψ : EucSpace d → ℝ} {M R : ℝ} (hM0 : 0 ≤ M) (hR0 : 0 ≤ R)
    (hM : ∀ w, ‖fderiv ℝ (fderiv ℝ ψ) w‖ ≤ M) (w y : EucSpace d) (hy : ‖y‖ ≤ R) :
    ‖fderiv ℝ (fderiv ℝ ψ) w y y‖ ≤ M * R * R := by
  have h1 := (fderiv ℝ (fderiv ℝ ψ) w y).le_opNorm y
  have h2 := (fderiv ℝ (fderiv ℝ ψ) w).le_opNorm y
  have h3 : ‖fderiv ℝ (fderiv ℝ ψ) w‖ * ‖y‖ ≤ M * R := mul_le_mul (hM w) hy (norm_nonneg _) hM0
  exact h1.trans (mul_le_mul (h2.trans h3) hy (norm_nonneg _) (mul_nonneg hM0 hR0))

/-! ### The function `F` and its derivatives (lines 539-551) -/

/-- Line 542: the inner integral `∫ ψ(z - s y) dμ(y)` of `F(s)`. -/
noncomputable def g0 (μ : Measure (EucSpace d)) (ψ : EucSpace d → ℝ) (s : ℝ) (z : EucSpace d) : ℝ :=
  ∫ y, ψ (z - s • y) ∂μ

/-- Line 550: its `s`-derivative `∫ -Dψ(z - s y) y dμ(y)`. -/
noncomputable def g1 (μ : Measure (EucSpace d)) (ψ : EucSpace d → ℝ) (s : ℝ) (z : EucSpace d) : ℝ :=
  ∫ y, -(fderiv ℝ ψ (z - s • y) y) ∂μ

/-- Line 550: its second `s`-derivative `∫ D²ψ(z - s y)(y, y) dμ(y)`. -/
noncomputable def g2 (μ : Measure (EucSpace d)) (ψ : EucSpace d → ℝ) (s : ℝ) (z : EucSpace d) : ℝ :=
  ∫ y, fderiv ℝ (fderiv ℝ ψ) (z - s • y) y y ∂μ

/-- Lines 541-545: `F(s) = ∫_Ω u(z) ∫ ψ(z - s y) dμ(y) dz` (`ψ` extended by zero to `ℝ^d`; the formula is used for
`|s| < s₀`). -/
noncomputable def bigF (μ : Measure (EucSpace d)) (Ω : Set (EucSpace d)) (u ψ : EucSpace d → ℝ) (s : ℝ) : ℝ :=
  ∫ z in Ω, u z * g0 μ ψ s z

/-- Line 550: `F'(s) = ∫_Ω u(z) ∫ -Dψ(z - s y) y dμ(y) dz`. -/
noncomputable def bigF1 (μ : Measure (EucSpace d)) (Ω : Set (EucSpace d)) (u ψ : EucSpace d → ℝ) (s : ℝ) : ℝ :=
  ∫ z in Ω, u z * g1 μ ψ s z

/-- Line 550: `F''(s) = ∫_Ω u(z) ∫ D²ψ(z - s y)(y, y) dμ(y) dz`. -/
noncomputable def bigF2 (μ : Measure (EucSpace d)) (Ω : Set (EucSpace d)) (u ψ : EucSpace d → ℝ) (s : ℝ) : ℝ :=
  ∫ z in Ω, u z * g2 μ ψ s z

/-- Line 550: differentiation under the inner integral, `∂_s ∫ ψ(z - s y) dμ(y) = ∫ -Dψ(z - s y) y dμ(y)`, by
dominated convergence (`|Dψ(z - s y) y| ≤ sup |Dψ| R` for `|y| ≤ R`). -/
theorem hasDerivAt_g0 {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] {ψ : EucSpace d → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψs : HasCompactSupport ψ) {R : ℝ} (hR : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (s : ℝ) (z : EucSpace d) : HasDerivAt (fun t => g0 μ ψ t z) (g1 μ ψ s z) s := by
  obtain ⟨hd0, -, hc1, -⟩ := diff_facts hψ
  obtain ⟨M0, -, hM0⟩ := exists_bound hψ.continuous hψs
  obtain ⟨M1, hM10, hM1⟩ := exists_bound_fderiv hψ hψs
  have hl : ∀ t : ℝ, Continuous fun y : EucSpace d => z - t • y := fun t =>
    continuous_const.sub (continuous_id.const_smul t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun t y => ψ (z - t • y))
    (F' := fun t y => -(fderiv ℝ ψ (z - t • y) y)) (bound := fun _ => M1 * R) Filter.univ_mem
    (Eventually.of_forall fun t => (hψ.continuous.comp (hl t)).aestronglyMeasurable)
    ((integrable_const M0).mono' (hψ.continuous.comp (hl s)).aestronglyMeasurable
      (Eventually.of_forall fun y => hM0 _))
    (((hc1.comp (hl s)).clm_apply continuous_id).neg.aestronglyMeasurable)
    (hR.mono fun y hy t _ => norm_k1_le hM10 hM1 _ y hy) (integrable_const _)
    (Eventually.of_forall fun y t _ => hasDerivAt_comp_line hd0 z y t)).2

/-- Line 550: the second differentiation under the inner integral, `∂_s ∫ -Dψ(z - s y) y dμ(y) =
∫ D²ψ(z - s y)(y, y) dμ(y)`, by dominated convergence. -/
theorem hasDerivAt_g1 {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] {ψ : EucSpace d → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψs : HasCompactSupport ψ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (s : ℝ) (z : EucSpace d) : HasDerivAt (fun t => g1 μ ψ t z) (g2 μ ψ s z) s := by
  obtain ⟨-, hd1, hc1, hc2⟩ := diff_facts hψ
  obtain ⟨M1, hM10, hM1⟩ := exists_bound_fderiv hψ hψs
  obtain ⟨M2, hM20, hM2⟩ := exists_bound_fderiv_fderiv hψ hψs
  have hl : ∀ t : ℝ, Continuous fun y : EucSpace d => z - t • y := fun t =>
    continuous_const.sub (continuous_id.const_smul t)
  have hder : ∀ (y : EucSpace d) (t : ℝ),
      HasDerivAt (fun t' => -(fderiv ℝ ψ (z - t' • y) y)) (fderiv ℝ (fderiv ℝ ψ) (z - t • y) y y) t := by
    intro y t
    have h := (hasDerivAt_comp_line hd1 z y t).clm_apply (hasDerivAt_const t y)
    exact h.neg.congr_deriv (by simp)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun t y => -(fderiv ℝ ψ (z - t • y) y))
    (F' := fun t y => fderiv ℝ (fderiv ℝ ψ) (z - t • y) y y) (bound := fun _ => M2 * R * R) Filter.univ_mem
    (Eventually.of_forall fun t => ((hc1.comp (hl t)).clm_apply continuous_id).neg.aestronglyMeasurable)
    ((integrable_const (M1 * R)).mono' ((hc1.comp (hl s)).clm_apply continuous_id).neg.aestronglyMeasurable
      (hR.mono fun y hy => norm_k1_le hM10 hM1 _ y hy))
    (((hc2.comp (hl s)).clm_apply continuous_id).clm_apply continuous_id).aestronglyMeasurable
    (hR.mono fun y hy t _ => norm_k2_le hM20 hR0 hM2 _ y hy) (integrable_const _)
    (Eventually.of_forall fun y t _ => hder y t)).2

/-- Line 549 ("`u` is bounded on `K`"): with `‖u‖ ≤ M_u` on `K`, `|u(z) a| ≤ M_u C 1_K(z)` whenever `|a| ≤ C` and
`a = 0` off `K`. -/
theorem norm_mul_le_indicator {K' : Set (EucSpace d)} {u : EucSpace d → ℝ} {Mu C : ℝ} (hMu0 : 0 ≤ Mu)
    (hMu : ∀ z ∈ K', ‖u z‖ ≤ Mu) {z : EucSpace d} {a : ℝ} (ha : ‖a‖ ≤ C) (h0 : z ∉ K' → a = 0) :
    ‖u z * a‖ ≤ K'.indicator (fun _ => Mu * C) z := by
  by_cases hz : z ∈ K'
  · rw [Set.indicator_of_mem hz, norm_mul]
    exact mul_le_mul (hMu z hz) ha (norm_nonneg _) hMu0
  · rw [Set.indicator_of_notMem hz, h0 hz, mul_zero, norm_zero]

theorem integrable_indicator_const {Ω K' : Set (EucSpace d)} (hK' : IsCompact K') (C : ℝ) :
    Integrable (K'.indicator fun _ => C) ((volume : Measure (EucSpace d)).restrict Ω) :=
  ((integrable_indicator_iff hK'.measurableSet).2 (integrableOn_const hK'.measure_lt_top.ne)).restrict

/-- Line 549: `z ↦ u(z) G(z)` is integrable on `Ω` when `G` is continuous, bounded and vanishes off the compact
`K ⊆ Ω` on which `u` is bounded. -/
theorem integrable_mul_outer {Ω K' : Set (EucSpace d)} (hΩ : IsOpen Ω) (hK' : IsCompact K')
    {u : EucSpace d → ℝ} (hu : ContinuousOn u Ω) {Mu : ℝ} (hMu0 : 0 ≤ Mu) (hMu : ∀ z ∈ K', ‖u z‖ ≤ Mu)
    {G : EucSpace d → ℝ} (hG : Continuous G) {C : ℝ} (hGC : ∀ z, ‖G z‖ ≤ C) (hG0 : ∀ z ∉ K', G z = 0) :
    Integrable (fun z => u z * G z) ((volume : Measure (EucSpace d)).restrict Ω) :=
  (integrable_indicator_const hK' (Mu * C)).mono'
    ((hu.aestronglyMeasurable hΩ.measurableSet).mul hG.aestronglyMeasurable)
    (Eventually.of_forall fun z => norm_mul_le_indicator hMu0 hMu (hGC z) (hG0 z))

/-- Lines 548-551: differentiation under the outer integral over `Ω`, for `|s| < s₀`, by dominated convergence (the
derivative of the integrand is bounded by `M_u C' 1_K`). -/
theorem hasDerivAt_outer {Ω K' : Set (EucSpace d)} (hΩ : IsOpen Ω) (hK' : IsCompact K')
    {u : EucSpace d → ℝ} (hu : ContinuousOn u Ω) {Mu : ℝ} (hMu0 : 0 ≤ Mu) (hMu : ∀ z ∈ K', ‖u z‖ ≤ Mu)
    {G G' : ℝ → EucSpace d → ℝ} {s₀ s : ℝ} (hs : s ∈ Set.Ioo (-s₀) s₀) (hGc : ∀ t, Continuous (G t))
    (hG'c : ∀ t, Continuous (G' t)) {C C' : ℝ} (hGC : ∀ t z, ‖G t z‖ ≤ C) (hG'C : ∀ t z, ‖G' t z‖ ≤ C')
    (hG0 : ∀ t ∈ Set.Ioo (-s₀) s₀, ∀ z ∉ K', G t z = 0) (hG'0 : ∀ t ∈ Set.Ioo (-s₀) s₀, ∀ z ∉ K', G' t z = 0)
    (hder : ∀ t z, HasDerivAt (fun t' => G t' z) (G' t z) t) :
    HasDerivAt (fun t => ∫ z in Ω, u z * G t z) (∫ z in Ω, u z * G' s z) s :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t z => u z * G t z)
    (F' := fun t z => u z * G' t z) (bound := K'.indicator fun _ => Mu * C') (Ioo_mem_nhds hs.1 hs.2)
    (Eventually.of_forall fun t => (hu.aestronglyMeasurable hΩ.measurableSet).mul (hGc t).aestronglyMeasurable)
    (integrable_mul_outer hΩ hK' hu hMu0 hMu (hGc s) (hGC s) (hG0 s hs))
    ((hu.aestronglyMeasurable hΩ.measurableSet).mul (hG'c s).aestronglyMeasurable)
    (Eventually.of_forall fun z t ht => norm_mul_le_indicator hMu0 hMu (hG'C t z) (hG'0 t ht z))
    (integrable_indicator_const hK' _) (Eventually.of_forall fun z t _ => (hder t z).const_mul (u z))).2

/-- Line 551: continuity under the outer integral over `Ω` at every `|s| < s₀`, by dominated convergence. -/
theorem continuousAt_outer {Ω K' : Set (EucSpace d)} (hΩ : IsOpen Ω) (hK' : IsCompact K')
    {u : EucSpace d → ℝ} (hu : ContinuousOn u Ω) {Mu : ℝ} (hMu0 : 0 ≤ Mu) (hMu : ∀ z ∈ K', ‖u z‖ ≤ Mu)
    {G : ℝ → EucSpace d → ℝ} {s₀ s : ℝ} (hs : s ∈ Set.Ioo (-s₀) s₀)
    (hGc : Continuous fun q : ℝ × EucSpace d => G q.1 q.2) {C : ℝ} (hGC : ∀ t z, ‖G t z‖ ≤ C)
    (hG0 : ∀ t ∈ Set.Ioo (-s₀) s₀, ∀ z ∉ K', G t z = 0) :
    ContinuousAt (fun t => ∫ z in Ω, u z * G t z) s :=
  continuousAt_of_dominated (F := fun t z => u z * G t z) (bound := K'.indicator fun _ => Mu * C)
    (Eventually.of_forall fun t => (hu.aestronglyMeasurable hΩ.measurableSet).mul
      (hGc.comp (Continuous.prodMk_right t)).aestronglyMeasurable)
    (eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun t ht =>
      Eventually.of_forall fun z => norm_mul_le_indicator hMu0 hMu (hGC t z) (hG0 t ht z))
    (integrable_indicator_const hK' _)
    (Eventually.of_forall fun z => (continuous_const.mul (hGc.comp (Continuous.prodMk_left z))).continuousAt)

/-- Lines 548-551 ("by the dominated convergence theorem we may differentiate twice under the integral sign, and `F`
is `C²` on `(-s₀, s₀)`"): `F' = F1` and `F'' = F2` on `(-s₀, s₀)`, and `F''` is continuous at every point of
`(-s₀, s₀)`. Here `K` (`K'` below) is the compact subset of `Ω` off which `ψ(· - s y)` vanishes for `y ∈ supp μ`,
`|s| < s₀` (lines 546-548), `u` is bounded on it, and `|y| ≤ R` on `supp μ`. -/
theorem bigF_C2 {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] {Ω K' : Set (EucSpace d)} (hΩ : IsOpen Ω)
    (hK' : IsCompact K') {u : EucSpace d → ℝ} (hu : ContinuousOn u Ω) {Mu : ℝ} (hMu0 : 0 ≤ Mu)
    (hMu : ∀ z ∈ K', ‖u z‖ ≤ Mu) {ψ : EucSpace d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψs : HasCompactSupport ψ) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ᵐ y ∂μ, ‖y‖ ≤ R) {s₀ : ℝ}
    (hvan : ∀ t ∈ Set.Ioo (-s₀) s₀, ∀ z ∉ K', ∀ᵐ y ∂μ, z - t • y ∉ tsupport ψ) :
    (∀ s ∈ Set.Ioo (-s₀) s₀, HasDerivAt (bigF μ Ω u ψ) (bigF1 μ Ω u ψ s) s) ∧
      (∀ s ∈ Set.Ioo (-s₀) s₀, HasDerivAt (bigF1 μ Ω u ψ) (bigF2 μ Ω u ψ s) s) ∧
      (∀ s ∈ Set.Ioo (-s₀) s₀, ContinuousAt (bigF2 μ Ω u ψ) s) := by
  obtain ⟨-, -, hc1, hc2⟩ := diff_facts hψ
  obtain ⟨M0, -, hM0⟩ := exists_bound hψ.continuous hψs
  obtain ⟨M1, hM10, hM1⟩ := exists_bound_fderiv hψ hψs
  obtain ⟨M2, hM20, hM2⟩ := exists_bound_fderiv_fderiv hψ hψs
  have b0 : ∀ᵐ y ∂μ, ∀ w, ‖ψ w‖ ≤ M0 := Eventually.of_forall fun _ w => hM0 w
  have b1 : ∀ᵐ y ∂μ, ∀ w, ‖-(fderiv ℝ ψ w y)‖ ≤ M1 * R := hR.mono fun y hy w => norm_k1_le hM10 hM1 w y hy
  have b2 : ∀ᵐ y ∂μ, ∀ w, ‖fderiv ℝ (fderiv ℝ ψ) w y y‖ ≤ M2 * R * R :=
    hR.mono fun y hy w => norm_k2_le hM20 hR0 hM2 w y hy
  have c0 : Continuous fun q : ℝ × EucSpace d => g0 μ ψ q.1 q.2 :=
    continuous_inner (k := fun w _ => ψ w) (hψ.continuous.comp continuous_fst) b0
  have c1 : Continuous fun q : ℝ × EucSpace d => g1 μ ψ q.1 q.2 :=
    continuous_inner (k := fun w y => -(fderiv ℝ ψ w y)) ((hc1.comp continuous_fst).clm_apply continuous_snd).neg b1
  have c2 : Continuous fun q : ℝ × EucSpace d => g2 μ ψ q.1 q.2 :=
    continuous_inner (k := fun w y => fderiv ℝ (fderiv ℝ ψ) w y y)
      (((hc2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd) b2
  have v0 : ∀ t ∈ Set.Ioo (-s₀) s₀, ∀ z ∉ K', g0 μ ψ t z = 0 := fun t ht z hz =>
    inner_eq_zero (k := fun w _ => ψ w) (fun w _ hw => image_eq_zero_of_notMem_tsupport hw) (hvan t ht z hz)
  have v1 : ∀ t ∈ Set.Ioo (-s₀) s₀, ∀ z ∉ K', g1 μ ψ t z = 0 := fun t ht z hz =>
    inner_eq_zero (k := fun w y => -(fderiv ℝ ψ w y))
      (fun w y hw => by simp [fderiv_eq_zero hw]) (hvan t ht z hz)
  have v2 : ∀ t ∈ Set.Ioo (-s₀) s₀, ∀ z ∉ K', g2 μ ψ t z = 0 := fun t ht z hz =>
    inner_eq_zero (k := fun w y => fderiv ℝ (fderiv ℝ ψ) w y y)
      (fun w y hw => by simp [fderiv_fderiv_eq_zero hw])
      (hvan t ht z hz)
  have slice : ∀ {G : ℝ → EucSpace d → ℝ}, (Continuous fun q : ℝ × EucSpace d => G q.1 q.2) →
      ∀ t, Continuous (G t) := fun hG t => hG.comp (Continuous.prodMk_right t)
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact hasDerivAt_outer hΩ hK' hu hMu0 hMu hs (slice c0) (slice c1)
      (fun t z => norm_inner_le (k := fun w _ => ψ w) b0 t z)
      (fun t z => norm_inner_le (k := fun w y => -(fderiv ℝ ψ w y)) b1 t z) v0 v1
      (fun t z => hasDerivAt_g0 hψ hψs hR t z)
  · exact hasDerivAt_outer hΩ hK' hu hMu0 hMu hs (slice c1) (slice c2)
      (fun t z => norm_inner_le (k := fun w y => -(fderiv ℝ ψ w y)) b1 t z)
      (fun t z => norm_inner_le (k := fun w y => fderiv ℝ (fderiv ℝ ψ) w y y) b2 t z) v1 v2
      (fun t z => hasDerivAt_g1 hψ hψs hR0 hR t z)
  · exact continuousAt_outer hΩ hK' hu hMu0 hMu hs c2
      (fun t z => norm_inner_le (k := fun w y => fderiv ℝ (fderiv ℝ ψ) w y y) b2 t z) v2

/-- Line 557 ("at `s = 0` this is the definition of `F`"): `F(0) = ∫_Ω u ψ`, as `μ` is a probability measure. -/
theorem bigF_zero {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] (Ω : Set (EucSpace d))
    (u ψ : EucSpace d → ℝ) : bigF μ Ω u ψ 0 = ∫ z in Ω, u z * ψ z := by
  simp [bigF, g0]

/-- Line 556 (the substitution `z = x + s y`, here `v = s y`): `∫_Ω u(z) ψ(z - v) dz = ∫_Ω u(x + v) ψ(x) dx` when
`x` and `x + v` lie in `Ω` wherever `ψ(x) ≠ 0`. -/
theorem setIntegral_shift {Ω : Set (EucSpace d)} (hΩ : MeasurableSet Ω) {u ψ : EucSpace d → ℝ} {v : EucSpace d}
    (h : ∀ x, ψ x ≠ 0 → x ∈ Ω ∧ x + v ∈ Ω) :
    ∫ z in Ω, u z * ψ (z - v) = ∫ x in Ω, u (x + v) * ψ x := by
  have e := integral_add_right_eq_self (μ := (volume : Measure (EucSpace d)))
    (Ω.indicator fun z => u z * ψ (z - v)) v
  rw [← integral_indicator hΩ, ← integral_indicator hΩ, ← e]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : ψ x = 0
  · classical
    simp only [Set.indicator_apply, add_sub_cancel_right, hx, mul_zero, ite_self]
  · simp only [Set.indicator_of_mem (h x hx).1, Set.indicator_of_mem (h x hx).2, add_sub_cancel_right]

/-- Lines 553-557: for `0 < s < s₀`, integrating `u(x) = ∫ u(x + s y) dμ(y)` against `ψ(x)`, Fubini's theorem and
the substitution `z = x + s y` give `∫_Ω u ψ = F(s)`. The hypotheses: `μ` is carried by `K`, `x + s y ∈ K'` for
`x ∈ supp ψ` and `y ∈ K` (lines 546-548), and the identity holds wherever `ψ(x) ≠ 0`. FILL: the integrability needed
for Fubini's theorem (`u` is bounded on `K'`), and the measurability of `(x, y) ↦ u(x + s y)` through `1_Ω u`. -/
theorem bigF_eq {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] {K : Set (EucSpace d)}
    (hKae : ∀ᵐ y ∂μ, y ∈ K) {Ω K' : Set (EucSpace d)} (hΩ : IsOpen Ω) (hK' : IsCompact K') (hK'Ω : K' ⊆ Ω)
    {u : EucSpace d → ℝ} (hu : ContinuousOn u Ω) {Mu : ℝ} (hMu0 : 0 ≤ Mu) (hMu : ∀ z ∈ K', ‖u z‖ ≤ Mu)
    {ψ : EucSpace d → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) {s : ℝ}
    (hmem : ∀ x ∈ tsupport ψ, ∀ y ∈ K, x + s • y ∈ K')
    (hid : ∀ x, ψ x ≠ 0 → ∫ y, u (x + s • y) ∂μ = u x) :
    ∫ x in Ω, u x * ψ x = bigF μ Ω u ψ s := by
  obtain ⟨M0, -, hM0⟩ := exists_bound hψc hψs
  have hKp : ∀ᵐ p ∂(((volume : Measure (EucSpace d)).restrict Ω).prod μ), p.2 ∈ K :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (EucSpace d)).restrict Ω) (ν := μ)).ae hKae
  have hum : AEStronglyMeasurable u ((volume : Measure (EucSpace d)).restrict Ω) :=
    hu.aestronglyMeasurable hΩ.measurableSet
  have hsupp : ∀ x, ψ x ≠ 0 → x ∈ tsupport ψ := fun x hx => subset_tsupport ψ (Function.mem_support.2 hx)
  have hint0 : Integrable (fun p : EucSpace d × EucSpace d => u p.1 * ψ (p.1 - s • p.2))
      (((volume : Measure (EucSpace d)).restrict Ω).prod μ) := by
    refine ((integrable_indicator_const hK' (Mu * M0)).comp_fst μ).mono'
      (hum.comp_fst.mul (hψc.comp (continuous_fst.sub (continuous_snd.const_smul s))).aestronglyMeasurable)
      (hKp.mono fun p hp => norm_mul_le_indicator hMu0 hMu (hM0 _) fun hz => ?_)
    refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
    have h' := hmem _ h p.2 hp
    rwa [sub_add_cancel] at h'
  have hum' : Measurable (Ω.indicator u) := by
    classical
    rw [← Set.piecewise_eq_indicator]
    exact hu.measurable_piecewise continuous_zero.continuousOn hΩ.measurableSet
  have hint1 : Integrable (fun p : EucSpace d × EucSpace d => u (p.1 + s • p.2) * ψ p.1)
      (((volume : Measure (EucSpace d)).restrict Ω).prod μ) := by
    have hae : (fun p : EucSpace d × EucSpace d => Ω.indicator u (p.1 + s • p.2) * ψ p.1)
        =ᵐ[((volume : Measure (EucSpace d)).restrict Ω).prod μ] fun p => u (p.1 + s • p.2) * ψ p.1 := by
      filter_upwards [hKp] with p hp
      by_cases hx : ψ p.1 = 0
      · rw [hx, mul_zero, mul_zero]
      · rw [Set.indicator_of_mem (hK'Ω (hmem _ (hsupp _ hx) _ hp))]
    refine ((((hψc.integrable_of_hasCompactSupport hψs).norm.const_mul Mu).restrict).comp_fst μ).mono'
      (((hum'.comp (continuous_fst.add (continuous_snd.const_smul s)).measurable).aestronglyMeasurable.mul
        (hψc.comp continuous_fst).aestronglyMeasurable).congr hae) (hKp.mono fun p hp => ?_)
    show ‖u (p.1 + s • p.2) * ψ p.1‖ ≤ Mu * ‖ψ p.1‖
    rw [norm_mul]
    by_cases hx : ψ p.1 = 0
    · rw [hx, norm_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hMu _ (hmem _ (hsupp _ hx) _ hp)) (norm_nonneg _)
  symm
  calc bigF μ Ω u ψ s = ∫ z in Ω, (∫ y, u z * ψ (z - s • y) ∂μ) := by
        simp only [bigF, g0, ← integral_const_mul]
    _ = ∫ y, (∫ z in Ω, u z * ψ (z - s • y)) ∂μ :=
        integral_integral_swap (f := fun z y => u z * ψ (z - s • y)) hint0
    _ = ∫ y, (∫ x in Ω, u (x + s • y) * ψ x) ∂μ := by
        refine integral_congr_ae (hKae.mono fun y hy => ?_)
        exact setIntegral_shift hΩ.measurableSet fun x hx =>
          ⟨hψΩ (hsupp x hx), hK'Ω (hmem x (hsupp x hx) y hy)⟩
    _ = ∫ x in Ω, (∫ y, u (x + s • y) * ψ x ∂μ) :=
        (integral_integral_swap (f := fun x y => u (x + s • y) * ψ x) hint1).symm
    _ = ∫ x in Ω, u x * ψ x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show ∫ y, u (x + s • y) * ψ x ∂μ = u x * ψ x
        rw [integral_mul_const]
        by_cases hx : ψ x = 0
        · rw [hx, mul_zero, mul_zero]
        · rw [hid x hx]

/-- Lines 559-567: `F''(0) = ∫_Ω u(z) ∫ ∑_{i,j} y_i y_j ∂_i∂_jψ(z) dμ(y) dz = c ∫_Ω u Δψ` (`bilin_expand` inside
`integral_bilin`, with `∫ y_i y_j dμ = c δ_{ij}`). -/
theorem bigF2_zero {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ] (Ω : Set (EucSpace d))
    (u ψ : EucSpace d → ℝ) {R : ℝ} (hR : ∀ᵐ y ∂μ, ‖y‖ ≤ R) {c : ℝ}
    (hcov : ∀ i j : Fin d, ∫ y, y i * y j ∂μ = if i = j then c else 0) :
    bigF2 μ Ω u ψ 0 = c * ∫ z in Ω, u z * euclLaplacian d ψ z := by
  have h : ∀ z, u z * g2 μ ψ 0 z = c * (u z * euclLaplacian d ψ z) := by
    intro z
    simp only [g2, zero_smul, sub_zero]
    rw [integral_bilin hR hcov, DivergenceBall.euclLaplacian_eq_sum_fderiv_fderiv]
    ring
  simp only [bigF2, h, integral_const_mul]

/-- Lines 539-567: for `ψ ∈ C_c^∞(Ω)`, `∫ u Δψ = 0`. -/
theorem integral_mul_laplacian_eq_zero {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ]
    {K : Set (EucSpace d)} (hK : IsCompact K) (hKc : μ Kᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hcov : ∀ i j : Fin d, ∫ y, y i * y j ∂μ = if i = j then c else 0) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω)
    {u : EucSpace d → ℝ} (hu : ContinuousOn u Ω)
    (hmean : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y : EucSpace d, (∀ U ∈ 𝓝 y, 0 < μ U) → x + r • y ∈ Ω) →
      ∫ y, u (x + r • y) ∂μ = u x)
    {ψ : EucSpace d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψs : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) : ∫ x, u x * euclLaplacian d ψ x = 0 := by
  -- the compact set `K'` (the book's `K`) and `s₀` (lines 546-548); `u` is bounded on `K'` (line 549)
  obtain ⟨δ, hδ, hδΩ⟩ := (show IsCompact (tsupport ψ) from hψs).exists_cthickening_subset_open hΩ hψΩ
  have hK'c : IsCompact (Metric.cthickening δ (tsupport ψ)) := (show IsCompact (tsupport ψ) from hψs).cthickening
  obtain ⟨Mu, hMu⟩ := hK'c.exists_bound_of_continuousOn (hu.mono hδΩ)
  have hMu' : ∀ z ∈ Metric.cthickening δ (tsupport ψ), ‖u z‖ ≤ max Mu 0 := fun z hz =>
    (hMu z hz).trans (le_max_left _ _)
  obtain ⟨R, hRK⟩ := hK.isBounded.subset_closedBall (0 : EucSpace d)
  have hKae : ∀ᵐ y ∂μ, y ∈ K := by
    rw [ae_iff]
    exact hKc
  have hRy : ∀ y ∈ K, ‖y‖ ≤ |R| := fun y hy =>
    (mem_closedBall_zero_iff.1 (hRK hy)).trans (le_abs_self R)
  have hR : ∀ᵐ y ∂μ, ‖y‖ ≤ |R| := hKae.mono hRy
  obtain ⟨s₀, hs₀, hmem⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ x ∈ tsupport ψ, ∀ t ∈ Set.Ioo (-s₀) s₀, ∀ y ∈ K,
      x + t • y ∈ Metric.cthickening δ (tsupport ψ) := by
    refine ⟨δ / (|R| + 1), div_pos hδ (by positivity), fun x hx t ht y hy => ?_⟩
    refine Metric.mem_cthickening_of_dist_le _ x δ _ hx ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : |t| * (|R| + 1) < δ := (lt_div_iff₀ (by positivity)).1 (abs_lt.2 ht)
    have h2 : |t| * ‖y‖ ≤ |t| * |R| := mul_le_mul_of_nonneg_left (hRy y hy) (abs_nonneg t)
    nlinarith [abs_nonneg t]
  have hvan : ∀ t ∈ Set.Ioo (-s₀) s₀, ∀ z ∉ Metric.cthickening δ (tsupport ψ), ∀ᵐ y ∂μ,
      z - t • y ∉ tsupport ψ := fun t ht z hz => hKae.mono fun y hy h => hz (by
    have h' := hmem _ h t ht y hy
    rwa [sub_add_cancel] at h')
  -- FILL: the points of `supp μ` lie in `K`
  have hsupp : ∀ y : EucSpace d, (∀ U ∈ 𝓝 y, 0 < μ U) → y ∈ K := by
    intro y hy
    by_contra hyK
    have h := hy Kᶜ (hK.isClosed.isOpen_compl.mem_nhds hyK)
    rw [hKc] at h
    exact lt_irrefl _ h
  -- `F` is `C²` on `(-s₀, s₀)` (lines 548-551)
  obtain ⟨hF, hF1, hF2⟩ := bigF_C2 hΩ hK'c hu (le_max_right Mu 0) hMu' hψ hψs (abs_nonneg R) hR hvan
  -- `F(s) = ∫_Ω u ψ = F(0)` for `0 < s < s₀` (lines 553-558)
  have hconst : ∀ s, 0 < s → s < s₀ → bigF μ Ω u ψ s = bigF μ Ω u ψ 0 := by
    intro s hs hs'
    have hst : s ∈ Set.Ioo (-s₀) s₀ := ⟨by linarith, hs'⟩
    have hids : ∀ x, ψ x ≠ 0 → ∫ y, u (x + s • y) ∂μ = u x := by
      intro x hx
      have hxs : x ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.2 hx)
      exact hmean x (hψΩ hxs) s hs fun y hy => hδΩ (hmem x hxs s hst y (hsupp y hy))
    rw [← bigF_eq hKae hΩ hK'c hδΩ hu (le_max_right Mu 0) hMu' hψ.continuous hψs hψΩ
      (fun x hx y hy => hmem x hx s hst y hy) hids, bigF_zero]
  -- `F''(0) = 0 = c ∫_Ω u Δψ` (lines 558-567)
  have h0 : bigF2 μ Ω u ψ 0 = 0 := eq_zero_of_const hs₀ hF hF1 hconst (hF2 0 ⟨by linarith, hs₀⟩)
  rw [bigF2_zero Ω u ψ hR hcov] at h0
  have h1 : ∫ z in Ω, u z * euclLaplacian d ψ z = 0 := (mul_eq_zero.1 h0).resolve_left hc.ne'
  -- FILL: `Δψ = 0` off `supp ψ ⊆ Ω`, so the integral over `Ω` is the integral over `ℝ^d`
  have e := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure (EucSpace d))) (s := Ω)
    (f := fun x => u x * euclLaplacian d ψ x) fun x hx => by
      show u x * euclLaplacian d ψ x = 0
      rw [DistributionalSuper.euclLaplacian_eq_zero_of_notMem_tsupport fun h => hx (hψΩ h), mul_zero]
  rw [← e]
  exact h1

/-- Lines 568-571: `u` and `-u` satisfy `(distributionalsuper)` (`∫ (-u) Δψ = -∫ u Δψ = 0`), so both are
superharmonic by `t.distributionalsuper`, and `u` is harmonic. -/
theorem isMVHarmonicOn_of_mu_mean (hd : 1 ≤ d) {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ]
    {K : Set (EucSpace d)} (hK : IsCompact K) (hKc : μ Kᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hcov : ∀ i j : Fin d, ∫ y, y i * y j ∂μ = if i = j then c else 0) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω)
    {u : EucSpace d → ℝ} (hu : ContinuousOn u Ω)
    (hmean : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y : EucSpace d, (∀ U ∈ 𝓝 y, 0 < μ U) → x + r • y ∈ Ω) →
      ∫ y, u (x + r • y) ∂μ = u x) : IsMVHarmonicOn Ω u := by
  have h1 := (DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos hd hΩ hu).2
    fun ψ hψ hψs hψΩ _ => (integral_mul_laplacian_eq_zero hK hKc hc hcov hΩ hu hmean hψ hψs hψΩ).le
  have h2 := (DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos hd hΩ hu.neg).2
    fun ψ hψ hψs hψΩ _ => by
      have h := integral_mul_laplacian_eq_zero hK hKc hc hcov hΩ hu hmean hψ hψs hψΩ
      show ∫ x, -u x * euclLaplacian d ψ x ≤ 0
      rw [show (fun x => -u x * euclLaplacian d ψ x) = fun x => -(u x * euclLaplacian d ψ x) from
        funext fun x => neg_mul _ _, integral_neg, h, neg_zero]
  exact isMVHarmonicOn_of_superharmonic h1 h2

/-- `x.mudonsker` (lines 536-572): `u` is harmonic (`isMVHarmonicOn_of_mu_mean`), hence `avg_r u(x) = u(x)` whenever
`𝔹̄(x, r) ⊂ Ω`, by `l.allballsmeanvalue` (`AllBalls.sphereAvg_eq_of_isMVHarmonicOn`). -/
theorem mean_value_of_mu_mean (hd : 1 ≤ d) {μ : Measure (EucSpace d)} [IsProbabilityMeasure μ]
    (hK : ∃ K : Set (EucSpace d), IsCompact K ∧ μ Kᶜ = 0) {c : ℝ} (hc : 0 < c)
    (hcov : ∀ i j : Fin d, ∫ y, y i * y j ∂μ = if i = j then c else 0) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω)
    {u : EucSpace d → ℝ} (hu : ContinuousOn u Ω)
    (hmean : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y : EucSpace d, (∀ U ∈ 𝓝 y, 0 < μ U) → x + r • y ∈ Ω) →
      ∫ y, u (x + r • y) ∂μ = u x) :
    (∀ (x : EucSpace d) (r : ℝ), 0 < r → Metric.closedBall x r ⊆ Ω → sphereAvg u x r = u x) ∧
      IsMVHarmonicOn Ω u := by
  obtain ⟨K, hKc, hK0⟩ := hK
  have harm := isMVHarmonicOn_of_mu_mean hd hKc hK0 hc hcov hΩ hu hmean
  exact ⟨fun x r hr hsub => AllBalls.sphereAvg_eq_of_isMVHarmonicOn hd hΩ harm hsub hr le_rfl, harm⟩

end LaplacianGrowth.Continuum.MuHarmonic
