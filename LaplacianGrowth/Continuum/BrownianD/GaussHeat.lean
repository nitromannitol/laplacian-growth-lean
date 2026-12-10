import LaplacianGrowth.Potential.GreenZd
import LatticeProb.Prob.GaussSteinIBP
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Gaussian heat identity behind `eq:gaussian-martingale`

Book: `chapter-solutions.tex` (pin `65beea4`), solution of `x.brownian-motion-superharmonic-nonnegative`, lines
1318-1327: "For `g ∈ C_c²(ℝ^d)` and a standard Gaussian vector `N`, differentiating under the expectation and
integrating by parts, using `∂_{n_i} e^{-|n|²/2} = -n_i e^{-|n|²/2}`, we have
`d/da E g(z+aN) = E[N · ∇g(z+aN)] = a E Δg(z+aN)`. Integrating over `0 ≤ a ≤ √(t-s)`, substituting `v = a²` ..."

Objects. `ℝ^d` is `EucSpace d`; the standard Gaussian vector `N` is Mathlib's `stdGaussian (EucSpace d)` (the law used
by Lattice-Probability's Gaussian integration by parts), and `E h(N)` is `∫ n, h n ∂(stdGaussian (EucSpace d))`.
`g ∈ C_c²(ℝ^d)` is `ContDiff ℝ 2 g` and `HasCompactSupport g`. `N · ∇g(y)` is `fderiv ℝ g y N` (the derivative of `g`
at `y` in the direction `N`). `Δ` is the library's `euclLaplacian d` (`Δ f = ∑_i ∂_i² f`), the Laplacian through which
`LaplacianGrowth.Continuum.EquivalentDefs` relates superharmonicity of a `C²` function to `Δ f ≤ 0`.

Main results.
* (i) `hasDerivAt_integral_comp_add_smul` (lines 1318-1319 "differentiating under the expectation", display lines
  1322-1323, first equality): `d/da E g(z+aN) = E[N · ∇g(z+aN)]`.
* (ii) `integral_fderiv_eq_mul_integral_laplacian` (lines 1319-1320 "integrating by parts, using
  `∂_{n_i} e^{-|n|²/2} = -n_i e^{-|n|²/2}`", display lines 1323-1324, second equality):
  `E[N · ∇g(z+aN)] = a E Δg(z+aN)`; coordinatewise step `integral_coord_mul_partial`; the whole display (lines
  1321-1326) is `hasDerivAt_integral_comp_add_smul_eq_mul_laplacian`.
* (iii) `integral_comp_add_sqrt_smul_sub` (line 1327 "Integrating over `0 ≤ a ≤ √(t-s)`, substituting `v = a²`"):
  `E g(z+√(t-s) N) - g(z) = ½ ∫_0^{t-s} E Δg(z+√v N) dv`; its first half (integrating over `a`, by the
  fundamental theorem of calculus) is `integral_comp_add_smul_sub_eq_integral`.
* `continuous_integral_laplacian_sqrt`, `abs_integral_laplacian_sqrt_le`: the map `(v, z) ↦ E Δg(z + √v N)` is jointly
  continuous and bounded by a bound of `|Δg|` (FILL: used for Fubini's theorem at line 1328, not printed).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace LaplacianGrowth.Continuum.GaussHeat

variable {d : ℕ}

local notation "γ" => stdGaussian (EucSpace d)

/-! ### Bounds for `g ∈ C_c²(ℝ^d)` (FILL: standard) -/

/-- `n = ∑_i ⟪𝐞_i, n⟫ 𝐞_i`. -/
theorem sum_inner_eucBasis_smul (n : EucSpace d) : ∑ i, ⟪eucBasis d i, n⟫ • eucBasis d i = n := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' n
  simpa only [EuclideanSpace.basisFun_apply, eucBasis] using h

theorem contDiff_fderiv {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (fderiv ℝ g) :=
  hg.fderiv_right (by norm_num)

theorem exists_bound {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∃ C, ∀ y, ‖g y‖ ≤ C :=
  hgc.exists_bound_of_continuous hg.continuous

theorem exists_bound_fderiv {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∃ C, ∀ y, ‖fderiv ℝ g y‖ ≤ C :=
  (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by norm_num))

/-- `y ↦ D²g(y)(u)(v)` is continuous for `g ∈ C²`. -/
theorem continuous_fderiv_fderiv_apply {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (u v : EucSpace d) :
    Continuous fun y => fderiv ℝ (fderiv ℝ g) y u v :=
  (((contDiff_fderiv hg).continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply continuous_const

/-- The second derivatives `D²g(y)(𝐞_j)(𝐞_i)` of `g ∈ C_c²` are bounded, uniformly in `i, j`. -/
theorem exists_bound_fderiv_fderiv {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∃ C, ∀ y i j, |fderiv ℝ (fderiv ℝ g) y (eucBasis d j) (eucBasis d i)| ≤ C := by
  have h : ∀ i j : Fin d, ∃ C, ∀ y, ‖fderiv ℝ (fderiv ℝ g) y (eucBasis d j) (eucBasis d i)‖ ≤ C := by
    intro i j
    have h1 := (hgc.fderiv ℝ).fderiv ℝ
    have h2 : HasCompactSupport fun y => fderiv ℝ (fderiv ℝ g) y (eucBasis d j) (eucBasis d i) :=
      h1.comp_left (g := fun L : EucSpace d →L[ℝ] EucSpace d →L[ℝ] ℝ => L (eucBasis d j) (eucBasis d i))
        (by simp)
    exact h2.exists_bound_of_continuous (continuous_fderiv_fderiv_apply hg _ _)
  choose C hC using h
  refine ⟨∑ i, ∑ j, |C i j|, fun y i j => ?_⟩
  have h3 : |C i j| ≤ ∑ j', |C i j'| :=
    Finset.single_le_sum (f := fun j' => |C i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h4 : ∑ j', |C i j'| ≤ ∑ i', ∑ j', |C i' j'| :=
    Finset.single_le_sum (f := fun i' => ∑ j', |C i' j'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact ((Real.norm_eq_abs _ ▸ hC i j y).trans (le_abs_self _)).trans (h3.trans h4)

/-- `Δg` is continuous for `g ∈ C²`. -/
theorem continuous_euclLaplacian {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (euclLaplacian d g) := by
  have h : euclLaplacian d g = fun y => ∑ i, fderiv ℝ (fderiv ℝ g) y (eucBasis d i) (eucBasis d i) :=
    funext (Continuum.DivergenceBall.euclLaplacian_eq_sum_fderiv_fderiv g)
  rw [h]
  exact continuous_finsetSum _ fun i _ => continuous_fderiv_fderiv_apply hg _ _

/-- `Δg` is bounded for `g ∈ C_c²`. -/
theorem exists_bound_euclLaplacian {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∃ C, ∀ y, |euclLaplacian d g y| ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_fderiv_fderiv hg hgc
  refine ⟨d * C, fun y => ?_⟩
  rw [Continuum.DivergenceBall.euclLaplacian_eq_sum_fderiv_fderiv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hC y i i).trans ?_
  simp

/-- A bounded continuous function is integrable against `N`. -/
theorem integrable_of_bound {h : EucSpace d → ℝ} (hh : Continuous h) {C : ℝ} (hC : ∀ n, |h n| ≤ C) :
    Integrable h γ :=
  Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun n => by simpa using hC n)

/-! ### `(a, z) ↦ E h(z + aN)` is continuous (FILL: dominated convergence) -/

/-- For `h` bounded and continuous, `(a, z) ↦ E h(z + aN)` is continuous. -/
theorem continuous_integral_comp_add_smul {h : EucSpace d → ℝ} (hh : Continuous h) {C : ℝ}
    (hC : ∀ y, |h y| ≤ C) :
    Continuous fun p : ℝ × EucSpace d => ∫ n, h (p.2 + p.1 • n) ∂γ := by
  refine continuous_of_dominated (bound := fun _ => C) (fun p => ?_) (fun p => ae_of_all _ fun n => ?_)
    (integrable_const C) (ae_of_all _ fun n => ?_)
  · exact (hh.comp (by fun_prop : Continuous fun n : EucSpace d => p.2 + p.1 • n)).aestronglyMeasurable
  · simpa using hC _
  · exact hh.comp (continuous_snd.add (continuous_fst.smul continuous_const))

/-- FILL (for Fubini, line 1328): `(v, z) ↦ E Δg(z + √v N)` is jointly continuous. -/
theorem continuous_integral_laplacian_sqrt {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) :
    Continuous fun p : ℝ × EucSpace d => ∫ n, euclLaplacian d g (p.2 + √p.1 • n) ∂γ := by
  obtain ⟨C, hC⟩ := exists_bound_euclLaplacian hg hgc
  have h1 := continuous_integral_comp_add_smul (continuous_euclLaplacian hg) hC
  have h2 : Continuous fun p : ℝ × EucSpace d => (√p.1, p.2) := (continuous_fst.sqrt).prodMk continuous_snd
  exact (h1.comp h2).congr fun p => by simp only [Function.comp_apply]

/-- FILL (for Fubini, line 1328): `|E Δg(z + √v N)| ≤ C` whenever `|Δg| ≤ C`. -/
theorem abs_integral_laplacian_sqrt_le {g : EucSpace d → ℝ} {C : ℝ} (hC : ∀ y, |euclLaplacian d g y| ≤ C)
    (v : ℝ) (z : EucSpace d) : |∫ n, euclLaplacian d g (z + √v • n) ∂γ| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := γ) (f := fun n => euclLaplacian d g (z + √v • n))
    (C := C) (ae_of_all _ fun n => by simpa using hC _)
  simpa using h

/-! ### (i) Differentiating under the expectation (line 1322) -/

/-- (i) Lines 1318-1319 ("differentiating under the expectation") and the first equality of the display, lines
1322-1323:
`d/da E g(z + aN) = E[N · ∇g(z + aN)]`, with `N · ∇g(y)` written `fderiv ℝ g y N`. -/
theorem hasDerivAt_integral_comp_add_smul {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (z : EucSpace d) (a : ℝ) :
    HasDerivAt (fun b => ∫ n, g (z + b • n) ∂γ) (∫ n, fderiv ℝ g (z + a • n) n ∂γ) a := by
  obtain ⟨C₀, hC₀⟩ := exists_bound hg hgc
  obtain ⟨C₁, hC₁⟩ := exists_bound_fderiv hg hgc
  have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hcz : ∀ b : ℝ, Continuous fun n : EucSpace d => z + b • n := fun b => by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := fun n => C₁ * ‖n‖)
    (F := fun b n => g (z + b • n)) (F' := fun b n => fderiv ℝ g (z + b • n) n)
    Filter.univ_mem (Filter.Eventually.of_forall fun b => ?_) ?_ ?_ (ae_of_all _ fun n b _ => ?_) ?_
    (ae_of_all _ fun n b _ => ?_)).2
  · exact (hg.continuous.comp (hcz b)).aestronglyMeasurable
  · exact integrable_of_bound (hg.continuous.comp (hcz a)) (fun n => by simpa using hC₀ (z + a • n))
  · exact ((hcont.comp (hcz a)).clm_apply continuous_id).aestronglyMeasurable
  · exact ((fderiv ℝ g (z + b • n)).le_opNorm n).trans (mul_le_mul_of_nonneg_right (hC₁ _) (norm_nonneg n))
  · exact (IsGaussian.integrable_id (μ := γ)).norm.const_mul C₁
  · have h1 : HasDerivAt (fun b : ℝ => z + b • n) n b := by
      simpa using ((hasDerivAt_id b).smul_const n).const_add z
    exact (hdiff _).hasFDerivAt.comp_hasDerivAt b h1

/-! ### (ii) Gaussian integration by parts (lines 1319-1320, 1323-1324) -/

/-- `N · ∇g(y) = ∑_i n_i ∂_i g(y)` with `n_i = ⟪𝐞_i, n⟫`. -/
theorem fderiv_apply_eq_sum (g : EucSpace d → ℝ) (y n : EucSpace d) :
    fderiv ℝ g y n = ∑ i, ⟪eucBasis d i, n⟫ * fderiv ℝ g y (eucBasis d i) := by
  have h : fderiv ℝ g y (∑ i, ⟪eucBasis d i, n⟫ • eucBasis d i) =
      ∑ i, ⟪eucBasis d i, n⟫ * fderiv ℝ g y (eucBasis d i) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  rwa [sum_inner_eucBasis_smul] at h

/-- `D²g(y)(e)(𝐞_i) = ∑_j ⟪𝐞_j, e⟫ D²g(y)(𝐞_j)(𝐞_i)`. -/
theorem fderiv_fderiv_apply_eq_sum (g : EucSpace d → ℝ) (y e : EucSpace d) (i : Fin d) :
    fderiv ℝ (fderiv ℝ g) y e (eucBasis d i) =
      ∑ j, ⟪eucBasis d j, e⟫ * fderiv ℝ (fderiv ℝ g) y (eucBasis d j) (eucBasis d i) := by
  have h : fderiv ℝ (fderiv ℝ g) y (∑ j, ⟪eucBasis d j, e⟫ • eucBasis d j) (eucBasis d i) =
      ∑ j, ⟪eucBasis d j, e⟫ * fderiv ℝ (fderiv ℝ g) y (eucBasis d j) (eucBasis d i) := by
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rwa [sum_inner_eucBasis_smul] at h

/-- The gradient in `n` of `n ↦ ∂_i g(z + a n)`: `a ∇(∂_i g)(z + a n) = a ∑_j ∂_j ∂_i g(z + a n) 𝐞_j`. -/
def gradPartial (g : EucSpace d → ℝ) (z : EucSpace d) (a : ℝ) (i : Fin d) (n : EucSpace d) : EucSpace d :=
  a • ∑ j, fderiv ℝ (fderiv ℝ g) (z + a • n) (eucBasis d j) (eucBasis d i) • eucBasis d j

theorem inner_gradPartial (g : EucSpace d → ℝ) (z : EucSpace d) (a : ℝ) (i : Fin d) (n e : EucSpace d) :
    ⟪gradPartial g z a i n, e⟫ = a * fderiv ℝ (fderiv ℝ g) (z + a • n) e (eucBasis d i) := by
  rw [fderiv_fderiv_apply_eq_sum, gradPartial, real_inner_smul_left, sum_inner, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_comm]
  ring

/-- The derivative of `s ↦ ∂_i g(z + a(n + s e))` is `⟪a ∇(∂_i g)(z + a(n + t e)), e⟫`. -/
theorem hasDerivAt_partial_line {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (z : EucSpace d) (a : ℝ)
    (i : Fin d) (n e : EucSpace d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ g (z + a • (n + s • e)) (eucBasis d i))
      ⟪gradPartial g z a i (n + t • e), e⟫ t := by
  have hc : HasDerivAt (fun s : ℝ => z + a • (n + s • e)) (a • e) t := by
    have := (((hasDerivAt_id t).smul_const e).const_add n).const_smul a
    simpa using this.const_add z
  have hL : HasDerivAt (fun s : ℝ => fderiv ℝ g (z + a • (n + s • e)))
      (fderiv ℝ (fderiv ℝ g) (z + a • (n + t • e)) (a • e)) t :=
    ((contDiff_fderiv hg).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hc
  have h := hL.clm_apply (hasDerivAt_const t (eucBasis d i))
  refine h.congr_deriv ?_
  rw [inner_gradPartial]
  simp only [map_smul, map_zero, add_zero, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- `‖a ∇(∂_i g)(z + a n)‖ ≤ |a| d C` when the second derivatives are bounded by `C`. -/
theorem norm_gradPartial_le {g : EucSpace d → ℝ} {C : ℝ}
    (hC : ∀ y i j, |fderiv ℝ (fderiv ℝ g) y (eucBasis d j) (eucBasis d i)| ≤ C) (z : EucSpace d) (a : ℝ)
    (i : Fin d) (n : EucSpace d) : ‖gradPartial g z a i n‖ ≤ |a| * (d * C) := by
  rw [gradPartial, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg a)
  calc ∑ j, ‖fderiv ℝ (fderiv ℝ g) (z + a • n) (eucBasis d j) (eucBasis d i) • eucBasis d j‖
        ≤ ∑ _j : Fin d, C := Finset.sum_le_sum fun j _ => by
          rw [norm_smul, norm_eucBasis', mul_one, Real.norm_eq_abs]
          exact hC _ i j
    _ = d * C := by simp

/-- Gaussian integration by parts in the `i`th coordinate (lines 1319-1320, using
`∂_{n_i} e^{-|n|²/2} = -n_i e^{-|n|²/2}`, which is `LatticeProb.GaussConc.hasDerivAt_gaussianPDFReal_std` inside the
proof of `LatticeProb.GaussConc.integral_inner_mul_stdGaussian`):
`E[N_i ∂_i g(z + aN)] = a E[∂_i² g(z + aN)]`. -/
theorem integral_coord_mul_partial {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (z : EucSpace d) (a : ℝ) (i : Fin d) :
    ∫ n, ⟪eucBasis d i, n⟫ * fderiv ℝ g (z + a • n) (eucBasis d i) ∂γ =
      ∫ n, a * fderiv ℝ (fderiv ℝ g) (z + a • n) (eucBasis d i) (eucBasis d i) ∂γ := by
  obtain ⟨C₁, hC₁⟩ := exists_bound_fderiv hg hgc
  obtain ⟨C₂, hC₂⟩ := exists_bound_fderiv_fderiv hg hgc
  have hcz : Continuous fun n : EucSpace d => z + a • n := by fun_prop
  have hG'c : Continuous (gradPartial g z a i) := by
    have hj : ∀ j, Continuous fun n =>
        fderiv ℝ (fderiv ℝ g) (z + a • n) (eucBasis d j) (eucBasis d i) • eucBasis d j := fun j =>
      ((continuous_fderiv_fderiv_apply hg _ _).comp hcz).smul continuous_const
    unfold gradPartial
    exact (continuous_finsetSum Finset.univ fun j _ => hj j).const_smul a
  have h := LatticeProb.GaussConc.integral_inner_mul_stdGaussian (E := EucSpace d)
    (G := fun n => fderiv ℝ g (z + a • n) (eucBasis d i)) (G' := gradPartial g z a i)
    (C := C₁) (C' := |a| * (d * C₂))
    (fun n e t => hasDerivAt_partial_line hg z a i n e t)
    (((hg.continuous_fderiv (by norm_num)).comp hcz).clm_apply continuous_const) hG'c
    (fun n => ?_) (fun n => norm_gradPartial_le hC₂ z a i n) (eucBasis d i)
  · rw [h]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    exact inner_gradPartial g z a i n (eucBasis d i)
  · refine (Real.norm_eq_abs _ ▸ (fderiv ℝ g (z + a • n)).le_opNorm (eucBasis d i)).trans ?_
    rw [norm_eucBasis', mul_one]
    exact hC₁ _

/-- (ii) Lines 1319-1320 ("integrating by parts") and the second equality of the display, lines 1323-1324:
`E[N · ∇g(z + aN)] = a E Δg(z + aN)`. Summing `integral_coord_mul_partial` over the coordinates `i`. -/
theorem integral_fderiv_eq_mul_integral_laplacian {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (z : EucSpace d) (a : ℝ) :
    ∫ n, fderiv ℝ g (z + a • n) n ∂γ = a * ∫ n, euclLaplacian d g (z + a • n) ∂γ := by
  obtain ⟨C₁, hC₁⟩ := exists_bound_fderiv hg hgc
  obtain ⟨C₂, hC₂⟩ := exists_bound_fderiv_fderiv hg hgc
  have hcz : Continuous fun n : EucSpace d => z + a • n := by fun_prop
  have e1 : (fun n => fderiv ℝ g (z + a • n) n) =
      fun n => ∑ i, ⟪eucBasis d i, n⟫ * fderiv ℝ g (z + a • n) (eucBasis d i) :=
    funext fun n => fderiv_apply_eq_sum g _ n
  have e2 : (fun n => euclLaplacian d g (z + a • n)) =
      fun n => ∑ i, fderiv ℝ (fderiv ℝ g) (z + a • n) (eucBasis d i) (eucBasis d i) :=
    funext fun n => Continuum.DivergenceBall.euclLaplacian_eq_sum_fderiv_fderiv g _
  rw [e1, e2, integral_finsetSum _ fun i _ => ?_, integral_finsetSum _ fun i _ => ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_coord_mul_partial hg hgc z a i, integral_const_mul]
  · exact integrable_of_bound ((continuous_fderiv_fderiv_apply hg _ _).comp hcz) fun n => hC₂ _ i i
  · refine Integrable.mono' ((IsGaussian.integrable_id (μ := γ)).norm.mul_const C₁)
      ((continuous_const.inner continuous_id).mul (((hg.continuous_fderiv (by norm_num)).comp hcz).clm_apply
        continuous_const)).aestronglyMeasurable (ae_of_all _ fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
    · simpa [norm_eucBasis'] using abs_real_inner_le_norm (eucBasis d i) n
    · refine (Real.norm_eq_abs _ ▸ (fderiv ℝ g (z + a • n)).le_opNorm (eucBasis d i)).trans ?_
      rw [norm_eucBasis', mul_one]
      exact hC₁ _

/-- The display of lines 1321-1326: `d/da E g(z + aN) = a E Δg(z + aN)`. -/
theorem hasDerivAt_integral_comp_add_smul_eq_mul_laplacian {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (z : EucSpace d) (a : ℝ) :
    HasDerivAt (fun b => ∫ n, g (z + b • n) ∂γ) (a * ∫ n, euclLaplacian d g (z + a • n) ∂γ) a := by
  rw [← integral_fderiv_eq_mul_integral_laplacian hg hgc z a]
  exact hasDerivAt_integral_comp_add_smul hg hgc z a

/-! ### (iii) Integrating over `0 ≤ a ≤ √(t-s)` and substituting `v = a²` (line 1327) -/

/-- Line 1327, "Integrating over `0 ≤ a ≤ √(t-s)`" (the display of lines 1321-1326 and the fundamental theorem of
calculus), with `r = √(t-s)`: `E g(z + rN) - g(z) = ∫_0^r a E Δg(z + aN) da`. -/
theorem integral_comp_add_smul_sub_eq_integral {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (z : EucSpace d) (r : ℝ) :
    ∫ n, g (z + r • n) ∂γ - g z = ∫ a in (0 : ℝ)..r, a * ∫ n, euclLaplacian d g (z + a • n) ∂γ := by
  obtain ⟨C, hC⟩ := exists_bound_euclLaplacian hg hgc
  have h1 := continuous_integral_comp_add_smul (continuous_euclLaplacian hg) hC
  have h2 : Continuous fun a : ℝ => (a, z) := continuous_id.prodMk continuous_const
  have hcont : Continuous fun a : ℝ => a * ∫ n, euclLaplacian d g (z + a • n) ∂γ :=
    continuous_id.mul ((h1.comp h2).congr fun a => by simp only [Function.comp_apply])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun a _ => hasDerivAt_integral_comp_add_smul_eq_mul_laplacian hg hgc z a) (hcont.intervalIntegrable _ _)]
  simp

/-- (iii) Line 1327, "Integrating over `0 ≤ a ≤ √(t-s)`, substituting `v = a²`":
`E g(z + √(t-s) N) - g(z) = ½ ∫_0^{t-s} E Δg(z + √v N) dv`. -/
theorem integral_comp_add_sqrt_smul_sub {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (z : EucSpace d) {s t : ℝ} (hst : s ≤ t) :
    ∫ n, g (z + √(t - s) • n) ∂γ - g z =
      1 / 2 * ∫ v in (0 : ℝ)..(t - s), ∫ n, euclLaplacian d g (z + √v • n) ∂γ := by
  have hT : 0 ≤ t - s := sub_nonneg.2 hst
  set H : ℝ → ℝ := fun v => ∫ n, euclLaplacian d g (z + √v • n) ∂γ with hH
  have h1 := continuous_integral_laplacian_sqrt hg hgc
  have h2 : Continuous fun v : ℝ => (v, z) := continuous_id.prodMk continuous_const
  have hHc : Continuous H := (h1.comp h2).congr fun v => by simp only [Function.comp_apply, hH]
  have hsub : ∫ a in (0 : ℝ)..√(t - s), (H ∘ fun a => a ^ 2) a * (2 * a) = ∫ v in (0 : ℝ)..(t - s), H v := by
    rw [intervalIntegral.integral_comp_mul_deriv (f := fun a : ℝ => a ^ 2) (f' := fun a => 2 * a)
      (fun a _ => by simpa using hasDerivAt_pow 2 a) (by fun_prop) hHc]
    simp [Real.sq_sqrt hT]
  rw [integral_comp_add_smul_sub_eq_integral hg hgc z, ← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [uIcc_of_le (Real.sqrt_nonneg _)] at ha
  simp only [Function.comp_apply, hH, Real.sqrt_sq ha.1]
  ring

end LaplacianGrowth.Continuum.GaussHeat
