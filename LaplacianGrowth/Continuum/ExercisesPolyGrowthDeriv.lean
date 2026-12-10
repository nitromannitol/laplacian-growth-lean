import LaplacianGrowth.Continuum.ExercisesPolyGrowthMean
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Differentiating the kernel (Exercise `x.harmonic-polynomial-growth`, steps 2 and 3)

Book: `chapter-continuous-potential-theory.tex`, Exercise `x.harmonic-polynomial-growth` (line 2604); solution in
`chapter-solutions.tex`, lines 1025-1048 (book pin `65beea4`). This file has lines 1034-1044: "so for every multi-index
`α`, differentiating the kernel, `|D^α h(x)| ≤ sup_{y ∈ 𝔹(x,R)} |h(y)| ∫ |D^α η_R(y)| dy ≤ C_{α,x} R^{k-|α|}`".

A derivative `D^α` of order `m` is written for a word `α : Fin m → Fin d` of coordinate directions:
`D^α F = ∂_{α 0} ∂_{α 1} ⋯ ∂_{α (m-1)} F` (`mixedPartial`), with `∂_i F(y) = DF(y) e_i` (`partialDeriv`).

* `mixedPartial_convolution`: `D^α (h * g) = h * D^α g` for `g` smooth with compact support ("differentiating the
  kernel"), from Mathlib's `HasCompactSupport.hasFDerivAt_convolution_right`, one direction at a time.
* `abs_convolution_le`: `|(h * g)(x)| ≤ sup_{𝔹(x,R)} |h| ∫ |g|` for `g` vanishing off `𝔹̄(0, R)`.
* `abs_mixedPartial_le`: the first inequality of the display, for `h` harmonic.
* `integral_abs_mixedPartial_mollifierScaled`: `∫ |D^α η_R| = R^{-|α|} ∫ |D^α η|` (the dependence on `R` in the second
  inequality).
-/

open MeasureTheory Set Metric Filter

namespace LaplacianGrowth.Continuum.PolyGrowth

variable {d : ℕ}

/-! ### Partial derivatives -/

/-- The partial derivative `∂_i F(y) = DF(y) e_i` in the `i`-th coordinate direction. -/
noncomputable def partialDeriv (i : Fin d) (F : EucSpace d → ℝ) : EucSpace d → ℝ :=
  fun y => fderiv ℝ F y (EuclideanSpace.single i 1)

/-- The derivative `D^α F = ∂_{α 0} ∂_{α 1} ⋯ ∂_{α (m-1)} F` of order `m` for a word `α : Fin m → Fin d` of coordinate
directions (the book's `D^α`, solution line 1034).
DIFFERENCE OF FORM (E-068): line 1034, 'for every multi-index α': D^α is
written as ∂_{α 0}⋯∂_{α (m−1)} for a word α of directions of length m = |α|; every multi-index is a word, so the claims
for all words of order m contain the printed ones; the library has no multi-index derivative. -/
noncomputable def mixedPartial : {m : ℕ} → (Fin m → Fin d) → (EucSpace d → ℝ) → EucSpace d → ℝ
  | 0, _, F => F
  | _ + 1, α, F => partialDeriv (α 0) (mixedPartial (Fin.tail α) F)

/-- `D^{(i, α)} F = ∂_i D^α F`. -/
theorem mixedPartial_cons {m : ℕ} (i : Fin d) (α : Fin m → Fin d) (F : EucSpace d → ℝ) :
    mixedPartial (Fin.cons i α : Fin (m + 1) → Fin d) F = partialDeriv i (mixedPartial α F) := by
  simp only [mixedPartial, Fin.cons_zero, Fin.tail_cons]

/-- `∂_i` keeps smoothness. -/
theorem contDiff_partialDeriv {F : EucSpace d → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (i : Fin d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialDeriv i F) :=
  (contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const

/-- `D^α` keeps smoothness. -/
theorem contDiff_mixedPartial {F : EucSpace d → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) :
    ∀ {m : ℕ} (α : Fin m → Fin d), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mixedPartial α F)
  | 0, _ => hF
  | _ + 1, α => contDiff_partialDeriv (contDiff_mixedPartial hF (Fin.tail α)) (α 0)

/-- `∂_i F` vanishes where `F` vanishes on a neighbourhood: `tsupport (∂_i F) ⊆ tsupport F`. -/
theorem tsupport_partialDeriv_subset (F : EucSpace d → ℝ) (i : Fin d) :
    tsupport (partialDeriv i F) ⊆ tsupport F := by
  refine (closure_mono fun y hy => ?_).trans (tsupport_fderiv_subset (𝕜 := ℝ))
  rw [Function.mem_support] at hy ⊢
  intro h0
  apply hy
  show fderiv ℝ F y _ = 0
  rw [h0]
  rfl

/-- `tsupport (D^α F) ⊆ tsupport F`. -/
theorem tsupport_mixedPartial_subset (F : EucSpace d → ℝ) :
    ∀ {m : ℕ} (α : Fin m → Fin d), tsupport (mixedPartial α F) ⊆ tsupport F
  | 0, _ => le_rfl
  | _ + 1, α => (tsupport_partialDeriv_subset _ (α 0)).trans (tsupport_mixedPartial_subset F (Fin.tail α))

/-- `D^α` keeps compact support. -/
theorem hasCompactSupport_mixedPartial {F : EucSpace d → ℝ} (hF : HasCompactSupport F) {m : ℕ}
    (α : Fin m → Fin d) : HasCompactSupport (mixedPartial α F) :=
  IsCompact.of_isClosed_subset hF (isClosed_tsupport _) (tsupport_mixedPartial_subset F α)

/-! ### Differentiating the kernel (line 1034) -/

/-- One direction of "differentiating the kernel" (line 1034): for `h` locally integrable and `g` of class `C¹` with
compact support, `∂_i (h * g) = h * ∂_i g` (Mathlib's `HasCompactSupport.hasFDerivAt_convolution_right`). -/
theorem partialDeriv_convolution {h g : EucSpace d → ℝ} (hh : LocallyIntegrable h) (hcg : HasCompactSupport g)
    (hg : ContDiff ℝ 1 g) (i : Fin d) :
    partialDeriv i (convolution h g (ContinuousLinearMap.mul ℝ ℝ) volume) =
      convolution h (partialDeriv i g) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x
  have h1 := hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hh hg x
  simp only [partialDeriv]
  rw [h1.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hh (hcg.fderiv ℝ)
    (hg.continuous_fderiv one_ne_zero)]
  rfl

/-- Line 1034, "for every multi-index `α`, differentiating the kernel": for `h` locally integrable and `g` smooth with
compact support, `D^α (h * g) = h * D^α g`. Induction on the order, one direction at a time
(`partialDeriv_convolution`).
DIFFERENCE OF FORM (E-068): line 1034, 'for every multi-index α': D^α is
written as ∂_{α 0}⋯∂_{α (m−1)} for a word α of directions of length m = |α|; every multi-index is a word, so the claims
for all words of order m contain the printed ones; the library has no multi-index derivative. -/
theorem mixedPartial_convolution {h g : EucSpace d → ℝ} (hh : LocallyIntegrable h) (hcg : HasCompactSupport g)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ∀ {m : ℕ} (α : Fin m → Fin d), mixedPartial α (convolution h g (ContinuousLinearMap.mul ℝ ℝ) volume) =
      convolution h (mixedPartial α g) (ContinuousLinearMap.mul ℝ ℝ) volume
  | 0, _ => rfl
  | _ + 1, α => by
    show partialDeriv (α 0) (mixedPartial (Fin.tail α) (convolution h g (ContinuousLinearMap.mul ℝ ℝ) volume)) =
      convolution h (partialDeriv (α 0) (mixedPartial (Fin.tail α) g)) (ContinuousLinearMap.mul ℝ ℝ) volume
    rw [mixedPartial_convolution hh hcg hg (Fin.tail α)]
    exact partialDeriv_convolution hh (hasCompactSupport_mixedPartial hcg _)
      ((contDiff_mixedPartial hg _).of_le (mod_cast le_top)) (α 0)

/-! ### The bound (lines 1035-1039) -/

/-- The estimate of the convolution used at lines 1035-1039: if `g` is continuous and vanishes off `𝔹̄(0, R)` and
`|h| ≤ M` on `𝔹(x, R)`, then `|(h * g)(x)| ≤ M ∫ |g|`. FILL: the sphere `∂𝔹(x, R)`, where neither bound is used, is a null
set (`Measure.addHaar_sphere`). -/
theorem abs_convolution_le (hd : 1 ≤ d) {h g : EucSpace d → ℝ} (hg : Continuous g) {R M : ℝ}
    (hgs : tsupport g ⊆ closedBall 0 R) {x : EucSpace d} (hM : ∀ y ∈ ball x R, |h y| ≤ M) :
    |convolution h g (ContinuousLinearMap.mul ℝ ℝ) volume x| ≤ M * ∫ y, |g y| := by
  haveI := nontrivial_eucSpace hd
  have hcg : HasCompactSupport g := (isCompact_closedBall (0 : EucSpace d) R).of_isClosed_subset (isClosed_tsupport g) hgs
  have hgint : Integrable g := hg.integrable_of_hasCompactSupport hcg
  have hbd : Integrable fun t => M * |g (x - t)| := ((hgint.comp_sub_left x).abs).const_mul M
  have hae : ∀ᵐ t ∂(volume : Measure (EucSpace d)), t ∉ sphere x R :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume x R)
  have hle : ∀ᵐ t ∂(volume : Measure (EucSpace d)), ‖h t * g (x - t)‖ ≤ M * |g (x - t)| := by
    filter_upwards [hae] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    by_cases htb : t ∈ ball x R
    · exact mul_le_mul_of_nonneg_right (hM t htb) (abs_nonneg _)
    · rw [mem_ball, not_lt] at htb
      have hgt : R < dist t x := lt_of_le_of_ne htb (fun h => ht (mem_sphere.2 h.symm))
      have h0 : g (x - t) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
        have := hgs hmem
        rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm] at this
        linarith
      rw [h0, abs_zero, mul_zero, mul_zero]
  calc |convolution h g (ContinuousLinearMap.mul ℝ ℝ) volume x|
      = ‖∫ t, h t * g (x - t)‖ := by rw [convolution_mul, Real.norm_eq_abs]
    _ ≤ ∫ t, M * |g (x - t)| := norm_integral_le_of_norm_le hbd hle
    _ = M * ∫ y, |g y| := by
      rw [integral_const_mul, integral_sub_left_eq_self (fun y => |g y|) volume x]

/-- `η_R` vanishes off `𝔹̄(0, R)`, and so does every `D^α η_R`. -/
theorem tsupport_mixedPartial_mollifierScaled_subset {R : ℝ} (hR : 0 < R) {m : ℕ} (α : Fin m → Fin d) :
    tsupport (mixedPartial α (mollifierScaled d R)) ⊆ closedBall 0 R := by
  refine (tsupport_mixedPartial_subset _ α).trans (closure_minimal (fun y hy => ?_) isClosed_closedBall)
  rw [mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hy (mollifierScaled_eq_zero hR (not_le.1 hlt).le)

/-- The estimate behind lines 1035-1039: for `h` harmonic in `ℝ^d` and `R > 0`, if `|h| ≤ M` on `𝔹(x, R)`, then
`|D^α h(x)| ≤ M ∫ |D^α η_R|`; it is applied with `M` the supremum of line 1038 in `abs_mixedPartial_le_iSup`. By `h = h * η_R`
(`convolution_mollifierScaled_eq`), `D^α h = h * D^α η_R` (`mixedPartial_convolution`, "differentiating the kernel"), and
`abs_convolution_le`. -/
theorem abs_mixedPartial_le (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn univ h) {R : ℝ} (hR : 0 < R)
    {m : ℕ} (α : Fin m → Fin d) {x : EucSpace d} {M : ℝ} (hM : ∀ y ∈ ball x R, |h y| ≤ M) :
    |mixedPartial α h x| ≤ M * ∫ y, |mixedPartial α (mollifierScaled d R) y| := by
  have hcont : Continuous h := contDiffOn_univ.1 (hh.contDiffOn hd) |>.continuous
  have heq : h = convolution h (mollifierScaled d R) (ContinuousLinearMap.mul ℝ ℝ) volume :=
    funext fun y => (convolution_mollifierScaled_eq hd hh hR y).symm
  have hη := contDiff_mollifierScaled d R
  rw [heq, mixedPartial_convolution hcont.locallyIntegrable (hasCompactSupport_mollifierScaled hR) hη α]
  exact abs_convolution_le hd (contDiff_mixedPartial hη α).continuous
    (tsupport_mixedPartial_mollifierScaled_subset hR α) hM

/-- FILL (the supremum of line 1038 is a number): a continuous `h` is bounded on `𝔹(x, R)`, since it is bounded on the
compact `𝔹̄(x, R)`. -/
theorem bddAbove_abs_ball {h : EucSpace d → ℝ} (hcont : Continuous h) (x : EucSpace d) (R : ℝ) :
    BddAbove (range fun y : ball x R => |h (y : EucSpace d)|) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hy := hB y (ball_subset_closedBall y.2)
  rwa [Real.norm_eq_abs] at hy

/-- Solution of `x.harmonic-polynomial-growth`, lines 1034-1039, the first inequality of the display as printed: for `h`
harmonic in `ℝ^d` and `R > 0`, `|D^α h(x)| ≤ sup_{y ∈ 𝔹(x,R)} |h(y)| ∫ |D^α η_R(y)| dy`. The supremum is
`⨆ y ∈ 𝔹(x, R), |h(y)|`, with the side condition that `|h|` is bounded on the ball (`bddAbove_abs_ball`); then
`abs_mixedPartial_le` with `M` this supremum. -/
theorem abs_mixedPartial_le_iSup (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn univ h) {R : ℝ}
    (hR : 0 < R) {m : ℕ} (α : Fin m → Fin d) (x : EucSpace d) :
    |mixedPartial α h x| ≤
      (⨆ y : ball x R, |h (y : EucSpace d)|) * ∫ y, |mixedPartial α (mollifierScaled d R) y| := by
  have hcont : Continuous h := contDiffOn_univ.1 (hh.contDiffOn hd) |>.continuous
  exact abs_mixedPartial_le hd hh hR α fun y hy =>
    le_ciSup (f := fun y : ball x R => |h (y : EucSpace d)|) (bddAbove_abs_ball hcont x R) ⟨y, hy⟩

/-! ### Scaling (lines 1040-1044) -/

/-- The chain rule for the dilation: `∂_i [c F(R⁻¹ y)] = c R⁻¹ (∂_i F)(R⁻¹ y)` for `F` of class `C¹`. -/
theorem partialDeriv_comp_smul {F : EucSpace d → ℝ} (hF : ContDiff ℝ 1 F) (c R : ℝ) (i : Fin d) :
    partialDeriv i (fun y => c * F (R⁻¹ • y)) = fun y => (c * R⁻¹) * partialDeriv i F (R⁻¹ • y) := by
  funext y
  have hF' : HasFDerivAt F (fderiv ℝ F (R⁻¹ • y)) (R⁻¹ • y) :=
    ((hF.differentiable one_ne_zero) _).hasFDerivAt
  have hlin : HasFDerivAt (fun z : EucSpace d => R⁻¹ • z) (R⁻¹ • ContinuousLinearMap.id ℝ (EucSpace d)) y :=
    (hasFDerivAt_id y).const_smul R⁻¹
  have h2 : HasFDerivAt (fun z => c * F (R⁻¹ • z))
      (c • (fderiv ℝ F (R⁻¹ • y)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (EucSpace d))) y :=
    (hF'.comp y hlin).const_mul c
  simp only [partialDeriv]
  rw [h2.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]
  ring

/-- FILL (the dependence on `R` at lines 1040-1044): `D^α [c F(R⁻¹ ·)] = c R^{-|α|} (D^α F)(R⁻¹ ·)` for smooth `F`. -/
theorem mixedPartial_comp_smul {F : EucSpace d → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (R : ℝ) :
    ∀ {m : ℕ} (α : Fin m → Fin d) (c : ℝ),
      mixedPartial α (fun y => c * F (R⁻¹ • y)) = fun y => (c * R⁻¹ ^ m) * mixedPartial α F (R⁻¹ • y)
  | 0, _, c => by
    funext y
    simp [mixedPartial]
  | m + 1, α, c => by
    show partialDeriv (α 0) (mixedPartial (Fin.tail α) _) = _
    rw [mixedPartial_comp_smul hF R (Fin.tail α) c,
      partialDeriv_comp_smul ((contDiff_mixedPartial hF (Fin.tail α)).of_le (mod_cast le_top))]
    funext y
    show c * R⁻¹ ^ m * R⁻¹ * partialDeriv (α 0) (mixedPartial (Fin.tail α) F) (R⁻¹ • y) =
      c * R⁻¹ ^ (m + 1) * partialDeriv (α 0) (mixedPartial (Fin.tail α) F) (R⁻¹ • y)
    ring

/-- Lines 1040-1044, the dependence on `R`: `∫ |D^α η_R| = R^{-|α|} ∫ |D^α η|` for `R > 0`. FILL: `η_R(y) = R^{-d} η(R⁻¹ y)`,
`mixedPartial_comp_smul`, and the change of variables `y ↦ R⁻¹ y` (`integral_comp_inv_smul_of_nonneg`). -/
theorem integral_abs_mixedPartial_mollifierScaled {R : ℝ} (hR : 0 < R) {m : ℕ} (α : Fin m → Fin d) :
    ∫ y, |mixedPartial α (mollifierScaled d R) y| = R⁻¹ ^ m * ∫ y, |mixedPartial α (mollifier d) y| := by
  have hdef : mollifierScaled d R = fun y => (R ^ d)⁻¹ * mollifier d (R⁻¹ • y) := rfl
  rw [hdef, mixedPartial_comp_smul (contDiff_mollifier d) R α]
  have hc : 0 ≤ (R ^ d)⁻¹ * R⁻¹ ^ m := by positivity
  simp_rw [abs_mul ((R ^ d)⁻¹ * R⁻¹ ^ m), abs_of_nonneg hc]
  have key := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EucSpace d))
    (fun y => |mixedPartial α (mollifier d) y|) hR.le
  beta_reduce at key
  rw [integral_const_mul, key, finrank_euclideanSpace_fin, smul_eq_mul]
  generalize ∫ y, |mixedPartial α (mollifier d) y| = A
  have hRd : R ^ d ≠ 0 := pow_ne_zero _ hR.ne'
  rw [show (R ^ d)⁻¹ * R⁻¹ ^ m * (R ^ d * A) = R⁻¹ ^ m * A * ((R ^ d)⁻¹ * R ^ d) by ring, inv_mul_cancel₀ hRd,
    mul_one]

end LaplacianGrowth.Continuum.PolyGrowth
