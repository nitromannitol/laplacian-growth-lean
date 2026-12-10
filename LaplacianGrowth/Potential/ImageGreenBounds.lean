import LaplacianGrowth.Potential.ImageGreen
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform bounds for the derivatives of `h_η` and the error at the boundary

Book: `chapter-discrete-potential-theory.tex` ("DP"), proof of `l.killed-green-convergence`, Step 2 (DP 1407-1411: "its partial
derivatives of orders 1 to 4 are bounded by a constant `C = C(d, r, ε)`, uniformly in `η` with `|η| ≤ r - 2ε`") and Step 3
(DP 1440-1451, `eq:killed-green-boundary`).

* `imageGreen_deriv_bound` (DP 1409-1411). FILL (the book asserts the bound): for every order `k` there is `M` with
  `‖D^k h_η(z)‖ ≤ M` for all `|η| ≤ r - 2ε` and `|z| < r + ε`. The joint function `H(z, η) = 𝒢(ρ 𝐞₁) = greenProfile d (ρ²(z, η))`
  is `C^∞` on the open set `{ρ² > 0}` of pairs, since `ρ²` is a polynomial in `(z, η)` and `𝒢(ρ 𝐞₁)` is a smooth function of
  `ρ² > 0` (DP 1407-1408); the `k`-th derivative of `H` is continuous there; the set `{|z| ≤ r + ε, |η| ≤ r - 2ε}` is compact and
  lies in `{ρ² ≥ ε²}` (DP 1403-1405, `rhoSq_ge`); and the `k`-th derivative of `h_η` is the `k`-th derivative of `H` in the `z`
  variable at `(z, η)` (`iteratedFDeriv_imageGreen_eq`), of norm at most that of `D^k H`.
* `boundary_error` (DP 1440-1451, `eq:killed-green-boundary`): for `r ≤ |z| < r + ε` and `|η| ≤ r - 2ε`,
  `|𝒢(z - η) - h_η(z)| ≤ C (|z| - r)`. Following the book: `z' = r z/|z|` lies on `∂B` and `|z - z'| = |z| - r`; `𝒢(· - η)` and
  `h_η` agree at `z'` (`imageGreen_sphere`); `𝒢(· - η)` has gradient at most `C` where `|z - η| ≥ 2ε` (FILL, `abs_contGreen_sub_le`
  with `c = 2ε`, the radial form of "gradient at most `C`") and `h_η` has gradient at most `C` by `imageGreen_deriv_bound` with
  `k = 1`; the mean value inequality `Convex.norm_image_sub_le_of_norm_fderiv_le` on `𝔹(0, r + ε)` (convex, contains `z` and `z'`,
  hence the radial segment) gives the bound for `h_η`.
-/

open Set Metric
open LaplacianGrowth.ContGreenCalculus

namespace LaplacianGrowth.ImageGreen

variable {d : ℕ} {r ε : ℝ}

/-- The set `{(z, η) : ρ²(z, η) > 0}` is open (the pair is written `(z, η)`). -/
theorem isOpen_rhoSq_pos (r : ℝ) : IsOpen {p : EucSpace d × EucSpace d | 0 < rhoSq r p.2 p.1} :=
  isOpen_lt continuous_const (contDiff_rhoSq (n := 0) r).continuous

/-- `H(z, η) = 𝒢(ρ 𝐞₁) = greenProfile d (ρ²(z, η))` is `C^∞` on `{ρ² > 0}` (DP 1407-1408: "`ρ²` is a polynomial in `z` and
`η`, and `𝒢(ρ 𝐞₁)` is a smooth function of `ρ² > 0`"); the pair is written `(z, η)`. -/
theorem contDiffOn_joint (d : ℕ) (r : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : EucSpace d × EucSpace d => greenProfile d (rhoSq r p.2 p.1))
      {p : EucSpace d × EucSpace d | 0 < rhoSq r p.2 p.1} :=
  (greenProfile_contDiffOn d).comp (contDiff_rhoSq r).contDiffOn fun _ hp => hp

/-- The `k`-th derivative of `h_η` at `z` is the `k`-th derivative of `H(z, η) = greenProfile d (ρ²(z, η))` at `(z, η)`, evaluated on
vectors `(v, 0)` (the derivative in the `z` variable only), when `ρ²(z, η) > 0`. -/
theorem iteratedFDeriv_imageGreen_eq (hr : 0 < r) (k : ℕ) {η z : EucSpace d} (h : 0 < rhoSq r η z) :
    iteratedFDeriv ℝ k (imageGreen d r η) z =
      (iteratedFDeriv ℝ k (fun p : EucSpace d × EucSpace d => greenProfile d (rhoSq r p.2 p.1)) (z, η)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ (EucSpace d) (EucSpace d) := by
  set P : EucSpace d × EucSpace d → ℝ := fun p => greenProfile d (rhoSq r p.2 p.1) with hP
  set Q : EucSpace d × EucSpace d → ℝ := fun p => P (p + (0, η)) with hQ
  set g := ContinuousLinearMap.inl ℝ (EucSpace d) (EucSpace d) with hg
  set U : Set (EucSpace d × EucSpace d) := {p | 0 < rhoSq r p.2 p.1} with hU
  set V : Set (EucSpace d × EucSpace d) := (fun p => p + (0, η)) ⁻¹' U with hV
  have hUo : IsOpen U := isOpen_rhoSq_pos r
  have hVo : IsOpen V := hUo.preimage (continuous_id.add continuous_const)
  have hQV : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q V :=
    (contDiffOn_joint d r).comp (contDiff_id.add contDiff_const).contDiffOn fun _ hp => hp
  have hgV : IsOpen (g ⁻¹' V) := hVo.preimage g.continuous
  have hgz : g z + (0, η) = (z, η) := by simp [hg]
  have hcomp : imageGreen d r η = Q ∘ g := by
    funext w
    simp [hQ, hP, hg, imageGreen_eq_profile hr]
  have hx : g z ∈ V := by
    show g z + (0, η) ∈ U
    rw [hgz]
    exact h
  have hx' : z ∈ g ⁻¹' V := hx
  have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have key := g.iteratedFDerivWithin_comp_right hQV hVo.uniqueDiffOn hgV.uniqueDiffOn hx hk
  rw [iteratedFDerivWithin_of_isOpen k hgV hx', iteratedFDerivWithin_of_isOpen k hVo hx] at key
  rw [hcomp, key, hQ, iteratedFDeriv_comp_add_right, hgz]

/-- **Uniform bounds on the derivatives of `h_η`** (DP 1409-1411: "its partial derivatives of orders 1 to 4 are bounded by a
constant `C = C(d, r, ε)`, uniformly in `η` with `|η| ≤ r - 2ε`"; here for every order `k`). FILL: the book asserts the bound;
the proof is by compactness of `{|z| ≤ r + ε, |η| ≤ r - 2ε}`, which lies in `{ρ² ≥ ε²}`. -/
theorem imageGreen_deriv_bound (hr : 0 < r) (hε : 0 < ε) (k : ℕ) :
    ∃ M : ℝ, ∀ η : EucSpace d, ‖η‖ ≤ r - 2 * ε → ∀ z ∈ ball (0 : EucSpace d) (r + ε),
      ‖iteratedFDeriv ℝ k (imageGreen d r η) z‖ ≤ M := by
  set P : EucSpace d × EucSpace d → ℝ := fun p => greenProfile d (rhoSq r p.2 p.1) with hP
  set U : Set (EucSpace d × EucSpace d) := {p | 0 < rhoSq r p.2 p.1} with hU
  set K : Set (EucSpace d × EucSpace d) := closedBall (0 : EucSpace d) (r + ε) ×ˢ closedBall (0 : EucSpace d) (r - 2 * ε) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (iteratedFDeriv ℝ k P) U :=
    ContinuousOn.continuousOn_iteratedFDeriv (contDiffOn_joint d r) (isOpen_rhoSq_pos r)
      (WithTop.coe_le_coe.2 (by exact_mod_cast le_top))
  have hKU : K ⊆ U := fun p hp =>
    lt_of_lt_of_le (pow_pos hε 2)
      (rhoSq_ge hr hε (mem_closedBall_zero_iff.1 hp.1) (mem_closedBall_zero_iff.1 hp.2))
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hcont.mono hKU)
  refine ⟨M, fun η hη z hz => ?_⟩
  have hp : (z, η) ∈ K := ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz).le, mem_closedBall_zero_iff.2 hη⟩
  rw [iteratedFDeriv_imageGreen_eq hr k (hKU hp)]
  calc ‖(iteratedFDeriv ℝ k P (z, η)).compContinuousLinearMap fun _ => ContinuousLinearMap.inl ℝ (EucSpace d) (EucSpace d)‖
      ≤ ‖iteratedFDeriv ℝ k P (z, η)‖ * ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℝ (EucSpace d) (EucSpace d)‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ k P (z, η)‖ * 1 := by
        gcongr
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ _ _
    _ ≤ M := by simpa using hM _ hp

/-- **The error at the boundary** (DP 1440-1451, `eq:killed-green-boundary`): there is `C` such that for all `η` with `|η| ≤ r - 2ε`
and all `z` with `r ≤ |z| < r + ε`, `|𝒢(z - η) - h_η(z)| ≤ C (|z| - r)`. With `z' = r z/|z|` on the sphere, `|z - z'| = |z| - r`,
`𝒢(z' - η) = h_η(z')` (`imageGreen_sphere`), `𝒢(· - η)` is `lipG d (2ε)`-Lipschitz on `{|z - η| ≥ 2ε}` (FILL, DP 1443-1444,
`abs_contGreen_sub_le`) and `h_η` is `M`-Lipschitz on the convex ball `𝔹(0, r + ε)` by the bound for `k = 1`; `d ≥ 2` as in the
book's lemma. -/
theorem boundary_error (hd : 2 ≤ d) (hr : 0 < r) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ η : EucSpace d, ‖η‖ ≤ r - 2 * ε → ∀ z : EucSpace d, r ≤ ‖z‖ → ‖z‖ < r + ε →
      |contGreen d (z - η) - imageGreen d r η z| ≤ C * (‖z‖ - r) := by
  obtain ⟨M, hM⟩ := imageGreen_deriv_bound (d := d) hr hε 1
  refine ⟨lipG d (2 * ε) + M, fun η hη z hrz hzε => ?_⟩
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hr hrz
  set z' : EucSpace d := (r / ‖z‖) • z with hz'
  have hnz' : ‖z'‖ = r := by
    rw [hz', norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  have hzz' : ‖z - z'‖ = ‖z‖ - r := by
    have : z - z' = (1 - r / ‖z‖) • z := by rw [hz', sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg, sub_mul, one_mul, div_mul_cancel₀ _ hz0.ne']
    rw [sub_nonneg, div_le_one hz0]
    exact hrz
  -- the Green function part
  have h1 : |contGreen d (z - η) - contGreen d (z' - η)| ≤ lipG d (2 * ε) * (‖z‖ - r) := by
    have hw : 2 * ε ≤ ‖z - η‖ := by
      have := norm_sub_norm_le z η
      linarith
    have hw' : 2 * ε ≤ ‖z' - η‖ := by
      have := norm_sub_norm_le z' η
      linarith
    have := abs_contGreen_sub_le hd (by positivity : (0 : ℝ) < 2 * ε) hw hw'
    rwa [sub_sub_sub_cancel_right, hzz'] at this
  -- the image Green function part
  have h2 : |imageGreen d r η z' - imageGreen d r η z| ≤ M * (‖z‖ - r) := by
    have hdiff : ∀ x ∈ ball (0 : EucSpace d) (r + ε), DifferentiableAt ℝ (imageGreen d r η) x := fun x hx =>
      ((imageGreen_contDiffOn_top hr hε hη).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have hbd : ∀ x ∈ ball (0 : EucSpace d) (r + ε), ‖fderiv ℝ (imageGreen d r η) x‖ ≤ M := fun x hx => by
      simpa using hM η hη x hx
    have hzm : z ∈ ball (0 : EucSpace d) (r + ε) := mem_ball_zero_iff.2 hzε
    have hz'm : z' ∈ ball (0 : EucSpace d) (r + ε) := mem_ball_zero_iff.2 (by rw [hnz']; linarith)
    have := (convex_ball (0 : EucSpace d) (r + ε)).norm_image_sub_le_of_norm_fderiv_le hdiff hbd hzm hz'm
    rw [Real.norm_eq_abs, norm_sub_rev, hzz'] at this
    exact this
  calc |contGreen d (z - η) - imageGreen d r η z|
      = |(contGreen d (z - η) - contGreen d (z' - η)) + (imageGreen d r η z' - imageGreen d r η z)| := by
        rw [imageGreen_sphere hr η hnz']
        congr 1
        ring
    _ ≤ |contGreen d (z - η) - contGreen d (z' - η)| + |imageGreen d r η z' - imageGreen d r η z| := abs_add_le _ _
    _ ≤ lipG d (2 * ε) * (‖z‖ - r) + M * (‖z‖ - r) := add_le_add h1 h2
    _ = (lipG d (2 * ε) + M) * (‖z‖ - r) := by ring

end LaplacianGrowth.ImageGreen
