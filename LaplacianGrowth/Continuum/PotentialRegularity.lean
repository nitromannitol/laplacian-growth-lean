import LaplacianGrowth.Continuum.GreenIntegrable
import LaplacianGrowth.Continuum.NewtonShell
import LaplacianGrowth.Continuum.DistributionalSuper
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Regularity of the potentials `𝒢σ` (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Lemma `l.potential-regularity` (statement lines 1205-1211, proof lines 1213-1237): for `d ≥ 2` and `σ` bounded,
measurable, with compact support, (a) the potential `𝒢σ` is continuous, and (b) if `σ` is `C²`, then `𝒢σ` is `C²` and
`Δ𝒢σ = 𝒢(Δσ)`. The potential `𝒢σ` is the library's `contPotential d σ` (`eq:thepotential`, lines 966-969). The proof is
the book's, in the book's order. Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* Line 1214, "Choose `R > 0` so that `σ` vanishes outside `𝔹(0, R)`": `GreenIntegrable.exists_notMem_ball_eq_zero`.
* Lines 1216-1222, (a), the displayed bound `|𝒢σ(x) - 𝒢σ(x')| ≤ ‖σ‖_∞ ∫_{𝔹(0, R)} |𝒢(x - y) - 𝒢(x' - y)| dy`:
  `abs_contPotential_sub_le` (here `M` is the bound of `|σ|`, the book's `‖σ‖_∞`).
* Lines 1223-1225, "If `|x' - x| < 1`, the right side is at most `‖σ‖_∞` times the `L¹` distance between the integrable
  function `𝒢 1_{𝔹(0, |x|+R+1)}` and its translate by `x' - x`": `integrable_indicator_ball_contGreen` (the function is
  integrable: `GreenIntegrable.integrableOn_ball_contGreen`) and `setIntegral_abs_contGreen_sub_le` (FILL: for
  `y ∈ 𝔹(0, R)` both `x - y` and `x' - y` lie in `𝔹(0, |x|+R+1)`, and the change of variables `w = x - y`).
* Lines 1225-1226, "this distance tends to `0` as `x' → x` since translation is continuous in `L¹`":
  `tendsto_integral_abs_sub_comp_add`, from Mathlib's continuity of the composition with measure preserving continuous
  maps in `Lᵖ`, `1 ≤ p < ∞` (`Continuous.compMeasurePreservingLp`), for the translations `w ↦ w + h`; and
  `continuous_contPotential`, part (a).
* Lines 1228-1232, (b), "Write `𝒢σ(x) = ∫ 𝒢(z) σ(x - z) dz`": `contPotential_eq_convolution_swap` (Mathlib's convolution
  `𝒢 ⋆ σ`, `convolution_flip`) and `contPotential_apply_swap`.
* Lines 1233-1236, "The derivatives of `σ` up to order two are bounded and, for `x` in a bounded set, the functions
  `z ↦ σ(x - z)` vanish outside a common ball. Since `𝒢` is locally integrable, the dominated convergence theorem allows us
  to differentiate twice under the integral sign": Mathlib's differentiation under the integral sign of `∫ f(z) g(x - z) dz`
  for `f` locally integrable and `g` of class `C^n` with compact support (`HasCompactSupport.contDiff_convolution_right`,
  `HasCompactSupport.hasFDerivAt_convolution_right`, proved by dominated convergence with these two facts), with
  `f = 𝒢` (`GreenIntegrable.locallyIntegrable_contGreen`) and `g = σ`: `contDiff_contPotential` (`𝒢σ` is `C²`). The
  identity `Δ𝒢σ = 𝒢(Δσ)` (FILL: the book leaves the computation to the reader): differentiate twice under the integral
  sign in each direction `𝐞_i` (`DistributionalSuper.fderiv_convolution_apply`) and sum over `i`
  (`euclLaplacian_convolution_right`, `euclLaplacian_contPotential`).
* `potential_regularity`: the lemma, (a) and (b) together.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.PotentialRegularity

variable {d : ℕ}

/-! ### (a) The potential `𝒢σ` is continuous (lines 1216-1226) -/

section Continuity

/-- Translation is continuous in `L¹` (book lines 1225-1226): for `g` integrable on `ℝ^d`,
`∫ |g(w) - g(w + h)| dw → 0` as `h → 0`. This is Mathlib's continuity of `(f, φ) ↦ f ∘ φ` on `Lᵖ × C(X, Y)` for measure
preserving `φ`, `1 ≤ p < ∞` (`Continuous.compMeasurePreservingLp`), applied to `p = 1` and the translations `w ↦ w + h`,
which depend continuously on `h`. -/
theorem tendsto_integral_abs_sub_comp_add {g : EucSpace d → ℝ} (hg : Integrable g) :
    Tendsto (fun h : EucSpace d => ∫ w, |g w - g (w + h)|) (𝓝 0) (𝓝 0) := by
  set T : C(EucSpace d, C(EucSpace d, EucSpace d)) :=
    (ContinuousMap.mk (fun p : EucSpace d × EucSpace d => p.2 + p.1) (by fun_prop)).curry with hT_def
  have hTapp : ∀ h w, T h w = w + h := fun _ _ => rfl
  have hT : ∀ h, MeasurePreserving (T h) volume volume := fun h => by
    have hfun : (T h : EucSpace d → EucSpace d) = fun w => w + h := funext (hTapp h)
    rw [hfun]
    exact measurePreserving_add_right volume h
  have hF : Continuous fun h : EucSpace d => Lp.compMeasurePreserving (T h) (hT h) (hg.toL1 g) :=
    continuous_const.compMeasurePreservingLp T.continuous hT ENNReal.one_ne_top
  have hdist : ∀ h : EucSpace d, dist (Lp.compMeasurePreserving (T h) (hT h) (hg.toL1 g))
      (Lp.compMeasurePreserving (T 0) (hT 0) (hg.toL1 g)) = ∫ w, |g w - g (w + h)| := by
    intro h
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    have h1 := Lp.coeFn_sub (Lp.compMeasurePreserving (T h) (hT h) (hg.toL1 g))
      (Lp.compMeasurePreserving (T 0) (hT 0) (hg.toL1 g))
    have h2 := Lp.coeFn_compMeasurePreserving (hg.toL1 g) (hT h)
    have h3 := Lp.coeFn_compMeasurePreserving (hg.toL1 g) (hT 0)
    have h4 := (hT h).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toL1
    have h5 := (hT 0).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toL1
    filter_upwards [h1, h2, h3, h4, h5] with w e1 e2 e3 e4 e5
    simp only [Pi.sub_apply, Function.comp_apply] at e1 e2 e3 e4 e5
    rw [e1, e2, e3, e4, e5, hTapp, hTapp, add_zero, Real.norm_eq_abs, abs_sub_comm]
  have hlim := tendsto_iff_dist_tendsto_zero.1 (hF.tendsto 0)
  simp only [hdist] at hlim
  exact hlim

/-- `𝒢 1_{𝔹(0, ρ)}` is integrable on `ℝ^d` (book lines 1224-1225, "the integrable function `𝒢 1_{𝔹(0, |x|+R+1)}`"),
since `𝒢` is integrable on balls (`GreenIntegrable.integrableOn_ball_contGreen`). -/
theorem integrable_indicator_ball_contGreen (hd : 2 ≤ d) (ρ : ℝ) :
    Integrable ((ball (0 : EucSpace d) ρ).indicator (contGreen d)) :=
  (integrable_indicator_iff measurableSet_ball).2 (GreenIntegrable.integrableOn_ball_contGreen hd ρ)

variable {σ : EucSpace d → ℝ} {M R : ℝ}

/-- The displayed bound of book lines 1216-1222: for `σ` measurable, `|σ| ≤ M`, `σ = 0` off `𝔹(0, R)`,
`|𝒢σ(x) - 𝒢σ(x')| ≤ M ∫_{𝔹(0, R)} |𝒢(x - y) - 𝒢(x' - y)| dy`. -/
theorem abs_contPotential_sub_le (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hR : ∀ y, y ∉ ball (0 : EucSpace d) R → σ y = 0) (x x' : EucSpace d) :
    |contPotential d σ x - contPotential d σ x'| ≤
      M * ∫ y in ball (0 : EucSpace d) R, |contGreen d (x - y) - contGreen d (x' - y)| := by
  have hint : ∀ z, Integrable (fun y => contGreen d (z - y) * σ y) := fun z =>
    (GreenIntegrable.integrable_mul_contGreen_sub hd hσ hM hR z).congr
      (Eventually.of_forall fun y => mul_comm _ _)
  have hdiff : contPotential d σ x - contPotential d σ x' =
      ∫ y, (contGreen d (x - y) - contGreen d (x' - y)) * σ y := by
    rw [contPotential_apply, contPotential_apply, ← integral_sub (hint x) (hint x')]
    simp only [sub_mul]
  have hzero : ∀ y, y ∉ ball (0 : EucSpace d) R → (contGreen d (x - y) - contGreen d (x' - y)) * σ y = 0 :=
    fun y hy => by rw [hR y hy, mul_zero]
  have hI : IntegrableOn (fun y => |contGreen d (x - y) - contGreen d (x' - y)|) (ball (0 : EucSpace d) R) :=
    ((NewtonShell.integrableOn_contGreen_sub_ball hd x 0 R).sub
      (NewtonShell.integrableOn_contGreen_sub_ball hd x' 0 R)).abs
  rw [hdiff, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc |∫ y in ball (0 : EucSpace d) R, (contGreen d (x - y) - contGreen d (x' - y)) * σ y|
      ≤ ∫ y in ball (0 : EucSpace d) R, |(contGreen d (x - y) - contGreen d (x' - y)) * σ y| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (ball (0 : EucSpace d) R))
            (fun y => (contGreen d (x - y) - contGreen d (x' - y)) * σ y)
    _ ≤ ∫ y in ball (0 : EucSpace d) R, M * |contGreen d (x - y) - contGreen d (x' - y)| := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) (hI.const_mul M)
          (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
    _ = M * ∫ y in ball (0 : EucSpace d) R, |contGreen d (x - y) - contGreen d (x' - y)| :=
        integral_const_mul _ _

/-- Book lines 1223-1225: for `|x' - x| < 1`, `∫_{𝔹(0, R)} |𝒢(x - y) - 𝒢(x' - y)| dy` is at most the `L¹` distance
`∫ |g(w) - g(w + (x' - x))| dw` between `g = 𝒢 1_{𝔹(0, |x|+R+1)}` and its translate by `x' - x`. FILL: for `y ∈ 𝔹(0, R)`
both `x - y` and `x' - y` lie in `𝔹(0, |x|+R+1)`, so `𝒢` may be replaced by `g` there; then enlarge the domain of
integration to `ℝ^d` and change variables `w = x - y` (`integral_sub_left_eq_self`). -/
theorem setIntegral_abs_contGreen_sub_le (hd : 2 ≤ d) {x x' : EucSpace d} (hx' : ‖x' - x‖ < 1) :
    ∫ y in ball (0 : EucSpace d) R, |contGreen d (x - y) - contGreen d (x' - y)| ≤
      ∫ w, |(ball (0 : EucSpace d) (‖x‖ + R + 1)).indicator (contGreen d) w -
        (ball (0 : EucSpace d) (‖x‖ + R + 1)).indicator (contGreen d) (w + (x' - x))| := by
  set g := (ball (0 : EucSpace d) (‖x‖ + R + 1)).indicator (contGreen d) with hg
  have hgi : Integrable g := integrable_indicator_ball_contGreen hd _
  have hmem : ∀ y ∈ ball (0 : EucSpace d) R,
      x - y ∈ ball (0 : EucSpace d) (‖x‖ + R + 1) ∧ x' - y ∈ ball (0 : EucSpace d) (‖x‖ + R + 1) := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    have hxy : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    have hx'y : ‖x' - y‖ ≤ ‖x' - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [mem_ball_zero_iff, mem_ball_zero_iff]
    constructor <;> linarith
  have hF : Integrable (fun y => |g (x - y) - g (x' - y)|) :=
    ((hgi.comp_sub_left x).sub (hgi.comp_sub_left x')).abs
  calc ∫ y in ball (0 : EucSpace d) R, |contGreen d (x - y) - contGreen d (x' - y)|
      = ∫ y in ball (0 : EucSpace d) R, |g (x - y) - g (x' - y)| := by
        refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
        simp only [hg, indicator_of_mem (hmem y hy).1, indicator_of_mem (hmem y hy).2]
    _ ≤ ∫ y, |g (x - y) - g (x' - y)| :=
        setIntegral_le_integral hF (Eventually.of_forall fun y => abs_nonneg _)
    _ = ∫ w, |g w - g (w + (x' - x))| := by
        rw [← integral_sub_left_eq_self (fun w => |g w - g (w + (x' - x))|) volume x]
        congr 1
        funext y
        rw [show x - y + (x' - x) = x' - y by abel]

/-- `l.potential-regularity` (a) (book lines 1208, 1216-1226): for `d ≥ 2` and `σ` measurable, bounded, with compact
support, the potential `𝒢σ` is continuous. At `x`, for `|x' - x| < 1`, `|𝒢σ(x') - 𝒢σ(x)|` is at most `M` times the `L¹`
distance between `g = 𝒢 1_{𝔹(0, |x|+R+1)}` and its translate by `x' - x` (`abs_contPotential_sub_le`,
`setIntegral_abs_contGreen_sub_le`), which tends to `0` (`tendsto_integral_abs_sub_comp_add`). -/
theorem continuous_contPotential (hd : 2 ≤ d) (hσ : Measurable σ) (hM : ∀ y, |σ y| ≤ M)
    (hc : HasCompactSupport σ) : Continuous (contPotential d σ) := by
  obtain ⟨R, hR⟩ := GreenIntegrable.exists_notMem_ball_eq_zero hc
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine continuous_iff_continuousAt.2 fun x => ?_
  set g := (ball (0 : EucSpace d) (‖x‖ + R + 1)).indicator (contGreen d) with hg
  have hlim : Tendsto (fun x' => M * ∫ w, |g w - g (w + (x' - x))|) (𝓝 x) (𝓝 0) := by
    have h1 : Tendsto (fun x' : EucSpace d => x' - x) (𝓝 x) (𝓝 0) := by
      simpa using (tendsto_id.sub_const x : Tendsto (fun x' : EucSpace d => x' - x) (𝓝 x) (𝓝 (x - x)))
    have h2 := ((tendsto_integral_abs_sub_comp_add (integrable_indicator_ball_contGreen hd
      (‖x‖ + R + 1))).comp h1).const_mul M
    simpa only [mul_zero, Function.comp_def] using h2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x' => norm_nonneg _) ?_ hlim
  filter_upwards [ball_mem_nhds x one_pos] with x' hx'
  rw [Real.norm_eq_abs, abs_sub_comm]
  refine (abs_contPotential_sub_le hd hσ hM hR x x').trans (mul_le_mul_of_nonneg_left ?_ hM0)
  exact setIntegral_abs_contGreen_sub_le hd (by rwa [mem_ball, dist_eq_norm] at hx')

end Continuity

/-! ### (b) Differentiation under the integral sign (lines 1228-1236) -/

section Differentiation

/-- Book lines 1228-1232: `𝒢σ(x) = ∫ 𝒢(z) σ(x - z) dz`, i.e. the potential is also Mathlib's convolution `𝒢 ⋆ σ`
(`convolution_flip`; the product of reals is commutative). -/
theorem contPotential_eq_convolution_swap (σ : EucSpace d → ℝ) :
    contPotential d σ = convolution (contGreen d) σ (ContinuousLinearMap.mul ℝ ℝ) volume := by
  have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by
    ext
    simp
  rw [contPotential, ← convolution_flip, hflip]

/-- The display of book lines 1229-1231: `𝒢σ(x) = ∫ 𝒢(z) σ(x - z) dz`. -/
theorem contPotential_apply_swap (σ : EucSpace d → ℝ) (x : EucSpace d) :
    contPotential d σ x = ∫ z, contGreen d z * σ (x - z) := by
  rw [contPotential_eq_convolution_swap, convolution_mul]

/-- `Δ(f ⋆ g) = f ⋆ Δg` for `f` locally integrable and `g` of class `C²` with compact support (book lines 1233-1236, FILL:
the Laplacian after differentiating twice under the integral sign): `∂_i(∂_i(f ⋆ g)) = f ⋆ ∂_i(∂_i g)` by
`DistributionalSuper.fderiv_convolution_apply` twice (Mathlib's differentiation under the integral sign,
`HasCompactSupport.hasFDerivAt_convolution_right`), summed over `i`. -/
theorem euclLaplacian_convolution_right {f g : EucSpace d → ℝ} (hf : LocallyIntegrable f volume)
    (hg : ContDiff ℝ 2 g) (hcg : HasCompactSupport g) (x : EucSpace d) :
    euclLaplacian d (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) x =
      convolution f (euclLaplacian d g) (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  have hF : ContDiff ℝ 2 (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    hcg.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (n := 2) hf hg
  have hg1 : ∀ e : EucSpace d, ContDiff ℝ 1 (fun z => fderiv ℝ g z e) := fun e =>
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgLap : euclLaplacian d g = fun z => ∑ i ∈ Finset.univ,
      fderiv ℝ (fun w => fderiv ℝ g w (eucBasis d i)) z (eucBasis d i) :=
    funext fun z =>
      DistributionalSuper.euclLaplacian_eq_sum_fderiv_apply isOpen_univ hg.contDiffOn (mem_univ z)
  have hcont : ∀ i, Continuous (fun z => fderiv ℝ (fun w => fderiv ℝ g w (eucBasis d i)) z (eucBasis d i)) :=
    fun i => ((hg1 (eucBasis d i)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : ∀ i, HasCompactSupport
      (fun z => fderiv ℝ (fun w => fderiv ℝ g w (eucBasis d i)) z (eucBasis d i)) :=
    fun i => (hcg.fderiv_apply ℝ (eucBasis d i)).fderiv_apply ℝ (eucBasis d i)
  rw [DistributionalSuper.euclLaplacian_eq_sum_fderiv_apply isOpen_univ hF.contDiffOn (mem_univ x), hgLap,
    DistributionalSuper.convolution_sum_right Finset.univ hf hcont hcs]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : (fun w => fderiv ℝ (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) w (eucBasis d i)) =
      convolution f (fun z => fderiv ℝ g z (eucBasis d i)) (ContinuousLinearMap.mul ℝ ℝ) volume :=
    funext fun w => DistributionalSuper.fderiv_convolution_apply hf (hg.of_le (by norm_num)) hcg w _
  rw [h4]
  exact DistributionalSuper.fderiv_convolution_apply hf (hg1 _) (hcg.fderiv_apply ℝ (eucBasis d i)) x _

variable {σ : EucSpace d → ℝ}

/-- `l.potential-regularity` (b), first half (book lines 1209, 1228-1236): for `d ≥ 2` and `σ` of class `C²` with compact
support, `𝒢σ = 𝒢 ⋆ σ` is `C²`: differentiate twice under the integral sign, `𝒢` being locally integrable
(`HasCompactSupport.contDiff_convolution_right`, `GreenIntegrable.locallyIntegrable_contGreen`).
DIFFERENCE OF FORM (E-050): lines 1233-1236 (differentiation under the integral by
dominated convergence) are Mathlib's `HasCompactSupport.contDiff_convolution_right`, proved by that argument. -/
theorem contDiff_contPotential (hd : 2 ≤ d) (hσ : ContDiff ℝ 2 σ) (hc : HasCompactSupport σ) :
    ContDiff ℝ 2 (contPotential d σ) := by
  rw [contPotential_eq_convolution_swap]
  exact hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (n := 2)
    (GreenIntegrable.locallyIntegrable_contGreen hd) hσ

/-- `l.potential-regularity` (b), second half (book lines 1209, 1228-1236): for `d ≥ 2` and `σ` of class `C²` with compact
support, `Δ𝒢σ = 𝒢(Δσ)` (`euclLaplacian_convolution_right` with `f = 𝒢`, `g = σ`). -/
theorem euclLaplacian_contPotential (hd : 2 ≤ d) (hσ : ContDiff ℝ 2 σ) (hc : HasCompactSupport σ)
    (x : EucSpace d) : euclLaplacian d (contPotential d σ) x = contPotential d (euclLaplacian d σ) x := by
  rw [contPotential_eq_convolution_swap, contPotential_eq_convolution_swap]
  exact euclLaplacian_convolution_right (GreenIntegrable.locallyIntegrable_contGreen hd) hσ hc x

end Differentiation

/-- `l.potential-regularity` (book lines 1205-1237): for `d ≥ 2` and `σ` bounded, measurable, with compact support,
(a) `𝒢σ` is continuous (`continuous_contPotential`); (b) if `σ` is `C²`, then `𝒢σ` is `C²` and `Δ𝒢σ = 𝒢(Δσ)`
(`contDiff_contPotential`, `euclLaplacian_contPotential`). -/
theorem potential_regularity (hd : 2 ≤ d) {σ : EucSpace d → ℝ} (hσ : Measurable σ) {M : ℝ}
    (hM : ∀ y, |σ y| ≤ M) (hc : HasCompactSupport σ) :
    Continuous (contPotential d σ) ∧
      (ContDiff ℝ 2 σ → ContDiff ℝ 2 (contPotential d σ) ∧
        ∀ x, euclLaplacian d (contPotential d σ) x = contPotential d (euclLaplacian d σ) x) :=
  ⟨continuous_contPotential hd hσ hM hc, fun h2 =>
    ⟨contDiff_contPotential hd h2 hc, euclLaplacian_contPotential hd h2 hc⟩⟩

end LaplacianGrowth.Continuum.PotentialRegularity
