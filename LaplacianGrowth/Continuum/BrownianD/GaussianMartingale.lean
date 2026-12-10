import LaplacianGrowth.Continuum.BrownianD.Bridge
import LaplacianGrowth.Continuum.BrownianD.GaussHeat
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Adapted

/-!
# `eq:gaussian-martingale`: `g(Z_t) - ½ ∫_0^t Δg(Z_r) dr` is a martingale

Book: `chapter-solutions.tex` (pin `65beea4`), solution of `x.brownian-motion-superharmonic-nonnegative`, lines
1327-1335: "Integrating over `0 ≤ a ≤ √(t-s)`, substituting `v = a²` and taking `z = Z_s`, we find by
Fubini's theorem (since `Z_t - Z_s` is independent of `(Z_r)_{0 ≤ r ≤ s}` with the law of `√(t-s) N`) that
`g(Z_t) - ½ ∫_0^t Δg(Z_r) dr` is a martingale."

Objects. Brownian motion in `ℝ^d` is `IsBrownianEuc P Z x` with measurable values (`hm`) and continuous paths
(`hcont`); the filtration is `Filtration.natural Z fun t => (hm t).stronglyMeasurable` (as in the frozen statement of
`x.brownian-motion-superharmonic-nonnegative`). `g ∈ C_c²(ℝ^d)` is `ContDiff ℝ 2 g`, `HasCompactSupport g`; `Δ` is
`euclLaplacian d`; `N` is `stdGaussian (EucSpace d)` (as in `GaussHeat`). The time integral `∫_0^t Δg(Z_r) dr` is the
interval integral over `r ∈ [0, t] ⊂ ℝ` of `Δg(Z_{r⁺})`, `r⁺ = Real.toNNReal r`.

Route, as printed. For `s ≤ t` and an event `A` of the past at time `s`:
1. (lines 1328-1330, "taking `z = Z_s` ... since `Z_t - Z_s` is independent of `(Z_r)_{r ≤ s}` with the law of
   `√(t-s) N`", Fubini's theorem for the pair) `setIntegral_comp_eq_setIntegral_gaussian`:
   `∫_A h(Z_t) dP = ∫_A E_N h(Z_s + √(t-s) N) dP`.
2. (line 1327, the heat identity of `GaussHeat` at `z = Z_s`) `E_N g(Z_s + √(t-s) N) = g(Z_s) + ½ ∫_0^{t-s} E_N Δg(Z_s + √v N) dv`.
3. (line 1328, "by Fubini's theorem", in the time variable) `setIntegral_heat_term_eq`:
   `∫_A ∫_0^{t-s} E_N Δg(Z_s + √v N) dv dP = ∫_A ∫_s^t Δg(Z_r) dr dP` (swap, step 1 for `Δg` at time `s + v`, swap back).
4. (line 1331-1334, the martingale) `setIntegral_gaussianMartingale_eq`, `martingale_gaussianMartingale`.
FILL (not printed): measurability, integrability, adaptedness of the time integral, the bound
`|M_t| ≤ sup|g| + (t/2) sup|Δg|` and the continuity of the paths of `M` (used at line 1335 for stopping).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LaplacianGrowth.Continuum.GaussianMartingale

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.Continuum.GaussHeat

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {Z : ℝ≥0 → Ω → EucSpace d} {x : EucSpace d}

local notation "γ" => stdGaussian (EucSpace d)

/-- The process `M_t = g(Z_t) - ½ ∫_0^t Δg(Z_r) dr` of `eq:gaussian-martingale` (line 1332). -/
def gaussianMartingale (g : EucSpace d → ℝ) (Z : ℝ≥0 → Ω → EucSpace d) : ℝ≥0 → Ω → ℝ :=
  fun t ω => g (Z t ω) - 1 / 2 * ∫ r in (0 : ℝ)..(t : ℝ), euclLaplacian d g (Z r.toNNReal ω)

/-! ### Continuity of Gaussian averages (FILL) -/

/-- `z ↦ E h(z + cN)` is continuous for `h` bounded and continuous. -/
theorem continuous_integral_comp_add_const_smul {h : EucSpace d → ℝ} (hh : Continuous h) {C : ℝ}
    (hC : ∀ y, |h y| ≤ C) (c : ℝ) : Continuous fun z : EucSpace d => ∫ n, h (z + c • n) ∂γ := by
  refine continuous_of_dominated (bound := fun _ => C) (fun z => ?_) (fun z => ae_of_all _ fun n => ?_)
    (integrable_const C) (ae_of_all _ fun n => ?_)
  · exact (hh.comp (by fun_prop : Continuous fun n : EucSpace d => z + c • n)).aestronglyMeasurable
  · simpa using hC _
  · exact hh.comp (by fun_prop : Continuous fun z : EucSpace d => z + c • n)

/-- `v ↦ E h(z + √v N)` is continuous for `h` bounded and continuous. -/
theorem continuous_integral_comp_add_sqrt_smul {h : EucSpace d → ℝ} (hh : Continuous h) {C : ℝ}
    (hC : ∀ y, |h y| ≤ C) (z : EucSpace d) : Continuous fun v : ℝ => ∫ n, h (z + √v • n) ∂γ := by
  refine continuous_of_dominated (bound := fun _ => C) (fun v => ?_) (fun v => ae_of_all _ fun n => ?_)
    (integrable_const C) (ae_of_all _ fun n => ?_)
  · exact (hh.comp (by fun_prop : Continuous fun n : EucSpace d => z + √v • n)).aestronglyMeasurable
  · simpa using hC _
  · exact hh.comp (by fun_prop : Continuous fun v : ℝ => z + √v • n)

/-! ### Step 1: the increment `Z_t - Z_s`, independent of the past with the law of `√(t-s) N` (lines 1328-1330) -/

/-- Lines 1327-1330, "taking `z = Z_s`, we find by Fubini's theorem (since `Z_t - Z_s` is independent of
`(Z_r)_{0 ≤ r ≤ s}` with the law of `√(t-s) N`)": for an event `A` of the past at time `s` and `h` bounded and
continuous, `∫_A h(Z_t) dP = ∫_A E_N h(Z_s + √(t-s) N) dP`. The pair `((Z_s, 1_A), Z_t - Z_s)` has the product law
(independence, `IsBrownianEuc.indep_sub`), the second factor is the image of `N` under `√(t-s) ·`
(`IsBrownianEuc.map_sub`), and Fubini's theorem (`integral_prod`) integrates out the second factor. -/
theorem setIntegral_comp_eq_setIntegral_gaussian (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[Filtration.natural Z (fun t => (hm t).stronglyMeasurable) s] A)
    {h : EucSpace d → ℝ} (hh : Continuous h) {C : ℝ} (hC : ∀ y, |h y| ≤ C) :
    ∫ ω in A, h (Z t ω) ∂P = ∫ ω in A, (∫ n, h (Z s ω + √((t : ℝ) - s) • n) ∂γ) ∂P := by
  set ℱ := Filtration.natural Z (fun t => (hm t).stronglyMeasurable) with hℱ
  set c : ℝ := √((t : ℝ) - s) with hc
  set Y : Ω → EucSpace d := fun ω => Z t ω - Z s ω with hY
  set X : Ω → EucSpace d × ℝ := fun ω => (Z s ω, A.indicator (fun _ => (1 : ℝ)) ω) with hX
  have hA' : MeasurableSet A := ℱ.le s A hA
  have hXs : Measurable[ℱ s] X :=
    ((Filtration.stronglyAdapted_natural (fun t => (hm t).stronglyMeasurable) s).measurable).prodMk
      (measurable_const.indicator hA)
  have hXm : Measurable X := hXs.mono (ℱ.le s) le_rfl
  have hYm : Measurable Y := (hm t).sub (hm s)
  have hXY : IndepFun X Y P :=
    (IndepFun_iff_Indep X Y P).2 (indep_of_indep_of_le_left (hZ.indep_sub hm hcont hst) hXs.comap_le)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hXY
  have hlaw : P.map Y = (stdGaussian (EucSpace d)).map (fun v => c • v) := hZ.map_sub hst
  set F : (EucSpace d × ℝ) × EucSpace d → ℝ := fun p => p.1.2 * h (p.1.1 + p.2) with hF
  have hFc : Continuous F := by fun_prop
  have hqc : Continuous fun q : EucSpace d × ℝ => |q.2| * C := by fun_prop
  have hFint : Integrable F ((P.map X).prod (P.map Y)) := by
    have h1 : Integrable (fun q : EucSpace d × ℝ => |q.2| * C) (P.map X) := by
      rw [integrable_map_measure hqc.aestronglyMeasurable hXm.aemeasurable]
      refine Integrable.of_bound (hqc.measurable.comp hXm).aestronglyMeasurable |C| (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ A <;> simp [hX, hω]
    refine (h1.comp_fst (P.map Y)).mono' hFc.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, hF, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  have hφc : Continuous fun q : EucSpace d × ℝ => q.2 * ∫ n, h (q.1 + c • n) ∂γ :=
    continuous_snd.mul ((continuous_integral_comp_add_const_smul hh hC c).comp continuous_fst)
  have lhs : ∫ ω in A, h (Z t ω) ∂P = ∫ ω, F (X ω, Y ω) ∂P := by
    rw [← integral_indicator hA']
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ A <;> simp [hω, hF, hX, hY]
  have rhs : ∫ ω in A, (∫ n, h (Z s ω + c • n) ∂γ) ∂P =
      ∫ ω, (X ω).2 * ∫ n, h ((X ω).1 + c • n) ∂γ ∂P := by
    rw [← integral_indicator hA']
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ A <;> simp [hω, hX]
  have e1 : ∫ p, F p ∂(P.map fun ω => (X ω, Y ω)) = ∫ ω, F (X ω, Y ω) ∂P :=
    integral_map (hXm.prodMk hYm).aemeasurable hFc.aestronglyMeasurable
  have e2 : ∫ q, (q.2 * ∫ n, h (q.1 + c • n) ∂γ) ∂(P.map X) =
      ∫ ω, (X ω).2 * ∫ n, h ((X ω).1 + c • n) ∂γ ∂P :=
    integral_map hXm.aemeasurable hφc.aestronglyMeasurable
  rw [lhs, rhs, ← e1, ← e2, hmap, integral_prod F hFint]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have e3 : ∫ y, F (q, y) ∂((stdGaussian (EucSpace d)).map fun v => c • v) = ∫ n, F (q, c • n) ∂γ :=
    integral_map (measurable_const_smul c).aemeasurable
      (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  simp only
  rw [hlaw, e3, ← integral_const_mul]

/-! ### Fubini's theorem in the time variable (FILL: measurability and integrability) -/

/-- Fubini's theorem for a bounded jointly measurable `F(v, ω)`, `v ∈ [a, b]`, `ω ∈ A`. -/
theorem setIntegral_intervalIntegral_swap {F : ℝ → Ω → ℝ} (hF : Measurable (Function.uncurry F)) {C : ℝ}
    (hC : ∀ v ω, |F v ω| ≤ C) (A : Set Ω) {a b : ℝ} (hab : a ≤ b) :
    ∫ ω in A, (∫ v in a..b, F v ω) ∂P = ∫ v in a..b, ∫ ω in A, F v ω ∂P := by
  simp_rw [intervalIntegral.integral_of_le hab]
  haveI : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  refine integral_integral_swap ?_
  refine Integrable.of_bound (hF.comp measurable_swap).aestronglyMeasurable C (ae_of_all _ fun p => ?_)
  exact hC p.2 p.1

/-- The interval integral of a bounded jointly measurable `F(v, ω)` is integrable in `ω`. -/
theorem integrable_intervalIntegral {F : ℝ → Ω → ℝ} (hF : Measurable (Function.uncurry F)) {C : ℝ}
    (hC : ∀ v ω, |F v ω| ≤ C) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun ω => ∫ v in a..b, F v ω) P := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine Integrable.of_bound
    (hF.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc a b))).aestronglyMeasurable
    (C * (b - a)) (ae_of_all _ fun ω => ?_)
  rw [← intervalIntegral.integral_of_le hab]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun v _ => ?_).trans ?_
  · rw [Real.norm_eq_abs]; exact hC v ω
  · rw [abs_of_nonneg (sub_nonneg.2 hab)]

/-- `(r, ω) ↦ h(Z_{(r + c)⁺} ω)` is jointly measurable (continuous in `r`, measurable in `ω`). -/
theorem measurable_uncurry_comp_shift (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    {h : EucSpace d → ℝ} (hh : Continuous h) (c : ℝ) :
    Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) => h (Z (r + c).toNNReal ω)) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω => hh.comp ((hcont ω).comp (continuous_real_toNNReal.comp (continuous_id.add continuous_const))))
    (fun _ => hh.measurable.comp (hm _))

/-- `(v, ω) ↦ E_N h(Z_s ω + √v N)` is jointly measurable. -/
theorem measurable_uncurry_gaussian (hm : ∀ t, Measurable (Z t)) {h : EucSpace d → ℝ} (hh : Continuous h)
    {C : ℝ} (hC : ∀ y, |h y| ≤ C) (s : ℝ≥0) :
    Measurable (Function.uncurry fun (v : ℝ) (ω : Ω) => ∫ n, h (Z s ω + √v • n) ∂γ) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω => continuous_integral_comp_add_sqrt_smul hh hC (Z s ω))
    (fun v => (continuous_integral_comp_add_const_smul hh hC (√v)).measurable.comp (hm s))

/-! ### Step 3: Fubini's theorem for the heat term (line 1328) -/

/-- Line 1328, "by Fubini's theorem": `∫_A ∫_0^{t-s} E_N Δg(Z_s + √v N) dv dP = ∫_A ∫_s^t Δg(Z_r) dr dP`
(swap the integrals, apply step 1 to `Δg` at the time `s + v`, swap back, substitute `r = s + v`). -/
theorem setIntegral_heat_term_eq (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[Filtration.natural Z (fun t => (hm t).stronglyMeasurable) s] A) :
    ∫ ω in A, (∫ v in (0 : ℝ)..((t : ℝ) - s), ∫ n, euclLaplacian d g (Z s ω + √v • n) ∂γ) ∂P =
      ∫ ω in A, (∫ r in (s : ℝ)..(t : ℝ), euclLaplacian d g (Z r.toNNReal ω)) ∂P := by
  obtain ⟨C, hC⟩ := exists_bound_euclLaplacian hg hgc
  have hΔ := continuous_euclLaplacian hg
  have hT : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  rw [setIntegral_intervalIntegral_swap (measurable_uncurry_gaussian hm hΔ hC s)
    (fun v ω => abs_integral_laplacian_sqrt_le hC v (Z s ω)) A hT]
  have hshift : ∀ ω, ∫ r in (s : ℝ)..(t : ℝ), euclLaplacian d g (Z r.toNNReal ω) =
      ∫ v in (0 : ℝ)..((t : ℝ) - s), euclLaplacian d g (Z (v + s).toNNReal ω) := fun ω => by
    rw [intervalIntegral.integral_comp_add_right (fun r => euclLaplacian d g (Z r.toNNReal ω)) (s : ℝ)]
    simp
  simp_rw [hshift]
  rw [setIntegral_intervalIntegral_swap (measurable_uncurry_comp_shift hm hcont hΔ s) (fun v ω => hC _) A hT]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hT] at hv
  have hr : (((v + s).toNNReal : ℝ≥0) : ℝ) = v + s := Real.coe_toNNReal _ (by linarith [hv.1, s.2])
  have hsr : s ≤ (v + s).toNNReal := by
    rw [← NNReal.coe_le_coe, hr]
    linarith [hv.1]
  have h1 := setIntegral_comp_eq_setIntegral_gaussian hZ hm hcont hsr hA hΔ hC
  rw [hr, add_sub_cancel_right] at h1
  exact h1.symm

/-! ### Adaptedness, integrability, bound and continuity of `M` (FILL) -/

/-- The time integral `∫_0^t Δg(Z_r) dr` is measurable for the past at time `t`. -/
theorem stronglyMeasurable_integral_laplacian (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ≥0) :
    StronglyMeasurable[Filtration.natural Z (fun t => (hm t).stronglyMeasurable) t]
      fun ω => ∫ r in (0 : ℝ)..(t : ℝ), euclLaplacian d g (Z r.toNNReal ω) := by
  set ℱ := Filtration.natural Z (fun t => (hm t).stronglyMeasurable) with hℱ
  set u : ℝ → Ω → ℝ := fun r ω => euclLaplacian d g (Z (min r.toNNReal t) ω) with hu
  have hΔ := continuous_euclLaplacian hg
  have hum : ∀ r, StronglyMeasurable[ℱ t] (u r) := fun r => by
    have hZr : Measurable[ℱ t] (Z (min r.toNNReal t)) :=
      ((Filtration.stronglyAdapted_natural (fun t => (hm t).stronglyMeasurable) _).measurable).mono
        (ℱ.mono (min_le_right _ _)) le_rfl
    exact (hΔ.measurable.comp hZr).stronglyMeasurable
  have huc : ∀ ω, Continuous fun r => u r ω := fun ω =>
    hΔ.comp ((hcont ω).comp (continuous_real_toNNReal.min continuous_const))
  have hint : StronglyMeasurable[ℱ t] fun ω => ∫ r, u r ω ∂(volume.restrict (Ioc (0 : ℝ) t)) := by
    letI : MeasurableSpace Ω := ℱ t
    have hum' : ∀ r, StronglyMeasurable (u r) := hum
    exact StronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc (0 : ℝ) t)) (f := u)
      (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable huc hum')
  have heq : (fun ω => ∫ r in (0 : ℝ)..(t : ℝ), euclLaplacian d g (Z r.toNNReal ω)) =
      fun ω => ∫ r, u r ω ∂(volume.restrict (Ioc (0 : ℝ) t)) := funext fun ω => by
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hrt : r.toNNReal ≤ t := by
      rw [Real.toNNReal_le_iff_le_coe]
      exact hr.2
    simp [hu, min_eq_left hrt]
  rw [heq]
  exact hint

/-- FILL: `M` is adapted to the natural filtration of `Z`. -/
theorem stronglyAdapted_gaussianMartingale (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) :
    StronglyAdapted (Filtration.natural Z (fun t => (hm t).stronglyMeasurable)) (gaussianMartingale g Z) :=
  fun t => by
    have hZt := (Filtration.stronglyAdapted_natural (fun t => (hm t).stronglyMeasurable) t).measurable
    exact (hg.continuous.measurable.comp hZt).stronglyMeasurable.sub
      ((stronglyMeasurable_integral_laplacian hm hcont hg t).const_mul (1 / 2))

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- FILL, line 1335 ("It is bounded on bounded time intervals"): `|M_t| ≤ C₀ + (t/2) C₁` when `|g| ≤ C₀` and
`|Δg| ≤ C₁`. -/
theorem abs_gaussianMartingale_le {g : EucSpace d → ℝ} {C₀ C₁ : ℝ} (hC₀ : ∀ y, |g y| ≤ C₀)
    (hC₁ : ∀ y, |euclLaplacian d g y| ≤ C₁) (t : ℝ≥0) (ω : Ω) :
    |gaussianMartingale g Z t ω| ≤ C₀ + (t : ℝ) / 2 * C₁ := by
  have hI : |∫ r in (0 : ℝ)..(t : ℝ), euclLaplacian d g (Z r.toNNReal ω)| ≤ C₁ * (t : ℝ) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
      (f := fun r => euclLaplacian d g (Z r.toNNReal ω)) (C := C₁) fun r _ => by
        rw [Real.norm_eq_abs]; exact hC₁ _
    simpa [Real.norm_eq_abs, abs_of_nonneg t.2] using this
  unfold gaussianMartingale
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [hC₀ (Z t ω)]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- FILL, line 1335: the paths `t ↦ M_t(ω)` are continuous. -/
theorem continuous_gaussianMartingale (hcont : ∀ ω, Continuous fun t => Z t ω) {g : EucSpace d → ℝ}
    (hg : ContDiff ℝ 2 g) (ω : Ω) : Continuous fun t => gaussianMartingale g Z t ω := by
  have hf : Continuous fun r : ℝ => euclLaplacian d g (Z r.toNNReal ω) :=
    (continuous_euclLaplacian hg).comp ((hcont ω).comp continuous_real_toNNReal)
  have hprim := intervalIntegral.continuous_primitive (μ := volume) (fun a b => hf.intervalIntegrable a b) 0
  exact (hg.continuous.comp (hcont ω)).sub (continuous_const.mul (hprim.comp NNReal.continuous_coe))

/-- FILL: `M_t` is integrable. -/
theorem integrable_gaussianMartingale (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (t : ℝ≥0) :
    Integrable (gaussianMartingale g Z t) P := by
  obtain ⟨C₀, hC₀⟩ := exists_bound hg hgc
  obtain ⟨C₁, hC₁⟩ := exists_bound_euclLaplacian hg hgc
  have hmeas := (stronglyAdapted_gaussianMartingale hm hcont hg t).mono
    ((Filtration.natural Z (fun t => (hm t).stronglyMeasurable)).le t)
  exact Integrable.of_bound hmeas.aestronglyMeasurable (C₀ + (t : ℝ) / 2 * C₁) (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact abs_gaussianMartingale_le (fun y => by simpa [Real.norm_eq_abs] using hC₀ y) hC₁ t ω)

/-! ### Step 4: the martingale property (lines 1331-1334) -/

/-- Lines 1327-1334: for `s ≤ t` and an event `A` of the past at time `s`, `∫_A M_t dP = ∫_A M_s dP`.
Step 1 for `g` at `(s, t)`, the heat identity (`GaussHeat.integral_comp_add_sqrt_smul_sub`) at `z = Z_s`, step 3,
and `∫_0^t = ∫_0^s + ∫_s^t`. -/
theorem setIntegral_gaussianMartingale_eq (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[Filtration.natural Z (fun t => (hm t).stronglyMeasurable) s] A) :
    ∫ ω in A, gaussianMartingale g Z t ω ∂P = ∫ ω in A, gaussianMartingale g Z s ω ∂P := by
  obtain ⟨C₀, hC₀'⟩ := exists_bound hg hgc
  have hC₀ : ∀ y, |g y| ≤ C₀ := fun y => by simpa [Real.norm_eq_abs] using hC₀' y
  obtain ⟨C₁, hC₁⟩ := exists_bound_euclLaplacian hg hgc
  have hΔ := continuous_euclLaplacian hg
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hT : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 hst'
  set I : ℝ → ℝ → Ω → ℝ := fun a b ω => ∫ r in a..b, euclLaplacian d g (Z r.toNNReal ω) with hIdef
  set J : Ω → ℝ := fun ω => ∫ v in (0 : ℝ)..((t : ℝ) - s), ∫ n, euclLaplacian d g (Z s ω + √v • n) ∂γ with hJdef
  have hmeasI : Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) => euclLaplacian d g (Z r.toNNReal ω)) := by
    simpa using measurable_uncurry_comp_shift hm hcont hΔ 0
  have hIint : ∀ {a b : ℝ}, a ≤ b → Integrable (I a b) P := fun hab =>
    integrable_intervalIntegral hmeasI (fun r ω => hC₁ _) hab
  have hJint : Integrable J P :=
    integrable_intervalIntegral (measurable_uncurry_gaussian hm hΔ hC₁ s)
      (fun v ω => abs_integral_laplacian_sqrt_le hC₁ v (Z s ω)) hT
  have hgZ : ∀ r : ℝ≥0, Integrable (fun ω => g (Z r ω)) P := fun r =>
    Integrable.of_bound (hg.continuous.measurable.comp (hm r)).aestronglyMeasurable C₀
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC₀ _)
  -- step 1 and the heat identity at `z = Z_s`
  have e1 : ∫ ω in A, g (Z t ω) ∂P = ∫ ω in A, g (Z s ω) ∂P + 1 / 2 * ∫ ω in A, J ω ∂P := by
    rw [setIntegral_comp_eq_setIntegral_gaussian hZ hm hcont hst hA hg.continuous hC₀, ← integral_const_mul,
      ← integral_add (hgZ s).integrableOn (hJint.integrableOn.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have h := integral_comp_add_sqrt_smul_sub hg hgc (Z s ω) hst'
    simp only [hJdef]
    linarith
  -- step 3
  have e2 : ∫ ω in A, J ω ∂P = ∫ ω in A, I s t ω ∂P := setIntegral_heat_term_eq hZ hm hcont hg hgc hst hA
  -- `∫_0^t = ∫_0^s + ∫_s^t`
  have e3 : ∫ ω in A, I 0 t ω ∂P = ∫ ω in A, I 0 s ω ∂P + ∫ ω in A, I s t ω ∂P := by
    rw [← integral_add (hIint (NNReal.coe_nonneg s)).integrableOn (hIint hst').integrableOn]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have hf : Continuous fun r : ℝ => euclLaplacian d g (Z r.toNNReal ω) :=
      hΔ.comp ((hcont ω).comp continuous_real_toNNReal)
    exact (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have hM : ∀ r : ℝ≥0, ∫ ω in A, gaussianMartingale g Z r ω ∂P =
      ∫ ω in A, g (Z r ω) ∂P - 1 / 2 * ∫ ω in A, I 0 r ω ∂P := fun r => by
    rw [← integral_const_mul, ← integral_sub (hgZ r).integrableOn ((hIint (NNReal.coe_nonneg r)).integrableOn.const_mul _)]
    rfl
  rw [hM t, hM s, e1, e2, e3]
  ring

/-- `eq:gaussian-martingale` (lines 1331-1334): for Brownian motion `Z` in `ℝ^d` with measurable values and
continuous paths and `g ∈ C_c²(ℝ^d)`, `M_t = g(Z_t) - ½ ∫_0^t Δg(Z_r) dr` is a martingale for the natural
filtration of `Z`. -/
theorem martingale_gaussianMartingale (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {g : EucSpace d → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) :
    Martingale (gaussianMartingale g Z) (Filtration.natural Z (fun t => (hm t).stronglyMeasurable)) P := by
  refine ⟨stronglyAdapted_gaussianMartingale hm hcont hg, fun s t hst => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((Filtration.natural Z _).le s)
    (integrable_gaussianMartingale hm hcont hg hgc t)
    (fun A _ _ => (integrable_gaussianMartingale hm hcont hg hgc s).integrableOn)
    (fun A hA _ => (setIntegral_gaussianMartingale_eq hZ hm hcont hg hgc hst hA).symm)
    (stronglyAdapted_gaussianMartingale hm hcont hg s).aestronglyMeasurable).symm

end LaplacianGrowth.Continuum.GaussianMartingale
