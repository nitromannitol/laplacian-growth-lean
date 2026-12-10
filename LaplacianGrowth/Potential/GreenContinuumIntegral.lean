import LaplacianGrowth.Potential.GreenZd
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The continuum integral `eq:continuum-partial-integral` (`d ≥ 3`)

Book: `chapter-discrete-potential-theory.tex` (pin `65beea4`), lines 2236-2283: the identity
`a_d |x|^{2-d} = 1/(2(2π)^{d-1}) ∫_{ℝ^{d-1}} e^{-m|θ|} cos(u·θ)/|θ| dθ` for `x = (u, m)`, `m > 0`, `d ≥ 3`, with
`a_d = 1/(d(d-2)ω_d)` (`greenConstAd`, `ω_d = unitBallVolume d`).  Here `e = d - 1 ≥ 2`; inside the proof
`e = k + 2`, so `d = k + 3`.  The verification of the book (2254-2283) is followed step by step:

1. **First Gaussian identity** (2257-2258, 2264-2266): `e^{-mt}/t = π^{-1/2} ∫_0^∞ s^{-1/2} e^{-st² - m²/(4s)} ds`.
   `I(m)` is `∫_0^∞ subIntegrand t m s ds`; `hasDerivAt_subIntegral` (differentiation in `m`),
   `integral_Ioi_comp_div` + `ode_pointwise` + `integral_deriv_subIntegral` (the substitution `s = m²/(4t²v)` gives
   `I'(m) = -t I(m)`), `integral_subIntegrand_zero` (`I(0) = √π/t`, a Gamma integral), `continuous_subIntegral`,
   `integral_subIntegrand` (`I(m) = I(0) e^{-tm}`), `subordination`.
2. **Second Gaussian identity** (2259-2261, 2267-2268): `∫_ℝ e^{-sv²} cos(bv) dv = √(π/s) e^{-b²/(4s)}`;
   `hasDerivAt_gaussCos` (`J'(b) = -bJ(b)/(2s)`, differentiation and integration by parts) and `integral_gaussCos`
   (`J(0) = √(π/s)` from `integral_gaussian`).
3. **Substitution and Gaussian integration** (2269-2274): `integral_gaussPhase`, `integral_gaussCos_euclidean`
   (factorisation of `cos(u·θ)` against the product Gaussian), `integral_cos_mul_subIntegrand`, Fubini
   (`integrable_subIntegrand_prod`, `integral_continuum_integrand`).
4. **The substitution `s = |x|²/(4v²)`** (2273-2276): `integral_Ioi_comp_div_sq`, `gs_pointwise`, `integral_gs`.
5. **Polar coordinates and integration by parts** (2277-2283): `polar_gaussian`, `integral_pow_mul_exp_ibp`,
   `integral_pow_exp_neg_sq`; the assembly is `continuum_partial_integral`.

The statements use `inner ℝ u θ` for the scalar product `u·θ`.  Steps the book does not write out are marked `FILL`:
the domination for differentiating under the integral sign, the continuity of `I` at `0⁺` and the passage from the
differential equation to the formula, the absolute convergence of all exchanged integrals (book 2283), the complex
exponential used to factor `cos(u·θ)`, and `ω_d > 0`.
-/

open MeasureTheory Filter Topology Set Real

namespace LaplacianGrowth.GreenContinuum

/-! ### The second Gaussian identity (book 2259-2261, 2267-2268) -/

/-- The derivative of `J(b) = ∫ e^{-s v²} cos(b v) dv` is `-b J(b)/(2s)` (book 2267-2268:
"differentiation and integration by parts give `J'(b) = -b J(b)/(2s)`"; FILL: the domination and integrability side
conditions of the differentiation under the integral sign). -/
theorem hasDerivAt_gaussCos {s : ℝ} (hs : 0 < s) (b : ℝ) :
    HasDerivAt (fun b => ∫ v : ℝ, exp (-s * v ^ 2) * cos (b * v))
      (-(b / (2 * s)) * ∫ v : ℝ, exp (-s * v ^ 2) * cos (b * v)) b := by
  -- differentiation under the integral sign
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := univ) (x₀ := b)
    (F := fun b v => exp (-s * v ^ 2) * cos (b * v))
    (F' := fun b v => -(v * exp (-s * v ^ 2) * sin (b * v)))
    (bound := fun v => ‖v * exp (-s * v ^ 2)‖) Filter.univ_mem
    (Eventually.of_forall fun b => by fun_prop)
    ((integrable_exp_neg_mul_sq hs).mul_bdd (c := 1) (by fun_prop)
      (Eventually.of_forall fun x => by simpa using abs_cos_le_one _))
    (by fun_prop)
    (Eventually.of_forall fun v x _ => by
      rw [norm_neg, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_sin_le_one _))
    (integrable_mul_exp_neg_mul_sq hs).norm
    (Eventually.of_forall fun v x _ => by
      have h1 := (((hasDerivAt_id' x).mul_const v).cos).const_mul (exp (-s * v ^ 2))
      exact h1.congr_deriv (by ring))
  refine hdom.2.congr_deriv ?_
  -- integration by parts
  have hu : ∀ x ∈ tsupport (fun x : ℝ => -(exp (-s * x ^ 2) / (2 * s))),
      HasDerivAt (fun x : ℝ => sin (b * x)) (b * cos (b * x)) x := fun x _ => by
    have h1 := ((hasDerivAt_id' x).const_mul b).sin
    exact h1.congr_deriv (by ring)
  have hv : ∀ x ∈ tsupport (fun x : ℝ => sin (b * x)),
      HasDerivAt (fun x : ℝ => -(exp (-s * x ^ 2) / (2 * s))) (x * exp (-s * x ^ 2)) x := fun x _ => by
    have h2 : HasDerivAt (fun x : ℝ => -s * x ^ 2) (-s * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_mul (-s)
      exact this.congr_deriv (by norm_num)
    have h1 := ((h2.exp).div_const (2 * s)).neg
    exact h1.congr_deriv (by field_simp)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv
    (show Integrable (fun x : ℝ => sin (b * x) * (x * exp (-s * x ^ 2))) from
      (integrable_mul_exp_neg_mul_sq hs).bdd_mul (c := 1) (by fun_prop)
        (Eventually.of_forall fun x => by simpa using abs_sin_le_one _))
    (show Integrable (fun x : ℝ => b * cos (b * x) * -(exp (-s * x ^ 2) / (2 * s))) from by
      have := ((integrable_exp_neg_mul_sq hs).div_const (2 * s)).neg.bdd_mul (c := |b|)
        (f := fun x : ℝ => b * cos (b * x)) (by fun_prop)
        (Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      exact this)
    (show Integrable (fun x : ℝ => sin (b * x) * -(exp (-s * x ^ 2) / (2 * s))) from
      ((integrable_exp_neg_mul_sq hs).div_const (2 * s)).neg.bdd_mul (c := 1) (by fun_prop)
        (Eventually.of_forall fun x => by simpa using abs_sin_le_one _))
  have e1 : ∫ v : ℝ, -(v * exp (-s * v ^ 2) * sin (b * v)) =
      -∫ v : ℝ, sin (b * v) * (v * exp (-s * v ^ 2)) := by
    rw [← integral_neg]; congr 1; ext v; ring
  have e2 : ∫ v : ℝ, b * cos (b * v) * -(exp (-s * v ^ 2) / (2 * s)) =
      -(b / (2 * s)) * ∫ v : ℝ, exp (-s * v ^ 2) * cos (b * v) := by
    rw [← integral_const_mul]; congr 1; ext v; field_simp
  rw [e1, hibp, e2]
  ring

/-- The second Gaussian identity (book 2259-2261): `∫_ℝ e^{-s v²} cos(b v) dv = √(π/s) e^{-b²/(4s)}`;
proved as in the book (2267-2268) from `J'(b) = -b J(b)/(2s)` and `J(0) = √(π/s)` (FILL: the solution of the
differential equation, `J(b) e^{b²/(4s)}` has derivative `0`). -/
theorem integral_gaussCos {s : ℝ} (hs : 0 < s) (b : ℝ) :
    ∫ v : ℝ, exp (-s * v ^ 2) * cos (b * v) = √(π / s) * exp (-b ^ 2 / (4 * s)) := by
  have hder : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => (∫ v : ℝ, exp (-s * v ^ 2) * cos (x * v)) * exp (x ^ 2 / (4 * s))) 0 x := by
    intro x
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / (4 * s)) (x / (2 * s)) x := by
      have := (hasDerivAt_pow 2 x).div_const (4 * s)
      exact this.congr_deriv (by norm_num; ring)
    exact ((hasDerivAt_gaussCos hs x).mul h2.exp).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun x => (hder x).differentiableAt)
    (fun x => (hder x).deriv) b 0
  have h0 : (∫ v : ℝ, exp (-s * v ^ 2) * cos (0 * v)) = √(π / s) := by
    simp only [zero_mul, cos_zero, mul_one]
    exact integral_gaussian s
  simp only [h0, zero_pow two_ne_zero, zero_div, exp_zero, mul_one] at hc
  have e1 : exp (b ^ 2 / (4 * s)) * exp (-b ^ 2 / (4 * s)) = 1 := by
    rw [← exp_add, show b ^ 2 / (4 * s) + -b ^ 2 / (4 * s) = 0 by ring, exp_zero]
  calc ∫ v : ℝ, exp (-s * v ^ 2) * cos (b * v)
      = (∫ v : ℝ, exp (-s * v ^ 2) * cos (b * v)) * (exp (b ^ 2 / (4 * s)) * exp (-b ^ 2 / (4 * s))) := by
        rw [e1, mul_one]
    _ = ((∫ v : ℝ, exp (-s * v ^ 2) * cos (b * v)) * exp (b ^ 2 / (4 * s))) * exp (-b ^ 2 / (4 * s)) := by
        ring
    _ = _ := by rw [hc]

/-! ### Substitutions on `(0, ∞)` -/

/-- Substitution `s = A/v` on `(0, ∞)` (book 2265-2266, "substituting `s = m²/(4t²v)`"). -/
theorem integral_Ioi_comp_div {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), g s = ∫ v in Ioi (0 : ℝ), (A / v ^ 2) * g (A / v) := by
  have hf' : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun v : ℝ => A / v) (-(A / x ^ 2)) (Ioi 0) x := by
    intro x hx
    have := (hasDerivAt_const x A).div (hasDerivAt_id' x) (ne_of_gt hx)
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ => A / v) (Ioi 0) := by
    intro x hx y hy hxy
    have hxy' : A / x = A / y := hxy
    rw [div_eq_div_iff (ne_of_gt hx) (ne_of_gt hy)] at hxy'
    exact (mul_left_cancel₀ hA.ne' hxy').symm
  have himg : (fun v : ℝ => A / v) '' Ioi 0 = Ioi 0 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact div_pos hA hx
    · intro hy; exact ⟨A / y, div_pos hA hy, by field_simp⟩
  have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj g
  rw [himg] at this
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  show |(-(A / x ^ 2))| • g (A / x) = A / x ^ 2 * g (A / x)
  rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul]

/-- The derivative of `v ↦ A/v²` on `(0, ∞)`. -/
theorem hasDerivWithinAt_div_sq {A x : ℝ} (hx : 0 < x) :
    HasDerivWithinAt (fun v : ℝ => A / v ^ 2) (-(2 * A / x ^ 3)) (Ioi 0) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have := (hasDerivAt_const x A).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0)
  refine (this.congr_deriv ?_).hasDerivWithinAt
  field_simp
  ring

/-- `v ↦ A/v²` is injective on `(0, ∞)`. -/
theorem injOn_div_sq {A : ℝ} (hA : 0 < A) : InjOn (fun v : ℝ => A / v ^ 2) (Ioi 0) := by
  intro x hx y hy hxy
  have hxy' : A / x ^ 2 = A / y ^ 2 := hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rw [div_eq_div_iff (by positivity) (by positivity)] at hxy'
  have := mul_left_cancel₀ hA.ne' hxy'
  exact ((pow_left_inj₀ hy'.le hx'.le two_ne_zero).1 this).symm

/-- `v ↦ A/v²` maps `(0, ∞)` onto `(0, ∞)`. -/
theorem image_div_sq {A : ℝ} (hA : 0 < A) : (fun v : ℝ => A / v ^ 2) '' Ioi 0 = Ioi 0 := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; have : 0 < x := hx; show 0 < A / x ^ 2; positivity
  · intro hy
    have hy' : 0 < y := hy
    refine ⟨√(A / y), Real.sqrt_pos.2 (div_pos hA hy'), ?_⟩
    show A / √(A / y) ^ 2 = y
    rw [Real.sq_sqrt (div_pos hA hy').le]
    field_simp

/-- Substitution `s = A/v²` on `(0, ∞)` (book 2273-2276, "substitution `s = |x|²/(4v²)`", with `A = |x|²/4`). -/
theorem integral_Ioi_comp_div_sq {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), g s = ∫ v in Ioi (0 : ℝ), (2 * A / v ^ 3) * g (A / v ^ 2) := by
  have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x hx => hasDerivWithinAt_div_sq (A := A) hx) (injOn_div_sq hA) g
  rw [image_div_sq hA] at this
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  show |(-(2 * A / x ^ 3))| • g (A / x ^ 2) = 2 * A / x ^ 3 * g (A / x ^ 2)
  rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul]

/-- Substitution `s = A/v²` on `(0, ∞)` preserves integrability. -/
theorem integrableOn_Ioi_comp_div_sq {A : ℝ} (hA : 0 < A) (g : ℝ → ℝ) :
    IntegrableOn g (Ioi 0) ↔ IntegrableOn (fun v : ℝ => (2 * A / v ^ 3) * g (A / v ^ 2)) (Ioi 0) := by
  have := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x hx => hasDerivWithinAt_div_sq (A := A) hx) (injOn_div_sq hA) g
  rw [image_div_sq hA] at this
  rw [this]
  refine integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx' : 0 < x := hx
  show |(-(2 * A / x ^ 3))| • g (A / x ^ 2) = 2 * A / x ^ 3 * g (A / x ^ 2)
  rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul]

/-! ### The first Gaussian identity (book 2257-2258, 2264-2266) -/

/-- The integrand `s^{-1/2} e^{-s t² - m²/(4s)}` of the first Gaussian identity (book 2257-2258). -/
noncomputable def subIntegrand (t m s : ℝ) : ℝ := (√s)⁻¹ * exp (-(s * t ^ 2) - m ^ 2 / (4 * s))

/-- `subIntegrand` is measurable (used for the measurability side conditions). -/
theorem measurable_subIntegrand (t m : ℝ) : Measurable (subIntegrand t m) := by
  unfold subIntegrand; fun_prop

/-- `subIntegrand` is nonnegative. -/
theorem subIntegrand_nonneg (t m s : ℝ) : 0 ≤ subIntegrand t m s := by
  unfold subIntegrand; positivity

/-- FILL: `e^{-st² - m²/(4s)} ≤ e^{-st²}`, the domination used in `continuous_subIntegral`. -/
theorem subIntegrand_le {t m s : ℝ} (hs : 0 < s) :
    subIntegrand t m s ≤ (√s)⁻¹ * exp (-(s * t ^ 2)) := by
  unfold subIntegrand
  have : 0 ≤ m ^ 2 / (4 * s) := by positivity
  gcongr
  linarith

/-- FILL: the dominating function `s^{-1/2} e^{-st²}` of `subIntegrand` is integrable on `(0, ∞)`. -/
theorem integrableOn_sqrt_inv_mul_exp {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (√s)⁻¹ * exp (-(s * t ^ 2))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2)) (b := t ^ 2)
    (by norm_num) le_rfl (by positivity)
  refine this.congr_fun (fun s hs => ?_) measurableSet_Ioi
  have hs' : 0 ≤ s := le_of_lt hs
  simp only [Real.rpow_one]
  rw [Real.rpow_neg hs', ← Real.sqrt_eq_rpow]
  congr 2
  ring

/-- `I(0) = √π / t` (book 2266: "`I(0) = √π/t`", a Gamma integral). -/
theorem integral_subIntegrand_zero {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), subIntegrand t 0 s = √π / t := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := t ^ 2) (by norm_num)
    (by positivity)
  rw [Real.Gamma_one_half_eq] at h
  have : ∫ s in Ioi (0 : ℝ), subIntegrand t 0 s =
      ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 - 1 : ℝ) * exp (-(t ^ 2 * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : 0 ≤ s := le_of_lt hs
    show (√s)⁻¹ * exp (-(s * t ^ 2) - 0 ^ 2 / (4 * s)) = _
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hs', ← Real.sqrt_eq_rpow]
    congr 2
    ring
  rw [this, h, ← Real.sqrt_eq_rpow, show (1 : ℝ) / t ^ 2 = (1 / t) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

/-- FILL: `m ↦ I(m)` is continuous (dominated convergence; used at `0⁺` to pass from the differential equation of
book 2265-2266 to the formula `I(m) = I(0) e^{-tm}`). -/
theorem continuous_subIntegral {t : ℝ} (ht : 0 < t) :
    Continuous fun m : ℝ => ∫ s in Ioi (0 : ℝ), subIntegrand t m s := by
  refine continuous_of_dominated (bound := fun s => (√s)⁻¹ * exp (-(s * t ^ 2)))
    (fun m => (measurable_subIntegrand t m).aestronglyMeasurable) (fun m => ?_)
    (integrableOn_sqrt_inv_mul_exp ht) (Eventually.of_forall fun s => ?_)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with s hs
    rw [Real.norm_of_nonneg (subIntegrand_nonneg _ _ _)]
    exact subIntegrand_le hs
  · unfold subIntegrand; fun_prop

/-- FILL: the domination of the `m`-derivative of `subIntegrand` near `m₀ > 0`, which justifies the differentiation
under the integral sign of book 2265. -/
theorem deriv_subIntegrand_bound {t m₀ m s : ℝ} (hm₀ : 0 < m₀) (hs : 0 < s)
    (hm : m ∈ Ioo (m₀ / 2) (3 * m₀ / 2)) :
    ‖-(m / (2 * s)) * subIntegrand t m s‖ ≤
      (3 * m₀ / 4) * (16 / m₀ ^ 2) * ((√s)⁻¹ * exp (-(s * t ^ 2))) := by
  obtain ⟨hm1, hm2⟩ := hm
  have hm0 : 0 < m := by linarith
  have hP0 : 0 ≤ (√s)⁻¹ * exp (-(s * t ^ 2)) := by positivity
  have hF : subIntegrand t m s = (√s)⁻¹ * exp (-(s * t ^ 2)) * exp (-(m ^ 2 / (4 * s))) := by
    unfold subIntegrand
    rw [mul_assoc, ← exp_add]
    congr 2
  rw [norm_mul, Real.norm_of_nonneg (subIntegrand_nonneg _ _ _), norm_neg,
    Real.norm_of_nonneg (by positivity), hF]
  have h1 : exp (-(m ^ 2 / (4 * s))) ≤ exp (-((m₀ ^ 2 / 16) / s)) := by
    apply exp_le_exp.2
    have : (m₀ ^ 2 / 16) / s ≤ m ^ 2 / (4 * s) := by
      rw [div_le_div_iff₀ hs (by positivity)]
      have hm2' : m₀ ^ 2 / 4 ≤ m ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hm2' hs.le]
    linarith
  have h2 : m / (2 * s) ≤ 3 * m₀ / 4 * (1 / s) := by
    rw [show m / (2 * s) = (m / 2) * (1 / s) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : (1 / s) * exp (-((m₀ ^ 2 / 16) / s)) ≤ 1 / (m₀ ^ 2 / 16) := by
    have hc : 0 < m₀ ^ 2 / 16 := by positivity
    have hx : (m₀ ^ 2 / 16) / s ≤ exp ((m₀ ^ 2 / 16) / s) := by
      linarith [add_one_le_exp ((m₀ ^ 2 / 16) / s)]
    have hy : ((m₀ ^ 2 / 16) / s) * exp (-((m₀ ^ 2 / 16) / s)) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      exact hx
    calc (1 / s) * exp (-((m₀ ^ 2 / 16) / s))
        = (1 / (m₀ ^ 2 / 16)) * (((m₀ ^ 2 / 16) / s) * exp (-((m₀ ^ 2 / 16) / s))) := by
          field_simp
      _ ≤ (1 / (m₀ ^ 2 / 16)) * 1 := by gcongr
      _ = _ := mul_one _
  calc m / (2 * s) * ((√s)⁻¹ * exp (-(s * t ^ 2)) * exp (-(m ^ 2 / (4 * s))))
      ≤ (3 * m₀ / 4 * (1 / s)) * ((√s)⁻¹ * exp (-(s * t ^ 2)) * exp (-((m₀ ^ 2 / 16) / s))) := by
        apply mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hP0) (by positivity) (by positivity)
    _ = (3 * m₀ / 4) * ((√s)⁻¹ * exp (-(s * t ^ 2))) * ((1 / s) * exp (-((m₀ ^ 2 / 16) / s))) := by
        ring
    _ ≤ (3 * m₀ / 4) * ((√s)⁻¹ * exp (-(s * t ^ 2))) * (1 / (m₀ ^ 2 / 16)) := by
        gcongr
    _ = _ := by ring

/-- Differentiation of `I(m)` under the integral sign (book 2265: "differentiating in `m`"; the domination is a FILL). -/
theorem hasDerivAt_subIntegral {t : ℝ} (ht : 0 < t) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    HasDerivAt (fun m : ℝ => ∫ s in Ioi (0 : ℝ), subIntegrand t m s)
      (∫ s in Ioi (0 : ℝ), -(m₀ / (2 * s)) * subIntegrand t m₀ s) m₀ := by
  have hP := integrableOn_sqrt_inv_mul_exp ht
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioo (m₀ / 2) (3 * m₀ / 2)) (x₀ := m₀)
    (F := fun m s => subIntegrand t m s)
    (F' := fun m s => -(m / (2 * s)) * subIntegrand t m s)
    (bound := fun s => (3 * m₀ / 4) * (16 / m₀ ^ 2) * ((√s)⁻¹ * exp (-(s * t ^ 2))))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun m => (measurable_subIntegrand t m).aestronglyMeasurable)
    (hP.mono' (measurable_subIntegrand t m₀).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with s hs
        rw [Real.norm_of_nonneg (subIntegrand_nonneg _ _ _)]
        exact subIntegrand_le hs))
    (Measurable.aestronglyMeasurable (by unfold subIntegrand; fun_prop))
    (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with s hs m hm
      exact deriv_subIntegrand_bound hm₀ hs hm)
    (hP.const_mul _)
    (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with s hs m hm
      have hs' : (0 : ℝ) < s := hs
      have h2 : HasDerivAt (fun m : ℝ => -(s * t ^ 2) - m ^ 2 / (4 * s)) (-(m / (2 * s))) m := by
        have := ((hasDerivAt_pow 2 m).div_const (4 * s)).const_sub (-(s * t ^ 2))
        exact this.congr_deriv (by norm_num; ring)
      exact (h2.exp.const_mul ((√s)⁻¹)).congr_deriv (by unfold subIntegrand; ring))
  exact key.2

/-- The pointwise identity behind `I'(m) = -t I(m)` (book 2265-2266: after the substitution
`s = m²/(4t²v)` the integrand of `I'(m)` becomes `-t` times the integrand of `I(m)`). -/
theorem ode_pointwise {t m v : ℝ} (ht : 0 < t) (hm : 0 < m) (hv : 0 < v) :
    (m ^ 2 / (4 * t ^ 2) / v ^ 2) *
        ((m / (2 * (m ^ 2 / (4 * t ^ 2) / v))) * subIntegrand t m (m ^ 2 / (4 * t ^ 2) / v)) =
      t * subIntegrand t m v := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ v = r ^ 2 :=
    ⟨√v, Real.sqrt_pos.2 hv, (Real.sq_sqrt hv.le).symm⟩
  unfold subIntegrand
  have hexp : -(m ^ 2 / (4 * t ^ 2) / r ^ 2 * t ^ 2) - m ^ 2 / (4 * (m ^ 2 / (4 * t ^ 2) / r ^ 2)) =
      -(r ^ 2 * t ^ 2) - m ^ 2 / (4 * r ^ 2) := by
    field_simp
    ring
  have hsq : √(m ^ 2 / (4 * t ^ 2) / r ^ 2) = m / (2 * t) / r := by
    rw [Real.sqrt_div (show (0 : ℝ) ≤ m ^ 2 / (4 * t ^ 2) by positivity) (r ^ 2),
      Real.sqrt_div (show (0 : ℝ) ≤ m ^ 2 by positivity) (4 * t ^ 2), Real.sqrt_sq hm.le,
      show 4 * t ^ 2 = (2 * t) ^ 2 by ring, Real.sqrt_sq (by positivity), Real.sqrt_sq hr.le]
  rw [hexp, hsq, Real.sqrt_sq hr.le]
  field_simp

/-- The differential equation `I'(m) = -t I(m)` (book 2265-2266). -/
theorem integral_deriv_subIntegral {t m : ℝ} (ht : 0 < t) (hm : 0 < m) :
    ∫ s in Ioi (0 : ℝ), -(m / (2 * s)) * subIntegrand t m s =
      -t * ∫ s in Ioi (0 : ℝ), subIntegrand t m s := by
  have hA : 0 < m ^ 2 / (4 * t ^ 2) := by positivity
  have h := integral_Ioi_comp_div hA (fun s => (m / (2 * s)) * subIntegrand t m s)
  have h2 : ∫ s in Ioi (0 : ℝ), -(m / (2 * s)) * subIntegrand t m s =
      -∫ s in Ioi (0 : ℝ), (m / (2 * s)) * subIntegrand t m s := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    ring
  have h3 : ∫ v in Ioi (0 : ℝ), (m ^ 2 / (4 * t ^ 2) / v ^ 2) *
        ((m / (2 * (m ^ 2 / (4 * t ^ 2) / v))) * subIntegrand t m (m ^ 2 / (4 * t ^ 2) / v)) =
      t * ∫ v in Ioi (0 : ℝ), subIntegrand t m v := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun v hv => ode_pointwise ht hm hv
  rw [h2]
  rw [h, h3]
  ring

/-- `I(m) = (√π/t) e^{-tm}` for `m > 0` (book 2265-2266: the ODE `I' = -tI` with `I(0) = √π/t`; FILL: the solution of
the ODE on `(0, ∞)` with the value at `0⁺` is obtained from the mean value theorem on `[0, m]` and the continuity of `I`). -/
theorem integral_subIntegrand {t m : ℝ} (ht : 0 < t) (hm : 0 < m) :
    ∫ s in Ioi (0 : ℝ), subIntegrand t m s = √π / t * exp (-(t * m)) := by
  have hcont := continuous_subIntegral ht
  have hder : ∀ x ∈ Ioo 0 m, HasDerivAt
      (fun x : ℝ => (∫ s in Ioi (0 : ℝ), subIntegrand t x s) * exp (t * x)) ((fun _ => (0 : ℝ)) x) x := by
    intro x hx
    have h1 := hasDerivAt_subIntegral ht hx.1
    rw [integral_deriv_subIntegral ht hx.1] at h1
    have h2 := (h1.mul ((hasDerivAt_id' x).const_mul t).exp)
    exact h2.congr_deriv (by ring)
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope
    (fun x : ℝ => (∫ s in Ioi (0 : ℝ), subIntegrand t x s) * exp (t * x)) (fun _ => (0 : ℝ)) hm
    (hcont.mul (by fun_prop)).continuousOn hder
  have hm' : m - 0 ≠ 0 := by linarith
  have h5 := hc'.symm
  rw [div_eq_zero_iff] at h5
  rcases h5 with h5 | h5
  · simp only [mul_zero, exp_zero, mul_one, integral_subIntegrand_zero ht] at h5
    have e1 : exp (t * m) * exp (-(t * m)) = 1 := by rw [← exp_add]; simp
    calc ∫ s in Ioi (0 : ℝ), subIntegrand t m s
        = ((∫ s in Ioi (0 : ℝ), subIntegrand t m s) * exp (t * m)) * exp (-(t * m)) := by
          rw [mul_assoc, e1, mul_one]
      _ = _ := by rw [show (∫ s in Ioi (0 : ℝ), subIntegrand t m s) * exp (t * m) = √π / t by linarith]
  · exact absurd h5 hm'

/-- The first Gaussian identity (book 2257-2258): for `t, m > 0`,
`e^{-mt}/t = π^{-1/2} ∫_0^∞ s^{-1/2} e^{-s t² - m²/(4s)} ds`. -/
theorem subordination {t m : ℝ} (ht : 0 < t) (hm : 0 < m) :
    exp (-m * t) / t = (√π)⁻¹ * ∫ s in Ioi (0 : ℝ), subIntegrand t m s := by
  rw [integral_subIntegrand ht hm, show -m * t = -(t * m) by ring]
  have : 0 < √π := Real.sqrt_pos.2 pi_pos
  field_simp

/-! ### Gaussian integration over `ℝ^e` (book 2269-2274) -/

/-- The complex Gaussian `e^{-s v²} e^{i b v}`, whose real part is the integrand of the second Gaussian identity. -/
noncomputable def gaussPhase (s b v : ℝ) : ℂ :=
  ((exp (-s * v ^ 2) : ℝ) : ℂ) * Complex.exp (((b * v : ℝ) : ℂ) * Complex.I)

/-- The real part of `gaussPhase`. -/
theorem gaussPhase_re (s b v : ℝ) : (gaussPhase s b v).re = exp (-s * v ^ 2) * cos (b * v) := by
  unfold gaussPhase
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `gaussPhase`. -/
theorem gaussPhase_im (s b v : ℝ) : (gaussPhase s b v).im = exp (-s * v ^ 2) * sin (b * v) := by
  unfold gaussPhase
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- `gaussPhase` is integrable (FILL). -/
theorem integrable_gaussPhase {s : ℝ} (hs : 0 < s) (b : ℝ) : Integrable (gaussPhase s b) := by
  refine (integrable_exp_neg_mul_sq hs).mono' ?_ (Eventually.of_forall fun v => ?_)
  · unfold gaussPhase; fun_prop
  · unfold gaussPhase
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le]

/-- The complex form of the second Gaussian identity: the real part is `integral_gaussCos`, the
imaginary part vanishes by oddness (FILL: the book does not write the factorisation out; used for "Gaussian
integration", book 2269-2274). -/
theorem integral_gaussPhase {s : ℝ} (hs : 0 < s) (b : ℝ) :
    ∫ v : ℝ, gaussPhase s b v = ((√(π / s) * exp (-b ^ 2 / (4 * s)) : ℝ) : ℂ) := by
  have hint := integrable_gaussPhase hs b
  apply Complex.ext
  · have h1 : (∫ v : ℝ, (gaussPhase s b v).re) = (∫ v : ℝ, gaussPhase s b v).re := integral_re hint
    rw [Complex.ofReal_re, ← h1]
    simp only [gaussPhase_re]
    exact integral_gaussCos hs b
  · have h1 : (∫ v : ℝ, (gaussPhase s b v).im) = (∫ v : ℝ, gaussPhase s b v).im := integral_im hint
    rw [Complex.ofReal_im, ← h1]
    simp only [gaussPhase_im]
    have h2 : ∫ v : ℝ, exp (-s * (-v) ^ 2) * sin (b * (-v)) = ∫ v : ℝ, exp (-s * v ^ 2) * sin (b * v) :=
      integral_neg_eq_self (fun v : ℝ => exp (-s * v ^ 2) * sin (b * v)) volume
    have h3 : ∫ v : ℝ, exp (-s * (-v) ^ 2) * sin (b * (-v)) = -∫ v : ℝ, exp (-s * v ^ 2) * sin (b * v) := by
      rw [← integral_neg]
      congr 1; ext v
      simp [sin_neg]
    linarith

/-- FILL: the Gaussian `e^{-s|θ|²}` is integrable on `ℝ^e`. -/
theorem integrable_gauss_euclidean {e : ℕ} {s : ℝ} (hs : 0 < s) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin e) => exp (-s * ‖θ‖ ^ 2)) := by
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin e) (b := (s : ℂ)) (by simpa using hs) 0 0).norm
  refine this.congr (Eventually.of_forall fun θ => ?_)
  simp only [Complex.norm_exp]
  simp
  refine Or.inl ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Gaussian integration over `ℝ^e` (book 2269-2274, "Substitution and Gaussian integration"): factor
`cos(u·θ)` against the product Gaussian, `cos(∑ a_j) = Re ∏ e^{i a_j}` (FILL: the book does not write
this step out), the sine parts vanishing by oddness (`integral_gaussPhase`):
`∫_{ℝ^e} e^{-s|θ|²} cos(u·θ) dθ = (π/s)^{e/2} e^{-|u|²/(4s)}`. -/
theorem integral_gaussCos_euclidean {e : ℕ} {s : ℝ} (hs : 0 < s) (u : EuclideanSpace ℝ (Fin e)) :
    ∫ θ : EuclideanSpace ℝ (Fin e), exp (-s * ‖θ‖ ^ 2) * cos (inner ℝ u θ) =
      √(π / s) ^ e * exp (-‖u‖ ^ 2 / (4 * s)) := by
  have hprod : ∀ x : Fin e → ℝ, ∏ j, gaussPhase s (u j) (x j) =
      ((exp (-s * ∑ j, x j ^ 2) : ℝ) : ℂ) *
        Complex.exp (((∑ j, u j * x j : ℝ) : ℂ) * Complex.I) := by
    intro x
    have e1 : ∏ j, ((exp (-s * x j ^ 2) : ℝ) : ℂ) = ((exp (-s * ∑ j, x j ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.mul_sum]
    have e2 : ∏ j, Complex.exp (((u j * x j : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((∑ j, u j * x j : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
    unfold gaussPhase
    rw [Finset.prod_mul_distrib, e1, e2]
  have hnorm : ∀ θ : EuclideanSpace ℝ (Fin e), ‖θ‖ ^ 2 = ∑ j, θ j ^ 2 :=
    fun θ => EuclideanSpace.real_norm_sq_eq θ
  have hinner : ∀ θ : EuclideanSpace ℝ (Fin e), inner ℝ u θ = ∑ j, u j * θ j := by
    intro θ; simp [PiLp.inner_apply, mul_comm]
  have hre : ∀ θ : EuclideanSpace ℝ (Fin e),
      exp (-s * ‖θ‖ ^ 2) * cos (inner ℝ u θ) = (∏ j, gaussPhase s (u j) (θ j)).re := by
    intro θ
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hnorm θ, hinner θ]
  have hint : Integrable (fun x : Fin e → ℝ => ∏ j, gaussPhase s (u j) (x j)) :=
    Integrable.fintype_prod (fun j => integrable_gaussPhase hs (u j))
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin e)).integral_comp'
    (fun x : Fin e → ℝ => (∏ j, gaussPhase s (u j) (x j)).re)
  calc ∫ θ : EuclideanSpace ℝ (Fin e), exp (-s * ‖θ‖ ^ 2) * cos (inner ℝ u θ)
      = ∫ θ : EuclideanSpace ℝ (Fin e), (∏ j, gaussPhase s (u j) (θ j)).re := by
        congr 1; ext θ; exact hre θ
    _ = ∫ x : Fin e → ℝ, (∏ j, gaussPhase s (u j) (x j)).re := hmp
    _ = (∫ x : Fin e → ℝ, ∏ j, gaussPhase s (u j) (x j)).re := integral_re hint
    _ = (∏ j, ∫ v : ℝ, gaussPhase s (u j) v).re := by
        rw [integral_fintype_prod_volume_eq_prod]
    _ = _ := by
      simp_rw [integral_gaussPhase hs]
      rw [← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_mul_distrib, ← Real.exp_sum,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_div,
        Finset.sum_neg_distrib, EuclideanSpace.real_norm_sq_eq]

/-! ### The integrals over `(0, ∞)` after the substitution `s = |x|²/(4v²)` (book 2273-2276) -/

/-- `s ↦ s^{-d/2} e^{-R/(4s)}` for `d = k + 3` (the integrand of the display of book 2273-2274, `R = |x|²`),
with `s^{-d/2}` written as `((√s)^d)⁻¹`. -/
noncomputable def gs (k : ℕ) (R s : ℝ) : ℝ := ((√s) ^ (k + 3))⁻¹ * exp (-(R / (4 * s)))

/-- FILL: `v ↦ v^n e^{-v²}` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg_sq (n : ℕ) :
    IntegrableOn (fun v : ℝ => v ^ n * exp (-v ^ 2)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := (n : ℝ)) (b := 1)
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by norm_num) one_pos
  refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

/-- The change of variables `s = (w²/4)/v²` turns `gs k (w²)` into `2^{k+2} w^{-(k+1)} v^k e^{-v²}`
(book 2273-2276: "`= |x|^{2-d}/(2π^{d/2}) ∫ v^{d-3} e^{-v²}`", `d = k + 3`). -/
theorem gs_pointwise {k : ℕ} {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    (2 * (w ^ 2 / 4) / v ^ 3) * gs k (w ^ 2) (w ^ 2 / 4 / v ^ 2) =
      2 ^ (k + 2) * (w ^ (k + 1))⁻¹ * (v ^ k * exp (-v ^ 2)) := by
  unfold gs
  have hsq : √(w ^ 2 / 4 / v ^ 2) = w / 2 / v := by
    have : w ^ 2 / 4 / v ^ 2 = (w / 2 / v) ^ 2 := by field_simp; norm_num
    rw [this, Real.sqrt_sq (by positivity)]
  have hexp : -(w ^ 2 / (4 * (w ^ 2 / 4 / v ^ 2))) = -v ^ 2 := by
    field_simp
  have hinv : ((w / 2 / v) ^ (k + 3))⁻¹ = 2 ^ (k + 3) * v ^ (k + 3) / w ^ (k + 3) := by
    rw [← inv_pow, show (w / 2 / v)⁻¹ = 2 * v / w by field_simp, div_pow, mul_pow]
  rw [hsq, hexp, hinv]
  field_simp
  ring

/-- FILL: `gs k R` is integrable on `(0, ∞)` for `R > 0` (absolute convergence of the `s`-integral, book 2283);
proved through the substitution `s = (R/4)/v²`. -/
theorem integrableOn_gs {k : ℕ} {R : ℝ} (hR : 0 < R) : IntegrableOn (gs k R) (Ioi 0) := by
  obtain ⟨w, hw, rfl⟩ : ∃ w : ℝ, 0 < w ∧ R = w ^ 2 :=
    ⟨√R, Real.sqrt_pos.2 hR, (Real.sq_sqrt hR.le).symm⟩
  rw [integrableOn_Ioi_comp_div_sq (A := w ^ 2 / 4) (by positivity)]
  refine IntegrableOn.congr_fun
    ((integrableOn_pow_mul_exp_neg_sq k).const_mul (2 ^ (k + 2) * (w ^ (k + 1))⁻¹))
    (fun v hv => ?_) measurableSet_Ioi
  exact (gs_pointwise hw hv).symm

/-- Book 2273-2276: `∫_0^∞ s^{-d/2} e^{-|x|²/(4s)} ds = 2^{d-1} |x|^{2-d} ∫_0^∞ v^{d-3} e^{-v²} dv`
(`d = k + 3`, `|x| = w`). -/
theorem integral_gs {k : ℕ} {w : ℝ} (hw : 0 < w) :
    ∫ s in Ioi (0 : ℝ), gs k (w ^ 2) s =
      2 ^ (k + 2) * (w ^ (k + 1))⁻¹ * ∫ v in Ioi (0 : ℝ), v ^ k * exp (-v ^ 2) := by
  rw [integral_Ioi_comp_div_sq (A := w ^ 2 / 4) (by positivity), ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun v hv => gs_pointwise hw hv

/-! ### Polar coordinates and integration by parts (book 2277-2283) -/

/-- Integration by parts (book 2282-2283; FILL: the boundary terms vanish): `∫_0^∞ v^{k+2} e^{-v²} dv = (k+1)/2 ∫_0^∞ v^k e^{-v²} dv`
(the book's `∫ v^{d-1}e^{-v²} = ((d-2)/2) ∫ v^{d-3} e^{-v²}` with `d = k + 3`). -/
theorem integral_pow_mul_exp_ibp (k : ℕ) :
    ∫ v in Ioi (0 : ℝ), v ^ (k + 2) * exp (-v ^ 2) =
      ((k + 1) / 2) * ∫ v in Ioi (0 : ℝ), v ^ k * exp (-v ^ 2) := by
  have hu : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := fun x _ => by
    simpa using hasDerivAt_pow (k + 1) x
  have hv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(exp (-x ^ 2) / 2)) (x * exp (-x ^ 2)) x := fun x _ => by
    have h2 : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * x)) x := by
      have := (hasDerivAt_pow 2 x).neg
      exact this.congr_deriv (by norm_num)
    exact ((h2.exp.div_const 2).neg).congr_deriv (by ring)
  have hlim : Tendsto (fun x : ℝ => x ^ (k + 1) * exp (-x ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (x ^ 2) ^ (k + 1) * exp (-(x ^ 2))) atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp (tendsto_pow_atTop two_ne_zero)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have : x ^ (k + 1) ≤ (x ^ 2) ^ (k + 1) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hx (by omega)
      exact mul_le_mul_of_nonneg_right this (exp_pos _).le
  have hinf : Tendsto (fun x : ℝ => x ^ (k + 1) * -(exp (-x ^ 2) / 2)) atTop (𝓝 0) := by
    have := hlim.const_mul (-(1 / 2 : ℝ))
    rw [mul_zero] at this
    exact this.congr (fun x => by ring)
  have hzero : Tendsto (fun x : ℝ => x ^ (k + 1) * -(exp (-x ^ 2) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => x ^ (k + 1) * -(exp (-x ^ 2) / 2)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
    (u := fun x : ℝ => x ^ (k + 1)) (u' := fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k)
    (v := fun x : ℝ => -(exp (-x ^ 2) / 2)) (v' := fun x : ℝ => x * exp (-x ^ 2)) hu hv
    (by
      refine IntegrableOn.congr_fun (integrableOn_pow_mul_exp_neg_sq (k + 2))
        (fun x hx => ?_) measurableSet_Ioi
      show x ^ (k + 2) * exp (-x ^ 2) = x ^ (k + 1) * (x * exp (-x ^ 2))
      ring)
    (by
      refine IntegrableOn.congr_fun
        ((integrableOn_pow_mul_exp_neg_sq k).const_mul (-(((k + 1 : ℕ) : ℝ) / 2)))
        (fun x hx => ?_) measurableSet_Ioi
      show -(((k + 1 : ℕ) : ℝ) / 2) * (x ^ k * exp (-x ^ 2)) =
        ((k + 1 : ℕ) : ℝ) * x ^ k * -(exp (-x ^ 2) / 2)
      ring)
    hzero hinf
  have e1 : ∫ x in Ioi (0 : ℝ), x ^ (k + 1) * (x * exp (-x ^ 2)) =
      ∫ v in Ioi (0 : ℝ), v ^ (k + 2) * exp (-v ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have e2 : ∫ x in Ioi (0 : ℝ), ((k + 1 : ℕ) : ℝ) * x ^ k * -(exp (-x ^ 2) / 2) =
      -(((k + 1 : ℕ) : ℝ) / 2) * ∫ v in Ioi (0 : ℝ), v ^ k * exp (-v ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  rw [e1, e2] at h
  rw [h]
  push_cast
  ring

/-- Polar coordinates (book 2282, "integrating the Gaussian in polar coordinates"): `π^{d/2} = ∫_{ℝ^d} e^{-|y|²} dy = d ω_d ∫_0^∞ r^{d-1} e^{-r²} dr`
(`d = k + 3`). -/
theorem polar_gaussian (k : ℕ) :
    √π ^ (k + 3) = ((k + 3 : ℕ) : ℝ) * unitBallVolume (k + 3) *
      ∫ r in Ioi (0 : ℝ), r ^ (k + 2) * exp (-r ^ 2) := by
  have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin (k + 3))))
    (fun r : ℝ => exp (-r ^ 2))
  have hL : ∫ x : EuclideanSpace ℝ (Fin (k + 3)), exp (-‖x‖ ^ 2) = √π ^ (k + 3) := by
    have := integral_gaussCos_euclidean (e := k + 3) one_pos 0
    simpa using this
  rw [hL] at h
  rw [h]
  simp [nsmul_eq_mul, smul_eq_mul, unitBallVolume, Measure.real]
  ring

/-- `∫_0^∞ v^{d-3} e^{-v²} dv = 2 π^{d/2} / (d (d-2) ω_d)`, `d = k + 3` (book 2277-2283). -/
theorem integral_pow_exp_neg_sq (k : ℕ) :
    ∫ v in Ioi (0 : ℝ), v ^ k * exp (-v ^ 2) =
      2 * √π ^ (k + 3) / (((k + 3 : ℕ) : ℝ) * ((k : ℝ) + 1) * unitBallVolume (k + 3)) := by
  have h1 := polar_gaussian k
  rw [integral_pow_mul_exp_ibp] at h1
  have hω := unitBallVolume_pos (k + 3)
  rw [eq_div_iff (by positivity)]
  push_cast at h1 ⊢
  linarith

/-! ### Fubini and the assembly (book 2269-2274) -/

/-- `subIntegrand` splits as a function of `s` times the Gaussian `e^{-s t²}` (book 2257-2258). -/
theorem subIntegrand_eq {t m s : ℝ} :
    subIntegrand t m s = ((√s)⁻¹ * exp (-(m ^ 2 / (4 * s)))) * exp (-s * t ^ 2) := by
  have : -(s * t ^ 2) - m ^ 2 / (4 * s) = -(m ^ 2 / (4 * s)) + -s * t ^ 2 := by ring
  unfold subIntegrand
  rw [this, exp_add]
  ring

/-- `∫_{ℝ^e} e^{-s|θ|²} dθ = (π/s)^{e/2}` (the case `u = 0` of `integral_gaussCos_euclidean`). -/
theorem integral_gauss_euclidean {e : ℕ} {s : ℝ} (hs : 0 < s) :
    ∫ θ : EuclideanSpace ℝ (Fin e), exp (-s * ‖θ‖ ^ 2) = √(π / s) ^ e := by
  simpa using integral_gaussCos_euclidean hs (0 : EuclideanSpace ℝ (Fin e))

/-- The powers of `s` combine: `s^{-1/2} (π/s)^{e/2} = π^{e/2} s^{-(e+1)/2}` (`e = k + 2`). -/
theorem prefactor {k : ℕ} {s : ℝ} (hs : 0 < s) :
    (√s)⁻¹ * √(π / s) ^ (k + 2) = √π ^ (k + 2) * ((√s) ^ (k + 3))⁻¹ := by
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have h3 : (√s) ^ (k + 3) = √s * (√s) ^ (k + 2) := by ring
  rw [Real.sqrt_div pi_pos.le s, div_pow, h3]
  field_simp

/-- The `θ`-integral of `subIntegrand ‖θ‖ m s` (book 2269-2274: Gaussian integration). -/
theorem integral_subIntegrand_euclidean {k : ℕ} {m s : ℝ} (hs : 0 < s) :
    ∫ θ : EuclideanSpace ℝ (Fin (k + 2)), subIntegrand ‖θ‖ m s =
      √π ^ (k + 2) * gs k (m ^ 2) s := by
  simp_rw [subIntegrand_eq]
  rw [integral_const_mul, integral_gauss_euclidean hs]
  unfold gs
  calc (√s)⁻¹ * exp (-(m ^ 2 / (4 * s))) * √(π / s) ^ (k + 2)
      = ((√s)⁻¹ * √(π / s) ^ (k + 2)) * exp (-(m ^ 2 / (4 * s))) := by ring
    _ = _ := by rw [prefactor hs]; ring

/-- The `θ`-integral of `cos(u·θ)` times `subIntegrand ‖θ‖ m s` (book 2269-2274). -/
theorem integral_cos_mul_subIntegrand {k : ℕ} {m s : ℝ} (hs : 0 < s)
    (u : EuclideanSpace ℝ (Fin (k + 2))) :
    ∫ θ : EuclideanSpace ℝ (Fin (k + 2)), cos (inner ℝ u θ) * subIntegrand ‖θ‖ m s =
      √π ^ (k + 2) * gs k (‖u‖ ^ 2 + m ^ 2) s := by
  have h1 : ∀ θ : EuclideanSpace ℝ (Fin (k + 2)), cos (inner ℝ u θ) * subIntegrand ‖θ‖ m s =
      ((√s)⁻¹ * exp (-(m ^ 2 / (4 * s)))) * (exp (-s * ‖θ‖ ^ 2) * cos (inner ℝ u θ)) := by
    intro θ; rw [subIntegrand_eq]; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_gaussCos_euclidean hs u]
  unfold gs
  have h2 : exp (-(m ^ 2 / (4 * s))) * exp (-‖u‖ ^ 2 / (4 * s)) =
      exp (-((‖u‖ ^ 2 + m ^ 2) / (4 * s))) := by
    rw [← exp_add]; congr 1; ring
  calc (√s)⁻¹ * exp (-(m ^ 2 / (4 * s))) * (√(π / s) ^ (k + 2) * exp (-‖u‖ ^ 2 / (4 * s)))
      = ((√s)⁻¹ * √(π / s) ^ (k + 2)) *
          (exp (-(m ^ 2 / (4 * s))) * exp (-‖u‖ ^ 2 / (4 * s))) := by ring
    _ = _ := by rw [prefactor hs, h2]; ring

/-- The integrand of the first Gaussian identity is integrable on `ℝ^e × (0, ∞)` (book 2283: "all the
integrals that we exchange are absolutely convergent when `m > 0` and `d ≥ 3`"). -/
theorem integrable_subIntegrand_prod {k : ℕ} {m : ℝ} (hm : 0 < m) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => subIntegrand ‖p.1‖ m p.2)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : Measurable
      (fun p : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => subIntegrand ‖p.1‖ m p.2) := by
    unfold subIntegrand; fun_prop
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with s hs
    have hs' : (0 : ℝ) < s := hs
    refine ((integrable_gauss_euclidean (e := k + 2) hs').const_mul
      ((√s)⁻¹ * exp (-(m ^ 2 / (4 * s))))).congr (Eventually.of_forall fun θ => ?_)
    exact subIntegrand_eq.symm
  · have hH : IntegrableOn (fun s => √π ^ (k + 2) * gs k (m ^ 2) s) (Ioi 0) :=
      (integrableOn_gs (by positivity)).const_mul _
    have hg : ∀ s : ℝ, 0 < s → ∫ θ : EuclideanSpace ℝ (Fin (k + 2)), ‖subIntegrand ‖θ‖ m s‖ =
        √π ^ (k + 2) * gs k (m ^ 2) s := by
      intro s hs
      rw [← integral_subIntegrand_euclidean hs (m := m)]
      congr 1; ext θ; exact Real.norm_of_nonneg (subIntegrand_nonneg _ _ _)
    refine hH.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with s hs
    exact (hg s hs).symm

/-- FILL: absolute convergence of the exchanged integrals with the factor `cos(u·θ)` (book 2283). -/
theorem integrable_cos_mul_subIntegrand_prod {k : ℕ} {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin (k + 2))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (k + 2)) × ℝ =>
      cos (inner ℝ u p.1) * subIntegrand ‖p.1‖ m p.2)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
  (integrable_subIntegrand_prod hm).bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun p => by simpa using abs_cos_le_one _)

/-- FILL: `θ ≠ 0` almost everywhere on `ℝ^e`, `e ≥ 2` (the point `θ = 0` is a null set; the first Gaussian identity needs `t = |θ| > 0`). -/
theorem ae_ne_zero_euclidean {e : ℕ} (he : 2 ≤ e) :
    ∀ᵐ θ : EuclideanSpace ℝ (Fin e) ∂volume, θ ≠ 0 := by
  haveI : NeZero e := ⟨by omega⟩
  rw [ae_iff]
  simp

/-- Book 2257-2258 applied to `t = |θ|`: `e^{-m|θ|} cos(u·θ)/|θ| = π^{-1/2} ∫_0^∞ cos(u·θ) s^{-1/2} e^{-s|θ|² - m²/(4s)} ds`. -/
theorem integrand_eq {e : ℕ} {m : ℝ} (hm : 0 < m) (u : EuclideanSpace ℝ (Fin e))
    {θ : EuclideanSpace ℝ (Fin e)} (hθ : θ ≠ 0) :
    exp (-m * ‖θ‖) * cos (inner ℝ u θ) / ‖θ‖ =
      (√π)⁻¹ * ∫ s in Ioi (0 : ℝ), cos (inner ℝ u θ) * subIntegrand ‖θ‖ m s := by
  have ht : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  rw [integral_const_mul]
  calc exp (-m * ‖θ‖) * cos (inner ℝ u θ) / ‖θ‖
      = cos (inner ℝ u θ) * (exp (-m * ‖θ‖) / ‖θ‖) := by ring
    _ = _ := by rw [subordination ht hm]; ring

/-- The integrability of the integrand of `eq:continuum-partial-integral` (book 2283). -/
theorem integrable_continuum_integrand (e : ℕ) (he : 2 ≤ e) (u : EuclideanSpace ℝ (Fin e)) (m : ℝ)
    (hm : 0 < m) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin e) =>
      Real.exp (-m * ‖θ‖) * Real.cos (inner ℝ u θ) / ‖θ‖) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  have h1 := (integrable_cos_mul_subIntegrand_prod hm u).integral_prod_left
  refine (h1.const_mul (√π)⁻¹).congr ?_
  filter_upwards [ae_ne_zero_euclidean he] with θ hθ
  exact (integrand_eq hm u hθ).symm

/-- Book 2269-2274: the right side of `eq:continuum-partial-integral` becomes
`(4π)^{-d/2} ∫_0^∞ s^{-d/2} e^{-|x|²/(4s)} ds` (here before the factor `1/(2(2π)^{d-1})`, `d = k + 3`). -/
theorem integral_continuum_integrand {k : ℕ} {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin (k + 2))) :
    ∫ θ : EuclideanSpace ℝ (Fin (k + 2)), exp (-m * ‖θ‖) * cos (inner ℝ u θ) / ‖θ‖ =
      (√π)⁻¹ * (√π ^ (k + 2) * ∫ s in Ioi (0 : ℝ), gs k (‖u‖ ^ 2 + m ^ 2) s) := by
  have h1 : ∫ θ : EuclideanSpace ℝ (Fin (k + 2)), exp (-m * ‖θ‖) * cos (inner ℝ u θ) / ‖θ‖ =
      ∫ θ : EuclideanSpace ℝ (Fin (k + 2)),
        (√π)⁻¹ * ∫ s in Ioi (0 : ℝ), cos (inner ℝ u θ) * subIntegrand ‖θ‖ m s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_euclidean (e := k + 2) (by omega)] with θ hθ
    exact integrand_eq hm u hθ
  rw [h1, integral_const_mul]
  congr 1
  have hswap := integral_integral_swap (μ := volume) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun (θ : EuclideanSpace ℝ (Fin (k + 2))) (s : ℝ) =>
      cos (inner ℝ u θ) * subIntegrand ‖θ‖ m s) (integrable_cos_mul_subIntegrand_prod hm u)
  rw [hswap, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => integral_cos_mul_subIntegrand hs u

/-- The bookkeeping of the constants in book 2269-2283 (FILL: the factor `(4π)^{-d/2}` of book 2273 is merged here): with `a = √π`, `w = |x|`,
`1/(2(2π)^{d-1}) · π^{-1/2} · π^{(d-1)/2} · 2^{d-1} w^{2-d} · 2π^{d/2}/(d(d-2)ω_d) = w^{2-d}/(d(d-2)ω_d)`, `d = k + 3`. -/
theorem final_algebra (a w ω : ℝ) (k : ℕ) (ha : 0 < a) (hw : 0 < w) (hω : 0 < ω) :
    1 / (((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 2) * ω) * (w ^ (k + 1))⁻¹ =
      1 / (2 * (2 * a ^ 2) ^ (k + 2)) *
        (a⁻¹ * (a ^ (k + 2) * (2 ^ (k + 2) * (w ^ (k + 1))⁻¹ *
          (2 * a ^ (k + 3) / (((k + 3 : ℕ) : ℝ) * ((k : ℝ) + 1) * ω))))) := by
  push_cast
  have h1 : (k : ℝ) + 3 - 2 = (k : ℝ) + 1 := by ring
  rw [h1]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  field_simp
  ring

/-- **`eq:continuum-partial-integral`** (book 2236-2283, `d ≥ 3`): with `d = e + 1` and `x = (u, m)`,
`a_d |x|^{2-d} = 1/(2(2π)^{d-1}) ∫_{ℝ^{d-1}} e^{-m|θ|} cos(u·θ)/|θ| dθ`. -/
theorem continuum_partial_integral (e : ℕ) (he : 2 ≤ e) (u : EuclideanSpace ℝ (Fin e)) (m : ℝ)
    (hm : 0 < m) :
    greenConstAd (e + 1) * (‖u‖ ^ 2 + m ^ 2) ^ ((2 - ((e + 1 : ℕ) : ℝ)) / 2) =
      1 / (2 * (2 * Real.pi) ^ e) *
        ∫ θ : EuclideanSpace ℝ (Fin e), Real.exp (-m * ‖θ‖) * Real.cos (inner ℝ u θ) / ‖θ‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  rw [integral_continuum_integrand hm u]
  have hR : 0 < ‖u‖ ^ 2 + m ^ 2 := by positivity
  obtain ⟨w, hw, hw2⟩ : ∃ w : ℝ, 0 < w ∧ ‖u‖ ^ 2 + m ^ 2 = w ^ 2 :=
    ⟨√(‖u‖ ^ 2 + m ^ 2), Real.sqrt_pos.2 hR, (Real.sq_sqrt hR.le).symm⟩
  rw [hw2, integral_gs hw, integral_pow_exp_neg_sq]
  have hpow : (w ^ 2) ^ ((2 - ((k + 2 + 1 : ℕ) : ℝ)) / 2) = (w ^ (k + 1))⁻¹ := by
    rw [← Real.rpow_natCast w 2, ← Real.rpow_mul hw.le,
      show ((2 : ℕ) : ℝ) * ((2 - ((k + 2 + 1 : ℕ) : ℝ)) / 2) = -((k + 1 : ℕ) : ℝ) by
        push_cast; ring,
      Real.rpow_neg hw.le, Real.rpow_natCast]
  rw [hpow]
  unfold greenConstAd
  rw [show k + 2 + 1 = k + 3 from rfl, show 2 * π = 2 * √π ^ 2 by rw [Real.sq_sqrt pi_pos.le]]
  exact final_algebra (√π) w (unitBallVolume (k + 3)) k (Real.sqrt_pos.2 pi_pos) hw
    (unitBallVolume_pos _)

end LaplacianGrowth.GreenContinuum
