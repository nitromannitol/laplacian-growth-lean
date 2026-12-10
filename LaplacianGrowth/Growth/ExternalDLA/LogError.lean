import LaplacianGrowth.Continuum.ArcsinePotential
import LaplacianGrowth.Continuum.NewtonShell
import LaplacianGrowth.Potential.GreenAsymptoticsPlane
import LaplacianGrowth.Potential.BallGreens
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# `l.arcsine-log-error` and `l.kernel-log-error` (book pin `65beea4`, `chapter-external-dla.tex`)

The two estimates of Section `ss.sharp-beurling` that prepare the proof of `t.beurling` (strategy lines 301-306):
the average of `log(1 + 1/|s - t|)` under the arcsine law `μ_{0,n}` is of order `n^{-1/2}` (Lemma `l.arcsine-log-error`,
statement lines 308-317, proof lines 319-336), and the potential kernel `a(z)` is `(1/2π) log r + κ` up to a constant
times `log(1 + 1/r)` when `r` is within two of `|z|` (Lemma `l.kernel-log-error`, statement lines 341-354, proof lines
356-365).

Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* Line 335, `l.arcsine-potential`(b) with `q = 1`: `arcsine_potential_b_one`, from the library form
  `LaplacianGrowth.Continuum.ArcsinePotential.arcsine_potential_b`, whose circle identity is discharged by
  Newton's shell theorem in library form (`circle_identity`, as in the Book proof of `l.arcsine-potential`).
* Line 322, "moving `s` to the nearest point of `[0, n]` can only increase the integrand": `log_one_add_inv_le_proj`.
* Lines 322-324, "we may assume that `s = n sin²φ` with `0 ≤ φ ≤ π/2`": `exists_sin_sq_eq`.
* Lines 324-328, "Let `Θ` be uniform on `[0, π]`. By the substitution `t = n sin²θ`, the variable `T = n sin²Θ` has law
  `μ_{0,n}` ..., and since `sin²` has period `π`, so do `T_± = n sin²(Θ ± φ)`": FILL `map_sin_sq_add` (the image of the
  Lebesgue measure on `(0, π)` under `θ ↦ n sin²(θ + φ)` is `π μ_{0,n}`, for every real `φ`), through
  `integral_sin_sq_add` (`sin²` has period `π`, `sin(θ + π/2) = cos θ`, `cos²θ = (1 + cos 2θ)/2`, and the library's
  substitution `t = (1 + cos ψ)/2` for `ψ` uniform on `[0, 2π]`, `ArcsinePotential.integral_arcsineLaw_circle`); then
  `integral_arcsineLaw_sin_sq` and `integrable_arcsineLaw_sin_sq`.
* Lines 328-330, the identity `sin²θ - sin²φ = sin(θ + φ) sin(θ - φ)` and `|T - s| = √(T₊T₋)`: `sin_sq_sub_sin_sq`,
  `abs_sub_eq_sqrt_mul_sqrt`.
* Lines 330-332, `(1 + 1/√(T₊T₋))² ≤ (1 + 1/T₊)(1 + 1/T₋)`, the difference being `(T₊^{-1/2} - T₋^{-1/2})²`, after
  logarithms: `log_one_add_inv_sqrt_mul_le`. With Lean's `1/0 = 0` it holds at every `θ`, not only almost surely.
* Lines 332-335, "Taking logarithms and expectations, we bound the integral in the lemma by `∫ log(1 + 1/t) μ_{0,n}(dt)`":
  `arcsine_log_error_of_mem` (for `s ∈ [0, n]`), then `arcsine_log_error` (FILL: the integrand is integrable).
  The proof gives the bound `2/√n` (lines 334-335); the statement (line 314) asks for `4/√n`, which follows.
* Line 357, `log(2 + |z|) - log|z| ≤ 2/|z|`: `log_two_add_sub_log_le`.
* Lines 357-361, the constant `C₀` with `|a(z) - (1/2π) log(2 + |z|) - κ| ≤ C₀/(2 + |z|)` for every `z ∈ ℤ²`, from
  `eq:beurling-kernel-asymptotic` (`chapter-discrete-potential-theory.tex` line 2370, the library form
  `LaplacianGrowth.GreenAsymptotics.greenasymp_two` of the case `d = 2` of `t.greenasymp`): `exists_kernel_log_two_add`
  (FILL "the finitely many sites near the origin only enlarge `C₀`": `LaplacianGrowth.BallGreens.exists_abs_le_ball`, a
  ball of `ℤ²` is finite).
* Lines 361-364, both assertions with `C₁ = 2C₀ + 2/π`: `inv_two_add_le_two_log`, `log_add_four_le`,
  `kernel_log_error_of_two_add`, and the statement `kernel_log_error`.
-/

open MeasureTheory Set
open scoped Real ENNReal

namespace LaplacianGrowth.ExternalDLA

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### `l.arcsine-potential`(b) with `q = 1` (line 335) -/

/-- The circle identity `(2π)⁻¹ ∫_0^{2π} log|w - e^{iθ}| dθ = log|w|` for `|w| ≥ 1` (`chapter-continuous-potential-theory.tex`
lines 1399-1402) from Newton's shell theorem for the unit circle in library form
(`LaplacianGrowth.Continuum.NewtonShell.average_contGreen_sub_smul`, the case `d = 2`, `r = 1`, `|x| ≥ 1`), through
`LaplacianGrowth.Continuum.ArcsinePotential.circle_identity_of_shell`: the hypothesis of the library form of
`l.arcsine-potential`, discharged as in the Book proof `LaplacianGrowth.Book.l_arcsine_potential`. -/
theorem circle_identity (w : ℂ) (hw : 1 ≤ ‖w‖) :
    (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, Real.log ‖w - Complex.exp (θ * Complex.I)‖ = Real.log ‖w‖ :=
  ArcsinePotential.circle_identity_of_shell (fun x hx => by
    have h := NewtonShell.average_contGreen_sub_smul (d := 2) le_rfl one_pos x (w := eucBasis 2 0)
      (Continuum.GaussHeat.norm_eucBasis' 0)
    rwa [if_neg (not_lt.2 hx)] at h) w hw

/-- Line 335, `l.arcsine-potential`(b) with `q = 1` on `[0, n]`: `t ↦ log(1 + 1/t)` is integrable under `μ_{0,n}` and
`∫ log(1 + 1/t) μ_{0,n}(dt) ≤ 2/√n` (the bound `2 √(q/(β - α))` with `q = 1`, `α = 0`, `β = n`). -/
theorem arcsine_potential_b_one {n : ℝ} (hn : 0 < n) :
    Integrable (fun t : ℝ => Real.log (1 + 1 / t)) (arcsineLaw 0 n) ∧
      ∫ t, Real.log (1 + 1 / t) ∂arcsineLaw 0 n ≤ 2 / Real.sqrt n := by
  obtain ⟨hI, hE⟩ := ArcsinePotential.arcsine_potential_b circle_identity hn zero_le_one
  simp only [sub_zero] at hI hE
  refine ⟨hI, hE.trans_eq ?_⟩
  rw [one_div n, Real.sqrt_inv, div_eq_mul_inv]

/-! ### The angle parametrization of the arcsine law (lines 324-328) -/

/-- FILL (lines 324-328): for `G` measurable with `|G| ≤ 1` and every real `φ`,
`∫_0^π G(sin²(θ + φ)) dθ = π ∫ G dμ_{0,1}`. Since `sin²` has period `π` (line 327), the integral over `[0, π]` of
`G(sin²(θ + φ))` does not depend on `φ`; at `φ = π/2` the integrand is `G(cos²θ) = G((1 + cos 2θ)/2)`, and `ψ = 2θ` is
uniform on `[0, 2π]`, where `(1 + cos ψ)/2` has law `μ_{0,1}` (the projection of the uniform distribution on a circle,
line 326; `chapter-continuous-potential-theory.tex` lines 1387-1390, `ArcsinePotential.integral_arcsineLaw_circle`). -/
theorem integral_sin_sq_add {G : ℝ → ℝ} (hG : Measurable G) (hb : ∀ t, |G t| ≤ 1) (φ : ℝ) :
    ∫ θ in (0:ℝ)..π, G (Real.sin (θ + φ) ^ 2) = π * ∫ t, G t ∂arcsineLaw 0 1 := by
  have hper : Function.Periodic (fun θ : ℝ => G (Real.sin θ ^ 2)) π := fun θ => by
    simp only [Real.sin_add_pi, neg_sq]
  have hshift : ∀ c : ℝ, ∫ θ in (0:ℝ)..π, G (Real.sin (θ + c) ^ 2) = ∫ θ in (0:ℝ)..π, G (Real.sin θ ^ 2) := by
    intro c
    have h1 := intervalIntegral.integral_comp_add_right (fun θ : ℝ => G (Real.sin θ ^ 2)) c (a := 0) (b := π)
    have h2 := hper.intervalIntegral_add_eq c 0
    simp only [zero_add] at h1 h2
    rw [h1, add_comm π c, h2]
  -- `φ = π/2`: `sin(θ + π/2)² = cos²θ = (1 + cos 2θ)/2`
  have hcos : ∫ θ in (0:ℝ)..π, G (Real.sin (θ + π / 2) ^ 2) =
      ∫ θ in (0:ℝ)..π, (fun ψ => G ((1 + Real.cos ψ) / 2)) (2 * θ) := by
    congr 1
    ext θ
    simp only [Real.sin_add_pi_div_two, Real.cos_sq θ]
    ring_nf
  have hmul := intervalIntegral.integral_comp_mul_left (fun ψ => G ((1 + Real.cos ψ) / 2)) (a := 0) (b := π)
    (two_ne_zero (α := ℝ))
  have hFm : Measurable (fun ψ : ℝ => G ((1 + Real.cos ψ) / 2)) := hG.comp (by fun_prop)
  have hint : IntervalIntegrable (fun ψ => G ((1 + Real.cos ψ) / 2)) volume 0 (2 * π) :=
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun hFm.aestronglyMeasurable
      (ae_of_all _ fun ψ => by simpa using hb ((1 + Real.cos ψ) / 2))
  obtain ⟨-, hcirc⟩ := ArcsinePotential.integral_arcsineLaw_circle hG hint
  rw [hshift φ, ← hshift (π / 2), hcos, hmul, mul_zero, hcirc, smul_eq_mul]
  have hπ := Real.pi_pos
  field_simp

/-- FILL (lines 324-328, "the variable `T = n sin²Θ` has law `μ_{0,n}` ... so do `T_± = n sin²(Θ ± φ)`"): for `n > 0` and
every real `φ`, the image of the Lebesgue measure on `(0, π)` under `θ ↦ n sin²(θ + φ)` is `π μ_{0,n}`; with `Θ` uniform
on `[0, π]`, the variable `n sin²(Θ + φ)` has law `μ_{0,n}` (`φ = 0` gives `T`, `±φ` gives `T_±`). -/
theorem map_sin_sq_add {n : ℝ} (hn : 0 < n) (φ : ℝ) :
    (volume.restrict (Ioo 0 π)).map (fun θ : ℝ => n * Real.sin (θ + φ) ^ 2) =
      ENNReal.ofReal π • arcsineLaw 0 n := by
  have hTm : Measurable (fun θ : ℝ => n * Real.sin (θ + φ) ^ 2) := by fun_prop
  haveI := ArcsinePotential.isProbabilityMeasure_arcsineLaw hn
  ext A hA
  rw [Measure.map_apply hTm hA, Measure.smul_apply, smul_eq_mul]
  have hGm : Measurable (fun t : ℝ => A.indicator (1 : ℝ → ℝ) (n * t)) :=
    (measurable_one.indicator hA).comp (measurable_const_mul n)
  have hGb : ∀ t : ℝ, |A.indicator (1 : ℝ → ℝ) (n * t)| ≤ 1 := by
    intro t
    by_cases h : n * t ∈ A <;> simp [h]
  have key := integral_sin_sq_add hGm hGb φ
  -- the left side is the mass of `T⁻¹ A` under the Lebesgue measure on `(0, π)`
  have hL : ∫ θ in (0:ℝ)..π, A.indicator (1 : ℝ → ℝ) (n * Real.sin (θ + φ) ^ 2) =
      (volume.restrict (Ioo 0 π)).real ((fun θ : ℝ => n * Real.sin (θ + φ) ^ 2) ⁻¹' A) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator_one (hTm hA)]
    congr 1
  -- the right side is `π` times the mass of `A` under `μ_{0,n}`
  have hR : ∫ t, A.indicator (1 : ℝ → ℝ) (n * t) ∂arcsineLaw 0 1 = (arcsineLaw 0 n).real A := by
    rw [← integral_indicator_one hA,
      ArcsinePotential.integral_arcsineLaw_affine hn (measurable_one.indicator hA)]
    simp only [sub_zero, zero_add]
  rw [hL, hR] at key
  rw [← ENNReal.ofReal_toReal (measure_ne_top (volume.restrict (Ioo 0 π)) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (arcsineLaw 0 n) A), ← ENNReal.ofReal_mul Real.pi_pos.le]
  exact congrArg ENNReal.ofReal key

/-- Lines 324-328: for `n > 0`, every real `φ` and `g` measurable, `∫_0^π g(n sin²(θ + φ)) dθ = π ∫ g dμ_{0,n}`
(`map_sin_sq_add`). -/
theorem integral_arcsineLaw_sin_sq {n : ℝ} (hn : 0 < n) (φ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ θ in Ioo 0 π, g (n * Real.sin (θ + φ) ^ 2) = π * ∫ t, g t ∂arcsineLaw 0 n := by
  have hTm : Measurable (fun θ : ℝ => n * Real.sin (θ + φ) ^ 2) := by fun_prop
  have h := integral_map (μ := volume.restrict (Ioo 0 π)) hTm.aemeasurable hg.aestronglyMeasurable
  rw [map_sin_sq_add hn φ, integral_smul_measure, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul] at h
  exact h.symm

/-- Lines 324-328: for `n > 0`, every real `φ` and `g` measurable, `g` is integrable under `μ_{0,n}` iff
`θ ↦ g(n sin²(θ + φ))` is integrable on `(0, π)` (`map_sin_sq_add`). -/
theorem integrable_arcsineLaw_sin_sq {n : ℝ} (hn : 0 < n) (φ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable g (arcsineLaw 0 n) ↔ IntegrableOn (fun θ => g (n * Real.sin (θ + φ) ^ 2)) (Ioo 0 π) := by
  have hTm : Measurable (fun θ : ℝ => n * Real.sin (θ + φ) ^ 2) := by fun_prop
  have h1 : ENNReal.ofReal π ≠ 0 := by simp [Real.pi_pos]
  rw [← integrable_smul_measure h1 ENNReal.ofReal_ne_top, ← map_sin_sq_add hn φ,
    integrable_map_measure hg.aestronglyMeasurable hTm.aemeasurable]
  rfl

/-! ### The geometric mean (lines 328-332) -/

/-- Line 329: `sin²θ - sin²φ = sin(θ + φ) sin(θ - φ)`. -/
theorem sin_sq_sub_sin_sq (θ φ : ℝ) :
    Real.sin θ ^ 2 - Real.sin φ ^ 2 = Real.sin (θ + φ) * Real.sin (θ - φ) := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination (Real.sin φ ^ 2) * Real.sin_sq_add_cos_sq θ - (Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq φ

/-- Lines 328-330: for `n ≥ 0`, `s = n sin²φ` and `T = n sin²θ`, `|s - T| = √T₊ √T₋` with `T_± = n sin²(θ ± φ)`
(the identity `sin_sq_sub_sin_sq`). -/
theorem abs_sub_eq_sqrt_mul_sqrt {n : ℝ} (hn : 0 ≤ n) (θ φ : ℝ) :
    |n * Real.sin φ ^ 2 - n * Real.sin θ ^ 2| =
      Real.sqrt (n * Real.sin (θ + φ) ^ 2) * Real.sqrt (n * Real.sin (θ - φ) ^ 2) := by
  rw [Real.sqrt_mul hn, Real.sqrt_mul hn, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  have e : n * Real.sin φ ^ 2 - n * Real.sin θ ^ 2 = -(n * (Real.sin (θ + φ) * Real.sin (θ - φ))) := by
    rw [← sin_sq_sub_sin_sq]; ring
  rw [e, abs_neg, abs_mul, abs_mul, abs_of_nonneg hn]
  linear_combination (-(|Real.sin (θ + φ)| * |Real.sin (θ - φ)|)) * Real.mul_self_sqrt hn

/-- Lines 330-332: `(1 + 1/√(T₊T₋))² ≤ (1 + 1/T₊)(1 + 1/T₋)`, the difference being `(T₊^{-1/2} - T₋^{-1/2})²`; after
taking logarithms, for `a, b ≥ 0`: `log(1 + 1/(√a √b)) ≤ (log(1 + 1/a) + log(1 + 1/b))/2`. (With `1/0 = 0` in Lean this
holds for all `a, b ≥ 0`.) -/
theorem log_one_add_inv_sqrt_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (1 + 1 / (Real.sqrt a * Real.sqrt b)) ≤ (Real.log (1 + 1 / a) + Real.log (1 + 1 / b)) / 2 := by
  set p := (Real.sqrt a)⁻¹ with hp_def
  set q := (Real.sqrt b)⁻¹ with hq_def
  have hp : 0 ≤ p := inv_nonneg.2 (Real.sqrt_nonneg a)
  have hq : 0 ≤ q := inv_nonneg.2 (Real.sqrt_nonneg b)
  have e1 : 1 / (Real.sqrt a * Real.sqrt b) = p * q := by rw [one_div, mul_inv]
  have e2 : 1 / a = p ^ 2 := by rw [hp_def, inv_pow, Real.sq_sqrt ha, one_div]
  have e3 : 1 / b = q ^ 2 := by rw [hq_def, inv_pow, Real.sq_sqrt hb, one_div]
  rw [e1, e2, e3]
  -- `(1 + p²)(1 + q²) - (1 + pq)² = (p - q)²`
  have hmain : (1 + p * q) ^ 2 ≤ (1 + p ^ 2) * (1 + q ^ 2) := by nlinarith [sq_nonneg (p - q)]
  have h := Real.log_le_log (by positivity) hmain
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at h
  push_cast at h
  linarith

/-! ### `l.arcsine-log-error` (lines 308-336) -/

/-- Lines 322-324, "we may assume that `s = n sin²φ` with `0 ≤ φ ≤ π/2`": every `s ∈ [0, n]` is `n sin²φ` for
`φ = arcsin √(s/n) ∈ [0, π/2]`. -/
theorem exists_sin_sq_eq {n s : ℝ} (hn : 0 < n) (hs : s ∈ Icc 0 n) :
    ∃ φ : ℝ, φ ∈ Icc 0 (π / 2) ∧ s = n * Real.sin φ ^ 2 := by
  have h0 : 0 ≤ s / n := div_nonneg hs.1 hn.le
  have h1 : s / n ≤ 1 := (div_le_one hn).2 hs.2
  have hq0 : 0 ≤ Real.sqrt (s / n) := Real.sqrt_nonneg _
  have hq1 : Real.sqrt (s / n) ≤ 1 := Real.sqrt_le_one.2 h1
  refine ⟨Real.arcsin (Real.sqrt (s / n)), ⟨Real.arcsin_nonneg.2 hq0, Real.arcsin_le_pi_div_two _⟩, ?_⟩
  rw [Real.sin_arcsin (by linarith) hq1, Real.sq_sqrt h0]
  field_simp

/-- Lines 332-335 for `s ∈ [0, n]`: with `s = n sin²φ` (`exists_sin_sq_eq`), `T = n sin²Θ` and `T_± = n sin²(Θ ± φ)`
for `Θ` uniform on `[0, π]` (all of law `μ_{0,n}`, `map_sin_sq_add`), `|T - s| = √(T₊T₋)` (`abs_sub_eq_sqrt_mul_sqrt`)
and the logarithmic form of `(1 + 1/√(T₊T₋))² ≤ (1 + 1/T₊)(1 + 1/T₋)` (`log_one_add_inv_sqrt_mul_le`); taking
expectations bounds the integral in the lemma by `∫ log(1 + 1/t) μ_{0,n}(dt)`. FILL: the integrand is integrable
(it is nonnegative and dominated by `(log(1 + 1/T₊) + log(1 + 1/T₋))/2`, integrable by `l.arcsine-potential`(b)). -/
theorem arcsine_log_error_of_mem {n : ℝ} (hn : 0 < n) {s : ℝ} (hs : s ∈ Icc 0 n) :
    Integrable (fun t : ℝ => Real.log (1 + 1 / |s - t|)) (arcsineLaw 0 n) ∧
      ∫ t, Real.log (1 + 1 / |s - t|) ∂arcsineLaw 0 n ≤ ∫ t, Real.log (1 + 1 / t) ∂arcsineLaw 0 n := by
  obtain ⟨φ, -, hφ⟩ := exists_sin_sq_eq hn hs
  set f : ℝ → ℝ := fun t => Real.log (1 + 1 / |s - t|) with hf_def
  set g : ℝ → ℝ := fun t => Real.log (1 + 1 / t) with hg_def
  have hfm : Measurable f := by fun_prop
  have hgm : Measurable g := by fun_prop
  obtain ⟨hgI, -⟩ := arcsine_potential_b_one hn
  -- `T₊` and `T₋` have law `μ_{0,n}`
  have hgP : IntegrableOn (fun θ => g (n * Real.sin (θ + φ) ^ 2)) (Ioo 0 π) :=
    (integrable_arcsineLaw_sin_sq hn φ hgm).1 hgI
  have hgM : IntegrableOn (fun θ => g (n * Real.sin (θ + -φ) ^ 2)) (Ioo 0 π) :=
    (integrable_arcsineLaw_sin_sq hn (-φ) hgm).1 hgI
  -- the pointwise bound `log(1 + 1/|T - s|) ≤ (log(1 + 1/T₊) + log(1 + 1/T₋))/2`
  have hpt : ∀ θ : ℝ, f (n * Real.sin (θ + 0) ^ 2) ≤
      (g (n * Real.sin (θ + φ) ^ 2) + g (n * Real.sin (θ + -φ) ^ 2)) / 2 := by
    intro θ
    simp only [hf_def, hg_def, add_zero, ← sub_eq_add_neg]
    rw [hφ, abs_sub_eq_sqrt_mul_sqrt hn.le]
    exact log_one_add_inv_sqrt_mul_le (by positivity) (by positivity)
  have hf0 : ∀ t, 0 ≤ f t := fun t => by
    have : 0 ≤ 1 / |s - t| := one_div_nonneg.2 (abs_nonneg _)
    exact Real.log_nonneg (by linarith)
  have hTm : Measurable (fun θ : ℝ => n * Real.sin (θ + 0) ^ 2) := by fun_prop
  have hfP : IntegrableOn (fun θ => f (n * Real.sin (θ + 0) ^ 2)) (Ioo 0 π) := by
    refine ((hgP.add hgM).div_const 2).mono' (hfm.comp hTm).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
    exact hpt θ
  refine ⟨(integrable_arcsineLaw_sin_sq hn 0 hfm).2 hfP, ?_⟩
  have key : π * ∫ t, f t ∂arcsineLaw 0 n ≤ π * ∫ t, g t ∂arcsineLaw 0 n := by
    rw [← integral_arcsineLaw_sin_sq hn 0 hfm]
    calc ∫ θ in Ioo 0 π, f (n * Real.sin (θ + 0) ^ 2)
        ≤ ∫ θ in Ioo 0 π, (g (n * Real.sin (θ + φ) ^ 2) + g (n * Real.sin (θ + -φ) ^ 2)) / 2 :=
          integral_mono hfP ((hgP.add hgM).div_const 2) hpt
      _ = ((∫ θ in Ioo 0 π, g (n * Real.sin (θ + φ) ^ 2)) +
            ∫ θ in Ioo 0 π, g (n * Real.sin (θ + -φ) ^ 2)) / 2 := by
          rw [integral_div, integral_add hgP hgM]
      _ = π * ∫ t, g t ∂arcsineLaw 0 n := by
          rw [integral_arcsineLaw_sin_sq hn φ hgm, integral_arcsineLaw_sin_sq hn (-φ) hgm]
          ring
  exact le_of_mul_le_mul_left key Real.pi_pos

/-- Line 322, "moving `s` to the nearest point of `[0, n]` can only increase the integrand": for `t ∈ (0, n)` and
`s' = max 0 (min s n)` the nearest point of `[0, n]` to `s`, `log(1 + 1/|s - t|) ≤ log(1 + 1/|s' - t|)`. -/
theorem log_one_add_inv_le_proj {n s t : ℝ} (ht : t ∈ Ioo 0 n) :
    Real.log (1 + 1 / |s - t|) ≤ Real.log (1 + 1 / |max 0 (min s n) - t|) := by
  rcases le_or_gt s 0 with h0 | h0
  · -- `s ≤ 0`: `s' = 0`
    have e : max 0 (min s n) = 0 := by
      rw [min_eq_left (by linarith [ht.1, ht.2]), max_eq_left h0]
    rw [e, zero_sub, abs_neg, abs_of_pos ht.1, abs_of_neg (by linarith [ht.1] : s - t < 0)]
    have h3 : 0 < 1 / -(s - t) := one_div_pos.2 (by linarith [ht.1])
    refine Real.log_le_log (by linarith) ?_
    linarith [one_div_le_one_div_of_le ht.1 (by linarith : t ≤ -(s - t))]
  rcases le_or_gt n s with h1 | h1
  · -- `s ≥ n`: `s' = n`
    have e : max 0 (min s n) = n := by
      rw [min_eq_right h1, max_eq_right (by linarith [ht.1, ht.2])]
    rw [e, abs_of_pos (by linarith [ht.2] : 0 < n - t), abs_of_pos (by linarith [ht.2] : 0 < s - t)]
    have h3 : 0 < 1 / (s - t) := one_div_pos.2 (by linarith [ht.2])
    refine Real.log_le_log (by linarith) ?_
    linarith [one_div_le_one_div_of_le (by linarith [ht.2] : 0 < n - t) (by linarith : n - t ≤ s - t)]
  · -- `0 < s < n`: `s' = s`
    rw [min_eq_left h1.le, max_eq_right h0.le]

/-- `l.arcsine-log-error` (lines 308-336): let `n > 0` and `μ_{0,n}` the arcsine law on `[0, n]`. For every real `s`,
`t ↦ log(1 + 1/|s - t|)` is integrable under `μ_{0,n}` (FILL) and `∫ log(1 + 1/|s - t|) μ_{0,n}(dt) ≤ 4/√n`.
Proof as in the book: move `s` to the nearest point of `[0, n]` (line 322, `log_one_add_inv_le_proj`), then
`arcsine_log_error_of_mem` (lines 322-334) and `l.arcsine-potential`(b) with `q = 1` (line 335,
`arcsine_potential_b_one`), which gives `2/√n ≤ 4/√n`. -/
theorem arcsine_log_error {n : ℝ} (hn : 0 < n) (s : ℝ) :
    Integrable (fun t : ℝ => Real.log (1 + 1 / |s - t|)) (arcsineLaw 0 n) ∧
      ∫ t, Real.log (1 + 1 / |s - t|) ∂arcsineLaw 0 n ≤ 4 / Real.sqrt n := by
  set s' := max 0 (min s n) with hs'_def
  have hs' : s' ∈ Icc 0 n := ⟨le_max_left _ _, max_le hn.le (min_le_right _ _)⟩
  obtain ⟨hI', hE'⟩ := arcsine_log_error_of_mem hn hs'
  obtain ⟨-, hb⟩ := arcsine_potential_b_one hn
  have hle : ∀ᵐ t ∂arcsineLaw 0 n, Real.log (1 + 1 / |s - t|) ≤ Real.log (1 + 1 / |s' - t|) := by
    filter_upwards [ArcsinePotential.ae_mem_Ioo 0 n] with t ht
    exact log_one_add_inv_le_proj ht
  have hf0 : ∀ t, 0 ≤ Real.log (1 + 1 / |s - t|) := fun t => by
    have : 0 ≤ 1 / |s - t| := one_div_nonneg.2 (abs_nonneg _)
    exact Real.log_nonneg (by linarith)
  have hfm : Measurable (fun t : ℝ => Real.log (1 + 1 / |s - t|)) := by fun_prop
  have hI : Integrable (fun t : ℝ => Real.log (1 + 1 / |s - t|)) (arcsineLaw 0 n) :=
    hI'.mono' hfm.aestronglyMeasurable
      (hle.mono fun t ht => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]; exact ht)
  refine ⟨hI, ?_⟩
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  calc ∫ t, Real.log (1 + 1 / |s - t|) ∂arcsineLaw 0 n
      ≤ ∫ t, Real.log (1 + 1 / |s' - t|) ∂arcsineLaw 0 n := integral_mono_ae hI hI' hle
    _ ≤ ∫ t, Real.log (1 + 1 / t) ∂arcsineLaw 0 n := hE'
    _ ≤ 2 / Real.sqrt n := hb
    _ ≤ 4 / Real.sqrt n := by gcongr; norm_num

/-! ### `l.kernel-log-error` (lines 341-365) -/

/-- Line 357: `log(2 + x) - log x ≤ 2/x` for `x > 0` (`log y ≤ y - 1` at `y = (2 + x)/x`). -/
theorem log_two_add_sub_log_le {x : ℝ} (hx : 0 < x) : Real.log (2 + x) - Real.log x ≤ 2 / x := by
  rw [← Real.log_div (by linarith) hx.ne']
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 + x) / x by positivity)
  have e : (2 + x) / x - 1 = 2 / x := by field_simp; ring
  linarith

/-- Lines 357-361: there is a constant `C₀ ≥ 0` with `|a(z) - (1/2π) log(2 + |z|) - κ| ≤ C₀/(2 + |z|)` for every
`z ∈ ℤ²`. For `|z|` large, from `eq:beurling-kernel-asymptotic` (`chapter-discrete-potential-theory.tex` line 2370,
`LaplacianGrowth.GreenAsymptotics.greenasymp_two`) and `log(2 + |z|) - log|z| ≤ 2/|z|` (`log_two_add_sub_log_le`);
FILL: "the finitely many sites near the origin only enlarge `C₀`" (`LaplacianGrowth.BallGreens.exists_abs_le_ball`). -/
theorem exists_kernel_log_two_add : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ z : Fin 2 → ℤ,
    |potentialKernel 2 z - (1 / (2 * π)) * Real.log (2 + zdNorm z) - potentialKappa| ≤ C₀ / (2 + zdNorm z) := by
  obtain ⟨C, R, hCR⟩ := GreenAsymptotics.greenasymp_two
  set R' := max R 1 with hR'_def
  set E : (Fin 2 → ℤ) → ℝ := fun z =>
    (potentialKernel 2 z - (1 / (2 * π)) * Real.log (2 + zdNorm z) - potentialKappa) * (2 + zdNorm z) with hE_def
  obtain ⟨M, hM0, hM⟩ := BallGreens.exists_abs_le_ball E R'
  have hπ := Real.pi_pos
  set K : ℝ := |C| + 1 / π with hK_def
  have hK : 0 ≤ K := by positivity
  refine ⟨3 * K + M, by positivity, fun z => ?_⟩
  have hz0 : 0 ≤ zdNorm z := Real.sqrt_nonneg _
  have h2 : 0 < 2 + zdNorm z := by linarith
  rw [le_div_iff₀ h2]
  rcases lt_or_ge (zdNorm z) R' with hz | hz
  · -- the finitely many sites near the origin
    have hEz := hM z hz
    rw [hE_def, abs_mul, abs_of_pos h2] at hEz
    linarith
  · -- `|z| ≥ max R 1`: `eq:beurling-kernel-asymptotic`
    have hR : R ≤ zdNorm z := le_trans (le_max_left _ _) hz
    have h1 : 1 ≤ zdNorm z := le_trans (le_max_right _ _) hz
    have hpos : 0 < zdNorm z := by linarith
    have hasym := hCR z hR
    have e1 : (-potentialKernel 2 z) - (-(1 / (2 * π)) * Real.log (zdNorm z) - potentialKappa) =
        -(potentialKernel 2 z - (1 / (2 * π)) * Real.log (zdNorm z) - potentialKappa) := by ring
    have e2 : zdNorm z ^ (-(2 : ℝ)) = 1 / zdNorm z ^ 2 := by
      rw [Real.rpow_neg hpos.le, one_div]
      norm_cast
    rw [e1, abs_neg, e2] at hasym
    have hlog := log_two_add_sub_log_le hpos
    have hlog0 : 0 ≤ Real.log (2 + zdNorm z) - Real.log (zdNorm z) :=
      sub_nonneg.2 (Real.log_le_log hpos (by linarith))
    have e3 : potentialKernel 2 z - (1 / (2 * π)) * Real.log (2 + zdNorm z) - potentialKappa =
        (potentialKernel 2 z - (1 / (2 * π)) * Real.log (zdNorm z) - potentialKappa) -
          (1 / (2 * π)) * (Real.log (2 + zdNorm z) - Real.log (zdNorm z)) := by ring
    have htri : |potentialKernel 2 z - (1 / (2 * π)) * Real.log (2 + zdNorm z) - potentialKappa| ≤
        C * (1 / zdNorm z ^ 2) + (1 / (2 * π)) * (2 / zdNorm z) := by
      rw [e3]
      refine (abs_sub _ _).trans (add_le_add hasym ?_)
      rw [abs_of_nonneg (by positivity)]
      gcongr
    -- `C/|z|² + 1/(π|z|) ≤ K/|z|` and `(2 + |z|)/|z| ≤ 3`
    have hC : C * (1 / zdNorm z ^ 2) ≤ |C| / zdNorm z := by
      have hsq : zdNorm z ≤ zdNorm z ^ 2 := by nlinarith
      calc C * (1 / zdNorm z ^ 2) ≤ |C| * (1 / zdNorm z ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ = |C| / zdNorm z ^ 2 := by ring
        _ ≤ |C| / zdNorm z := div_le_div_of_nonneg_left (abs_nonneg C) hpos hsq
    have hsum : C * (1 / zdNorm z ^ 2) + (1 / (2 * π)) * (2 / zdNorm z) ≤ K / zdNorm z := by
      have e4 : (1 / (2 * π)) * (2 / zdNorm z) = (1 / π) / zdNorm z := by field_simp
      rw [e4, hK_def, add_div]
      linarith
    have h3 : K / zdNorm z * (2 + zdNorm z) ≤ 3 * K := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    calc |potentialKernel 2 z - (1 / (2 * π)) * Real.log (2 + zdNorm z) - potentialKappa| * (2 + zdNorm z)
        ≤ K / zdNorm z * (2 + zdNorm z) := mul_le_mul_of_nonneg_right (htri.trans hsum) h2.le
      _ ≤ 3 * K := h3
      _ ≤ 3 * K + M := by linarith

/-- Line 363: for `r > 0`, `1/(1 + r) ≤ log(1 + 1/r)` (`1 - 1/y ≤ log y` at `y = 1 + 1/r`); with line 363's
`1/(2 + |z|) ≤ 2/(1 + r)` for `r ≤ |z| + 2`, this gives `1/(2 + |z|) ≤ 2 log(1 + 1/r)`. -/
theorem inv_two_add_le_two_log {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hrx : r ≤ x + 2) :
    1 / (2 + x) ≤ 2 * Real.log (1 + 1 / r) := by
  have h1 : 1 / (2 + x) ≤ 2 * (1 / (1 + r)) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h2 : 1 / (1 + r) ≤ Real.log (1 + 1 / r) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / r by positivity)
    have e : 1 - (1 + 1 / r)⁻¹ = 1 / (1 + r) := by field_simp; ring
    linarith
  linarith

/-- Line 364: for `r > 0`, `log(r + 4) ≤ log r + 4 log(1 + 1/r)` (`1 + 4/r ≤ (1 + 1/r)⁴`, Bernoulli's inequality). -/
theorem log_add_four_le {r : ℝ} (hr : 0 < r) : Real.log (r + 4) ≤ Real.log r + 4 * Real.log (1 + 1 / r) := by
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / r by linarith [(by positivity : (0 : ℝ) < 1 / r)]) 4
  have e : r + 4 = r * (1 + ((4 : ℕ) : ℝ) * (1 / r)) := by push_cast; field_simp
  rw [e, Real.log_mul hr.ne' (by positivity)]
  have h := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at h
  push_cast at h ⊢
  linarith

/-- Lines 361-364: if `C₀ ≥ 0` and `|a(z) - (1/2π) log(2 + |z|) - κ| ≤ C₀/(2 + |z|)` for every `z ∈ ℤ²`, then both
assertions of `l.kernel-log-error` hold with `C₁ = 2C₀ + 2/π`: for `r > 0` and `z ∈ ℤ²`, if `r ≤ |z| + 2` then
`a(z) ≥ (1/2π) log r + κ - C₁ log(1 + 1/r)` (`log r ≤ log(2 + |z|)` and `1/(2 + |z|) ≤ 2/(1 + r) ≤ 2 log(1 + 1/r)`), and
if `||z| - r| ≤ 2` then `|a(z) - (1/2π) log r - κ| ≤ C₁ log(1 + 1/r)` (moreover
`log(2 + |z|) ≤ log(r + 4) ≤ log r + 4 log(1 + 1/r)`). -/
theorem kernel_log_error_of_two_add {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (h₀ : ∀ z : Fin 2 → ℤ,
    |potentialKernel 2 z - (1 / (2 * π)) * Real.log (2 + zdNorm z) - potentialKappa| ≤ C₀ / (2 + zdNorm z))
    {r : ℝ} (hr : 0 < r) (z : Fin 2 → ℤ) :
    (r ≤ zdNorm z + 2 →
      (1 / (2 * π)) * Real.log r + potentialKappa - (2 * C₀ + 2 / π) * Real.log (1 + 1 / r) ≤
        potentialKernel 2 z) ∧
    (|zdNorm z - r| ≤ 2 →
      |potentialKernel 2 z - (1 / (2 * π)) * Real.log r - potentialKappa| ≤
        (2 * C₀ + 2 / π) * Real.log (1 + 1 / r)) := by
  have hπ := Real.pi_pos
  have hz0 : 0 ≤ zdNorm z := Real.sqrt_nonneg _
  have h2 : 0 < 2 + zdNorm z := by linarith
  have hL : 0 ≤ Real.log (1 + 1 / r) := Real.log_nonneg (by linarith [(by positivity : (0 : ℝ) < 1 / r)])
  have hc : 0 < 1 / (2 * π) := by positivity
  have hD := abs_le.1 (h₀ z)
  -- `C₀/(2 + |z|) ≤ 2 C₀ log(1 + 1/r)` when `r ≤ |z| + 2`
  have hC : r ≤ zdNorm z + 2 → C₀ / (2 + zdNorm z) ≤ 2 * C₀ * Real.log (1 + 1 / r) := fun hrz => by
    have := inv_two_add_le_two_log hr hz0 hrz
    calc C₀ / (2 + zdNorm z) = C₀ * (1 / (2 + zdNorm z)) := by ring
      _ ≤ C₀ * (2 * Real.log (1 + 1 / r)) := mul_le_mul_of_nonneg_left this hC₀
      _ = 2 * C₀ * Real.log (1 + 1 / r) := by ring
  have hlow : r ≤ zdNorm z + 2 →
      (1 / (2 * π)) * Real.log r + potentialKappa - (2 * C₀ + 2 / π) * Real.log (1 + 1 / r) ≤
        potentialKernel 2 z := fun hrz => by
    have hlogr : (1 / (2 * π)) * Real.log r ≤ (1 / (2 * π)) * Real.log (2 + zdNorm z) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hr (by linarith)) hc.le
    have h2π : 0 ≤ 2 / π * Real.log (1 + 1 / r) := by positivity
    have := hC hrz
    nlinarith [hD.1]
  refine ⟨hlow, fun hzr => ?_⟩
  obtain ⟨hzr1, hzr2⟩ := abs_le.1 hzr
  have hrz : r ≤ zdNorm z + 2 := by linarith
  have hup : Real.log (2 + zdNorm z) ≤ Real.log r + 4 * Real.log (1 + 1 / r) :=
    (Real.log_le_log h2 (by linarith)).trans (log_add_four_le hr)
  have hup' : (1 / (2 * π)) * Real.log (2 + zdNorm z) ≤
      (1 / (2 * π)) * Real.log r + 2 / π * Real.log (1 + 1 / r) := by
    have := mul_le_mul_of_nonneg_left hup hc.le
    have e : (1 / (2 * π)) * (Real.log r + 4 * Real.log (1 + 1 / r)) =
        (1 / (2 * π)) * Real.log r + 2 / π * Real.log (1 + 1 / r) := by field_simp; ring
    linarith
  have := hC hrz
  have := hlow hrz
  rw [abs_le]
  constructor
  · linarith
  · linarith [hD.2]

/-- `l.kernel-log-error` (lines 341-365): there is a constant `C₁` such that for every real `r > 0` and every
`z ∈ ℤ²`: if `r ≤ |z| + 2`, then `a(z) ≥ (1/2π) log r + κ - C₁ log(1 + 1/r)`; if `||z| - r| ≤ 2`, then
`|a(z) - (1/2π) log r - κ| ≤ C₁ log(1 + 1/r)`. Here `a` is the potential kernel `potentialKernel 2`, `κ` is
`potentialKappa` and `|z|` is `zdNorm z`. The constant is `C₁ = 2C₀ + 2/π` (line 361) with `C₀` from
`exists_kernel_log_two_add`. -/
theorem kernel_log_error : ∃ C₁ : ℝ, ∀ r : ℝ, 0 < r → ∀ z : Fin 2 → ℤ,
    (r ≤ zdNorm z + 2 →
      (1 / (2 * π)) * Real.log r + potentialKappa - C₁ * Real.log (1 + 1 / r) ≤ potentialKernel 2 z) ∧
    (|zdNorm z - r| ≤ 2 →
      |potentialKernel 2 z - (1 / (2 * π)) * Real.log r - potentialKappa| ≤ C₁ * Real.log (1 + 1 / r)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_kernel_log_two_add
  exact ⟨2 * C₀ + 2 / π, fun _ hr z => kernel_log_error_of_two_add hC₀ h₀ hr z⟩

end LaplacianGrowth.ExternalDLA
