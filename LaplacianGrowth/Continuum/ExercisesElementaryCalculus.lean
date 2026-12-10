import LaplacianGrowth.Continuum.EquivalentDefs
import LaplacianGrowth.Potential.LaplacianRadial
import LaplacianGrowth.Potential.Taylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Two exercises of the chapter on continuous potential theory: a function with bounded Hessian, the form of the Green kernel

Book: `chapter-continuous-potential-theory.tex`, Exercises `x.boundedhessian` (line 2622) and `x.derivation-of-green`
(line 2633); solutions in `chapter-solutions.tex`, lines 1078-1091 and 1093-1106 (book pin `65beea4`).

* `x.boundedhessian` (solution lines 1079-1090): "Since `f` has a minimum at the origin, `∇f(0) = 0`, so by Taylor's
  formula along the segment from `0` to `x`, `f(x) = ∫₀¹ (1 - t) xᵀ (D²f)(tx) x dt ≤ |x|² ∫₀¹ (1 - t) dt = ½|x|²`."
  `taylor_integral_two` is Taylor's formula with integral remainder for a function of one variable,
  `integral_one_sub_mul` is `∫₀¹ (1 - t) c dt = c/2`, and `le_half_norm_sq_of_hessian_le` is the solution.
* `x.derivation-of-green` (solution lines 1094-1105): the chain rule `Δ[f(|x|²)] = 4 s f''(s) + 2 d f'(s)` is
  `LaplacianRadial.euclLaplacian_comp_sq` of the library, which gives `isMVHarmonicOn_comp_sq_iff`; the identity
  `d/ds (s^{d/2} f'(s)) = ½ s^{d/2-1} (2 s f''(s) + d f'(s))` is `hasDerivAt_rpow_mul_deriv`, which gives
  `radial_ode_iff`; "integrating gives a logarithm when `d = 2` and a constant multiple of `s^{-(d-2)/2}` when `d ≥ 3`,
  plus an arbitrary additive constant" is `eq_log_of_deriv_eq` and `eq_rpow_of_deriv_eq`.
-/

open Set Filter Topology MeasureTheory

namespace LaplacianGrowth.Continuum.ExercisesElementary

/-! ### `x.boundedhessian` -/

/-- Taylor's formula with integral remainder, to second order, for a function of one variable that is `C²` on an open
set containing `[0, 1]` (solution of `x.boundedhessian`, line 1080, "by Taylor's formula along the segment"):
`g(1) = g(0) + g'(0) + ∫₀¹ (1 - t) g''(t) dt`. FILL (the formula is quoted): integration by parts of
`(1 - t) g''(t)`, and the fundamental theorem of calculus for `g'`. -/
theorem taylor_integral_two {g : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hg : ContDiffOn ℝ 2 g S)
    (hseg : Icc (0 : ℝ) 1 ⊆ S) :
    g 1 = g 0 + deriv g 0 + ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv g) t := by
  have hu : uIcc (0 : ℝ) 1 ⊆ S := by
    rw [uIcc_of_le zero_le_one]
    exact hseg
  have hd1 : ∀ t ∈ S, HasDerivAt g (deriv g t) t := fun t ht =>
    ((hg.contDiffAt (hS.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hg1 : ContDiffOn ℝ 1 (deriv g) S := hg.deriv_of_isOpen hS (by norm_num)
  have hd2 : ∀ t ∈ S, HasDerivAt (deriv g) (deriv (deriv g) t) t := fun t ht =>
    ((hg1.contDiffAt (hS.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hc2 : ContinuousOn (deriv (deriv g)) S := hg1.continuousOn_deriv_of_isOpen hS le_rfl
  have hc1 : ContinuousOn (deriv g) S := hg1.continuousOn
  have hparts : ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv g) t =
      (1 - 1) * deriv g 1 - (1 - 0) * deriv g 0 - ∫ t in (0 : ℝ)..1, (-1 : ℝ) * deriv g t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (u := fun t : ℝ => 1 - t) (u' := fun _ => (-1 : ℝ)) (v := deriv g) (v' := deriv (deriv g))
      (fun t _ => (hasDerivAt_id t).const_sub 1)
      (fun t ht => hd2 t (hu ht))
      intervalIntegrable_const
      ((hc2.mono hu).intervalIntegrable)
  have hftc : ∫ t in (0 : ℝ)..1, deriv g t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd1 t (hu ht)) ((hc1.mono hu).intervalIntegrable)
  have hneg : ∫ t in (0 : ℝ)..1, (-1 : ℝ) * deriv g t = -(g 1 - g 0) := by
    rw [intervalIntegral.integral_const_mul, hftc]
    ring
  rw [hparts, hneg]
  ring

/-- `∫₀¹ (1 - t) c dt = c/2` (solution of `x.boundedhessian`, lines 1086-1088). -/
theorem integral_one_sub_mul (c : ℝ) : ∫ t in (0 : ℝ)..1, (1 - t) * c = 1 / 2 * c := by
  have hF : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c * (t - t ^ 2 / 2)) ((1 - t) * c) t := fun t => by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h := ((hasDerivAt_id t).sub (h2.div_const 2)).const_mul c
    exact h.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t) * c) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hF t) hint
  rw [h]
  show c * (1 - 1 ^ 2 / 2) - c * (0 - 0 ^ 2 / 2) = 1 / 2 * c
  ring

/-- `x.boundedhessian` (solution lines 1079-1090). Let `f ∈ C²(𝔹(0, 1))` be nonnegative with `f(0) = 0` and
`D²f(x)(v, v) ≤ |v|²` for `x ∈ 𝔹(0, 1)` and all `v`. Then `f(x) ≤ ½|x|²` in `𝔹(0, 1)`. With `g(t) = f(tx)` on the open
set `S = {t : tx ∈ 𝔹(0, 1)} ⊃ [0, 1]`: "since `f` has a minimum at the origin, `∇f(0) = 0`"
(`IsLocalMin.fderiv_eq_zero`), so `g'(0) = ∇f(0)·x = 0` (FILL: the chain rule along the segment); `g''(t) = xᵀ (D²f)(tx) x ≤ |x|²` (`Taylor.iteratedDeriv_line`); and
Taylor's formula `taylor_integral_two` gives `f(x) = ∫₀¹ (1 - t) g''(t) dt ≤ |x|² ∫₀¹ (1 - t) dt = ½|x|²`. -/
theorem le_half_norm_sq_of_hessian_le {d : ℕ} {f : EucSpace d → ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball (0 : EucSpace d) 1))
    (hnn : ∀ x ∈ Metric.ball (0 : EucSpace d) 1, 0 ≤ f x) (h0 : f 0 = 0)
    (hH : ∀ x ∈ Metric.ball (0 : EucSpace d) 1, ∀ v : EucSpace d, iteratedFDeriv ℝ 2 f x ![v, v] ≤ ‖v‖ ^ 2)
    {x : EucSpace d} (hx : x ∈ Metric.ball (0 : EucSpace d) 1) : f x ≤ 1 / 2 * ‖x‖ ^ 2 := by
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S = {t : ℝ | (0 : EucSpace d) + t • x ∈ Metric.ball (0 : EucSpace d) 1} :=
    ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun s : ℝ => f ((0 : EucSpace d) + s • x) := ⟨_, rfl⟩
  have hSmem : ∀ t : ℝ, t ∈ S → (0 : EucSpace d) + t • x ∈ Metric.ball (0 : EucSpace d) 1 := fun t ht => by
    rw [hSdef] at ht
    exact ht
  have hS : IsOpen S := by
    rw [hSdef]
    exact Metric.isOpen_ball.preimage (by fun_prop)
  have hg : ContDiffOn ℝ 2 g S := by
    rw [hgdef]
    exact hf.comp (by fun_prop : ContDiff ℝ 2 fun s : ℝ => (0 : EucSpace d) + s • x).contDiffOn
      fun t ht => hSmem t ht
  have hxn : ‖x‖ < 1 := by simpa using hx
  have hseg : Icc (0 : ℝ) 1 ⊆ S := by
    intro t ht
    rw [hSdef]
    show (0 : EucSpace d) + t • x ∈ Metric.ball (0 : EucSpace d) 1
    rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
      _ < 1 := by linarith
  have e1 : g 1 = f x := by
    rw [hgdef]
    simp
  have e0 : g 0 = 0 := by
    rw [hgdef]
    simp [h0]
  -- the minimum at the origin: `∇f(0) = 0`
  have hminf : IsLocalMin f 0 := by
    show ∀ᶠ y in 𝓝 (0 : EucSpace d), f 0 ≤ f y
    filter_upwards [Metric.ball_mem_nhds (0 : EucSpace d) one_pos] with y hy
    rw [h0]
    exact hnn y hy
  have hgrad : fderiv ℝ f 0 = 0 := hminf.fderiv_eq_zero
  -- along the segment, `g'(0) = ∇f(0)·x = 0`
  have hd0 : deriv g 0 = 0 := by
    have hfd : DifferentiableAt ℝ f ((0 : EucSpace d) + (0 : ℝ) • x) := by
      rw [zero_smul, add_zero]
      exact (hf.contDiffAt (Metric.ball_mem_nhds (0 : EucSpace d) one_pos)).differentiableAt (by norm_num)
    have hpath : HasDerivAt (fun s : ℝ => (0 : EucSpace d) + s • x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add (0 : EucSpace d)
    have h1 : HasDerivAt (f ∘ fun s : ℝ => (0 : EucSpace d) + s • x)
        (fderiv ℝ f ((0 : EucSpace d) + (0 : ℝ) • x) x) 0 := hfd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
    have h2 : deriv g 0 = fderiv ℝ f ((0 : EucSpace d) + (0 : ℝ) • x) x := by
      rw [hgdef]
      exact h1.deriv
    rw [h2, zero_smul, add_zero, hgrad]
    rfl
  -- the second derivative along the segment
  have hline : ∀ t ∈ S, deriv (deriv g) t ≤ ‖x‖ ^ 2 := by
    intro t ht
    have h2 := Taylor.iteratedDeriv_line Metric.isOpen_ball (k := 2) hf (0 : EucSpace d) x 2 le_rfl t (hSmem t ht)
    rw [← hgdef] at h2
    have e2 : iteratedDeriv 2 g = deriv (deriv g) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hv : (fun _ : Fin 2 => x) = ![x, x] := by
      funext i
      fin_cases i <;> rfl
    rw [e2, hv] at h2
    rw [h2]
    exact hH _ (hSmem t ht) x
  -- Taylor's formula
  have hT := taylor_integral_two hS hg hseg
  rw [e1, e0, hd0] at hT
  have hu : uIcc (0 : ℝ) 1 ⊆ S := by
    rw [uIcc_of_le zero_le_one]
    exact hseg
  have hc2 : ContinuousOn (deriv (deriv g)) S :=
    (hg.deriv_of_isOpen hS (m := 1) (by norm_num)).continuousOn_deriv_of_isOpen hS le_rfl
  have hci : ContinuousOn (fun t : ℝ => (1 - t) * deriv (deriv g) t) (uIcc (0 : ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn.mul (hc2.mono hu)
  have hmono : ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv g) t ≤ ∫ t in (0 : ℝ)..1, (1 - t) * ‖x‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one hci.intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (hline t (hseg ht)) (by linarith [ht.2])
  rw [integral_one_sub_mul] at hmono
  linarith

/-! ### `x.derivation-of-green` -/

/-- `x.derivation-of-green`, first part (solution lines 1094-1100): for `d ≥ 2` and `f` that is `C²` on `(0, ∞)`,
`x ↦ f(|x|²)` is harmonic in `ℝ^d ∖ {0}` if and only if `2 s f''(s) + d f'(s) = 0` for all `s > 0`. "By the chain rule
`Δ[f(|x|²)] = 4 s f''(s) + 2 d f'(s)`" is `LaplacianRadial.euclLaplacian_comp_sq`; harmonic is `C²` with `Δ = 0`
(`isMVHarmonicOn_iff_isHarmonicR`, the bridge of line 375). FILL: every `s > 0` is `|x|²` for a point `x ≠ 0`
(`x = √s 𝐞₁`). -/
theorem isMVHarmonicOn_comp_sq_iff {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    IsMVHarmonicOn ({0}ᶜ : Set (EucSpace d)) (fun x => f (‖x‖ ^ 2)) ↔
      ∀ s : ℝ, 0 < s → 2 * s * deriv (deriv f) s + d * deriv f s = 0 := by
  have hfun : (fun x : EucSpace d => f (‖x‖ ^ 2)) = fun x : EucSpace d => f (‖x - 0‖ ^ 2) := by
    funext x
    rw [sub_zero]
  rw [isMVHarmonicOn_iff_isHarmonicR (by omega) isOpen_compl_singleton, hfun]
  constructor
  · rintro ⟨-, hΔ⟩ s hs
    have i0 : Fin d := ⟨0, by omega⟩
    have hx : ‖Real.sqrt s • eucBasis d i0 - 0‖ ^ 2 = s := by
      rw [sub_zero, norm_smul, Continuum.GaussHeat.norm_eucBasis', mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le]
    have hne : Real.sqrt s • eucBasis d i0 ∈ ({0}ᶜ : Set (EucSpace d)) := by
      intro h0
      have h0' : Real.sqrt s • eucBasis d i0 = 0 := h0
      have hx' := hx
      rw [h0', sub_zero, norm_zero] at hx'
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      linarith
    have h := hΔ _ hne
    rw [LaplacianRadial.euclLaplacian_comp_sq isOpen_Ioi hf 0 (Real.sqrt s • eucBasis d i0)
      (by rw [hx]; exact hs), hx] at h
    linear_combination (1 / 2 : ℝ) * h
  · intro hode
    exact LaplacianRadial.isHarmonicR_comp_sq_off hf hode 0 fun h => h (mem_singleton 0)

/-- The first and second derivatives of a function that is `C²` on `(0, ∞)`, at a point `s > 0`. -/
theorem hasDerivAt_of_contDiffOn_Ioi {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt f (deriv f s) s ∧ HasDerivAt (deriv f) (deriv (deriv f) s) s := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ⟨((hf.contDiffAt (isOpen_Ioi.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt,
    ((hf1.contDiffAt (isOpen_Ioi.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt⟩

/-- A function on `(0, ∞)` with derivative `0` is constant (used to integrate the radial equation, solution lines
1101-1105). -/
theorem eq_of_hasDerivAt_zero_Ioi {φ : ℝ → ℝ} (h : ∀ s : ℝ, 0 < s → HasDerivAt φ 0 s) {s : ℝ} (hs : 0 < s) :
    φ s = φ 1 :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt) (fun t ht => (h t ht).deriv)
    (mem_Ioi.2 hs) (mem_Ioi.2 one_pos)

/-- The identity of the solution (lines 1101-1102): `d/ds (s^{d/2} f'(s)) = ½ s^{d/2-1} (2 s f''(s) + d f'(s))`, for
`s > 0`. -/
theorem hasDerivAt_rpow_mul_deriv (d : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ ((d : ℝ) / 2) * deriv f t)
      (1 / 2 * s ^ ((d : ℝ) / 2 - 1) * (2 * s * deriv (deriv f) s + d * deriv f s)) s := by
  have h := (Real.hasDerivAt_rpow_const (p := (d : ℝ) / 2) (Or.inl hs.ne')).mul (hasDerivAt_of_contDiffOn_Ioi hf hs).2
  refine h.congr_deriv ?_
  have hp : s ^ ((d : ℝ) / 2) = s ^ ((d : ℝ) / 2 - 1) * s := by
    rw [Real.rpow_sub_one hs.ne']
    exact (div_mul_cancel₀ _ hs.ne').symm
  rw [hp]
  ring

/-- `x.derivation-of-green`, second part (solution lines 1101-1103, "the solutions are `f'(s) = c s^{-d/2}`"): for `f`
that is `C²` on `(0, ∞)`, `2 s f''(s) + d f'(s) = 0` for all `s > 0` if and only if `f'(s) = c s^{-d/2}` on `(0, ∞)` for
a constant `c`. Both directions through the identity of lines 1101-1102 (`hasDerivAt_rpow_mul_deriv`),
`(s^{d/2} f')' = ½ s^{d/2-1} (2 s f'' + d f')`. `→`: `s^{d/2} f'(s)` has derivative `0`, so it is constant (FILL: zero
derivative on `(0, ∞)` gives a constant). `←`: `s^{d/2} f'(s) = c` is constant, so its derivative
`½ s^{d/2-1} (2 s f''(s) + d f'(s))` is `0`, and `s^{d/2-1} ≠ 0`. -/
theorem radial_ode_iff (d : ℕ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    (∀ s : ℝ, 0 < s → 2 * s * deriv (deriv f) s + d * deriv f s = 0) ↔
      ∃ c : ℝ, ∀ s : ℝ, 0 < s → deriv f s = c * s ^ (-(d : ℝ) / 2) := by
  constructor
  · intro hode
    refine ⟨(1 : ℝ) ^ ((d : ℝ) / 2) * deriv f 1, fun s hs => ?_⟩
    have hconst := eq_of_hasDerivAt_zero_Ioi (φ := fun t : ℝ => t ^ ((d : ℝ) / 2) * deriv f t)
      (fun t ht => by
        have h := hasDerivAt_rpow_mul_deriv d hf ht
        rw [hode t ht, mul_zero] at h
        exact h) hs
    have hconst' : s ^ ((d : ℝ) / 2) * deriv f s = (1 : ℝ) ^ ((d : ℝ) / 2) * deriv f 1 := hconst
    have hpos : 0 < s ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hs _
    rw [neg_div, Real.rpow_neg hs.le, eq_mul_inv_iff_mul_eq₀ hpos.ne']
    exact (mul_comm _ _).trans hconst'
  · rintro ⟨c, hc⟩ s hs
    -- `s^{d/2} f'(s) = c` near `s`, so its derivative at `s` is `0`
    have heq : (fun t : ℝ => t ^ ((d : ℝ) / 2) * deriv f t) =ᶠ[𝓝 s] fun _ => c :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun t ht => by
        have hp : t ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        show t ^ ((d : ℝ) / 2) * deriv f t = c
        rw [hc t ht, neg_div, Real.rpow_neg ht.le, mul_left_comm, mul_inv_cancel₀ hp, mul_one]
    have h0 : HasDerivAt (fun t : ℝ => t ^ ((d : ℝ) / 2) * deriv f t) 0 s :=
      (hasDerivAt_const s c).congr_of_eventuallyEq heq
    -- the identity of lines 1101-1102, and `s^{d/2-1} ≠ 0`
    have huniq := (hasDerivAt_rpow_mul_deriv d hf hs).unique h0
    have hpos : 0 < s ^ ((d : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hs _
    rcases mul_eq_zero.1 huniq with h | h
    · exact absurd h (mul_ne_zero (by norm_num) hpos.ne')
    · exact h

/-- `x.derivation-of-green`, third part for `d = 2` (solution lines 1103-1105, "integrating gives a logarithm when
`d = 2` ... plus an arbitrary additive constant"): if `f'(s) = c s^{-1}` on `(0, ∞)`, then `f(s) = c log s + c₂`
there, with `c₂ = f(1)`. -/
theorem eq_log_of_deriv_eq {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) {c : ℝ}
    (hc : ∀ s : ℝ, 0 < s → deriv f s = c * s⁻¹) {s : ℝ} (hs : 0 < s) : f s = c * Real.log s + f 1 := by
  have hconst := eq_of_hasDerivAt_zero_Ioi (φ := fun t : ℝ => f t - c * Real.log t)
    (fun t ht => by
      have h := (hasDerivAt_of_contDiffOn_Ioi hf ht).1.sub ((Real.hasDerivAt_log ht.ne').const_mul c)
      exact h.congr_deriv (sub_eq_zero.2 (hc t ht))) hs
  have hconst' : f s - c * Real.log s = f 1 - c * Real.log 1 := hconst
  rw [Real.log_one, mul_zero, sub_zero] at hconst'
  linarith

/-- `x.derivation-of-green`, third part for `d ≠ 2` (solution lines 1103-1105, "a constant multiple of `s^{-(d-2)/2}`
when `d ≥ 3`, plus an arbitrary additive constant"): if `f'(s) = c s^{-d/2}` on `(0, ∞)` and `d ≠ 2`, then
`f(s) = c₃ / s^{(d-2)/2} + c₄` there, with `c₃ = -2c/(d - 2)`. -/
theorem eq_rpow_of_deriv_eq {d : ℕ} (hd : (d : ℝ) ≠ 2) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) {c : ℝ}
    (hc : ∀ s : ℝ, 0 < s → deriv f s = c * s ^ (-(d : ℝ) / 2)) :
    ∃ c₃ c₄ : ℝ, ∀ s : ℝ, 0 < s → f s = c₃ / s ^ (((d : ℝ) - 2) / 2) + c₄ := by
  have hb : ((d : ℝ) - 2) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hd) two_ne_zero
  refine ⟨-c / (((d : ℝ) - 2) / 2),
    f 1 - -c / (((d : ℝ) - 2) / 2) * (1 : ℝ) ^ (-(((d : ℝ) - 2) / 2)), fun s hs => ?_⟩
  have hconst := eq_of_hasDerivAt_zero_Ioi
    (φ := fun t : ℝ => f t - -c / (((d : ℝ) - 2) / 2) * t ^ (-(((d : ℝ) - 2) / 2)))
    (fun t ht => by
      have h := (hasDerivAt_of_contDiffOn_Ioi hf ht).1.sub
        ((Real.hasDerivAt_rpow_const (p := -(((d : ℝ) - 2) / 2)) (Or.inl ht.ne')).const_mul
          (-c / (((d : ℝ) - 2) / 2)))
      refine h.congr_deriv ?_
      have he : -(((d : ℝ) - 2) / 2) - 1 = -(d : ℝ) / 2 := by ring
      have hk : -c / (((d : ℝ) - 2) / 2) * (((d : ℝ) - 2) / 2) = -c := div_mul_cancel₀ _ hb
      rw [hc t ht, he]
      linear_combination (t ^ (-(d : ℝ) / 2)) * hk) hs
  have hconst' : f s - -c / (((d : ℝ) - 2) / 2) * s ^ (-(((d : ℝ) - 2) / 2)) =
      f 1 - -c / (((d : ℝ) - 2) / 2) * (1 : ℝ) ^ (-(((d : ℝ) - 2) / 2)) := hconst
  rw [Real.rpow_neg hs.le] at hconst'
  rw [div_eq_mul_inv (-c / (((d : ℝ) - 2) / 2)) (s ^ (((d : ℝ) - 2) / 2))]
  linarith


/-- `x.derivation-of-green` (65beea4 line 2633; solution lines 1093-1106), the statement of
`Book/Statements/ContinuousPotentialExercisesElementary.lean`: for `f ∈ C²(0, ∞)` and `d ≥ 2`, `f(|x|²)` is harmonic off
the origin if and only if `2s f''(s) + d f'(s) = 0` (`isMVHarmonicOn_comp_sq_iff`), if and only if `f'(s) = c s^{-d/2}`
(`radial_ode_iff`); integrating, `f = c₁ log s + c₂` for `d = 2` (`eq_log_of_deriv_eq`) and `f = c₃ s^{-(d-2)/2} + c₄`
for `d ≥ 3` (`eq_rpow_of_deriv_eq`). -/
theorem derivation_of_green :
    ∀ d : ℕ, 2 ≤ d → ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Set.Ioi 0) →
      (IsMVHarmonicOn ({0}ᶜ : Set (EucSpace d)) (fun x => f (‖x‖ ^ 2)) ↔
        ∀ s : ℝ, 0 < s → 2 * s * deriv (deriv f) s + d * deriv f s = 0) ∧
      ((∀ s : ℝ, 0 < s → 2 * s * deriv (deriv f) s + d * deriv f s = 0) ↔
        ∃ c : ℝ, ∀ s : ℝ, 0 < s → deriv f s = c * s ^ (-(d : ℝ) / 2)) ∧
      ((∀ s : ℝ, 0 < s → 2 * s * deriv (deriv f) s + d * deriv f s = 0) →
        (d = 2 → ∃ c₁ c₂ : ℝ, ∀ s : ℝ, 0 < s → f s = c₁ * Real.log s + c₂) ∧
        (3 ≤ d → ∃ c₃ c₄ : ℝ, ∀ s : ℝ, 0 < s → f s = c₃ / s ^ (((d : ℝ) - 2) / 2) + c₄)) := by
  intro d hd f hf
  refine ⟨isMVHarmonicOn_comp_sq_iff hd hf, radial_ode_iff d hf, fun hode => ⟨fun hd2 => ?_, fun hd3 => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (radial_ode_iff d hf).1 hode
    refine ⟨c, f 1, fun s hs => eq_log_of_deriv_eq hf (fun t ht => ?_) hs⟩
    have hexp : (-(d : ℝ) / 2) = -1 := by
      rw [hd2]
      norm_num
    rw [hc t ht, hexp, Real.rpow_neg_one]
  · obtain ⟨c, hc⟩ := (radial_ode_iff d hf).1 hode
    refine eq_rpow_of_deriv_eq (fun h => ?_) hf hc
    have h2 : d = 2 := by exact_mod_cast h
    omega

end LaplacianGrowth.Continuum.ExercisesElementary
