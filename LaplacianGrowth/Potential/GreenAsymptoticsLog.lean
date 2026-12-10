import LaplacianGrowth.Potential.GreenAsymptoticsGamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# `t.greenasymp`, stage D2 (first part): `eq:log-partial-integral`

`chapter-discrete-potential-theory.tex` (pin `65beea4`), lines 2246-2253: for `n ∈ ℝ` and `m > 0`
`log √(n²+m²) = ∫_0^∞ (e^{-t} - e^{-mt} cos(nt))/t dt`.

The book's verification: differentiate the integral with respect to `m` and `n`; its derivatives are `m/(m²+n²)` and `n/(m²+n²)`
(differentiation under the integral sign, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, and the Laplace transforms of `cos` and `sin`,
`integral_exp_mul_complex_Ioi`), and its value at `(n, m) = (0, 1)` is zero. The function `log √(n²+m²)` has the same partial derivatives, so the
difference is constant along the `m`-lines and then along the `n`-line `m = 1`, and vanishes at `(0, 1)`.
-/

namespace LaplacianGrowth.GreenAsymptotics

open MeasureTheory Set Filter Topology
open LaplacianGrowth GreenIntegral

/-- The integrand `(e^{-t} - e^{-mt} cos(nt))/t` of `eq:log-partial-integral`. -/
noncomputable def logF (n m t : ℝ) : ℝ := (Real.exp (-t) - Real.exp (-m * t) * Real.cos (n * t)) / t

/-- The integral `∫_0^∞ (e^{-t} - e^{-mt} cos(nt))/t dt` of `eq:log-partial-integral`. -/
noncomputable def logInt (n m : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), logF n m t

theorem measurable_logF (n m : ℝ) : Measurable (logF n m) := by
  unfold logF
  fun_prop

theorem abs_exp_sub_exp_le {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : |Real.exp a - Real.exp b| ≤ |a - b| := by
  have h1 := exp_sub_exp_le a b
  have h2 := exp_sub_exp_le b a
  have ha1 : Real.exp a ≤ 1 := Real.exp_le_one_iff.2 ha
  have hb1 : Real.exp b ≤ 1 := Real.exp_le_one_iff.2 hb
  have hapos := Real.exp_pos a
  have hbpos := Real.exp_pos b
  rcases le_total a b with h | h
  · have h3 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    nlinarith
  · have h3 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.2 h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    nlinarith

/-- `|logF| ≤ |m - 1| + |n|` for `t > 0`, `m ≥ 0`. -/
theorem abs_logF_le (n m t : ℝ) (hm : 0 ≤ m) (ht : 0 < t) : |logF n m t| ≤ |m - 1| + |n| := by
  unfold logF
  have h1 : |Real.exp (-t) - Real.exp (-m * t)| ≤ |m - 1| * t := by
    have := abs_exp_sub_exp_le (a := -t) (b := -m * t) (by linarith) (by nlinarith)
    calc _ ≤ |-t - -m * t| := this
      _ = |m - 1| * t := by rw [show -t - -m * t = (m - 1) * t by ring, abs_mul, abs_of_pos ht]
  have h2 : 1 - Real.cos (n * t) ≤ |n| * t := by
    have := one_sub_cos_le_abs (n * t)
    rwa [abs_mul, abs_of_pos ht] at this
  have h2' : 0 ≤ 1 - Real.cos (n * t) := sub_nonneg.2 (Real.cos_le_one _)
  have h3 : Real.exp (-t) - Real.exp (-m * t) * Real.cos (n * t) =
      (Real.exp (-t) - Real.exp (-m * t)) + Real.exp (-m * t) * (1 - Real.cos (n * t)) := by ring
  have h4 : Real.exp (-m * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h5 : 0 ≤ Real.exp (-m * t) * (1 - Real.cos (n * t)) := mul_nonneg (Real.exp_pos _).le h2'
  have h6 : Real.exp (-m * t) * (1 - Real.cos (n * t)) ≤ |n| * t := by nlinarith
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, h3]
  calc |(Real.exp (-t) - Real.exp (-m * t)) + Real.exp (-m * t) * (1 - Real.cos (n * t))|
      ≤ |Real.exp (-t) - Real.exp (-m * t)| + |Real.exp (-m * t) * (1 - Real.cos (n * t))| := abs_add_le _ _
    _ ≤ |m - 1| * t + |n| * t := by rw [abs_of_nonneg h5]; exact add_le_add h1 h6
    _ = (|m - 1| + |n|) * t := by ring

/-- `|logF| ≤ e^{-t} + e^{-mt}` for `t ≥ 1`. -/
theorem abs_logF_le_large (n m t : ℝ) (ht : 1 ≤ t) : |logF n m t| ≤ Real.exp (-t) + Real.exp (-m * t) := by
  unfold logF
  have ht0 : 0 < t := by linarith
  have h1 : |Real.exp (-t) - Real.exp (-m * t) * Real.cos (n * t)| ≤ Real.exp (-t) + Real.exp (-m * t) := by
    calc _ ≤ |Real.exp (-t)| + |Real.exp (-m * t) * Real.cos (n * t)| := abs_sub _ _
      _ ≤ Real.exp (-t) + Real.exp (-m * t) := by
        rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
        have := Real.abs_cos_le_one (n * t)
        nlinarith [Real.exp_pos (-m * t)]
  rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
  have h2 : 0 ≤ Real.exp (-t) + Real.exp (-m * t) := by positivity
  nlinarith

theorem integrableOn_logF (n m : ℝ) (hm : 0 < m) : IntegrableOn (logF n m) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.of_bound (by simp) (measurable_logF n m).aestronglyMeasurable (|m - 1| + |n|) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact abs_logF_le n m t hm.le ht.1
  · refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1).add
      (integrableOn_exp_mul_Ioi (a := -m) (by linarith) 1)) (measurable_logF n m).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    have := abs_logF_le_large n m t (le_of_lt ht)
    simpa using this

/-! ### The Laplace transforms of `cos` and `sin` -/

theorem laplace_exp (m n : ℝ) (hm : 0 < m) :
    ∫ t in Ioi (0 : ℝ), Complex.exp ((((-m : ℝ) : ℂ) + (n : ℂ) * Complex.I) * (t : ℂ)) =
      ((m : ℂ) + (n : ℂ) * Complex.I) / ((m ^ 2 + n ^ 2 : ℝ) : ℂ) := by
  have ha : ((((-m : ℝ) : ℂ) + (n : ℂ) * Complex.I)).re < 0 := by simp [hm]
  rw [integral_exp_mul_complex_Ioi ha 0]
  have hne : ((((-m : ℝ) : ℂ) + (n : ℂ) * Complex.I)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h2 : ((m ^ 2 + n ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : 0 < m ^ 2 + n ^ 2 := by positivity
    exact_mod_cast this.ne'
  field_simp
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

theorem integral_exp_cos (m n : ℝ) (hm : 0 < m) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-m * t) * Real.cos (n * t) = m / (m ^ 2 + n ^ 2) := by
  have ha : ((((-m : ℝ) : ℂ) + (n : ℂ) * Complex.I)).re < 0 := by simp [hm]
  have hint := integrableOn_exp_mul_complex_Ioi ha 0
  have hre := integral_re hint
  rw [laplace_exp m n hm] at hre
  have e1 : ∀ t : ℝ, RCLike.re (Complex.exp ((((-m : ℝ) : ℂ) + (n : ℂ) * Complex.I) * (t : ℂ))) =
      Real.exp (-m * t) * Real.cos (n * t) := by
    intro t
    rw [RCLike.re_to_complex, Complex.exp_re]
    simp
  simp only [e1] at hre
  rw [hre, RCLike.re_to_complex]
  have h2 : 0 < m ^ 2 + n ^ 2 := by positivity
  rw [Complex.div_ofReal_re]
  simp

theorem integral_exp_sin (m n : ℝ) (hm : 0 < m) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-m * t) * Real.sin (n * t) = n / (m ^ 2 + n ^ 2) := by
  have ha : ((((-m : ℝ) : ℂ) + (n : ℂ) * Complex.I)).re < 0 := by simp [hm]
  have hint := integrableOn_exp_mul_complex_Ioi ha 0
  have him := integral_im hint
  rw [laplace_exp m n hm] at him
  have e1 : ∀ t : ℝ, RCLike.im (Complex.exp ((((-m : ℝ) : ℂ) + (n : ℂ) * Complex.I) * (t : ℂ))) =
      Real.exp (-m * t) * Real.sin (n * t) := by
    intro t
    rw [RCLike.im_to_complex, Complex.exp_im]
    simp
  simp only [e1] at him
  rw [him, RCLike.im_to_complex]
  have h2 : 0 < m ^ 2 + n ^ 2 := by positivity
  rw [Complex.div_ofReal_im]
  simp

/-! ### Differentiation under the integral sign -/

/-- `∂_m ∫_0^∞ (e^{-t} - e^{-mt} cos(nt))/t dt = m/(m²+n²)` (book 2251-2252). -/
theorem hasDerivAt_logInt_m (n m₀ : ℝ) (hm₀ : 0 < m₀) :
    HasDerivAt (fun m => logInt n m) (m₀ / (m₀ ^ 2 + n ^ 2)) m₀ := by
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ m ∈ Metric.ball m₀ (m₀ / 2),
      ‖Real.exp (-m * t) * Real.cos (n * t)‖ ≤ Real.exp (-(m₀ / 2) * t) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht m hm => ?_)
    have ht0 : 0 < t := ht
    have hm' : m₀ / 2 < m := by
      have := (Metric.mem_ball.1 hm)
      rw [Real.dist_eq] at this
      have := (abs_lt.1 this).1
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := Real.abs_cos_le_one (n * t)
    have h2 : Real.exp (-m * t) ≤ Real.exp (-(m₀ / 2) * t) := Real.exp_le_exp.2 (by nlinarith)
    nlinarith [Real.exp_pos (-m * t)]
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ m ∈ Metric.ball m₀ (m₀ / 2),
      HasDerivAt (fun m => logF n m t) (Real.exp (-m * t) * Real.cos (n * t)) m := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht m _ => ?_)
    have ht0 : 0 < t := ht
    have h1 : HasDerivAt (fun m : ℝ => -m * t) (-t) m := by
      simpa using ((hasDerivAt_id m).neg.mul_const t)
    have h2 := (h1.exp).mul_const (Real.cos (n * t))
    have h3 := ((hasDerivAt_const m (Real.exp (-t))).sub h2).div_const t
    have h4 : HasDerivAt (fun m : ℝ => logF n m t)
        ((0 - Real.exp (-m * t) * (-t) * Real.cos (n * t)) / t) m := h3
    have h5 : (0 - Real.exp (-m * t) * (-t) * Real.cos (n * t)) / t =
        Real.exp (-m * t) * Real.cos (n * t) := by
      field_simp
      ring
    rw [h5] at h4
    exact h4
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun m t => logF n m t) (F' := fun m t => Real.exp (-m * t) * Real.cos (n * t))
    (x₀ := m₀) (s := Metric.ball m₀ (m₀ / 2)) (bound := fun t => Real.exp (-(m₀ / 2) * t))
    (Metric.ball_mem_nhds _ (by linarith))
    (Eventually.of_forall fun m => (measurable_logF n m).aestronglyMeasurable)
    (integrableOn_logF n m₀ hm₀)
    (Continuous.aestronglyMeasurable (by fun_prop))
    hbound (integrableOn_exp_mul_Ioi (a := -(m₀ / 2)) (by linarith) 0) hdiff
  have h := key.2
  rw [integral_exp_cos m₀ n hm₀] at h
  exact h

/-- `∂_n ∫_0^∞ (e^{-t} - e^{-mt} cos(nt))/t dt = n/(m²+n²)` (book 2251-2252). -/
theorem hasDerivAt_logInt_n (n₀ m : ℝ) (hm : 0 < m) :
    HasDerivAt (fun n => logInt n m) (n₀ / (m ^ 2 + n₀ ^ 2)) n₀ := by
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ n ∈ (Set.univ : Set ℝ),
      ‖Real.exp (-m * t) * Real.sin (n * t)‖ ≤ Real.exp (-m * t) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht n _ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := Real.abs_sin_le_one (n * t)
    nlinarith [Real.exp_pos (-m * t)]
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ n ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun n => logF n m t) (Real.exp (-m * t) * Real.sin (n * t)) n := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht n _ => ?_)
    have ht0 : 0 < t := ht
    have h1 : HasDerivAt (fun n : ℝ => n * t) t n := by
      simpa using ((hasDerivAt_id n).mul_const t)
    have h2 := (h1.cos).const_mul (Real.exp (-m * t))
    have h3 := ((hasDerivAt_const n (Real.exp (-t))).sub h2).div_const t
    have h4 : HasDerivAt (fun n : ℝ => logF n m t)
        ((0 - Real.exp (-m * t) * (-Real.sin (n * t) * t)) / t) n := h3
    have h5 : (0 - Real.exp (-m * t) * (-Real.sin (n * t) * t)) / t =
        Real.exp (-m * t) * Real.sin (n * t) := by
      field_simp
      ring
    rw [h5] at h4
    exact h4
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n t => logF n m t) (F' := fun n t => Real.exp (-m * t) * Real.sin (n * t))
    (x₀ := n₀) (s := Set.univ) (bound := fun t => Real.exp (-m * t))
    Filter.univ_mem (Eventually.of_forall fun n => (measurable_logF n m).aestronglyMeasurable)
    (integrableOn_logF n₀ m hm)
    (Continuous.aestronglyMeasurable (by fun_prop))
    hbound (integrableOn_exp_mul_Ioi (a := -m) (by linarith) 0) hdiff
  have h := key.2
  rw [integral_exp_sin m n₀ hm] at h
  exact h

/-- **`eq:log-partial-integral`** (book 2246-2253): for `n ∈ ℝ` and `m > 0`,
`log √(n²+m²) = ∫_0^∞ (e^{-t} - e^{-mt} cos(nt))/t dt`. -/
theorem log_partial_integral (n m : ℝ) (hm : 0 < m) :
    Real.log (Real.sqrt (n ^ 2 + m ^ 2)) = logInt n m := by
  have hlog : ∀ n m : ℝ, 0 < m →
      HasDerivAt (fun m : ℝ => Real.log (n ^ 2 + m ^ 2) / 2) (m / (m ^ 2 + n ^ 2)) m := by
    intro n m hm
    have h1 : HasDerivAt (fun m : ℝ => n ^ 2 + m ^ 2) (2 * m) m := by
      simpa using (hasDerivAt_pow 2 m).const_add (n ^ 2)
    have hne : n ^ 2 + m ^ 2 ≠ 0 := by positivity
    have h2 := (h1.log hne).div_const 2
    refine h2.congr_deriv ?_
    show 2 * m / (n ^ 2 + m ^ 2) / 2 = m / (m ^ 2 + n ^ 2)
    rw [show n ^ 2 + m ^ 2 = m ^ 2 + n ^ 2 by ring]
    ring
  have hlogn : ∀ n m : ℝ, 0 < m →
      HasDerivAt (fun n : ℝ => Real.log (n ^ 2 + m ^ 2) / 2) (n / (m ^ 2 + n ^ 2)) n := by
    intro n m hm
    have h1 : HasDerivAt (fun n : ℝ => n ^ 2 + m ^ 2) (2 * n) n := by
      simpa using (hasDerivAt_pow 2 n).add_const (m ^ 2)
    have hne : n ^ 2 + m ^ 2 ≠ 0 := by positivity
    have h2 := (h1.log hne).div_const 2
    refine h2.congr_deriv ?_
    show 2 * n / (n ^ 2 + m ^ 2) / 2 = n / (m ^ 2 + n ^ 2)
    rw [show n ^ 2 + m ^ 2 = m ^ 2 + n ^ 2 by ring]
    ring
  have hm_line : ∀ n a b : ℝ, 0 < a → 0 < b →
      logInt n a - Real.log (n ^ 2 + a ^ 2) / 2 = logInt n b - Real.log (n ^ 2 + b ^ 2) / 2 := by
    intro n a b ha hb
    refine IsOpen.is_const_of_deriv_eq_zero
      (f := fun m => logInt n m - Real.log (n ^ 2 + m ^ 2) / 2) isOpen_Ioi isPreconnected_Ioi ?_ ?_ ha hb
    · intro m hm
      exact ((hasDerivAt_logInt_m n m hm).sub (hlog n m hm)).differentiableAt.differentiableWithinAt
    · intro m hm
      have hd : HasDerivAt (fun m => logInt n m - Real.log (n ^ 2 + m ^ 2) / 2)
          (m / (m ^ 2 + n ^ 2) - m / (m ^ 2 + n ^ 2)) m := (hasDerivAt_logInt_m n m hm).sub (hlog n m hm)
      rw [Pi.zero_apply, hd.deriv, sub_self]
  have hn_line : ∀ a b : ℝ,
      logInt a 1 - Real.log (a ^ 2 + 1 ^ 2) / 2 = logInt b 1 - Real.log (b ^ 2 + 1 ^ 2) / 2 := by
    intro a b
    refine is_const_of_deriv_eq_zero
      (f := fun n => logInt n 1 - Real.log (n ^ 2 + 1 ^ 2) / 2) ?_ ?_ a b
    · intro n
      exact ((hasDerivAt_logInt_n n 1 one_pos).sub (hlogn n 1 one_pos)).differentiableAt
    · intro n
      have hd : HasDerivAt (fun n => logInt n 1 - Real.log (n ^ 2 + 1 ^ 2) / 2)
          (n / (1 ^ 2 + n ^ 2) - n / (1 ^ 2 + n ^ 2)) n := (hasDerivAt_logInt_n n 1 one_pos).sub (hlogn n 1 one_pos)
      rw [hd.deriv, sub_self]
  have h0 : logInt 0 1 = 0 := by simp [logInt, logF]
  have e3 : Real.log ((0 : ℝ) ^ 2 + 1 ^ 2) = 0 := by norm_num
  have e1 := hn_line n 0
  have e2 := hm_line n m 1 hm one_pos
  have e4 : logInt n m - Real.log (n ^ 2 + m ^ 2) / 2 = 0 := by
    rw [e2, e1, h0, e3]
    ring
  rw [Real.log_sqrt (by positivity)]
  linarith

end LaplacianGrowth.GreenAsymptotics
