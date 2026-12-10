import LaplacianGrowth.Potential.GreenAsymptoticsGamma
import LaplacianGrowth.Potential.GreenAsymptoticsLog
import LaplacianGrowth.Potential.GreenAsymptoticsSymmetry
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# `t.greenasymp`, stage D2: the planar case

`chapter-discrete-potential-theory.tex` (pin `65beea4`), lines 2337-2373: for `d = 2` subtract `eq:log-partial-integral` (`log_partial_integral`) from `2π` times
`eq:potential-partial-integral` (`GreenIntegral.potential_integral`). The part independent of `(n, m)` is the finite constant
`2πb = ∫_0^π (1/sinh γ(t) - e^{-t}/t) dt - ∫_π^∞ e^{-t}/t dt` (`twoPiB`), the remaining part is
`∫_0^π cos(nt)(e^{-mt}/t - e^{-mγ(t)}/sinh γ(t)) dt + ∫_π^∞ e^{-mt} cos(nt)/t dt = O(m^{-2})` by `eq:green-integrand-error` (`remPart`), and
`b = κ` by `l.diagonal-potential` and `H_n - log n → γ_E`. The result is `greenasymp_two`, the case `d = 2` of the frozen `Statement.t_greenasymp`.
-/

namespace LaplacianGrowth.GreenAsymptotics

open MeasureTheory Set Filter Topology
open LaplacianGrowth GreenIntegral

/-! ### Gamma integrals -/

/-- `∫_0^∞ t^k e^{-ρ t} dt = k!/ρ^{k+1}` (from the Gamma integral `Real.integral_rpow_mul_exp_neg_mul_Ioi`). -/
theorem integral_pow_mul_exp (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-ρ * t) = (k.factorial : ℝ) / ρ ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := ρ) (by positivity) hρ
  have e1 : ∀ t : ℝ, t ^ (((k : ℝ) + 1) - 1) * Real.exp (-(ρ * t)) = t ^ k * Real.exp (-ρ * t) := by
    intro t
    rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  simp_rw [e1] at h
  rw [h, Real.Gamma_nat_eq_factorial]
  have e2 : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e2, Real.rpow_natCast, one_div, inv_pow]
  ring

theorem integrableOn_pow_mul_exp (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-ρ * t)) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [integral_pow_mul_exp k ρ hρ]; positivity)

/-! ### The function `γ` of the planar case: `cosh γ(t) = 2 - cos t` -/

/-- `γ(t) = 2 arsinh |sin(t/2)|`, the nonnegative solution of `cosh γ(t) = 2 - cos t` (book 2191). -/
noncomputable def gam2 (t : ℝ) : ℝ := 2 * Real.arsinh |Real.sin (t / 2)|

theorem gam2_spec (t : ℝ) : 0 ≤ gam2 t ∧ Real.cosh (gam2 t) = 2 - Real.cos t := by
  refine ⟨mul_nonneg zero_le_two (Real.arsinh_nonneg_iff.2 (abs_nonneg _)), ?_⟩
  unfold gam2
  rw [Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh, sq_abs]
  have h : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have e : Real.cos t = Real.cos (2 * (t / 2)) := by congr 1; ring
    rw [e, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (t / 2)
    nlinarith
  rw [h]
  ring

theorem continuous_gam2 : Continuous gam2 := by
  unfold gam2
  exact continuous_const.mul (Real.continuous_arsinh.comp (continuous_abs.comp
    (Real.continuous_sin.comp (continuous_id.div_const 2))))

theorem lam_one (t : ℝ) : lam (fun _ : Fin 1 => t) = 1 - Real.cos t := by simp [lam]

theorem tn_one (t : ℝ) (ht : 0 ≤ t) : tn (fun _ : Fin 1 => t) = t := by
  simp [tn, Real.sqrt_sq ht]

/-- The estimates of stage G for the planar `γ` (`e = 1`, `θ = t ∈ (0, π]`). -/
theorem planar_estimates : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t m : ℝ, 0 < t → t ≤ Real.pi → 0 ≤ m →
    |1 / Real.sinh (gam2 t) - 1 / t| ≤ C * t ∧
      |Real.exp (-m * gam2 t) / Real.sinh (gam2 t) - Real.exp (-m * t) / t| ≤
        C * Real.exp (-c * m * t) * (t + m * t ^ 2) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := gamma_estimates 1
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := integrand_error 1
  refine ⟨c₂, C₁ + C₂, hc₂, by positivity, fun t m ht htπ hm => ?_⟩
  have hθ : ∀ j : Fin 1, |(fun _ : Fin 1 => t) j| ≤ Real.pi := fun j => by
    simp only [abs_of_pos ht]; exact htπ
  have hne : (fun _ : Fin 1 => t) ≠ 0 := fun h => ht.ne' (congrFun h 0)
  have hγ : Real.cosh (gam2 t) = 1 + lam (fun _ : Fin 1 => t) := by
    rw [(gam2_spec t).2, lam_one]; ring
  have htn := tn_one t ht.le
  refine ⟨?_, ?_⟩
  · have := (h₁ _ (gam2 t) hθ (gam2_spec t).1 hγ).2.2.2 hne
    rw [htn] at this
    refine this.trans ?_
    nlinarith
  · have := h₂ _ (gam2 t) m hθ (gam2_spec t).1 hγ hm hne
    rw [htn] at this
    refine this.trans ?_
    have h0 : 0 ≤ Real.exp (-c₂ * m * t) * (t + m * t ^ 2) := by positivity
    nlinarith

/-! ### The decomposition of `2π a(n, m) - log √(n² + m²)` (book 2337-2356) -/

/-- `g₁(t) = 1/sinh γ(t) - e^{-t}/t` (book 2342). -/
noncomputable def g1 (t : ℝ) : ℝ := 1 / Real.sinh (gam2 t) - Real.exp (-t) / t

/-- `g₂(t) = cos(nt)(e^{-mt}/t - e^{-mγ(t)}/sinh γ(t))` (book 2349-2350). -/
noncomputable def g2 (n m t : ℝ) : ℝ :=
  Real.cos (n * t) * (Real.exp (-m * t) / t - Real.exp (-m * gam2 t) / Real.sinh (gam2 t))

/-- The constant `2πb = ∫_0^π (1/sinh γ(t) - e^{-t}/t) dt - ∫_π^∞ e^{-t}/t dt` (book 2341-2344). -/
noncomputable def twoPiB : ℝ := (∫ t in Ioc 0 Real.pi, g1 t) - ∫ t in Ioi Real.pi, Real.exp (-t) / t

/-- The remaining part `∫_0^π cos(nt)(e^{-mt}/t - e^{-mγ}/sinh γ) dt + ∫_π^∞ e^{-mt} cos(nt)/t dt` (book 2346-2353). -/
noncomputable def remPart (n m : ℝ) : ℝ :=
  (∫ t in Ioc 0 Real.pi, g2 n m t) + ∫ t in Ioi Real.pi, Real.exp (-m * t) * Real.cos (n * t) / t

theorem measurable_sinh_gam2 : Measurable fun t => Real.sinh (gam2 t) :=
  (Real.continuous_sinh.comp continuous_gam2).measurable

theorem measurable_g1 : Measurable g1 := by
  unfold g1
  have := measurable_sinh_gam2
  fun_prop

theorem measurable_g2 (n m : ℝ) : Measurable (g2 n m) := by
  unfold g2
  have := measurable_sinh_gam2
  have h2 : Measurable fun t => Real.exp (-m * gam2 t) := (Real.continuous_exp.comp (continuous_const.mul continuous_gam2)).measurable
  fun_prop

theorem integrableOn_g1 : IntegrableOn g1 (Ioc 0 Real.pi) := by
  obtain ⟨c, C, hc, hC, h⟩ := planar_estimates
  refine IntegrableOn.of_bound (by simp) measurable_g1.aestronglyMeasurable (C * Real.pi + 1) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have h1 := (h t 0 ht0 ht.2 le_rfl).1
  have h2 : |1 / t - Real.exp (-t) / t| ≤ 1 := by
    have e1 : 1 / t - Real.exp (-t) / t = (1 - Real.exp (-t)) / t := by ring
    have h3 : 0 ≤ 1 - Real.exp (-t) := by
      have := Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith)
      linarith
    have h4 : 1 - Real.exp (-t) ≤ t := by
      have := Real.add_one_le_exp (-t)
      linarith
    rw [e1, abs_of_nonneg (div_nonneg h3 ht0.le), div_le_one ht0]
    exact h4
  have e2 : g1 t = (1 / Real.sinh (gam2 t) - 1 / t) + (1 / t - Real.exp (-t) / t) := by
    unfold g1; ring
  rw [Real.norm_eq_abs, e2]
  calc _ ≤ |1 / Real.sinh (gam2 t) - 1 / t| + |1 / t - Real.exp (-t) / t| := abs_add_le _ _
    _ ≤ C * t + 1 := add_le_add h1 h2
    _ ≤ C * Real.pi + 1 := by nlinarith [ht.2]

theorem integrableOn_g2 (n m : ℝ) (hm : 0 ≤ m) : IntegrableOn (g2 n m) (Ioc 0 Real.pi) := by
  obtain ⟨c, C, hc, hC, h⟩ := planar_estimates
  refine IntegrableOn.of_bound (by simp) (measurable_g2 n m).aestronglyMeasurable
    (C * (Real.pi + m * Real.pi ^ 2)) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have h1 := (h t m ht0 ht.2 hm).2
  rw [Real.norm_eq_abs]
  unfold g2
  rw [abs_mul]
  have h2 := Real.abs_cos_le_one (n * t)
  have h3 : |Real.exp (-m * t) / t - Real.exp (-m * gam2 t) / Real.sinh (gam2 t)| ≤
      C * Real.exp (-c * m * t) * (t + m * t ^ 2) := by rw [abs_sub_comm]; exact h1
  have h4 : Real.exp (-c * m * t) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := mul_nonneg (mul_nonneg hc.le hm) ht0.le; linarith)
  have h5 : t + m * t ^ 2 ≤ Real.pi + m * Real.pi ^ 2 := by
    have : t ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ ht0.le ht.2 2
    nlinarith [ht.2]
  have h6 : 0 ≤ t + m * t ^ 2 := by positivity
  have h7 : C * Real.exp (-c * m * t) * (t + m * t ^ 2) ≤ C * (Real.pi + m * Real.pi ^ 2) := by
    calc C * Real.exp (-c * m * t) * (t + m * t ^ 2) ≤ C * 1 * (t + m * t ^ 2) := by gcongr
      _ ≤ C * (Real.pi + m * Real.pi ^ 2) := by nlinarith
  calc |Real.cos (n * t)| * |Real.exp (-m * t) / t - Real.exp (-m * gam2 t) / Real.sinh (gam2 t)|
      ≤ 1 * (C * Real.exp (-c * m * t) * (t + m * t ^ 2)) :=
        mul_le_mul h2 h3 (abs_nonneg _) zero_le_one
    _ ≤ C * (Real.pi + m * Real.pi ^ 2) := by linarith

theorem integrableOn_tail_exp : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi Real.pi) := by
  have hπ := Real.pi_pos
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) Real.pi).div_const Real.pi)
    (by fun_prop : Measurable fun t : ℝ => Real.exp (-t) / t).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : Real.pi < t := ht
  have ht1 : 0 < t := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) ht1), neg_one_mul]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hπ ht0.le

theorem integrableOn_tail_cos (n m : ℝ) (hm : 0 < m) :
    IntegrableOn (fun t : ℝ => Real.exp (-m * t) * Real.cos (n * t) / t) (Ioi Real.pi) := by
  have hπ := Real.pi_pos
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -m) (by linarith) Real.pi).div_const Real.pi)
    (by fun_prop : Measurable fun t : ℝ => Real.exp (-m * t) * Real.cos (n * t) / t).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : Real.pi < t := ht
  have ht1 : 0 < t := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht1, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := Real.abs_cos_le_one (n * t)
  have h2 : Real.exp (-m * t) * |Real.cos (n * t)| ≤ Real.exp (-m * t) := by
    nlinarith [Real.exp_pos (-m * t)]
  calc Real.exp (-m * t) * |Real.cos (n * t)| / t ≤ Real.exp (-m * t) / t :=
        div_le_div_of_nonneg_right h2 ht1.le
    _ ≤ Real.exp (-m * t) / Real.pi := div_le_div_of_nonneg_left (Real.exp_pos _).le hπ ht0.le

/-- **The decomposition** (book 2337-2358): for `n, m ∈ ℤ`, `m ≥ 1`,
`2π a(n, m) - log √(n² + m²) = 2πb + (the remaining part)`. -/
theorem planar_decomp (n m : ℤ) (hm : 1 ≤ m) :
    2 * Real.pi * potentialKernel 2 ![n, m] - Real.log (Real.sqrt ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) =
      twoPiB + remPart n m := by
  have hπ := Real.pi_pos
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [potential_integral gam2 gam2_spec n m]
  unfold Aint
  rw [← mul_assoc, show 2 * Real.pi * (1 / (2 * Real.pi)) = 1 by field_simp, one_mul,
    integral_Icc_eq_integral_Ioc]
  -- the integrand on `(0, π]`
  have hpt : ∀ t ∈ Ioc 0 Real.pi,
      Nn gam2 n m t / Real.sinh (gam2 t) = g1 t + g2 (n : ℝ) (m : ℝ) t + logF (n : ℝ) (m : ℝ) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hs : 0 < Real.sinh (gam2 t) :=
      lt_of_lt_of_le (by positivity)
        (sinh_gamma_ge (gam2 t) (gam2_spec t).1 t ht0.le ht.2 (gam2_spec t).2)
    have hs0 : Real.sinh (gam2 t) ≠ 0 := hs.ne'
    have ht0' : t ≠ 0 := ht0.ne'
    unfold Nn g1 g2 logF
    rw [abs_of_pos hm0]
    field_simp
    ring
  have hint1 := integrableOn_g1
  have hint2 := integrableOn_g2 (n : ℝ) (m : ℝ) hm0.le
  have hint3 : IntegrableOn (logF (n : ℝ) (m : ℝ)) (Ioc 0 Real.pi) :=
    (integrableOn_logF (n : ℝ) (m : ℝ) hm0).mono_set Ioc_subset_Ioi_self
  have hint4 : IntegrableOn (logF (n : ℝ) (m : ℝ)) (Ioi Real.pi) :=
    (integrableOn_logF (n : ℝ) (m : ℝ) hm0).mono_set (Ioi_subset_Ioi hπ.le)
  have hA : ∫ t in Ioc 0 Real.pi, Nn gam2 n m t / Real.sinh (gam2 t) =
      (∫ t in Ioc 0 Real.pi, g1 t) + (∫ t in Ioc 0 Real.pi, g2 (n : ℝ) (m : ℝ) t) +
        ∫ t in Ioc 0 Real.pi, logF (n : ℝ) (m : ℝ) t := by
    rw [setIntegral_congr_fun measurableSet_Ioc hpt,
      integral_add (f := fun t => g1 t + g2 (n : ℝ) (m : ℝ) t) (g := logF (n : ℝ) (m : ℝ))
        (hint1.add hint2) hint3,
      integral_add hint1 hint2]
  have hB : logInt (n : ℝ) (m : ℝ) =
      (∫ t in Ioc 0 Real.pi, logF (n : ℝ) (m : ℝ) t) + ∫ t in Ioi Real.pi, logF (n : ℝ) (m : ℝ) t := by
    unfold logInt
    rw [← Ioc_union_Ioi_eq_Ioi hπ.le]
    exact setIntegral_union (Set.disjoint_left.2 fun x hx hx' => (not_lt.2 hx.2) hx')
      measurableSet_Ioi hint3 hint4
  have hC : ∫ t in Ioi Real.pi, logF (n : ℝ) (m : ℝ) t =
      (∫ t in Ioi Real.pi, Real.exp (-t) / t) -
        ∫ t in Ioi Real.pi, Real.exp (-(m : ℝ) * t) * Real.cos ((n : ℝ) * t) / t := by
    rw [← integral_sub integrableOn_tail_exp (integrableOn_tail_cos (n : ℝ) (m : ℝ) hm0)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [logF]
    ring
  rw [log_partial_integral (n : ℝ) (m : ℝ) hm0, hA, hB, hC]
  unfold twoPiB remPart
  ring

/-! ### The remainder is `O(m^{-2})` (book 2353) -/

/-- The second integral of the remaining part (book lines 2346-2353), FILL: on `(π, ∞)`,
`|e^{-mt} cos(nt)/t| ≤ π^{-3} t² e^{-mt}`, so `|∫_π^∞ e^{-mt} cos(nt)/t dt| ≤ π^{-3} · 2/m³` (`integral_pow_mul_exp`). -/
theorem abs_integral_exp_cos_tail_le (n : ℝ) {m : ℝ} (hm0 : 0 < m) :
    |∫ t in Ioi Real.pi, Real.exp (-m * t) * Real.cos (n * t) / t| ≤ (1 / Real.pi ^ 3) * (2 / m ^ 3) := by
  have hπ := Real.pi_pos
  set H : ℝ → ℝ := fun t => (1 / Real.pi ^ 3) * (t ^ 2 * Real.exp (-m * t)) with hH
  have hHint : IntegrableOn H (Ioi 0) := (integrableOn_pow_mul_exp 2 m hm0).const_mul _
  have hHval : ∫ t in Ioi (0 : ℝ), H t = (1 / Real.pi ^ 3) * (2 / m ^ 3) := by
    simp only [hH]
    rw [integral_const_mul, integral_pow_mul_exp 2 m hm0]
    norm_num [Nat.factorial]
  have hHnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ H t := by
    intro t ht
    have ht0 : 0 < t := ht
    simp only [hH]
    positivity
  have hb : ∀ᵐ t ∂(volume.restrict (Ioi Real.pi)),
      ‖Real.exp (-m * t) * Real.cos (n * t) / t‖ ≤ H t := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : Real.pi < t := ht
    have ht1 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht1, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := Real.abs_cos_le_one (n * t)
    have h2 : Real.exp (-m * t) * |Real.cos (n * t)| ≤ Real.exp (-m * t) := by
      nlinarith [Real.exp_pos (-m * t)]
    have h3 : Real.pi ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hπ.le ht0.le 3
    simp only [hH]
    rw [div_le_iff₀ ht1]
    have h4 : 0 ≤ Real.exp (-m * t) := (Real.exp_pos _).le
    have h5 : Real.exp (-m * t) ≤ 1 / Real.pi ^ 3 * (t ^ 2 * Real.exp (-m * t)) * t := by
      have : 1 / Real.pi ^ 3 * (t ^ 2 * Real.exp (-m * t)) * t = t ^ 3 / Real.pi ^ 3 * Real.exp (-m * t) := by
        ring
      rw [this]
      have h6 : 1 ≤ t ^ 3 / Real.pi ^ 3 := by rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith
    linarith
  calc |∫ t in Ioi Real.pi, Real.exp (-m * t) * Real.cos (n * t) / t|
      = ‖∫ t in Ioi Real.pi, Real.exp (-m * t) * Real.cos (n * t) / t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioi Real.pi, H t :=
        norm_integral_le_of_norm_le (hHint.mono_set (Ioi_subset_Ioi hπ.le)) hb
    _ ≤ ∫ t in Ioi 0, H t :=
        setIntegral_mono_set hHint ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hHnn))
          ((Ioi_subset_Ioi hπ.le).eventuallyLE)
    _ = _ := hHval

/-- The remaining part is `O(m^{-2})` (book lines 2346-2357): the integral over `(0, π]` by `eq:green-integrand-error`
(`planar_estimates`) and the Gamma integrals `∫_0^∞ t^k e^{-cmt} dt = k!/(cm)^{k+1}`, and the tail over `(π, ∞)`
(`abs_integral_exp_cos_tail_le`). -/
theorem remPart_bound : ∃ K : ℝ, 0 < K ∧ ∀ n m : ℝ, 1 ≤ m → |remPart n m| ≤ K / m ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := planar_estimates
  refine ⟨C / c ^ 2 + 2 * C / c ^ 3 + 2 / Real.pi ^ 3 + 1, by positivity, fun n m hm => ?_⟩
  have hπ := Real.pi_pos
  have hm0 : 0 < m := by linarith
  have hρ : 0 < c * m := by positivity
  -- the integral over `(0, π]`
  set G : ℝ → ℝ := fun t => C * (t ^ 1 * Real.exp (-(c * m) * t) + m * (t ^ 2 * Real.exp (-(c * m) * t)))
    with hG
  have hGint : IntegrableOn G (Ioi 0) :=
    ((integrableOn_pow_mul_exp 1 (c * m) hρ).add ((integrableOn_pow_mul_exp 2 (c * m) hρ).const_mul m)).const_mul C
  have hGval : ∫ t in Ioi (0 : ℝ), G t = C * (1 / (c * m) ^ 2 + m * (2 / (c * m) ^ 3)) := by
    simp only [hG]
    rw [integral_const_mul,
      integral_add (f := fun t : ℝ => t ^ 1 * Real.exp (-(c * m) * t))
        (g := fun t : ℝ => m * (t ^ 2 * Real.exp (-(c * m) * t)))
        (integrableOn_pow_mul_exp 1 (c * m) hρ) ((integrableOn_pow_mul_exp 2 (c * m) hρ).const_mul m),
      integral_const_mul, integral_pow_mul_exp 1 _ hρ, integral_pow_mul_exp 2 _ hρ]
    norm_num [Nat.factorial]
  have hGnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ G t := by
    intro t ht
    have ht0 : 0 < t := ht
    simp only [hG]
    positivity
  have hbd1 : |∫ t in Ioc 0 Real.pi, g2 n m t| ≤ C * (1 / (c * m) ^ 2 + m * (2 / (c * m) ^ 3)) := by
    have hb : ∀ᵐ t ∂(volume.restrict (Ioc 0 Real.pi)), ‖g2 n m t‖ ≤ G t := by
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := ht.1
      have h1 := (h t m ht0 ht.2 hm0.le).2
      rw [Real.norm_eq_abs]
      unfold g2
      rw [abs_mul]
      have h2 := Real.abs_cos_le_one (n * t)
      have h3 : |Real.exp (-m * t) / t - Real.exp (-m * gam2 t) / Real.sinh (gam2 t)| ≤
          C * Real.exp (-c * m * t) * (t + m * t ^ 2) := by rw [abs_sub_comm]; exact h1
      have h4 : Real.exp (-c * m * t) = Real.exp (-(c * m) * t) := by congr 1; ring
      have h5 : G t = C * Real.exp (-c * m * t) * (t + m * t ^ 2) := by
        simp only [hG]; rw [h4]; ring
      rw [h5]
      calc |Real.cos (n * t)| * |Real.exp (-m * t) / t - Real.exp (-m * gam2 t) / Real.sinh (gam2 t)|
          ≤ 1 * (C * Real.exp (-c * m * t) * (t + m * t ^ 2)) :=
            mul_le_mul h2 h3 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc |∫ t in Ioc 0 Real.pi, g2 n m t| = ‖∫ t in Ioc 0 Real.pi, g2 n m t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioc 0 Real.pi, G t :=
          norm_integral_le_of_norm_le (hGint.mono_set Ioc_subset_Ioi_self) hb
      _ ≤ ∫ t in Ioi 0, G t :=
          setIntegral_mono_set hGint ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hGnn))
            (Ioc_subset_Ioi_self.eventuallyLE)
      _ = _ := hGval
  -- the tail (`abs_integral_exp_cos_tail_le`)
  have hbd2 := abs_integral_exp_cos_tail_le n hm0
  -- combine
  have e1 : C * (1 / (c * m) ^ 2 + m * (2 / (c * m) ^ 3)) = (C / c ^ 2 + 2 * C / c ^ 3) / m ^ 2 := by
    field_simp
  have e2 : (1 / Real.pi ^ 3) * (2 / m ^ 3) ≤ (2 / Real.pi ^ 3) / m ^ 2 := by
    rw [show (1 / Real.pi ^ 3) * (2 / m ^ 3) = (2 / Real.pi ^ 3) / m ^ 3 by ring]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact pow_le_pow_right₀ hm (by norm_num)
  have e3 : (C / c ^ 2 + 2 * C / c ^ 3) / m ^ 2 + (2 / Real.pi ^ 3) / m ^ 2 ≤
      (C / c ^ 2 + 2 * C / c ^ 3 + 2 / Real.pi ^ 3 + 1) / m ^ 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold remPart
  calc |(∫ t in Ioc 0 Real.pi, g2 n m t) + ∫ t in Ioi Real.pi, Real.exp (-m * t) * Real.cos (n * t) / t|
      ≤ |∫ t in Ioc 0 Real.pi, g2 n m t| + |∫ t in Ioi Real.pi, Real.exp (-m * t) * Real.cos (n * t) / t| :=
        abs_add_le _ _
    _ ≤ (C / c ^ 2 + 2 * C / c ^ 3) / m ^ 2 + (2 / Real.pi ^ 3) / m ^ 2 := by
        rw [← e1]; exact add_le_add hbd1 (hbd2.trans e2)
    _ ≤ _ := e3

theorem planar_asymptotic : ∃ K : ℝ, 0 < K ∧ ∀ n m : ℤ, 1 ≤ m →
    |2 * Real.pi * potentialKernel 2 ![n, m] - Real.log (Real.sqrt ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) - twoPiB| ≤
      K / (m : ℝ) ^ 2 := by
  obtain ⟨K, hK, h⟩ := remPart_bound
  refine ⟨K, hK, fun n m hm => ?_⟩
  rw [planar_decomp n m hm, add_sub_cancel_left]
  exact h (n : ℝ) (m : ℝ) (by exact_mod_cast hm)

/-! ### The identification `b = κ` (book 2359-2367) -/

theorem sum_odd_inv (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, 1 / (2 * (j : ℝ) - 1) = (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h2 : (harmonic (2 * (n + 1)) : ℝ) =
        harmonic (2 * n) + 1 / (2 * (n : ℝ) + 1) + 1 / (2 * (n : ℝ) + 2) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, harmonic_succ, harmonic_succ]
      push_cast
      ring
    have h1 : (harmonic (n + 1) : ℝ) = harmonic n + 1 / ((n : ℝ) + 1) := by
      rw [harmonic_succ]
      push_cast
      ring
    rw [h2, h1]
    have : (2 * ((n + 1 : ℕ) : ℝ) - 1) = 2 * n + 1 := by push_cast; ring
    rw [this]
    field_simp
    ring

/-- The diagonal values: `2π a(n, n) - log √(n² + n²) = 2(H_{2n} - log 2n) - (H_n - log n) + (3/2) log 2` for `n ≥ 1`. -/
theorem diag_value (n : ℕ) (hn : 1 ≤ n) :
    2 * Real.pi * potentialKernel 2 ![(n : ℤ), (n : ℤ)] -
        Real.log (Real.sqrt (((n : ℤ) : ℝ) ^ 2 + ((n : ℤ) : ℝ) ^ 2)) =
      2 * ((harmonic (2 * n) : ℝ) - Real.log ((2 * n : ℕ) : ℝ)) - ((harmonic n : ℝ) - Real.log n) +
        3 / 2 * Real.log 2 := by
  have hπ := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [(DiagonalPotential.diagonal_potential.2 n).2, sum_odd_inv]
  rw [Real.log_sqrt (by positivity)]
  have e1 : ((n : ℤ) : ℝ) ^ 2 + ((n : ℤ) : ℝ) ^ 2 = 2 * (n : ℝ) ^ 2 := by push_cast; ring
  rw [e1, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have e2 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [e2, Real.log_mul (by norm_num) hn0.ne']
  field_simp
  push_cast
  ring

theorem tendsto_diag : Tendsto (fun n : ℕ =>
    2 * ((harmonic (2 * n) : ℝ) - Real.log ((2 * n : ℕ) : ℝ)) - ((harmonic n : ℝ) - Real.log n) +
      3 / 2 * Real.log 2) atTop (𝓝 (Real.eulerMascheroniConstant + 3 / 2 * Real.log 2)) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by show n ≤ 2 * n; omega) tendsto_id
  have h3 := h1.comp h2
  have h4 := ((h3.const_mul 2).sub h1).add_const (3 / 2 * Real.log 2)
  have h5 : 2 * Real.eulerMascheroniConstant - Real.eulerMascheroniConstant + 3 / 2 * Real.log 2 =
      Real.eulerMascheroniConstant + 3 / 2 * Real.log 2 := by ring
  rw [h5] at h4
  exact h4.congr (fun n => rfl)

/-- `b = κ`, i.e. `2πb = γ_E + (3/2) log 2 = 2π κ` (book 2359-2366). -/
theorem twoPiB_eq : twoPiB = 2 * Real.pi * potentialKappa := by
  obtain ⟨K, hK, h⟩ := planar_asymptotic
  have hlim : Tendsto (fun n : ℕ =>
      2 * ((harmonic (2 * n) : ℝ) - Real.log ((2 * n : ℕ) : ℝ)) - ((harmonic n : ℝ) - Real.log n) +
        3 / 2 * Real.log 2) atTop (𝓝 twoPiB) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (g := fun n : ℕ => K / (n : ℝ) ^ 2) (Eventually.of_forall fun n => dist_nonneg) ?_ ?_
    · refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      rw [Real.dist_eq, ← diag_value n hn]
      have := h (n : ℤ) (n : ℤ) (by exact_mod_cast hn)
      simpa using this
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have heq := tendsto_nhds_unique hlim tendsto_diag
  rw [heq]
  unfold potentialKappa
  have hπ := Real.pi_pos
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [h8]
  field_simp
  ring

/-! ### The planar half of `t.greenasymp` -/

/-- **`t.greenasymp`, `d = 2`** (book 2368-2373, `eq:beurling-kernel-asymptotic`): `-a(x) = -(1/2π) log|x| - κ + O(|x|^{-2})`, in the form of the
frozen `Statement.t_greenasymp`. -/
theorem greenasymp_two : ∃ C R : ℝ, ∀ x : Fin 2 → ℤ, R ≤ zdNorm x →
    |(-potentialKernel 2 x) - (-(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa)| ≤
      C * zdNorm x ^ (-(2 : ℝ)) := by
  obtain ⟨K, hK, h⟩ := planar_asymptotic
  have hπ := Real.pi_pos
  refine ⟨K / Real.pi, 1, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    simp [zdNorm] at hx
    linarith
  obtain ⟨x', -, hpk, hnorm, -, hnx, hge⟩ := reduce 1 x
  have hm1 : 1 ≤ x' 1 := hge hx0
  have hx' : x' = ![x' 0, x' 1] := by
    funext i
    fin_cases i <;> rfl
  have hnormx : zdNorm x = Real.sqrt ((x' 0 : ℝ) ^ 2 + (x' 1 : ℝ) ^ 2) := by
    rw [← hnorm]
    unfold zdNorm
    simp [Fin.sum_univ_two]
  have hpk' : potentialKernel 2 ![x' 0, x' 1] = potentialKernel 2 x := by
    rw [← hx']; exact hpk
  have hE := h (x' 0) (x' 1) hm1
  rw [hpk', ← hnormx, twoPiB_eq] at hE
  have hm0 : (1 : ℝ) ≤ ((x' 1 : ℤ) : ℝ) := by exact_mod_cast hm1
  have hxpos : 0 < zdNorm x := by linarith
  have hsq : zdNorm x ^ 2 ≤ 2 * ((x' 1 : ℤ) : ℝ) ^ 2 := by
    have h2 : zdNorm x ≤ Real.sqrt 2 * ((x' 1 : ℤ) : ℝ) := by
      have := hnx
      norm_num at this
      exact this
    have h3 := pow_le_pow_left₀ (BallExit.zdNorm_nonneg x) h2 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h3
    exact h3
  have hrp : zdNorm x ^ (-(2 : ℝ)) = (zdNorm x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (BallExit.zdNorm_nonneg x), Real.rpow_two]
  rw [hrp]
  have hkey : (-potentialKernel 2 x) - (-(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa) =
      -(1 / (2 * Real.pi)) * (2 * Real.pi * potentialKernel 2 x - Real.log (zdNorm x) -
        2 * Real.pi * potentialKappa) := by
    field_simp
    ring
  rw [hkey, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hm2 : 0 < ((x' 1 : ℤ) : ℝ) ^ 2 := by positivity
  calc 1 / (2 * Real.pi) * |2 * Real.pi * potentialKernel 2 x - Real.log (zdNorm x) - 2 * Real.pi * potentialKappa|
      ≤ 1 / (2 * Real.pi) * (K / ((x' 1 : ℤ) : ℝ) ^ 2) := by gcongr
    _ ≤ K / Real.pi * (zdNorm x ^ 2)⁻¹ := by
        have h3 : K / ((x' 1 : ℤ) : ℝ) ^ 2 ≤ 2 * K / zdNorm x ^ 2 := by
          rw [div_le_div_iff₀ hm2 (pow_pos hxpos 2)]
          nlinarith [mul_le_mul_of_nonneg_left hsq hK.le]
        calc 1 / (2 * Real.pi) * (K / ((x' 1 : ℤ) : ℝ) ^ 2)
            ≤ 1 / (2 * Real.pi) * (2 * K / zdNorm x ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = K / Real.pi * (zdNorm x ^ 2)⁻¹ := by field_simp

end LaplacianGrowth.GreenAsymptotics
