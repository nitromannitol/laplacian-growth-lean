import LaplacianGrowth.Potential.GreenAsymptoticsPlane
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# `t.greenasymp`, stage D3E: the lattice integral against the continuum integral, `d = e + 1 ≥ 3`

`chapter-discrete-potential-theory.tex` (pin `65beea4`), lines 2323-2335 (the proof of `t.greenasymp` for `d ≥ 3`): for `x = (u, m)` with `m ≥ 1`,

`|𝒢(x) - (1/(2(2π)^e)) ∫_{ℝ^e} e^{-m|θ|} cos(u·θ)/|θ| dθ| ≤ C m^{-d}` (`green_sub_continuum_le`).

The book subtracts `eq:continuum-partial-integral` from `eq:green-partial-integral` (`GreenIntegral.green_integral_ge_three`); the continuum integral outside the
cube is exponentially small (`outside_bound`), and inside the cube `eq:green-integrand-error` (`GreenAsymptotics.integrand_error`) is integrated in polar
coordinates (`integral_radial`, from `MeasureTheory.integral_fun_norm_addHaar`) against the Gamma integrals `∫_0^∞ t^k e^{-ρ t} dt` (`cube_diff_bound`).
The comparison of the two integrals is done on `Fin e → ℝ` (the lattice integral of `l.green-integral` lives there) and transferred to
`EuclideanSpace ℝ (Fin e)` by the volume preserving equivalence (`hcont` in `green_sub_continuum_le`).

The statement of the continuum integral is the one of `GreenContinuum.continuum_partial_integral`; the final assembly with the closed form
`a_d |x|^{2-d}` is `greenasymp_ge_three_of_continuum`, which takes `eq:continuum-partial-integral` as a hypothesis.
-/

namespace LaplacianGrowth.GreenAsymptotics

open MeasureTheory Set Filter Topology
open LaplacianGrowth GreenIntegral

/-! ### Polar coordinates for radial functions on `ℝ^e = Fin e → ℝ` -/

/-- `ω_e`, the volume of the unit ball of `ℝ^e`. -/
noncomputable def ballVol (e : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin e))).real (Metric.ball (0 : EuclideanSpace ℝ (Fin e)) 1)

theorem ballVol_nonneg (e : ℕ) : 0 ≤ ballVol e := measureReal_nonneg

theorem tn_ofLp {e : ℕ} (θ : EuclideanSpace ℝ (Fin e)) : tn (WithLp.ofLp θ) = ‖θ‖ := by
  rw [tn_eq_norm, WithLp.toLp_ofLp]

/-- Polar coordinates (book 2326, "integrating in polar coordinates"): `∫_{ℝ^e} f(|θ|) dθ = e ω_e ∫_0^∞ r^{e-1} f(r) dr`. -/
theorem integral_radial (e : ℕ) (he : 1 ≤ e) (f : ℝ → ℝ) :
    ∫ θ : Fin e → ℝ, f (tn θ) = e * ballVol e * ∫ y in Ioi (0 : ℝ), y ^ (e - 1) * f y := by
  haveI : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin e → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin e)
  rw [← h1.integral_comp' (fun θ : Fin e → ℝ => f (tn θ))]
  have h3 : ∀ x : EuclideanSpace ℝ (Fin e),
      (fun θ : Fin e → ℝ => f (tn θ)) ((MeasurableEquiv.toLp 2 (Fin e → ℝ)).symm x) = f ‖x‖ := by
    intro x
    show f (tn (WithLp.ofLp x)) = f ‖x‖
    rw [tn_ofLp]
  simp_rw [h3]
  rw [integral_fun_norm_addHaar volume f]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ballVol]
  ring

/-- The integrability version of `integral_radial`. -/
theorem integrable_radial (e : ℕ) (he : 1 ≤ e) (f : ℝ → ℝ) :
    Integrable (fun θ : Fin e → ℝ => f (tn θ)) ↔
      IntegrableOn (fun y : ℝ => y ^ (e - 1) * f y) (Ioi 0) := by
  haveI : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin e → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin e)
  have h2 := h1.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (g := fun θ : Fin e → ℝ => f (tn θ))
  have h3 : ((fun θ : Fin e → ℝ => f (tn θ)) ∘ ⇑(MeasurableEquiv.toLp 2 (Fin e → ℝ)).symm) =
      fun x : EuclideanSpace ℝ (Fin e) => f ‖x‖ := by
    funext x
    show f (tn (WithLp.ofLp x)) = f ‖x‖
    rw [tn_ofLp]
  rw [h3] at h2
  rw [← h2, integrable_fun_norm_addHaar volume]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]

/-- The Gamma integrals in `ℝ^e` (book 2330, `∫_0^∞ e^{-cmt}(t + m t²) t^{d-2} dt`): `∫_{ℝ^e} |θ|^j e^{-ρ|θ|} dθ = e ω_e (e - 1 + j)! / ρ^{e+j}`. -/
theorem tn_pow_exp (e : ℕ) (he : 1 ≤ e) (j : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    Integrable (fun θ : Fin e → ℝ => tn θ ^ j * Real.exp (-ρ * tn θ)) ∧
      ∫ θ : Fin e → ℝ, tn θ ^ j * Real.exp (-ρ * tn θ) =
        e * ballVol e * (((e - 1 + j).factorial : ℝ) / ρ ^ (e + j)) := by
  have hk : ∀ y : ℝ, y ^ (e - 1) * (y ^ j * Real.exp (-ρ * y)) =
      y ^ (e - 1 + j) * Real.exp (-ρ * y) := by
    intro y; rw [pow_add]; ring
  constructor
  · refine (integrable_radial e he (fun y : ℝ => y ^ j * Real.exp (-ρ * y))).2 ?_
    refine (integrableOn_pow_mul_exp (e - 1 + j) ρ hρ).congr_fun (fun y _ => ?_) measurableSet_Ioi
    exact (hk y).symm
  · have h1 := integral_radial e he (fun y : ℝ => y ^ j * Real.exp (-ρ * y))
    have h2 : ∫ y in Ioi (0 : ℝ), y ^ (e - 1) * (y ^ j * Real.exp (-ρ * y)) =
        ((e - 1 + j).factorial : ℝ) / ρ ^ (e - 1 + j + 1) := by
      simp_rw [hk]
      exact integral_pow_mul_exp _ ρ hρ
    rw [h1, h2, show e - 1 + j + 1 = e + j by omega]

/-! ### The function `γ` on `[-π, π]^e`, the lattice and the continuum integrands -/

/-- `γ(θ) = 2 arsinh (∑_j sin²(θ_j/2))^{1/2}`, the nonnegative solution of `cosh γ(θ) = 1 + ∑_j (1 - cos θ_j)` (book 2166-2173, `eq:green-gamma`). -/
noncomputable def gamE (e : ℕ) (θ : Fin e → ℝ) : ℝ :=
  2 * Real.arsinh (Real.sqrt (∑ j, Real.sin (θ j / 2) ^ 2))

theorem gamE_spec (e : ℕ) (θ : Fin e → ℝ) :
    0 ≤ gamE e θ ∧ Real.cosh (gamE e θ) = 1 + ∑ j, (1 - Real.cos (θ j)) := by
  refine ⟨mul_nonneg zero_le_two (Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)), ?_⟩
  unfold gamE
  rw [Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h : ∀ t : ℝ, 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := fun t => by
    have e : Real.cos t = Real.cos (2 * (t / 2)) := by congr 1; ring
    rw [e, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (t / 2)
    nlinarith
  simp_rw [h]
  rw [← Finset.mul_sum]
  ring

/-- The lattice integrand `e^{-mγ(θ)} cos(u·θ)/sinh γ(θ)` of `eq:green-partial-integral`. -/
noncomputable def Lint (e : ℕ) (m : ℝ) (u θ : Fin e → ℝ) : ℝ :=
  Real.exp (-m * gamE e θ) * Real.cos (∑ j, u j * θ j) / Real.sinh (gamE e θ)

/-- The continuum integrand `e^{-m|θ|} cos(u·θ)/|θ|` of `eq:continuum-partial-integral`. -/
noncomputable def Cint (e : ℕ) (m : ℝ) (u θ : Fin e → ℝ) : ℝ :=
  Real.exp (-m * tn θ) * Real.cos (∑ j, u j * θ j) / tn θ

theorem measurable_lint (e : ℕ) (m : ℝ) (u : Fin e → ℝ) : Measurable (Lint e m u) := by
  have hγm : Measurable (gamE e) := measurable_gamma e (gamE e) (gamE_spec e)
  have hcos : Measurable (fun θ : Fin e → ℝ => Real.cos (∑ j, u j * θ j)) := by fun_prop
  unfold Lint
  exact (((measurable_const.mul hγm).exp).mul hcos).div (Real.continuous_sinh.measurable.comp hγm)

theorem measurable_cint (e : ℕ) (m : ℝ) (u : Fin e → ℝ) : Measurable (Cint e m u) := by
  have hT : Measurable (tn : (Fin e → ℝ) → ℝ) := by unfold tn; fun_prop
  have hcos : Measurable (fun θ : Fin e → ℝ => Real.cos (∑ j, u j * θ j)) := by fun_prop
  unfold Cint
  exact (((measurable_const.mul hT).exp).mul hcos).div hT

theorem abs_cint_le (e : ℕ) (m : ℝ) (u θ : Fin e → ℝ) :
    |Cint e m u θ| ≤ Real.exp (-m * tn θ) / tn θ := by
  have h1 : |Cint e m u θ| = Real.exp (-m * tn θ) * |Real.cos (∑ j, u j * θ j)| / tn θ := by
    unfold Cint
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (tn_nonneg θ)]
  rw [h1]
  have h4 : Real.exp (-m * tn θ) * |Real.cos (∑ j, u j * θ j)| ≤ Real.exp (-m * tn θ) * 1 :=
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
  rw [mul_one] at h4
  exact div_le_div_of_nonneg_right h4 (tn_nonneg θ)

/-! ### The error inside the cube (book 2323-2335) -/

/-- The bound `C e^{-cmt}(t + m t²)` of `eq:green-integrand-error`, as a function of `θ`. -/
noncomputable def Bnd (e : ℕ) (C c m : ℝ) (θ : Fin e → ℝ) : ℝ :=
  C * (tn θ ^ 1 * Real.exp (-(c * m) * tn θ) + m * (tn θ ^ 2 * Real.exp (-(c * m) * tn θ)))

/-- `eq:green-integrand-error` for the integrands `Lint` and `Cint`, on the whole cube (the factor `cos` is bounded by one; at `θ = 0` both integrands vanish). -/
theorem lint_sub_cint_le (e : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (m : ℝ) (u θ : Fin e → ℝ),
    0 ≤ m → (∀ j, |θ j| ≤ Real.pi) → |Lint e m u θ - Cint e m u θ| ≤ Bnd e C c m θ := by
  obtain ⟨c, C, hc, hC, h⟩ := integrand_error e
  refine ⟨c, C, hc, hC, fun m u θ hm hθ => ?_⟩
  obtain ⟨hγ0, hγ⟩ := gamE_spec e θ
  by_cases h0 : θ = 0
  · subst h0
    have ht : tn (0 : Fin e → ℝ) = 0 := (tn_eq_zero_iff _).2 rfl
    have hg : gamE e 0 = 0 := by simp [gamE]
    simp [Lint, Cint, Bnd, hg, ht]
  · have h1 := h θ (gamE e θ) m hθ hγ0 hγ hm h0
    have e1 : Lint e m u θ - Cint e m u θ = Real.cos (∑ j, u j * θ j) *
        (Real.exp (-m * gamE e θ) / Real.sinh (gamE e θ) - Real.exp (-m * tn θ) / tn θ) := by
      unfold Lint Cint; ring
    rw [e1, abs_mul]
    have h2 := Real.abs_cos_le_one (∑ j, u j * θ j)
    have h3 : |Real.cos (∑ j, u j * θ j)| *
        |Real.exp (-m * gamE e θ) / Real.sinh (gamE e θ) - Real.exp (-m * tn θ) / tn θ| ≤
        1 * |Real.exp (-m * gamE e θ) / Real.sinh (gamE e θ) - Real.exp (-m * tn θ) / tn θ| :=
      mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    refine h3.trans ?_
    rw [one_mul]
    refine h1.trans (le_of_eq ?_)
    unfold Bnd
    have e2 : -c * m * tn θ = -(c * m) * tn θ := by ring
    rw [e2]
    ring

theorem measurableSet_cube (e : ℕ) : MeasurableSet (cube e) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- Integrating `eq:green-integrand-error` over the cube in polar coordinates (book 2331-2335): `|∫_cube (Lint - Cint)| ≤ C m^{-(e+1)}` for `m ≥ 1`. -/
theorem cube_diff_bound (e : ℕ) (he : 1 ≤ e) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℝ) (u : Fin e → ℝ), 1 ≤ m →
    Integrable (fun θ => Lint e m u θ - Cint e m u θ) (volume.restrict (cube e)) ∧
      |∫ θ in cube e, (Lint e m u θ - Cint e m u θ)| ≤ K * (m ^ (e + 1))⁻¹ := by
  obtain ⟨c, C, hc, hC, h⟩ := lint_sub_cint_le e
  have hω := ballVol_nonneg e
  refine ⟨C * (e * ballVol e * ((e.factorial : ℝ) / c ^ (e + 1) + ((e + 1).factorial : ℝ) / c ^ (e + 2))),
    by positivity, fun m u hm => ?_⟩
  have hm0 : 0 < m := by linarith
  have hcm : 0 < c * m := by positivity
  have hmne : m ≠ 0 := hm0.ne'
  have hcne : c ≠ 0 := hc.ne'
  obtain ⟨hi1, hv1⟩ := tn_pow_exp e he 1 (c * m) hcm
  obtain ⟨hi2, hv2⟩ := tn_pow_exp e he 2 (c * m) hcm
  have hBint : Integrable (Bnd e C c m) := by
    unfold Bnd; exact (hi1.add (hi2.const_mul m)).const_mul C
  have hBnn : ∀ θ, 0 ≤ Bnd e C c m θ := fun θ => by
    unfold Bnd; have := tn_nonneg θ; positivity
  have hmeasLC : Measurable (fun θ => Lint e m u θ - Cint e m u θ) :=
    (measurable_lint e m u).sub (measurable_cint e m u)
  have hae : ∀ᵐ θ ∂(volume.restrict (cube e)), ‖Lint e m u θ - Cint e m u θ‖ ≤ Bnd e C c m θ := by
    refine (ae_restrict_iff' (measurableSet_cube e)).2 (Eventually.of_forall fun θ hθ => ?_)
    rw [Real.norm_eq_abs]
    exact h m u θ hm0.le (fun j => abs_le.2 ⟨(Set.mem_univ_pi.1 hθ j).1, (Set.mem_univ_pi.1 hθ j).2⟩)
  have hint : Integrable (fun θ => Lint e m u θ - Cint e m u θ) (volume.restrict (cube e)) :=
    Integrable.mono' hBint.integrableOn hmeasLC.aestronglyMeasurable hae
  have hval : ∫ θ, Bnd e C c m θ = C * (e * ballVol e * ((e.factorial : ℝ) / (c * m) ^ (e + 1)) +
      m * (e * ballVol e * (((e + 1).factorial : ℝ) / (c * m) ^ (e + 2)))) := by
    unfold Bnd
    rw [integral_const_mul, integral_add hi1 (hi2.const_mul m), integral_const_mul, hv1, hv2,
      show e - 1 + 1 = e by omega, show e - 1 + 2 = e + 1 by omega]
  refine ⟨hint, ?_⟩
  calc |∫ θ in cube e, (Lint e m u θ - Cint e m u θ)|
      = ‖∫ θ in cube e, (Lint e m u θ - Cint e m u θ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ θ in cube e, Bnd e C c m θ := norm_integral_le_of_norm_le hBint.integrableOn hae
    _ ≤ ∫ θ, Bnd e C c m θ := setIntegral_le_integral hBint (Eventually.of_forall hBnn)
    _ = _ := by
      rw [hval, mul_pow, mul_pow]
      field_simp
      ring

/-! ### The continuum integral outside the cube (book 2325-2326: "exponentially small in `m`") -/

theorem le_tn_of_not_mem_cube {e : ℕ} {θ : Fin e → ℝ} (h : θ ∉ cube e) : Real.pi ≤ tn θ := by
  by_contra hlt
  push Not at hlt
  apply h
  rw [Set.mem_univ_pi]
  intro j
  have h1 : |θ j| ≤ tn θ := by
    unfold tn
    apply Real.abs_le_sqrt
    exact Finset.single_le_sum (f := fun i => θ i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 := abs_le.1 (h1.trans hlt.le)
  exact ⟨h2.1, h2.2⟩

theorem cint_le_outside (e : ℕ) (m : ℝ) (u θ : Fin e → ℝ) (hm : 0 ≤ m) (hθ : Real.pi ≤ tn θ) :
    |Cint e m u θ| ≤ (1 / Real.pi) * Real.exp (-(m / 2 * Real.pi)) *
      (tn θ ^ 0 * Real.exp (-(m / 2) * tn θ)) := by
  have hπ := Real.pi_pos
  have ht : 0 < tn θ := lt_of_lt_of_le hπ hθ
  have h1 : Real.exp (-m * tn θ) = Real.exp (-(m / 2) * tn θ) * Real.exp (-(m / 2) * tn θ) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(m / 2) * tn θ) ≤ Real.exp (-(m / 2 * Real.pi)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h4 : Real.exp (-m * tn θ) ≤ Real.exp (-(m / 2 * Real.pi)) * Real.exp (-(m / 2) * tn θ) := by
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have h5 := abs_cint_le e m u θ
  have h6 : Real.exp (-m * tn θ) / tn θ ≤
      (Real.exp (-(m / 2 * Real.pi)) * Real.exp (-(m / 2) * tn θ)) / Real.pi := by
    calc Real.exp (-m * tn θ) / tn θ ≤ Real.exp (-m * tn θ) / Real.pi :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hπ hθ
      _ ≤ _ := div_le_div_of_nonneg_right h4 hπ.le
  refine h5.trans (h6.trans (le_of_eq ?_))
  rw [pow_zero]
  field_simp

theorem cint_integrable (e : ℕ) (he : 2 ≤ e) (m : ℝ) (u : Fin e → ℝ) (hm : 0 < m) :
    Integrable (Cint e m u) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  have hrad : Integrable (fun θ : Fin (k + 2) → ℝ => Real.exp (-m * tn θ) / tn θ) := by
    refine (integrable_radial (k + 2) (by omega) (fun y : ℝ => Real.exp (-m * y) / y)).2 ?_
    refine (integrableOn_pow_mul_exp k m hm).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : y ≠ 0 := (ne_of_gt hy)
    have : k + 2 - 1 = k + 1 := by omega
    show y ^ k * Real.exp (-m * y) = y ^ (k + 2 - 1) * (Real.exp (-m * y) / y)
    rw [this, pow_succ]
    field_simp
  refine Integrable.mono' hrad (measurable_cint _ m u).aestronglyMeasurable
    (Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs]
  exact abs_cint_le _ m u θ

/-- The continuum integral outside the cube is `O(m^{-(e+1)})` (book 2324-2325). -/
theorem outside_bound (e : ℕ) (he : 2 ≤ e) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℝ) (u : Fin e → ℝ), 1 ≤ m →
    |∫ θ in (cube e)ᶜ, Cint e m u θ| ≤ K * (m ^ (e + 1))⁻¹ := by
  have hω := ballVol_nonneg e
  have hπ := Real.pi_pos
  refine ⟨(1 / Real.pi) * (e * ballVol e * (((e - 1).factorial : ℝ) * 2 ^ e)), by positivity,
    fun m u hm => ?_⟩
  have hm0 : 0 < m := by linarith
  obtain ⟨hi, hv⟩ := tn_pow_exp e (by omega) 0 (m / 2) (by positivity)
  have hBint : Integrable (fun θ : Fin e → ℝ => (1 / Real.pi) * Real.exp (-(m / 2 * Real.pi)) *
      (tn θ ^ 0 * Real.exp (-(m / 2) * tn θ))) := hi.const_mul _
  have hae : ∀ᵐ θ ∂(volume.restrict (cube e)ᶜ), ‖Cint e m u θ‖ ≤ (1 / Real.pi) *
      Real.exp (-(m / 2 * Real.pi)) * (tn θ ^ 0 * Real.exp (-(m / 2) * tn θ)) := by
    refine (ae_restrict_iff' (measurableSet_cube e).compl).2 (Eventually.of_forall fun θ hθ => ?_)
    rw [Real.norm_eq_abs]
    exact cint_le_outside e m u θ hm0.le (le_tn_of_not_mem_cube hθ)
  have hexp : Real.exp (-(m / 2 * Real.pi)) ≤ m⁻¹ := by
    have h1 : m ≤ Real.exp (m / 2 * Real.pi) := by
      have := Real.add_one_le_exp (m / 2 * Real.pi)
      nlinarith [mul_pos hm0 (sub_pos.2 Real.pi_gt_three)]
    rw [Real.exp_neg]
    exact inv_anti₀ hm0 h1
  calc |∫ θ in (cube e)ᶜ, Cint e m u θ| = ‖∫ θ in (cube e)ᶜ, Cint e m u θ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ θ in (cube e)ᶜ, (1 / Real.pi) * Real.exp (-(m / 2 * Real.pi)) *
        (tn θ ^ 0 * Real.exp (-(m / 2) * tn θ)) := norm_integral_le_of_norm_le hBint.integrableOn hae
    _ ≤ ∫ θ : Fin e → ℝ, (1 / Real.pi) * Real.exp (-(m / 2 * Real.pi)) *
        (tn θ ^ 0 * Real.exp (-(m / 2) * tn θ)) :=
          setIntegral_le_integral hBint (Eventually.of_forall fun θ => by positivity)
    _ = (1 / Real.pi) * Real.exp (-(m / 2 * Real.pi)) *
          (e * ballVol e * (((e - 1 + 0).factorial : ℝ) / (m / 2) ^ (e + 0))) := by
        rw [integral_const_mul, hv]
    _ ≤ (1 / Real.pi) * m⁻¹ *
          (e * ballVol e * (((e - 1 + 0).factorial : ℝ) / (m / 2) ^ (e + 0))) := by
        gcongr
    _ = _ := by
        simp only [add_zero, div_pow]
        field_simp
        ring

/-! ### The comparison `𝒢(x)` against the continuum integral (book 2323-2335) -/

theorem inner_eq_sum {e : ℕ} (u θ : EuclideanSpace ℝ (Fin e)) :
    inner ℝ u θ = ∑ j, u j * θ j := by
  simp [PiLp.inner_apply, mul_comm]

/-- **`t.greenasymp`, `d = e + 1 ≥ 3`, comparison step** (book 2323-2335): for `x = (u, m)` with `m ≥ 1`,
`|𝒢(x) - (1/(2(2π)^e)) ∫_{ℝ^e} e^{-m|θ|} cos(u·θ)/|θ| dθ| ≤ K m^{-d}`. The integral is written as in `GreenContinuum.continuum_partial_integral`;
`u ∈ EuclideanSpace ℝ (Fin e)` is the vector of the first `e` coordinates of `x`, `m` the last. -/
theorem green_sub_continuum_le (e : ℕ) (he : 2 ≤ e) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (x : Fin (e + 1) → ℤ) (u : EuclideanSpace ℝ (Fin e)) (m : ℝ),
      (∀ j, u j = ((x (Fin.castSucc j) : ℤ) : ℝ)) → m = ((x (Fin.last e) : ℤ) : ℝ) → 1 ≤ m →
      |zdGreen (e + 1) x - 1 / (2 * (2 * Real.pi) ^ e) *
        ∫ θ : EuclideanSpace ℝ (Fin e), Real.exp (-m * ‖θ‖) * Real.cos (inner ℝ u θ) / ‖θ‖| ≤
        K * m ^ (-((e + 1 : ℕ) : ℝ)) := by
  obtain ⟨K1, hK1, h1⟩ := cube_diff_bound e (by omega)
  obtain ⟨K2, hK2, h2⟩ := outside_bound e he
  have hπ := Real.pi_pos
  refine ⟨1 / (2 * (2 * Real.pi) ^ e) * (K1 + K2), by positivity, fun x u m hu hm hm1 => ?_⟩
  have hm0 : 0 < m := by linarith
  set ū : Fin e → ℝ := fun j => ((x (Fin.castSucc j) : ℤ) : ℝ) with hū
  have hCint := cint_integrable e he m ū hm0
  have hcont : ∫ θ : EuclideanSpace ℝ (Fin e), Real.exp (-m * ‖θ‖) * Real.cos (inner ℝ u θ) / ‖θ‖ =
      ∫ θ : Fin e → ℝ, Cint e m ū θ := by
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin e → ℝ)).symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin e)
    rw [← hmp.integral_comp' (Cint e m ū)]
    congr 1
    funext θ
    show _ = Cint e m ū (WithLp.ofLp θ)
    unfold Cint
    rw [tn_ofLp, inner_eq_sum]
    congr 3
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu j]
  have hG : zdGreen (e + 1) x = 1 / (2 * (2 * Real.pi) ^ e) * ∫ θ in cube e, Lint e m ū θ := by
    rw [green_integral_ge_three e he (gamE e) (gamE_spec e) x]
    unfold Gint Lint
    rw [hm, abs_of_nonneg (by rw [← hm]; linarith)]
  have hsplit : ∫ θ : Fin e → ℝ, Cint e m ū θ =
      (∫ θ in cube e, Cint e m ū θ) + ∫ θ in (cube e)ᶜ, Cint e m ū θ :=
    (integral_add_compl (measurableSet_cube e) hCint).symm
  obtain ⟨hint, hb1⟩ := h1 m ū hm1
  have hb2 := h2 m ū hm1
  have hCcube : Integrable (Cint e m ū) (volume.restrict (cube e)) := hCint.integrableOn
  have hLcube : Integrable (Lint e m ū) (volume.restrict (cube e)) := by
    refine (hint.add hCcube).congr (Eventually.of_forall fun θ => ?_)
    simp
  have hdiff : ∫ θ in cube e, (Lint e m ū θ - Cint e m ū θ) =
      (∫ θ in cube e, Lint e m ū θ) - ∫ θ in cube e, Cint e m ū θ := integral_sub hLcube hCcube
  have key : zdGreen (e + 1) x - 1 / (2 * (2 * Real.pi) ^ e) *
        ∫ θ : EuclideanSpace ℝ (Fin e), Real.exp (-m * ‖θ‖) * Real.cos (inner ℝ u θ) / ‖θ‖ =
      1 / (2 * (2 * Real.pi) ^ e) * ((∫ θ in cube e, (Lint e m ū θ - Cint e m ū θ)) -
        ∫ θ in (cube e)ᶜ, Cint e m ū θ) := by
    rw [hG, hcont, hsplit, hdiff]
    ring
  rw [key, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (2 * Real.pi) ^ e))]
  have hrp : m ^ (-((e + 1 : ℕ) : ℝ)) = (m ^ (e + 1))⁻¹ := by
    rw [Real.rpow_neg hm0.le, Real.rpow_natCast]
  rw [hrp]
  have hc0 : 0 < 1 / (2 * (2 * Real.pi) ^ e) := by positivity
  calc 1 / (2 * (2 * Real.pi) ^ e) * |(∫ θ in cube e, (Lint e m ū θ - Cint e m ū θ)) -
          ∫ θ in (cube e)ᶜ, Cint e m ū θ|
      ≤ 1 / (2 * (2 * Real.pi) ^ e) * (|∫ θ in cube e, (Lint e m ū θ - Cint e m ū θ)| +
          |∫ θ in (cube e)ᶜ, Cint e m ū θ|) := by
        gcongr
        exact abs_sub _ _
    _ ≤ 1 / (2 * (2 * Real.pi) ^ e) * (K1 * (m ^ (e + 1))⁻¹ + K2 * (m ^ (e + 1))⁻¹) := by
        gcongr
    _ = 1 / (2 * (2 * Real.pi) ^ e) * (K1 + K2) * (m ^ (e + 1))⁻¹ := by ring

/-- The version for all `x` with `|x| ≥ 1`, after the reduction S (book 2301-2302): there are `u`, `m ≥ 1` with `|u|² + m² = |x|²` (the coordinates of the reduced point
`x'`, `m = max_j |x_j| ≥ |x|/√d`) such that `|𝒢(x) - (1/(2(2π)^e)) ∫ e^{-m|θ|} cos(u·θ)/|θ| dθ| ≤ K |x|^{-d}`, using `m^{-d} ≤ d^{d/2} |x|^{-d}`. -/
theorem green_sub_continuum_le_norm (e : ℕ) (he : 2 ≤ e) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : Fin (e + 1) → ℤ, 1 ≤ zdNorm x →
      ∃ (u : EuclideanSpace ℝ (Fin e)) (m : ℝ), 1 ≤ m ∧ ‖u‖ ^ 2 + m ^ 2 = zdNorm x ^ 2 ∧
        |zdGreen (e + 1) x - 1 / (2 * (2 * Real.pi) ^ e) *
          ∫ θ : EuclideanSpace ℝ (Fin e), Real.exp (-m * ‖θ‖) * Real.cos (inner ℝ u θ) / ‖θ‖| ≤
          K * zdNorm x ^ (-((e + 1 : ℕ) : ℝ)) := by
  obtain ⟨K, hK, h⟩ := green_sub_continuum_le e he
  have hs : 0 < Real.sqrt ((e : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  refine ⟨K * Real.sqrt ((e : ℝ) + 1) ^ (e + 1), by positivity, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [zdNorm] at hx
    norm_num at hx
  obtain ⟨x', hG', -, hn', -, hnx, hge⟩ := reduce e x
  have hm1 : 1 ≤ ((x' (Fin.last e) : ℤ) : ℝ) := by exact_mod_cast hge hx0
  have hN : 0 < zdNorm x := by linarith
  have hmpos : 0 < ((x' (Fin.last e) : ℤ) : ℝ) := by linarith
  refine ⟨WithLp.toLp 2 (fun j : Fin e => ((x' (Fin.castSucc j) : ℤ) : ℝ)),
    ((x' (Fin.last e) : ℤ) : ℝ), hm1, ?_, ?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq, ← hn']
    unfold zdNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_castSucc]
  · have hb := h x' (WithLp.toLp 2 (fun j : Fin e => ((x' (Fin.castSucc j) : ℤ) : ℝ)))
      ((x' (Fin.last e) : ℤ) : ℝ) (fun j => rfl) rfl hm1
    rw [← hG']
    refine hb.trans ?_
    have hNm : zdNorm x / Real.sqrt ((e : ℝ) + 1) ≤ ((x' (Fin.last e) : ℤ) : ℝ) := by
      rw [div_le_iff₀ hs]; linarith [hnx]
    have h3 : (((x' (Fin.last e) : ℤ) : ℝ) ^ (e + 1))⁻¹ ≤
        Real.sqrt ((e : ℝ) + 1) ^ (e + 1) * (zdNorm x ^ (e + 1))⁻¹ := by
      have h4 : (zdNorm x / Real.sqrt ((e : ℝ) + 1)) ^ (e + 1) ≤ ((x' (Fin.last e) : ℤ) : ℝ) ^ (e + 1) :=
        pow_le_pow_left₀ (div_pos hN hs).le hNm _
      have h5 := inv_anti₀ (pow_pos (div_pos hN hs) (e + 1)) h4
      refine h5.trans (le_of_eq ?_)
      rw [div_pow, inv_div, div_eq_mul_inv]
    rw [Real.rpow_neg hmpos.le, Real.rpow_neg hN.le, Real.rpow_natCast, Real.rpow_natCast]
    calc K * (((x' (Fin.last e) : ℤ) : ℝ) ^ (e + 1))⁻¹
        ≤ K * (Real.sqrt ((e : ℝ) + 1) ^ (e + 1) * (zdNorm x ^ (e + 1))⁻¹) := by gcongr
      _ = _ := by ring

/-- **`t.greenasymp`, `d = e + 1 ≥ 3`, assembly**: given `eq:continuum-partial-integral` (`GreenContinuum.continuum_partial_integral`) as the hypothesis `hcont`,
`|𝒢(x) - a_d |x|^{2-d}| ≤ C |x|^{-d}` for `|x| ≥ R` (book 2323-2335 with 2236-2245). -/
theorem greenasymp_ge_three_of_continuum (e : ℕ) (he : 2 ≤ e)
    (hcont : ∀ (u : EuclideanSpace ℝ (Fin e)) (m : ℝ), 0 < m →
      greenConstAd (e + 1) * (‖u‖ ^ 2 + m ^ 2) ^ ((2 - ((e + 1 : ℕ) : ℝ)) / 2) =
        1 / (2 * (2 * Real.pi) ^ e) *
          ∫ θ : EuclideanSpace ℝ (Fin e), Real.exp (-m * ‖θ‖) * Real.cos (inner ℝ u θ) / ‖θ‖) :
    ∃ C R : ℝ, ∀ x : Fin (e + 1) → ℤ, R ≤ zdNorm x →
      |zdGreen (e + 1) x - greenConstAd (e + 1) * zdNorm x ^ (2 - ((e + 1 : ℕ) : ℝ))| ≤
        C * zdNorm x ^ (-((e + 1 : ℕ) : ℝ)) := by
  obtain ⟨K, hK, h⟩ := green_sub_continuum_le_norm e he
  refine ⟨K, 1, fun x hx => ?_⟩
  obtain ⟨u, m, hm1, hn, hb⟩ := h x hx
  have hm0 : 0 < m := by linarith
  have hN : 0 ≤ zdNorm x := by linarith
  have e2 : (zdNorm x ^ 2) ^ ((2 - ((e + 1 : ℕ) : ℝ)) / 2) = zdNorm x ^ (2 - ((e + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
    congr 1
    push_cast
    ring
  have e1 : greenConstAd (e + 1) * zdNorm x ^ (2 - ((e + 1 : ℕ) : ℝ)) =
      1 / (2 * (2 * Real.pi) ^ e) *
        ∫ θ : EuclideanSpace ℝ (Fin e), Real.exp (-m * ‖θ‖) * Real.cos (inner ℝ u θ) / ‖θ‖ := by
    rw [← hcont u m hm0, hn, e2]
  rw [e1]
  exact hb

end LaplacianGrowth.GreenAsymptotics
