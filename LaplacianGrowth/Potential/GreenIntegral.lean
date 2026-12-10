import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.FirstDifferences
import LaplacianGrowth.Lattice.Properties
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# `l.green-integral`: the functions `e^{-|m| γ(θ)} cos(u · θ)` (`chapter-discrete-potential-theory.tex`, lines 2152-2235)

First step of the book's proof (lines 2203-2210): for `x = (u, m) ∈ ℤ^{d-1} × ℤ` and `cosh γ = 1 + ∑_j (1 - cos θ_j)`, the function `f(u, m) = e^{-|m| γ} cos(u · θ)` has
`Δ^∙ f = 0` off the set `m = 0` (the second difference in `m` cancels the sum of the second differences in `u`) and `Δ^∙ f = -2 sinh γ cos(u · θ)` on it
(`2 e^{-γ} - 2 cosh γ = -2 sinh γ`).
-/

namespace LaplacianGrowth.GreenIntegral

open LaplacianGrowth

/-- The second difference in `m` of `m ↦ e^{-|m| γ}` (book lines 2209-2210: `2 e^{-γ} - 2 cosh γ` at `m = 0`, and `e^{-|m|γ}(e^γ + e^{-γ} - 2)` away from it). -/
theorem exp_abs_second (m : ℤ) (γ : ℝ) :
    Real.exp (-(|((m + 1 : ℤ) : ℝ)|) * γ) + Real.exp (-(|((m - 1 : ℤ) : ℝ)|) * γ) - 2 * Real.exp (-(|(m : ℝ)|) * γ) =
      if m = 0 then 2 * Real.exp (-γ) - 2 else Real.exp (-(|(m : ℝ)|) * γ) * (Real.exp γ + Real.exp (-γ) - 2) := by
  have hexp : ∀ a b : ℝ, Real.exp (a + b) = Real.exp a * Real.exp b := fun a b => Real.exp_add a b
  by_cases h0 : m = 0
  · subst h0
    simp
    ring_nf
  · rw [if_neg h0]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hr : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      push_cast
      rw [abs_of_nonpos (by linarith : (m : ℝ) + 1 ≤ 0), abs_of_nonpos (by linarith : (m : ℝ) - 1 ≤ 0),
        abs_of_nonpos (by linarith : (m : ℝ) ≤ 0)]
      have e1 : -(-((m : ℝ) + 1)) * γ = (m : ℝ) * γ + γ := by ring
      have e2 : -(-((m : ℝ) - 1)) * γ = (m : ℝ) * γ + -γ := by ring
      have e0 : -(-(m : ℝ)) * γ = (m : ℝ) * γ := by ring
      rw [e1, e2, e0, hexp, hexp]
      ring
    · have hr : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      push_cast
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1), abs_of_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ) - 1),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ))]
      have e1 : -((m : ℝ) + 1) * γ = -(m : ℝ) * γ + -γ := by ring
      have e2 : -((m : ℝ) - 1) * γ = -(m : ℝ) * γ + γ := by ring
      rw [e1, e2, hexp, hexp]
      ring

/-- The discrete Laplacian of `f_θ(u, m) = e^{-|m| γ} cos(u · θ)` on `ℤ^{e+1}` (book lines 2203-2210):
`Δ^∙ f_θ = -2 sinh γ · cos(u · θ) · 1{m = 0}`. -/
theorem laplacian_f (e : ℕ) (θ : Fin e → ℝ) (γ : ℝ) (hγ : Real.cosh γ = 1 + ∑ j, (1 - Real.cos (θ j))) (x : Fin (e + 1) → ℤ) :
    (zd (e + 1)).laplacian
        (fun y => Real.exp (-(|(y (Fin.last e) : ℝ)|) * γ) * Real.cos (∑ j, (y (Fin.castSucc j) : ℝ) * θ j)) x =
      if x (Fin.last e) = 0 then -2 * Real.sinh γ * Real.cos (∑ j, (x (Fin.castSucc j) : ℝ) * θ j) else 0 := by
  rw [zd_laplacian_apply, Fin.sum_univ_castSucc]
  set S : ℝ := ∑ j, (x (Fin.castSucc j) : ℝ) * θ j with hS
  set m : ℤ := x (Fin.last e) with hm
  -- the `e` horizontal directions
  have hu : ∀ j : Fin e, ∑ k, (((x + Pi.single (Fin.castSucc j) 1 : Fin (e + 1) → ℤ) (Fin.castSucc k) : ℤ) : ℝ) * θ k = S + θ j := by
    intro j
    simp only [Pi.add_apply, Pi.single_apply, Fin.castSucc_inj, Int.cast_add, add_mul, Finset.sum_add_distrib]
    simp [hS]
  have hd : ∀ j : Fin e, ∑ k, (((x - Pi.single (Fin.castSucc j) 1 : Fin (e + 1) → ℤ) (Fin.castSucc k) : ℤ) : ℝ) * θ k = S - θ j := by
    intro j
    simp only [Pi.sub_apply, Pi.single_apply, Fin.castSucc_inj, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    simp [hS]
  have hl1 : ∀ j : Fin e, ((x + Pi.single (Fin.castSucc j) 1 : Fin (e + 1) → ℤ) (Fin.last e)) = m := fun j => by
    simp [(Fin.castSucc_lt_last j).ne', hm]
  have hl2 : ∀ j : Fin e, ((x - Pi.single (Fin.castSucc j) 1 : Fin (e + 1) → ℤ) (Fin.last e)) = m := fun j => by
    simp [(Fin.castSucc_lt_last j).ne', hm]
  -- the vertical direction
  have hv1 : ∑ k, (((x + Pi.single (Fin.last e) 1 : Fin (e + 1) → ℤ) (Fin.castSucc k) : ℤ) : ℝ) * θ k = S := by
    simp [(Fin.castSucc_lt_last _).ne, hS]
  have hv2 : ∑ k, (((x - Pi.single (Fin.last e) 1 : Fin (e + 1) → ℤ) (Fin.castSucc k) : ℤ) : ℝ) * θ k = S := by
    simp [(Fin.castSucc_lt_last _).ne, hS]
  have hl3 : ((x + Pi.single (Fin.last e) 1 : Fin (e + 1) → ℤ) (Fin.last e)) = m + 1 := by simp [hm]
  have hl4 : ((x - Pi.single (Fin.last e) 1 : Fin (e + 1) → ℤ) (Fin.last e)) = m - 1 := by simp [hm]
  simp only [hu, hd, hl1, hl2, hv1, hv2, hl3, hl4]
  have hsec := exp_abs_second m γ
  have hcs : ∀ j : Fin e, Real.cos (S + θ j) + Real.cos (S - θ j) = 2 * Real.cos S * Real.cos (θ j) := fun j => by
    rw [Real.cos_add, Real.cos_sub]; ring
  have hsum : ∑ j : Fin e, (Real.exp (-(|(m : ℝ)|) * γ) * Real.cos (S + θ j) + Real.exp (-(|(m : ℝ)|) * γ) * Real.cos (S - θ j) -
      2 * (Real.exp (-(|(m : ℝ)|) * γ) * Real.cos S)) =
      Real.exp (-(|(m : ℝ)|) * γ) * Real.cos S * (-2 * (Real.cosh γ - 1)) := by
    have : ∀ j : Fin e, Real.exp (-(|(m : ℝ)|) * γ) * Real.cos (S + θ j) + Real.exp (-(|(m : ℝ)|) * γ) * Real.cos (S - θ j) -
        2 * (Real.exp (-(|(m : ℝ)|) * γ) * Real.cos S) =
        Real.exp (-(|(m : ℝ)|) * γ) * Real.cos S * (-2 * (1 - Real.cos (θ j))) := fun j => by
      have := hcs j
      linear_combination Real.exp (-(|(m : ℝ)|) * γ) * this
    have hc : ∑ j, (1 - Real.cos (θ j)) = Real.cosh γ - 1 := by linarith
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, ← Finset.mul_sum, hc]
  rw [hsum]
  have hv : Real.exp (-(|((m + 1 : ℤ) : ℝ)|) * γ) * Real.cos S + Real.exp (-(|((m - 1 : ℤ) : ℝ)|) * γ) * Real.cos S -
      2 * (Real.exp (-(|(m : ℝ)|) * γ) * Real.cos S) =
      Real.cos S * (Real.exp (-(|((m + 1 : ℤ) : ℝ)|) * γ) + Real.exp (-(|((m - 1 : ℤ) : ℝ)|) * γ) - 2 * Real.exp (-(|(m : ℝ)|) * γ)) := by ring
  rw [hv, hsec]
  by_cases h : m = 0
  · rw [if_pos h, if_pos h, h]
    simp only [Int.cast_zero, abs_zero, neg_zero, zero_mul, Real.exp_zero, one_mul]
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  · rw [if_neg h, if_neg h]
    rw [Real.cosh_eq]
    ring

/-! ### Integrability of `1 / sinh γ(θ)` (book lines 2210-2213: "since `γ(θ) ∼ |θ|` at zero, the integral defines a bounded function when `d ≥ 3`") -/

section Integrability

open MeasureTheory Set

/-- `1/|θ|` is locally integrable on `ℝ^e` for `e ≥ 2` (polar coordinates: `r^{e-1} r^{-1} = r^{e-2}` is integrable at `0`). -/
theorem integrableOn_inv_norm (e : ℕ) (he : 2 ≤ e) (r : ℝ) :
    IntegrableOn (fun θ : Fin e → ℝ => ‖θ‖⁻¹) (Metric.ball 0 r) := by
  haveI : Nonempty (Fin e) := ⟨⟨0, by omega⟩⟩
  haveI : Nontrivial (Fin e → ℝ) := inferInstance
  have h := (integrableOn_fun_norm_addHaar (E := Fin e → ℝ) volume (f := fun y : ℝ => y⁻¹) (r := r)).2
  have hfin : Module.finrank ℝ (Fin e → ℝ) = e := by simp
  refine h ?_
  rw [hfin]
  have : IntegrableOn (fun y : ℝ => y ^ (e - 2)) (Ioo 0 r) := by
    refine (Continuous.integrableOn_Icc (a := 0) (b := |r|) (by fun_prop)).mono_set ?_
    intro y hy
    exact ⟨hy.1.le, hy.2.le.trans (le_abs_self r)⟩
  refine this.congr_fun (fun y hy => ?_) measurableSet_Ioo
  have hy0 : y ≠ 0 := hy.1.ne'
  simp only [smul_eq_mul]
  rw [show e - 1 = (e - 2) + 1 by omega, pow_succ]
  field_simp

/-- `1 - cos t ≥ 2 t² / π²` for `|t| ≤ π` (`1 - cos t = 2 sin²(t/2)` and `sin x ≥ 2x/π` on `[0, π/2]`). -/
theorem one_sub_cos_ge (t : ℝ) (ht : |t| ≤ Real.pi) : 2 * t ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos t := by
  have hπ := Real.pi_pos
  have hc : 1 - Real.cos t = 2 * Real.sin (|t| / 2) ^ 2 := by
    have h2 : Real.cos |t| = Real.cos t := Real.cos_abs t
    have := Real.sin_sq_add_cos_sq (|t| / 2)
    have h3 : Real.cos |t| = 2 * Real.cos (|t| / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; congr 1; ring
    rw [← h2, h3]; nlinarith
  have hs : 2 / Real.pi * (|t| / 2) ≤ Real.sin (|t| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h0 : 0 ≤ 2 / Real.pi * (|t| / 2) := by positivity
  rw [hc]
  have := pow_le_pow_left₀ h0 hs 2
  have e : (2 / Real.pi * (|t| / 2)) ^ 2 = t ^ 2 / Real.pi ^ 2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]; field_simp
  rw [e] at this
  calc 2 * t ^ 2 / Real.pi ^ 2 = 2 * (t ^ 2 / Real.pi ^ 2) := by ring
    _ ≤ _ := by linarith

/-- The quantity `1 + ∑_j (1 - cos θ_j) - 1`. -/
noncomputable def lam {e : ℕ} (θ : Fin e → ℝ) : ℝ := ∑ j, (1 - Real.cos (θ j))

theorem lam_nonneg {e : ℕ} (θ : Fin e → ℝ) : 0 ≤ lam θ :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.2 (Real.cos_le_one _)

/-- `|θ|² ≤ (π²/2) λ(θ)` on the cube (book: `γ(θ) ≥ c |θ|`). -/
theorem norm_sq_le_lam {e : ℕ} (θ : Fin e → ℝ) (hθ : ∀ j, |θ j| ≤ Real.pi) : ‖θ‖ ^ 2 ≤ Real.pi ^ 2 / 2 * lam θ := by
  have hπ := Real.pi_pos
  have hn : ‖θ‖ ≤ Real.sqrt (Real.pi ^ 2 / 2 * lam θ) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    have h1 := one_sub_cos_ge (θ j) (hθ j)
    have h2 : 1 - Real.cos (θ j) ≤ lam θ :=
      Finset.single_le_sum (f := fun j => 1 - Real.cos (θ j)) (fun j _ => sub_nonneg.2 (Real.cos_le_one _)) (Finset.mem_univ j)
    have : 2 * θ j ^ 2 / Real.pi ^ 2 ≤ lam θ := h1.trans h2
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  calc ‖θ‖ ^ 2 ≤ Real.sqrt (Real.pi ^ 2 / 2 * lam θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = _ := Real.sq_sqrt (mul_nonneg (by positivity) (lam_nonneg θ))

/-- On the cube, `1/sqrt(λ(λ+2)) ≤ (π/2) / |θ|`. -/
theorem inv_sqrt_le {e : ℕ} (θ : Fin e → ℝ) (hθ : ∀ j, |θ j| ≤ Real.pi) :
    1 / Real.sqrt (lam θ * (lam θ + 2)) ≤ Real.pi / 2 * ‖θ‖⁻¹ := by
  have hπ := Real.pi_pos
  have hl := lam_nonneg θ
  rcases eq_or_lt_of_le (norm_nonneg θ) with h0 | hpos
  · rw [← h0]
    have : θ = 0 := norm_eq_zero.1 h0.symm
    subst this
    simp [lam]
  · have h1 := norm_sq_le_lam θ hθ
    have h2 : 2 * ‖θ‖ / Real.pi ≤ Real.sqrt (lam θ * (lam θ + 2)) := by
      apply Real.le_sqrt_of_sq_le
      have : (2 * ‖θ‖ / Real.pi) ^ 2 = 4 * ‖θ‖ ^ 2 / Real.pi ^ 2 := by field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]
      nlinarith
    have hp : 0 < 2 * ‖θ‖ / Real.pi := by positivity
    calc 1 / Real.sqrt (lam θ * (lam θ + 2)) ≤ 1 / (2 * ‖θ‖ / Real.pi) := one_div_le_one_div_of_le hp h2
      _ = Real.pi / 2 * ‖θ‖⁻¹ := by field_simp

/-- `1 / sinh γ(θ) = 1/sqrt(λ(λ+2))` for the nonnegative `γ` with `cosh γ = 1 + λ`. -/
theorem inv_sinh_eq {e : ℕ} (θ : Fin e → ℝ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ : Real.cosh γ = 1 + lam θ) :
    1 / Real.sinh γ = 1 / Real.sqrt (lam θ * (lam θ + 2)) := by
  congr 1
  have h := Real.sinh_sq γ
  rw [hγ] at h
  have hs : 0 ≤ Real.sinh γ := Real.sinh_nonneg_iff.2 hγ0
  rw [← Real.sqrt_sq hs, h]
  congr 1; ring

/-- **Integrability of `1/sinh γ(θ)`** over the cube `[-π, π]^e`, `e ≥ 2` (book lines 2210-2213). -/
theorem integrableOn_inv_sinh (e : ℕ) (he : 2 ≤ e) (γ : (Fin e → ℝ) → ℝ)
    (hγ : ∀ θ, 0 ≤ γ θ ∧ Real.cosh (γ θ) = 1 + ∑ j, (1 - Real.cos (θ j))) :
    IntegrableOn (fun θ => 1 / Real.sinh (γ θ)) (Set.pi Set.univ (fun _ : Fin e => Set.Icc (-Real.pi) Real.pi)) := by
  have hπ := Real.pi_pos
  have hcube : Set.pi Set.univ (fun _ : Fin e => Set.Icc (-Real.pi) Real.pi) ⊆ Metric.ball (0 : Fin e → ℝ) (Real.pi + 1) := by
    intro θ hθ
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith)]
    intro j
    have := hθ j (Set.mem_univ j)
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [this.1, this.2]
  have h1 : IntegrableOn (fun θ : Fin e → ℝ => Real.pi / 2 * ‖θ‖⁻¹) (Metric.ball (0 : Fin e → ℝ) (Real.pi + 1)) :=
    (integrableOn_inv_norm e he (Real.pi + 1)).const_mul (Real.pi / 2)
  have hint : IntegrableOn (fun θ : Fin e → ℝ => Real.pi / 2 * ‖θ‖⁻¹) (Set.pi Set.univ (fun _ : Fin e => Set.Icc (-Real.pi) Real.pi)) :=
    h1.mono_set hcube
  have heq : ∀ θ, 1 / Real.sinh (γ θ) = 1 / Real.sqrt (lam θ * (lam θ + 2)) := fun θ =>
    inv_sinh_eq θ (γ θ) (hγ θ).1 (hγ θ).2
  simp_rw [heq]
  refine Integrable.mono' hint ?_ ?_
  · have : Measurable fun θ : Fin e → ℝ => 1 / Real.sqrt (lam θ * (lam θ + 2)) := by
      unfold lam; fun_prop
    exact this.aestronglyMeasurable
  · refine (ae_restrict_iff' (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc)).2 (Filter.Eventually.of_forall fun θ hθ => ?_)
    have hθ' : ∀ j, |θ j| ≤ Real.pi := fun j => abs_le.2 ⟨(hθ j (Set.mem_univ j)).1, (hθ j (Set.mem_univ j)).2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := lam_nonneg θ; positivity)]
    exact inv_sqrt_le θ hθ'

end Integrability

/-! ### Cosine orthogonality (book lines 2213-2214: "using cosine orthogonality") -/

section Orthogonality

open MeasureTheory Set

/-- `∫_{-π}^{π} e^{i k t} dt = 2π · 1{k = 0}` for an integer `k`. -/
theorem integral_exp_Icc (k : ℤ) :
    ∫ t in Icc (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) = if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hk : k = 0
  · subst hk
    simp [two_mul]
  · rw [if_neg hk]
    have hc : ((k : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have e : ∀ t : ℝ, (k : ℂ) * (t : ℂ) * Complex.I = ((k : ℂ) * Complex.I) * (t : ℂ) := fun t => by ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (((k : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((k : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ)) := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      calc Complex.exp (((k : ℂ) * Complex.I) * (Real.pi : ℂ))
          = Complex.exp (((k : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ)) * Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
        _ = _ := by rw [this, mul_one]
    rw [h2, sub_self, zero_div]

/-- Cosine orthogonality on the cube: `∫_{[-π,π]^e} cos(u · θ) dθ = (2π)^e · 1{u = 0}`. -/
theorem integral_cos_cube (e : ℕ) (u : Fin e → ℤ) :
    ∫ θ in Set.pi Set.univ (fun _ : Fin e => Icc (-Real.pi) Real.pi), Real.cos (∑ j, (u j : ℝ) * θ j) =
      if (∀ j, u j = 0) then (2 * Real.pi) ^ e else 0 := by
  have hpi := Real.pi_pos
  set cube : Set (Fin e → ℝ) := Set.pi Set.univ (fun _ : Fin e => Icc (-Real.pi) Real.pi) with hcube
  have hcont : Continuous fun θ : Fin e → ℝ => ∏ j, Complex.exp ((u j : ℂ) * (θ j : ℂ) * Complex.I) := by fun_prop
  have hint : IntegrableOn (fun θ : Fin e → ℝ => ∏ j, Complex.exp ((u j : ℂ) * (θ j : ℂ) * Complex.I)) cube :=
    hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hre : ∀ θ : Fin e → ℝ, Real.cos (∑ j, (u j : ℝ) * θ j) =
      Complex.reCLM (∏ j, Complex.exp ((u j : ℂ) * (θ j : ℂ) * Complex.I)) := by
    intro θ
    rw [← Complex.exp_sum, Complex.reCLM_apply]
    have : ∑ j, (u j : ℂ) * (θ j : ℂ) * Complex.I = ((∑ j, (u j : ℝ) * θ j : ℝ) : ℂ) * Complex.I := by
      push_cast; rw [Finset.sum_mul]
    rw [this, Complex.exp_ofReal_mul_I_re]
  simp_rw [hre]
  rw [ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  have hrestr : (volume : Measure (Fin e → ℝ)).restrict cube = Measure.pi (fun _ : Fin e => volume.restrict (Icc (-Real.pi) Real.pi)) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin e => (volume : Measure ℝ)) _
  rw [hrestr, integral_fintype_prod_eq_prod (f := fun j (t : ℝ) => Complex.exp ((u j : ℂ) * (t : ℂ) * Complex.I))]
  simp_rw [integral_exp_Icc]
  by_cases h : ∀ j, u j = 0
  · rw [if_pos h]
    simp only [h, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Complex.reCLM_apply]
    have : ((2 * Real.pi : ℂ)) ^ e = (((2 * Real.pi) ^ e : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    simp

end Orthogonality

/-! ### The integral `G` and its Laplacian (book lines 2213-2214) -/

section Gint

open MeasureTheory Set

/-- The cube `[-π, π]^e`. -/
abbrev cube (e : ℕ) : Set (Fin e → ℝ) := Set.pi Set.univ (fun _ : Fin e => Icc (-Real.pi) Real.pi)

/-- The integral of the book's `eq:green-partial-integral`, for `x = (u, m) ∈ ℤ^e × ℤ` and a function `γ` with `cosh γ(θ) = 1 + ∑_j (1 - cos θ_j)`. -/
noncomputable def Gint (e : ℕ) (γ : (Fin e → ℝ) → ℝ) (x : Fin (e + 1) → ℤ) : ℝ :=
  1 / (2 * (2 * Real.pi) ^ e) *
    ∫ θ in cube e, Real.exp (-(|(x (Fin.last e) : ℝ)|) * γ θ) * Real.cos (∑ j, (x (Fin.castSucc j) : ℝ) * θ j) / Real.sinh (γ θ)

/-- `γ(θ) = log(1 + λ + sqrt(λ(λ+2)))`, in particular `γ` is measurable. -/
theorem gamma_eq {e : ℕ} (θ : Fin e → ℝ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ : Real.cosh γ = 1 + lam θ) :
    γ = Real.log (1 + lam θ + Real.sqrt (lam θ * (lam θ + 2))) := by
  have hs : Real.sinh γ = Real.sqrt (lam θ * (lam θ + 2)) := by
    have h := Real.sinh_sq γ
    rw [hγ] at h
    rw [← Real.sqrt_sq (Real.sinh_nonneg_iff.2 hγ0), h]
    congr 1; ring
  rw [← hs, ← hγ, Real.cosh_add_sinh, Real.log_exp]

theorem measurable_gamma (e : ℕ) (γ : (Fin e → ℝ) → ℝ)
    (hγ : ∀ θ, 0 ≤ γ θ ∧ Real.cosh (γ θ) = 1 + ∑ j, (1 - Real.cos (θ j))) : Measurable γ := by
  have : γ = fun θ => Real.log (1 + lam θ + Real.sqrt (lam θ * (lam θ + 2))) :=
    funext fun θ => gamma_eq θ (γ θ) (hγ θ).1 (hγ θ).2
  rw [this]
  unfold lam
  fun_prop

/-- The integrand `e^{-|m| γ(θ)} cos(u · θ) / sinh γ(θ)` of `Gint` for the site `y`. -/
noncomputable def Fint (e : ℕ) (γ : (Fin e → ℝ) → ℝ) (y : Fin (e + 1) → ℤ) (θ : Fin e → ℝ) : ℝ :=
  Real.exp (-(|(y (Fin.last e) : ℝ)|) * γ θ) * Real.cos (∑ j, (y (Fin.castSucc j) : ℝ) * θ j) / Real.sinh (γ θ)

theorem integrableOn_Fint (e : ℕ) (he : 2 ≤ e) (γ : (Fin e → ℝ) → ℝ)
    (hγ : ∀ θ, 0 ≤ γ θ ∧ Real.cosh (γ θ) = 1 + ∑ j, (1 - Real.cos (θ j))) (y : Fin (e + 1) → ℤ) :
    IntegrableOn (Fint e γ y) (cube e) := by
  have hm := measurable_gamma e γ hγ
  refine Integrable.mono' (integrableOn_inv_sinh e he γ hγ) ?_ ?_
  · have : Measurable (Fint e γ y) := by unfold Fint; fun_prop
    exact this.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ => ?_
    unfold Fint
    have hs : 0 ≤ Real.sinh (γ θ) := Real.sinh_nonneg_iff.2 (hγ θ).1
    have h1 : |Real.exp (-(|(y (Fin.last e) : ℝ)|) * γ θ)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by simp) (hγ θ).1)
    have h2 := Real.abs_cos_le_one (∑ j, (y (Fin.castSucc j) : ℝ) * θ j)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hs, abs_mul, one_div]
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hs) (mul_le_one₀ h1 (abs_nonneg _) h2)

end Gint

section LapG

open MeasureTheory Set

/-- **`Δ^∙ G = -δ_0`** (book lines 2213-2214): apply `Δ^∙` under the integral, use `laplacian_f` and cosine orthogonality. -/
theorem laplacian_Gint (e : ℕ) (he : 2 ≤ e) (γ : (Fin e → ℝ) → ℝ)
    (hγ : ∀ θ, 0 ≤ γ θ ∧ Real.cosh (γ θ) = 1 + ∑ j, (1 - Real.cos (θ j))) (x : Fin (e + 1) → ℤ) :
    (zd (e + 1)).laplacian (Gint e γ) x = -(if x = 0 then 1 else 0) := by
  have hI := integrableOn_Fint e he γ hγ
  have hcube : MeasurableSet (cube e) := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Icc
  rw [zd_laplacian_apply]
  have hG : ∀ y, Gint e γ y = 1 / (2 * (2 * Real.pi) ^ e) * ∫ θ in cube e, Fint e γ y θ := fun y => rfl
  simp_rw [hG]
  have hint : ∀ i : Fin (e + 1), IntegrableOn
      (fun θ => Fint e γ (x + Pi.single i 1) θ + Fint e γ (x - Pi.single i 1) θ - 2 * Fint e γ x θ) (cube e) :=
    fun i => ((hI _).add (hI _)).sub ((hI x).const_mul 2)
  have hsum : ∑ i : Fin (e + 1), (1 / (2 * (2 * Real.pi) ^ e) * (∫ θ in cube e, Fint e γ (x + Pi.single i 1) θ) +
        1 / (2 * (2 * Real.pi) ^ e) * (∫ θ in cube e, Fint e γ (x - Pi.single i 1) θ) -
        2 * (1 / (2 * (2 * Real.pi) ^ e) * (∫ θ in cube e, Fint e γ x θ))) =
      1 / (2 * (2 * Real.pi) ^ e) * ∫ θ in cube e, ∑ i : Fin (e + 1),
        (Fint e γ (x + Pi.single i 1) θ + Fint e γ (x - Pi.single i 1) θ - 2 * Fint e γ x θ) := by
    rw [integral_finsetSum _ (fun i _ => hint i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∫ θ in cube e, (Fint e γ (x + Pi.single i 1) θ + Fint e γ (x - Pi.single i 1) θ - 2 * Fint e γ x θ) =
        (∫ θ in cube e, Fint e γ (x + Pi.single i 1) θ) + (∫ θ in cube e, Fint e γ (x - Pi.single i 1) θ) -
          2 * ∫ θ in cube e, Fint e γ x θ := by
      have hA : IntegrableOn (fun θ => Fint e γ (x + Pi.single i 1) θ + Fint e γ (x - Pi.single i 1) θ) (cube e) := (hI _).add (hI _)
      have hB : IntegrableOn (fun θ => 2 * Fint e γ x θ) (cube e) := (hI x).const_mul 2
      rw [integral_sub hA hB, integral_add (hI _) (hI _), integral_const_mul]
    rw [h1]
    ring
  rw [hsum]
  have hae : ∀ᵐ θ ∂(volume.restrict (cube e)), ∑ i : Fin (e + 1),
        (Fint e γ (x + Pi.single i 1) θ + Fint e γ (x - Pi.single i 1) θ - 2 * Fint e γ x θ) =
      if x (Fin.last e) = 0 then -2 * Real.cos (∑ j, (x (Fin.castSucc j) : ℝ) * θ j) else 0 := by
    have hne : ∀ᵐ θ : Fin e → ℝ, θ ≠ 0 := by
      haveI : Nonempty (Fin e) := ⟨⟨0, by omega⟩⟩
      simp only [ae_iff, not_not]
      exact measure_singleton 0
    refine ((ae_restrict_of_ae hne).and ((ae_restrict_iff' hcube).2 (Filter.Eventually.of_forall fun θ hθ => hθ))).mono ?_
    rintro θ ⟨hθ0, hθ⟩
    have hθ' : ∀ j, |θ j| ≤ Real.pi := fun j => abs_le.2 ⟨(hθ j (Set.mem_univ j)).1, (hθ j (Set.mem_univ j)).2⟩
    have hlam : 0 < lam θ := by
      rcases eq_or_lt_of_le (lam_nonneg θ) with h0 | h0
      · exfalso
        have := norm_sq_le_lam θ hθ'
        rw [← h0, mul_zero] at this
        exact hθ0 (norm_eq_zero.1 (by nlinarith [norm_nonneg θ]))
      · exact h0
    have hsinh : 0 < Real.sinh (γ θ) := by
      rw [← one_div_pos, inv_sinh_eq θ (γ θ) (hγ θ).1 (hγ θ).2]
      positivity
    have hl := laplacian_f e θ (γ θ) (hγ θ).2 x
    rw [zd_laplacian_apply] at hl
    have : ∑ i : Fin (e + 1), (Fint e γ (x + Pi.single i 1) θ + Fint e γ (x - Pi.single i 1) θ - 2 * Fint e γ x θ) =
        (∑ i : Fin (e + 1), (Real.exp (-(|((x + Pi.single i 1 : Fin (e + 1) → ℤ) (Fin.last e) : ℝ)|) * γ θ) *
            Real.cos (∑ j, (((x + Pi.single i 1 : Fin (e + 1) → ℤ) (Fin.castSucc j) : ℤ) : ℝ) * θ j) +
          Real.exp (-(|((x - Pi.single i 1 : Fin (e + 1) → ℤ) (Fin.last e) : ℝ)|) * γ θ) *
            Real.cos (∑ j, (((x - Pi.single i 1 : Fin (e + 1) → ℤ) (Fin.castSucc j) : ℤ) : ℝ) * θ j) -
          2 * (Real.exp (-(|(x (Fin.last e) : ℝ)|) * γ θ) * Real.cos (∑ j, (x (Fin.castSucc j) : ℝ) * θ j)))) / Real.sinh (γ θ) := by
      unfold Fint
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, hl]
    split_ifs
    · field_simp
    · simp
  rw [integral_congr_ae hae]
  have hx0 : x = 0 ↔ x (Fin.last e) = 0 ∧ ∀ j, x (Fin.castSucc j) = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact h1
      · exact h2 j
  by_cases hm : x (Fin.last e) = 0
  · simp only [if_pos hm]
    have hc := integral_cos_cube e (fun j => x (Fin.castSucc j))
    have hpi : (2 * Real.pi) ^ e ≠ 0 := by have := Real.pi_pos; positivity
    rw [integral_const_mul (-2)]
    rw [hc]
    by_cases hu : ∀ j, x (Fin.castSucc j) = 0
    · rw [if_pos hu, if_pos (hx0.2 ⟨hm, hu⟩)]
      field_simp
    · rw [if_neg hu, if_neg (fun h => hu (hx0.1 h).2)]
      simp
  · simp only [if_neg hm]
    rw [if_neg (fun h => hm (hx0.1 h).1)]
    simp

end LapG

section BoundedG

open MeasureTheory Set Filter Topology

theorem abs_Fint_le (e : ℕ) (γ : (Fin e → ℝ) → ℝ)
    (hγ : ∀ θ, 0 ≤ γ θ ∧ Real.cosh (γ θ) = 1 + ∑ j, (1 - Real.cos (θ j))) (y : Fin (e + 1) → ℤ) (θ : Fin e → ℝ) :
    |Fint e γ y θ| ≤ 1 / Real.sinh (γ θ) := by
  unfold Fint
  have hs : 0 ≤ Real.sinh (γ θ) := Real.sinh_nonneg_iff.2 (hγ θ).1
  have h1 : |Real.exp (-(|(y (Fin.last e) : ℝ)|) * γ θ)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by simp) (hγ θ).1)
  have h2 := Real.abs_cos_le_one (∑ j, (y (Fin.castSucc j) : ℝ) * θ j)
  rw [abs_div, abs_of_nonneg hs, abs_mul, one_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 hs) (mul_le_one₀ h1 (abs_nonneg _) h2)

/-- `G` is bounded (book lines 2210-2213: "the integral defines a bounded function"). -/
theorem Gint_bounded (e : ℕ) (he : 2 ≤ e) (γ : (Fin e → ℝ) → ℝ)
    (hγ : ∀ θ, 0 ≤ γ θ ∧ Real.cosh (γ θ) = 1 + ∑ j, (1 - Real.cos (θ j))) :
    ∃ C : ℝ, ∀ x, |Gint e γ x| ≤ C := by
  refine ⟨1 / (2 * (2 * Real.pi) ^ e) * ∫ θ in cube e, 1 / Real.sinh (γ θ), fun x => ?_⟩
  have hpi := Real.pi_pos
  have hG : Gint e γ x = 1 / (2 * (2 * Real.pi) ^ e) * ∫ θ in cube e, Fint e γ x θ := rfl
  rw [hG, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := norm_integral_le_of_norm_le (μ := volume.restrict (cube e)) (f := Fint e γ x) (integrableOn_inv_sinh e he γ hγ)
    (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact abs_Fint_le e γ hγ x θ)
  rwa [Real.norm_eq_abs] at this

theorem ae_pos_gamma (e : ℕ) (he : 2 ≤ e) (γ : (Fin e → ℝ) → ℝ)
    (hγ : ∀ θ, 0 ≤ γ θ ∧ Real.cosh (γ θ) = 1 + ∑ j, (1 - Real.cos (θ j))) :
    ∀ᵐ θ ∂(volume.restrict (cube e)), 0 < γ θ := by
  have hcube : MeasurableSet (cube e) := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Icc
  have hne : ∀ᵐ θ : Fin e → ℝ, θ ≠ 0 := by
    haveI : Nonempty (Fin e) := ⟨⟨0, by omega⟩⟩
    simp only [ae_iff, not_not]
    exact measure_singleton 0
  refine ((ae_restrict_of_ae hne).and ((ae_restrict_iff' hcube).2 (Filter.Eventually.of_forall fun θ hθ => hθ))).mono ?_
  rintro θ ⟨hθ0, hθ⟩
  have hθ' : ∀ j, |θ j| ≤ Real.pi := fun j => abs_le.2 ⟨(hθ j (Set.mem_univ j)).1, (hθ j (Set.mem_univ j)).2⟩
  have hlam : 0 < lam θ := by
    rcases eq_or_lt_of_le (lam_nonneg θ) with h0 | h0
    · exfalso
      have := norm_sq_le_lam θ hθ'
      rw [← h0, mul_zero] at this
      exact hθ0 (norm_eq_zero.1 (by nlinarith [norm_nonneg θ]))
    · exact h0
  by_contra hneg
  have h0 : γ θ = 0 := le_antisymm (not_lt.1 hneg) (hγ θ).1
  have := (hγ θ).2
  rw [h0, Real.cosh_zero] at this
  have h2 : lam θ = 0 := by unfold lam; linarith
  linarith

/-- `G(0, m) → 0` as `m → ∞` (book lines 2216-2217: "for `G` use dominated convergence"). -/
theorem Gint_tendsto_zero (e : ℕ) (he : 2 ≤ e) (γ : (Fin e → ℝ) → ℝ)
    (hγ : ∀ θ, 0 ≤ γ θ ∧ Real.cosh (γ θ) = 1 + ∑ j, (1 - Real.cos (θ j))) :
    Tendsto (fun m : ℕ => Gint e γ (fun i => if i = Fin.last e then (m : ℤ) else 0)) atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  have hbound : ∀ m : ℕ, ∀ᵐ θ ∂(volume.restrict (cube e)),
      ‖Fint e γ (fun i => if i = Fin.last e then (m : ℤ) else 0) θ‖ ≤ 1 / Real.sinh (γ θ) := fun m =>
    Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact abs_Fint_le e γ hγ _ θ
  have hlim : ∀ᵐ θ ∂(volume.restrict (cube e)),
      Tendsto (fun m : ℕ => Fint e γ (fun i => if i = Fin.last e then (m : ℤ) else 0) θ) atTop (𝓝 0) := by
    filter_upwards [ae_pos_gamma e he γ hγ] with θ hγpos
    have hexp : Tendsto (fun m : ℕ => Real.exp (-(m : ℝ) * γ θ)) atTop (𝓝 0) := by
      have : Tendsto (fun m : ℕ => -(m : ℝ) * γ θ) atTop atBot := by
        refine tendsto_atBot.2 fun b => ?_
        filter_upwards [eventually_ge_atTop (⌈-b / γ θ⌉₊)] with m hm
        have h1 : -b / γ θ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
        rw [div_le_iff₀ hγpos] at h1
        nlinarith
      exact Real.tendsto_exp_atBot.comp this
    have := hexp.mul_const (Real.cos (∑ j, ((0 : ℤ) : ℝ) * θ j) / Real.sinh (γ θ))
    simp only [zero_mul, Int.cast_zero, Finset.sum_const_zero, Real.cos_zero, ] at this
    refine this.congr fun m => ?_
    unfold Fint
    have h0 : ∀ j : Fin e, ((((fun i : Fin (e + 1) => if i = Fin.last e then (m : ℤ) else 0) (Fin.castSucc j)) : ℤ) : ℝ) = 0 := fun j => by
      simp [(Fin.castSucc_lt_last j).ne]
    simp only [h0, zero_mul, Finset.sum_const_zero, Real.cos_zero, if_true, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
    ring_nf
  have hI := tendsto_integral_of_dominated_convergence (μ := volume.restrict (cube e))
    (F := fun (m : ℕ) θ => Fint e γ (fun i => if i = Fin.last e then (m : ℤ) else 0) θ) (f := fun _ => (0 : ℝ))
    (bound := fun θ => 1 / Real.sinh (γ θ))
    (fun m => (integrableOn_Fint e he γ hγ _).aestronglyMeasurable) (integrableOn_inv_sinh e he γ hγ) hbound hlim
  have hG : ∀ m : ℕ, Gint e γ (fun i => if i = Fin.last e then (m : ℤ) else 0) =
      1 / (2 * (2 * Real.pi) ^ e) * ∫ θ in cube e, Fint e γ (fun i => if i = Fin.last e then (m : ℤ) else 0) θ := fun m => rfl
  simp_rw [hG]
  have := hI.const_mul (1 / (2 * (2 * Real.pi) ^ e))
  rwa [integral_zero, mul_zero] at this

end BoundedG

section Assembly

open MeasureTheory Set Filter Topology

/-- The discrete Liouville theorem for bounded harmonic functions on `ℤ^{e+1}`, i.e. `t.polynomialgrowth` with `n = 1` (book lines 2215-2216; proved separately,
`PolynomialGrowth`): a bounded discrete harmonic function is constant. -/
def BoundedLiouville (d : ℕ) : Prop :=
  ∀ h : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian h x = 0) → (∃ C : ℝ, ∀ x, |h x| ≤ C) → ∃ c : ℝ, ∀ x, h x = c

/-- `l.green-integral` for `d = e + 1 ≥ 3` (book lines 2213-2219), given the bounded Liouville theorem: `G - 𝒢` is bounded and harmonic, hence constant, and the constant
is the limit along `(0, m)`, which is `0`. -/
theorem green_integral_of_liouville (e : ℕ) (he : 2 ≤ e) (hL : BoundedLiouville (e + 1)) (γ : (Fin e → ℝ) → ℝ)
    (hγ : ∀ θ, 0 ≤ γ θ ∧ Real.cosh (γ θ) = 1 + ∑ j, (1 - Real.cos (θ j))) (x : Fin (e + 1) → ℤ) :
    zdGreen (e + 1) x = Gint e γ x := by
  have hd3 : 3 ≤ e + 1 := by omega
  obtain ⟨hpos, ⟨C2, hC2⟩, hlim⟩ := KilledGreen.crude_potential (e + 1) hd3
  obtain ⟨C1, hC1⟩ := Gint_bounded e he γ hγ
  have hlap : ∀ y, (zd (e + 1)).laplacian (fun z => Gint e γ z - zdGreen (e + 1) z) y = 0 := by
    intro y
    have h1 := laplacian_Gint e he γ hγ y
    have h2 := KilledGreen.laplacian_zdGreen hd3 y
    rw [KilledGreen.laplacian_sub_apply (Gint e γ) (zdGreen (e + 1)) y, h1, h2]
    ring
  obtain ⟨c, hc⟩ := hL _ hlap ⟨C1 + C2, fun y => by
    have := hC1 y
    have := hC2 y
    have := hpos y
    rw [abs_le] at *
    constructor <;> linarith [abs_le.1 (hC1 y)]⟩
  have hc0 : c = 0 := by
    let pt : ℕ → Fin (e + 1) → ℤ := fun m i => if i = Fin.last e then (m : ℤ) else 0
    have hinj : Function.Injective pt := by
      intro a b hab
      have := congrFun hab (Fin.last e)
      simpa [pt] using this
    have htend : Tendsto pt atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
    have h1 : Tendsto (fun m => Gint e γ (pt m) - zdGreen (e + 1) (pt m)) atTop (𝓝 (0 - 0)) :=
      (Gint_tendsto_zero e he γ hγ).sub (hlim.comp htend)
    have h2 : Tendsto (fun m => Gint e γ (pt m) - zdGreen (e + 1) (pt m)) atTop (𝓝 c) :=
      tendsto_const_nhds.congr fun m => (hc (pt m)).symm
    simpa using tendsto_nhds_unique h2 h1
  have := hc x
  rw [hc0] at this
  linarith

end Assembly

/-! ### Dimension two: `a(n, m) = (1/2π) ∫_0^π (1 - e^{-|m|γ(t)} cos(nt)) / sinh γ(t) dt` (book lines 2221-2234) -/

section DimTwo

open MeasureTheory Set Filter Topology

/-- The numerator `1 - e^{-|m| γ(t)} cos(n t)` of the planar integrand. -/
noncomputable def Nn (γ : ℝ → ℝ) (n m : ℤ) (t : ℝ) : ℝ :=
  1 - Real.exp (-(|(m : ℝ)|) * γ t) * Real.cos ((n : ℝ) * t)

/-- The integral `A(n, m)` of the book's `eq:potential-partial-integral`. -/
noncomputable def Aint (γ : ℝ → ℝ) (n m : ℤ) : ℝ :=
  1 / (2 * Real.pi) * ∫ t in Icc 0 Real.pi, Nn γ n m t / Real.sinh (γ t)

/-- Half-angle identity: `sinh(γ/2) = sin(t/2)` when `cosh γ = 2 - cos t`, `γ ≥ 0`, `t ∈ [0, π]`. -/
theorem sinh_half_eq (γ : ℝ) (hγ0 : 0 ≤ γ) (t : ℝ) (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi)
    (hγ : Real.cosh γ = 2 - Real.cos t) : Real.sinh (γ / 2) = Real.sin (t / 2) := by
  have hπ := Real.pi_pos
  have h1 : Real.sinh (γ / 2) ^ 2 = Real.sin (t / 2) ^ 2 := by
    have hc := Real.cosh_sq (γ / 2)
    have hg : Real.cosh γ = Real.cosh (γ / 2) ^ 2 + Real.sinh (γ / 2) ^ 2 := by
      rw [← Real.cosh_two_mul]; congr 1; ring
    have h2 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have e : Real.cos t = Real.cos (2 * (t / 2)) := by congr 1; ring
      rw [e, Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq (t / 2)
      nlinarith
    nlinarith
  have hs0 : 0 ≤ Real.sinh (γ / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  have hs1 : 0 ≤ Real.sin (t / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  exact (sq_eq_sq₀ hs0 hs1).1 h1

/-- `γ(t) ≤ t` on `[0, π]`. -/
theorem gamma_le (γ : ℝ) (hγ0 : 0 ≤ γ) (t : ℝ) (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi)
    (hγ : Real.cosh γ = 2 - Real.cos t) : γ ≤ t := by
  have h := sinh_half_eq γ hγ0 t ht0 htπ hγ
  have h1 : γ / 2 ≤ Real.sinh (γ / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h2 : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
  linarith

/-- `sinh γ(t) ≥ 2t/π` on `[0, π]` (since `sinh(γ/2) = sin(t/2)` when `cosh γ = 2 - cos t`; book: "`sinh γ(t) ≥ c t`"). -/
theorem sinh_gamma_ge (γ : ℝ) (hγ0 : 0 ≤ γ) (t : ℝ) (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) (hγ : Real.cosh γ = 2 - Real.cos t) :
    2 * t / Real.pi ≤ Real.sinh γ := by
  have hπ := Real.pi_pos
  have h2 := sinh_half_eq γ hγ0 t ht0 htπ hγ
  have h3 : 2 / Real.pi * (t / 2) ≤ Real.sin (t / 2) := Real.mul_le_sin (by linarith) (by linarith)
  have h4 : Real.sinh γ = 2 * Real.sinh (γ / 2) * Real.cosh (γ / 2) := by
    rw [← Real.sinh_two_mul]; congr 1; ring
  have h5 : 1 ≤ Real.cosh (γ / 2) := Real.one_le_cosh _
  rw [h4, h2]
  have : 2 * t / Real.pi = 2 * (2 / Real.pi * (t / 2)) := by ring
  rw [this]
  nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t / 2 by linarith) (show t / 2 ≤ Real.pi by linarith)]

theorem measurable_gamma2 (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t) :
    Measurable γ := by
  have : γ = fun t => Real.log ((2 - Real.cos t) + Real.sqrt ((2 - Real.cos t) ^ 2 - 1)) := by
    funext t
    obtain ⟨h0, h⟩ := hγ t
    have hs : Real.sinh (γ t) = Real.sqrt ((2 - Real.cos t) ^ 2 - 1) := by
      have h2 := Real.cosh_sq (γ t)
      rw [← Real.sqrt_sq (Real.sinh_nonneg_iff.2 h0)]
      congr 1
      rw [← h]; linarith
    rw [← hs, ← h, Real.cosh_add_sinh, Real.log_exp]
  rw [this]
  fun_prop

/-- The left inequality of the numerator bound (book line 2224): `0 ≤ 1 - e^{-|m|γ(t)} cos(nt)`. -/
theorem Nn_nonneg (γ : ℝ → ℝ) (n m : ℤ) (t : ℝ) (h0 : 0 ≤ γ t) : 0 ≤ Nn γ n m t := by
  unfold Nn
  have h1 : Real.exp (-(|(m : ℝ)|) * γ t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [abs_nonneg (m : ℝ)]
  have h2 := Real.cos_le_one ((n : ℝ) * t)
  have h3 := Real.exp_pos (-(|(m : ℝ)|) * γ t)
  nlinarith

/-- The numerator bound of book lines 2223-2228, the term `C · 1` of `C min{1, (|n| + |m|) t}` (with `C = 2`). -/
theorem Nn_le_two (γ : ℝ → ℝ) (n m : ℤ) (t : ℝ) (h0 : 0 ≤ γ t) : Nn γ n m t ≤ 2 := by
  unfold Nn
  have h1 : Real.exp (-(|(m : ℝ)|) * γ t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [abs_nonneg (m : ℝ)]
  have h3 := Real.exp_pos (-(|(m : ℝ)|) * γ t)
  have h5 := Real.neg_one_le_cos ((n : ℝ) * t)
  nlinarith

theorem one_sub_cos_le_abs (u : ℝ) : 1 - Real.cos u ≤ |u| := by
  rcases le_or_gt 2 |u| with h | h
  · linarith [Real.neg_one_le_cos u]
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := u)
    have h2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    nlinarith [abs_nonneg u]

/-- The numerator bound of book lines 2223-2228, the term `C (|n| + |m|) t` of `C min{1, (|n| + |m|) t}`: on `[0, π]`,
`1 - e^{-|m|γ(t)} cos(nt) ≤ (|n| + |m|) t`. -/
theorem Nn_le_lin (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t)
    (n m : ℤ) (t : ℝ) (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    Nn γ n m t ≤ (|(n : ℝ)| + |(m : ℝ)|) * t := by
  obtain ⟨h0, hc⟩ := hγ t
  have hg := gamma_le (γ t) h0 t ht0 htπ hc
  unfold Nn
  have h1 : Real.exp (-(|(m : ℝ)|) * γ t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [abs_nonneg (m : ℝ)]
  have h3 := Real.exp_pos (-(|(m : ℝ)|) * γ t)
  have h4 := Real.add_one_le_exp (-(|(m : ℝ)|) * γ t)
  have h5 := Real.cos_le_one ((n : ℝ) * t)
  have h6 := one_sub_cos_le_abs ((n : ℝ) * t)
  have h7 : |(n : ℝ) * t| = |(n : ℝ)| * t := by rw [abs_mul, abs_of_nonneg ht0]
  have h8 : |(m : ℝ)| * γ t ≤ |(m : ℝ)| * t := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
  nlinarith [mul_nonneg h3.le (sub_nonneg.2 h5)]

/-- The numerator bound `≤ C (|n| + |m|) t` (book lines 2223-2228, `Nn_le_lin`) divided by `sinh γ(t) ≥ c t` (book line
2229, `sinh_gamma_ge`): the integrand is at most `π (|n| + |m|) / 2` on `[0, π]`. -/
theorem integrand_le_lin (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t)
    (n m : ℤ) (t : ℝ) (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi) :
    Nn γ n m t / Real.sinh (γ t) ≤ Real.pi * (|(n : ℝ)| + |(m : ℝ)|) / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨h0, hc⟩ := hγ t
  have hR : 0 ≤ Real.pi * (|(n : ℝ)| + |(m : ℝ)|) / 2 := by positivity
  have hs0 : 0 ≤ Real.sinh (γ t) := Real.sinh_nonneg_iff.2 h0
  rcases hs0.eq_or_lt with h | h
  · rw [← h]; simpa using hR
  · refine div_le_of_le_mul₀ h.le hR ?_
    have h1 := Nn_le_lin γ hγ n m t ht0 htπ
    have h2 := sinh_gamma_ge (γ t) h0 t ht0 htπ hc
    have h3 : t ≤ Real.pi / 2 * Real.sinh (γ t) := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.pi / 2 by positivity)
      have e : Real.pi / 2 * (2 * t / Real.pi) = t := by field_simp
      linarith
    have h4 : 0 ≤ |(n : ℝ)| + |(m : ℝ)| := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- Book lines 2229-2230, "As $\sinh\gamma(t)\geq ct$, the integral converges": the integrand of `A(n, m)` is
measurable (FILL) and bounded on `[0, π]` by `π (|n| + |m|) / 2` (`integrand_le_lin`: the printed numerator bound
`0 ≤ 1 - e^{-|m|γ(t)} cos(nt) ≤ C (|n| + |m|) t` of lines 2223-2228, `Nn_nonneg` and `Nn_le_lin`, divided by
`sinh γ(t) ≥ c t`, `sinh_gamma_ge`). -/
theorem integrableOn_Aint (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t)
    (n m : ℤ) : IntegrableOn (fun t => Nn γ n m t / Real.sinh (γ t)) (Icc 0 Real.pi) := by
  have hm := measurable_gamma2 γ hγ
  refine Integrable.mono' (g := fun _ => Real.pi * (|(n : ℝ)| + |(m : ℝ)|) / 2)
    (integrable_const _) ?_ ?_
  · have : Measurable (fun t => Nn γ n m t / Real.sinh (γ t)) := by unfold Nn; fun_prop
    exact this.aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have h0 := (hγ t).1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nn_nonneg γ n m t h0) (Real.sinh_nonneg_iff.2 h0))]
    exact integrand_le_lin γ hγ n m t ht.1 ht.2

/-- Pointwise Laplacian of the numerator (book lines 2203-2210 and 2230-2231, with `e = 1`):
`Δ Nn(·, t) = 2 sinh γ(t) cos(n t) 1{m = 0}`. -/
theorem lap_Nn (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t)
    (x : Fin 2 → ℤ) (t : ℝ) :
    ∑ i : Fin 2, (Nn γ ((x + Pi.single i 1 : Fin 2 → ℤ) 0) ((x + Pi.single i 1 : Fin 2 → ℤ) 1) t +
        Nn γ ((x - Pi.single i 1 : Fin 2 → ℤ) 0) ((x - Pi.single i 1 : Fin 2 → ℤ) 1) t - 2 * Nn γ (x 0) (x 1) t) =
      if x 1 = 0 then 2 * Real.sinh (γ t) * Real.cos ((x 0 : ℝ) * t) else 0 := by
  have h := laplacian_f 1 (fun _ => t) (γ t)
    (by simp; linarith [(hγ t).2]) x
  rw [zd_laplacian_apply] at h
  have e1 : ∀ y : Fin 2 → ℤ, Nn γ (y 0) (y 1) t =
      1 - Real.exp (-(|(y (Fin.last 1) : ℝ)|) * γ t) *
        Real.cos (∑ j : Fin 1, (y (Fin.castSucc j) : ℝ) * (fun _ => t) j) := by
    intro y
    simp [Nn]
  simp only [e1]
  have e2 : ∀ a b c : ℝ, (1 - a) + (1 - b) - 2 * (1 - c) = -(a + b - 2 * c) := fun a b c => by ring
  simp only [e2, Finset.sum_neg_distrib]
  rw [h]
  have e3 : (Fin.last 1 : Fin 2) = 1 := rfl
  simp only [e3, Fin.sum_univ_one]
  split_ifs <;> simp

theorem integral_cos_nt (n : ℤ) :
    ∫ t in Icc 0 Real.pi, Real.cos ((n : ℝ) * t) = if n = 0 then Real.pi else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hn']
    simp [hn, Real.sin_int_mul_pi]

/-- The planar integrand as a function of the site `y = (n, m)`. -/
noncomputable def gint (γ : ℝ → ℝ) (y : Fin 2 → ℤ) (t : ℝ) : ℝ :=
  Nn γ (y 0) (y 1) t / Real.sinh (γ t)

theorem fin_two_eq_zero_iff (x : Fin 2 → ℤ) : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨a, b⟩
    funext i
    fin_cases i <;> simp [a, b]

/-- `Δ A = δ₀` on `ℤ²` (book lines 2230-2231, "`ΔA = δ₀`"). -/
theorem laplacian_Aint (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t)
    (x : Fin 2 → ℤ) :
    (zd 2).laplacian (fun y : Fin 2 → ℤ => Aint γ (y 0) (y 1)) x = if x = 0 then 1 else 0 := by
  have hπ := Real.pi_pos
  have hI : ∀ y : Fin 2 → ℤ, IntegrableOn (gint γ y) (Icc 0 Real.pi) :=
    fun y => integrableOn_Aint γ hγ _ _
  have hA : ∀ y : Fin 2 → ℤ, Aint γ (y 0) (y 1) = 1 / (2 * Real.pi) * ∫ t in Icc 0 Real.pi, gint γ y t :=
    fun y => rfl
  rw [zd_laplacian_apply]
  simp_rw [hA]
  have hint : ∀ i : Fin 2, IntegrableOn
      (fun t => gint γ (x + Pi.single i 1) t + gint γ (x - Pi.single i 1) t - 2 * gint γ x t) (Icc 0 Real.pi) :=
    fun i => ((hI _).add (hI _)).sub ((hI x).const_mul 2)
  have hsum : ∑ i : Fin 2, (1 / (2 * Real.pi) * (∫ t in Icc 0 Real.pi, gint γ (x + Pi.single i 1) t) +
        1 / (2 * Real.pi) * (∫ t in Icc 0 Real.pi, gint γ (x - Pi.single i 1) t) -
        2 * (1 / (2 * Real.pi) * (∫ t in Icc 0 Real.pi, gint γ x t))) =
      1 / (2 * Real.pi) * ∫ t in Icc 0 Real.pi, ∑ i : Fin 2,
        (gint γ (x + Pi.single i 1) t + gint γ (x - Pi.single i 1) t - 2 * gint γ x t) := by
    rw [integral_finsetSum _ (fun i _ => hint i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∫ t in Icc 0 Real.pi, (gint γ (x + Pi.single i 1) t + gint γ (x - Pi.single i 1) t - 2 * gint γ x t) =
        (∫ t in Icc 0 Real.pi, gint γ (x + Pi.single i 1) t) + (∫ t in Icc 0 Real.pi, gint γ (x - Pi.single i 1) t) -
          2 * ∫ t in Icc 0 Real.pi, gint γ x t := by
      have hA' : IntegrableOn (fun t => gint γ (x + Pi.single i 1) t + gint γ (x - Pi.single i 1) t) (Icc 0 Real.pi) :=
        (hI _).add (hI _)
      have hB' : IntegrableOn (fun t => 2 * gint γ x t) (Icc 0 Real.pi) := (hI x).const_mul 2
      rw [integral_sub hA' hB', integral_add (hI _) (hI _), integral_const_mul]
    rw [h1]
    ring
  rw [hsum]
  have hpt : ∀ t ∈ Ioc 0 Real.pi, ∑ i : Fin 2,
      (gint γ (x + Pi.single i 1) t + gint γ (x - Pi.single i 1) t - 2 * gint γ x t) =
      if x 1 = 0 then 2 * Real.cos ((x 0 : ℝ) * t) else 0 := by
    intro t ht
    have hs : 0 < Real.sinh (γ t) :=
      lt_of_lt_of_le (by have := ht.1; positivity)
        (sinh_gamma_ge (γ t) (hγ t).1 t ht.1.le ht.2 (hγ t).2)
    have h := lap_Nn γ hγ x t
    unfold gint
    have e : ∀ a b c : ℝ, a / Real.sinh (γ t) + b / Real.sinh (γ t) - 2 * (c / Real.sinh (γ t)) =
        (a + b - 2 * c) / Real.sinh (γ t) := fun a b c => by ring
    simp only [e]
    rw [← Finset.sum_div, h]
    split_ifs
    · field_simp
    · simp
  have hcongr : ∫ t in Icc 0 Real.pi, ∑ i : Fin 2,
      (gint γ (x + Pi.single i 1) t + gint γ (x - Pi.single i 1) t - 2 * gint γ x t) =
      ∫ t in Icc 0 Real.pi, (if x 1 = 0 then 2 * Real.cos ((x 0 : ℝ) * t) else 0) := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc hpt
  rw [hcongr]
  by_cases h1 : x 1 = 0
  · by_cases h0 : x 0 = 0
    · rw [if_pos ((fin_two_eq_zero_iff x).2 ⟨h0, h1⟩)]
      simp only [h1, if_true]
      rw [integral_const_mul, integral_cos_nt, if_pos h0]
      field_simp
    · rw [if_neg (fun h => h0 ((fin_two_eq_zero_iff x).1 h).1)]
      simp only [h1, if_true]
      rw [integral_const_mul, integral_cos_nt, if_neg h0]
      simp
  · rw [if_neg (fun h => h1 ((fin_two_eq_zero_iff x).1 h).2)]
    simp [h1]

/-- `A(0) = 0` (book lines 2230-2231). -/
theorem Aint_zero (γ : ℝ → ℝ) : Aint γ 0 0 = 0 := by
  simp [Aint, Nn]

/-- Pointwise bound `h ≤ π / t` away from `0`. -/
theorem integrand_le_inv (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t)
    (n m : ℤ) (t : ℝ) (ht0 : 0 < t) (htπ : t ≤ Real.pi) :
    Nn γ n m t / Real.sinh (γ t) ≤ Real.pi * t⁻¹ := by
  have hπ := Real.pi_pos
  obtain ⟨h0, hc⟩ := hγ t
  have h2 := sinh_gamma_ge (γ t) h0 t ht0.le htπ hc
  have hs : 0 < Real.sinh (γ t) := lt_of_lt_of_le (by positivity) h2
  refine div_le_of_le_mul₀ hs.le (by positivity) ?_
  have h1 := Nn_le_two γ n m t h0
  have h3 : 2 ≤ Real.pi * t⁻¹ * Real.sinh (γ t) := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.pi * t⁻¹ by positivity)
    have e : Real.pi * t⁻¹ * (2 * t / Real.pi) = 2 := by field_simp
    linarith
  linarith

/-- Logarithmic growth of `A` (book lines 2229-2230): for `R = |n| + |m| ≥ 1`,
`A(n, m) ≤ 2 + log (R + 1)`. -/
theorem Aint_le_of_one_le (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t)
    (n m : ℤ) (hR : 1 ≤ |(n : ℝ)| + |(m : ℝ)|) :
    Aint γ n m ≤ 2 + Real.log (|(n : ℝ)| + |(m : ℝ)| + 1) := by
  have hπ := Real.pi_pos
  have hπ4 : Real.pi < 4 := Real.pi_lt_four
  set R : ℝ := |(n : ℝ)| + |(m : ℝ)| with hRdef
  have hR0 : 0 < R := by linarith
  set ε : ℝ := 1 / R with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hR0]; exact hR
  have hεπ : ε ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hI := integrableOn_Aint γ hγ n m
  set h : ℝ → ℝ := fun t => Nn γ n m t / Real.sinh (γ t) with hh
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi → IntervalIntegrable h MeasureTheory.volume a b := by
    intro a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hI.mono_set (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hAeq : Aint γ n m = 1 / (2 * Real.pi) * ∫ t in (0 : ℝ)..Real.pi, h t := by
    unfold Aint
    rw [intervalIntegral.integral_of_le hπ.le, ← integral_Icc_eq_integral_Ioc]
  have hsplit : ∫ t in (0 : ℝ)..Real.pi, h t =
      (∫ t in (0 : ℝ)..ε, h t) + ∫ t in ε..Real.pi, h t :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 ε le_rfl hε0.le hεπ)
      (hint ε Real.pi hε0.le hεπ le_rfl)).symm
  have hp1 : ∫ t in (0 : ℝ)..ε, h t ≤ Real.pi / 2 := by
    calc ∫ t in (0 : ℝ)..ε, h t ≤ ∫ t in (0 : ℝ)..ε, Real.pi * R / 2 :=
          intervalIntegral.integral_mono_on hε0.le (hint 0 ε le_rfl hε0.le hεπ)
            intervalIntegrable_const
            (fun t ht => integrand_le_lin γ hγ n m t ht.1 (le_trans ht.2 hεπ))
      _ = Real.pi / 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hε]
          field_simp
          ring
  have hp2 : ∫ t in ε..Real.pi, h t ≤ Real.pi * Real.log (Real.pi * R) := by
    have hinv : IntervalIntegrable (fun t : ℝ => Real.pi * t⁻¹) MeasureTheory.volume ε Real.pi := by
      refine (intervalIntegral.intervalIntegrable_inv (fun x hx => ?_) continuousOn_id).const_mul Real.pi
      have : ε ≤ x := by
        rcases Set.mem_uIcc.1 hx with h' | h' <;> linarith [h'.1]
      exact ne_of_gt (lt_of_lt_of_le hε0 this)
    calc ∫ t in ε..Real.pi, h t ≤ ∫ t in ε..Real.pi, Real.pi * t⁻¹ :=
          intervalIntegral.integral_mono_on hεπ (hint ε Real.pi hε0.le hεπ le_rfl) hinv
            (fun t ht => integrand_le_inv γ hγ n m t (lt_of_lt_of_le hε0 ht.1) ht.2)
      _ = Real.pi * Real.log (Real.pi * R) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε0 hπ]
          congr 2
          rw [hε]; field_simp
  have hlog : Real.log (Real.pi * R) ≤ 3 + Real.log (R + 1) := by
    rw [Real.log_mul hπ.ne' hR0.ne']
    have h1 := Real.log_le_sub_one_of_pos hπ
    have h2 : Real.log R ≤ Real.log (R + 1) := Real.log_le_log hR0 (by linarith)
    linarith
  have hL0 : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by linarith)
  rw [hAeq, hsplit]
  have hsum : (∫ t in (0 : ℝ)..ε, h t) + ∫ t in ε..Real.pi, h t ≤
      Real.pi / 2 + Real.pi * (3 + Real.log (R + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hπ.le]
  calc 1 / (2 * Real.pi) * ((∫ t in (0 : ℝ)..ε, h t) + ∫ t in ε..Real.pi, h t)
      ≤ 1 / (2 * Real.pi) * (Real.pi / 2 + Real.pi * (3 + Real.log (R + 1))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / 4 + (3 + Real.log (R + 1)) / 2 := by field_simp; ring
    _ ≤ 2 + Real.log (R + 1) := by linarith

end DimTwo

/-! ### The discrete Liouville theorem and the two formulas (book lines 2215-2216 and 2231-2234) -/

section Liouville

open Set Filter Topology

/-- `|x| → ∞` along the cofinite filter of `ℤ^d`: the points of norm below `b` form a finite set. -/
theorem tendsto_norm_zd_cofinite (d : ℕ) : Tendsto (fun x : Fin d → ℤ => zdNorm x) cofinite atTop := by
  refine tendsto_atTop.2 fun b => ?_
  rw [Filter.eventually_cofinite]
  refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-⌈b⌉) ⌈b⌉)
    fun _ => Set.finite_Icc _ _) ?_
  intro x hx
  simp only [Set.mem_setOf_eq, not_le] at hx
  intro i _
  have h3 : |(x i : ℝ)| < b := lt_of_le_of_lt (ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm x i) hx
  obtain ⟨h4, h5⟩ := abs_lt.1 h3
  have hc : b ≤ ((⌈b⌉ : ℤ) : ℝ) := Int.le_ceil b
  have h6 : x i < ⌈b⌉ := by
    have : (x i : ℝ) < ((⌈b⌉ : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have h7 : -⌈b⌉ < x i := by
    have : (((-⌈b⌉ : ℤ) : ℝ)) < (x i : ℝ) := by push_cast; linarith
    exact_mod_cast this
  exact ⟨h7.le, h6.le⟩

theorem tendsto_log_one_add_div_self : Tendsto (fun s : ℝ => Real.log (1 + s) / s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => Real.log s / s) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun s : ℝ => Real.log 2 / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 := h2.add h1
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s := by linarith
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hs0.le
    rw [← Real.log_mul (by norm_num) hs0.ne']
    exact Real.log_le_log (by linarith) (by linarith)

theorem tendsto_affine_log_div (K : ℝ) :
    Tendsto (fun s : ℝ => (K + K * Real.log (1 + s)) / s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => K / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 := tendsto_log_one_add_div_self.const_mul K
  have h3 := h1.add h2
  rw [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards with s
  rw [mul_div_assoc', ← add_div]

/-- A polynomial function of degree at most `0` is constant. -/
theorem isPolyLE_zero_const {d : ℕ} {h : (Fin d → ℤ) → ℝ} (hp : IsPolyLE d 0 h) : ∃ c : ℝ, ∀ x, h x = c := by
  obtain ⟨p, hp, rfl⟩ := hp
  rcases hp with rfl | ⟨-, hdeg⟩
  · exact ⟨0, fun x => by simp [mvPolyFun]⟩
  · have h0 : p.totalDegree = 0 := by omega
    obtain ⟨c, hc⟩ : ∃ c, p = MvPolynomial.C c := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0⟩
    exact ⟨c, fun x => by simp [mvPolyFun, hc]⟩

/-- The discrete Liouville theorem for harmonic functions of logarithmic growth (book lines 2216 and 2232-2234: `t.polynomialgrowth` with `n = 1`,
the growth being sublinear): `|h x| ≤ K + K log (1 + |x|)` forces `h` to be constant. -/
theorem liouville_log_growth {d : ℕ} (hd : 2 ≤ d) (h : (Fin d → ℤ) → ℝ) (hh : ∀ x, (zd d).laplacian h x = 0)
    (K : ℝ) (hb : ∀ x, |h x| ≤ K + K * Real.log (1 + zdNorm x)) : ∃ c : ℝ, ∀ x, h x = c := by
  have hg : Tendsto (fun x => |h x| / zdNorm x ^ 1) cofinite (𝓝 0) := by
    have hlim : Tendsto (fun x : Fin d → ℤ => (K + K * Real.log (1 + zdNorm x)) / zdNorm x) cofinite (𝓝 0) :=
      (tendsto_affine_log_div K).comp (tendsto_norm_zd_cofinite d)
    refine squeeze_zero (fun x => div_nonneg (abs_nonneg _) (pow_nonneg (BallExit.zdNorm_nonneg x) _)) (fun x => ?_) hlim
    rw [pow_one]
    exact div_le_div_of_nonneg_right (hb x) (BallExit.zdNorm_nonneg x)
  have hp : IsPolyLE d 0 h := by simpa using PolynomialGrowth.polynomialgrowth hd h hh 1 hg
  exact isPolyLE_zero_const hp

/-- A bounded discrete harmonic function on `ℤ^d`, `d ≥ 2`, is constant (book line 2216: `t.polynomialgrowth` with `n = 1`). -/
theorem boundedLiouville_of_growth (d : ℕ) (hd : 2 ≤ d) : BoundedLiouville d := by
  rintro h hh ⟨C, hC⟩
  refine liouville_log_growth hd h hh C fun x => ?_
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  have hlog : 0 ≤ Real.log (1 + zdNorm x) := Real.log_nonneg (by linarith [BallExit.zdNorm_nonneg x])
  linarith [hC x, mul_nonneg hC0 hlog]

/-- `l.green-integral`, the case `d = e + 1 ≥ 3` (book lines 2214-2219; 2182-2190 is the statement). -/
theorem green_integral_ge_three (e : ℕ) (he : 2 ≤ e) (γ : (Fin e → ℝ) → ℝ)
    (hγ : ∀ θ, 0 ≤ γ θ ∧ Real.cosh (γ θ) = 1 + ∑ j, (1 - Real.cos (θ j))) (x : Fin (e + 1) → ℤ) :
    zdGreen (e + 1) x = Gint e γ x :=
  green_integral_of_liouville e he (boundedLiouville_of_growth (e + 1) (by omega)) γ hγ x

theorem Aint_nonneg (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t) (n m : ℤ) :
    0 ≤ Aint γ n m := by
  unfold Aint
  refine mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun t _ => ?_)
  exact div_nonneg (Nn_nonneg γ n m t (hγ t).1) (Real.sinh_nonneg_iff.2 (hγ t).1)

/-- Logarithmic growth of `A` at every site (book line 2230: `A(n, m) = O(log (2 + |n| + |m|))`). -/
theorem Aint_le_log (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t) (n m : ℤ) :
    Aint γ n m ≤ 2 + Real.log (|(n : ℝ)| + |(m : ℝ)| + 1) := by
  by_cases h : n = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [Aint_zero]
    have : 0 ≤ Real.log (|((0 : ℤ) : ℝ)| + |((0 : ℤ) : ℝ)| + 1) := Real.log_nonneg (by simp)
    linarith
  · refine Aint_le_of_one_le γ hγ n m ?_
    rcases not_and_or.1 h with hn | hm
    · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      linarith [abs_nonneg (m : ℝ)]
    · have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      linarith [abs_nonneg (n : ℝ)]

/-- `a = A` on `ℤ²` (book lines 2231-2234): `A - a` is harmonic (`ΔA = δ₀ = Δa`) and of logarithmic growth, hence constant by the discrete Liouville
theorem, and its value at `0` is `0`. -/
theorem potentialKernel_eq_Aint (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t)
    (x : Fin 2 → ℤ) : potentialKernel 2 x = Aint γ (x 0) (x 1) := by
  obtain ⟨-, -, hpk0, -, hlap, -, C, hC⟩ := PotentialKernel.potential_kernel
  have hhar : ∀ y, (zd 2).laplacian (fun z : Fin 2 → ℤ => Aint γ (z 0) (z 1) - potentialKernel 2 z) y = 0 := by
    intro y
    rw [KilledGreen.laplacian_sub_apply (fun z : Fin 2 → ℤ => Aint γ (z 0) (z 1)) (potentialKernel 2) y,
      laplacian_Aint γ hγ y, hlap y, sub_self]
  have hb : ∀ y : Fin 2 → ℤ, |Aint γ (y 0) (y 1) - potentialKernel 2 y| ≤
      (3 + |C|) + (3 + |C|) * Real.log (1 + zdNorm y) := by
    intro y
    have hs0 := BallExit.zdNorm_nonneg y
    have hl0 : 0 ≤ Real.log (1 + zdNorm y) := Real.log_nonneg (by linarith)
    have hA0 := Aint_nonneg γ hγ (y 0) (y 1)
    have hA1 := Aint_le_log γ hγ (y 0) (y 1)
    have hy0 := ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm y 0
    have hy1 := ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm y 1
    have hlogR : Real.log (|((y 0 : ℤ) : ℝ)| + |((y 1 : ℤ) : ℝ)| + 1) ≤ 1 + Real.log (1 + zdNorm y) := by
      have hpos : 0 < |((y 0 : ℤ) : ℝ)| + |((y 1 : ℤ) : ℝ)| + 1 := by positivity
      have hR : |((y 0 : ℤ) : ℝ)| + |((y 1 : ℤ) : ℝ)| + 1 ≤ 2 * (1 + zdNorm y) := by linarith
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      calc Real.log (|((y 0 : ℤ) : ℝ)| + |((y 1 : ℤ) : ℝ)| + 1) ≤ Real.log (2 * (1 + zdNorm y)) :=
            Real.log_le_log hpos hR
        _ = Real.log 2 + Real.log (1 + zdNorm y) :=
            Real.log_mul (by norm_num) (show (0 : ℝ) < 1 + zdNorm y by linarith).ne'
        _ ≤ 1 + Real.log (1 + zdNorm y) := by linarith
    obtain ⟨ha1, ha2⟩ := abs_le.1 (hC y)
    have hc0 : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    have hc1 : 1 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have hp1 := mul_nonneg hc0.le hl0
    have hp2 := mul_nonneg (sub_nonneg.2 hc1) hl0
    have hp3 := mul_nonneg (abs_nonneg C) hl0
    have hCa := le_abs_self C
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨c, hc⟩ := liouville_log_growth (d := 2) le_rfl
    (fun z : Fin 2 → ℤ => Aint γ (z 0) (z 1) - potentialKernel 2 z) hhar (3 + |C|) hb
  have hc0 : c = 0 := by
    have := hc 0
    simp only [Pi.zero_apply, Aint_zero, hpk0, sub_zero] at this
    exact this.symm
  have h1 : Aint γ (x 0) (x 1) - potentialKernel 2 x = c := hc x
  linarith

/-- `l.green-integral`, the case `d = 2` (book lines 2221-2234): `a(n, m) = A(n, m)`. -/
theorem potential_integral (γ : ℝ → ℝ) (hγ : ∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t) (n m : ℤ) :
    potentialKernel 2 ![n, m] = Aint γ n m := by
  have h := potentialKernel_eq_Aint γ hγ ![n, m]
  simpa using h

end Liouville

end LaplacianGrowth.GreenIntegral
