import LaplacianGrowth.Potential.GreenZd
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The radial profile of the Green function of `ℝ^d`: derivatives, the radial equation, a radial Lipschitz bound

Book: `chapter-discrete-potential-theory.tex` ("DP"), proof of `l.killed-green-convergence`, and
`chapter-continuous-potential-theory.tex` ("CP"), Exercise `x.derivation-of-green` (line 2633).

The Green function of `ℝ^d` of the library, `contGreen d x`, is a function of `s = |x|²`, `contGreen d x = greenProfile d (|x|²)`
(`contGreen_eq_profile`). A function `x ↦ f(|x|²)` is harmonic off the origin exactly when `2 s f''(s) + d f'(s) = 0`
(CP 2633-2637); `greenProfile_ode` checks that `f = greenProfile d` satisfies it, which is the book's "Since `𝒢` is harmonic off the
origin" (DP 1390). The Laplacian of `x ↦ f(|x|²)` is computed in `LaplacianGrowth/Potential/LaplacianRadial.lean`.

Book-line map:
* `greenProfile`, `contGreen_eq_profile`: `𝒢` is a function of `s = |x|²` (CP 971-977, `eq:greenkernel`; DP 1389-1400, `eq:image-formula`:
  `h_η(z) = 𝒢(ρ 𝐞₁)` is a function of `ρ²`).
* `hasDerivAt_greenProfile`, `deriv_greenProfile`, `deriv_deriv_greenProfile`, `greenProfile_ode`: the derivative computations
  behind "`𝒢` is harmonic off the origin" (DP 1390, from CP Exercise `x.derivation-of-green`). FILL: the book leaves the exercise
  unproved; the check is the two derivatives of `log s` and of `s^{(2-d)/2}`.
* `greenProfile_contDiffOn`: "`𝒢(ρ 𝐞₁)` is a smooth function of `ρ² > 0`" (DP 1407-1408).
* `greenProfile_scale_ode`, `greenProfile_scale_contDiffOn`: the same two facts for `s ↦ 𝒢-profile(c s)`, `c > 0` (FILL; the
  function `h_η(z) = 𝒢((|η|/r)(z - η*))` of DP 1385 is the profile at `(|η|/r)² |z - η*|²`).
* `abs_contGreen_sub_le`, `lipG`: "enlarging `C` if necessary, we may assume that `𝒢(· - η)` has gradient at most `C` there"
  (DP 1443-1444), in the radial form: `𝒢` is Lipschitz on `{|x| ≥ c}` along any two points (FILL: the book gives no argument; the
  proof is the mean value theorem for the radial function `t ↦ 𝒢(t 𝐞)` on `[c, ∞)`).
-/

open Filter Topology Set

namespace LaplacianGrowth.ContGreenCalculus

/-- The radial profile of the Green function of `ℝ^d`, `𝒢(x) = greenProfile d (|x|²)`: `-(1/4π) log s` for `d = 2` and `a_d s^{(2-d)/2}`
otherwise (the solutions of `2 s f'' + d f' = 0` of CP Exercise `x.derivation-of-green`, with the constants of CP line 971). -/
noncomputable def greenProfile (d : ℕ) (s : ℝ) : ℝ :=
  if d = 2 then -(1 / (4 * Real.pi)) * Real.log s else greenConstAd d * s ^ ((2 - (d : ℝ)) / 2)

/-- The derivative of `greenProfile d` on `(0, ∞)` (`hasDerivAt_greenProfile`). -/
noncomputable def greenProfileDeriv (d : ℕ) (s : ℝ) : ℝ :=
  if d = 2 then -(1 / (4 * Real.pi)) * s⁻¹
  else greenConstAd d * (((2 - (d : ℝ)) / 2) * s ^ ((2 - (d : ℝ)) / 2 - 1))

/-- The second derivative of `greenProfile d` on `(0, ∞)` (`hasDerivAt_greenProfileDeriv`). -/
noncomputable def greenProfileDeriv2 (d : ℕ) (s : ℝ) : ℝ :=
  if d = 2 then -(1 / (4 * Real.pi)) * (-(s ^ 2)⁻¹)
  else greenConstAd d * (((2 - (d : ℝ)) / 2) * (((2 - (d : ℝ)) / 2 - 1) * s ^ ((2 - (d : ℝ)) / 2 - 1 - 1)))

/-- `𝒢(x) = greenProfile d (|x|²)` for every `x ∈ ℝ^d` (CP 971, `eq:greenkernel`; DP 1389-1400). -/
theorem contGreen_eq_profile (d : ℕ) (w : EucSpace d) : contGreen d w = greenProfile d (‖w‖ ^ 2) := by
  unfold contGreen greenProfile
  split_ifs with h
  · rw [Real.log_pow]; push_cast; ring
  · congr 1
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring

theorem hasDerivAt_greenProfile (d : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (greenProfile d) (greenProfileDeriv d s) s := by
  by_cases h : d = 2
  · have : greenProfile d = fun s => -(1 / (4 * Real.pi)) * Real.log s := by
      funext s; simp [greenProfile, h]
    rw [this]
    simp only [greenProfileDeriv, h, if_true]
    exact (Real.hasDerivAt_log hs.ne').const_mul _
  · have : greenProfile d = fun s => greenConstAd d * s ^ ((2 - (d : ℝ)) / 2) := by
      funext s; simp [greenProfile, h]
    rw [this]
    simp only [greenProfileDeriv, h, if_false]
    exact (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul _

theorem hasDerivAt_greenProfileDeriv (d : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (greenProfileDeriv d) (greenProfileDeriv2 d s) s := by
  by_cases h : d = 2
  · have : greenProfileDeriv d = fun s => -(1 / (4 * Real.pi)) * s⁻¹ := by
      funext s; simp [greenProfileDeriv, h]
    rw [this]
    simp only [greenProfileDeriv2, h, if_true]
    exact (hasDerivAt_inv hs.ne').const_mul _
  · have : greenProfileDeriv d =
        fun s => greenConstAd d * (((2 - (d : ℝ)) / 2) * s ^ ((2 - (d : ℝ)) / 2 - 1)) := by
      funext s; simp [greenProfileDeriv, h]
    rw [this]
    simp only [greenProfileDeriv2, h, if_false]
    exact ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul _).const_mul _

theorem deriv_greenProfile (d : ℕ) {s : ℝ} (hs : 0 < s) : deriv (greenProfile d) s = greenProfileDeriv d s :=
  (hasDerivAt_greenProfile d hs).deriv

theorem deriv_deriv_greenProfile (d : ℕ) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (greenProfile d)) s = greenProfileDeriv2 d s := by
  have h1 : deriv (greenProfile d) =ᶠ[𝓝 s] greenProfileDeriv d :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun t ht => deriv_greenProfile d ht
  rw [h1.deriv_eq]
  exact (hasDerivAt_greenProfileDeriv d hs).deriv

/-- The radial equation `2 s f''(s) + d f'(s) = 0` for the profile `f = greenProfile d` of the Green function (CP Exercise
`x.derivation-of-green`, line 2633; used at DP 1390, "`𝒢` is harmonic off the origin"). It holds for every `d`: the profile is the
logarithm for `d = 2` and a power `s^{(2-d)/2}` otherwise. -/
theorem greenProfile_ode (d : ℕ) {s : ℝ} (hs : 0 < s) :
    2 * s * deriv (deriv (greenProfile d)) s + d * deriv (greenProfile d) s = 0 := by
  rw [deriv_deriv_greenProfile d hs, deriv_greenProfile d hs]
  by_cases h : d = 2
  · simp only [greenProfileDeriv, greenProfileDeriv2, h, if_true]
    subst h
    field_simp
    ring
  · simp only [greenProfileDeriv, greenProfileDeriv2, h, if_false]
    rw [Real.rpow_sub_one hs.ne' ((2 - (d : ℝ)) / 2 - 1)]
    field_simp
    ring

/-- `greenProfile d` is smooth on `(0, ∞)` (DP 1407-1408, "`𝒢(ρ 𝐞₁)` is a smooth function of `ρ² > 0`"). -/
theorem greenProfile_contDiffOn (d : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (greenProfile d) (Ioi 0) := by
  by_cases h : d = 2
  · have : greenProfile d = fun s => -(1 / (4 * Real.pi)) * Real.log s := by
      funext s; simp [greenProfile, h]
    rw [this]
    exact contDiffOn_const.mul (Real.contDiffOn_log.mono fun s hs => ne_of_gt hs)
  · have : greenProfile d = fun s => greenConstAd d * s ^ ((2 - (d : ℝ)) / 2) := by
      funext s; simp [greenProfile, h]
    rw [this]
    exact contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun s hs => ne_of_gt hs)

/-- The profile rescaled, `s ↦ greenProfile d (c s)` with `c > 0`, satisfies the same radial equation (FILL, for the function
`h_η(z) = 𝒢((|η|/r)(z - η*))` of DP 1385, which is the profile at `(|η|/r)² |z - η*|²`). -/
theorem greenProfile_scale_ode (d : ℕ) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    2 * s * deriv (deriv fun t => greenProfile d (c * t)) s + d * deriv (fun t => greenProfile d (c * t)) s = 0 := by
  have hmul : ∀ t : ℝ, HasDerivAt (fun x : ℝ => c * x) c t := fun t => by
    simpa using (hasDerivAt_id t).const_mul c
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => greenProfile d (c * t)) (c * greenProfileDeriv d (c * t)) t :=
    fun t ht => ((hasDerivAt_greenProfile d (mul_pos hc ht)).comp t (hmul t)).congr_deriv (by ring)
  have h1 : deriv (fun t => greenProfile d (c * t)) =ᶠ[𝓝 s] fun t => c * greenProfileDeriv d (c * t) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun t ht => (hd t ht).deriv
  have h2 : HasDerivAt (fun t => c * greenProfileDeriv d (c * t)) (c * (c * greenProfileDeriv2 d (c * s))) s :=
    (((hasDerivAt_greenProfileDeriv d (mul_pos hc hs)).comp s (hmul s)).const_mul c).congr_deriv (by ring)
  rw [h1.deriv_eq, h2.deriv, (hd s hs).deriv]
  have key := greenProfile_ode d (mul_pos hc hs)
  rw [deriv_deriv_greenProfile d (mul_pos hc hs), deriv_greenProfile d (mul_pos hc hs)] at key
  linear_combination c * key

theorem greenProfile_scale_contDiffOn (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => greenProfile d (c * t)) (Ioi 0) :=
  (greenProfile_contDiffOn d).comp (contDiffOn_const.mul contDiffOn_id) fun _ ht => mul_pos hc ht

/-! ### The radial Lipschitz bound (DP 1443) -/

/-- The Lipschitz constant of `𝒢` on `{|x| ≥ c}`: the size `|φ'(c)|` of the derivative of the radial function
`φ(t) = 𝒢(t 𝐞)`, `φ'(t) = -1/(2π t)` for `d = 2`, `-(d-2) a_d t^{1-d}` for `d ≥ 3`. -/
noncomputable def lipG (d : ℕ) (c : ℝ) : ℝ :=
  if d = 2 then 1 / (2 * Real.pi * c) else greenConstAd d * ((d : ℝ) - 2) * c ^ (1 - (d : ℝ))

/-- A function of one variable whose derivative is bounded by `L` on `[c, ∞)` is `L`-Lipschitz there. -/
theorem abs_sub_le_of_abs_deriv_le {φ φ' : ℝ → ℝ} {c L : ℝ} (hφ : ∀ t, c ≤ t → HasDerivAt φ (φ' t) t)
    (hL : ∀ t, c ≤ t → |φ' t| ≤ L) {t t' : ℝ} (ht : c ≤ t) (ht' : c ≤ t') : |φ t - φ t'| ≤ L * |t - t'| := by
  have := (convex_Ici c).norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ') (C := L)
    (fun x hx => (hφ x hx).hasDerivWithinAt) hL ht' ht
  simpa [Real.norm_eq_abs] using this

theorem greenConstAd_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ greenConstAd d := by
  unfold greenConstAd unitBallVolume
  have : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  positivity

/-- The Green function of `ℝ^d` is Lipschitz away from the origin: for `d ≥ 2`, `c > 0` and `|w|, |w'| ≥ c`,
`|𝒢(w) - 𝒢(w')| ≤ lipG d c * |w - w'|` (DP 1443-1444, "`𝒢(· - η)` has gradient at most `C`", FILL: the radial form of the
bound, from the mean value theorem for `t ↦ 𝒢(t 𝐞)` on `[c, ∞)` and `||w| - |w'|| ≤ |w - w'|`). -/
theorem abs_contGreen_sub_le {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) {w w' : EucSpace d} (hw : c ≤ ‖w‖)
    (hw' : c ≤ ‖w'‖) : |contGreen d w - contGreen d w'| ≤ lipG d c * ‖w - w'‖ := by
  have hrad : ∃ φ φ' : ℝ → ℝ, (∀ x : EucSpace d, contGreen d x = φ ‖x‖) ∧ (∀ t, c ≤ t → HasDerivAt φ (φ' t) t) ∧
      ∀ t, c ≤ t → |φ' t| ≤ lipG d c := by
    by_cases h : d = 2
    · refine ⟨fun t => -(1 / (2 * Real.pi)) * Real.log t, fun t => -(1 / (2 * Real.pi)) * t⁻¹,
        fun x => by simp [contGreen, h], fun t ht => (Real.hasDerivAt_log (by linarith)).const_mul _, ?_⟩
      intro t ht
      have ht0 : 0 < t := by linarith
      simp only [lipG, h, if_true]
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)), abs_of_pos (inv_pos.2 ht0)]
      calc 1 / (2 * Real.pi) * t⁻¹ = 1 / (2 * Real.pi * t) := by field_simp
        _ ≤ 1 / (2 * Real.pi * c) := by gcongr
    · refine ⟨fun t => greenConstAd d * t ^ (2 - (d : ℝ)),
        fun t => greenConstAd d * ((2 - (d : ℝ)) * t ^ (2 - (d : ℝ) - 1)),
        fun x => by simp [contGreen, h],
        fun t ht => (Real.hasDerivAt_rpow_const (Or.inl (by linarith : t ≠ 0))).const_mul _, ?_⟩
      intro t ht
      have ht0 : 0 < t := by linarith
      have hd3 : (2 : ℝ) < d := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        exact lt_of_le_of_ne this (fun e => h (by exact_mod_cast e.symm))
      have ha := greenConstAd_nonneg hd
      simp only [lipG, h, if_false]
      have e1 : (2 - (d : ℝ) - 1) = 1 - d := by ring
      rw [e1, abs_mul, abs_of_nonneg ha, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
        abs_of_neg (by linarith : 2 - (d : ℝ) < 0)]
      have : t ^ (1 - (d : ℝ)) ≤ c ^ (1 - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hc ht (by linarith)
      have : (-(2 - (d : ℝ))) * t ^ (1 - (d : ℝ)) ≤ ((d : ℝ) - 2) * c ^ (1 - (d : ℝ)) := by
        nlinarith
      calc greenConstAd d * (-(2 - (d : ℝ)) * t ^ (1 - (d : ℝ))) ≤ greenConstAd d * (((d : ℝ) - 2) * c ^ (1 - (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) ha
        _ = _ := by ring
  obtain ⟨φ, φ', hφ, hder, hbd⟩ := hrad
  have hL : 0 ≤ lipG d c := (abs_nonneg _).trans (hbd c le_rfl)
  rw [hφ, hφ]
  calc |φ ‖w‖ - φ ‖w'‖| ≤ lipG d c * |‖w‖ - ‖w'‖| := abs_sub_le_of_abs_deriv_le hder hbd hw hw'
    _ ≤ lipG d c * ‖w - w'‖ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le w w') hL

end LaplacianGrowth.ContGreenCalculus
