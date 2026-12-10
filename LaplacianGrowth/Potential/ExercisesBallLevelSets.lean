import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.PolynomialGrowth
import LaplacianGrowth.Potential.GreenContinuumIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Level sets of the Green function of `ℤ^d`, `d ≥ 3`

The solution of the exercise `x.greenlevelsets` of `chapter-discrete-potential-theory.tex` (book pin `65beea4`;
`chapter-solutions.tex`, lines 2333-2380): choose `r` with `ℓ = a_d r^{2-d}`; by `t.greenasymp`,
`|𝒢(x) - a_d |x|^{2-d}| ≤ K |x|^{-d}` for `|x| ≥ R₀`, with `K |x|^{-2} ≤ a_d/4` there; the sites with `|x| < R₀` are in
`L_ℓ` for small `ℓ`; `C` is chosen with `a_d (d - 2) C > 2^d K`; then the three cases `R₀ ≤ |x| ≤ r/2`,
`r/2 < |x| < r - C/r` and `|x| > r + C/r`.

The exponent is written `N = d - 2 ≥ 1`, and `t^{2-d} = (t^N)⁻¹`, `t^{-d} = (t^{N+2})⁻¹`. The real-variable steps are
stated for a function `g` of a point with a "norm" `nrm`, and applied to `g = 𝒢`, `nrm = |·|`.
-/

namespace LaplacianGrowth.ExercisesBall

open LaplacianGrowth

/-- `t^y = (t^k)⁻¹` for a real exponent `y = -k`. -/
theorem rpow_eq_inv_pow {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {y : ℝ} (hy : y = -(k : ℝ)) : t ^ y = (t ^ k)⁻¹ := by
  rw [hy, Real.rpow_neg ht, Real.rpow_natCast]

/-- The mean value theorem for `y ↦ y^{-N}` on `[s, t]`, `0 < s < t` (the form used at `chapter-solutions.tex`,
lines 2360-2366 and 2370-2376): `s^{-N} - t^{-N} = N ξ^{-N-1} (t - s)` for some `s < ξ < t`. -/
theorem mvt_inv_pow (N : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ ξ : ℝ, s < ξ ∧ ξ < t ∧ (s ^ N)⁻¹ - (t ^ N)⁻¹ = N * (ξ ^ (N + 1))⁻¹ * (t - s) := by
  have hd : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y : ℝ => y ^ (-(N : ℝ))) (-(N : ℝ) * x ^ (-(N : ℝ) - 1)) x :=
    fun x hx => Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  obtain ⟨ξ, ⟨h1, h2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (-(N : ℝ)))
    (fun x : ℝ => -(N : ℝ) * x ^ (-(N : ℝ) - 1)) hst
    (fun x hx => (hd x (hs.trans_le hx.1)).continuousAt.continuousWithinAt) (fun x hx => hd x (hs.trans hx.1))
  have hξ0 : 0 < ξ := hs.trans h1
  have hξ' : -(N : ℝ) * ξ ^ (-(N : ℝ) - 1) = (t ^ (-(N : ℝ)) - s ^ (-(N : ℝ))) / (t - s) := hξ
  rw [eq_div_iff (sub_pos.2 hst).ne', rpow_eq_inv_pow hξ0.le (N + 1) (y := -(N : ℝ) - 1) (by push_cast; ring),
    rpow_eq_inv_pow (hs.trans hst).le N rfl, rpow_eq_inv_pow hs.le N rfl] at hξ'
  exact ⟨ξ, h1, h2, by linarith⟩

theorem inv_pow_add_two (N : ℕ) (t : ℝ) : (t ^ (N + 2))⁻¹ = (t ^ N)⁻¹ * (t ^ 2)⁻¹ := by
  rw [pow_add, mul_inv]

/-- If `ρ ≤ t` then `t^{-M} ≤ ρ^{-M}`. -/
theorem inv_pow_le_inv_pow (M : ℕ) {ρ t : ℝ} (hρ : 0 < ρ) (h : ρ ≤ t) : (t ^ M)⁻¹ ≤ (ρ ^ M)⁻¹ :=
  inv_anti₀ (pow_pos hρ M) (pow_le_pow_left₀ hρ.le h M)

theorem inv_half_pow (M : ℕ) (r : ℝ) : ((r / 2) ^ M)⁻¹ = 2 ^ M * (r ^ M)⁻¹ := by
  rw [div_pow, inv_div, div_eq_mul_inv]

/-- The case `R₀ ≤ |x| ≤ r/2` (`chapter-solutions.tex`, lines 2349-2359): if `K t^{-2} ≤ a/4` and `t ≤ r/2`, then
`g ≥ a t^{-N} - K t^{-N-2} ≥ (3a/4) t^{-N} > a r^{-N}`. -/
theorem levelset_case_half {N : ℕ} (hN : 1 ≤ N) {a K t r g : ℝ} (ha : 0 < a) (ht : 0 < t)
    (h4K : 4 * K ≤ a * t ^ 2) (htr : t ≤ r / 2) (hg : a * (t ^ N)⁻¹ - K * (t ^ (N + 2))⁻¹ ≤ g) :
    a * (r ^ N)⁻¹ ≤ g := by
  have hr : 0 < r := by linarith
  have hP : 0 < (t ^ N)⁻¹ := inv_pos.2 (pow_pos ht N)
  have hQ : 0 < (r ^ N)⁻¹ := inv_pos.2 (pow_pos hr N)
  have hE : 0 < (t ^ 2)⁻¹ := inv_pos.2 (pow_pos ht 2)
  have h1 : K * (t ^ 2)⁻¹ ≤ a / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos ht 2)]
    linarith
  have h1' : K * (t ^ (N + 2))⁻¹ ≤ a / 4 * (t ^ N)⁻¹ := by
    rw [inv_pow_add_two]
    calc K * ((t ^ N)⁻¹ * (t ^ 2)⁻¹) = K * (t ^ 2)⁻¹ * (t ^ N)⁻¹ := by ring
      _ ≤ a / 4 * (t ^ N)⁻¹ := mul_le_mul_of_nonneg_right h1 hP.le
  have h2 : 2 ^ N * (r ^ N)⁻¹ ≤ (t ^ N)⁻¹ := by
    rw [← inv_half_pow]
    exact inv_pow_le_inv_pow N ht htr
  have h3 : (2 : ℝ) ≤ 2 ^ N := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN
  have h4 : 2 * (r ^ N)⁻¹ ≤ (t ^ N)⁻¹ := (mul_le_mul_of_nonneg_right h3 hQ.le).trans h2
  have h5 : a * (2 * (r ^ N)⁻¹) ≤ a * (t ^ N)⁻¹ := mul_le_mul_of_nonneg_left h4 ha.le
  have h6 : 0 < a * (r ^ N)⁻¹ := mul_pos ha hQ
  linarith

theorem inv_pow_succ_mul_div (M : ℕ) {r : ℝ} (C : ℝ) : (r ^ M)⁻¹ * (C / r) = C * (r ^ (M + 1))⁻¹ := by
  rw [pow_succ, mul_inv, div_eq_mul_inv]
  ring

/-- The case `r/2 < |x| < r - C/r` (`chapter-solutions.tex`, lines 2360-2368): by the mean value theorem
`|x|^{2-d} - r^{2-d} ≥ (d-2) C r^{-d}`, the error is at most `2^d K r^{-d}`, and `a (d-2) C ≥ 2^d K`. -/
theorem levelset_case_near {N : ℕ} {a K t r C g : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hr : 0 < r) (hC : 0 ≤ C)
    (htl : r / 2 < t) (htu : t < r - C / r) (hCK : 2 ^ (N + 2) * K ≤ a * N * C)
    (hg : a * (t ^ N)⁻¹ - K * (t ^ (N + 2))⁻¹ ≤ g) : a * (r ^ N)⁻¹ ≤ g := by
  have ht : 0 < t := by linarith
  have hCr : 0 ≤ C / r := div_nonneg hC hr.le
  have htr : t < r := by linarith
  have hQ : 0 < (r ^ (N + 2))⁻¹ := inv_pos.2 (pow_pos hr _)
  obtain ⟨ξ, hξt, hξr, hmv⟩ := mvt_inv_pow N ht htr
  have hξ0 : 0 < ξ := ht.trans hξt
  have hinv : (r ^ (N + 1))⁻¹ ≤ (ξ ^ (N + 1))⁻¹ := inv_pow_le_inv_pow (N + 1) hξ0 hξr.le
  have hmain : (N : ℝ) * C * (r ^ (N + 2))⁻¹ ≤ (t ^ N)⁻¹ - (r ^ N)⁻¹ := by
    calc (N : ℝ) * C * (r ^ (N + 2))⁻¹ = N * ((r ^ (N + 1))⁻¹ * (C / r)) := by
          rw [inv_pow_succ_mul_div (N + 1) C]
          ring
      _ ≤ N * ((ξ ^ (N + 1))⁻¹ * (r - t)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hinv (by linarith) hCr (inv_pos.2 (pow_pos hξ0 _)).le) (Nat.cast_nonneg N)
      _ = (t ^ N)⁻¹ - (r ^ N)⁻¹ := by
          rw [hmv]
          ring
  have herr : K * (t ^ (N + 2))⁻¹ ≤ K * (2 ^ (N + 2) * (r ^ (N + 2))⁻¹) := by
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [← inv_half_pow]
    exact inv_pow_le_inv_pow (N + 2) (by linarith) htl.le
  have h1 := mul_le_mul_of_nonneg_left hmain ha.le
  have h2 := mul_le_mul_of_nonneg_right hCK hQ.le
  have e : a * ((N : ℝ) * C * (r ^ (N + 2))⁻¹) = a * N * C * (r ^ (N + 2))⁻¹ := by ring
  have e' : K * (2 ^ (N + 2) * (r ^ (N + 2))⁻¹) = 2 ^ (N + 2) * K * (r ^ (N + 2))⁻¹ := by ring
  rw [e] at h1
  rw [e'] at herr
  linarith

/-- The case `|x| > r + C/r` (`chapter-solutions.tex`, lines 2370-2377): by the mean value theorem
`r^{2-d} - |x|^{2-d} ≥ (d-2) C |x|^{-d}`, the error is at most `K |x|^{-d}`, and `a (d-2) C ≥ 2^d K ≥ K`. -/
theorem levelset_case_far {N : ℕ} (hN : 1 ≤ N) {a K t r C g : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hr : 0 < r)
    (hC : 0 ≤ C) (ht : r + C / r < t) (hCK : 2 ^ (N + 2) * K ≤ a * N * C)
    (hg : g ≤ a * (t ^ N)⁻¹ + K * (t ^ (N + 2))⁻¹) : g < a * (r ^ N)⁻¹ := by
  have hCr : 0 ≤ C / r := div_nonneg hC hr.le
  have hrt : r < t := by linarith
  have ht0 : 0 < t := by linarith
  have hQ : 0 < (t ^ (N + 2))⁻¹ := inv_pos.2 (pow_pos ht0 _)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨ξ, hξr, hξt, hmv⟩ := mvt_inv_pow N hr hrt
  have hξ0 : 0 < ξ := hr.trans hξr
  have hξinv : 0 < (ξ ^ (N + 1))⁻¹ := inv_pos.2 (pow_pos hξ0 _)
  have hinv : (t ^ (N + 1))⁻¹ ≤ (ξ ^ (N + 1))⁻¹ := inv_pow_le_inv_pow (N + 1) hξ0 hξt.le
  have hCt : C / t ≤ C / r := div_le_div_of_nonneg_left hC hr hrt.le
  have hmain : (N : ℝ) * C * (t ^ (N + 2))⁻¹ < (r ^ N)⁻¹ - (t ^ N)⁻¹ := by
    calc (N : ℝ) * C * (t ^ (N + 2))⁻¹ = N * ((t ^ (N + 1))⁻¹ * (C / t)) := by
          rw [inv_pow_succ_mul_div (N + 1) C]
          ring
      _ ≤ N * ((ξ ^ (N + 1))⁻¹ * (C / r)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hinv hCt (div_nonneg hC ht0.le) hξinv.le) hNR.le
      _ < N * ((ξ ^ (N + 1))⁻¹ * (t - r)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) hξinv) hNR
      _ = (r ^ N)⁻¹ - (t ^ N)⁻¹ := by
          rw [hmv]
          ring
  have h2 : (1 : ℝ) ≤ 2 ^ (N + 2) := one_le_pow₀ (by norm_num)
  have h3 : K ≤ 2 ^ (N + 2) * K := le_mul_of_one_le_left hK h2
  have h4 := mul_le_mul_of_nonneg_right (h3.trans hCK) hQ.le
  have h1 := mul_lt_mul_of_pos_left hmain ha
  have e : a * ((N : ℝ) * C * (t ^ (N + 2))⁻¹) = a * N * C * (t ^ (N + 2))⁻¹ := by ring
  rw [e] at h1
  linarith

/-- The choice of the constants and of the radius (`chapter-solutions.tex`, lines 2334-2346) and the three cases
(lines 2349-2380), for a function `g` with `|g - a nrm^{-N}| ≤ K nrm^{-N-2}` where `nrm ≥ R`, bounded below by a
positive constant on each set `{nrm < ρ}`. -/
theorem levelset_real {X : Type*} (nrm g : X → ℝ) {N : ℕ} (hN : 1 ≤ N) {a K R : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    (hasym : ∀ x, R ≤ nrm x → |g x - a * (nrm x ^ N)⁻¹| ≤ K * (nrm x ^ (N + 2))⁻¹)
    (hpos : ∀ ρ : ℝ, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ x, nrm x < ρ → g₀ ≤ g x) :
    ∃ c ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ₀ → ∃ r : ℝ, 1 ≤ r ∧
      (∀ x, nrm x < r - c / r → ℓ ≤ g x) ∧ ∀ x, ℓ ≤ g x → nrm x ≤ r + c / r := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  -- `R₀ ≥ max R 1` with `4 K ≤ a t²` for `t ≥ R₀`
  obtain ⟨R₀, hR₀R, hR₀1, h4K⟩ : ∃ R₀ : ℝ, R ≤ R₀ ∧ 1 ≤ R₀ ∧ ∀ t, R₀ ≤ t → 4 * K ≤ a * t ^ 2 := by
    refine ⟨max R 1 + 4 * K / a, ?_, ?_, fun t ht => ?_⟩
    · have := le_max_left R 1
      have h0 : 0 ≤ 4 * K / a := div_nonneg (by linarith) ha.le
      linarith
    · have := le_max_right R 1
      have h0 : 0 ≤ 4 * K / a := div_nonneg (by linarith) ha.le
      linarith
    · have hm := le_max_right R 1
      have h0 : 0 ≤ 4 * K / a := div_nonneg (by linarith) ha.le
      have ht1 : 1 ≤ t := by linarith
      have h1 : 4 * K / a ≤ t := by linarith
      rw [div_le_iff₀ ha] at h1
      have h3 : a * t ≤ a * t ^ 2 := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_le_mul_of_nonneg_left ht1 (by linarith : (0 : ℝ) ≤ t)]) ha.le
      linarith
  obtain ⟨g₀, hg₀, hsmall⟩ := hpos R₀
  have hR₀0 : 0 < R₀ := by linarith
  -- `C` with `a N C = 2^{N+2} K + 1 > 2^{N+2} K`
  have hCeq : a * N * ((2 ^ (N + 2) * K + 1) / (a * N)) = 2 ^ (N + 2) * K + 1 := by
    rw [mul_div_assoc']
    exact mul_div_cancel_left₀ _ (mul_pos ha hNR).ne'
  have hC0 : 0 ≤ (2 ^ (N + 2) * K + 1) / (a * N) :=
    div_nonneg (add_nonneg (mul_nonneg (by positivity) hK) zero_le_one) (mul_pos ha hNR).le
  have hCK : 2 ^ (N + 2) * K ≤ a * N * ((2 ^ (N + 2) * K + 1) / (a * N)) := by
    rw [hCeq]
    linarith
  refine ⟨(2 ^ (N + 2) * K + 1) / (a * N), min g₀ (a / (2 * R₀) ^ N),
    lt_min hg₀ (div_pos ha (pow_pos (by linarith) N)), fun ℓ hℓ hℓ₀ => ?_⟩
  have hℓg : ℓ ≤ g₀ := (hℓ₀.trans_le (min_le_left _ _)).le
  have hℓR : ℓ < a / (2 * R₀) ^ N := hℓ₀.trans_le (min_le_right _ _)
  -- the radius `r` with `a r^{-N} = ℓ`
  have hrN : ((a / ℓ) ^ ((N : ℝ)⁻¹)) ^ N = a / ℓ := Real.rpow_inv_natCast_pow (div_pos ha hℓ).le (by omega)
  have hr0 : 0 < (a / ℓ) ^ ((N : ℝ)⁻¹) := Real.rpow_pos_of_pos (div_pos ha hℓ) _
  have hℓeq : a * (((a / ℓ) ^ ((N : ℝ)⁻¹)) ^ N)⁻¹ = ℓ := by
    rw [hrN, inv_div, mul_div_assoc']
    exact mul_div_cancel_left₀ _ ha.ne'
  have hr2R : 2 * R₀ ≤ (a / ℓ) ^ ((N : ℝ)⁻¹) := by
    refine (pow_le_pow_iff_left₀ (by linarith) hr0.le (by omega : N ≠ 0)).1 ?_
    rw [hrN, le_div_iff₀ hℓ]
    rw [lt_div_iff₀ (pow_pos (by linarith) N)] at hℓR
    linarith [mul_comm ℓ ((2 * R₀) ^ N)]
  refine ⟨(a / ℓ) ^ ((N : ℝ)⁻¹), by linarith, fun x hx => ?_, fun x hx => ?_⟩
  · -- the inner inclusion
    by_cases h1 : nrm x < R₀
    · exact hℓg.trans (hsmall x h1)
    · rw [not_lt] at h1
      have hx0 : 0 < nrm x := by linarith
      have hlow : a * (nrm x ^ N)⁻¹ - K * (nrm x ^ (N + 2))⁻¹ ≤ g x := by
        have := (abs_le.1 (hasym x (hR₀R.trans h1))).1
        linarith
      by_cases h2 : nrm x ≤ (a / ℓ) ^ ((N : ℝ)⁻¹) / 2
      · exact hℓeq.ge.trans (levelset_case_half hN ha hx0 (h4K _ h1) h2 hlow)
      · rw [not_le] at h2
        exact hℓeq.ge.trans (levelset_case_near ha hK hr0 hC0 h2 hx hCK hlow)
  · -- the outer inclusion
    by_contra hcon
    rw [not_le] at hcon
    have hCr : 0 ≤ (2 ^ (N + 2) * K + 1) / (a * N) / (a / ℓ) ^ ((N : ℝ)⁻¹) := div_nonneg hC0 hr0.le
    have hxR : R ≤ nrm x := by linarith
    have hup : g x ≤ a * (nrm x ^ N)⁻¹ + K * (nrm x ^ (N + 2))⁻¹ := by
      have := (abs_le.1 (hasym x hxR)).2
      linarith
    have := levelset_case_far hN ha hK hr0 hC0 hcon hCK hup
    rw [hℓeq] at this
    linarith

/-- A positive function on a finite set is bounded below by a positive constant. FILL (`chapter-solutions.tex`,
lines 2345-2346, "the finitely many sites with `|x| < R₀` belong to `L_ℓ`"): `𝒢 > 0` (`l.crude-potential`) on the
finitely many sites with `|x| < R₀` has a positive minimum `g₀`, and `ℓ < g₀` is the first half of "sufficiently
large `r`"; its second half is `r ≥ 2R₀` (`ℓ < a/(2R₀)^N` in `x_greenlevelsets`). -/
theorem exists_pos_le_of_finite {X : Type*} {S : Set X} (hS : S.Finite) (g : X → ℝ) (hg : ∀ x ∈ S, 0 < g x) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ x ∈ S, g₀ ≤ g x := by
  by_cases hne : hS.toFinset.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hS.toFinset.exists_min_image g hne
    exact ⟨g x₀, hg x₀ (hS.mem_toFinset.1 hx₀), fun x hx => hmin x (hS.mem_toFinset.2 hx)⟩
  · refine ⟨1, one_pos, fun x hx => absurd ⟨x, hS.mem_toFinset.2 hx⟩ hne⟩

/-- `a_d > 0` for `d ≥ 3` (FILL: used at line 2334 when solving `ℓ = a_d r^{2-d}` for `r`). -/
theorem greenConstAd_pos {d : ℕ} (hd : 3 ≤ d) : 0 < greenConstAd d := by
  unfold greenConstAd
  have h1 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have h2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact div_pos one_pos (mul_pos (mul_pos h1 h2) (GreenContinuum.unitBallVolume_pos d))

/-- `x.greenlevelsets` (`chapter-solutions.tex`, lines 2333-2380): for `d ≥ 3` there are `c` and `ℓ₀ > 0` such that
for every `0 < ℓ < ℓ₀` there is `r ≥ 1` with `𝔹^∙(0, r - c/r) ⊂ {𝒢 ≥ ℓ} ⊂ {|x| ≤ r + c/r}`. FILL (row "the finitely
many sites with `|x| < R₀` belong to `L_ℓ`", lines 2345-2346): `𝒢 > 0` there by `l.crude-potential`, and the sites
are finitely many (`hpos`, `exists_pos_le_of_finite`). -/
theorem greenlevelsets {d : ℕ} (hd : 3 ≤ d) :
    ∃ c ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ₀ → ∃ r : ℝ, 1 ≤ r ∧
      zdBall d (r - c / r) ⊆ {x | ℓ ≤ zdGreen d x} ∧ {x | ℓ ≤ zdGreen d x} ⊆ {x | zdNorm x ≤ r + c / r} := by
  obtain ⟨N, rfl⟩ : ∃ N, d = N + 2 := ⟨d - 2, by omega⟩
  obtain ⟨K, R, hKR⟩ := BallGreens.greenasymp_of_three hd
  have hGpos := (KilledGreen.crude_potential (N + 2) hd).1
  -- the asymptotics with natural powers, for `|x| ≥ max R 1`
  have hasym : ∀ x : Fin (N + 2) → ℤ, max R 1 ≤ zdNorm x →
      |zdGreen (N + 2) x - greenConstAd (N + 2) * (zdNorm x ^ N)⁻¹| ≤ |K| * (zdNorm x ^ (N + 2))⁻¹ := by
    intro x hx
    have hx0 : 0 < zdNorm x := lt_of_lt_of_le one_pos ((le_max_right R 1).trans hx)
    have h := hKR x ((le_max_left R 1).trans hx)
    have e1 : zdNorm x ^ (2 - ((N + 2 : ℕ) : ℝ)) = (zdNorm x ^ N)⁻¹ := by
      rw [show (2 - ((N + 2 : ℕ) : ℝ)) = -((N : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hx0.le,
        Real.rpow_natCast]
    have e2 : zdNorm x ^ (-((N + 2 : ℕ) : ℝ)) = (zdNorm x ^ (N + 2))⁻¹ := by
      rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
    rw [e1, e2] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (inv_pos.2 (pow_pos hx0 _)).le)
  have hpos : ∀ ρ : ℝ, ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ x : Fin (N + 2) → ℤ, zdNorm x < ρ → g₀ ≤ zdGreen (N + 2) x :=
    fun ρ => exists_pos_le_of_finite (PolynomialGrowth.finite_zdBall ρ) (zdGreen (N + 2)) fun x _ => hGpos x
  obtain ⟨c, ℓ₀, hℓ₀, h⟩ := levelset_real (X := Fin (N + 2) → ℤ) zdNorm (zdGreen (N + 2)) (by omega : 1 ≤ N)
    (greenConstAd_pos hd) (abs_nonneg K) hasym hpos
  refine ⟨c, ℓ₀, hℓ₀, fun ℓ hℓ hℓlt => ?_⟩
  obtain ⟨r, hr, h1, h2⟩ := h ℓ hℓ hℓlt
  exact ⟨r, hr, fun x hx => h1 x hx, fun x hx => h2 x hx⟩

end LaplacianGrowth.ExercisesBall
