import LaplacianGrowth.Potential.ExercisesBallPath
import LaplacianGrowth.Potential.ExercisesBallLevelSets
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Green function of a ball near the boundary

The solution of the exercise `x.greenball` of `chapter-discrete-potential-theory.tex` (book pin `65beea4`;
`chapter-solutions.tex`, lines 2258-2289). With `s = r + 1 - |x|`, for `r/2 ≤ |x| < r`:

* by `l.ballgreens`(a) and the mean value theorem, `𝒢_B(0, x) ≤ C s / r^{d-1}` (lines 2259-2266);
* for `s ≥ K` the main term of `l.ballgreens`(a) is at least `c s r^{1-d}` and its error at most `C r^{1-d}`, which
  gives the reverse inequality for `K` large (lines 2267-2269);
* for `1 < s < K`, the path toward the origin (lines 2271-2286, the lattice part is in `ExercisesBallPath`);
* the constants are adjusted for bounded `r` (line 2289).

The main term and the error of `l.ballgreens`(a) are multiplied by `r^{d-1}`: `ker_two` (`d = 2`) and `ker_three`
(`d ≥ 3`) give `c₁ (r - |x|) - E ≤ 𝒢_B(0, x) r^{d-1} ≤ C₁ (r - |x|) + E`, and `ball_two_sided` is the rest of the
solution.
-/

namespace LaplacianGrowth.ExercisesBall

open LaplacianGrowth

/-- The mean value theorem for `log` on `[s, t]`, `0 < s < t`: `log t - log s = (t - s)/ξ` for some `s < ξ < t`. -/
theorem mvt_log {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ ξ : ℝ, s < ξ ∧ ξ < t ∧ Real.log t - Real.log s = ξ⁻¹ * (t - s) := by
  obtain ⟨ξ, ⟨h1, h2⟩, hξ⟩ := exists_hasDerivAt_eq_slope Real.log (fun x : ℝ => x⁻¹) hst
    (fun x hx => (Real.hasDerivAt_log (hs.trans_le hx.1).ne').continuousAt.continuousWithinAt)
    (fun x hx => Real.hasDerivAt_log (hs.trans hx.1).ne')
  have hξ' : ξ⁻¹ = (Real.log t - Real.log s) / (t - s) := hξ
  rw [eq_div_iff (sub_pos.2 hst).ne'] at hξ'
  exact ⟨ξ, h1, h2, hξ'.symm⟩

/-- `l.ballgreens`(a) and the mean value theorem, `d = 2` (`chapter-solutions.tex`, lines 2259-2269): for
`r/2 ≤ t < r`, the main term `(1/2π) log (r/t)` times `r` is between `(1/2π)(r - t)` and `(1/2π) 2 (r - t)`, and the
error `C (r⁻¹ + t⁻²)` times `r` is at most `3C`. -/
theorem ker_two {C r t U : ℝ} (hC : 0 ≤ C) (hr : 2 ≤ r) (ht : r / 2 ≤ t) (htr : t < r)
    (h : |U - 1 / (2 * Real.pi) * Real.log (r / t)| ≤ C * (r⁻¹ + (t ^ 2)⁻¹)) :
    1 / (2 * Real.pi) * (r - t) - 3 * C ≤ U * r ∧ U * r ≤ 1 / (2 * Real.pi) * (2 * (r - t)) + 3 * C := by
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have ha : 0 < 1 / (2 * Real.pi) := div_pos one_pos (mul_pos two_pos Real.pi_pos)
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 1 / (2 * Real.pi) := ⟨_, rfl⟩
  rw [← hadef] at h ha ⊢
  obtain ⟨ξ, hξt, hξr, hmv⟩ := mvt_log ht0 htr
  have hξ0 : 0 < ξ := ht0.trans hξt
  rw [Real.log_div hr0.ne' ht0.ne', hmv] at h
  have hw1 : 1 ≤ r / ξ := (one_le_div hξ0).2 hξr.le
  have hw2 : r / ξ ≤ 2 := (div_le_iff₀ hξ0).2 (by linarith)
  have hrt : 0 ≤ r - t := by linarith
  have hL : ξ⁻¹ * (r - t) * r = (r - t) * (r / ξ) := by ring
  have hL1 : (r - t) * 1 ≤ (r - t) * (r / ξ) := mul_le_mul_of_nonneg_left hw1 hrt
  have hL2 : (r - t) * (r / ξ) ≤ (r - t) * 2 := mul_le_mul_of_nonneg_left hw2 hrt
  have ht1 : 1 ≤ t := by linarith
  have htt : r / 2 ≤ t * t := by
    have := mul_le_mul_of_nonneg_right ht1 ht0.le
    linarith
  have he1 : (t ^ 2)⁻¹ * r ≤ 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ (pow_pos ht0 2), pow_two]
    linarith
  have he : C * (r⁻¹ + (t ^ 2)⁻¹) * r ≤ 3 * C := by
    calc C * (r⁻¹ + (t ^ 2)⁻¹) * r = C * (r⁻¹ * r + (t ^ 2)⁻¹ * r) := by ring
      _ ≤ C * (1 + 2) := by
          rw [inv_mul_cancel₀ hr0.ne']
          exact mul_le_mul_of_nonneg_left (by linarith) hC
      _ = 3 * C := by ring
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = C * (r⁻¹ + (t ^ 2)⁻¹) := ⟨_, rfl⟩
  rw [← hedef] at h he
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have m1 : (a * (ξ⁻¹ * (r - t)) - e) * r ≤ U * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
  have m2 : U * r ≤ (a * (ξ⁻¹ * (r - t)) + e) * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
  have e1 : (a * (ξ⁻¹ * (r - t)) - e) * r = a * (ξ⁻¹ * (r - t) * r) - e * r := by ring
  have e2 : (a * (ξ⁻¹ * (r - t)) + e) * r = a * (ξ⁻¹ * (r - t) * r) + e * r := by ring
  rw [e1, hL] at m1
  rw [e2, hL] at m2
  have n1 := mul_le_mul_of_nonneg_left hL1 ha.le
  have n2 := mul_le_mul_of_nonneg_left hL2 ha.le
  rw [mul_one] at n1
  constructor <;> linarith

/-- `l.ballgreens`(a) and the mean value theorem, `d = M + 2 ≥ 3` (`chapter-solutions.tex`, lines 2259-2269): for
`r/2 ≤ t < r`, the main term `a (t^{-M} - r^{-M})` times `r^{M+1}` is between `a M (r - t)` and
`a M 2^{M+1} (r - t)`, and the error `C (r^{-M-1} + t^{-M-2})` times `r^{M+1}` is at most `(1 + 2^{M+2}) C`. -/
theorem ker_three (M : ℕ) {a C r t U : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hr : 2 ≤ r) (ht : r / 2 ≤ t) (htr : t < r)
    (h : |U - a * ((t ^ M)⁻¹ - (r ^ M)⁻¹)| ≤ C * ((r ^ (M + 1))⁻¹ + (t ^ (M + 2))⁻¹)) :
    a * M * (r - t) - (1 + 2 ^ (M + 2)) * C ≤ U * r ^ (M + 1) ∧
      U * r ^ (M + 1) ≤ a * M * (2 ^ (M + 1) * (r - t)) + (1 + 2 ^ (M + 2)) * C := by
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have hP : 0 < r ^ (M + 1) := pow_pos hr0 _
  obtain ⟨ξ, hξt, hξr, hmv⟩ := mvt_inv_pow M ht0 htr
  have hξ0 : 0 < ξ := ht0.trans hξt
  rw [hmv] at h
  have hw1 : 1 ≤ (ξ ^ (M + 1))⁻¹ * r ^ (M + 1) := by
    rw [inv_mul_eq_div, one_le_div (pow_pos hξ0 _)]
    exact pow_le_pow_left₀ hξ0.le hξr.le _
  have hw2 : (ξ ^ (M + 1))⁻¹ * r ^ (M + 1) ≤ 2 ^ (M + 1) := by
    rw [inv_mul_eq_div, div_le_iff₀ (pow_pos hξ0 _), ← mul_pow]
    exact pow_le_pow_left₀ hr0.le (by linarith) _
  have hrt : 0 ≤ (M : ℝ) * (r - t) := mul_nonneg (Nat.cast_nonneg M) (by linarith)
  have hL : (M : ℝ) * (ξ ^ (M + 1))⁻¹ * (r - t) * r ^ (M + 1) =
      M * (r - t) * ((ξ ^ (M + 1))⁻¹ * r ^ (M + 1)) := by ring
  have hL1 := mul_le_mul_of_nonneg_left hw1 hrt
  have hL2 := mul_le_mul_of_nonneg_left hw2 hrt
  have he1 : (r ^ (M + 1))⁻¹ * r ^ (M + 1) = 1 := inv_mul_cancel₀ hP.ne'
  have he2 : (t ^ (M + 2))⁻¹ * r ^ (M + 1) ≤ 2 ^ (M + 2) := by
    rw [inv_mul_eq_div, div_le_iff₀ (pow_pos ht0 _)]
    calc r ^ (M + 1) ≤ r ^ (M + 2) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (2 * t) ^ (M + 2) := pow_le_pow_left₀ hr0.le (by linarith) _
      _ = 2 ^ (M + 2) * t ^ (M + 2) := mul_pow _ _ _
  have he : C * ((r ^ (M + 1))⁻¹ + (t ^ (M + 2))⁻¹) * r ^ (M + 1) ≤ (1 + 2 ^ (M + 2)) * C := by
    calc C * ((r ^ (M + 1))⁻¹ + (t ^ (M + 2))⁻¹) * r ^ (M + 1) =
          C * ((r ^ (M + 1))⁻¹ * r ^ (M + 1) + (t ^ (M + 2))⁻¹ * r ^ (M + 1)) := by ring
      _ ≤ C * (1 + 2 ^ (M + 2)) := by
          rw [he1]
          exact mul_le_mul_of_nonneg_left (by linarith) hC
      _ = (1 + 2 ^ (M + 2)) * C := by ring
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = C * ((r ^ (M + 1))⁻¹ + (t ^ (M + 2))⁻¹) := ⟨_, rfl⟩
  rw [← hedef] at h he
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have m1 : (a * ((M : ℝ) * (ξ ^ (M + 1))⁻¹ * (r - t)) - e) * r ^ (M + 1) ≤ U * r ^ (M + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hP.le
  have m2 : U * r ^ (M + 1) ≤ (a * ((M : ℝ) * (ξ ^ (M + 1))⁻¹ * (r - t)) + e) * r ^ (M + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hP.le
  have e1 : (a * ((M : ℝ) * (ξ ^ (M + 1))⁻¹ * (r - t)) - e) * r ^ (M + 1) =
      a * ((M : ℝ) * (ξ ^ (M + 1))⁻¹ * (r - t) * r ^ (M + 1)) - e * r ^ (M + 1) := by ring
  have e2 : (a * ((M : ℝ) * (ξ ^ (M + 1))⁻¹ * (r - t)) + e) * r ^ (M + 1) =
      a * ((M : ℝ) * (ξ ^ (M + 1))⁻¹ * (r - t) * r ^ (M + 1)) + e * r ^ (M + 1) := by ring
  rw [e1, hL] at m1
  rw [e2, hL] at m2
  have n1 := mul_le_mul_of_nonneg_left hL1 ha
  have n2 := mul_le_mul_of_nonneg_left hL2 ha
  rw [mul_one] at n1
  constructor <;> linarith

/-- Bounded `r` (line 2289, "adjusting the constants for bounded `r`", FILL): for `|x| < r < r₀`, the path from the
origin to `x` (`origin_le_pow_mul`) and `2d G(0) ≥ 1` give `G(x) ≥ (2d)^{-(⌈r₀²⌉ + 1)}`. -/
theorem inv_pow_le_of_lt {d : ℕ} (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) (hg : ∀ x, 0 ≤ g x) {r r₀ : ℝ}
    (hsuper : ∀ x, zdNorm x < r → (zd d).laplacian g x ≤ 0) (hzero : 1 ≤ 2 * d * g 0) {x : Fin d → ℤ}
    (hx : zdNorm x < r) (hrr : r < r₀) :
    1 / (2 * (d : ℝ)) ^ (⌈r₀ ^ 2⌉₊ + 1) ≤ g x := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hxn := BallExit.zdNorm_nonneg x
  have hB : (0 : ℝ) < (2 * (d : ℝ)) ^ (⌈r₀ ^ 2⌉₊ + 1) := pow_pos (by linarith) _
  have hn : BallExit.nsq x ≤ (⌈r₀ ^ 2⌉₊ : ℝ) := by
    have h1 := BallExit.zdNorm_sq x
    have h3 : zdNorm x ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hxn (by linarith) 2
    have h4 := Nat.le_ceil (r₀ ^ 2)
    linarith
  have h1 := origin_le_pow_mul hd g hg r hsuper _ x hx hn
  have h3 : 1 ≤ (2 * (d : ℝ)) ^ (⌈r₀ ^ 2⌉₊ + 1) * g x := by
    calc (1 : ℝ) ≤ 2 * d * g 0 := hzero
      _ ≤ 2 * d * ((2 * d) ^ ⌈r₀ ^ 2⌉₊ * g x) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (2 * (d : ℝ)) ^ (⌈r₀ ^ 2⌉₊ + 1) * g x := by ring
  exact (div_le_iff₀' hB).2 h3

/-- The path argument for `1 < s < K` (lines 2271-2286): for `r ≥ 2K + d`, the sites `y` with `s(y) ≥ K` have
`G(y) r^p ≥ c₁` (lines 2267-2269, with `c₁ K = 2c₁ + 2E`), and the path toward the origin (`path_lower`, at most
`⌈2dK⌉` steps, each losing at most a factor `2d`) gives `G(x) r^p ≥ c₁ (2d)^{-⌈2dK⌉}`. -/
theorem path_lower_mul_pow {d : ℕ} (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) (hg : ∀ x, 0 ≤ g x) {p : ℕ}
    {r K c₁ E : ℝ} (hc₁ : 0 < c₁) (hE : 0 ≤ E) (hcK : c₁ * K = 2 * c₁ + 2 * E) (hP : 0 < r ^ p) (hrr : 2 * K + d ≤ r)
    (hsuper : ∀ x, zdNorm x < r → (zd d).laplacian g x ≤ 0)
    (hker : ∀ y : Fin d → ℤ, zdNorm y < r → r / 2 ≤ zdNorm y → c₁ * (r - zdNorm y) - E ≤ g y * r ^ p)
    {x : Fin d → ℤ} (hx : zdNorm x < r) (hx2 : r / 2 ≤ zdNorm x) :
    c₁ / (2 * (d : ℝ)) ^ ⌈2 * (d : ℝ) * K⌉₊ ≤ g x * r ^ p := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : (0 : ℝ) < (2 * (d : ℝ)) ^ ⌈2 * (d : ℝ) * K⌉₊ := pow_pos (by linarith) _
  have hbase : ∀ y : Fin d → ℤ, zdNorm y < r → r / 2 ≤ zdNorm y → K ≤ r + 1 - zdNorm y →
      c₁ / r ^ p ≤ g y := by
    intro y hy hy2 hyK
    have h1 := hker y hy hy2
    have h2 := mul_le_mul_of_nonneg_left hyK hc₁.le
    rw [hcK] at h2
    rw [div_le_iff₀ hP]
    linarith
  have hm : K - (⌈2 * (d : ℝ) * K⌉₊ : ℝ) / (2 * d) ≤ r + 1 - zdNorm x := by
    have h1 := Nat.le_ceil (2 * (d : ℝ) * K)
    have h2 : K ≤ (⌈2 * (d : ℝ) * K⌉₊ : ℝ) / (2 * d) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  have h1 := path_lower hd g hg hrr hsuper hbase _ x hx hx2 hm
  rw [div_le_iff₀ hP] at h1
  rw [div_le_iff₀' hA]
  linarith

/-- The solution of `x.greenball` from the two-sided form of `l.ballgreens`(a) (`chapter-solutions.tex`, lines
2259-2289), for a family `G r` of nonnegative functions with `ΔG_r ≤ 0` on the ball and `2d G_r(0) ≥ 1`:
the upper bound (lines 2259-2266); the lower bound for `s ≥ K`, `K = 2 + 2E/c₁` (lines 2267-2269); the path argument
for `1 < s < K` and `r ≥ 2K + d` (lines 2271-2286, `path_lower_mul_pow`); bounded `r` (line 2289, FILL,
`inv_pow_le_of_lt`). -/
theorem ball_two_sided {d : ℕ} (hd : 1 ≤ d) (p : ℕ) (G : ℝ → (Fin d → ℤ) → ℝ) (hG : ∀ r x, 0 ≤ G r x)
    (hsuper : ∀ r x, zdNorm x < r → (zd d).laplacian (G r) x ≤ 0) (hzero : ∀ r, 0 < r → 1 ≤ 2 * d * G r 0)
    {c₁ C₁ E : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hE : 0 ≤ E)
    (hker : ∀ r : ℝ, 2 ≤ r → ∀ x : Fin d → ℤ, zdNorm x < r → r / 2 ≤ zdNorm x →
      c₁ * (r - zdNorm x) - E ≤ G r x * r ^ p ∧ G r x * r ^ p ≤ C₁ * (r - zdNorm x) + E) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 2 ≤ r → ∀ x : Fin d → ℤ, zdNorm x < r → r / 2 ≤ zdNorm x →
      c * (r + 1 - zdNorm x) ≤ G r x * r ^ p ∧ G r x * r ^ p ≤ C * (r + 1 - zdNorm x) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 + 2 * E / c₁ := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by
    have : 0 ≤ 2 * E / c₁ := div_nonneg (by linarith) hc₁.le
    rw [hKdef]
    linarith
  have hK0 : 0 < K := by linarith
  have hcK : c₁ * K = 2 * c₁ + 2 * E := by
    rw [hKdef, mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hc₁.ne']
    ring
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀ : ℝ, r₀ = 2 * K + d := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ + 1 := by
    rw [hr₀def]
    linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (2 * (d : ℝ)) ^ ⌈2 * (d : ℝ) * K⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (2 * (d : ℝ)) ^ (⌈r₀ ^ 2⌉₊ + 1) := ⟨_, rfl⟩
  have hA : 0 < A := by
    rw [hAdef]
    exact pow_pos (by linarith) _
  have hB : 0 < B := by
    rw [hBdef]
    exact pow_pos (by linarith) _
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (c₁ / 2) (min (c₁ / (A * K)) (1 / (B * (r₀ + 1)))) := ⟨_, rfl⟩
  have hc_1 : c ≤ c₁ / 2 := by
    rw [hcdef]
    exact min_le_left _ _
  have hc_2 : c ≤ c₁ / (A * K) := by
    rw [hcdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hc_3 : c ≤ 1 / (B * (r₀ + 1)) := by
    rw [hcdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : 0 < c := by
    rw [hcdef]
    exact lt_min (half_pos hc₁) (lt_min (div_pos hc₁ (mul_pos hA hK0)) (one_div_pos.2 (mul_pos hB hr₀)))
  refine ⟨c, C₁ + E + 1, hc0, by linarith, fun r hr x hx hx2 => ?_⟩
  obtain ⟨hlo, hhi⟩ := hker r hr x hx hx2
  have hr0 : 0 < r := by linarith
  have hxn := BallExit.zdNorm_nonneg x
  have hs1 : 1 < r + 1 - zdNorm x := by linarith
  have hs0 : 0 ≤ r + 1 - zdNorm x := by linarith
  have hP1 : 1 ≤ r ^ p := one_le_pow₀ (by linarith)
  have hP : 0 < r ^ p := by linarith
  constructor
  · by_cases hsK : K ≤ r + 1 - zdNorm x
    · -- `s ≥ K`
      have h1 := mul_le_mul_of_nonneg_right hc_1 hs0
      have h2 := mul_le_mul_of_nonneg_left hsK hc₁.le
      rw [hcK] at h2
      linarith
    · rw [not_le] at hsK
      by_cases hrr : r < r₀
      · -- bounded `r`
        have h4 : 1 / B ≤ G r x := by
          rw [hBdef]
          exact inv_pow_le_of_lt hd (G r) (hG r) (hsuper r) (hzero r hr0) hx hrr
        have h5 : G r x ≤ G r x * r ^ p := le_mul_of_one_le_right (hG r x) hP1
        have h6 := mul_le_mul_of_nonneg_right hc_3 hs0
        have h7 : 1 / (B * (r₀ + 1)) * (r + 1 - zdNorm x) ≤ 1 / (B * (r₀ + 1)) * (r₀ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.2 (mul_pos hB hr₀)).le
        have h8 : 1 / (B * (r₀ + 1)) * (r₀ + 1) = 1 / B := by
          rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hr₀.ne', mul_one, one_div]
        linarith
      · -- the path argument, `1 < s < K` and `r ≥ r₀`
        rw [not_lt] at hrr
        have h2 : c₁ / A ≤ G r x * r ^ p := by
          rw [hAdef]
          exact path_lower_mul_pow hd (G r) (hG r) hc₁ hE hcK hP (by rw [← hr₀def]; exact hrr) (hsuper r)
            (fun y hy hy2 => (hker r hr y hy hy2).1) hx hx2
        have h6 := mul_le_mul_of_nonneg_right hc_2 hs0
        have h7 : c₁ / (A * K) * (r + 1 - zdNorm x) ≤ c₁ / (A * K) * K :=
          mul_le_mul_of_nonneg_left hsK.le (div_pos hc₁ (mul_pos hA hK0)).le
        have h8 : c₁ / (A * K) * K = c₁ / A := by
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hK0.ne']
        linarith
  · have a1 := mul_le_mul_of_nonneg_left (by linarith : r - zdNorm x ≤ r + 1 - zdNorm x) hC₁
    have a2 := mul_le_mul_of_nonneg_left hs1.le hE
    linarith

/-- `x.greenball` from the two-sided form of `l.ballgreens`(a): `ball_two_sided` for `G_r = 𝒢_B(0, ·)`,
`B = 𝔹^∙(0, r)`, which is nonnegative, has `Δ𝒢_B(0, ·) = -δ_0 ≤ 0` on `B`
(`eq:discrete-killed-green-laplacian`), and `r^{d-1}` written as the real power of the statement. -/
theorem greenball_of_kernel {d : ℕ} (hd : 2 ≤ d) {c₁ C₁ E : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) (hE : 0 ≤ E)
    (hker : ∀ r : ℝ, 2 ≤ r → ∀ x : Fin d → ℤ, zdNorm x < r → r / 2 ≤ zdNorm x →
      c₁ * (r - zdNorm x) - E ≤ (zdKilledGreen d (zdBall d r) 0 x).toReal * r ^ (d - 1) ∧
        (zdKilledGreen d (zdBall d r) 0 x).toReal * r ^ (d - 1) ≤ C₁ * (r - zdNorm x) + E) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 2 ≤ r → ∀ x ∈ zdBall d r, x ∉ zdBall d (r / 2) →
      c * ((r + 1 - zdNorm x) / r ^ ((d : ℝ) - 1)) ≤ (zdKilledGreen d (zdBall d r) 0 x).toReal ∧
        (zdKilledGreen d (zdBall d r) 0 x).toReal ≤ C * ((r + 1 - zdNorm x) / r ^ ((d : ℝ) - 1)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c, C, hc, hC, h⟩ := ball_two_sided hd1 (d - 1)
    (fun r z => (zdKilledGreen d (zdBall d r) 0 z).toReal) (fun r z => ENNReal.toReal_nonneg)
    (fun r x hx => by
      have hp := KilledGreen.killedGreen_poisson hd1 (zdBall d r) (PolynomialGrowth.finite_zdBall r) 0 x hx
      show (zd d).laplacian (fun z => (zdKilledGreen d (zdBall d r) 0 z).toReal) x ≤ 0
      rw [hp]
      split_ifs <;> norm_num)
    (fun r hr => one_le_of_laplacian_eq (fun z => (zdKilledGreen d (zdBall d r) 0 z).toReal)
      (fun z => ENNReal.toReal_nonneg) 0 (by
        have hp := KilledGreen.killedGreen_poisson hd1 (zdBall d r) (PolynomialGrowth.finite_zdBall r) 0 0
          (BallGreens.zero_mem_zdBall hr)
        rw [hp]
        simp))
    hc₁ hC₁ hE hker
  refine ⟨c, C, hc, hC, fun r hr x hx hx2 => ?_⟩
  have hr0 : 0 < r := by linarith
  have hR : r ^ ((d : ℝ) - 1) = r ^ (d - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hd1, Nat.cast_one]
  have hP : 0 < r ^ (d - 1) := pow_pos hr0 _
  obtain ⟨h1, h2⟩ := h r hr x hx (not_lt.1 (show ¬ zdNorm x < r / 2 from hx2))
  rw [hR, mul_div_assoc', mul_div_assoc', div_le_iff₀ hP, le_div_iff₀ hP]
  exact ⟨h1, h2⟩

/-- `x.greenball` (`chapter-solutions.tex`, lines 2258-2289): for `d ≥ 2` there are `c, C > 0` with
`c (r + 1 - |x|)/r^{d-1} ≤ 𝒢_B(0, x) ≤ C (r + 1 - |x|)/r^{d-1}` for `r ≥ 2` and `r/2 ≤ |x| < r`,
`B = 𝔹^∙(0, r)`. -/
theorem greenball {d : ℕ} (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 2 ≤ r → ∀ x ∈ zdBall d r, x ∉ zdBall d (r / 2) →
      c * ((r + 1 - zdNorm x) / r ^ ((d : ℝ) - 1)) ≤ (zdKilledGreen d (zdBall d r) 0 x).toReal ∧
        (zdKilledGreen d (zdBall d r) 0 x).toReal ≤ C * ((r + 1 - zdNorm x) / r ^ ((d : ℝ) - 1)) := by
  have hne : ∀ {k : ℕ} {r : ℝ} {x : Fin k → ℤ}, 2 ≤ r → r / 2 ≤ zdNorm x → x ≠ 0 := by
    intro k r x hr hx h0
    rw [h0] at hx
    have : zdNorm (0 : Fin k → ℤ) = 0 := by simp [zdNorm]
    linarith
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · obtain rfl : d = 2 := by omega
    obtain ⟨C, hC⟩ := BallGreens.ballgreens_two
    refine greenball_of_kernel (d := 2) le_rfl (c₁ := 1 / (2 * Real.pi)) (C₁ := 1 / (2 * Real.pi) * 2)
      (E := 3 * |C|) (div_pos one_pos (mul_pos two_pos Real.pi_pos))
      (mul_nonneg (div_pos one_pos (mul_pos two_pos Real.pi_pos)).le zero_le_two)
      (mul_nonneg (by norm_num) (abs_nonneg C)) fun r hr x hx hx2 => ?_
    have hr0 : 0 < r := by linarith
    have hxpos : 0 < zdNorm x := by linarith
    have h := (hC r hr).1 x hx (hne hr hx2)
    rw [rpow_eq_inv_pow hxpos.le 2 (y := -(2 : ℝ)) (by norm_num)] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (add_nonneg (inv_nonneg.2 hr0.le) (inv_nonneg.2 (pow_nonneg hxpos.le 2))))
    obtain ⟨k1, k2⟩ := ker_two (abs_nonneg C) hr hx2 hx h'
    have e : (2 - 1 : ℕ) = 1 := rfl
    rw [e, pow_one]
    exact ⟨k1, by linarith⟩
  · obtain ⟨M, rfl⟩ : ∃ M, d = M + 2 := ⟨d - 2, by omega⟩
    obtain ⟨C, hC⟩ := BallGreens.ballgreens_ge_three h3
    have ha := greenConstAd_pos h3
    have hM : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
    refine greenball_of_kernel (d := M + 2) (by omega) (c₁ := greenConstAd (M + 2) * M)
      (C₁ := greenConstAd (M + 2) * M * 2 ^ (M + 1)) (E := (1 + 2 ^ (M + 2)) * |C|) (mul_pos ha hM)
      (mul_nonneg (mul_pos ha hM).le (pow_nonneg (by norm_num) _))
      (mul_nonneg (add_nonneg zero_le_one (pow_nonneg (by norm_num) _)) (abs_nonneg C)) fun r hr x hx hx2 => ?_
    have hr0 : 0 < r := by linarith
    have hxpos : 0 < zdNorm x := by linarith
    have h := (hC r hr).1 x hx (hne hr hx2)
    rw [rpow_eq_inv_pow hxpos.le M (y := 2 - ((M + 2 : ℕ) : ℝ)) (by push_cast; ring),
      rpow_eq_inv_pow hr0.le M (y := 2 - ((M + 2 : ℕ) : ℝ)) (by push_cast; ring),
      rpow_eq_inv_pow hr0.le (M + 1) (y := 1 - ((M + 2 : ℕ) : ℝ)) (by push_cast; ring),
      rpow_eq_inv_pow hxpos.le (M + 2) (y := -((M + 2 : ℕ) : ℝ)) rfl] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (add_nonneg (inv_nonneg.2 (pow_nonneg hr0.le _)) (inv_nonneg.2 (pow_nonneg hxpos.le _))))
    obtain ⟨k1, k2⟩ := ker_three M ha.le (abs_nonneg C) hr hx2 hx h'
    have e : M + 2 - 1 = M + 1 := by omega
    rw [e]
    exact ⟨k1, by linarith⟩

end LaplacianGrowth.ExercisesBall
