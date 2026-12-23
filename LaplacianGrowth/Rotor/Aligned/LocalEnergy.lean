import LaplacianGrowth.Rotor.Aligned.Representation
import LaplacianGrowth.Rotor.Aligned.LatticeEnergy
import LaplacianGrowth.Rotor.Aligned.Field
import LaplacianGrowth.Rotor.Aligned.Outer

/-!
# Local energy

In the chart, `w` is affine up to `O(T)` on disks of radius `12 T` at distance at least `50 T` from the diameter. So at the
lattice sites `U - P` is affine up to `O(T)`, and the energy inequality on the lattice bounds the differences.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory Metric

namespace LocalEnergyProof

open Represent

theorem toC_add (x y : Z2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

theorem interp_toC (f : Z2 → ℝ) (x : Z2) : interp f (toC x) = f x := by
  have h0 : (toC x).re = (x 0 : ℝ) := rfl
  have h1 : (toC x).im = (x 1 : ℝ) := rfl
  have e : (![x 0, x 1] : Z2) = x := by
    funext i; fin_cases i <;> rfl
  unfold interp
  rw [h0, h1, Int.floor_intCast, Int.floor_intCast, Int.fract_intCast, Int.fract_intCast, e]
  ring

theorem norm_toC_sq (x : Z2) : ‖toC x‖ ^ 2 = (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [toC]
  ring

theorem abs_log_one_add_sub {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have h := abs_le.1 ht
  have hp : 0 < 1 + t := by linarith [h.1]
  have u : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos hp]
  have l : t - 2 * t ^ 2 ≤ Real.log (1 + t) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by
      rw [eq_div_iff hp.ne', sub_mul, inv_mul_cancel₀ hp.ne']
      ring
    rw [e, le_div_iff₀ hp]
    have : 0 ≤ t ^ 2 * (1 + 2 * t) := mul_nonneg (sq_nonneg _) (by linarith [h.1])
    nlinarith [this]
  rw [abs_le]
  exact ⟨by linarith, by nlinarith [sq_nonneg t]⟩

/-- The lattice Laplacian of `log |x|` is `O(|x|⁻⁴)`. -/
theorem lap_log (x : Z2) (hx : 10 ≤ ‖toC x‖) :
    |lap (fun y => Real.log ‖toC y‖) x| ≤ 100 / ‖toC x‖ ^ 4 := by
  set X : ℝ := (x 0 : ℝ) with hX
  set Y : ℝ := (x 1 : ℝ) with hY
  set N := X ^ 2 + Y ^ 2 with hN
  have hNn : ‖toC x‖ ^ 2 = N := norm_toC_sq x
  have hN100 : 100 ≤ N := by rw [← hNn]; nlinarith
  have hN0 : 0 < N := by linarith
  have hlog : ∀ y : Z2, Real.log ‖toC y‖ = Real.log ((y 0 : ℝ) ^ 2 + (y 1 : ℝ) ^ 2) / 2 := by
    intro y
    rw [← norm_toC_sq, Real.log_pow]
    push_cast
    ring
  have sq0 : ∀ a b : ℝ, a ^ 2 + b ^ 2 = N → 0 < N + 1 + 2 * a ∧ 0 < N + 1 - 2 * a := by
    intro a b h
    have : a ^ 2 ≤ N := by nlinarith
    have h1 : 4 * a ^ 2 < (N + 1) ^ 2 := by nlinarith
    constructor <;> nlinarith
  have term : ∀ a b : ℝ, a ^ 2 + b ^ 2 = N →
      Real.log (N + 1 + 2 * a) + Real.log (N + 1 - 2 * a) - 2 * Real.log N
        = Real.log (1 + (2 * N + 1 - 4 * a ^ 2) / N ^ 2) := by
    intro a b h
    obtain ⟨p, m⟩ := sq0 a b h
    have e : 1 + (2 * N + 1 - 4 * a ^ 2) / N ^ 2 = (N + 1 + 2 * a) * (N + 1 - 2 * a) / N ^ 2 := by
      field_simp
      ring
    rw [e, Real.log_div (mul_pos p m).ne' (pow_pos hN0 2).ne', Real.log_mul p.ne' m.ne', Real.log_pow]
    push_cast
    ring
  have small : ∀ a b : ℝ, a ^ 2 + b ^ 2 = N → |(2 * N + 1 - 4 * a ^ 2) / N ^ 2| ≤ 7 / N := by
    intro a b h
    have : a ^ 2 ≤ N := by nlinarith
    have n : |2 * N + 1 - 4 * a ^ 2| ≤ 7 * N := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg a]
    rw [abs_div, abs_of_pos (pow_pos hN0 2), div_le_div_iff₀ (pow_pos hN0 2) hN0]
    nlinarith [mul_le_mul_of_nonneg_right n hN0.le]
  have h7 : 7 / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hN0]; linarith
  set t0 := (2 * N + 1 - 4 * X ^ 2) / N ^ 2 with ht0
  set t1 := (2 * N + 1 - 4 * Y ^ 2) / N ^ 2 with ht1
  have eq : lap (fun y => Real.log ‖toC y‖) x = (Real.log (1 + t0) + Real.log (1 + t1)) / 2 := by
    have c0 : ∀ d, ((x + step d) 0 : ℝ) = X + (![1, 0, -1, 0] : Fin 4 → ℝ) d := by
      intro d; fin_cases d <;> simp [step, hX]
    have c1 : ∀ d, ((x + step d) 1 : ℝ) = Y + (![0, 1, 0, -1] : Fin 4 → ℝ) d := by
      intro d; fin_cases d <;> simp [step, hY]
    have a := term X Y rfl
    have b := term Y X (by rw [hN]; ring)
    rw [← ht0] at a
    rw [← ht1] at b
    rw [← a, ← b]
    simp only [lap, hlog, Fin.sum_univ_four, c0, c1, ← hX, ← hY, ← hN]
    simp only [Matrix.cons_val]
    rw [show (X + 1) ^ 2 + (Y + 0) ^ 2 = N + 1 + 2 * X by rw [hN]; ring,
      show (X + 0) ^ 2 + (Y + 1) ^ 2 = N + 1 + 2 * Y by rw [hN]; ring,
      show (X + -1) ^ 2 + (Y + 0) ^ 2 = N + 1 - 2 * X by rw [hN]; ring,
      show (X + 0) ^ 2 + (Y + -1) ^ 2 = N + 1 - 2 * Y by rw [hN]; ring]
    ring
  have s0 := small X Y rfl
  have s1 := small Y X (by rw [hN]; ring)
  rw [← ht0] at s0
  rw [← ht1] at s1
  have l0 := abs_log_one_add_sub (s0.trans h7)
  have l1 := abs_log_one_add_sub (s1.trans h7)
  have sum : t0 + t1 = 2 / N ^ 2 := by
    rw [ht0, ht1, ← add_div]
    congr 1
    rw [hN]; ring
  have q0 : t0 ^ 2 ≤ 49 / N ^ 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) s0 2).trans (le_of_eq ?_)
    rw [div_pow]; norm_num
  have q1 : t1 ^ 2 ≤ 49 / N ^ 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) s1 2).trans (le_of_eq ?_)
    rw [div_pow]; norm_num
  have h4 : ‖toC x‖ ^ 4 = N ^ 2 := by rw [← hNn]; ring
  rw [eq, h4]
  have a0 := abs_le.1 l0
  have a1 := abs_le.1 l1
  have u : 0 ≤ 1 / N ^ 2 := by positivity
  have e49 : 49 / N ^ 2 = 49 * (1 / N ^ 2) := by ring
  have e2 : 2 / N ^ 2 = 2 * (1 / N ^ 2) := by ring
  have e100 : 100 / N ^ 2 = 100 * (1 / N ^ 2) := by ring
  rw [abs_le]
  constructor <;> linarith

/-- The lattice Laplacian of the radial solution at the lattice sites. -/
theorem lap_radial {r : ℝ} (hr : 0 < r) (x : Z2) (hx : 10 ≤ ‖toC x‖) :
    lap (fun y => radial r (toC y)) x = 1 - r ^ 2 / 2 * lap (fun y => Real.log ‖toC y‖) x := by
  have ne : ∀ y : Z2, ‖toC y‖ ≠ 0 → radial r (toC y)
      = (((y 0 : ℝ) ^ 2 + (y 1 : ℝ) ^ 2) - r ^ 2) / 4 + r ^ 2 / 2 * (Real.log r - Real.log ‖toC y‖) := by
    intro y hy
    rw [radial, Real.log_div hr.ne' hy, norm_toC_sq]
  have h0 : ‖toC x‖ ≠ 0 := by linarith
  have hs : ∀ d, ‖toC (x + step d)‖ ≠ 0 := by
    intro d
    have e : ‖toC (step d)‖ = 1 := by
      have : toC (step d) = (![1, Complex.I, -1, -Complex.I] : Fin 4 → ℂ) d := by
        fin_cases d <;> apply Complex.ext <;> simp [toC, step]
      rw [this]
      fin_cases d <;> simp
    have := norm_sub_norm_le (toC x) (-toC (step d))
    rw [norm_neg, sub_neg_eq_add, ← toC_add, e] at this
    intro h
    linarith
  have c0 : ∀ d, ((x + step d) 0 : ℝ) = (x 0 : ℝ) + (![1, 0, -1, 0] : Fin 4 → ℝ) d := by
    intro d; fin_cases d <;> simp [step]
  have c1 : ∀ d, ((x + step d) 1 : ℝ) = (x 1 : ℝ) + (![0, 1, 0, -1] : Fin 4 → ℝ) d := by
    intro d; fin_cases d <;> simp [step]
  simp only [lap, Fin.sum_univ_four]
  rw [ne x h0, ne _ (hs 0), ne _ (hs 1), ne _ (hs 2), ne _ (hs 3)]
  simp only [c0, c1, Matrix.cons_val]
  ring

/-- **Affine approximation in a disk away from the diameter.** -/
theorem chart_affine {CL C ρ r T D h₀ : ℝ} {b : ℂ → ℂ} {Φ₁ Φ₂ : ℂ → ℂ} {p q : ℂ}
    (hC : 0 < C) (hr : 0 < r) (hT : 0 < T) (hTr : T ≤ r) (hD : D ^ 2 ≤ T)
    (hloc : ∀ ζ, ‖ζ - h₀ * Complex.I‖ ≤ 30 * T → ‖cauchy b ζ - (p * (ζ - h₀ * Complex.I) + q)‖ ≤ CL * C * T)
    (hΦ₁ : ∀ ζ : ℂ, 0 < ζ.im → |(Φ₁ ζ).re| ≤ C * D ^ 2) (hΦ₂ : DifferentiableOn ℂ Φ₂ (ball 0 ρ))
    (hΦ₂b : ∀ ζ ∈ ball (0 : ℂ) (ρ / 2), ‖deriv (deriv Φ₂) ζ‖ ≤ C / r)
    (hh : 50 * T ≤ h₀) (hfit : h₀ + 12 * T < ρ / 2) {ζ : ℂ} (hζ : ‖ζ - h₀ * Complex.I‖ ≤ 12 * T) :
    |(cauchy b ζ + Φ₁ ζ + Φ₂ ζ).re - ((p + deriv Φ₂ (h₀ * Complex.I)) * (ζ - h₀ * Complex.I)).re
        - (q + Φ₂ (h₀ * Complex.I)).re| ≤ (CL * C + C + 144 * C) * T := by
  set z₀ : ℂ := h₀ * Complex.I with hz₀
  have hz₀n : ‖z₀‖ = h₀ := by
    simp [hz₀, abs_of_pos (by linarith : 0 < h₀)]
  have hz₀im : z₀.im = h₀ := by simp [hz₀]
  have him : 0 < ζ.im := by
    have := (Complex.abs_im_le_norm (ζ - z₀)).trans hζ
    rw [Complex.sub_im, hz₀im, abs_le] at this
    linarith [this.1]
  have hsub : closedBall z₀ (12 * T) ⊆ ball 0 (ρ / 2) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by
          simpa using norm_add_le (w - z₀) z₀
      _ < ρ / 2 := by rw [hz₀n]; linarith
  have hbig : ball (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have hA : AnalyticOnNhd ℂ Φ₂ (ball 0 ρ) := hΦ₂.analyticOnNhd isOpen_ball
  have hmem : z₀ ∈ closedBall z₀ (12 * T) := mem_closedBall_self (by linarith)
  have hζm : ζ ∈ closedBall z₀ (12 * T) := by rwa [mem_closedBall, dist_eq_norm]
  have d1 : ∀ w ∈ closedBall z₀ (12 * T), ‖deriv Φ₂ w - deriv Φ₂ z₀‖ ≤ C / r * (12 * T) := by
    intro w hw
    have h := (convex_closedBall z₀ (12 * T)).norm_image_sub_le_of_norm_deriv_le (f := deriv Φ₂) (C := C / r)
      (fun x hx => (hA.deriv x (hbig (hsub hx))).differentiableAt) (fun x hx => hΦ₂b x (hsub hx)) hmem hw
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rwa [mem_closedBall, dist_eq_norm] at hw
  have hD2 : ∀ w ∈ closedBall z₀ (12 * T),
      HasDerivAt (fun x => Φ₂ x - deriv Φ₂ z₀ * (x - z₀)) (deriv Φ₂ w - deriv Φ₂ z₀) w := by
    intro w hw
    have a := (hA w (hbig (hsub hw))).differentiableAt.hasDerivAt
    have c := ((hasDerivAt_id w).sub_const z₀).const_mul (deriv Φ₂ z₀)
    rw [mul_one] at c
    exact a.sub c
  have taylor : ‖Φ₂ ζ - Φ₂ z₀ - deriv Φ₂ z₀ * (ζ - z₀)‖ ≤ 144 * C * T := by
    have h := (convex_closedBall z₀ (12 * T)).norm_image_sub_le_of_norm_deriv_le
      (f := fun x => Φ₂ x - deriv Φ₂ z₀ * (x - z₀)) (C := C / r * (12 * T))
      (fun x hx => (hD2 x hx).differentiableAt) (fun x hx => by rw [(hD2 x hx).deriv]; exact d1 x hx) hmem hζm
    simp only [sub_self, mul_zero, sub_zero] at h
    have e : Φ₂ ζ - Φ₂ z₀ - deriv Φ₂ z₀ * (ζ - z₀) = Φ₂ ζ - deriv Φ₂ z₀ * (ζ - z₀) - Φ₂ z₀ := by ring
    rw [e]
    refine h.trans ?_
    refine (mul_le_mul_of_nonneg_left hζ (by positivity)).trans ?_
    have : C / r * (12 * T) * (12 * T) = 144 * C * T * (T / r) := by
      field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hr).2 hTr)
  have e1 := (Complex.abs_re_le_norm _).trans (hloc ζ (by linarith))
  have e2 : |(Φ₁ ζ).re| ≤ C * T := (hΦ₁ ζ him).trans (mul_le_mul_of_nonneg_left hD hC.le)
  have e3 := (Complex.abs_re_le_norm _).trans taylor
  have split : (cauchy b ζ + Φ₁ ζ + Φ₂ ζ).re - ((p + deriv Φ₂ z₀) * (ζ - z₀)).re - (q + Φ₂ z₀).re
      = (cauchy b ζ - (p * (ζ - z₀) + q)).re + (Φ₁ ζ).re + (Φ₂ ζ - Φ₂ z₀ - deriv Φ₂ z₀ * (ζ - z₀)).re := by
    simp only [add_mul, Complex.add_re, Complex.sub_re]
    ring
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith

/-- The point of the chart over a point of the plane near `z`. -/
theorem chart_point {a T c₁ r : ℝ} {z x : ℂ} (hr : 0 < r) (hT : 100 ≤ T) (hc : c₁ ≤ 1 / 100)
    (_ha : 98 / 100 * r ≤ a) (har : a ≤ r) (hz1 : (1 - c₁) * r ≤ ‖z‖) (hz2 : ‖z‖ ≤ a - 50 * T)
    (hx : ‖x - z‖ ≤ 11 * T) :
    let y : ℂ := (a : ℂ) * z / (‖z‖ : ℂ)
    let h₀ : ℝ := a * Real.log (a / ‖z‖)
    let ζ : ℂ := -Complex.I * a * Complex.log (x / y)
    ‖y‖ = a ∧ 50 * T ≤ h₀ ∧ h₀ ≤ 102 / 100 * (c₁ * r) ∧ chart a y ζ.re ζ.im = x ∧
      ‖ζ - h₀ * Complex.I‖ ≤ 12 * T ∧
      ‖(ζ - h₀ * Complex.I) - (-Complex.I * a * ((x - z) / z))‖ ≤ 248 * T ^ 2 / r := by
  intro y h₀ ζ
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (mul_pos (by linarith) hr) hz1
  have hzc : z ≠ 0 := norm_pos_iff.1 hz0
  have ha0 : 0 < a := by linarith
  have hza : ‖z‖ ≤ a := by linarith
  have hgap : a - ‖z‖ ≤ c₁ * r := by linarith
  have h50 : 50 * T ≤ c₁ * r := by linarith
  have hTr : 100 * T ≤ 2 * (r / 100) := by
    have : c₁ * r ≤ r / 100 := by
      have := mul_le_mul_of_nonneg_right hc hr.le
      linarith
    linarith
  have hz99 : 99 / 100 * r ≤ ‖z‖ := le_trans (mul_le_mul_of_nonneg_right (by linarith) hr.le) hz1
  have haz : a / ‖z‖ ≤ 102 / 100 := by
    rw [div_le_iff₀ hz0]; linarith
  have hy : ‖y‖ = a := by
    simp only [y, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, abs_norm]
    field_simp
  have hyc : y ≠ 0 := norm_pos_iff.1 (by rw [hy]; exact ha0)
  set q : ℂ := (x - z) / z with hq
  have hqn : ‖q‖ ≤ 11 * T / ‖z‖ := by
    rw [hq, norm_div]; exact div_le_div_of_nonneg_right hx hz0.le
  have hq_small : ‖q‖ ≤ 6 / 100 := by
    refine hqn.trans ?_
    rw [div_le_iff₀ hz0]; linarith
  have hq1 : (1 : ℂ) + q ≠ 0 := by
    intro h
    have : q = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hq_small
    linarith
  have hxq : x = z * (1 + q) := by
    rw [hq]; field_simp; ring
  have hxc : x ≠ 0 := by rw [hxq]; exact mul_ne_zero hzc hq1
  have hxy : x / y = ((‖z‖ / a : ℝ) : ℂ) * (1 + q) := by
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    simp only [y]
    rw [hxq]
    push_cast
    field_simp
  have hlog : Complex.log (x / y) = (Real.log (‖z‖ / a) : ℂ) + Complex.log (1 + q) := by
    rw [hxy, Complex.log_ofReal_mul (div_pos hz0 ha0) hq1]
  have hζ : ζ - h₀ * Complex.I = -Complex.I * a * Complex.log (1 + q) := by
    have : Real.log (a / ‖z‖) = -Real.log (‖z‖ / a) := by
      rw [← Real.log_inv, inv_div]
    simp only [ζ, h₀, hlog, this]
    push_cast
    ring
  have hl : ‖Complex.log (1 + q) - q‖ ≤ ‖q‖ ^ 2 := by
    refine (Complex.norm_log_one_add_sub_self_le (by linarith : ‖q‖ < 1)).trans ?_
    have : (1 - ‖q‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg ‖q‖)
    linarith
  have haq : a * ‖q‖ ≤ 102 / 100 * (11 * T) := by
    refine (mul_le_mul_of_nonneg_left hqn ha0.le).trans ?_
    have : a * (11 * T / ‖z‖) = a / ‖z‖ * (11 * T) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right haz (by linarith)
  refine ⟨hy, ?_, ?_, ?_, ?_, ?_⟩
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos ha0 hz0)
    rw [inv_div] at h
    have := mul_le_mul_of_nonneg_left h ha0.le
    have e : a * (1 - ‖z‖ / a) = a - ‖z‖ := by field_simp
    simp only [h₀]
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos ha0 hz0)
    have := mul_le_mul_of_nonneg_left h ha0.le
    have e : a * (a / ‖z‖ - 1) = a / ‖z‖ * (a - ‖z‖) := by
      rw [mul_sub, mul_sub, div_mul_cancel₀ a hz0.ne', mul_one, mul_comm]
    simp only [h₀]
    refine this.trans ?_
    rw [e]
    exact mul_le_mul haz hgap (by linarith) (by norm_num)
  · have e : (Complex.I * ζ.re - ζ.im) / a = Complex.log (x / y) := by
      have h1 : Complex.I * ζ.re - ζ.im = Complex.I * ζ := by
        conv_rhs => rw [← Complex.re_add_im ζ]
        linear_combination (-(ζ.im : ℂ)) * Complex.I_sq
      have h2 : Complex.I * ζ = a * Complex.log (x / y) := by
        simp only [ζ]
        linear_combination (-(a : ℂ) * Complex.log (x / y)) * Complex.I_sq
      have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      rw [h1, h2, mul_div_cancel_left₀ _ hac]
    unfold chart
    rw [e, Complex.exp_log (div_ne_zero hxc hyc), mul_div_cancel₀ _ hyc]
  · rw [hζ, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha0]
    have h1 : ‖Complex.log (1 + q)‖ ≤ ‖q‖ + ‖q‖ ^ 2 := by
      have := norm_le_norm_add_norm_sub' (Complex.log (1 + q)) q
      linarith
    have h2 : ‖q‖ + ‖q‖ ^ 2 ≤ ‖q‖ * (106 / 100) := by
      nlinarith [mul_le_mul_of_nonneg_left hq_small (norm_nonneg q)]
    have := mul_le_mul_of_nonneg_left (h1.trans h2) ha0.le
    linarith
  · have e : (ζ - h₀ * Complex.I) - (-Complex.I * a * q) = -Complex.I * a * (Complex.log (1 + q) - q) := by
      rw [hζ]; ring
    rw [e, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha0]
    have h1 := mul_le_mul_of_nonneg_left hl ha0.le
    refine h1.trans ?_
    have h2 : a * ‖q‖ ^ 2 = (a * ‖q‖) * ‖q‖ := by ring
    have h3 : ‖q‖ ≤ 11 * T / (99 / 100 * r) :=
      hqn.trans (div_le_div_of_nonneg_left (by linarith) (by positivity) hz99)
    rw [h2]
    refine (mul_le_mul haq h3 (norm_nonneg _) (by linarith)).trans ?_
    have h4 : 102 / 100 * (11 * T) * (11 * T / (99 / 100 * r)) = (102 / 99 * 121) * (T ^ 2 / r) := by
      field_simp; ring
    rw [h4, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- `‖p‖ T / r` is bounded for a slope with a logarithm. -/
theorem log_slope {c r T : ℝ} (hc : 0 < c) (hr : 0 < r) (hT : 0 < T) (hTr : T ≤ r) :
    (1 + Real.log (c * r / T)) * (T / r) ≤ 2 + max 0 (Real.log c) := by
  have e : Real.log (c * r / T) = Real.log c + Real.log (r / T) := by
    rw [mul_div_assoc, Real.log_mul hc.ne' (div_pos hr hT).ne']
  have ht : T / r ≤ 1 := (div_le_one hr).2 hTr
  have ht0 : 0 ≤ T / r := (div_pos hT hr).le
  have h1 : Real.log (r / T) * (T / r) ≤ 1 := by
    have := Real.log_le_self (div_pos hr hT).le
    have := mul_le_mul_of_nonneg_right this ht0
    have e1 : r / T * (T / r) = 1 := by field_simp
    linarith
  have h2 : Real.log c * (T / r) ≤ max 0 (Real.log c) :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 _) ht0).trans (mul_le_of_le_one_right (le_max_left _ _) ht)
  rw [e]
  nlinarith

/-- The difference between a quarter of the odometer and the radial profile with its affine correction satisfies the
equation with the divergence of the error field, up to a small term. -/
theorem annulus_equation {G : Agg} {z : ℂ} {T K κ co c₁ Co : ℝ} {m : ℂ} {f : Z2 → ℝ}
    (hf : f = fun x => G.U x - radial G.r (toC x) - (m * (toC x - z)).re - κ)
    (outer : ∀ x : Z2, (1 - co) * G.r ≤ zdNorm x → zdNorm x ≤ G.a + 10 → inflow G.u x = 1 ∧ SecondBound G.u Co x)
    (hr : 0 < G.r) (hr100 : 10000 ≤ G.r) (hc₁o : c₁ ≤ co / 2) (hsmall : c₁ * G.r ≤ G.r / 100) (hT0 : 0 < T)
    (hz1 : (1 - c₁) * G.r ≤ ‖z‖) (hz2 : ‖z‖ ≤ G.a - 50 * T) (_hz0 : 99 / 100 * G.r ≤ ‖z‖)
    (h50 : 50 * T ≤ c₁ * G.r) (h8 : 800 ≤ K) :
    ∀ x ∈ latBall z (2 * (5 * T)), lap f x = divg (errField G.u) x + (lap f x - divg (errField G.u) x) ∧
      |lap f x - divg (errField G.u) x| ≤ K / (5 * T) := by
    intro x hx
    rw [Harmonic.mem_latBall] at hx
    refine ⟨by ring, ?_⟩
    have hxz : ‖toC x - z‖ ≤ 11 * T := by linarith
    have n1 := norm_le_norm_add_norm_sub' (toC x) z
    have n2 := norm_le_norm_add_norm_sub' z (toC x)
    rw [norm_sub_rev] at n2
    have hxlow : G.r / 2 ≤ ‖toC x‖ := by linarith
    have hx10 : 10 ≤ ‖toC x‖ := by linarith
    have hann : (1 - co) * G.r ≤ zdNorm x ∧ zdNorm x ≤ G.a + 10 := by
      rw [Harmonic.zdNorm_eq_norm]
      have h2c : 2 * (c₁ * G.r) ≤ co * G.r := by
        have := mul_le_mul_of_nonneg_right hc₁o hr.le
        linarith
      constructor
      · linarith
      · linarith
    have hin := (outer x hann.1 hann.2).1
    have hlapU : lap (fun y => (G.u y : ℝ) / 4) x = 1 + divg (errField G.u) x := by
      rw [(StackField_holds G.u).2.2 x, hin]
      norm_num
    have hlin : lap (fun y => (m * (toC y - z)).re + κ) x = 0 := by
      have s0 : toC (step 0) = 1 := by apply Complex.ext <;> simp [toC, step]
      have s1 : toC (step 1) = Complex.I := by apply Complex.ext <;> simp [toC, step]
      have s2 : toC (step 2) = -1 := by apply Complex.ext <;> simp [toC, step]
      have s3 : toC (step 3) = -Complex.I := by apply Complex.ext <;> simp [toC, step]
      simp only [lap, Fin.sum_univ_four, toC_add, s0, s1, s2, s3, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im]
      ring
    have hlapf : lap f x = lap (fun y => (G.u y : ℝ) / 4) x - lap (fun y => radial G.r (toC y)) x
        - lap (fun y => (m * (toC y - z)).re + κ) x := by
      have hU : ∀ x, (G.u x : ℝ) / 4 = G.U x := fun x => by
        simp [Agg.u, Agg.U]
      simp only [lap, hf, hU, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    have e : lap f x - divg (errField G.u) x = G.r ^ 2 / 2 * lap (fun y => Real.log ‖toC y‖) x := by
      rw [hlapf, hlapU, lap_radial hr x hx10, hlin]
      ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ G.r ^ 2 / 2)]
    refine (mul_le_mul_of_nonneg_left (lap_log x hx10) (by positivity)).trans ?_
    have h4 : (G.r / 2) ^ 4 ≤ ‖toC x‖ ^ 4 := pow_le_pow_left₀ (by positivity) hxlow 4
    have h5 : G.r ^ 2 / 2 * (100 / ‖toC x‖ ^ 4) ≤ G.r ^ 2 / 2 * (100 / (G.r / 2) ^ 4) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h4
    refine h5.trans ?_
    have h6 : G.r ^ 2 / 2 * (100 / (G.r / 2) ^ 4) = 800 / G.r ^ 2 := by
      field_simp; ring
    rw [h6, div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 : 5 * T ≤ G.r ^ 2 := by nlinarith
    exact mul_le_mul h8 h7 (by positivity) (by linarith)

end LocalEnergyProof

open LocalEnergyProof Represent in
set_option maxHeartbeats 400000 in
theorem LocalEnergy_of (h1 : Representation) (h2 : CauchyLocal) : LocalEnergy := by
  obtain ⟨C, c, D₀, hC, hc, rep⟩ := h1
  obtain ⟨CL, hCL, loc⟩ := h2
  obtain ⟨CE, hCE, energy⟩ := LatticeEnergy_holds
  obtain ⟨Co, co, Do, hCo, hco, outer⟩ := OuterSecond_holds
  set M := 2 + max 0 (Real.log c) with hM
  have hM2 : 2 ≤ M := le_add_of_nonneg_right (le_max_left _ _)
  set c₁ := min (min (c / 4) (co / 2)) (1 / 100) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hc₁a : c₁ ≤ c / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hc₁o : c₁ ≤ co / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc₁h : c₁ ≤ 1 / 100 := min_le_right _ _
  set K := CL * C + C + 144 * C + 248 * (CL * C * M + C) + 800 + 1 with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ CL * C + C + 144 * C + 248 * (CL * C * M + C) + 800 := by
      have : 0 ≤ M := by linarith
      positivity
    linarith
  refine ⟨CE * K ^ 2 * 25, c₁, max D₀ (max Do 100), by positivity, hc₁0, fun G hD hDr z T hDT hz1 hz2 => ?_⟩
  have hr : 0 < G.r := r_pos G
  have hD100 : 100 ≤ G.D := hundred_le_D G
  have hT100 : 100 ≤ T := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hD100 2
    linarith
  have hT0 : 0 < T := by linarith
  have hDr' : G.D ^ 6 ≤ c * G.r := hDr.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  have hDro : G.D ^ 6 ≤ co * G.r := hDr.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  have hsmall : c₁ * G.r ≤ G.r / 100 := by
    have := mul_le_mul_of_nonneg_right hc₁h hr.le
    linarith
  have hDle : G.D ≤ G.r / 100 := by
    refine le_trans ?_ (hDr.trans hsmall)
    exact le_self_pow₀ (by linarith) (by norm_num)
  have ha : 98 / 100 * G.r ≤ G.a := by unfold Agg.a; linarith
  have har : G.a ≤ G.r := by unfold Agg.a; linarith
  have h50 : 50 * T ≤ c₁ * G.r := by linarith
  have hTr : 100 * T ≤ G.r / 50 := by linarith
  have hTr' : T ≤ G.r := by linarith
  have hr100 : 10000 ≤ G.r := by linarith
  have hz0 : 99 / 100 * G.r ≤ ‖z‖ := le_trans (mul_le_mul_of_nonneg_right (by linarith) hr.le) hz1
  set y : ℂ := (G.a : ℂ) * z / (‖z‖ : ℂ) with hy
  set h₀ : ℝ := G.a * Real.log (G.a / ‖z‖) with hh₀
  have cp := fun (x : ℂ) (hx : ‖x - z‖ ≤ 11 * T) =>
    chart_point (a := G.a) (c₁ := c₁) (r := G.r) (z := z) (x := x) hr hT100 hc₁h ha har hz1 hz2 hx
  have cz := cp z (by rw [sub_self, norm_zero]; linarith)
  have hyn : ‖y‖ = G.a := cz.1
  have hh50 : 50 * T ≤ h₀ := cz.2.1
  have hhc : h₀ ≤ 102 / 100 * (c₁ * G.r) := cz.2.2.1
  obtain ⟨hfield, Φ₁, Φ₂, -, hΦ₁b, hΦ₂, -, hΦ₂b, hrep⟩ := rep G (le_trans (le_max_left _ _) hD) hDr' y hyn
  have h4c : 4 * (c₁ * G.r) ≤ c * G.r := by
    have := mul_le_mul_of_nonneg_right hc₁a hr.le
    linarith
  have hfit : h₀ + 12 * T < c * G.r / 2 := by
    have : 0 < c₁ * G.r := mul_pos hc₁0 hr
    linarith
  obtain ⟨p, q, hp, hloc⟩ := loc C (c * G.r) _ hfield T (h₀ * Complex.I) hT0 (by linarith)
  set P : ℂ := p + deriv Φ₂ (h₀ * Complex.I) with hP
  set m : ℂ := -Complex.I * G.a * P / z with hm
  set κ : ℝ := (q + Φ₂ (h₀ * Complex.I)).re with hκ
  have hzc : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hz0)
  -- the size of the slope
  have hPT : ‖P‖ * (T / G.r) ≤ CL * C * M + C := by
    have hmem : (h₀ : ℂ) * Complex.I ∈ ball (0 : ℂ) (c * G.r / 2) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < h₀)]
      linarith
    have hd := (hΦ₂b _ hmem).1
    have ht1 : T / G.r ≤ 1 := (div_le_one hr).2 hTr'
    have ht0 : 0 ≤ T / G.r := (div_pos hT0 hr).le
    have a1 : ‖p‖ * (T / G.r) ≤ CL * C * M := by
      refine (mul_le_mul_of_nonneg_right hp ht0).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (log_slope hc hr hT0 hTr') (by positivity)
    have a2 : ‖deriv Φ₂ (h₀ * Complex.I)‖ * (T / G.r) ≤ C :=
      (mul_le_mul_of_nonneg_right hd ht0).trans (mul_le_of_le_one_right hC.le ht1)
    have := mul_le_mul_of_nonneg_right (norm_add_le p (deriv Φ₂ (h₀ * Complex.I))) ht0
    rw [← hP] at this
    linarith
  -- `U - P` is affine up to `K T` at the lattice sites
  set f : Z2 → ℝ := fun x => G.U x - radial G.r (toC x) - (m * (toC x - z)).re - κ with hf
  have hfb : ∀ x : Z2, ‖toC x - z‖ ≤ 11 * T → |f x| ≤ K * T := by
    intro x hx
    obtain ⟨-, -, -, hX, hζ, herr⟩ := cp (toC x) hx
    set ζ : ℂ := -Complex.I * G.a * Complex.log (toC x / y) with hζdef
    have haff := chart_affine (CL := CL) (C := C) (ρ := c * G.r) (r := G.r) (T := T) (D := G.D) (h₀ := h₀)
      (b := G.reflected y (c * G.r)) (Φ₁ := Φ₁) (Φ₂ := Φ₂) (p := p) (q := q) hC hr hT0 hTr' hDT hloc
      (fun ζ h => (hΦ₁b ζ h).1) hΦ₂ (fun ζ h => (hΦ₂b ζ h).2) hh50 hfit hζ
    have hmem : ζ ∈ halfDisk (c * G.r) := by
      have him := (Complex.abs_im_le_norm (ζ - h₀ * Complex.I)).trans hζ
      have e : (ζ - h₀ * Complex.I).im = ζ.im - h₀ := by simp
      rw [e, abs_le] at him
      refine ⟨?_, by linarith [him.1]⟩
      have := norm_le_norm_add_norm_sub' ζ (h₀ * Complex.I)
      rw [norm_mul (h₀ : ℂ), Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < h₀)] at this
      linarith
    have hw : G.w y ζ.re ζ.im = G.U x - radial G.r (toC x) := by
      unfold Agg.w
      rw [hX, interp_toC]
    rw [← hrep ζ hmem, hw, ← hP, ← hκ] at haff
    have hlin : |(P * (ζ - h₀ * Complex.I)).re - (m * (toC x - z)).re| ≤ 248 * (CL * C * M + C) * T := by
      have e : m * (toC x - z) = P * (-Complex.I * G.a * ((toC x - z) / z)) := by
        rw [hm]; ring
      rw [e, ← Complex.sub_re, ← mul_sub]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left herr (norm_nonneg _)).trans ?_
      have e2 : ‖P‖ * (248 * T ^ 2 / G.r) = 248 * (‖P‖ * (T / G.r)) * T := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPT (by norm_num)) hT0.le
    have split : f x = (G.U x - radial G.r (toC x) - (P * (ζ - h₀ * Complex.I)).re - κ)
        + ((P * (ζ - h₀ * Complex.I)).re - (m * (toC x - z)).re) := by
      simp only [hf]; ring
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add haff hlin).trans ?_)
    rw [hK]
    nlinarith
  -- the equation
  set l : Fin 2 → ℝ := fun i => (m * toC (unitStep i)).re with hl
  have hdiff : ∀ i x, diff (fun y => (G.u y : ℝ) / 4 - radial G.r (toC y)) i x - l i = diff f i x := by
    intro i x
    have hU : ∀ x, (G.u x : ℝ) / 4 = G.U x := fun x => by
      simp [Agg.u, Agg.U]
    have e : m * (toC (x + unitStep i) - z) = m * (toC x - z) + m * toC (unitStep i) := by
      rw [toC_add]; ring
    simp only [diff, hf, hl, hU, e, Complex.add_re]
    ring
  have heq : ∀ x ∈ latBall z (2 * (5 * T)),
      lap f x = divg (errField G.u) x + (lap f x - divg (errField G.u) x) ∧
        |lap f x - divg (errField G.u) x| ≤ K / (5 * T) := by
    have h8 : 800 ≤ K := by
      have : 0 ≤ CL * C + C + 144 * C + 248 * (CL * C * M + C) := by
        have : 0 ≤ M := by linarith
        positivity
      linarith
    exact annulus_equation hf
      (fun x h1 h2 => outer G (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hD) hDro x h1 h2)
      hr hr100 hc₁o hsmall hT0 hz1 hz2 hz0 h50 h8
  have hbd : ∀ x ∈ latBall z (2 * (5 * T) + 2), |f x| ≤ K * (5 * T) ∧ ∀ i, |errField G.u i x| ≤ K := by
    intro x hx
    rw [Harmonic.mem_latBall] at hx
    refine ⟨(hfb x (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)), fun i => ?_⟩
    exact ((StackField_holds G.u).2.1 i x).trans hK1
  have hE := energy K (5 * T) z f (fun x => lap f x - divg (errField G.u) x) (errField G.u) (by linarith) heq hbd
  refine ⟨l, ?_⟩
  unfold localEnergy
  rw [div_le_iff₀ (by positivity)]
  simp only [hdiff]
  refine hE.trans (le_of_eq (by ring))

end AlignedRotor

