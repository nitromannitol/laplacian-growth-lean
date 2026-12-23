import LaplacianGrowth.Rotor.Aligned.Representation

/-!
# The bound with a logarithm

In the representation, the Cauchy transform of the reflected field costs `h (1 + log (r/h))`, the Poisson extension `D²` and
the holomorphic part `h`.
-/

namespace AlignedRotor

open LaplacianGrowth Set Metric Represent

theorem SlopeLog_of (h1 : Representation) (h2 : CauchyLog) : SlopeLog := by
  obtain ⟨C, c, D₀, hC, hc, rep⟩ := h1
  obtain ⟨CL, hCL, log_bound⟩ := h2
  set c₁ := min (c / 4) 1 with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by linarith) one_pos
  have hc₁1 : c₁ ≤ 1 := min_le_right _ _
  have hc₁c : 4 * c₁ ≤ c := by
    have : c₁ ≤ c / 4 := min_le_left _ _
    linarith
  set L := 1 + max 0 (Real.log c) with hL
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (le_max_left _ _)
  refine ⟨C + CL * C * L + C, c₁, D₀, by positivity, hc₁0, fun G hD hDr y hy h hh hhr => ?_⟩
  have hr : 0 < G.r := r_pos G
  have h4 : 4 * (c₁ * G.r) ≤ c * G.r := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc₁c hr.le
  have h4h : 4 * h ≤ c * G.r := by linarith
  have hρ0 : 0 < c * G.r := mul_pos hc hr
  have hhρ : h ≤ c * G.r := by linarith
  have hhr1 : h ≤ G.r := hhr.trans (mul_le_of_le_one_left hr.le hc₁1)
  obtain ⟨hfield, Φ₁, Φ₂, -, hΦ₁b, hΦ₂, hΦ₂t, hΦ₂b, hrep⟩ :=
    rep G hD (hDr.trans (mul_le_mul_of_nonneg_right (by linarith : c₁ ≤ c) hr.le)) y hy
  set b := G.reflected y (c * G.r) with hb
  set ζ : ℂ := h * Complex.I with hζ
  have hre : ζ.re = 0 := by simp [hζ]
  have him : ζ.im = h := by simp [hζ]
  have hnorm : ‖ζ‖ = h := by simp [hζ, abs_of_pos hh]
  have hmem : ζ ∈ halfDisk (c * G.r) := ⟨by rw [hnorm]; linarith, by rw [him]; exact hh⟩
  have hw := hrep ζ hmem
  rw [hre, him] at hw
  -- the Cauchy transform
  have e1 : |(cauchy b ζ).re| ≤ CL * C * L * (h * (1 + Real.log (G.r / h))) := by
    have h0 : (cauchy b 0).re = 0 := by
      have := cauchy_re_real (b := b) (fun ξ => reflected_conj G y _ ξ) 0
      simpa using this
    have e : (cauchy b ζ).re = (cauchy b ζ - cauchy b 0).re := by rw [Complex.sub_re, h0, sub_zero]
    rw [e]
    refine (Complex.abs_re_le_norm _).trans ((log_bound C _ b hfield h hh hhρ).trans ?_)
    have hlog : 0 ≤ Real.log (G.r / h) := Real.log_nonneg ((one_le_div hh).2 hhr1)
    have hsplit : Real.log (c * G.r / h) = Real.log c + Real.log (G.r / h) := by
      rw [mul_div_assoc, Real.log_mul hc.ne' (div_pos hr hh).ne']
    have : 1 + Real.log (c * G.r / h) ≤ L * (1 + Real.log (G.r / h)) := by
      rw [hsplit, hL]
      have a : Real.log c ≤ max 0 (Real.log c) := le_max_right _ _
      nlinarith [mul_nonneg (le_max_left 0 (Real.log c)) hlog]
    calc CL * C * h * (1 + Real.log (c * G.r / h))
        ≤ CL * C * h * (L * (1 + Real.log (G.r / h))) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = CL * C * L * (h * (1 + Real.log (G.r / h))) := by ring
  have e2 : |(Φ₁ ζ).re| ≤ C * G.D ^ 2 := (hΦ₁b ζ (by rw [him]; exact hh)).1
  -- the holomorphic part vanishes at 0 and has a bounded derivative
  have e3 : |(Φ₂ ζ).re| ≤ C * h := by
    have h0 : (Φ₂ 0).re = 0 := by
      have := hΦ₂t 0 (by simpa using hρ0)
      simpa using this
    have hsub : closedBall (0 : ℂ) h ⊆ ball 0 (c * G.r / 2) := closedBall_subset_ball (by linarith)
    have hbig : ball (0 : ℂ) (c * G.r / 2) ⊆ ball 0 (c * G.r) := ball_subset_ball (by linarith)
    have hmv := (convex_closedBall (0 : ℂ) h).norm_image_sub_le_of_norm_deriv_le (f := Φ₂) (C := C) (x := 0) (y := ζ)
      (fun x hx => hΦ₂.differentiableAt (isOpen_ball.mem_nhds (hbig (hsub hx))))
      (fun x hx => (hΦ₂b x (hsub hx)).1) (mem_closedBall_self hh.le)
      (by rw [mem_closedBall_zero_iff, hnorm])
    rw [sub_zero, hnorm] at hmv
    have e : (Φ₂ ζ).re = (Φ₂ ζ - Φ₂ 0).re := by rw [Complex.sub_re, h0, sub_zero]
    rw [e]
    exact (Complex.abs_re_le_norm _).trans hmv
  have hlog : 0 ≤ Real.log (G.r / h) := Real.log_nonneg ((one_le_div hh).2 hhr1)
  have hX : h ≤ h * (1 + Real.log (G.r / h)) := le_mul_of_one_le_right hh.le (by linarith)
  rw [hw, Complex.add_re, Complex.add_re]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have p : 0 ≤ CL * C * L := by positivity
  have q : 0 ≤ h * (1 + Real.log (G.r / h)) := le_trans hh.le hX
  have s : 0 ≤ G.D ^ 2 := sq_nonneg _
  have e3' := e3.trans (mul_le_mul_of_nonneg_left hX hC.le)
  nlinarith [mul_nonneg hC.le q, mul_nonneg p s]

end AlignedRotor

