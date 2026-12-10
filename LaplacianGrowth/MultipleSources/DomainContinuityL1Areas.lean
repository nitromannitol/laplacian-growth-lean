import LaplacianGrowth.MultipleSources.PotentialC1
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

/-!
# The polar radii, the inclusions and the areas for the oval

Moved unchanged from `LaplacianGrowth.MultipleSources.DomainContinuityL1`, which imports this file. Sections: The polar
radii of `𝒪_a`; The inclusions for `𝒪_a` (book lines 374-379); Areas: `|𝒪_a Δ 𝒪_b| → 0` (book lines 380-388).
The book lines cited in this file are lines of `chapter-multiple-sources.tex` (book `65beea4`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal symmDiff

namespace LaplacianGrowth.MultipleSources.DomainContinuityL1

open LaplacianGrowth LaplacianGrowth.MultipleSources

/-! ### The polar radii of `𝒪_a` -/

/-- The polar radius `√(2 r₀² + 2 a² cos 2θ)` of `𝒪_a` in the direction `θ` (book lines 37-38). -/
noncomputable def polarRadius (a θ : ℝ) : ℝ := Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ))

/-- For `a² ≤ r₀²` the radicand of the polar radius is nonnegative. -/
theorem radicand_nonneg {a : ℝ} (ha : a ^ 2 ≤ r₀ ^ 2) (θ : ℝ) : 0 ≤ 2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ) := by
  have h1 : 0 ≤ a ^ 2 * (Real.cos (2 * θ) + 1) :=
    mul_nonneg (sq_nonneg a) (by linarith [Real.neg_one_le_cos (2 * θ)])
  nlinarith

/-- For `0 ≤ a ≤ r₀`, the square of the polar radius is the radicand. -/
theorem polarRadius_sq {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ r₀) (θ : ℝ) :
    polarRadius a θ ^ 2 = 2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ) :=
  Real.sq_sqrt (radicand_nonneg (pow_le_pow_left₀ ha ha' 2) θ)

/-- `|√x - √y| ≤ √|x - y|` (FILL, an elementary inequality used for the uniform convergence of the polar radii). -/
theorem abs_sqrt_sub_sqrt_le (x y : ℝ) : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this y x (le_of_not_ge h)
  have h1 : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt h
  rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 h), sub_le_iff_le_add']
  have hs : 0 ≤ Real.sqrt y + Real.sqrt (x - y) := by positivity
  calc Real.sqrt x ≤ Real.sqrt ((Real.sqrt y + Real.sqrt (x - y)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have h2 := Real.sq_sqrt (sub_nonneg.2 h)
        have h3 : 0 ≤ Real.sqrt y * Real.sqrt (x - y) := by positivity
        rcases le_or_gt 0 y with hy | hy
        · have h4 := Real.sq_sqrt hy
          nlinarith
        · have h4 : Real.sqrt y = 0 := Real.sqrt_eq_zero_of_nonpos hy.le
          rw [h4]
          nlinarith
    _ = Real.sqrt y + Real.sqrt (x - y) := Real.sqrt_sq hs

/-- "Uniform convergence of the polar radii" (book lines 374-375): `|ρ_a(θ) - ρ_b(θ)| ≤ √(2|a² - b²|)` for every `θ`. -/
theorem abs_polarRadius_sub_le (a b θ : ℝ) :
    |polarRadius a θ - polarRadius b θ| ≤ Real.sqrt (2 * |a ^ 2 - b ^ 2|) := by
  refine (abs_sqrt_sub_sqrt_le _ _).trans (Real.sqrt_le_sqrt ?_)
  have e : 2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ) - (2 * r₀ ^ 2 + 2 * b ^ 2 * Real.cos (2 * θ)) =
      2 * ((a ^ 2 - b ^ 2) * Real.cos (2 * θ)) := by ring
  rw [e, abs_mul, abs_two, abs_mul]
  have h1 := Real.abs_cos_le_one (2 * θ)
  have h2 := abs_nonneg (a ^ 2 - b ^ 2)
  nlinarith

/-- The real part of the polar point `r e^{iθ}` (Mathlib's `Complex.polarCoord.symm (r, θ)`). -/
theorem polarCoord_symm_re (r θ : ℝ) : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
  simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- The imaginary part of the polar point `r e^{iθ}`. -/
theorem polarCoord_symm_im (r θ : ℝ) : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
  simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Every `w` is the polar point `|w| e^{i arg w}`. -/
theorem polarCoord_symm_norm_arg (w : ℂ) : Complex.polarCoord.symm (‖w‖, Complex.arg w) = w := by
  rw [Complex.polarCoord_symm_apply]
  push_cast
  exact Complex.norm_mul_cos_add_sin_mul_I w

/-- Two polar points in the same direction are at distance `|r - s|`. -/
theorem dist_polarCoord_symm (r s θ : ℝ) :
    dist (Complex.polarCoord.symm (r, θ)) (Complex.polarCoord.symm (s, θ)) = |r - s| := by
  have e : Complex.polarCoord.symm (r, θ) - Complex.polarCoord.symm (s, θ) = Complex.polarCoord.symm (r - s, θ) := by
    simp only [Complex.polarCoord_symm_apply]
    push_cast
    ring
  rw [dist_eq_norm, e, Complex.norm_polarCoord_symm]

/-- The distance from the polar point `s e^{i arg w}` to `w` is `|s - |w||`. -/
theorem dist_polarCoord_symm_arg (s : ℝ) (w : ℂ) :
    dist (Complex.polarCoord.symm (s, Complex.arg w)) w = |s - ‖w‖| := by
  have h := dist_polarCoord_symm s ‖w‖ (Complex.arg w)
  rwa [polarCoord_symm_norm_arg] at h

/-- Membership in a disk of radius `R ≥ 0` about a real point `c`, in coordinates. -/
theorem mem_ball_ofReal_iff {z : ℂ} {c R : ℝ} (hR : 0 ≤ R) :
    z ∈ ball (c : ℂ) R ↔ (z.re - c) ^ 2 + z.im ^ 2 < R ^ 2 := by
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hR, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- `𝒪_a` in polar coordinates (book lines 35-39), for `a ≤ r₀`: a point `r e^{iθ}` with `r > 0` lies in `𝒪_a`
iff `r < ρ_a(θ)`. For `a < r₀` this is the definition; for `a = r₀` the two tangent disks of radius `r₀` about `±r₀`
have the polar equation `r < 2 r₀ |cos θ| = ρ_{r₀}(θ)` ("the polar equation of the two tangent circles", lines 317-318). -/
theorem mem_oval_polar {a : ℝ} (ha' : a ≤ r₀) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Complex.polarCoord.symm (r, θ) ∈ oval a ↔ r < polarRadius a θ := by
  have hre := polarCoord_symm_re r θ
  have him := polarCoord_symm_im r θ
  have hsc := Real.sin_sq_add_cos_sq θ
  have hc2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith
  rw [polarRadius, Real.lt_sqrt hr.le]
  have hr2 : 0 < r ^ 2 := by positivity
  rcases ha'.lt_or_eq with h | h
  · have hz : Complex.polarCoord.symm (r, θ) ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [Complex.norm_polarCoord_symm, norm_zero, abs_of_pos hr] at this
      exact hr.ne' this
    rw [mem_oval_iff_of_lt h hz, hre, him]
    have e1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by nlinarith
    have e2 : (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2 = r ^ 2 * Real.cos (2 * θ) := by rw [hc2]; ring
    rw [e1, e2]
    constructor
    · intro h1
      nlinarith
    · intro h1
      nlinarith
  · rw [h, oval_of_le le_rfl, Set.mem_union, show -(r₀ : ℂ) = ((-r₀ : ℝ) : ℂ) by push_cast; ring,
      mem_ball_ofReal_iff r₀_pos.le, mem_ball_ofReal_iff r₀_pos.le, hre, him]
    have e3 : (r * Real.cos θ - -r₀) ^ 2 + (r * Real.sin θ) ^ 2 = r * (r + 2 * r₀ * Real.cos θ) + r₀ ^ 2 := by
      linear_combination r ^ 2 * hsc
    have e4 : (r * Real.cos θ - r₀) ^ 2 + (r * Real.sin θ) ^ 2 = r * (r - 2 * r₀ * Real.cos θ) + r₀ ^ 2 := by
      linear_combination r ^ 2 * hsc
    have e5 : 2 * r₀ ^ 2 + 2 * r₀ ^ 2 * Real.cos (2 * θ) = (2 * r₀ * Real.cos θ) ^ 2 := by
      rw [hc2]
      linear_combination (-2 * r₀ ^ 2) * hsc
    rw [e3, e4, e5]
    have hr0 := r₀_pos
    constructor
    · rintro (h1 | h1)
      · have h2 : r + 2 * r₀ * Real.cos θ < 0 := neg_of_mul_neg_right (by linarith) hr.le
        have h3 : r < -(2 * r₀ * Real.cos θ) := by linarith
        have h4 := pow_lt_pow_left₀ h3 hr.le two_ne_zero
        linarith [neg_sq (2 * r₀ * Real.cos θ)]
      · have h2 : r - 2 * r₀ * Real.cos θ < 0 := neg_of_mul_neg_right (by linarith) hr.le
        have h3 : r < 2 * r₀ * Real.cos θ := by linarith
        exact pow_lt_pow_left₀ h3 hr.le two_ne_zero
    · intro h1
      have h2 := sq_lt_sq.1 h1
      rw [abs_of_pos hr] at h2
      rcases le_or_gt 0 (Real.cos θ) with hc | hc
      · right
        rw [abs_of_nonneg (mul_nonneg (by linarith) hc)] at h2
        nlinarith [mul_pos hr (sub_pos.2 h2)]
      · left
        rw [abs_of_neg (mul_neg_of_pos_of_neg (by linarith) hc)] at h2
        nlinarith [mul_pos hr (show 0 < -(r + 2 * r₀ * Real.cos θ) by linarith)]

/-! ### The inclusions for `𝒪_a` (book lines 374-379) -/

/-- The inclusions for ovals (book lines 374-376): for `0 ≤ a ≤ r₀` (the shape `𝒪_a` an oval, or the two tangent disks
when `a = r₀`) and `0 ≤ b < r₀`, if the polar radii are within `η/2` (`√(2|a² - b²|) < η/2`, see
`abs_polarRadius_sub_le`), then every `w` whose disk `𝔹(w, η)` lies in `𝒪_a` belongs to `𝒪_b` (the inner inclusion),
and every point of `𝒪_b` is at distance `< η` from `𝒪_a` (the outer inclusion). FILL: the comparison of the radii
along the ray through `w`; near the origin, where the radius of the tangent disks vanishes in the vertical direction
("compact subsets of the tangent disks avoid their point of contact", line 376), the outer inclusion uses a point
of `𝒪_a` on the real axis. -/
theorem oval_inner_outer_of_le {a b η : ℝ} (ha : 0 ≤ a) (ha' : a ≤ r₀) (hb : 0 ≤ b) (hb' : b < r₀) (hη : 0 < η)
    (hab : Real.sqrt (2 * |a ^ 2 - b ^ 2|) < η / 2) :
    (∀ w, ball w η ⊆ oval a → w ∈ oval b) ∧ ∀ w ∈ oval b, ∃ y ∈ oval a, dist w y < η := by
  constructor
  · intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]
      exact zero_mem_oval hb'
    have hr : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hw' : Complex.polarCoord.symm (‖w‖ + η / 2, Complex.arg w) ∈ oval a := by
      apply hw
      rw [mem_ball, dist_polarCoord_symm_arg, add_sub_cancel_left, abs_of_pos (half_pos hη)]
      linarith
    have h1 := (mem_oval_polar ha' (by positivity) _).1 hw'
    have h2 := (abs_le.1 (abs_polarRadius_sub_le a b (Complex.arg w))).2
    rw [← polarCoord_symm_norm_arg w]
    exact (mem_oval_polar hb'.le hr _).2 (by linarith)
  · intro w hw
    by_cases hsmall : ‖w‖ < η / 2
    · set s := min η r₀ / 2 with hs_def
      have hs : 0 < s := by have := r₀_pos; positivity
      have hsη : s ≤ η / 2 := by
        have := min_le_left η r₀
        rw [hs_def]
        linarith
      have hsr : s ≤ r₀ / 2 := by
        have := min_le_right η r₀
        rw [hs_def]
        linarith
      refine ⟨Complex.polarCoord.symm (s, 0), (mem_oval_polar ha' hs 0).2 ?_, ?_⟩
      · rw [polarRadius, Real.lt_sqrt hs.le]
        simp only [mul_zero, Real.cos_zero, mul_one]
        have := r₀_pos
        nlinarith [sq_nonneg a]
      · calc dist w (Complex.polarCoord.symm (s, 0)) ≤ ‖w‖ + ‖Complex.polarCoord.symm (s, 0)‖ := by
              rw [dist_eq_norm]
              exact norm_sub_le _ _
          _ = ‖w‖ + s := by rw [Complex.norm_polarCoord_symm, abs_of_pos hs]
          _ < η := by linarith
    · push Not at hsmall
      have hr : 0 < ‖w‖ := lt_of_lt_of_le (half_pos hη) hsmall
      set θ := Complex.arg w
      have h1 : ‖w‖ < polarRadius b θ :=
        (mem_oval_polar hb'.le hr θ).1 (by rw [polarCoord_symm_norm_arg]; exact hw)
      have h2 := (abs_le.1 (abs_polarRadius_sub_le a b θ)).1
      set m := min ‖w‖ (polarRadius a θ) with hm_def
      have hm : 0 < m := lt_min hr (by linarith)
      have hmw : ‖w‖ - m < η / 2 := by
        rcases min_cases ‖w‖ (polarRadius a θ) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [hm_def, h3] <;> linarith
      set l := max (m - η / 4) (m / 2) with hl_def
      have hl : 0 < l := lt_of_lt_of_le (half_pos hm) (le_max_right _ _)
      have hlm : l < m := max_lt (by linarith) (by linarith)
      have hlm' : m - η / 4 ≤ l := le_max_left _ _
      refine ⟨Complex.polarCoord.symm (l, θ), (mem_oval_polar ha' hl θ).2 (lt_of_lt_of_le hlm (min_le_right _ _)), ?_⟩
      rw [dist_comm, dist_polarCoord_symm_arg, abs_sub_comm,
        abs_of_pos (by linarith [min_le_left ‖w‖ (polarRadius a θ)])]
      linarith

/-- FILL (book line 377, "for two disks they follow from convergence of the centers"): if `𝔹(w, η)` lies in the
union of the two disjoint disks of radius `r₀` about `c` and `-c` (`|c| ≥ r₀`) and `w` lies in the disk about `c`, then
`η + |w - c| ≤ r₀`. The point `c + r₀ e` on the ray from `c` through `w` lies in neither disk. -/
theorem add_norm_sub_le_of_ball_subset {c w : ℂ} {η : ℝ} (hc : r₀ ≤ ‖c‖) (hw : w ∈ ball c r₀)
    (h : ball w η ⊆ ball c r₀ ∪ ball (-c) r₀) : η + ‖w - c‖ ≤ r₀ := by
  by_contra hlt
  push Not at hlt
  rw [mem_ball, dist_eq_norm] at hw
  set θ := Complex.arg (w - c)
  set p := c + Complex.polarCoord.symm (r₀, θ) with hp_def
  have hpw : dist p w = r₀ - ‖w - c‖ := by
    have e : p - w = Complex.polarCoord.symm (r₀, θ) - Complex.polarCoord.symm (‖w - c‖, θ) := by
      rw [polarCoord_symm_norm_arg, hp_def]
      ring
    rw [dist_eq_norm, e, ← dist_eq_norm, dist_polarCoord_symm, abs_of_pos (by linarith)]
  have hpmem : p ∈ ball w η := by
    rw [mem_ball, hpw]
    linarith
  rcases h hpmem with h1 | h1
  · rw [mem_ball, dist_eq_norm, hp_def, add_sub_cancel_left, Complex.norm_polarCoord_symm, abs_of_pos r₀_pos] at h1
    exact lt_irrefl _ h1
  · rw [mem_ball, dist_eq_norm, hp_def, sub_neg_eq_add] at h1
    have h2 : ‖c + Complex.polarCoord.symm (r₀, θ) + c‖ ≥ 2 * ‖c‖ - r₀ := by
      have e : c + Complex.polarCoord.symm (r₀, θ) + c = (2 : ℂ) * c + Complex.polarCoord.symm (r₀, θ) := by ring
      rw [e]
      have h3 : ‖(2 : ℂ) * c‖ ≤ ‖(2 : ℂ) * c + Complex.polarCoord.symm (r₀, θ)‖ +
          ‖Complex.polarCoord.symm (r₀, θ)‖ := by
        calc ‖(2 : ℂ) * c‖ = ‖((2 : ℂ) * c + Complex.polarCoord.symm (r₀, θ)) - Complex.polarCoord.symm (r₀, θ)‖ := by
              rw [add_sub_cancel_right]
          _ ≤ _ := norm_sub_le _ _
      have h4 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [Complex.norm_polarCoord_symm, abs_of_pos r₀_pos, norm_mul, h4] at h3
      linarith
    linarith

/-- `|a - b|` as the norm of `a - b` in `ℂ`. -/
theorem norm_ofReal_sub (a b : ℝ) : ‖(a : ℂ) - b‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The inclusions for two disks (book line 377, "for two disks they follow from convergence of the centers"):
for `a, b ≥ r₀` with `|a - b| < η`, the inner and outer inclusions as in `oval_inner_outer_of_le`. FILL: the outer
inclusion translates a point by `±(a - b)`; the inner one uses `add_norm_sub_le_of_ball_subset`. -/
theorem disk_inner_outer {a b η : ℝ} (ha : r₀ ≤ a) (hb : r₀ ≤ b) (hab : |a - b| < η) :
    (∀ w, ball w η ⊆ oval a → w ∈ oval b) ∧ ∀ w ∈ oval b, ∃ y ∈ oval a, dist w y < η := by
  rw [oval_of_le ha, oval_of_le hb]
  have hη : 0 < η := lt_of_le_of_lt (abs_nonneg _) hab
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg (r₀_pos.le.trans ha)]
  constructor
  · intro w hw
    rcases hw (mem_ball_self hη) with h | h
    · have h1 := add_norm_sub_le_of_ball_subset (c := -(a : ℂ)) (η := η) (by rw [norm_neg, hna]; exact ha) h
        (by rw [neg_neg]; exact hw)
      left
      rw [mem_ball, dist_eq_norm]
      calc ‖w - -(b : ℂ)‖ ≤ ‖w - -(a : ℂ)‖ + ‖-(a : ℂ) - -(b : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖w - -(a : ℂ)‖ + |a - b| := by
          rw [show -(a : ℂ) - -(b : ℂ) = -((a : ℂ) - b) by ring, norm_neg, norm_ofReal_sub]
        _ < r₀ := by linarith
    · have h1 := add_norm_sub_le_of_ball_subset (c := (a : ℂ)) (η := η) (by rw [hna]; exact ha) h
        (by rw [Set.union_comm]; exact hw)
      right
      rw [mem_ball, dist_eq_norm]
      calc ‖w - (b : ℂ)‖ ≤ ‖w - (a : ℂ)‖ + ‖(a : ℂ) - (b : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖w - (a : ℂ)‖ + |a - b| := by rw [norm_ofReal_sub]
        _ < r₀ := by linarith
  · rintro w (h | h)
    · refine ⟨w - ((a : ℂ) - b), Or.inl ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm] at h ⊢
        rwa [show w - ((a : ℂ) - b) - -(a : ℂ) = w - -(b : ℂ) by ring]
      · rw [dist_eq_norm, show w - (w - ((a : ℂ) - b)) = (a : ℂ) - b by ring, norm_ofReal_sub]
        exact hab
    · refine ⟨w + ((a : ℂ) - b), Or.inr ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm] at h ⊢
        rwa [show w + ((a : ℂ) - b) - (a : ℂ) = w - (b : ℂ) by ring]
      · rw [dist_eq_norm, show w - (w + ((a : ℂ) - b)) = -((a : ℂ) - b) by ring, norm_neg, norm_ofReal_sub]
        exact hab

/-- The inclusions for `𝒪_b` near `𝒪_a` (book lines 374-377): for `a ≥ 0` and `η > 0`, for every `b ≥ 0` close to `a`,
every `w` with `𝔹(w, η) ⊂ 𝒪_a` lies in `𝒪_b`, and every point of `𝒪_b` is at distance `< η` from `𝒪_a`. Ovals
(`a < r₀`, and at tangency `a = r₀` with `b < r₀`) by the polar radii, `oval_inner_outer_of_le`; two disks by the
centers, `disk_inner_outer`. -/
theorem eventually_oval_inner_outer {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) :
    ∀ᶠ b in 𝓝 a, 0 ≤ b →
      (∀ w, ball w η ⊆ oval a → w ∈ oval b) ∧ ∀ w ∈ oval b, ∃ y ∈ oval a, dist w y < η := by
  have hc : Tendsto (fun b : ℝ => Real.sqrt (2 * |a ^ 2 - b ^ 2|)) (𝓝 a) (𝓝 0) := by
    have hcont : Continuous (fun b : ℝ => Real.sqrt (2 * |a ^ 2 - b ^ 2|)) := by fun_prop
    simpa using hcont.tendsto a
  have h1 : ∀ᶠ b in 𝓝 a, Real.sqrt (2 * |a ^ 2 - b ^ 2|) < η / 2 := hc.eventually (eventually_lt_nhds (half_pos hη))
  have h2 : ∀ᶠ b in 𝓝 a, |a - b| < η := by
    filter_upwards [Metric.ball_mem_nhds a hη] with b hb
    rw [mem_ball, Real.dist_eq, abs_sub_comm] at hb
    exact hb
  rcases lt_or_ge a r₀ with har | har
  · filter_upwards [h1, eventually_lt_nhds har] with b hb1 hb3 hb0
    exact oval_inner_outer_of_le ha har.le hb0 hb3 hη hb1
  · have h3 : ∀ᶠ b in 𝓝 a, b < r₀ → a ≤ r₀ := by
      rcases har.lt_or_eq with h | h
      · filter_upwards [eventually_gt_nhds h] with b hb hb'
        exact absurd hb' (not_lt.2 hb.le)
      · exact Eventually.of_forall fun _ _ => h.ge
    filter_upwards [h1, h2, h3] with b hb1 hb2 hb3 hb0
    rcases lt_or_ge b r₀ with hbr | hbr
    · exact oval_inner_outer_of_le ha (hb3 hbr) hb0 hbr hη hb1
    · exact disk_inner_outer har hbr hb2

/-! ### Areas: `|𝒪_a Δ 𝒪_b| → 0` (book lines 380-388) -/

/-- `∫_{-π}^{π} |cos 2θ| dθ = 4` (book line 383, the last equality of the display; FILL: `|cos|` has period `π`
and `∫_{-π/2}^{π/2} cos = 2`). -/
theorem integral_abs_cos_two_mul : ∫ θ in (-Real.pi)..Real.pi, |Real.cos (2 * θ)| = 4 := by
  have hper : Function.Periodic (fun x => |Real.cos x|) Real.pi := fun x => by
    show |Real.cos (x + Real.pi)| = |Real.cos x|
    rw [Real.cos_add_pi, abs_neg]
  have hint : ∀ t₁ t₂ : ℝ, IntervalIntegrable (fun x => |Real.cos x|) volume t₁ t₂ :=
    fun _ _ => (Real.continuous_cos.abs).intervalIntegrable _ _
  have h1 : ∫ θ in (-Real.pi)..Real.pi, |Real.cos (2 * θ)| =
      (2 : ℝ)⁻¹ * ∫ x in (-(2 * Real.pi))..(2 * Real.pi), |Real.cos x| := by
    have := intervalIntegral.integral_comp_mul_left (f := fun x => |Real.cos x|) (c := 2) (a := -Real.pi)
      (b := Real.pi) two_ne_zero
    rw [this, smul_eq_mul, mul_neg]
  have h2 : ∫ x in (-(2 * Real.pi))..(2 * Real.pi), |Real.cos x| =
      4 * ∫ x in (-(Real.pi / 2))..(Real.pi / 2), |Real.cos x| := by
    have h3 := hper.intervalIntegral_add_zsmul_eq 4 (-(2 * Real.pi)) hint
    have h4 := hper.intervalIntegral_add_eq (-(2 * Real.pi)) (-(Real.pi / 2))
    rw [show -(2 * Real.pi) + (4 : ℤ) • Real.pi = 2 * Real.pi by simp; ring, h4,
      show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h3
    rw [h3]
    simp
  have h5 : ∫ x in (-(Real.pi / 2))..(Real.pi / 2), |Real.cos x| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) fun x hx => ?_]
    · rw [integral_cos, Real.sin_neg, Real.sin_pi_div_two]
      ring
    · rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx)
  rw [h1, h2, h5]
  norm_num

/-- Polar integration, the inner integral (book lines 380-384, FILL: the step between the two sides of the
display): for `0 ≤ a, b ≤ r₀` and an angle `θ`, the radial integral of `r` over
`{min(ρ_a(θ), ρ_b(θ)) ≤ r < max(ρ_a(θ), ρ_b(θ))}` is `(max² - min²)/2 = |ρ_a² - ρ_b²|/2 = |a² - b²| |cos 2θ|`. -/
theorem lintegral_Ico_polarRadius {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ r₀) (hb : 0 ≤ b) (hb' : b ≤ r₀) (θ : ℝ) :
    ∫⁻ r in Ioi (0 : ℝ), (Ico (min (polarRadius a θ) (polarRadius b θ))
        (max (polarRadius a θ) (polarRadius b θ))).indicator (fun r => ENNReal.ofReal r) r =
      ENNReal.ofReal (|a ^ 2 - b ^ 2| * |Real.cos (2 * θ)|) := by
  set lo : ℝ → ℝ := fun θ => min (polarRadius a θ) (polarRadius b θ) with hlo
  set hi : ℝ → ℝ := fun θ => max (polarRadius a θ) (polarRadius b θ) with hhi
  show ∫⁻ r in Ioi (0 : ℝ), (Ico (lo θ) (hi θ)).indicator (fun r => ENNReal.ofReal r) r = _
  have hlo0 : 0 ≤ lo θ := by
    rw [hlo]
    exact le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hlohi : lo θ ≤ hi θ := by
    rw [hlo, hhi]
    exact min_le_max
  have hsupp : Function.support ((Ico (lo θ) (hi θ)).indicator fun r : ℝ => ENNReal.ofReal r) ⊆ Ioi 0 := by
    intro r hr
    rw [Function.mem_support] at hr
    by_contra h0
    apply hr
    by_cases h : r ∈ Ico (lo θ) (hi θ)
    · rw [indicator_of_mem h, ENNReal.ofReal_eq_zero.2 (not_lt.1 h0)]
    · rw [indicator_of_notMem h]
  have hi_int : IntegrableOn (fun r : ℝ => r) (Ioc (lo θ) (hi θ)) :=
    (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (lo θ) (hi θ))] fun r : ℝ => r :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => hlo0.trans hr.1.le)
  rw [setLIntegral_eq_of_support_subset hsupp, lintegral_indicator measurableSet_Ico,
    setLIntegral_congr Ico_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi_int hnn,
    ← intervalIntegral.integral_of_le hlohi, integral_id]
  congr 1
  have hsq : polarRadius a θ ^ 2 - polarRadius b θ ^ 2 = 2 * ((a ^ 2 - b ^ 2) * Real.cos (2 * θ)) := by
    rw [polarRadius_sq ha ha', polarRadius_sq hb hb']
    ring
  have hra := Real.sqrt_nonneg (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ))
  have hrb := Real.sqrt_nonneg (2 * r₀ ^ 2 + 2 * b ^ 2 * Real.cos (2 * θ))
  have key : hi θ ^ 2 - lo θ ^ 2 = |polarRadius a θ ^ 2 - polarRadius b θ ^ 2| := by
    rw [hlo, hhi]
    simp only
    rcases le_total (polarRadius a θ) (polarRadius b θ) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by unfold polarRadius at h ⊢; nlinarith)]
      ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by unfold polarRadius at h ⊢; nlinarith)]
  rw [key, hsq, abs_mul, abs_two, abs_mul]
  ring

/-- Polar integration (book lines 380-386): for `0 ≤ a, b ≤ r₀`,
`|𝒪_a Δ 𝒪_b| = ½ ∫_0^{2π} 2|a² - b²| |cos 2θ| dθ = 4|a² - b²|`. In polar coordinates (Mathlib's
`Complex.lintegral_comp_polarCoord_symm`, with `θ ∈ (-π, π)`) the symmetric difference is
`{min(ρ_a, ρ_b) ≤ r < max(ρ_a, ρ_b)}` (`mem_oval_polar`), the inner integral is `(max² - min²)/2 = |ρ_a² - ρ_b²|/2
= |a² - b²| |cos 2θ|` (`lintegral_Ico_polarRadius`), and `integral_abs_cos_two_mul` gives the outer one. At `r₀`
the contact point does not affect area (lines 386-387): polar coordinates leave out the origin. -/
theorem volume_symmDiff_oval {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ r₀) (hb : 0 ≤ b) (hb' : b ≤ r₀) :
    volume (oval a ∆ oval b) = ENNReal.ofReal (4 * |a ^ 2 - b ^ 2|) := by
  have hSm : MeasurableSet (oval a ∆ oval b) := (MultipleSources.DomainContinuity.measurableSet_oval a).symmDiff (MultipleSources.DomainContinuity.measurableSet_oval b)
  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ → ℝ, lo = fun θ => min (polarRadius a θ) (polarRadius b θ) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℝ → ℝ, hi = fun θ => max (polarRadius a θ) (polarRadius b θ) := ⟨_, rfl⟩
  have hρc : ∀ c, Continuous (polarRadius c) := fun c => by
    unfold polarRadius
    fun_prop
  set T : Set (ℝ × ℝ) := {p | p.1 ∈ Ico (lo p.2) (hi p.2)} with hT
  have hTm : MeasurableSet T := by
    have h1 : Measurable fun p : ℝ × ℝ => lo p.2 := by
      rw [hlo]
      exact ((hρc a).min (hρc b)).measurable.comp measurable_snd
    have h2 : Measurable fun p : ℝ × ℝ => hi p.2 := by
      rw [hhi]
      exact ((hρc a).max (hρc b)).measurable.comp measurable_snd
    exact (measurableSet_le h1 measurable_fst).inter (measurableSet_lt measurable_fst h2)
  have hpt : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • (oval a ∆ oval b).indicator 1 (Complex.polarCoord.symm p) =
        T.indicator (fun p => ENNReal.ofReal p.1) p := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr : 0 < r := hr
    have hmem : Complex.polarCoord.symm (r, θ) ∈ oval a ∆ oval b ↔ (r, θ) ∈ T := by
      rw [Set.mem_symmDiff, mem_oval_polar ha' hr, mem_oval_polar hb' hr]
      show _ ↔ lo θ ≤ r ∧ r < hi θ
      rw [hlo, hhi]
      simp only [min_le_iff, lt_max_iff, not_lt]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inr h2, Or.inl h1⟩
        · exact ⟨Or.inl h2, Or.inr h1⟩
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact absurd h2 (not_lt.2 h1)
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact absurd h2 (not_lt.2 h1)
    by_cases h : (r, θ) ∈ T
    · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h]
      simp
    · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h]
      simp
  have inner : ∀ θ : ℝ, ∫⁻ r in Ioi (0 : ℝ), T.indicator (fun p => ENNReal.ofReal p.1) (r, θ) =
      ENNReal.ofReal (|a ^ 2 - b ^ 2| * |Real.cos (2 * θ)|) := by
    intro θ
    have e1 : (fun r => T.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (r, θ)) =
        (Ico (lo θ) (hi θ)).indicator (fun r => ENNReal.ofReal r) := by
      funext r
      by_cases h : r ∈ Ico (lo θ) (hi θ)
      · rw [indicator_of_mem h, indicator_of_mem (show (r, θ) ∈ T from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show (r, θ) ∉ T from h)]
    rw [e1, hlo, hhi]
    exact lintegral_Ico_polarRadius ha ha' hb hb' θ
  have hcos_int : IntegrableOn (fun θ : ℝ => |a ^ 2 - b ^ 2| * |Real.cos (2 * θ)|) (Ioo (-Real.pi) Real.pi) :=
    ((by fun_prop : Continuous fun θ : ℝ => |a ^ 2 - b ^ 2| * |Real.cos (2 * θ)|).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hcos_nn : 0 ≤ᵐ[volume.restrict (Ioo (-Real.pi) Real.pi)]
      fun θ : ℝ => |a ^ 2 - b ^ 2| * |Real.cos (2 * θ)| :=
    Eventually.of_forall fun θ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc volume (oval a ∆ oval b) = ∫⁻ z, (oval a ∆ oval b).indicator 1 z := (lintegral_indicator_one hSm).symm
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 • (oval a ∆ oval b).indicator 1 (Complex.polarCoord.symm p) :=
        (Complex.lintegral_comp_polarCoord_symm _).symm
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, T.indicator (fun p => ENNReal.ofReal p.1) p :=
        setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt
    _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ), T.indicator (fun p => ENNReal.ofReal p.1) (r, θ) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod_symm _ ((measurable_fst.ennreal_ofReal).indicator hTm).aemeasurable]
    _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (|a ^ 2 - b ^ 2| * |Real.cos (2 * θ)|) :=
        lintegral_congr fun θ => inner θ
    _ = ENNReal.ofReal (4 * |a ^ 2 - b ^ 2|) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hcos_int hcos_nn, integral_const_mul,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          integral_abs_cos_two_mul]
        ring_nf

/-- The area of a disk of radius `R ≥ 0` in `ℂ` is `π R²`. -/
theorem volume_ball_eq_ofReal (c : ℂ) {R : ℝ} (hR : 0 ≤ R) : volume (ball c R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Book lines 387-388, "enclosing the symmetric difference in annuli of vanishing width": for `|c - c'| ≤ r₀`,
`𝔹(c, r₀) Δ 𝔹(c', r₀)` lies in the annulus `r₀ - |c - c'| ≤ |z - c| < r₀ + |c - c'|`, of area `4π r₀ |c - c'|`. -/
theorem volume_symmDiff_ball_le {c c' : ℂ} (h : ‖c - c'‖ ≤ r₀) :
    volume (ball c r₀ ∆ ball c' r₀) ≤ ENNReal.ofReal (4 * Real.pi * r₀ * ‖c - c'‖) := by
  have hr0 := r₀_pos
  have hδ0 : 0 ≤ ‖c - c'‖ := norm_nonneg _
  have h0 : dist c c' = ‖c - c'‖ := dist_eq_norm c c'
  have h0' : dist c' c = ‖c - c'‖ := by rw [dist_comm, h0]
  have hsub : ball c r₀ ∆ ball c' r₀ ⊆ ball c (r₀ + ‖c - c'‖) \ ball c (r₀ - ‖c - c'‖) := by
    intro z hz
    rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
    · rw [mem_ball] at hz1
      rw [mem_ball, not_lt] at hz2
      refine ⟨by rw [mem_ball]; linarith, ?_⟩
      rw [mem_ball, not_lt]
      linarith [dist_triangle z c c']
    · rw [mem_ball] at hz1
      rw [mem_ball, not_lt] at hz2
      refine ⟨by rw [mem_ball]; linarith [dist_triangle z c' c], ?_⟩
      rw [mem_ball, not_lt]
      linarith
  calc volume (ball c r₀ ∆ ball c' r₀) ≤ volume (ball c (r₀ + ‖c - c'‖) \ ball c (r₀ - ‖c - c'‖)) :=
        measure_mono hsub
    _ = volume (ball c (r₀ + ‖c - c'‖)) - volume (ball c (r₀ - ‖c - c'‖)) :=
        measure_sdiff (ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne
    _ = ENNReal.ofReal (4 * Real.pi * r₀ * ‖c - c'‖) := by
        have hπ := Real.pi_pos
        have hp : 0 ≤ Real.pi * (r₀ - ‖c - c'‖) ^ 2 := by positivity
        rw [volume_ball_eq_ofReal c (by linarith), volume_ball_eq_ofReal c (by linarith),
          ← ENNReal.ofReal_sub _ hp]
        congr 1
        ring

/-- The two-disk case of the area bound (book lines 387-388): for `a, b ≥ r₀` with `|a - b| ≤ r₀`,
`|𝒪_a Δ 𝒪_b| ≤ 8π r₀ |a - b|`, the symmetric difference lying in the union of two annuli. -/
theorem volume_symmDiff_oval_le_of_ge {a b : ℝ} (ha : r₀ ≤ a) (hb : r₀ ≤ b) (hab : |a - b| ≤ r₀) :
    volume (oval a ∆ oval b) ≤ ENNReal.ofReal (8 * Real.pi * r₀ * |a - b|) := by
  have hr0 := r₀_pos
  rw [oval_of_le ha, oval_of_le hb]
  have hsub : (ball (-(a : ℂ)) r₀ ∪ ball (a : ℂ) r₀) ∆ (ball (-(b : ℂ)) r₀ ∪ ball (b : ℂ) r₀) ⊆
      (ball (-(a : ℂ)) r₀ ∆ ball (-(b : ℂ)) r₀) ∪ (ball (a : ℂ) r₀ ∆ ball (b : ℂ) r₀) := by
    intro z hz
    simp only [Set.mem_symmDiff, Set.mem_union] at hz ⊢
    tauto
  have e1 : ‖-(a : ℂ) - -(b : ℂ)‖ = |a - b| := by
    rw [show -(a : ℂ) - -(b : ℂ) = -((a : ℂ) - b) by ring, norm_neg, norm_ofReal_sub]
  have e2 : ‖(a : ℂ) - (b : ℂ)‖ = |a - b| := norm_ofReal_sub a b
  have h1 := volume_symmDiff_ball_le (c := -(a : ℂ)) (c' := -(b : ℂ)) (by rw [e1]; exact hab)
  have h2 := volume_symmDiff_ball_le (c := (a : ℂ)) (c' := (b : ℂ)) (by rw [e2]; exact hab)
  rw [e1] at h1
  rw [e2] at h2
  calc _ ≤ volume ((ball (-(a : ℂ)) r₀ ∆ ball (-(b : ℂ)) r₀) ∪ (ball (a : ℂ) r₀ ∆ ball (b : ℂ) r₀)) :=
        measure_mono hsub
    _ ≤ volume (ball (-(a : ℂ)) r₀ ∆ ball (-(b : ℂ)) r₀) + volume (ball (a : ℂ) r₀ ∆ ball (b : ℂ) r₀) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (4 * Real.pi * r₀ * |a - b|) + ENNReal.ofReal (4 * Real.pi * r₀ * |a - b|) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (8 * Real.pi * r₀ * |a - b|) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- Book lines 380-388: `|𝒪_{a_n} Δ 𝒪_a| → 0` when `a_n → a` (`a_n, a ≥ 0`). Eventually either both shapes are ovals
or tangent disks (`a_n, a ≤ r₀`, the polar formula `volume_symmDiff_oval`), or both are two disks (`a_n, a ≥ r₀`, the
annuli, `volume_symmDiff_oval_le_of_ge`). -/
theorem tendsto_volume_symmDiff_oval {a : ℝ} (ha : 0 ≤ a) {an : ℕ → ℝ} (han : ∀ n, 0 ≤ an n)
    (h : Tendsto an atTop (𝓝 a)) : Tendsto (fun n => volume (oval (an n) ∆ oval a)) atTop (𝓝 0) := by
  have hr0 := r₀_pos
  have hg1 : Tendsto (fun n => ENNReal.ofReal (4 * |an n ^ 2 - a ^ 2|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 4 * |an n ^ 2 - a ^ 2|) atTop (𝓝 (4 * |a ^ 2 - a ^ 2|)) :=
      (((h.pow 2).sub_const _).abs).const_mul 4
    rw [sub_self, abs_zero, mul_zero] at h1
    simpa using ENNReal.tendsto_ofReal h1
  have hg2 : Tendsto (fun n => ENNReal.ofReal (8 * Real.pi * r₀ * |an n - a|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 8 * Real.pi * r₀ * |an n - a|) atTop (𝓝 (8 * Real.pi * r₀ * |a - a|)) :=
      ((h.sub_const a).abs).const_mul _
    rw [sub_self, abs_zero, mul_zero] at h1
    simpa using ENNReal.tendsto_ofReal h1
  have hle : ∀ᶠ n in atTop, volume (oval (an n) ∆ oval a) ≤
      ENNReal.ofReal (4 * |an n ^ 2 - a ^ 2|) + ENNReal.ofReal (8 * Real.pi * r₀ * |an n - a|) := by
    have h1 : ∀ᶠ n in atTop, |an n - a| ≤ r₀ := by
      have h3 : Tendsto (fun n => |an n - a|) atTop (𝓝 0) := by
        have := (h.sub_const a).abs
        rwa [sub_self, abs_zero] at this
      exact h3.eventually (eventually_le_nhds hr0)
    have h2 : ∀ᶠ n in atTop, (an n ≤ r₀ ∧ a ≤ r₀) ∨ (r₀ ≤ an n ∧ r₀ ≤ a) := by
      rcases lt_trichotomy a r₀ with hlt | heq | hgt
      · filter_upwards [h.eventually (eventually_le_nhds hlt)] with n hn
        exact Or.inl ⟨hn, hlt.le⟩
      · exact Eventually.of_forall fun n =>
          (le_total (an n) r₀).imp (fun h' => ⟨h', heq.le⟩) (fun h' => ⟨h', heq.ge⟩)
      · filter_upwards [h.eventually (eventually_ge_nhds hgt)] with n hn
        exact Or.inr ⟨hn, hgt.le⟩
    filter_upwards [h1, h2] with n hn1 hn2
    rcases hn2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [volume_symmDiff_oval (han n) h3 ha h4]
      exact le_self_add
    · exact (volume_symmDiff_oval_le_of_ge h3 h4 hn1).trans le_add_self
  have hsum := hg1.add hg2
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) hle

end LaplacianGrowth.MultipleSources.DomainContinuityL1
