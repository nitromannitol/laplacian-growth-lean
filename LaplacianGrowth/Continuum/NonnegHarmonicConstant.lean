import LaplacianGrowth.Continuum.AtMostQuadratic

/-!
# The corollary after `t.harnack`: every nonnegative harmonic function on `ℝ^d` is constant

`chapter-continuous-potential-theory.tex` (book pin `65beea4`), the unlabelled corollary of lines 927-929 (after
`t.harnack`). The book leaves the proof to exercise `x.nonnegharmonic` (line 2597); the proof here is the one of
Solution `nonnegharmonic`, `chapter-solutions.tex` lines 1011-1023.

Book-line map (lines of `chapter-solutions.tex`):
* FILL (line 1014, "`z ↦ h(Rz)`" is nonnegative and harmonic in `𝔹(0, 1)`): `isMVHarmonicOn_comp_smul_univ`
  (`AtMostQuadratic.isMVHarmonicOn_comp_smul_ball`);
* lines 1012-1020 (for `R > |x|`, the bounds `eq:harnack-center-bounds` applied to `z ↦ h(Rz)` with `r = |x|/R`, and
  the display): `scaled_center_bounds` (`Harnack.harnack_center_bounds`);
* line 1021 ("Taking `R → ∞`, both coefficients tend to `1`"): `tendsto_lower_coeff`, `tendsto_upper_coeff`;
* lines 1021-1022 ("so `h(x) = h(0)`"): `eq_value_at_zero`;
* line 1022 ("Since `x` was arbitrary, `h` is constant"): `eq_of_nonneg_of_isMVHarmonicOn_univ`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.NonnegHarmonicConstant

variable {d : ℕ}

/-- FILL (Solution `nonnegharmonic`, `chapter-solutions.tex` 65beea4 line 1014, "`z ↦ h(Rz)`"): if `h` is harmonic in
`ℝ^d` and `R > 0`, then `z ↦ h(Rz)` is harmonic in `𝔹(0, 1)` (`AtMostQuadratic.isMVHarmonicOn_comp_smul_ball`: `h` is
harmonic in `𝔹(0, R)`). -/
theorem isMVHarmonicOn_comp_smul_univ (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn Set.univ h) {R : ℝ}
    (hR : 0 < R) : IsMVHarmonicOn (ball (0 : EucSpace d) 1) (fun z => h (R • z)) :=
  AtMostQuadratic.isMVHarmonicOn_comp_smul_ball hd hR fun x _ => hh x (mem_univ x)

/-- Solution `nonnegharmonic` (`chapter-solutions.tex`, 65beea4 lines 1012-1020): for `h` nonnegative and harmonic in
`ℝ^d`, `x ∈ ℝ^d` and `R > |x|`, applying the bounds `eq:harnack-center-bounds` (`Harnack.harnack_center_bounds`) to
`z ↦ h(Rz)` with `r = |x|/R`, at the point `x/R`,
`(1 - |x|/R)/(1 + |x|/R)^{d-1} h(0) ≤ h(x) ≤ (1 + |x|/R)/(1 - |x|/R)^{d-1} h(0)`. -/
theorem scaled_center_bounds (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh0 : ∀ x, 0 ≤ h x)
    (hh : IsMVHarmonicOn Set.univ h) (x : EucSpace d) {R : ℝ} (hR : ‖x‖ < R) :
    (1 - ‖x‖ / R) / (1 + ‖x‖ / R) ^ (d - 1) * h 0 ≤ h x ∧
      h x ≤ (1 + ‖x‖ / R) / (1 - ‖x‖ / R) ^ (d - 1) * h 0 := by
  have hR0 : 0 < R := (norm_nonneg x).trans_lt hR
  have hr1 : ‖x‖ / R < 1 := (div_lt_one hR0).2 hR
  have hw : R⁻¹ • x ∈ closedBall (0 : EucSpace d) (‖x‖ / R) := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, div_eq_inv_mul]
  have key := Harnack.harnack_center_bounds hd (h := fun z => h (R • z)) (fun z _ => hh0 (R • z))
    (isMVHarmonicOn_comp_smul_univ hd hh hR0) hr1 hw
  simp only [smul_zero, smul_inv_smul₀ hR0.ne'] at key
  exact key

/-- Solution `nonnegharmonic` (`chapter-solutions.tex`, 65beea4 line 1021, "Taking `R → ∞`, both coefficients tend to
`1`"), the lower coefficient: `(1 - s/R)/(1 + s/R)^{d-1} → 1` as `R → ∞`. -/
theorem tendsto_lower_coeff (s : ℝ) :
    Tendsto (fun R : ℝ => (1 - s / R) / (1 + s / R) ^ (d - 1)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun R : ℝ => s / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h : Tendsto (fun R : ℝ => (1 - s / R) / (1 + s / R) ^ (d - 1)) atTop
      (𝓝 ((1 - 0) / (1 + 0) ^ (d - 1))) := (h1.sub h0).div ((h1.add h0).pow (d - 1)) (by simp)
  simpa only [sub_zero, add_zero, one_pow, div_one] using h

/-- Solution `nonnegharmonic` (`chapter-solutions.tex`, 65beea4 line 1021, "Taking `R → ∞`, both coefficients tend to
`1`"), the upper coefficient: `(1 + s/R)/(1 - s/R)^{d-1} → 1` as `R → ∞`. -/
theorem tendsto_upper_coeff (s : ℝ) :
    Tendsto (fun R : ℝ => (1 + s / R) / (1 - s / R) ^ (d - 1)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun R : ℝ => s / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h : Tendsto (fun R : ℝ => (1 + s / R) / (1 - s / R) ^ (d - 1)) atTop
      (𝓝 ((1 + 0) / (1 - 0) ^ (d - 1))) := (h1.add h0).div ((h1.sub h0).pow (d - 1)) (by simp)
  simpa only [sub_zero, add_zero, one_pow, div_one] using h

/-- Solution `nonnegharmonic` (`chapter-solutions.tex`, 65beea4 lines 1021-1022, "Taking `R → ∞`, both coefficients
tend to `1`, so `h(x) = h(0)`"): the bounds of `scaled_center_bounds` hold for all `R > |x|`, and their two sides tend
to `h(0)`. -/
theorem eq_value_at_zero (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh0 : ∀ x, 0 ≤ h x) (hh : IsMVHarmonicOn Set.univ h)
    (x : EucSpace d) : h x = h 0 := by
  have hev : ∀ᶠ R : ℝ in atTop, ‖x‖ < R := eventually_gt_atTop ‖x‖
  refine le_antisymm ?_ ?_
  · have ht := (tendsto_upper_coeff (d := d) ‖x‖).mul_const (h 0)
    rw [one_mul] at ht
    exact ge_of_tendsto ht (hev.mono fun R hR => (scaled_center_bounds hd hh0 hh x hR).2)
  · have ht := (tendsto_lower_coeff (d := d) ‖x‖).mul_const (h 0)
    rw [one_mul] at ht
    exact le_of_tendsto ht (hev.mono fun R hR => (scaled_center_bounds hd hh0 hh x hR).1)

/-- The corollary after `t.harnack` (`chapter-continuous-potential-theory.tex`, 65beea4 line 928): "Every nonnegative
harmonic function on `ℝ^d` is constant." Proof of Solution `nonnegharmonic` (`chapter-solutions.tex`, lines 1012-1022):
`h(x) = h(0)` for every `x` (`eq_value_at_zero`); "Since `x` was arbitrary, `h` is constant" (line 1022). -/
theorem eq_of_nonneg_of_isMVHarmonicOn_univ (hd : 1 ≤ d) {h : EucSpace d → ℝ} (hh0 : ∀ x, 0 ≤ h x)
    (hh : IsMVHarmonicOn Set.univ h) : ∀ x y, h x = h y :=
  fun x y => (eq_value_at_zero hd hh0 hh x).trans (eq_value_at_zero hd hh0 hh y).symm

end LaplacianGrowth.Continuum.NonnegHarmonicConstant
