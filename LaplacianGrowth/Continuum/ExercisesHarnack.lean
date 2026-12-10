import LaplacianGrowth.Continuum.PoissonKernel
import LaplacianGrowth.Continuum.EquivalentDefs

/-!
# Exercise `x.harnackpoisson` (`chapter-continuous-potential-theory.tex`, book pin `65beea4`, line 2576)

The constants of the bounds `eq:harnack-center-bounds` are optimal. The proof follows the solution
(`chapter-solutions.tex`, lines 968-984). Map of the Lean names to the solution's lines:

* lines 969-975 ("take the Poisson kernel at a point `y` on the unit sphere, `h(x) = (1 - |x|²)/|x - y|^d`, which is
  positive and harmonic in the unit ball with `h(0) = 1`"): the library's `poissonKernel_pos`,
  `PoissonKernel.isHarmonicR_poissonKernel` (with the bridge `isMVHarmonicOn_iff_isHarmonicR`) and
  `poissonKernel_zero_left`, assembled in `exists_harmonic_attaining_center_bounds`;
* lines 975-982 ("at the points `x = ±ry` we have `h(ry) = (1 + r)/(1 - r)^{d-1}` and
  `h(-ry) = (1 - r)/(1 + r)^{d-1}`"): `poissonKernel_smul_self`, `poissonKernel_neg_smul_self`;
* line 983 ("so neither of the bounds can be improved"): `exists_harmonic_attaining_center_bounds`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesHarnack

variable {d : ℕ}

/-- `x.harnackpoisson` (65beea4 line 2576; solution lines 975-978): for `|y| = 1` and `0 ≤ r < 1`, the Poisson kernel
at the point `ry` is `h(ry) = (1 - r²)/(1 - r)^d = (1 + r)/(1 - r)^{d-1}`. -/
theorem poissonKernel_smul_self (hd : 1 ≤ d) {y : EucSpace d} (hy : ‖y‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    poissonKernel (r • y) y = (1 + r) / (1 - r) ^ (d - 1) := by
  have h1 : r • y - y = (r - 1) • y := by rw [sub_smul, one_smul]
  have hn : ‖r • y‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0, hy, mul_one]
  have hm : ‖r • y - y‖ = 1 - r := by
    rw [h1, norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  unfold poissonKernel
  rw [hn, hm]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2 : (1 - r) ≠ 0 := (sub_pos.2 hr1).ne'
  have : (1 - r) ^ n ≠ 0 := pow_ne_zero n h2
  rw [pow_succ]
  field_simp
  ring

/-- `x.harnackpoisson` (65beea4 line 2576; solution lines 975-980): for `|y| = 1` and `0 ≤ r < 1`, the Poisson kernel
at the point `-ry` is `h(-ry) = (1 - r²)/(1 + r)^d = (1 - r)/(1 + r)^{d-1}`. -/
theorem poissonKernel_neg_smul_self (hd : 1 ≤ d) {y : EucSpace d} (hy : ‖y‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) :
    poissonKernel (-(r • y)) y = (1 - r) / (1 + r) ^ (d - 1) := by
  have h1 : -(r • y) - y = (-(1 + r)) • y := by
    rw [neg_smul, add_smul, one_smul]
    abel
  have hn : ‖-(r • y)‖ = r := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hr0, hy, mul_one]
  have hm : ‖-(r • y) - y‖ = 1 + r := by
    rw [h1, norm_smul, hy, mul_one, norm_neg, Real.norm_of_nonneg (by linarith)]
  unfold poissonKernel
  rw [hn, hm]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2 : (1 + r) ≠ 0 := by linarith
  have : (1 + r) ^ n ≠ 0 := pow_ne_zero n h2
  rw [pow_succ]
  field_simp
  ring

/-- `x.harnackpoisson` (65beea4 line 2576; solution lines 968-984): for `d ≥ 1` and `0 ≤ r < 1` there is a positive
harmonic function `h` on `𝔹(0, 1)` with `h(0) = 1` that attains both bounds of `eq:harnack-center-bounds` on
`𝔹̄(0, r)`. The solution's function: the Poisson kernel `h(x) = (1 - |x|²)/|x - y|^d` at a point `y` of the unit
sphere (here `y = 𝐞_1`), which is positive and harmonic in the unit ball with `h(0) = 1`, at the points `x = ±ry`. -/
theorem exists_harmonic_attaining_center_bounds (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ h : EucSpace d → ℝ, (∀ x ∈ ball (0 : EucSpace d) 1, 0 < h x) ∧
      IsMVHarmonicOn (ball (0 : EucSpace d) 1) h ∧ h 0 = 1 ∧
      (∃ w ∈ closedBall (0 : EucSpace d) r, h w = (1 + r) / (1 - r) ^ (d - 1)) ∧
      ∃ w ∈ closedBall (0 : EucSpace d) r, h w = (1 - r) / (1 + r) ^ (d - 1) := by
  have hy : ‖eucBasis d ⟨0, hd⟩‖ = 1 := by simp [eucBasis]
  have hn : ‖r • eucBasis d ⟨0, hd⟩‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0, hy, mul_one]
  refine ⟨fun x => poissonKernel x (eucBasis d ⟨0, hd⟩),
    fun x hx => poissonKernel_pos (mem_ball_zero_iff.1 hx) hy,
    (isMVHarmonicOn_iff_isHarmonicR hd isOpen_ball).2 (PoissonKernel.isHarmonicR_poissonKernel hy),
    poissonKernel_zero_left hy,
    ⟨r • eucBasis d ⟨0, hd⟩, ?_, poissonKernel_smul_self hd hy hr0 hr1⟩,
    ⟨-(r • eucBasis d ⟨0, hd⟩), ?_, poissonKernel_neg_smul_self hd hy hr0⟩⟩
  · rw [mem_closedBall_zero_iff, hn]
  · rw [mem_closedBall_zero_iff, norm_neg, hn]

end LaplacianGrowth.Continuum.ExercisesHarnack
