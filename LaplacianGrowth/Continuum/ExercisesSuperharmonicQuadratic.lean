import LaplacianGrowth.Continuum.MinimumPrinciple

/-!
# Exercise `x.linearquadratic` (`chapter-continuous-potential-theory.tex`, book pin `65beea4`, line 2206)

The library lemmas for the exercise: the functions `x_i`, `x_i x_j` (`i ≠ j`) and `x_i² - x_j²` are harmonic in `ℝ^d`,
and the second proof of `l.linearquadratic` from them. Each proof follows the solution (`chapter-solutions.tex`, lines
245-278); the steps the solution leaves out are marked FILL. Map of the Lean names to the solution's lines:

* lines 246-255 ("by translation invariance and reflection symmetry of the ball"): `setAverage_ball_coord`
  (`Avg_r x_i(y) = y_i`), `setAverage_ball_coord_mul_coord_of_ne` (`Avg_r(x_i x_j)(y) = y_i y_j`, `i ≠ j`),
  `setAverage_ball_sq_sub_sq` (`Avg_r(x_i² - x_j²)(y) = y_i² - y_j²`); the common expansion of `(y + w)_i (y + w)_j` is
  `setAverage_ball_coord_mul_coord`. The symmetries are the library's `integral_ball_coord`,
  `integral_ball_coord_mul_coord` (the reflection `x_i ↦ -x_i`) and `integral_ball_coord_sq_eq` (the reflection
  exchanging `x_i` and `x_j`).
* line 256 ("so the three functions in the exercise are harmonic"): `isMVHarmonicOn_coord`,
  `isMVHarmonicOn_coord_mul_coord`, `isMVHarmonicOn_sq_sub_sq`.
* line 258 ("we may replace `M` by its symmetric part"): `quadratic_symm`.
* lines 259-263 ("the trace-free quadratic `xᵀMx - (tr M/d)|x|²` is a linear combination of the functions `x_i x_j` and
  `x_i² - x_j²`"): `quadratic_decomposition`.
* lines 264-268 ("in polar coordinates `Avg_r|·|²(y) = |y|² + d r²/(d+2)`"): `setAverage_ball_norm_sq`.
* lines 269-275 ("hence `Avg_r(xᵀMx)(y) = yᵀMy + r² tr M/(d+2)`"): `setAverage_ball_quadratic_of_decomposition` (for
  the matrix as it is) and `setAverage_ball_quadratic_second` (through the symmetric part).
* lines 276-277 ("this identity gives both assertions about the quadratic function, and the linear assertion follows
  from the first displayed identity"): `setAverage_ball_linear_second`, `linearQuadratic_second`.
* FILL (linearity of the average over a ball, used without mention): `setAverage_ball_add`, `setAverage_ball_add₃`,
  `setAverage_ball_const_mul`, `setAverage_ball_sum`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesSuperharmonic

variable {d : ℕ}

/-! ### Linearity of the average over a ball (FILL) -/

/-- FILL: the average over a ball of a sum of two continuous functions is the sum of the averages. -/
theorem setAverage_ball_add {f g : EucSpace d → ℝ} (hf : Continuous f) (hg : Continuous g) (y : EucSpace d)
    (r : ℝ) : ⨍ z in ball y r, (f z + g z) = (⨍ z in ball y r, f z) + ⨍ z in ball y r, g z := by
  simp only [setAverage_eq]
  rw [integral_add (integrableOn_ball_of_continuous hf y r) (integrableOn_ball_of_continuous hg y r), smul_add]

/-- FILL: the average over a ball of a sum of three continuous functions. -/
theorem setAverage_ball_add₃ {f g k : EucSpace d → ℝ} (hf : Continuous f) (hg : Continuous g) (hk : Continuous k)
    (y : EucSpace d) (r : ℝ) :
    ⨍ z in ball y r, (f z + g z + k z) =
      (⨍ z in ball y r, f z) + (⨍ z in ball y r, g z) + ⨍ z in ball y r, k z := by
  have h1 := setAverage_ball_add (hf.add hg) hk y r
  have h2 := setAverage_ball_add hf hg y r
  rw [← h2]
  exact h1

/-- FILL: a constant factor comes out of the average over a ball. -/
theorem setAverage_ball_const_mul (c : ℝ) (f : EucSpace d → ℝ) (y : EucSpace d) (r : ℝ) :
    ⨍ z in ball y r, c * f z = c * ⨍ z in ball y r, f z := by
  simp only [setAverage_eq, smul_eq_mul]
  rw [integral_const_mul, mul_left_comm]

/-- FILL: the average over a ball of a finite sum of continuous functions is the sum of the averages. -/
theorem setAverage_ball_sum {ι : Type*} (s : Finset ι) {f : ι → EucSpace d → ℝ} (hf : ∀ i, Continuous (f i))
    (y : EucSpace d) (r : ℝ) : ⨍ z in ball y r, ∑ i ∈ s, f i z = ∑ i ∈ s, ⨍ z in ball y r, f i z := by
  simp only [setAverage_eq]
  rw [integral_finsetSum s fun i _ => integrableOn_ball_of_continuous (hf i) y r, Finset.smul_sum]

/-! ### The three functions of the exercise (solution lines 246-256) -/

/-- `x.linearquadratic` (65beea4 line 2206; solution lines 246-250): `Avg_r x_i(y) = y_i`, by translation invariance
(`setIntegral_ball_eq_zero_center`) and the reflection symmetry `x_i ↦ -x_i` of the ball (`integral_ball_coord`). -/
theorem setAverage_ball_coord (hd : 1 ≤ d) (i : Fin d) (y : EucSpace d) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball y r, z i = y i := by
  have hV : unitBallVolume d * r ^ d ≠ 0 := (mul_pos (GreenContinuum.unitBallVolume_pos d) (pow_pos hr d)).ne'
  rw [setAverage_eq, setIntegral_ball_eq_zero_center (fun z : EucSpace d => z i)]
  simp only [PiLp.add_apply]
  rw [integral_add, setIntegral_const, integral_ball_coord, volume_real_ball hd y hr.le,
    volume_real_ball hd 0 hr.le]
  · simp only [smul_eq_mul, add_zero]
    rw [inv_mul_cancel_left₀ hV]
  all_goals exact integrableOn_ball_of_continuous (by fun_prop) 0 r

/-- `x.linearquadratic` (solution lines 246-254), the common computation: by translation invariance, expanding
`(y + w)_i (y + w)_j` and using the reflection symmetry for the first moments (`integral_ball_coord`),
`Avg_r(x_i x_j)(y) = y_i y_j + (ω_d r^d)⁻¹ ∫_{𝔹(0, r)} w_i w_j dw`. -/
theorem setAverage_ball_coord_mul_coord (hd : 1 ≤ d) (i j : Fin d) (y : EucSpace d) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball y r, z i * z j =
      y i * y j + (unitBallVolume d * r ^ d)⁻¹ * ∫ w in ball (0 : EucSpace d) r, w i * w j := by
  have hV : unitBallVolume d * r ^ d ≠ 0 := (mul_pos (GreenContinuum.unitBallVolume_pos d) (pow_pos hr d)).ne'
  have hexp : ∀ w : EucSpace d, (y + w) i * (y + w) j = y i * y j + y i * w j + y j * w i + w i * w j := by
    intro w
    simp only [PiLp.add_apply]
    ring
  rw [setAverage_eq, setIntegral_ball_eq_zero_center (fun z : EucSpace d => z i * z j)]
  simp only [hexp]
  rw [integral_add, integral_add, integral_add, setIntegral_const, integral_const_mul, integral_const_mul,
    integral_ball_coord, integral_ball_coord, volume_real_ball hd y hr.le, volume_real_ball hd 0 hr.le]
  · simp only [smul_eq_mul, mul_zero, add_zero]
    rw [mul_add, inv_mul_cancel_left₀ hV]
  all_goals exact integrableOn_ball_of_continuous (by fun_prop) 0 r

/-- `x.linearquadratic` (65beea4 line 2206; solution lines 246-251): `Avg_r(x_i x_j)(y) = y_i y_j` for `i ≠ j`, by
translation invariance and the reflection symmetry `x_i ↦ -x_i` of the ball (`integral_ball_coord_mul_coord`). -/
theorem setAverage_ball_coord_mul_coord_of_ne (hd : 1 ≤ d) {i j : Fin d} (hij : i ≠ j) (y : EucSpace d) {r : ℝ}
    (hr : 0 < r) : ⨍ z in ball y r, z i * z j = y i * y j := by
  rw [setAverage_ball_coord_mul_coord hd i j y hr, integral_ball_coord_mul_coord hij r, mul_zero, add_zero]

/-- `x.linearquadratic` (65beea4 line 2206; solution lines 246-252): `Avg_r(x_i² - x_j²)(y) = y_i² - y_j²`, by
translation invariance and the reflection symmetry of the ball exchanging `x_i` and `x_j`
(`integral_ball_coord_sq_eq`). -/
theorem setAverage_ball_sq_sub_sq (hd : 1 ≤ d) (i j : Fin d) (y : EucSpace d) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball y r, (z i ^ 2 - z j ^ 2) = y i ^ 2 - y j ^ 2 := by
  have hsq : ∫ w in ball (0 : EucSpace d) r, w j * w j = ∫ w in ball (0 : EucSpace d) r, w i * w i := by
    simpa only [sq] using integral_ball_coord_sq_eq i j r
  have hsplit : ⨍ z in ball y r, (z i ^ 2 - z j ^ 2) =
      (⨍ z in ball y r, z i * z i) + (-1) * ⨍ z in ball y r, z j * z j := by
    have h1 : ∀ z : EucSpace d, z i ^ 2 - z j ^ 2 = z i * z i + (-1) * (z j * z j) := fun z => by ring
    simp only [h1]
    have h2 := setAverage_ball_add (f := fun z : EucSpace d => z i * z i)
      (g := fun z : EucSpace d => (-1) * (z j * z j)) (by fun_prop) (by fun_prop) y r
    have h3 := setAverage_ball_const_mul (-1) (fun z : EucSpace d => z j * z j) y r
    rw [← h3]
    exact h2
  rw [hsplit, setAverage_ball_coord_mul_coord hd i i y hr, setAverage_ball_coord_mul_coord hd j j y hr, hsq]
  ring

/-- `x.linearquadratic` (65beea4 line 2206; solution line 256): the function `x_i` is harmonic in `ℝ^d`
(`setAverage_ball_coord`; the neighbourhood is `𝔹(x, 1)`). -/
theorem isMVHarmonicOn_coord (hd : 1 ≤ d) (i : Fin d) :
    IsMVHarmonicOn (univ : Set (EucSpace d)) (fun x => x i) :=
  fun x _ => ⟨ball x 1, ball_mem_nhds x one_pos, integrableOn_ball_of_continuous (by fun_prop) x 1,
    fun y _ hr _ => (setAverage_ball_coord hd i y hr).symm⟩

/-- `x.linearquadratic` (65beea4 line 2206; solution line 256): the function `x_i x_j`, `i ≠ j`, is harmonic in `ℝ^d`
(`setAverage_ball_coord_mul_coord_of_ne`). -/
theorem isMVHarmonicOn_coord_mul_coord (hd : 1 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    IsMVHarmonicOn (univ : Set (EucSpace d)) (fun x => x i * x j) :=
  fun x _ => ⟨ball x 1, ball_mem_nhds x one_pos, integrableOn_ball_of_continuous (by fun_prop) x 1,
    fun y _ hr _ => (setAverage_ball_coord_mul_coord_of_ne hd hij y hr).symm⟩

/-- `x.linearquadratic` (65beea4 line 2206; solution line 256): the function `x_i² - x_j²` is harmonic in `ℝ^d`
(`setAverage_ball_sq_sub_sq`). -/
theorem isMVHarmonicOn_sq_sub_sq (hd : 1 ≤ d) (i j : Fin d) :
    IsMVHarmonicOn (univ : Set (EucSpace d)) (fun x => x i ^ 2 - x j ^ 2) :=
  fun x _ => ⟨ball x 1, ball_mem_nhds x one_pos, integrableOn_ball_of_continuous (by fun_prop) x 1,
    fun y _ hr _ => (setAverage_ball_sq_sub_sq hd i j y hr).symm⟩

/-! ### The second proof of `l.linearquadratic` (solution lines 258-277) -/

/-- `x.linearquadratic` (solution line 258, "we may replace `M` by its symmetric part"): the quadratic form of the
symmetric part `(M + Mᵀ)/2` is the quadratic form of `M`. -/
theorem quadratic_symm (M : Fin d → Fin d → ℝ) (z : EucSpace d) :
    ∑ i, ∑ j, (M i j + M j i) / 2 * z i * z j = ∑ i, ∑ j, M i j * z i * z j := by
  have h1 : ∑ i, ∑ j, M j i * z i * z j = ∑ i, ∑ j, M i j * z i * z j :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have h2 : ∀ i j, (M i j + M j i) / 2 * z i * z j = M i j * z i * z j / 2 + M j i * z i * z j / 2 :=
    fun i j => by ring
  simp only [h2, Finset.sum_add_distrib, ← Finset.sum_div, h1]
  ring

/-- `x.linearquadratic` (solution lines 259-263): the trace-free quadratic `xᵀMx - (tr M/d)|x|²` is a linear
combination of the functions `x_i x_j` (`i ≠ j`, with coefficient `M_{ij}`) and `x_i² - x_j²` (with coefficient
`M_{ii}/d`). FILL: the solution does not write the combination. -/
theorem quadratic_decomposition (hd : 1 ≤ d) (M : Fin d → Fin d → ℝ) (z : EucSpace d) :
    ∑ i, ∑ j, M i j * z i * z j =
      (∑ i, ∑ j, (if i = j then 0 else M i j) * (z i * z j)) +
        (∑ i, ∑ j, M i i / d * (z i ^ 2 - z j ^ 2)) + (∑ i, M i i) / d * ‖z‖ ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : ∀ i, ∑ j, M i j * z i * z j =
      (∑ j, (if i = j then 0 else M i j) * (z i * z j)) + M i i * z i ^ 2 := by
    intro i
    have h : ∀ j, M i j * z i * z j =
        (if i = j then 0 else M i j) * (z i * z j) + (if i = j then M i j * z i * z j else 0) := by
      intro j
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij]
        ring
      · rw [if_neg hij, if_neg hij]
        ring
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
    ring
  have h2 : ∀ i, ∑ j, M i i / d * (z i ^ 2 - z j ^ 2) = M i i * z i ^ 2 - M i i / d * ∑ j, z j ^ 2 := by
    intro i
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h2 i,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, EuclideanSpace.real_norm_sq_eq]
  ring

/-- `x.linearquadratic` (solution lines 264-268): `Avg_r|·|²(y) = |y|² + d r²/(d+2)`. By translation invariance and
the reflection symmetry (`setAverage_ball_coord_mul_coord`), `Avg_r|·|²(y) = |y|² + (ω_d r^d)⁻¹ ∫_{𝔹(0, r)} |w|² dw`,
and the last integral is computed in polar coordinates (`integral_ball_norm_sq`). -/
theorem setAverage_ball_norm_sq (hd : 1 ≤ d) (y : EucSpace d) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball y r, ‖z‖ ^ 2 = ‖y‖ ^ 2 + d / (d + 2) * r ^ 2 := by
  have hpolar := integral_ball_norm_sq hd hr
  have hsum : ∫ w in ball (0 : EucSpace d) r, ‖w‖ ^ 2 =
      ∑ j : Fin d, ∫ w in ball (0 : EucSpace d) r, w j ^ 2 := by
    have h := integral_finsetSum (μ := volume.restrict (ball (0 : EucSpace d) r)) Finset.univ
      (f := fun (j : Fin d) (w : EucSpace d) => w j ^ 2)
      fun j _ => integrableOn_ball_of_continuous (by fun_prop) 0 r
    rw [← h]
    congr 1
    funext w
    exact EuclideanSpace.real_norm_sq_eq w
  have hi : ∀ i : Fin d, ⨍ z in ball y r, z i ^ 2 =
      y i ^ 2 + (unitBallVolume d * r ^ d)⁻¹ * ∫ w in ball (0 : EucSpace d) r, w i ^ 2 := by
    intro i
    have h := setAverage_ball_coord_mul_coord hd i i y hr
    simp only [← sq] at h
    exact h
  have hsplit : ⨍ z in ball y r, ‖z‖ ^ 2 = ∑ i : Fin d, ⨍ z in ball y r, z i ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    exact setAverage_ball_sum Finset.univ (f := fun (i : Fin d) (z : EucSpace d) => z i ^ 2)
      (fun i => by fun_prop) y r
  rw [hsplit, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum, hpolar,
    EuclideanSpace.real_norm_sq_eq]
  have hω : unitBallVolume d ≠ 0 := (GreenContinuum.unitBallVolume_pos d).ne'
  have hr0 : r ≠ 0 := hr.ne'
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  congr 1
  field_simp
  ring

/-- `x.linearquadratic` (solution lines 259-275): `Avg_r(xᵀMx)(y) = yᵀMy + r² tr M/(d+2)`, from the decomposition of
the trace-free quadratic into the functions `x_i x_j` and `x_i² - x_j²` (`quadratic_decomposition`), whose averages
are their values at the centre (`setAverage_ball_coord_mul_coord_of_ne`, `setAverage_ball_sq_sub_sq`), and
`Avg_r|·|²(y) = |y|² + d r²/(d+2)` (`setAverage_ball_norm_sq`). -/
theorem setAverage_ball_quadratic_of_decomposition (hd : 1 ≤ d) (M : Fin d → Fin d → ℝ) (y : EucSpace d) {r : ℝ}
    (hr : 0 < r) :
    ⨍ z in ball y r, ∑ i, ∑ j, M i j * z i * z j =
      (∑ i, ∑ j, M i j * y i * y j) + r ^ 2 / (d + 2) * ∑ i, M i i := by
  have hA : ⨍ z in ball y r, ∑ i, ∑ j, (if i = j then 0 else M i j) * (z i * z j) =
      ∑ i, ∑ j, (if i = j then 0 else M i j) * (y i * y j) := by
    refine (setAverage_ball_sum Finset.univ
      (f := fun (i : Fin d) (z : EucSpace d) => ∑ j, (if i = j then 0 else M i j) * (z i * z j))
      (fun i => by fun_prop) y r).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (setAverage_ball_sum Finset.univ
      (f := fun (j : Fin d) (z : EucSpace d) => (if i = j then 0 else M i j) * (z i * z j))
      (fun j => by fun_prop) y r).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (setAverage_ball_const_mul (if i = j then 0 else M i j) (fun z : EucSpace d => z i * z j) y r).trans ?_
    by_cases hij : i = j
    · rw [if_pos hij, zero_mul, zero_mul]
    · rw [setAverage_ball_coord_mul_coord_of_ne hd hij y hr]
  have hB : ⨍ z in ball y r, ∑ i, ∑ j, M i i / d * (z i ^ 2 - z j ^ 2) =
      ∑ i, ∑ j, M i i / d * (y i ^ 2 - y j ^ 2) := by
    refine (setAverage_ball_sum Finset.univ
      (f := fun (i : Fin d) (z : EucSpace d) => ∑ j, M i i / d * (z i ^ 2 - z j ^ 2))
      (fun i => by fun_prop) y r).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (setAverage_ball_sum Finset.univ
      (f := fun (j : Fin d) (z : EucSpace d) => M i i / d * (z i ^ 2 - z j ^ 2))
      (fun j => by fun_prop) y r).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (setAverage_ball_const_mul (M i i / d) (fun z : EucSpace d => z i ^ 2 - z j ^ 2) y r).trans ?_
    rw [setAverage_ball_sq_sub_sq hd i j y hr]
  have hC : ⨍ z in ball y r, (∑ i, M i i) / d * ‖z‖ ^ 2 =
      (∑ i, M i i) / d * (‖y‖ ^ 2 + d / (d + 2) * r ^ 2) := by
    refine (setAverage_ball_const_mul ((∑ i, M i i) / d) (fun z : EucSpace d => ‖z‖ ^ 2) y r).trans ?_
    rw [setAverage_ball_norm_sq hd y hr]
  simp only [quadratic_decomposition hd M]
  refine (setAverage_ball_add₃
    (f := fun z : EucSpace d => ∑ i, ∑ j, (if i = j then 0 else M i j) * (z i * z j))
    (g := fun z : EucSpace d => ∑ i, ∑ j, M i i / d * (z i ^ 2 - z j ^ 2))
    (k := fun z : EucSpace d => (∑ i, M i i) / d * ‖z‖ ^ 2)
    (by fun_prop) (by fun_prop) (by fun_prop) y r).trans ?_
  rw [hA, hB, hC]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hfin : (∑ i, M i i) / d * (‖y‖ ^ 2 + d / (d + 2) * r ^ 2) =
      (∑ i, M i i) / d * ‖y‖ ^ 2 + r ^ 2 / (d + 2) * ∑ i, M i i := by
    field_simp
  rw [hfin]
  ring

/-- `x.linearquadratic` (solution lines 258-275): `Avg_r(xᵀMx)(y) = yᵀMy + r² tr M/(d+2)`, the identity of the
solution, after replacing `M` by its symmetric part (line 258, `quadratic_symm`; the symmetric part has the same
diagonal) and applying `setAverage_ball_quadratic_of_decomposition` to it. -/
theorem setAverage_ball_quadratic_second (hd : 1 ≤ d) (M : Fin d → Fin d → ℝ) (y : EucSpace d) {r : ℝ}
    (hr : 0 < r) :
    ⨍ z in ball y r, ∑ i, ∑ j, M i j * z i * z j =
      (∑ i, ∑ j, M i j * y i * y j) + r ^ 2 / (d + 2) * ∑ i, M i i := by
  have h := setAverage_ball_quadratic_of_decomposition hd (fun i j => (M i j + M j i) / 2) y hr
  have htr : ∑ i, (M i i + M i i) / 2 = ∑ i, M i i := Finset.sum_congr rfl fun i _ => by ring
  simp only [quadratic_symm M, htr] at h
  exact h

/-- `x.linearquadratic` (solution lines 276-277, "the linear assertion follows from the first displayed identity"):
`Avg_r L(y) = L(y)` for `L(x) = ∑_i b_i x_i`, from `Avg_r x_i(y) = y_i` (`setAverage_ball_coord`). -/
theorem setAverage_ball_linear_second (hd : 1 ≤ d) (b : Fin d → ℝ) (y : EucSpace d) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball y r, ∑ i, b i * z i = ∑ i, b i * y i := by
  refine (setAverage_ball_sum Finset.univ (f := fun (i : Fin d) (z : EucSpace d) => b i * z i)
    (fun i => by fun_prop) y r).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (setAverage_ball_const_mul (b i) (fun z : EucSpace d => z i) y r).trans ?_
  rw [setAverage_ball_coord hd i y hr]

/-- `x.linearquadratic` (65beea4 line 2206; solution lines 258-277), the second proof of `l.linearquadratic`: let
`L(x) = ∑_i b_i x_i` and `Q(x) = ∑_{i,j} M_{ij} x_i x_j` on `ℝ^d`. (a) `L` is harmonic. (b) `Q` is harmonic iff
`∑_i M_{ii} = 0`. (c) `Q` is superharmonic iff `∑_i M_{ii} ≤ 0`. The solution's proof: the identity
`Avg_r Q(y) = Q(y) + r² tr M/(d+2)` (`setAverage_ball_quadratic_second`) "gives both assertions about the quadratic
function, and the linear assertion follows from the first displayed identity" (`setAverage_ball_linear_second`).
FILL, as in the first proof: for the converses the identity is used at `y = 0` on a small ball `𝔹(0, r)`; the
neighbourhood is `𝔹(x, 1)`, on which `L` and `Q` are integrable. -/
theorem linearQuadratic_second (hd : 1 ≤ d) (b : Fin d → ℝ) (M : Fin d → Fin d → ℝ) :
    IsMVHarmonicOn (univ : Set (EucSpace d)) (fun x => ∑ i, b i * x i) ∧
    (IsMVHarmonicOn (univ : Set (EucSpace d)) (fun x => ∑ i, ∑ j, M i j * x i * x j) ↔ ∑ i, M i i = 0) ∧
    (IsSuperharmonicOn (univ : Set (EucSpace d)) (fun x => ((∑ i, ∑ j, M i j * x i * x j : ℝ) : EReal)) ↔
      ∑ i, M i i ≤ 0) := by
  have hcQ : Continuous fun x : EucSpace d => ∑ i, ∑ j, M i j * x i * x j := by fun_prop
  have hcL : Continuous fun x : EucSpace d => ∑ i, b i * x i := by fun_prop
  have hpos : ∀ r : ℝ, 0 < r → 0 < r ^ 2 / (d + 2) := fun r hr => by positivity
  refine ⟨fun x _ => ⟨ball x 1, ball_mem_nhds x one_pos, integrableOn_ball_of_continuous hcL x 1,
    fun y r hr _ => (setAverage_ball_linear_second hd b y hr).symm⟩, ⟨fun hQ => ?_, fun hM x _ => ?_⟩,
    ⟨fun hQ => ?_, fun hM => ?_⟩⟩
  · obtain ⟨U, hU, -, hmv⟩ := hQ 0 (mem_univ _)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    have h1 := hmv 0 r hr hrU
    rw [setAverage_ball_quadratic_second hd M 0 hr] at h1
    have h2 : r ^ 2 / (d + 2) * ∑ i, M i i = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (hpos r hr).ne'
  · refine ⟨ball x 1, ball_mem_nhds x one_pos, integrableOn_ball_of_continuous hcQ x 1, fun y r hr _ => ?_⟩
    rw [setAverage_ball_quadratic_second hd M y hr, hM, mul_zero, add_zero]
  · obtain ⟨W, hW, -, hmv⟩ := hQ.2 0 (mem_univ _)
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
    have h1 := hmv 0 r hr hrW
    simp only [eBallAvg, EReal.toReal_coe] at h1
    rw [setAverage_ball_quadratic_second hd M 0 hr, EReal.coe_le_coe_iff] at h1
    by_contra h2
    push Not at h2
    have := mul_pos (hpos r hr) h2
    linarith
  · refine ⟨fun _ _ => EReal.coe_ne_bot _, fun x _ => ⟨ball x 1, ball_mem_nhds x one_pos,
      ⟨ae_of_all _ fun _ => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, fun y r hr _ => ?_⟩⟩
    · simpa only [EReal.toReal_coe] using integrableOn_ball_of_continuous hcQ x 1
    · simp only [eBallAvg, EReal.toReal_coe]
      rw [setAverage_ball_quadratic_second hd M y hr, EReal.coe_le_coe_iff]
      have := mul_nonpos_of_nonneg_of_nonpos (hpos r hr).le hM
      linarith

end LaplacianGrowth.Continuum.ExercisesSuperharmonic
